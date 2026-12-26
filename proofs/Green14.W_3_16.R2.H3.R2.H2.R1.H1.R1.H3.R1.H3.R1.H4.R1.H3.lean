import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1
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
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3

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
    ClosedState 0 238 (0x1000400c000000000000000000000000000, 0xe3210000000000000000000000000000) :=
  (br 137
(br 156
(br 91
(k 8 14 0x2ba27cda4aa744592a4fa9449af5012529e94a4a8951b642404956689f2f4a55ab441dee34dd2e4f9361ac35aed0147d2a0c2a8a029526cfa5a8b890e9db55051d5354eb0452a3e1b4cd9499e16427eca348c3468ea6d2e29d99f5d17e57cd53ab90c23691f405822ae51acc338eaef2529f4e93d4a4cf6689f5aa645e92a1fc4aa8caa126d10fabd254c21272938c5e966cf368b917a4ab1c2ecea4a8fa7f26e5d8bd59c7d71a7a6d6085da7b750ce67936832bc6897a4dd9e6d1122263e4dd769eb06421264db1c4ed771b4dc5ea43295a8297674992e591263f92e6d4d4368972ca6aef13d33cda9aacc6a8593a8d518e369d53534a553aa1)
(br 106
(k 7 15 0xf29529426d5e26d274d5669d0b326c9f4a91f4f53326eaba66bb27d3ac104fa75762ed4a21d7a8914638c9daed3e2aa47a7d121769f4687952ae467976498611d53d254b95193a5289517a5d9f45da3cb94f867ae536912e2baa7a33eaa0491f4ae49eea41a66bd1233facc26d9eaf19e3fae4f238d014f49dccd8219e99af427d9eaf27ab9488c11272c92a9aacc59abd3aa1)
(br 94
(k 8 12 0x28cb308b4cb0d231372e5861724c942c332e5289093c8c48cbd5e1327924e915283d90e911333b51877a6ac32b64d676a35084dcd6790f29907d3c9caa1172914fb8c28c8731e5e142c7a7a6e18eef1228d4d63e079779219aa8499948a14ed2f99a4c4dd9d53d1b4d49ae0d424dd299184fc9c49d1d4a53f5113f35a98abb8d5346c50b1c50ca676bb2ce4d519a7a0e1328749dc6092910fe9aa4ea1638b78faa149d1912250d466e2a29387d9aa8493a66522bc48a5c4fb8c27cf2c32cd72cf)
(br 103
(k 7 12 0x2849909f849424ca9493a522944a93ea13466e26acb1ec9b4eabc2454a4d49b29f2724eb7a3d2927e4ad21c1a47375089113693a6aa14eaec9b93e31e4e8c92b4fc44922c7a8ad4499a25084da844da6652b318627576554aa9456f565364ad3f4652712228555959379fa429b0913370ab7cd53e6895b6c59b2a3855644db1c2ab5d93e2c61ca566b9)
(k 8 14 0x9f2ccb527413e80a353a5aa248c966669332aeef27cb326ea34e8b3a764fb4d193bd6a9908fb1c2663e8f2744eca5de31c8f2e29d4689f698b35b4ef5c48dd744f653214d89338c63aec2cd1a9d9aa844c8fe26c9f28d763bc8b2aa47a7d122e3652ca69264b8a344ccd53ab907f26cd3848599e4b52744ecd57234c9b4d5421669b13b354c89f2ce0aa505293ec74a5370a19aaa353808c716a5cca51f448488b350cd47293e59d44266529b4652620255652b6a6c95c9cb88b3ae9cb5146482ae294cd53ae7)))))
(br 153
(br 92
(k 7 11 0x7b0cf30d422c51e59a6ca8cec45cc314659b38913b4b11191a759ae9519aa756626ce726ac345c4d9869f50cac8b93e2bab1136cf6696a355824d497af6a3630915896a6088517e912d4c1a8c74282c7ae88ca966a94a58d762e2bacf45d3e45c9f6195d54676bb)
(br 172
(k 7 10 0x26ec68afa7ce795a8495a3ab11322bce750846a857a08fb6a3461a6d62e51254d9a62c6992c63215e991a729495ca1caa125672ac6a29d0e54e91e1db5f4d96755d376989493a4ed1e992bab18c844a52a12c6a2b526e6a9c64bea22ccaea3d0520d6d2565da763227da6284bb3b49db5434ada4eac536c1)
(br 148
(k 6 8 0x2dab08e5b2d3c61a9e9dd5cb084c962e52eecb4b1624c8afac71ab489aac59a5ad344ad214f835275ca4ac9aa7d4351)
(br 76
(k 6 9 0x17527a9a9829d1a6b529ae52ba5fd3e4f541b18abb8d1b2973572a3b7916138eba1668bace4bd766b190d372ac69592ba09a51b4a19aa3b69)
(br 140
(k 6 11 0x1669d2d45aa242ed864989d2ed3e282935eb04166937383ad7463cac3aabcbb33440ad59e394af18e47a7cb3282b55ea444e96a668b34fea22deb0cd42ee6b3f52d5112b334c1245c6b0d06bab1)
(k 8 16 0x15b728bf5da02b1d74a6a436d19ed349c6099a4ea4239cb12f6ba56e7f5113a27cbb60c142ee9ea6921ad880a7aa6ab7354d95769a4e476a3732a245c9db78a12745ea3ec239e362f5c6305ab5f182a8a9a1c62f58f352c263d35257286ac5c639aacf30d774b1c64694b57caedb53631e4e39460a7da6242e346ca0a96c7a8a244d53a6694a5a8e511badacc768fe9f589255344e92b35689514943f9a74d1514eeb63f92b35508b126a69b0c9ba7d822ed5d1aab0acb2515f4da4e698cd306da46d351d02ed435d4e96a30d83411424889f244a160891284c14ecd4d20e5afa435d2da46d345b5824e96b4113e63d451369))))))
(br 141
(k 8 12 0x196912d4c717a2cc9b589ec699964da1c588b14db9c9b95526b5116663d3c58cfe5e4fd3559cc3ace8739c6a97ac7a9a4c9e94f978bd2cec7484e59b85a51a4dd44d34667e2568eac4932569d2ee6ac32aa958890fea15d93527a6d27a95a6a7f08949b1d824043f92963cacbb4e99a38cb14744991258d5434a524fd3744aee4226e9eaf24ded2894a5192656ab70b58e8bd166b17286d1cb692da5eb1cb5aa887196639669348837a4c2f6ee871173717ac704d926a1909195aadd773b)
(br 159
(br 103
(k 8 15 0x23251926b31aa4658e8326a8ca3c30c939b972232b3638d3479ac8ca6a5b18e2457915d38da4b9938b99a887173274dda613aa113a892c56e15fa896a918caec2f53e285555d951618835184eadcc759cac49986599aa24ebb1aab7cad3a2bab32ec9ab0d735b119a88975dc59d9da6264b99a835acca324cbb5bceca88c38d36147858d466e5442c4b55a6a3272d28c933354eb2c31e5631d22135b4ab28cdbd6556dca4952f5bd5b4f61228cc71721f56291a8919424b914699669354f4b892b511aa2cd555cd6e429b)
(k 8 16 0x51966659614dcb9cb9ac658d7831a64854627d976f13e355229313e30cb395ac6aad6c24c5ba98a9d545f9a659946919d841d551d17a914593b54eb71f14a6a863d74c1334b55bc04479aa5c8b762ca9d2e3e256c30add66564fadcd54e95980cf434c1b52193b053e499055284f5830513f731a69ad75aa49c8f31cd51aa8913e7793d46c24a8d645a983195e89b11fa8a6a4e8d34d51e9ba8426d1e9b93ac108b27d0e52e76a6a2eb96185453d84a0289109639352553a4266ea10909cea62a66d4e9574866ec15baec54430551939cea630c9b3bc8d1369391a77d4d6147866a45574e9aa4dc245273b2b6a9a769f24f1726ec30d53b6b680a3e69b48ad8e5a8d4cd511757e6e6ada5125747299a8f4dc9ea753227aef15760a42b71da9eab75f26e396a751ac8aed6cb0a6f518c91f56c9d24495b3572b1))
(br 144
(br 154
(k 7 10 0x2babfaeca9ac2e5474c38fead8d52b6cf489872a67f56d422b6c31875360d548f95b177511535899f553cda457caf0af57dcb551cabb15e9f5884ba0c0fa3d3c8dabb1766696f36a7d432919e71891b886d8e8e315b3c922cf2ba94922b1aa86d57576b9)
(br 158
(k 7 13 0x16e492154260922bb1429f14260d54489423bcafaa78d2465da7c23cb55894f48c74589422c58355bc9e450955848b792673a9858aec9f1764faa7794251e33d8e890bb555b525d424ac5ad549f58ca4448b326d9e34cef17b517184fd7c26f02c32a2cf5d85873257d7c57bbd513343fa4562b9)
(k 8 14 0x1512b75d2a7551577185cd4459d6e5638d518e861a2ee3116ac88f4495d84d4ca8b1c6199e58ae57615331ef2892f22b6cfa8962b915bbc96359aad045e8b0db55f588ed14251b8ccf2aeafac656234d326c87137172a2c71a6a8d5c8f8c750add7633c679626915731d767922467962b94885b962e333d2916eabd453e0f25cd84bc91233d73518ecec76ade2ec9f50450d8455e52136a123d67b7a3f591535093bb48284b161aee522c4c595ea1176c1acd46da38d1f0a176d656117a33c5d9ca4faf54223ebbc493b57ccfb4872a84c1ac8cf2ed7351ba8b930eb15451f09b5bb8c16ab128652ac91f545728109bb696e47da660c6097371506a2c317a5891f5b8d326cb767a5eab37)))
(br 147
(k 8 15 0xc767d95550b9afaa7511734d167285c62c6aab3cbbb2a3e20495167b2a3f5d4e895af2e347d8233cbb47d8157444933695a895b3d9a31c5eae463d9cef09128cb55c88cb3cb763d744f8c72cd6f53a8d0426ccbb1aaa1513e966aab2e9f2f19e31c63a76ba6099a28cc7a89513365233ccd304518cf4898f515c858b9428ef25cd753213ecd19a5092351306d3351469197b0a1a8a9aaacac66cd44a9a263d9d9e2ce3e89b50cad55173a9a6abb5b85195f54d367f12b519a62e536cf1ca9a880a8555a9aed3f37)
(k 8 12 0x27edb5753d3b18b2cca159ecb4b2b6276b2aeaaea78e32ec5bb3d3ba5c94396ae2e450da472d5e6e4dc778815baa72ba5d548fa96aba774d17652cae95d52d2ea12ce5655c6258195d76aa16f2b2deacd4c9596f97d76c73d0cf274afb8cadd2c67da65615f95d754b5d92b55eaa063ad2b7c18b3b2ab72b48c56d9f2fb1d04599ca4952b4beba4bd2a54d6327ce519e5dcad7a26e97b9467cac5d96ec70cf5b95e5d8b72ed8e9d2ba72a849b89f3faae63af5120a14f9172b17e4beba4ed2fc292f3349db8b1c40ae2c2acc9593ebd5c8cf39d2509da7d9f2b1ce768c7678bf4ecbd2351)))))))
(br 141
(br 85
(br 153
(k 8 14 0x14913b392929cb3459d2fa4a72e50b3a4c84b18934bcb12fe9e0f95b51da7ce42c59b4d46d7c4ed294e69e1cb39a395b2fc8f29ea3accd7a4c64526425265e276a7828b39eb4c35d2ba6a6e414a4cde8e5ce5e20ab4afb4925682d1cb9cbc53539a3cdeda698a731d3b51c4dd624a97f4daf859d1e329b08f9d5654a53d538cd394c1589494f51f49891394c15d8ada568f9bd734ecd4948cd2c49b96466a05f251c47a5c8cb5ca4b049ead57a26d192044ea244eac4a14a8a7921afa5ea725e9723ea7b5c4a6d2af9494ae3347599372722cd245ec64f91f28125e9ea249e97ec111294a858f51)
(br 90
(k 8 16 0x13240adce7112bd14e4997445dda698ef49caf419269191f23aed5988fa44af5e92f2ed2c638915e89330c488f9a8cbc47d224ad29a8d2d02872a22f4d643cf4ae9514a6aa9e89baee3a2a31f1733d9d8b717351a7c84489020c663a454e2049949b343d8d2389194090129c9d232bb488d70a2809271f448934ca5461976779ca2247168857632949f454d1f31a24715e8659869b5445a491544e691c9d194a9273bc93be493aa2894a4a8c6502b1)
(br 144
(k 8 15 0x106b90da42a8450a4c244a21de83b7848b4cfa24448dd43a9b4833f833d1c60ce48326a779a69149c7c2f5220fb396093d4ad42ed2725255f292d31125cd4535a38429d46735c911519dedcaaa6a6d1237520e3e085aaa6ab910aa19489530421692b91aa912de49a249da9ea19ea9c4a87ca94d14493d574a78fa6d39485508509b4855c96f45c930daa11f485608832a29ad4d2334c9348aec4d89b22e6313673a99492e566918bd166cb2ed2656d297284dd25825259ab1)
(br 99
(k 8 16 0x344bd3050514ea38a78fcbc33a033d3342a8e21c6a27789d9a8a751d360bb2f414cd31d4c468459a49b0d285608f9305020da6694a4d5194ec144be3ef94890920b394a4f950acc66a2e2e6a797a8e09125cbd478f8ef4ac4a97f1f93881224a3a85ae52c5da3e3693b272a6d74387f4d92f51c9797e9e99a82d4cb32d6af91f97dce9e83041c7d29978a39ae7a20e0a4a99a1ac8332c9632d371b8cb47cef43859ce48926ecb9d89c99a91232c1284894d9514645b9dea8a33730f95095450982bd23e50a269e93081215822ed421428725512c3)
(br 63
(br 72
(k 7 11 0xb118c919064992f48d172c8b92ec60ac4c6ef091afd62e50835f9aa8b2464986348c93609a665a0446562829175f9a627ab165acc464b9246319ac7d2248f5888323d765d4838f8bf21c5c9129ccbca8cf62abd)
(k 8 15 0x179224b94641ad7695c242a875368890daa1608b33bcf93453b390ef4e89d6090b5122e2e95135967438bd5f850af67a524c12529d58c54113674394f51d012ab299796f58c31604c158b942f8bd32ec6939864d85ed4460d2c39ac64dcf4d613ad99cc4cc9cc31669b5f8c1182810729247b1c5a661a468917aa143860af4d1829492a29d2be8caa2c129aa3b0260b95638d29ea8939546025b56594a3e51d3934eb9c052947d7e4e60a2e4a13b52947d0e2748b3bc5c942b30a18a94784af67a52495a2aa8a748eb04a48a180949a3a52e558dec6088952d0e10ac12657e4e60a4ac5eb049ba6294b956369))
(br 72
(br 180
(k 6 11 0xb31da8faf4779165997abf17a4588ca4ece20e96870bf5d99647ca9a3b155ea545e9762345dd8ce635d172349b1cc3557a63a993b4d531232c132cbd598ef45d374c53549ac42ccbd9da725466b05)
(br 216
(k 7 14 0xa74645d97eef0d63e9425da343594e9b1058c91a395174d9de4053d1da9ea026b27aa71ae53aec6697b1f31d8ca7a4e29ebe29e5e739638ba0c439f24091f5e9cad329e4564e47e76404ed456be2c4555635b47ca79788a9ac4bd6e2eb31165e9ca2edde196a725d662349b8ba4c5d88d34e7a49c5ea362b23)
(br 189
(k 7 11 0x2550509384a72a8cf49d17e769aa8284dafee66b913010a4d758251dca13749465474f59a119a3acd5311293a8ac408d59a5677d24b95895b1065724c712aa98a93272357b1517e66a567792a35d2725d6629f3b51c3194b2f54d7b1f)
(k 8 16 0x54d671b4a9a046316266a2c669172b25e4397e58bbc668cd4551a0d649a05364f5df1722a48c8958b944e9428f9da25e9e9cccb11a8cc8d6282acc829055d865d456215197a263e5255f293278aaf43e9123be722f6125c91722e6b22f471825c99aa714ebb17a66c7c35cae23c8b539763363f53318b9304cd4547c9df390e24d8bb778f49da5e8b96c389df871125c93147f9a224f93e93d768cb35d335322e378ce3bd8753d8ce61da2263ebd395a622c8f56c4d60aa71ae405159388d34d19a39478b95c3b5f21725d1cccb5897a6b26aa9a76a3a5f1f5989d2c49ca4e46c54bb9193957c7cd447134c59a6c9ccd453a2e43bbd279f))))
(k 8 14 0x554592f150d651d2b58926cd093458934bb94498bd578934b8ef45b041ae027692644a149c89b608c12745093a609ae5e1ce5e9ae7a272b9139a5a7ac1438a724c4ca2a499d59a2f4d182947061ce4c14e93c5d09928526cd1128714244a5460a73050a176a02264c12852645c93405124ecf6f66d2ba8297e16244a2dca524d117e82a64a12253a21cb12fd05608a14282c52e2c516e513250b0460a14b62844db0444a1c50a5460c14db69)))))))
(br 77
(br 97
(k 8 14 0x13159ccb4cca5a576b4ecb389995d4c4aecee71494f5c66589da669ad24b3caed22cd3d1625fcec2eaca65cd49e9632baa8b317e65d550126b5b16f356aa4a4993e8c7509672ba587d23cd70f6b69aeada56b38cd1c243559e94d9588325c99afe6214ba39772b4eca9a77315b8a4a972b2ab3b17f33b68a113ab92666b170b1aaa5652d351de2e4ad8e162d71f5314a8b5099b3a570f256972b74b2fd672f0e52672b4e915448e535caac7499cad6216a90a675b16e69a332b5dcfc4a8792c43ea544adc4c65549893162692b7292aadb5358b8a8dbc254bf3353a1af494756347142e323a931624aaee761cb75176809c7494746697f33a68c72da32a2c95828b75b4f915558b94285632b4d53337)
(br 91
(k 8 14 0x1052f6b49b477b1c51e5e9e96235d2a66ad4404edb7a8e35ccd53c3c779554c6560df7314f0f6bd4c769834ecd64ed4e5d8669b45899ab543ec60ea729aea72eea6730864ae8e3a89912a758a895769122629521d762fccd53a0c9084ada46d139226ab2160823d9c4098248513554c423a7244a858ee30ed454c64bcf622e631ec6bcef56305c64846d11536a427b13a43c8753ad8ad9ae7b12918af64d6ca9cdb5152bf2ba3accaa86d599422645d93aa19c85d9b450c850f3983eb44c1264a15a8e743c7d10236a851293)
(br 115
(k 6 9 0x1472ec3ea9c1ed4e5d8a72eec67308e3ea6250a0c163554c59655494cc57e4c472d5457a0eb66147d242d595d4c5a891588b553848d9d935cd535f84098e9116b1d2ee6e2a2b512abb2beb693)
(br 73
(k 7 13 0xbf2bcb3112485224c93a508b348582ed0ba5a88139a6e174735390e10f8b9dc81255960a71dcbae52cc95608813942eacd9a29c674048ba8e9baec5ac75a2b117e598a15d9da828b527562a5162599554c4a129c779dc87a989c912c7113379d90921365143392268ed5)
(k 8 16 0x46902d50b3af8cb2ecd7a495357ac4768c12d5629916aa513338cb30e63947725667832be9995e6313599cecb987f939de4febf53588999c639966b14c9212d54a08958b04c88e7216a85fb543e4951fce6999c63050f4847f59ac42cdda3356299266a5979bc4c8ed4154a22b011f435d2759afd620d72ca2e8e6b3668348f24caccaf608b335c975fac42e48960a122c642d52425aa962e22eb92646b94e4cd7eb10d3a3a667194ea5133599725f92124562d59d9ec40a763e65e354529633b45c35572609632f7184cbe45a8bb31ac4638c669b56a62949925e8bb550687)))))
(br 97
(br 154
(k 7 12 0x4ab045ea64b9155908b79ca844a94a4c9fc3f94a4c9332be42292952328f265824ad9ab108f33457a3b21588b12dcaf608e54e53220c3363f3950a4c60839c85625c84ece7214e542bb18247d5b4dcf62aaadce6da20ccb959a61cd3932c9c98e99f0442197514e4aa0c5652667317339378c74ce7e9d)
(br 140
(k 7 11 0x12ab52769d080a54935a93a810b3a556a3e53a8910210293598a6a4d6a2f52b578814eb044792b4a92b60887acd2b6693b2cd2b4eac42cd3ab915d5a89c939baabab57289d173392d53f598aead57a12a891fc9d2c65699)
(br 168
(k 8 13 0x10e9512a40c84b89554de7643be42857657a72272a15aaf45a8bb2749350b1c4a93f4e5377c91f0ee41a858e25c2c5129518e40a8493908b12e494a8566b71212f44ece4176859099b29225424a4599e515274cd5887945485275728d079204448897cad52a23e47a027ca243c96a42ae481528b7172b51025cacd2e5252908f4992e79252b51263eb0459c556254c41b1cb8a5243cac43be53a7f1825c84f5673b91e4bc7d2b4dd4212721409f2d3)
(br 105
(k 5 10 0x52a6414a7f225325c8971264b90e7723e95a0c9ba3d42bd2564ce6ef90b72e532528895093a81)
(br 91
(k 8 15 0x1429310e82a5472a646b97e7187f24ce32d23fd6f5e4f1064e5c64feb638c9f8326e9c895204c1265ca38d378b98e4e5996bd66651ae5f8872fcd74194f2d347718f9162e529f21ad89328494a748d599ec5a62e5998f150b1aaad2a58c7485c621c4c942953350612aa512a43962a1264ee43dae51c1b13a7b59cac4e5494a93a3e52918290d256218290d252940887254b1448972729d5c893253991ae9be0c7c9378b9ec43cad438929ea395b53cadcfd66252274b545521a4ac45562e7ca7e992e57e29499285ae56c58b8cd71325cafe6e25d3712a4399a8307f4c8b1509dcd72ce577b099aa90151e922ccadc867a51d499485c942874a54d266722ccd72fc2ce9ea4e1494a04aac76765f490d556943ca3a9a40a3b4b95895a851f2fc50b5e6f6d)
(k 6 9 0x89133a49494a62a668bb4ae42b112e4eae44f54d84a2a9c8aa99d1719a9390a84598d7959394257a99))))))
(br 101
(k 8 12 0x1195a8b34ea4ca8a4e8c92e22a9512293598930f2409128753af410ea725ea9a3ab55e88c8feb57ca6426a914391a26a8cafcbb5384cc9d515ab9c9185268ef92050e122bd484d128e99be5264bc9313b43926739c6a2132792449d9a8979da82a1ce7938a89da44a027908724df273a449d46a946094d526ba1cd4f21e422444ac5448c84556435f4681769111eb531c5c47b9c5a85d98c8d488a3a457a556568793847b9c4a52f4edc6a9a1c87a662be5ea44cd908e22663cd24f94a4fe93a890f4cc7f484a8a421feba9124248b34ae8b3a8a766a11eb50d69891e9122c1ac8923d22bd0d64fd3547a629514749ace32b1)
(br 93
(br 73
(k 7 11 0xaf2948cac4388b12cd548b9f49acc49fa424c58b1d91729935486b618f554c57f372765b85356ea651c532a7732f95351d7e51cb741c7c4de764856e2fe2eef20a3996a579da4fd1722eef58a3c4ed8e8b9514d48d4668eb3)
(br 91
(k 7 15 0x2429527420d234ab44828c12d6424154a1acd747d2a4f4954153a891c69194b38d234a8c72567a272baaba9eddc9ed3c9cdb53b0da4493c2f8e657a766b27271a46959093f225294e60aa12a6718e6254e34de46b1)
(k 8 13 0x232b54a8d71cc829f46750af42354e4153d4eb543b9ae454e52d52a4e942b10e62449d485125545cd25319c8efa796aa517a2bc952751a24e91224b95287f465622f48cac43f91aa53784892a4eb54538d349d424652abd0fe8cac457d1a1fcb5939a6a53dc8c4e8ed4694b4f447abc5995e5a93d2ccb53da557a4ed6354cb31154896b270894a8ef49d227f0918a89190a344893b35588bd26e2f5de7f16d90a343f9225ac9c7293b3552c5c22eaf1a64d6764d62e9d6a88f0f248d12a72d57a20c255069d93135e464d62e910b28fae47ca0a89528891cc4ece7530fe8cc8d6287127b982552283263534cca7ad89531c58b065620d630daba9075329b338f89d234a52c66ee7)))
(br 89
(br 73
(k 8 15 0x2a27f2722f68e91a2e8d16291c6490a464e4d266adc6898248c5d2d4fa34463234ef5299a3b4c1334bd4888d2dc2e96a7d11aa50815ea446f630b76099a4a5aa234ef1479ca46b7cf8d130482a52d5b197c9c89714a769aa5d2ab3948d1a09748af4d52fdde2f4b9a3eb398c48bbc58a36321433948d6f3b12eb997a2c7a72f4102915ed1ea212f732f4b997b5f28f514689c8dd3b243a71a3734fc6890250962274851c91aa89f42d8da292c190a7e5f1629fb356e2fc25d22bd355de0bec1264589475ea46334f23e77897122a748c5e9ab478c91aaf)
(br 91
(k 8 14 0x1cc5fa0a529424aa148b0c62f5159da5c4a915588475954f4e6963060a1ca84a2a8b2142f5159da5cb769182264a1808cd5884aa1491a8e8b5392329e399343e8e6630e65cd54a54ec3c50af687842a648d2749e1f45f4be9645e7a4e49d828976693d264a14a9b4528a545d2952d3d2c5055088134c58a0ac1102bf4e94f037b3162634b87d17c2f9624098ca54a9fc4f52f5c9025296353d3b4b93f202814a99b54d3b50b1c20d4a51d774b92a25c95718a17688110a40a844299a8d1028b2554e2548b0ca95a5d6321)
(k 8 14 0x1aa5e9325886c4e9325297a58dac588b14e8b14a85b5290f2d532631ae578762dd4c4c88d1da991ae3992993a8445522955e89957c71af4ed07f4893b05529271224ec6422abf4893a8d12290bbc53a4e7f589ec99a3e12a8a9da2d54ebd09149ced275a67791aa50794a94a5093d4eb5433423d9a6098e321f4bf468a777ac4f73b0ed454a75e897a9c9d528a7275aa0fa8d4648297a949fd6222b27162d711a3e5324657549d7a2454a3349158a9c47a9e2c5af473187f2d4ad9dc58b5c6a9629e8d7aaa334737c8c3d82e4c148ac4c61cc274c158c9cfe25e94d253b1633d778246929eb342e448b356257d7b154851a15d6099ab11aa52a766b17)))
(br 105
(k 8 15 0x23e8948932275f268abc5791f5ca5c2f45093a7335d2e13744af55e172979d9ec4c93a2752e256bd5785f972d5204e53e54e2945c97e5abe4e50893b5155792ebda389d14a2fcb96aa9c5ca5e7687090af4ed4544693252a249d57899354a521d4f230a3be54a25c7d23e25a76912429e9cc870f220d22a55e89baf58222a908831f48948af4cd578a51de90bb451e3e43d1d9baf56a930fe499122aa9fa849760841a649ea844197e978a889294932856a24c27f474bcd62f8ef1f4dc41cac8794b416d23fa9da24e44ad0eed4049b887336569d1479799aa77c84b93a8106d668a720e5e2d696992629593997a96a172846912a72948fa6e9e93d8498515e6724eda4f676a11474ec57a776718c9dcfe3e59c634fe6e95a5e42b7)
(k 8 15 0x4f5153e4469164ed2e524f93bea24d52746582545351228d90ac422d0e499729d0de12287cbd3b24f23438874181d4ef1c64e46a442465e919fc853d89113147d22711fc8d49a9410645a1c4388d48a4d4213b4b891254b92250e4ed17479ec8b1f25ea4d4ac70c15e89d529625a53348452b1e76242c12f47b91876b04909f2b92c420d82bd17b23063b38bd958c12c4bd45d1cb4a4248ced0e2f48d46497a773549a9c4284ab052e274bd10ea5a7abdb04da274bf2f48e92a5897e394bda5b06d21325cafc18d2a5253d8bb045098221ca129c958aaf4fe1f4a1126509cc50a14539fc5558297908952e43a8c63d92a405129d29421eaa4ee524a506113554a526a163adc459213057a242bd498f91828aaf5219185f92a24c24ea3190c641c9c8d5ea445eccc4991a9ac865e1354ab048aaf4509825ec856eaf))))))))
(br 145
(br 140
(k 8 13 0x1229d2aeada8ec12d471b3455ac25c8a6d1dc75d04bd6651a64914e8505498bdd56a2b317525823e4acadb1709dba97dc6d259a35d7f5cd5b47c7297639696a4860e2e8ee315ba4a9ea3b9ebb331594e88ba3f755a882a9a99244b92c59a5654d2933351d824cc6591f6f1ce77d848f91e2c566b9aecfc52d121fc71d5d334a96a292d51d53a0c15794e4fb8ca4a56ab1ce9d4885bb04cd29295a7471aac77a7e9597b371ca7797a2ae576f4c8e317b1f23c574ea4eacd7339)
(br 91
(br 113
(k 7 12 0x9552c23e9ba5583390854ac552727a8289d49e9649c4ca1d3d41449d8295bd9b45256f5762aa592b2ad4b47d3710f5f9c93956c7b4bc9552e4e7f11210b5529c9f5c83e96695166aaa4d8211253926c15889595b2ad2bba9064acab57d542be8e93a9ebb15f2950c849592a4f8b31625594e2c53f55908265cb5551caaa0c58aee4e2b65dd045dced498a8f913c5e9f27712f4ccad532cc90a7e7357)
(br 115
(k 5 11 0x47c1726b1dc8395a6495a43295349092a58aec5388b4fe3ea314e58926264754e89d28e52b3)
(br 139
(k 7 11 0x47c9fac29b8bf4e973150b98aa429fcf4aba969fa432909f295aa9491f4e9151426bc853f9baec4a4cf368832fcfe47cbfab93d1ec5aaaf412362a9393790aac4553a254da49d4b3f9551173d9094b4ecadc9d6d57eaeb3)
(k 8 14 0x272d528e4f4bb399ab531465092b276a3a7ab327aa353866acd9e58ae428e8a9ec13555ad9acaaa2d664e4b52ab1533c53aee569d02f55659decda141bdd754b3f89dd8ca98bbd3d2d4622cab1cb4b14b51e532bab8564994f6569d276b98789ecac2249955b445c8a9ae556bd13d506a6b38a97b22cb34dd292e450a524eb945094b2836f4a5566a8994e8a35ccac334b5558a12653af91a755ede4e89d6a9735d9c8b312aa31474b2ec51b4c4599d5d97135c9ea554658d4b22d3b59dee7f1f0a1499294491514b0f2569dad53a4e490cf44e8f62e49dad917150a19089928673295184ca8cb513a13315275462656b391124994f215588b1394ec3c2e53a6d116a30c15396249c8566ef))))
(br 147
(br 113
(k 8 17 0x274cb97e77a52ab2bc60899b0460afc45b2ccf5893a2f54e2f54a57a3cab8bb4554dadabe1e458aecc4b16319a677a96ba182ab2bc9d182b135860ac54b1627c87f5eafd1f7903fa957e4e51d6a98d5e5154a57a2049d2f4a513ab92659e2ec5d9172127445d2239b041e51e4e91646b3562b309d2c692b0abeab848a94994bc60ac4cdb28a4b9452562bb0995f99b39ae86099ab1a6cc4678a5284ab5e88b2ad624c61e5759f43cb0abacfa66ab12145d6c5eb2e8e32c3e966ab52e3a11e50a628b243532cd774f29a3366250cdc8b95d6a8e54e57a284d511a8e9aaab33e421675b1395eaae5e2f4485aaab242cfa59494a4978afadaf4bb33c56e92c09ca87917abb0452887aaf495053a55d835d28222455d24b9a385cd1d4b4deb694c856355)
(br 81
(k 6 10 0x32cd72fc54eb7554c498d3c7c975484cd08f5ee6c76574d13e5213e88b5fc1c4c5555cd9633d332ee9ead95b2ee6ee70b99c8a4af4b18aa52ef)
(k 8 16 0x22a4493a5553153bbd071293184a9ec873b929458b14153e29f532e4a4a761e524254a5adafe2e4a54f555314ddcebb13a3f846a2d3b2eee66b89d2e55313a2c4cfc489d1295899f893f8b12751b1731246b9eb629d154a5de23d533545fa2e77a75299884ca126a84cac6a65cd1c58c542c5722ed150b9a3ac6a75b1df29aa93f2966323456cbba3c3c94bbe9eb3149588b56788b97a7399f4947844ac4a729273a3ea61179999f490b133e93611498bd4d3a2d507132e7948e79bb2ca485366667a5263bdaa62527528505182b113999ab695334874f95b4a5162d52117f3914e305212d56347137d88fa5243fa657f1527329779291629919608b30566b119a9d196cf489063bec61f29dacc23d9a9db2d3e5d8b1224bb6bd249092935cb332d6255d21292a09fd7ea5d562eab)))
(br 70
(br 175
(k 7 12 0x28ca78d52e49d95aec484cd454f27293ab332c296bb848bf2e4bd9c8a3a7abb4a4a3a52b190c1c358f6485562fd462434759bbc909ca2f62a4549bc849eccd56658af33454d7b1559c5c9999a52e1214248af62ae3)
(k 8 14 0xac8ab2f693330c6d252999b34ac8d12e483ab66bbc872ac4d12e51e55ce715f1759894cdc87cf5422e4a125eb156ca4ca6ab2109bb8e92a68bd2f7473945eaed63486822c74794c24598cd2cd56354bd959ca09155af4c3838a6cdd6f4a4d573859ae45ea56d587ce45f9da5582cd3a99256909218ba849093d484bf8bae5864a51f252aa93358d57a4c5d631514217250c84a4cce8e52d33978b32ab214ceae34484a72264a38aaf63e172a5354c31ae43af61e52ce53348298630d055ece450912538a149c860ed3024556688e51e586b116250acc5793e509122ad4e58ae64230cbf244a109945d29618bf55ae48b9495589d4ca525c929121aaaacb35fac456d2b2acfe518b92c69fd2522bd8a8bd13a21e9d4c942c31ca4893aab1425e8a75fa8c5268e53ace72ef))
(br 119
(br 159
(k 6 10 0xaf14a43a9c930579426dbd93d4ac23c83a3d2d3b5a882ac642c30bf9b9ae5388729e5629e9629c8745a8c4ec8ba393b24d4eb3)
(br 156
(k 8 13 0x3e49315e50af45aa7c4eb542453e2455e538af6097e3545794ebd5cb8c3055e4f93a112c127cb527532224992529da757222caf24c8fa2a94a249d50b0cad916a58a16aaa65ca526b96352d4eb3132354bf5c843ae45ca9c9d9e84394eb917b378f84cb0c2866ebd8a8990795ea8652a315352ede97abe4f5298393b6e51d614c2e34a4c849dad68e2744b17a731424eb0c22c9f719da415124993aaf2f65186f639b899285ae245212d54eab)
(k 8 14 0x3944ed86c1276728b360d8c4ed2b56d2516331163494e92b5ad745f855d6421d294e946b9141ac9816d67a97a6497a85862835912b4cd242a9493c94948ae42ae7aa0a8f6f2b6958b955d8c14eb99ea8ea0a935d5e88f117171728713a994a4524b94894930c3eafc3eb04a73f8995aaac246829ea52b310e6b9755be6e53a8d63150609ca5ad1d862ba5a9cb4729d6651d2c3c8c144a921daab8a85595ec113eb915e59972a171891344a14984992abf304ada9643a0a30676c31ca45922394fe5a88923c7d60aac4de2a24e7aa314f556823067ab35885cdd495a1e4ef275d15651dbc589574b5385197e61ac4a3aaa4fae4a3a762e6dea5a865321)))
(br 175
(k 8 12 0x5994f5b32c4e9ab2b22a21d4729e1e52c4dd475e92f52df259ce5224f53751ca79989ba92aace533abb8c4a64233e730712b5194b1ad2b598d52e449a3d766584aaec90a8cab1da94d4c4f529908ab9ca7c5198b3e8c12c6aa2ac43a8d426bcae0e2fd070b135cdd5b4ac2fc831ace6b190eab1823c8734eace2e1ac4dca75e9ecada96c592c95957cfb167322aa4a9a0bb3c982bd3945f976f99c8bd3e6968714e9bd3dc67f)
(k 8 15 0x29d5735ccb2926a9723953a35ea75b1025c9aa1aaa74ecac9ea664e533526a617b534394e5dc4fa9e5e12287d754b0f99e82e67a5f99b7ba4ce4304b9a4849a867a21cafaac8457a625ec53dfe9333a3959535312429cd5490a7299a866e4ecaf26e57a76ab132a3a6e3b9ecaa8eea995545a1c4e57a1cd5e9fabb8c9dab66baaea395d688a5af4c3728c1316adc24a3c54d13945e9aa55acea651c1dcd79cd5c22d9e55a9e56344e51aebd0c637ace7f1f051c26c617b3d506ba14f09ab941a586794f4717653cf451ef6abca64254c67cdc53aac5eae4729f29d17b299c98f0d7558c62649d27dec5e99e619dc55ab665d4e6707)))))))
(br 153
(br 139
(br 154
(k 7 11 0x13f28eaf0b1b4a524cb942acaeacc50b0ec69f8b124d5ecd142b48b09c6b18c8b9a7ec32e69fb2cbf4c863accbb30d72252b1728246f35d186659674fda44fe059a9d23ead9815945893b5d8c91f276a593b19b48e32ac9d4c8b12ce9da4972c1)
(br 175
(k 7 13 0x93a75632bc830b1988c1b38b150a6c58b5c4c51927b6b4d85ad37314646bcf556a58b55fd0f0d54d956d7ad898d4d2995acc98a7a4c5194f48ca7b7f6b894ac54b4f65633a8f0c1a3b5d311ae46936a19b85a9acaca7b31416b6bb1ae12ab15794d54e4e0abb793e4f642b12424e982ed4153609158b352146b2c9e8b1af62a30aaeac59a17a5fac5ca29b271fc5353d58a6d82e3)
(br 147
(k 8 14 0x26cbf0b52bcbd4a8bd2e4d50d154cd5989429b35d623349d1025eb05c6ab0cd2d5214c54d16a67ba8b1254b9956cd2d6c638c354e34d9190e69955ac5825785aa2a66a045d57fb2a5e404b527e775d17f4709da7d47a49478c895334b195d0433c9f2ad2a588ab27d9a5fcc5294eacc588d5234a52ac52956e35f871aaca4a82b12934b95894ac490aadae2c4baafd214154badaec5063251d4d19a71ab6b3d4e62536560912ee4223cc72ad535a99b752a622556c11821548d7385d9ecab27d6256d1926d9e9d2be92cb)
(br 182
(k 7 11 0xa4a5363274af3324aa522e4b9ad2b1a4c5461b32186b1ba89956682e515e4f9cb2135a3a9ca08f4fac4b966c64224cba4a3213ac34a4d48d1ba97f498a8b32fc9946433d6655987632bc589869d6685ddd4af90850576b112b58b0dca9b)
(k 8 16 0x14298a8294ac4aca5460cf43e4b99b84e9aca135e5612b15334c19ea422853da68b15e43cda44e9ae276b65fd6460a66625954d94b0c9484ea5247b39ae29a94cdd1e5a458d64f918257a652998b2ca69059893156ef243d4b7c89dac9372566b2857245652bb060ac66253553ad9415366e274c19eb8c2d3596093b55c32eee35e760b371ac43993e65a759a6ec831aa9d60d24b3a9632ab5b08b32eeaf411627289d585815a56a15eab976c32acb160d66ea1324894b1aeb589f35d1e5dd245dd06ea51c5fd26d2b5175a085cb0cb1ac969a4b06ca5942fdc64ad66659769d3626696a274af48982b11965989d2e5773f2ce59e83473624997263ac231eb34b0e332d3a38d9a5f8fa65c772fd772e671d6563172b530458b35662ee5798b2ed36cb166e32fd1e16355ac25caccbf17e66982e3b38ab304cd6bd26bb19)))))
(br 143
(br 85
(k 8 15 0x2d25cd04b4afb4d2c65793acf1824eb9c5cd4c416c6579824c5254e53abb276e31394e8feb31665ea4258caf2764e8d1534ed2f5e86bd4d66d3039d3a66cad2a1624acad663057a1229d3058f191ae16a8916a66ae45a93ab1172591c627586817c848962bb4845d94a2d49d336d6334d5738cda9cad2a2c44699e73cad2154d6659c59d5c9735d531af3b14b2f12f48962b52a6c15e84ece5191f28116a4289d9ad2f102954ea2444a72a124ec163d4454521488d3544af668812f4d131d82163515a466983192644a9465fce53b35)
(k 8 14 0x395211674fe6e6392b31d3a4e573190c73d94d2f6564154d2f6b631d194154d18e9baf69635d19236775113a54cf63049d959731ae76274b9adcd452cada9693a98bd6785caf4d19d825d72bd3465ed30c33d8e730e5649e762b27c982a8a7468943396a8a5a77191fc489428d638adb4d1939c56d4b9ccbc9ab0c6aced7239c95cd42a33b534bd408d74d55161a0a8d1fcd3a9acc4ad6b3d96ba587b12f2b2a34b618bf28c9731c479464bb3cc39d8b3aae63dad4b97b8c52a0a2369a53431e9a82d4d265dc35cb5394c1a8ada9ad4d052da69a6b4d618a329c52e4e83aee37af454e4e83ac431daaa9a948398e9318ec39d939071a8a6a8cb1ca59aa8f09aa56a29c8d3465274d6fa4653563a74ada32b94dd9ebb))
(br 131
(br 105
(k 6 9 0x4a512bd2042057a529aa26e94af4d5a38609f240c8586932562058620abda38934f4cd186a3416a6ab2ce2d4fa5091e728c3242b54088f14c7f56d7acf)
(k 8 14 0x17b6735cb6a6c4f8949f59f270d64a49d3e929276ce6bcd4535294fa762c59f5111227cd628ca8d4c4ee4ea8a6a9f3e84ddb49ecd4a9c9c94a7b51b38a0d4dae39c94d1ca8a6a93951c59f4b5aa651d274697352d69a89513066a52d912246b1f5376724e27cc7a8a6aa12a2a9951a3b5e56ab09d2c49f4789f508a6dad5618eab27e76485274687d23c9321e9f4d97928455ed6ab04fcace5485423e9213951ecf055c853e7c9cb472533ba88b90c75593e6b0c1bc9f467b3a8f1392759ea3a76a135e6abb1562adf24f929638bb51cd79092118e90d451a2ee67b1c8aa5451e569f27e60c84254c727e56224cf24cbb90d4490db53651d39334286569d0c64db066ac3))
(br 135
(br 93
(k 8 15 0x1738d172509b4679ce61d74b52bf1504aa7e4e469368c82553f27277195a8cf57c9b2362a2e4a12445ec5427e4e4da32b52add45c9228a85ccf56ad312b508e751d051f269e9495a937513d4153e679ce499a75d09f5e942554890a142c713e8f4dcb95ad4492a9230c934d9478c8a7e666a6992b33233d3b48d756a27d194c4254a367cae7226c8d8a9530b159d24938b1a7ab6f94d44f99f2ba8a745e89f95847af69223cb92766ac1)
(br 97
(k 7 14 0x25cd7a4aa6b33e49db952b28e9c89d2c4b96789f13a5cacc27e6e5ccad325e8c1dd677190bd4c9825c85ea64b92851a0a6b04b9a4abaa9acce54ad376d09b9ba56d314220281224b1284b95a8f9224b17292b16250b3d054ed3a4ac95d4ce552583510b17299a404932c5825249dc65254ad3b35)
(k 8 16 0xbd2949f1625f98f612764ed47498bd3053e8f28f3705453e4acd44c53f2b58a745e97229ca32f495588bd97866ac48a91923522bd0b23592b50ae53ee313b3d8de172289aa7b4ed9e1aa7b54d3b4f89f33c67d2d2b2933b31892a74a7d2d3b4ac6793b4f92b4ecc6479a8379263553e2749913a912c59e79172488ea304b12e6be2e532e71964d6768f09d678d54f858b3e9633c9f958c735d4f23e766313a4c93b5894752d5b4ed9e51d2758d4f4ed3e478c8bd2946f07b938eea3b3c49ca73d8c656d2ba9a7c933f88a9e448d4447b9424cd6354933d9052c5969d4684e54a37cbc3da76272a8944b3a5759639593b8c7a3b3c59cee938e3a3a7c4e850b3ca563a4d36b309b1ee5e56d3b28ca70ee5ca6d9e2048f2769d3546a91e9baf4c113a9bad53e26e72ad49baf526d3)))
(k 8 15 0xb91a266a545a9827d4c49c972a120c9894290962a58951f4a11de6e4c4e52557ebb2a20bfbdaad4b2ee922acbb92a625ac58aacbb8c8ab52cbb468a12344ea429509d234f63bd2c3049d5593e3bac65612aab4ad4b0eb1509555a9695a74a592595ac4b1a72b9a8e54e62bba78516144eaa65cb04d5272bf2d62755719236b6b31464784f92f6629472a56993d9614ded631c9f18b53d8e4fde44f9f42793e8f2573129295ab68c91ab355846acd3123c62d1e59e1498afc409ca4a9662ccbb4f9f6a6cb)))))
(br 157
(br 131
(k 8 15 0x334b119ac9b0eabd4c143851627d4064e46a6aa315b93a2a8ea3e2ad7eac939829154fd6227cb9abe9b9cec6475292be4a6a28d252ef2529b4d5264ad1d4a484ac69fa0227cfa5fc9c2f4ed2c4aa27cd682a344e9cb3526d46bb24e9a91a54535499614dd29b1895a6a9d24eab27a8acdc4fca54626a9326a3ea9c28e4e5467f5ba9b2c31e2a9c89bd1c9baec8aa72cf0c78aa736d4d894c2494cfd39778b5425394fcaca7a58bbc4b956a9a6c284b12e576ada8e8d1828aa7e9cc744e6569f8b96391b1f18e77ca6a233450972a9ce4668bb4ecfe6ac3)
(br 139
(br 101
(k 6 10 0xe32a671dd46d27e9924287a976d242456da8d0b39fc6412290ac4a52adc656c5fa96bba99471575b59c9c49d4b4fed2aea4335)
(br 93
(k 8 13 0x5b5193bc8ab8c35e4e5b9df531de8cacc5593a932428a9264553f6196d49c93aaeefa98ac455c648586486a6425212aab0c9c84add1920e842cce3938adb0d532cc93778e58c89354c8ab8c8cacf6e485274d519d095caeab29e8b93948fa6e9eb053f9091f4de966d122878ab1668f90a964dd2b242ef4d8a5913692568fc248fd6490a96ef24284e256e26f21456da49443cab58cae4e2d4adb0633750c390a965b98358c5fb8c77d4e4e4845cc56da8ca6b49)
(k 7 10 0xbf26ca39ca4fadc4d5ca2fc8d26d224d4b74fc844d844af6b6d556f1505596763489494d6025ce8e15663cbc2ad82b12f639afeab271095b92e4f88d26c6695358c9cb19c6a9c25562da8ca6b0f424305632759cacae95d9e89bac68e26d9e2744e99e9b28e27d552967ab7848931ae2f557a3ac4cf9085c9b5752645ecc65eeaab7137aa9554d9555bdb62a4d67ec3)))
(br 135
(br 101
(k 6 11 0x30ca7a7c16261edd1627aa8ac4cfbd955958652048aa3d3f3713d5293ec719e4dd629d1012ed05529864dd9e5d4c19194896a4ed456361)
(br 93
(k 8 18 0xa75e9624393f27162b72575708fc845f94e59937395296a6888ea9e9ea5698892b0a9424ea2b548884922a52d5122568a9464db0c9f1664da4d42c714a27d2a255a229453c2512589272f4a727c4763e98a94b1488b32c49f60b54294b12dea6116a161946284455425d2d52630c50a55314f8b128c28cee53a7daa284d314233d235109f24d43092a298912a4c54485153c9a6526a2b53988934424e12546b2a163cdc30d36345a61a23e42b7516e6d8f87cd453917f49938f95256d8c93718e8716630d532ceb2950a1619673d139c18a1ac8d59ea8cae8b74de92b1958afd75514e66a9d1666a91a5884da8d0e2249b9daa11de4d966b149889304a8a8ea7a7a26b3751e3e8aa62a109d77aa645ac58627a519aa61963372334f4fa3c3554a588a34384dacd9e2cca34f8a5284a314251a3c9b27d86b9)
(br 97
(k 8 15 0x16a81272b9304a7a7a2dc8d34e3e1ae5697a841ae614f49ca125ad4542609320792d64297a84c176a4ca4a7aa7a3a97a568c8a109b902ef45a9452ae4529468f8fa248ca629793795c0426e62978a12cc9b9592b769313072b9e88b12b509825cdd423d8e72e2cb69a69a9b49586b2c9ca998fa744852b5093e132631724cd556e284b94685c98e6ba6e5fdbd4724d371516f060d1ef6633bc60a2a8b09bb7cae6e33453e4266a3cc1aaf37b08d721d572ae8f1cc499518fcdea626b1f4652f063554a55b92eaba6f2b4e88aa7572b10d61ae565992b1124fcdd36cf)
(k 7 11 0x26e47a849f26e47a8c556566b84ed54a53454eb71395189329d4a4eafc24cb75388f5093e4eb047688924c73a9895adc9f2e6ad936939b8f94784b1ec9b4ead4678b7539124eae4678a747c5bd6ea6052d6d9e8115b97a629d23ec25851516ea716e9d5c84e9eccf27daa524d155450962678f64fb54aa97f53ca7c587b27daab914e9788114f5b47d6e29d3f5309b6791f5bb1e56b3))))
(br 143
(br 93
(br 142
(k 5 8 0x2aa52ea2b5304172b5306ea2e6973f1125cc545197e544d32de9739)
(k 8 16 0x48493d4d2927a8297ec70c1908c184a72ab14258b8c58ae438ed23be425a9461caa32d48a21cc333cf2274e32e62a142c338c5596f5324e5ba32a3638bf3bd263bc5597e9b93fb9a8cb7a7ec327a5fb4c589865596ee32d2ae8b14164ebda7f5315e2c5b99e49c51adea61222dd43b51122dd422d6392114658ea7272df39558509462d143b5718c12c484a72916a959465394e8cf2c57212a609cb2113a5c9aa910b9a9a6eb524e5ba32a3121245aab78e59bec44ea122dd426889d355225cb1c62569564b9908b99f969464b993df44e5224e5465ad8c2c4cf939a6468b15bc542a5a42e54253c8450972c72a6354cf699269117254e4e9cad421c8adb51a5b8d51f4bf93a32a315dd4a583ea3cab156490d350ca4d52e64233cc312950982b79f8a32bb2116f590b7bad2e722de2a6d))
(br 113
(k 7 13 0xd31ca254a395adc28e562ccb948d44a8a9ea996b2d6acabaa9df569958d361c62cea959cb7b52e8e3bcb58f28d11ed348c841ed7e5987b21d461477b146892aa735b85288f6093a5197caadf451d8d572719e5597a46955938639cb555b96b23c63d56a3150cd19a6dbd8cd3e4c1286d22babaa86421125ca949d24e5ba858e22459a6455966a12e5460c7478f252aab2746451966d315659bbd2339)
(k 8 16 0xc742521454908c74a9632724e84ade94d8c8aa422a32116ab13364f531539396e244a1638d513a84adc97142c7359aea3093aacc62124eaad1a2a7731bcbea5293ac6ab2fa94a5d6eb31ca4ace59097352e7e1428924c72a767235ce51714e99a72a2a90db51a4fd4b4853922a9ce248aa436d5b84eb1d472dcaca5e66a96b194739182e51264fd62d74049cc76a228c5cce63231ca34842e4999489db7ce66ac334e3991222b5d545394fc668ab84a969f9b6f62ccc152d051a259b34bfb492b1424c97244c54669733f113272526a973395185c94689142479825c97e59c253f051af5ab39488a34545b8b73f17294ce56a5b4a8adb5b28f5957448a5672d4ca59599b9aa35ea66d0b9a8891a9e844991e24d4a539394acd7518ef29cd755e2c5f5720892e54b515666e245aa14f2b35ce5a9dd642d3)))
(k 8 13 0x14b14218f51489792c6abd6d51609574ece484a7271aa24e6529eb4c4fa129f86093ae34a672c30a1556b25567a4c53d1875d4a858b0c69b5c698b1619f42ace30923eaed292c58630da6a1908a72ecb99a6c39f8565c76f1c65dd6c5ceb3514a6732b28e949474a458cad5614e479ec2f54e1ac7d5557e871555c9555f844a72916090a4eaadc60d52c4f62149d55b8d6612aa5af427566a9ac43397e3ea945892a288b13e9535faac2c6b64849bc16a294a7d7727)))))
(br 165
(br 101
(k 7 11 0x2acb52ec3fa8e5d8a75323a5da8c5fd2b56e022acb1264c646acc4dd9e49d562ac93a9921a3c1c49d3ab08599764d5629d4dd9e2ee4dec65ed6731d369326ecfa389d51c2953b0113a9bac4e39796125ca8d9cb0d1c45ace95cdd870f18e9491e21290aaee6234bc91f1911e9b499551f48f5b48d4649fcd58614980ab6a3a53270b531cab4a64e30e7f192356651cbb5b44dd7c599765cd2ba3c9ea717)
(br 105
(k 8 14 0x2a665d63a3aac29d5754d4755890d1d872b10e21dc628eab5395594cbc5064e9c96330e7e908e54847289ccdcbd24eb322e7e56642cfc189163521243572425b957270975e9565b84caf4d149abc9ba536327e5555d90b0e8e2fccd1125da7e284af90b0c6694628ccd938af90aac849a2728af90a4ea630c2cd22af16d56d5f210e5344b3579873997c7c425aa5e845c9c51d595cac2355599bc845cce59e1174754d262a72b47c67a3f212bea9c9ca9ce55707)
(br 113
(br 143
(k 8 15 0x63aae9bbbd19272b7282395211ca90ce56e4e632242b74645ba829ed471ecf1372bb1e4391aa8a3267877ce42bc8377aa32155dac162c12f4cd579275457e2c5761f49cc6493a3351678d51f5594656d24351619394ac9caf4b4c85562f519235265a557256aec9c57c84728c7b88c7b3a43395bd1c5d9515f9093956d26f516183e9aa5fc9c5f6a321559514985faf6b29132715f215bd4c28c60aad062dd5e0c195a42b72caaabbc7cd46732f)
(k 8 14 0x28eabb0c30ea739055d5ec5d568f2117e2cabf17a5faae8f270c155860e44aad3c899089d0c6b5955a9a1c5e95560aac50932c39ccbc6688b5e8bd5f8bd5d98e2fc9b28cc7979254649a9368ccc455e6a95a7228490a3b559be0c475199aa722f6636b18e26e6f5329a4d53d4e706b694dab8e5485395ed1c3f8b34dcbd86284c309d2952250932b327290921459191fd3959ae492a4e9a99a2548b4e89da894990ac4112a19092254672bd6784c8aa38cd47f1665890eb18b161c644867a9aa5e8d1425394a58a6d270f))
(br 97
(k 8 13 0xa6d65013544393294a9ac4adab718e51a7319159405ce4255b9789fb1da35ce8e426a751316aaa3ea796f21f0e1f45bd5484a866e4858e18e872f51f4a4b19789497739a996955cb496a63cfc2c6aa9eabb21a3bbc778cf2529d2ce7fbd949b489d33cbdca549abc5c5c9012cab8a9b3d8b8144876a972b71731712a5c98b264fa509715d499aacdc5daaa556b2286ca9aad22ab75a6b1f066f56909b50b1ca6ae5ce17aed14659943012c531978a8c7c58a027f1164ddbc4daeea70f)
(k 8 13 0x11747d392d3092aa2855577893b3e3e10767a2f27b98ef12a84c5ec68320e3ea62aa8405163dc9e3e16ab1335094e52131894bbd170af90c7d07532529e94f29b274658f0afb2adaaa89784a432f21290d4e3e5453510f5307d9390f5f83a8c137175088bb55293e917aa877d1ee657c60b9d1719e31d098ba0ec62ace745c357162f63e43d174255daaa6263090aae3e8ba0ea65bd0f63c77a1f5f12747d575351aec8ca5e28ea9c9d5654ca9d9454eca9cd8c31f0655cc797d3d6e13a344c1355565258e5caa727738d5136b92bec70acae53646b9cc78b1738b931ebeb71366a9515c89b63cbc9796f53878cd2d42eeca2caa0b3ca9ac59a608a0c049d2ed6b27191596da93c262eb3)))))
(br 149
(br 139
(br 147
(k 7 11 0x679c74126238d7d54d666bd254d1352adc665865b8ccf4d54d4ad9c2ce2d47f59cc6abb189d2e4ab16acba98255765b956c1718aea74527124faaac159ac4a98ada6aa3a9aa0b3c5caa6b15982ca9d2856655ac5c6cd)
(k 8 15 0x16917254c2dcfe5ab0d63551965d9062555912e4a87f2d56266a6caaa34b7618b759d1ca99865557357d5d55eb25743055671d65321876f2ab5d5ccf4ac9532d2ab96ac358858d56cd38ebe2349b136b32b35535eda2ed37555695bd242f4b14f9350fa26a9d31e622c6aa6bd254d15554ede336ae54ebb3d6188b0f2b516aaea744e936c15d8b3b0d9638cc72bab954c26cb7aecf46696b4d4d5670f089275862552f2aeaecf556255762ec5d9febe3668727aa4a543f8a14e89512e8744b0c669494aa7aab13d4aaec668a54aacd6e1aab7157a99c6b1aac4bd675c8af15eef2dd1222440a7542c312abb19a3c92a5bacd1a14acf4a4529429d2c6a983f93b7b58d86ab15ecb27a439314aaec1e495b6acd3709))
(br 135
(br 169
(k 8 13 0x284aed554e554ee6badc5b96a5ea7c2e4b15198e1424c87d48af4b14fb8c31cd527512609212554227473588acb1dce39d81534b1162689f458a853ebb0f649d3526dce2c44ddcc9aa735d26a815b8b897b895cc9ca6aa6a9f5d26a814facc77939a8a6a4bca49de953345a9026098ee2404d51c7395254f2a297a729ae0c38e72a7a93714393d1769e915574b39ca93511464fb4ca4db5355e93d5b48fb4c5ecd5324f4cd58d4f5b69ac3)
(br 151
(k 7 11 0xd52e45b9369d1626393acb1759ea6aa893d545aa0f6732b29ad8c4c8b767a6d72136cf29d8eb3142588b35c955c19154045cb3ee21624d9069d354b9438b15e89d2e532c309f5c9661229f17ca8d8c2d860d64671f4f6875e88d5884dd72509329f21d86e3)
(k 8 18 0x2aeadacca8ac44d6fa5a9765653558a749ca6ad5139526b29aa9ab90acacb39a8a9a5466b830b134ca32ed0e2ab394d5495364e18eb332ec607b59b1c5d966b94dd7c9a8b96989d658d318e4ea6ea35ddac4f5394d53a4e5aa2cd725453520d6328c5db4ed62744e9a651aeccb26a1ed724d53d6aacc5c966769aa4549ea457a33562e3afa7c6a972c189d2e44e98ebb2aa4f5aa4d53d5c98eb3afadc4b89aae4e326ad5ab9514d54db38a359c5d53a5badb592e267d94acd3d551462deb2aa8d0a0f51b38bb16f59a7ce4b1aceaeaaa132b72c6b9cdd67ac955b2cf49bd34a8aaa2a2872de9f35c195553413269304d723e6ba5487ac89517287b38a1264b95189b9099b3918e3e8c1aa9af4923269937312ce66cd6d6c3166aaa6a5467a30c4aa7ab3142bb63883272b36a84dcf4b110659aec9ca929ab0d72e7)))
(br 119
(br 97
(k 8 13 0xaad642f66e4e83f916895585bd2f9ba8e52b123e1cd652d49f53eaab928e5a66e98a8458947aca5e9ea6431d57b79312df3d4a89ba83855196f4f4b5aa7375245a6deabd1eb21fc50a249d97c24a794f4a8c74dcb9d5eb29e8a128cb7ac6abd653da98892aab91372dd3a991124ea865f390ae5bae62ab3747eb6504aca8355a782866e63aac9ca7b711395097258ca427a9caac83b78a38fa9e87b58b9112a1156b19788aa9297aac2c6aa9eca44fae21728b34d565553d94e1c4383faed15524c755ae24f6536f25357a3c84d38ae58c5756cbb5b850add5eb985bc7c7d554a137929275061a68b20c45946b99a641efc509a641e9c5d93a589bc41a1ed65cc90a7ad318e6aa5283a38509329d2c65f3f)
(br 85
(k 8 13 0x50549141c28fa506b2a30a3af6a298a54a88d74c555b7955accf4948b1af4b75393b2f0a3254afaaa9bcbcaccf56e26ea3112aca525ccbcaccf4ac912955e95f4bc41ca731d4c3e9295e9aea358c54c18d50fa6ae0ea620d53133472a6a34a8a30fb470c13e9ab5358c9c719466998e9ba929e955524d316e6aa0e8e284b9a0c35706b9a8cd3af8d51c6b72c65f2113a5d96338d2a18e9ba8eb226e4cd567a28e422ec71a544557358ce3518e34ad644893226662266ab3d1a721af8bb254abac6439154ad64356ab3da987f29cb71a6b1c7c6acf529316a78b7b1b8e5f39)
(k 7 11 0x5aa6caf0bd43cbc4e6528a89d6089d5aa7c4aa7a2553d3061212b594f6724e6a631c90ade8e14ebd2aeb70a15b9632107b21cb95185e9ed4e58d6f3997828672b9132509224bc50d4d1524672bd4fb8c31858cfd15487064e5213da8e454aca7b39a989ea7284a435f51c3e9469eab258d4d3ebb)))
(br 131
(k 8 14 0x4a55335c51d9c679cea3aa7550b9146bd14e51ad59ed31a6252a15550631d292754658dce07f31d8ca34f92919ed3a3aeca88b1575554de4e9a9357385dab77b11a9adbd5716327af8bd24228321b5b3c4a6429ed7d476984da4ea147c43d549390f73418a7129a8ac49ba929ec5434ebea8c24b78d7abce42f52a668a49f5013556327a9935167a8a6b831ae4387d9383ec9ee6d19a75f0d77692158d4d46ab282a38b92ec8919ab1908874a67e0b963e0ce754e72485391768aa7e226436b22a9f8a12ec8990d1c4e5214493b53698aac544c9730948412ab12264254d4613aa12e58f511025eb4d1a274bb28c3e9ae5089faac544e976276a269cfc4a5122847d5d840ca4b92ad632130673aa7394da6ac3)
(br 143
(br 159
(k 6 9 0x15f1939c255cea3adcd31632cdcea3aec51ac6a39572d4c728e325f5215d53d12e31dcfb3242b3a7b73a89a6c3)
(br 144
(k 7 13 0x59acea7aa6aaaac2aed7392baaad1c30ede506b22ae4e8d1559c8753b471aa68915eb1a08acdd4b4d74abaf693d568e54d579eadc083b5aaca3172b32e6c30abb5b8c5e99b3556f55d4e8230eb48bd18eabb9dd471d54aad768e11b6b1ab539ed44978b72acc3a383557d55d06a6d3)
(k 8 16 0x13aa989d55947718995985aaaece951535d8b52755627566b12a66793a5aa8c7194653458c64506faa9be4a9a64a8ae556cd2d25c96dac8aaae6a22d35331cb9a3833adeb92645e8d3b9aab599ec54979695568e3346aa8c2a6ab5199a698a9b1ca35bd7444aca4eda6820bd55b4c2a757be963b9aaab79e8978336e671aaed619aaba9d0497ace66969acd1c55aba4a953112ab5ecf6a30916669957505550d55a57358d47270e3a0aab514d5191667c8d35cd414657b2f55859dcd411c694d556e1724cd554114aaadcc4073ec29635ba3228e6b832aa5cc8da88b98c96728ccd9adad86505551877317393a6a2e6336b14e948a3245aa2d5738f16753d4d93a322ccc32ae6b83678d558c83252aca7ab3252c32edcf39)))
(k 6 9 0x54ca9c84a9ac44a9534d850a6266a54a3aa72141aacaab2c5d951678cf27467c852a1824eaa65ca44a3c8562b3))))))
(br 169
(br 113
(k 8 13 0x1515756355c123ab18ea3cf8abb1861aac9babce437891a391d13b395186a8fa91275624a84b20c2ac9bbdab747439575f55526c636ab5b97c9c6a8bb5e95b29c9b2ed62475250c75acbb9ad3c4d5163f8a14dcdd864e42428b2ee9f350b13eaaa48543374f93726b6b26ab5a2c92d6c9b499351629b05ed564e4dd6e5f0f2be5ba6e9484dac7374be1e1414f53646b0c2ceb6559762ecabafaf44aade2a1873d52541282a493d2ab414def69b1365dade422cb254c424643550b74d88940483558aadd569ad97651cbb65d24988cd2c64a2accb32ebba4859d5658c86ab4119b4d93c5c395712f5295ba2e5dd6353d2622a8d54535b589ed44d3135545277b22aa8a6b6b4588324434eab212aa8ec5450569a3a3a12241c86ab275595751c4e92b37058afe8e8745c90a2a17a4ac864eab1824851258add771f)
(k 8 15 0xaa90e51aac98aaa439469f1264e6f645529559394fd154d939575514feb72f0b79c85f9677324b6756e8e5acb9ad613e7f51ca7c5a2c9b125ac8478eebd13f719097ebb13e5547335d6f5b9b96b14e598f75b1869b97c3c275055297a6a894a249d619354a4659173f121aa943374982f62a454a790d1c9e99a51cdd57071465f909454c5907214995117b154865e27a82a24c14545094b21394b722a9f9934fe42931154fd4666a425cc3b97f8b49ded16166b709ba6b2149849c8494a8d6e5465e7b2422f473498224514a48350c85868bad93d15f210ee9ba4cb75d8a325e51af4d12cc5e9665199b2716715127aa8aaa85ae1f4d524d2223c36a2cd15dc85571f))
(br 173
(k 8 13 0x2ba72d5461a7c5ea44aeb0a4e8fe394d5518bd305222aec607353d7a619ec3faac9babce4a8aba5573e556af212529b8a3d55494f44f537bda6ca0a7b6d2dd35908a4d5c30cbd2deab378ac5c9e9552eeb19625cb3e6ea79612c3631df574f490cdc5ea928ca4339a384f966d357c8d24272967510a72c4b38c91a2cea25b18258b2c2c642485669b97c3caf8b35445e8b12f5674997890a2c9087b26e5eb3a396317a55ae7390f64d9575513629caf26d0e46490a5f5555d1dde5a4b3852c3d294d56655d6943d632ee624d52f57c58e6c90aaeab490b36092a2ab755f858d5642166b166d1c5892a66d362f27)
(k 8 15 0x9125427e722ab3949d362ab27091aace5572f17a60cabdad864c53593a9e4c5270cf98a6a938cf30c931268bd39319bdeca484db3cc398a7b8b0cd98dac5eb2e8e544a55549adac9b97c3c63d9ea389318ec333c9a9eed64d4a7b0c61927474587ca6b3917b1528f275595730d6b273475dc7c1ec912f66253535ab8c1525559ba5e334a0cdd298494925f418a95d09b2ecf65b99159d56c11572f0bb2ceaba4a5455972122ab58b364f17))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x400c000000000000000000000000000, 0x100e3210000000000000000000000000000) ∧
    ClosedState 0 238 (0x110040c001000000000000000000000000, 0xe7210002000000000000000000000000) ∧
    ClosedState 0 238 (0x110040c000000000000000000000000000, 0x10000e7210001000000000000000000000000) ∧
    ClosedState 0 238 (0x10040c000000000000000000000000000, 0x10010e7210001040000000000000000000000) :=
  ⟨(br 130
(br 96
(br 85
(br 158
(k 8 13 0x13311d49c5da3b1f44868a6a5d2c5b3510756898e50d4552d338b95128e7bd2d338e8c714b4ed662ed61a198199c5d3593c048eab24cc514d258c9d5213b813dd33266b4c9c68d1533312762a35551d2526b172a31d818cb34e4e364bb49d172b31d99d048baa681953505a62ba752a681a0c8da46c626e97c95274f85498669c7c2a5331b1a727aa93b22f1b5dc247b91b49d23287535e834aa52741d8e14e4e89d29d169296f23778a950d2547454c8e0739)
(br 147
(k 8 13 0x3bd6326b5314128b3977a2f4311d51c83a9ac628e8f265662ce762b6a3c5e86cb0a95998e68a3a8489ab66a28c8a9abab32cebd4d6731b09f54dce4e60e50c8f133318b93554c809624eb9caa921466b628f41a1947464a913a9998c5c9ac7d6647c9dc1c23e87175dccc4ce422cea69a9255545dd2c92d4c569475dd0dde1aa2b68b3b28b471da29e8e9ad4e3e50ca2a6aaaa3a9cd4e0e2f5358db4c2ecad51d1d1b355908a3d155d536321df19162a909d2c62e9aa66623bc4493ad513a76aa46cd0e7323)
(br 169
(k 8 17 0x1076ba3d0d3729ca1b649b92256a8eb11529accc97a6e166a929ed399bdc69c1c504efa895223e6a484a0a6b03a1a76176a918681977359989da6697a6aa751c9ac1da71f2669d9332a53677921514a0c0e871727626cd35466654490a12a8ced2fa2876af6a934d5128f439c82760ea1ce483d466b1b19641da61b29f2b6065463651cd92ee1253d0726e6cc0e72162acd449cab33534e672508755e869285daa4aba9699a666226ad9ac8768835d9b343266d34d6422a4a394750a4aef4d46cd0e73232f62cd6d4d87559501698f746d0747ea24e6871d)
(br 180
(k 8 13 0x10718634cc30d35d9876f31d458fa0f3b08f32cc390869c860e186b7c85458fd0c61a8ea0a6a4d62e494bf1557ba8f6728e8ca3a92d3e7651d1749445d19a3ac4d947e870314549507474999d84cc65519a8a92babd152c713a4ccd4a1a9f039cc6c8d9a22731b47eba504f718f1f2768ec6e4226cae96ba2ab3190d9a285edf54598a83438b8aca831706926672a8c6c5dc7e6a575395648ca6c98a72a9162ac8c75f4e24d9535123f35119a3d0e0733)
(br 26
(k 8 13 0x52c98a83091267698e2c52250db30308323d26808d55f6b240d354c9314055231db333161356468ca3b392a24d6322a6731b1a69da462ed793b4d98485724ca7134ed2c48cb648c9526cd46061b3518d95140480ab2a8b6440ea3311593662e8ed0667951319193b48e12545198d892cdd3b0b1a5aaea8cc46caa33581863d1458cd48ea6b01153311474ee066393b549b3511ee4d5326cd066631d032764ed4254c943bd331926a29ddf2313263c76737f)
(br 37
(k 8 13 0x11f41c69d2c69cec6cc8c48d3ba5bdc4be864be969dc2477a5e48d1d83ce48b8ef59d4f7b891588a3d0db223b8b31e3f0315241c8fd757a68a0650e2e484a1c0d176a95b50d07be88c9531f41d8f3314f979519d91954666465519a8a940e731b23ea593515263ce6364c4a3cd4a1ce60611ebb47d072c6a1c6c51db251d63039d827553312428dd0c56e42819df3b1b335103a3aae83ce64628640e628f8b29ab0327d1f190d198935a0a649096b4eea2216023de62a9306545eea5b648394f81ce6677f20e47e76a5a464ec90c8dee25e6aac3431a74b2473b848ef59d4f2331f13e61bb448aaeb1089216324db660648d35232476a33b2aa8fcbe3647d0748c8ca835d2864d9531723aaac0c909554651da8921aca637d2068bb546c952c722e63c6e6795)
(k 7 11 0x51d4b20e364ed51e073b23e366074315151676545199a8a1af4bda8aa92ccc79cc6c51477d2c699525bd5e6240cef9d9174851ba18d99a90728eef9cc8c22e8110653af49f31e3228b19404aba367ba3f51505b24c53240e7333)))))))
(br 97
(br 158
(k 7 12 0x27f712555d1633512ab8aba2766b590c78d850e2e8ed66670104ba9b4334e3e58e5e26e6e1426d2b35d2f64b0923a849554766741151ac89d23f695153284cc46c89f2bd122ec8da46b34e8af2dd32574bd50cb710336a6d4339)
(br 153
(k 8 15 0x564993644e83fd6c56a6c7b29eb2d2d8e8d81feb6565194d8f6a5b1c2ed6b48eb2d546f2a4b0ef26e62bc9358c9b217b3540dab9c984bc89ab66a24ed655745e98f454d6325e51998863c651da08ef18f5d11b63cd5039cdfca5889cd576658af2b49f5444793eef1fc8b8ca9b9b8bd2cd178d84f994919cd1b1b2273678ca63c10bd4d6326ca737fa289a936a109b5090ab3639dc9da9665976254ad26c9f63889a0e932edaa272ef4fd17139b7afb354e859936255632117b398d8ef1b49fa548baf45daaa9cd745da826ca7335a2da45988bcc54177865da458b65393bcac9fea2698a12745093a692c5412643664a91d666a2b6c745c50c1c92a3a90cdd3753)
(k 8 15 0x690967525e91a2f530fe852a69526412cea4d93f4850a44932b723620c4191e751148dade6a2b735117430ee496a7513891b4da84a1a465bc938dabc9c9595041c4795693f44ce64a5053997a62236ad29e9bc3c23d13399084493b394c646ed282989239089f04fdbe6a956c854e434352c8eced071354dc9d9cc4c5ea6b1ba890744d2304aa6e431badaec25642a09da486b61c4752542b47590a62792068dc644dd4554e42a0a26a2b128a5163659854d5d9ca6f1b6389bd4c55e862de771741ca29539c94f9d826f063d9de6f1b9092f2a72125f399ac04a28b7117438b9662b57a6396754ca8a6335878a9cc52f4dd358185bd14a8b645ba6a2a76969d053113ba298f199f838d45194d4a992ed3096b48bba9d0c3bad2a9cee4257555494a8d146cad2a8cd4a68ad9ac66371f)))
(br 88
(br 160
(k 7 10 0x3649ba8a8925e9d8a9c9e86cb126a397a9aa423649946566514d926a3a9224ec6437926a3a25773322ea989b2ce7625e8ba26e245ec647c54e87172a721a39438ec0c4f53e56976aa8ad4760617f5553e5693b5dd16663b44c9b2932de7f13)
(br 152
(k 7 12 0x11923aa924e991533c8a29eca7548a94c8a2dad438cccca19379988bccea6545459a822e8fa3a66bd0f2ad25642cb276998bd485351cd373c8a9a6a90c8c90a7f3b2464f936498f24a87b4eccd5248c4fe8b338caec2ba3245c45cec4d4f251d518c93361478659164da3cb493273a99471334faa4999b9192653b03)
(br 144
(k 8 13 0x4cc732244ed43d0b161cd4fafa3a464a9918aab54b48ef1b2d2549b35399acc9b8b73993f4495313e5715b750898da1f5f4767612a5495b51d1345153a1a6f5d15244d564655454ea3751224497a3a9234ad7666bb11b1ccf24096913f193884d1151217ca72bc8715253a249b2469da669f329355144f8ee45a247104f99552816687113e792255a48d3b4cd691dc8ca6e50e8b2715250d13534ab2c978a1a9e8f5ae7629ed546d37a38a3e5c9da3d6ba993b2a69ba7c912d2a9d1eba16ba8a8f191b3374bcb4aa743b09a111e8da6ea9d7d330f254abe6b03)
(k 8 12 0x5149ec0c4fcfc81881cbd474ef422770f24e9fa064ac4d1baf95e54d4599cd43b933b4859aa64e51c25552b3a985d966a99fa3a2a48e8b393a676916753133b4cfe7a4cccc933bcd7426cca4a9320ca99ccd166b0109f903baa04bdb094f51d795a4a3d86ba287033bc20522ab88da55b33fa68abcec99d1c57c99d1d7b5d266ef28e5d8d98d8b7898bb99cfea216351e068d8bb2751b99d74a393fb0a362fa8dccd3b699a850d7659c9c56ef22eecab4ccc9985dccd7b5d16628f335dbbc2ecad8d89b13abb99cd44d8bd27447cee39a542da25761dd2759cfe8b19))))
(br 91
(k 8 14 0x8fac67323e931de8fd0c2eaa6a5f458f8a2c7e8647e96d32129c8ee938a12649aa75ae133692129ccf441c9c499324e9dcbe6689d13f97a3a993995d2d2a2cfc4a92f214d5a627441a9c399271f127370952849341d0d761129cb546b893879072f1661cdae24e1e419ec44a724cc75371b1459a93912e4e5424cb649aa729fc04ed1aa8da8b1f5990f2728ea823db64638996c9354ecf45053aed13f41a02a8a831f4984d602769ac80a7a76a4c80a7a76d6d3646c9d0be4dcdc92a3a9a9359bd7c4ea6f1712a4d93750ced771323e2549ca74a3a7a8fb5ccd1424c93d4e9cd6647c2a99ab344d264fc328e74546c6b877578a1224e7372757723)
(br 94
(br 73
(k 8 14 0x8daed3328a4250247a364fb4c568f211e89abc9f4488da26b0d45439c9c4a9a4a9e9332476f226d55142fcdc4395f1b31e720e240bb48d8791c51e40a242bcf2449035190899c0d2345c9b9a65dc7e62a9145a0a62485313c9795453154932132ed1848dd4673352622849515a598e672226a1122b33c89f57c5993e50d0e124c887549fcbc91f4cd670735d13b99c5eca2368fd1d3b4bea223d1f12c47d1747a376923e479dd1319)
(k 8 14 0x27c47b2c99a2e4f8a13d840d151b35acc32d0634d162129ca44a128a9ca62991328159bb47b9a645d23102ed47d667f13e8184fbb596892a64f64627e6646443cd49aa328b13e23d1b91a5e838182849597a767b2769f24e8c8fe4f89531c8d66a712a449222269993991d4ce628423ea9286466f1535494e509338b889d4e467b0f227a795092a225094652213499cf4893485539a7c50e7623f539195189a1d1e2249115210e57a7d126513545c44c8cf648cde09e268ce694f8a9c8d1343a3c3095a5091948923449ce8a0c639cec51d3f3344c1cd3e26a2344c733d8c7239b8a19533d153455444488954c845087b9194743843aa6773910e3dc6636bb))
(br 115
(k 7 12 0x26a9d29c4f94e870a98ba640b217d1e98aa66629ea9a5a864cc99c5c4cd52c72828ca733589a4ca5927a190f49d39898a70f69d0639a91352c5b0963ba7a7b5483b9ed5b8ca4ca1a4e8ca644ee6a93a7e66b31213d88ca431b09d548af1cd2b3349849d3b331529aced3e23290c6ca1ced0ebb)
(br 118
(k 8 17 0x4951f18eac90234caeb29ed410a92792213c91b28f7170c741c4d9a7a7139134953121f21af85493c918b88f1cc9d31cde1dc73152818ee8f27453952c720466214ad1094894e699442d17484a04ae2a42bca790a4a98a14a1224812291f23f21a093726e3f26e5723e6f45cf753272b2931486a62a4f7232366393a13ab313653b1c90a72a9349091524ece4a24853140a832f185404a993a5e0a1a9cdd2f43c0cbafa3e6f2145e064952f04daeea7272a69b916adc0c8bb2e8626e599a69b22ecb1214c5598b93987aee6654c9faa73d152accd50925f41898b0a6ea7c844792543c8b4ece42b49d9ccc6469f09fcc8b258eba548a954d3fa291fac82ceba54d14ae959a2cd6021531b0efae95550e6a54c8d279c999164a2cd447d6653a066299)
(k 8 12 0x27c8913e9d1334f490a1d4e4ed3ed32068b0952a2a927e422a4a12751f152a1a33338189f2be269309f93a5e8391d2429324a8ea2444927332760606b49a9c49abca18da269b09d9ec9f8089f0f624b39466668fa7b2353881207470733da83174bca393999c8c4ce769f4e8a1a27012373d2463fa331f25ea989daa6c7b39414b87b5b541a39394654f3349acc50ca0d7676918acced230939d93e4e53191acea64249da6731504a2a67198b94748c3ca4c25526a8aa41d64626ca99d89f99a14a8a4642276a3a46932e244d23ac947a0a7c8d9599da1e7ebb))))))))
(br 84
(br 101
(br 85
(k 8 15 0xbd34c38dd43da148cd343d9a65ec9429f2f90a0e10aba9ee57c844d84b4ec9b7b87b4e93d2355f338b890d4ca9ca446aa72f147a2a528ccecaa966a1cf636465172428bd1c45ce223c9b429328127aa51333593c042caa2364894a47119e4227662089a39262254b1b41c52a6b2780ce454d2f90935939471bc4e9364267693a05358b899cdd4740c589124ec5e4649d3b48e0e9f22e4492625f1b2869ea3297a6b1714a9ac9e021ee7191227c828528f2508280ce6424f44e8c44cd438bc04d19887b9123497a4c92c25c8c449bc8b97a9309290946a53888b9ce7b92ca6a4a5f26c4953a44c9d028311799a4e525298d94d2e271126b14c6d24a436529aaab2989c48091246caf94a16424bc51d53998f72c65f0349c42a9a92a7b1b41ea21434de53214c6731d)
(br 94
(k 7 12 0x92c648c82ace54594919589c4810933091249562949551f48f127432f89cde47113e7d13e91a3ca3a5e9193e73d0e9e1124956294a3c91a366b1764fa728e9f45d9c64756294d0e764cd474a64f212261ee7649893978494e4719ee44d26712a9094a54a4ed2f3ed448ea4a979534be065153921e81a3c8191a4e24ca2ac62f31)
(br 82
(k 8 12 0x266a1c9d1313390c6c8d9399390743d1349cf73b2927c93349e624f5254d5b2ae93b4dc71112851375dc964284c5c599464b92129b51808e71126f9c94910b2118e3d9cf514e63a275072f20e93a6ea388b20c638b8d9224bb378e3273293dc8c718ae1c48f4e9315343c9c4486ba4ec95624052124e4d8ef315d9374a55e9f29a079a19947b3890f9284ce369ba525913a94a6f434c5762729292a389641be368ba3c8bcc58e44c9d22e91a2642a3d291172fa9e5b67689c6d6693)
(br 88
(k 8 15 0x2020fe40d0e921029fa8949546321fc80a068a6503912c80a05239091728723989f424c90c8d768d1179a84de1e8d379494c52111b0f919248d91952531349024d4a2aa3313e8bb43ca2c051a48c93d4ca4a6243ea33723a3fa664061f1b10f3d8fae30696919b5126b5d119a8d14434d2929884ed16022469d246654fa3a9904f51e5c5574f6866526a9d09eab8f67d8093d1559ad44458658d989a8c84254f6abcc61e1512aa3c544aa26cce57d0c46666465318ba069d26a9192327857c85314a6ae41c471bcf67d4f895242b4a6294aa27d8e9c44dd718b91749a4629c7b12324f063daaebba3897d4497c85318787d8e82bd5199a4e2bd5190994206427c88f20662949f48ca5298a753f25)
(k 7 13 0x2a2c72a29ecdd2923c80929989a4a8a028d22ea79369d92956a048da2e4050245e62991458086f4d4a3ab237a6a5f336a224f39216422150241d1722eb1907a78bb2fccc87a2f43102388b2a191f1b0d199a53134987f2729d13aad2ed3e1270120440cc532e7)))))
(br 94
(br 152
(k 7 13 0x123247455444e549d0851986f251d5543ea3214a4a8c6455a461175b52c9caadc67f22e6842b4c37921f5190a3240cd359469d3d238fa521464f95f0323eab99a4c27b3928e464ec1cd94499de9a98492a73514f606a723e8b94b22e1e11d27d1e71494998192191ac499a2e939219196548c911b4a7246836a90f49d1748d5a48c91dd46d929271c69ec8e72bb)
(br 140
(k 7 13 0x895745a47744ce4810e257672494aca8a71171aea8b3944c84474d538921204710e345568a3a5fa5127a3d764a2248d1c676926449c6735115e53a064955613b1175750d1e514fa7126489c953e14748ebb255d9518eac4b8b023333976925588ad49539a89391c49c8e2929f26d1f51291)
(br 148
(k 8 15 0x2248f36c6c6763ab2a6ad2923c691348cda2ace42b6369fd14448896a88931aa2abd5a23ea1e964a44c3507f43933578f4899548da274538d4444a3a28e4fd1410641368f3556a8a8afaaae348e95b52c43c6eaa54c9f9a9b44491f46cda34d155a0e3aade415621aaa267241d1f08b569eee310624c8f225a647444a0d571b286aac8ce3210348daad908ad496a220cad2668a812668d925a884f9c6422ac6aaec44ce24ca7e8ab109f13d4fe478d156348833e9b4ac9599e991aa9139a9567263455a88aa97655c6c9cc8e421064fb541a57671946ad1c644d2327d267112744d162ac5d9f63684ce68aa1)
(br 132
(k 6 10 0x524a3b0325191b2a7247cbba2a929124a51ca73de72a1149569251c9493092544c846a95a46c8fa5e8dab68aa4853c6c53c9e7228f1f29ca3aee4b511233d)
(br 144
(k 8 15 0x1c68d0351b4791767d4791a2124a810ce7b8f2a115f2b471b8ad21a6d49c6ba2b48d97b4df5271a2850c94ad1a6819c6b224ac8af34f145bcd0c38cde7243c9c95b23a4bb4b4899b549795eadbc8ad5a66a554712841a5c7799c8a72ec5d9db390bbba95f79a28a1b8d4515ba13b692611255f8fa3542eebb25bc90f47438cfa9f388bb62453b5525a4ac46991b43dc68190f1c6a99a71b28e9dc0f2234d0f46d0315a5d9a68792f4ee061c68712f8fabd3b8d86ef626ec49aa92aeca4a451d12643ab5ee47d0f0ad9d94755c0c55c6c309ee7688f49b4e9e4dc71c3d271064794f034fd449ba1e8e91b13b4bd0e48b8c2f922d326e2be8aa8c0d5a7245dac4718ce40d242e23dd2947baabb511c69b90359928af0d68f91ed315e4fc0c4fa3a1ad06ab3893734c53c0c83906ab26e4ddee8da1e24d5981b8e7289)
(k 6 10 0x1625e4b1aec94b8ab2b4cf42252224fa11c699a244ce4693d9493cf5433911b49e7228f1bb8861c087158d142c4e229eaab2238c6d279c86ac7d279e838c6e8b51))))))
(br 99
(br 137
(k 6 10 0x12997a76930fe2ca9cc6c9ca534b26d26e71ce9f24e9b893ad96b106e30aa43a4e36465394a6964dc9aab33f45d762529ca84b6aaf519dadc6cab21673d4d60227e9ac06724f6122dd2f27e52a5)
(br 129
(k 7 12 0x27321424419229ca4c2764dccd264e53ad524a8ca3e53d2676876a468e25f6323690d548f91fa7d1d0653c7f24e3a4f4ed4ce72ab2622ac87e44622369143c49c769e46d254743b637219ca944bca54da762669b29eb64ee9e4ec8f0d9999da9ea6c9da9e6e9f)
(k 8 14 0xa50a587cbc4fd4b5b94b1f27e27ca5a989f2dca5adc5c83aa60d58fa2e8d295664dd0f16e52c7c4fc1d464e52616e52c7c9fc5dc73b24e24e1e276ab2777b2628cd949d9565465f4f8f819eea9fe45658b86f51c485ce8d272930470c50aa6a4a9ca94838675449d8faac9ba0e9f5d876a1e9f22ea571ccc2dc87c88872deca9c917354a799a47cbe4ed4f4e4fab713bbd8b7a7a72a559887276a7841a3497254be20c474e54f3e9651074f4e50eb727621ef6a7838add3b4be72a5718b190e9dd94438e329d079dce42a96e7694a43ca8a94919d843adca571d3d262944a5ab651aa1c438c850152ce5362cd5313733092d8d278fa0c20e4e1071f2fd07bd86c4756647cbf41ea617d3b9994d21471418c4b3ab620d335f9a727b734963e9bd944d9335f93b83a6f3913a20c9d3b4932a897a0d39b995351d3b92d3d571b)))
(br 102
(k 8 14 0x13127c535255991b40c4ca4b235384ce8a98d347180898c9449636a728e1e28d171467b1bc535254994e51994539535143dc6d668d4892f45c4dc3ca69324d62e879194c64a90c0cbf87ba9a064a5472323294c4d3eb117e5389389b9c4be3e2ce46252a711a97c7c43d1a17d3b3b94593ace365453916649c6c9aca53789adc819035b4ca38cf6698352428ca627123698a334d8092526c46531a6932929f43dcae3fafc249313e4811948da694792acd2245c4951e4dc0c2652547c8c83abd3e13b2328ea99171b40c4991aaf28e24b1b93accb74192741c3588d1a4996c93a49c6cb293a94c8e72ab)
(br 91
(br 105
(k 7 14 0x276a1cbc26b3125244c85c72314b50c5dcee422974748c8ecee7e48c91a347b4be6b1f1474051da8a7236951344a89a23896c6db48872764388f7b13f4ee3ea194e8948c29d43bba3a9dce4809da47d2620d1f4487d53d3e424fc713442fece598aaa0cbb9fa345567ea79dc9f9024d6a268c9c9fcf68b1b05dd0d3ba293a4ec52d3c878dc3c948a2c667e4a66b13)
(k 8 14 0x27f1713744ac647d06499654e6871b13750e422147d50c8c2863e53cec46d375167e4e66b1325e20e2e2b63e21c4394aa3a727b13d4be2e9fa0c50cbe5ac2f9ee9e5ac7b9385f1f4a59dacc41aae36107472b53907b4088b90a62b3242ab21ea3919351473b46c8b89afc4a68a55a6e4a4ab9192927e195295d92737898a523a5f09e328f67d2269326ea189fd7d3b89aec5994341aae36d125e8b95b4bcab06f6353d2791939273232ee761763e68e9cd150f29f218da2645d430834756b3d976485572312956a724193920d1d599215d9571b139ba8da4e4bba4a3b3b2529cc4cbe2871f4bc47d4341c6c20dc620d572344d5e4bd174ec9c9261eca74196da1c6c94c4d0ed5))
(br 95
(br 85
(k 8 15 0x1534dc84a8a90c5d2f272242f7a994354cc65191f1ef174bdc73b1472ec9184a8a4a53193871252859089a9c476a53214c6732329e4da4e4ee3e3dd658b9214951f277177191f45c2762e93a3f7b595395d92957494a63452eb212633991ccc5169a3890a2771947d17b186cc7eaa4f43de2f6323e909218bd55061ee571ee6b1ee8f9fc3dcde40a46b18e923465219cc0c19d394756641d1f41a0624355918a99438b89b4ed2759d1ca513ab2aa6a6c8c4ea044e4a52056641a06484b355647a71089d2429cc8c8ea049ccd6e614d589391c94320c9747273351436c9755347158a7a4ec8c1c93a812a8854e42f95e4d8f79d90f53139819064b08b4191d4e5672716634692a8a121c6529ccf4de2cd3310e93d4d1724268cec99c8e4b1b)
(k 8 15 0x921251e9b94f4dc8fa292f94c84458f68125e2162e43c0425f454e6021c51925281059a5e8b90f472046f8dc04918fe5393a48e8a9ccc5f29911f71831aec49e36b323e205358db8d13206879d84e91b0143ca2a6e8d9bc2ee36515664ec8771d1c87898d3471a2a369bcd45352548a3a87a062e21c7b12911a4a9331b3dacc89a369b9783da450f40c3da1e5d54d4968e8eacc94a621948d9088cd1531ba8a2c6531a6a4abb91ac44e9624384e962bb999212c48726e3626e26e72361665195c4d9466112242aec8db9e764243d91c719cf4f13b39978e344c71e449ba377b236f78b9171bd1b1473b129849751c485909299c9ee4646d291a6425c6471c74f177231018d93a7192f94ce50ea5))
(br 104
(k 8 15 0x3794fa3a3aab049aaea22a31da3a1f03098a7d4655c8ca2a5227ea313226999315255d48425b068dd16462460fc5757eb2a39ec91a7ca3a1c479373b936939d8652a23292ad509351e66485494c6777511ba8a9298d3423c3ba4c91a24ca46c956249d23117848a3bbd1f41e4f3b24a8b89348d358fccc9d8472263e48e86225239bc6d56bb1234694e3f88ed3c4a68f234987911b4750f4792e24c973c93265234266467d589ce54c3dd4f97a768ba471b24a1fd0b295285ec6250c8e24e9f1b24e58e2e11c9b4ed4f8dccc418b1a3c0c49c8d56b3)
(k 8 15 0x9d0f72f121469314c94b230ed3dd012b89e9da914e51d404d64eaac43a464992741ca3a4c90a633b263235289cc8491be4a54f884a3291246478fa5151227d3b54e4a41c93bbe732111f315589fd14a2ca49c94984a44126612468e2cea614729123094667e46d07a4d44108a1de5750da46d54bcb4345309594748d91a3c90b55236348af4690b4515bc2aaaa2d26522aca3e4424e3e87dec9dbdc9fa88692449558c8421f47565c6a188bd953927e6647d1743e765155306fa2c5c4ea5258d252191cc5aa10a2491e8d0ca468a4c5d3b48eea48c47a347da687d92ac48b84ee7375216362432345e6e2154994a94918e39ba5245d1e9f1171071ba1899c5d1b9b88bccc5464b218faadb2bb))))))))
(br 78
(br 88
(br 168
(k 7 12 0x46d3d2c249099cd61ea3c94495224f467cd61ea3c0c46c9ac9ec216187cd4e29520e87a4e9f0ad4f63e938ad21e5dd1636f9056d265e5264a266ad26a409e63f3113e27d03266ef928505664fcfcef1464889751e670356903525ab1911393877ab4d5998ad0ca3dace3729)
(br 162
(k 7 13 0x46d4111ba499916f491164f967354cc049a8cc922abab46ac8c2455756c3e921f54921e8f89f91cd5333113e256d230824d2399a546599e8123646d7d5a6be0c3791de4fda6673526e918612466749568998fe95205496a89f2d35d122b48c3494cc642ee46938bb8d9814c4878bb938bb8dd8492131879ae615a4e2236bf21ec32dd32f91029f91b48e929a8997c827aaead7792344d3f29)
(k 8 13 0x4ce6a266ad26569a4a83192662d3353c8ad8c90f48c248f325a48c0cd491d2533311027c933c0933b4ca47c9499ea522c294a82812d33528ef917e679334f93f6b933a396987d264a5048db33492c2c6d1d552930f249354f49ac65293892928294cd4468fe5bd2532d916e9e8bf33c93a66bb099b0ad335171928e249ec230cb74ccf5f210e9923627e7cda64f3d80849d1f4cc068235c99aec3f94699e0c7b28f5719e5d93349d7e911c4998792466aa0a66335d)))
(br 80
(k 8 15 0x51515414e4678ef45d03618c32acb7639b4a88d0d75852a26174383075d0a6399278b72aeae4890324eb316f17a09642ad8e2dc7161a542cd9e5b94129d8e810999ec9ca4d6657836a6c8d09b3a91b356188da4ec745c4a4e292a733555892a733528e5753546e7287b1d175bb64273335993940ce31571b63892a528da6c99a52ef10faea8a2672346e73356194310f3dc8cc18f653c6d6e49424c391a64b5d10b4521e93a468dce576f9093236ab6388ba6c9ccd48ba35862ac93235762724a9668bc4c4e53d4a49e45cf653c6d6f01)
(br 76
(k 8 14 0x388a34116e30851a08611c599988ef489b41fc8d2dd27a0848e66625912243d2398d24659273bd7e5ba0436a6a2fd2244d1f49d4924f3514491a084a5419a91793aacb740b64939c69aa8a30cb79e8c32de52146bf2bcb730935604cd10f46da6b34894517e5996f354a50215aa3c7c5bc5e8230cb7266cd22e51d3387d146196e53a669e897cf53387a4f3998be408193b2cc32de2e27e6a30cb77c8a49f29a924a49f29ae0491599411b432e8a8152443d2744d1fcca8b356c8b727c54d3f8da26b39c857c5cbf26a236ab34cbf93acc45d1f9ab0c8dadebb011475f9665b917184913e502404812469211b55afc4fb2cb730e6a504592b2a0891a2ad3355259a12349145505315f9968184865ac2811355fa443dc48ccec66b927a3d045f96e61c06ba0a0e155d9facc98bbc55987030ef5596e61cd67319)
(br 108
(k 8 13 0x4953916e2de4a4293c2de7292e0d5713e248f9429e48924e1892a27cda9a84e55669166215565b9d4a52c8a54484993eb329c9aa9489893accb792859b2c8b429648928d043c8ab248a52ac5b91b5594a59226722cc9f112b713334912ab42c048d88dd45819a927a08bf2de8a106523b448f16a49234a52741aac59a941ac772091b38cfab72483daccbf24eab13eb71272dd3e27cd751cf7812a6978f64fd444f9aea3d064a13f411eca708227d0199aac55afc5995645e2671a36b742a0446d5648d9e5f99a07b22c9b67acc6698eab2bcc0afe4a1265599a4cd2344d9eb30691d63693a4a91afcaf9ca4411a44d2347d073ab0d4646cf924a4da32a1c0c3691bd0a661d48d0f68141cd45666a93c5d561f413c651ee3691be43e9123bc5c9f5b88d9b4772551727d5e71)
(br 72
(k 8 14 0x11b09238c6499a37690ea40ad2a4a6b8123643e7b711aa38d0481a4e1672f878e31565facc50dc6bb918b3292ada86bb8dce42cd07938ad1ab3d4d471a67318fa322cca1aed194d6375113d5f95e46c8dce498925761256745055926ad999318fb343794a49a6a15649d762e4f8e30815594b1b44d8e137395251923e29636f94d4aec5d7e43d13124ad5991727d9b0123e718a524e8caae3689881a2649e46b322ea49f2af6791b48c9da3691be45064e77a3246964955d89321c8da26e70420de91be4721cc57233491b4d251d2346902ab2924e4b240a957f09)
(k 8 15 0x53b1c5dc3c48d7684a8c5195e569c45290a2ee726a92928caf2b4e20e55928eac92c3faae698bb3d9bd351769328d4493a3623e8daeea22bcb30de9a926bbae99b011338fa1e66957849239c85194e579ec9caed9e1ecbb4f891ce54b3126294a822b2b2c9467d24b2ca4b2d06120a52ae3f0323287b4ce30a756a1f1ba88e329235c49216321af259ae055124f41ae81248559ccd29a287cb54a4a522af17526327ca1415a6ac64f9cc8c4611965047b5996e4913e12556cd236aca923c93f52489b1e3351135ac9357ca921c49ba4e858cd76028113e4a8ad40840a56a224e97c5e8257430d1467ce4cd14543c9cccd7627d5e43d5a11a52ce45bb54c247ccf236b7334e240d445b91f61884a72a298577417c813669c6d6e46d1f6190f46d1f5dbe4524d75b996618ab2bc61adeba66c5e0289))))))
(br 72
(br 102
(k 8 13 0x8f59a7c56923137332270115199be4a159b3ce715152423e028fbe449c85178d9513dca8d54a0a627ca33638188f99c20d336c8ea51d355388d26d1949c6d8e5452146440c055a1ef232330324293880c65ee1fc8d45c5c6c9f28cc7c1a9011d51a34c9ba987cce51993c6d66ab23e45d1f9f8524f33187856a248ba1f499089f484465ee3c9179face66137253e41566f18856d44b21368f2ae6b1923e26e2e4d6333128e2b431a891721818f9292574f94d7224fee24d6c3190997b8f245cc445a7f21918b89512ca6b19406264d5270b331c645383dc65668d0e64d5ee44a6e36b1)
(br 108
(k 8 15 0xfe4daccaf26691a7c45e6622e8fafcb381a464cc368eb5523c93c7c8ba8f432660e28d1d6aa4d63ec726a5564e23e86bb0da544ba3aace36ab15e2cc95156835d867acc59a3689b1cd2ababb9a83b92a4faec9cb4aae8813e50ab32365195648d1b5d98e4e1178da2645d2f25f0344da248d9eb318e49e2e46df24aa6abb3f88346a9426b1f1064e6671b5589f1564f9547f1f2a291347e829ca349b29ab0a4a9ccd57613646aed5e13e15557270853a9fc55a6d66a124e4d8a310347536a19239a93348e4eab5fa647c8814d459886c248c7d0ee8d2063a8f93e8d44a8869a22d320e63facc771f2ae9d440a927c9f64a1f4a4935b08845169a4d6c2350a0c5c935993e7cc957622691d848fa5e5264699d3455a669188189c959eb1)
(br 156
(k 8 14 0x5dbe50908d93e59d1c5583ba253d4fc8dc646d2333c59ccd2646cafa4ea1c8d7649c59c6d2314659b3c5857191bdc48d135791348d3e48c9bc6d5651aee12bd0a3a4725506ca46ea224abb448bd0bb3dd7a612d63e52649d255368f5117a51576892e25e92aed8493531c46926b380ab431aaec6d76236bb5385465f1b287237192344c479671b236525a6af9fc5f9c4aa9668d17a5d97f4317a638f733ca759c9e1218f1b12a9ac4e02a51c646606778a55991b24c8d9237bc2450491b8c93b295d76c657a991c638d8e6792328a63c6d7624e8db1c44a8ea8a7a679eebd8484d6262ae36c7808bb404639767522642a1)
(br 162
(br 140
(k 7 11 0x39c89a12cf1f238d32126993e6caa8838be512bd01e9fcef021a695a95021066c2204593e69a4c9f419d56485c63992340cad0851340a357e3127d0a41a451d8a82ad0fa38d1a995e81f48d1ad84a3d34a8ab59eb1)
(k 8 17 0x14ec71021353d46accaf2a267956bb2a268a545997663a846797646d3b638bb33cc233c9a5c467a0495a8ab4499ee5d8a314356d4cc693497a7698d9498a77514f5a64ed1343d17778cf2428da46bb469b708d1355a2edd42b5775f15a833faf4578855991748d1b5d8bb3452a2cc80aca9eaed42166cf22e8db8c9eaa22bca36a892bb5e88d12443d1749d7f4d58be445d624cd1b47c37a555d808bd2771b4c6121a72712a5e9631b7cda4127895042bda648d1b55c2446dc6f90d31fe127cc857a589011632126e8da4690c2493a468da42f95da24818b17c8bf5983dc936991a3fc2449be57a5053168a64698589773340cbe9374c6d649b8e2e2f45955b4cd63312cb0913333cbbb29129eb46462ec58be457cbb58c04809ee538ab5db4636404d11de3f9aa234923497a4ec46c8d7667ac64349))
(br 168
(br 140
(k 6 11 0x5daaccf4042ed5667be44beda206c29296b24c8dab5f2bd015d5f4cf1b1b0faae8f3614957a28e5746b6126689ab48da7e81d34a3c957e2c30344d9eb1)
(br 164
(k 6 8 0xe3202625a221ee340d632125e819a258c941036ac8562809a31d17a5d9f22b4a5808a9a4d2f39cab6893727aa738e131b)
(k 8 16 0x2f4cf4c50117ad10a1b3dc6156a6aa73d1aeaaa8f414d6061015daab4129b3d4d6662cd2f878b121ebd17b8923e8792ad52ea42899dd485a0ab6420552bd5626aab54e76bb2a655b4e4e54cab2ecd338c80a622e8e242ec431e0671e2458d34128cf42ab63a2675512655d3c93a6743055af4b1ba8ab255aa56c85358dbe438d5357e6e9f853c6ca1b4e5e1674727c63966ad17f558d5ad89f24e6e57585a1aee760ab8fc0c559aa47ea6d30818fa1ee3988978ad284a9a5ebdd9a4c287535352fd9a94a9abe679a68d9c78f1715d971699c7479288daac4a9f221561496baa515dc48a2a12c292af67a4bc679555d8cf7194728f5369c7c3555369c9c93a5f13a0c241566ab44848d1287129295b211aa5295af95d921589414f51d5a481a7a2b63af92d26a712568b192c8469a4e898ad90a7a2bb7192c257a89)))
(br 132
(k 8 16 0x2ed7a50d4b2114a296435d53456d5433cc72ed4a31caf2eda25ecc49d923247255f471a4692afb61989855b69244c89db585a0885a68cf38c5dc94568cfb0ad33128698d548ca634dc6984469435e9424dd435284910a38a94a1aeaaaa696915b711665d98f4d556625d4851665d98ea528493a069da26bda0bb433ca11eea395590a62d1598ab6389f33cab19e55c8531131919a29515e5392aa52625764aa0a857675292525314a96117667d2493d045db128ccc57a4ed3f50d47524698bd81a47316893b58531505436517124b492ab2146489d0576176b2c94679ef4911e4ed03559276ad057a890bb5593e344f9524b09f2a4894525665da144bd1bc4a4a49d43b0d754a12489a376126436abb255e8bb2363f91abd24e4db1d433d)
(k 8 14 0xc497b5d17a17b55c69844954a509d4aaabb0126aaa901aeac499abaa0a6a0c251db53ab442ce769fa8698abb010fe4d88b1371b5d99e585315eac4d2404404d2d11aa28f614c57a40d9eb13cda4495760fb7d1c4495e850aec68942bd2c6821767f26cd35a6aa890e32fc91a36bb206cf2821855d1f48d0572bdc6bd236bb33ec23519e56d335fc9562125c5abebaa6a5d662a0ac55b1902ccd2d10fe46a942ac5230ab6021a2bb2f5122ab5b247474cc559fc8d26c56c644655a929ae26c7f6a91baeaec7ba6657cfe5d51a494ad8caf4528d56247a48eea40d23aeb3d6349)))))))
(br 102
(br 80
(k 8 13 0x712269b206af206a7226999c61ed0226b134cd2394acc3891a554fa27d47a8a821c6568fb313c932485124948d042929327d242ad94ac42529322642589394051a243393895d2026d273214d88354521505394c441a724fca66ac3236e728234652909291271b2376d4d93323e92c0c92a1226e529cc6ea222c9f2ccd1267171064fc0e864948dd454108335db35926539246999392349b8dca66a13959c6c8bc8e4eab)
(br 76
(k 7 12 0x51d293bd0326aa2a06719ee712b2a4a6a2d3471135b9568327e52d111b49ef2b4a8a48c6cd169235d471ae56894568c4569842d8fe798c91b48cd13bc38ca391a269f94ac4568f74a56e1f3354252955a0481a529390320cad35d478f93927e2616e9f2b471d1cd78bd04246e329d1f1de4fca61207953be4b4cd6326887113e79206248c238935247493cab445d699a923689d434549128323c9f56331)
(br 88
(br 56
(k 7 13 0x8d9175d15b5126648ec256d54b48ada8cd4248c2a8cc412569809aea3d1443c87d5445d1e4251ea2d912e486d26924a4d662791511aea2aa3895a64292969a0a243b94111677d8525a387722e02116732ad5b19)
(br 146
(k 7 13 0x4a48d29294a04499e43d87f53a826bd1c8c86990a62948591213da822dc62d926729408a8c0c91cfd272ae3728e6cccc9996c7f3c9194a471c85129f0811f4d14869298c3c90a522a2a0c8512293292ae53cc4f2ad)
(br 86
(k 7 12 0x11e8dcd4691237c84f9bd472dd23909074ce6b2923644d1b2babe25e671926a98872ab9010d2aba8321a488da0e8b143405175750652811515263294871d453f46c2ba9283a2e4227e45c86828914955c4796c7f8c85b2a3331fe524d49ade4459866279)
(k 8 15 0x232a0a3438e62790fe0663240d1b28f237c8416c87f348a328e40d134fa028b206898ab919fcfa1f4652aa75104514687190f47cd5294c4f21b230a3c8711e46c2994a327d12e4d5456ca52811b28ca347790227db223689a6c8f27cb6879e443612a280a92127b49b2a8a7cd740632406621fc54632d743d014689f203192a3313c8479646926af908f8ca82d9236404d78c88b349196c9f48da6a6c94740632a4a345451e46c6c8fe8f8c861a3e62791a849d3e6f48cabd1cb79c6a98f9c0abaa8cd446951449034523e8ca933110d3446d2e1945947941448f243d014687f21c971214d6527ca3c4d91e46d2e8111e4b9e42051e598ee8db091b51501525414c69a49))))
(k 8 13 0x14f311c50119e4cc9493ca88e52629294aac3ca7cb780a040d6a5b3cb79095338d29a08aaa73212075119681d05f245c22d865bc8447a7e02890c722d6e202a327cab2c8ab3491325caf28c216361071b48df28188345aace20734dc6d1348ce71669f14d8086cd1d0134875404e2ab688a73c8b31a21ac936b93e4a5060e2a68c48b91b90a144980aac20e526c9f21364bc6d1380add020ee4fabc44e5248cc344e8a3e5178dadd128d))))
(br 66
(br 80
(br 132
(k 7 11 0x8d2949f59b4438cab5792338d66cf1363891a13e712428d26dda2ba4a6435558d0f7188d26d9e1c694bbc36a6d12c309f0eec37189f398c333c3fa7cae558d1243591a329b68f92549f49c8d226ef1fcf646d3b5393b44e82bb)
(k 8 15 0x20652c7129404808673246c91ca702236b723691aecc2f91662dc9f23576d12f248ec248d33ac8bb2ce0225f5d25f71254d1a892717644d670126691d642dc4ab0e3689a4f51a288dd84ae9022dda3510f73ad664a4dc5b8ff1f1672749420473599335dc4e820c7ccaa2a39d459a0ca9a4e999239faec9f94b6420c9b46d5648d6e294ab54d411ec9f5990f2861c8a2a0d558612ac48e49fdc4a2aa2515057640d3b38d332863dd3f5bc8c918c72dce23b501468bb3f966b215531e3691adccf1c6c307230a02579164ed239fa36bb7c8b3312409f2ef1c45d9ee398bb4fa6cf2266c338ca1b16a7c6c67987231c6998bb346362867796ec3346476d0cf31dc62de4648d762b49f246bb61d1448d9e4cd8e6887348c9f61df65213ebb23628e46b71461c8aa1b47727d6e4db0d1321))
(br 76
(k 6 9 0x30c3dc9329d6627d5e1371b48c8fa53135bb444c54117e8152c2426d2759881102bf55845d0225e9b68c6c409a3231668bc4d6e50586d9)
(br 74
(k 6 10 0xb3909f2812a2a089b2ee0284a247c8a0871ac9f21c8c32ecd30944ab424c49a469f5d88727d5e3e42369b2be868fa252106140c256ed1)
(k 8 16 0x15d0b3490fe4a4a341112283992ca930127a92a02a09412ca9261031c9c9b1fd6648d6ed10a0a53275992731ccf5589b1dca75ba045d94e2eca79486596ea7408cb2ecb7448c32acb321e2ae0632cf71cc898da6c4fd763dc6326d6655c9c619768d24631e367f077184810ee898d8ab4de46b76c88da7699b642ad962de3681226022bc4a666b328f0348c4d87126f162ccaf29a471b68c845d986164690591a642a09441dd765b985b22fc94a92b32bda243c9f408a4abb21125908e432e42688c35116e559c513090b3948b3a483cb2ca755e4230c7194e9f33d091014a5966796e252cb84a05f245cef1dea4d4455551b8a52ac8abb0cbb33cea528bb34c8477a2e81a922eccb40e43412323f96e5f6a21c47f2deaa5d4a1a0755a084a5866599e7184be490c0512ad))))
(br 108
(br 76
(k 7 11 0x45d3524eb310138902ab27a9aa8a27d0f4769294a82b111b5583ec749f2930f1d56228b351472726d66d115e59923518817689722c3a9fd622473545c48e6a46e868b28c8d86d349367f55afcb0a82588e245d03468519635f50cfe22ca31fd3611f80a82509b4919418fd74809069c93f459ab0c30e3622e4620c9b48d136888da2691a2d6625c7f0ab2ce3691a268b8b93eb7)
(br 80
(br 93
(k 8 17 0x31c8dcfc92c5c20e3689a4c7c9454f54d4962e48d3e891f21b6421b55122e6263e89d053d4a430d14ba1239ea52551d4949b494886c228a36c8436b1c9247d2329d8d23f4123e91d169a4fc8da1f219ca3420cea679624e5564f858c4cacc5d41499332361a89399545392c29c9b489b12a6ac29cd151a46d3927e90a726d113af95f4527e688d18b98e83226935bcd43d8aa236b72948baad062ac9f4788baac9f44891a2e5593e55092b0a726d0ee4f98f4546c9c5590f21f610d52526b398989f294ab7191722e41912b724639a4c448eaab8d9fc999a24596649d3f4860e49d334961e2dc3e4b39c91239a4e369b)
(k 8 14 0x8792344d9eb113644cfe44d535143faad2967acc4786d4584fabcb13c94613f2140c22c9f90a7e8bd0ca28452c55d5152a3a8db353884fc5ca313545dc65593540d1739a2d1a2cc9728c8b4db0c8b93e48d13518e346d133f92eb70fa468929d49b23535518bda9e931269b14a7f14b275989baaeada960ce6d20d37132273b09e1025d29475b684d93cda10e933fc6d6e24c9f539514d49b4ec8bccc2349b2788d1c94e26a830342329cda20cfe45c6d56c7))
(br 88
(br 56
(k 7 11 0x819dc8151c3b95168a420f5031d0794bc3c4f89b23c7227c8f2066ba3aa327857a3c9b20671a7eae28cf67d1ae0f3512c243eab21466eaa2a344f86f2dc4793e559542095f5d4589f3f88cd743d4b89f519d43a8af25c57cd44bd15ae4d52125c8b8793e95)
(br 146
(k 7 11 0x21e8eb0cbb34449936344f25189326c9728c79ba879aea04909495043cd46ea124791a4a8a42a4a06baa5157b09472dea209e23eae484413dd8428c9e26b03ab9472dcf751504aa43c8793c1c747478973289f832a6719ec3de4251e3357ae9d490aa224229cf9207536109b50c4b4920690d474a0b7b0a9240ea4a3b0a40a9259ba89f43c87a9c23c620c9d4c18f6ab966ba7d)
(br 166
(k 7 11 0x1495048c9173e51a3e89399185468f2108935127699943a885952481236320d78ba3452a06837529e49e7a476a240c4acfe338d103084939f4958c91f49e835d19e9393e6b91f48d7649c9fc648fd44fa3e46bd1c7caed1b45)
(k 8 15 0x5192e52a04aa943a483f996a28c9e451487c86aa48519a488b20e8fa1ef934503a8a82545410d7a0aab99045451ae25a0462204310d63b9644d0c9490cf40d45193ca34a2979346aaa48815c5551031d516a24749f8c9f487894e34f224269204795295149ca287a50d5d34b45b88c30e551aac85194a4fa0f2bb35ca7aaa9ea6b0f469212529ae949a8948ca835d3a8972941451c8625511b5150e615d92e95051d23a2a54775da1e8d129d284a28caa48457c66ba7512e49d4a2cc40a3cea469e443611279aa46528f250d454683fc8ca520479206a2a35aeaa96d5045bb5c50e2e83a46bba38bb2bb475543447a134412aca4af95d57cd5413a8a1df5554f45266a2948d9ee94c5a935d8791f41c5291a48d2b2726a9e88da288da4c6c2933548d2a48cee57d4981b5c23d4a4d4ea46c3c504ea46d571249))))
(br 82
(br 174
(k 6 9 0x1a48929260ca7a894454e1e1a6ea50c3998e79b08abd0d3b4ce4a1a43f96e899cc849a94d9396e2889b49c7f3493944d04292a0d854d495665596e81)
(k 8 13 0xb485ba04d1a8c94808822894152468d464a344a8a924114493891854d555a0a4280ce4144289a249c48309023ccd53d167938694d8843093540926c20c361545019c828851344938904218493610b7585015470a1a66a9ece44ba50409a351928a1b0aaac84909a22cd0325b095940468d469a1ee9fc85019c845ab29cc8422d66d12b2689445c529496c2a68959c98406b61496427906e345995647c90c5cb327c41be58627c7d20cb35d9492062ee3e8ba27410622ec22cc8c3064791aac321143908f950cc33946841994909f49b944688873b94e6108b8d89f9ba241846aa6a4a815b81ee426922428912408644858624af9237215d9848e96190a4a794d890c8d411495d891c8549618a72256f3718e525872f24244863c84f930ce4ff75))
(k 5 7 0x28a9babca711b225766754da38a1c6d06ab2469f)))))
(br 60
(br 156
(k 8 14 0x5952954490aa28d31a1e8578f46d6aa541d5299087f26d2798891b8ce227ca1966296c602ad2a280a3a2ce6a9e9016f47a26c8dd44d31a72707194a02476a20d24e3dc68e3634afa8693c0426c714063693d46eaaea94595591857a254ad0e3bab1a38a95f22aa9f2aaad17694a964217657a94a18d647ab6028905e95a61b8d09464e214ab3808c32944994e84a32bd98a64918e329cbb8d88daee4e31c4f9de3f936bb24ecf848c718e28e4e77af4c0893e34552366db0be65213f89acc4d62612643a6e3693b1e0214b7555477925e28c79a8aeb8f13791361694aaaaba1c975574d241cf7acc045d8a75758e75155e2b12aca24a787b29ec2ac8555842ee0e91d666a13677a4f8d17a6daaca642a1)
(br 132
(k 7 14 0xa8a3494aa226e6232d02252cf1fce2ad15a952522ca625d430c6b61494c2388d340a942c9020db254684faed2ad1252254a5288e2175251f238c8fac86d94ab46199e3285dcdce68d8ad94a964224aa7255a28913b61871b0e6230e4a44e521eca533c9f28cb33bc33c9f5d9564e2cc8db1c38cd215652bb3f8c725e90a536d19e6193d571ed362b294b0cc738a8430ce2409422cc46526bd25271b0e6299)
(br 80
(k 7 16 0x554b10d5aaabb012da1b6aaae9d4528fa574ea355252a80eb5d156c22aa5dba9aa92ee47213677a4f610db352ea6aa4b5d349315855127c3e8da2ea4abb2c29893ba8b5cadc48b331c2aaf5037931aaa83faee0220e87b0d031aa56b8ea21547f26cea1cc8f38ddb59176555512ea4a56a24c49aab08ad17a1ab12b0a9475c68b330caa19e61d8461ab4db29)
(br 104
(k 6 10 0x1612eb1b12450ebaa887daab54999968187b24e37690e292a248dac2248ef1fdaa92d24479aa1fc71b4a925e44fd451d2a258d54fa27d251c51a29c9f44af42ecaf6a8e295)
(br 88
(br 174
(k 7 14 0x8748c93202a32bca3a46cf2eca518646e928c9f4a1a6ea498b5255f879ae4912e24891d0f165e519ba8ef2473549c91d0d2f5793b4be936128e51c215e98646ce36bc7b2f43ad5d772507f2bd3e3e94a618a56790f2469f5e9c4a8957a19de24d47b4a92d5)
(br 30
(k 7 12 0x2f4bb25c292cf2a2cb328c33eac235075194bdc68a326d0f35f12491662048f8c861a2c9731821d164fb2ccf30d3611651b0dde32c5e99e8123c61ca45d9871b3fab42eec2126bb33ea219f75a4839aab544993e19e65a7d465545e9ab7541d1d4592e71)
(k 8 18 0x2467695729c9a2da231c75729c6aad23638b12b0a944f9aea4aa238901b09f4585aa67986752da32ccf0febdb08c332ea229c71584d5aa8a1ca56d14e1a94a2ccca11659b2ca1b3d1a1c4454757b6111a5e8d0a6683d0d6d6155ac4a4a6ad441b8d14371943ada8e24693d0cadceef24fca7a7e93d1ed256e320e36d61483a9f6114316b2be868fa99c61aec32eccb8d9ab692762f4cfa38d5ca9078ede519153a1a6e3567789a89012947d2349d9aebb1c6c32465291acf19e2f443611772507f659235d94748d9e12f46d0c7f5eab45db56924dca38ada8a92e32b638e7691d8662234bd1848d933a991b54cfb6907f56e664cd27a38d597de42ed1a3e88dadabbd0cef569ab49aadd4599ae878a8b54819c53e28c38c0451c3c9287d2a26538a7d9643c4fb2cb313f230814fc0d9e16501474d71d58655)))
(k 7 14 0x5452934294aa28d04f91b5980a5211b75a88a329cbaa344d9fc5e93e8b1493509f37a6b5118da8d67621d64aad0e230959545aa56a542c355c688daeca724ea20f55d3a8732ab1b80812e34568f652a50cb33d5a29d4a16665ab459a9602810e22ea4a5385d4953e1ccaaabb1b4a54a1cc8f286e31864f99e14d44a8d555a06997647a18c38f8d647ab60289))))))
(br 132
(br 76
(k 7 10 0x394641df29569c429e6229daa510659fc94a2d5a3b4891af295ea0428d7a0a394a2586a1041146625146a97a6d40844b0d42491033bd5a25549528f72529329d7a2aaad147d0acb7517b45a08ad2941fc72bd98852afc36a8abd2dd021318f8ef94b0c51af54261)
(br 80
(br 48
(k 7 14 0x67b8ca6a4a48e72bb0bd9c85e9a28d2943a8ad58539528971a15b1327256b0cda07f3bd7aad4e68a2ec9caf4c32aca411a1aa4aa6e34750835eb2298ce5762ec8b2949b2358631c77106bd1146d569a45297a5389320c4d91e41b064f2f4a711a7b5d861bbc9b4585e94e3daec499c6b73f861bbc9b2355e5111781890aee767185e966264e46797aad3688fa2f034ec4e57a4ac4e8a29c89aecab41)
(k 8 13 0x898938d92e235160b2731f546bd12559b442be462be26cf11a2351226d1624ccf13646a254646c7126d2ec32367191f38ca73a8a9c4c26d2653c6e52136931fc59b8ca79eb1c388bd4692a0fea51c48905d348fa44e944a0c73889c9a67a4e512a52829c9614e67a952a2449f6ba1214692ac32ba40b3cd10fe2371630ca3afaf68a38ccf17a5b9fc879062dc7f236c238bb45e99f3d11a89369241f495088b72cc51b0c53a82bb3a851c8c4994f1b16713083349454951a3eaec3a88b46b0e522ac8dadc24e268d9c6b31294988b71b0ca08b0a72bd3e4d14695f0fe5720cd21754d4e52abb236a79e86baeca0b0d1255))
(br 68
(k 8 15 0x11e92c84810a0aed395593943d2e4915e48ccb40d4e6104bc8d94953acd144b91e3d9089723c646422057b45a088b28c8b9c467aaa1a692ac8d333cb730e52564acc7d49557828c8a2dc529197591748138c848c861a272911f55782010e48232d024a461c7ce3413682dc8db88d24092746c2de87459486920692aac840a78daf4efb881ea8abd3be5232d0351061d0edaaa88fa4eef45c71a76a9c86ea1865bdb5553689dc7d1317717a2d04c2ad141a2838d867388a408f4c20d32123f413691730cbb6a8814845d96e5395e102ad4e47a615e8bb47da29504f174a3568a387a723e5414857616c7f12143d163b9745da1c56a72951e94d12f948e3a0ab5391c44a2045108156a73bd0e5a531ad28723889492a9a9cd7492a5)
(k 6 10 0x1446d1244992e611aa348a243cda29cc28d1553aa1e33c7f24a940a3a2b542de8b4d5d84d8c22aaecd2174a393652924a238a540e475237293692a1fc6152887d1c49a0c1e87f57492a5255a281))))
(br 54
(k 8 13 0x2522ce02ad05d4954e0828b5588faec6720cd7579251c53e5d45d8ab54eeb4126e55aa7590e23f91b5bd5434d870156a243e855975251c5120ab5d9a4248e2894ab44a0aaa33cbd1aac2928714971a30cea2ee0223c73164750ad61c06b25046196e6788b4fd7b8d1867510746d8667c06721af455046ba0235e8aa09247111b2af23619ae0d3351274598d8dd557b391c641d7615e2be47076196d15661d56376108d9fcb71c57a1368b61ab6525554116f592469d8bba2a83891ae4eeb2a0924505865b9275ece42dd87250bb778fe5bab512a1)
(br 80
(k 8 12 0x13b4cc4595f030afa398d4054741b8d230c326d6e5ec6c3a9752ea4abb0bba291b389552aac328daa2aa5de36c23bd1b16e148b3510522cd5430d165e863a34931fc5230cb731cb234d155b291615c66a92929094a1dc5794940e7722bc8b94d571a30cb71299aaf4aa17a5da2c5dbdc6197a5b8b75dc6c5b976afa2851d7699a3499a945db5a38e837911701bace4aaa82bca5224a4a1a5414a55a1dec32f67289)
(k 8 17 0x29416f494a55b0112e0f4210d71a5455b35c3a91abb51f4a43cd711abba281fc8b1aa048dba88e99cd71d42a95ea308f8788f8e8cf3aa2c3391632c9b8d9fc1ed865f9ae97388bb92841d1d4da2c7f25cd225c4da0665d1c22cfa4694511ba2b552abb0574588f3f92e22d46ad8c86b977a51165291a40e34514fad505923761c690716481a2ab425ca3318ee778a35e8579d483ab48dc751671948255aea39455da3b6107f4a4594668a0fe3d147454082ca336d0bb2ca33454a8d2ad06599e59ba8ab25a4ac424d5e5388f1c44ceeaaace52552871153475164a902ad80a245894a2ec3eaf4636c2a5949754969225512d1))))))))))))
(br 115
(br 137
(br 77
(br 89
(k 8 15 0x4bc97e6cafa4f2b079174da55e3b3b13a589214e7062c6da488b12767317eb59beae4ee2a2732f26a354bf97e6cc9916639a26acecb68caabd2c876f1628a93a22c36a75862529d4558e2c496a729d6a9ac9c941476964d52995836cd6a65048cdd499476761333b4761e4862e25290d2c4f91f3b13e57caebe26a6d4744e9225f073429224e9dc9aa56af978a54d4a0a5e9adac5789947d2c9acae4ecf141a1a96276561032929695d0457cd5a2103432bb4b5fbdc404cf978d52a66ad048ccd445542548a12a4e54252d49f4329368b92328aa045698640ca5325048a8e593ca49ac66be0f29f11a5b22c6719e6f0df53132469aa7b57d6c9ab064d49a836da32a82204c7489294855f43d17a988eb45090ca2d4f6a0ca49cc869617c672bc5a96cb28ba5a8ad9c86fadd8e5e93)
(br 80
(k 7 10 0x22a9ac044c9a34127697852b1e830925e16e61c066b3928a3b66e57e7657c832bd6d1ec919a96b4ed71245552b32b4e6832128227ece41857a7da22a4f7153278b9571ec809075526e2bef69da7cacce6421ee6a55c54ce51b454afc865729)
(br 71
(k 7 11 0xaf2651509940ab3571ed1d040ca45cd04da8eb1c27ccfaf84fc1c7293f5f2be5218ea92e63a13eb9a0c8496a4e4dd27808b1244b9202a9909435053719f3b8c8abc24abaa7452aea9c8440c9c408ca3de6c4cb2c195411ed26acd2e53170d294a322bc81809415c83918e651ed524645fc052335)
(br 62
(k 6 10 0x33d150d24693b292045796a8917e5aa445f9864ad6e9912b8c9072be4227caf95e4ccae52b1196638817b9da26652a9)
(br 53
(k 7 13 0xb72c4afb8abad123ac715f9dc846196e579295ccd4475722e55f1706aabcb768909345324d56526b5b23b512828ebdced272569ca545394863a4ed3f295c88bc652113f2958d9c68935394d1318b54de2e1b51d639392dc5889157b3c489aa2d4e640b448ba6a328e62dd02cd31d3f432a2a09359c93558a0231e1213967ae4af95e6aac64355)
(k 8 15 0xad91da8ae437abc48519a8ac42a642ed0a98e8c79167f56dca0fc44954549625ba053f2912158c542e5ca8e8b73a8b92d522f71391eeadc675e395624c8b154899344a92c4729325895265c18b1b68b13468210256bdc8cac6ae2728cb3c1ce2e4fbdd223dc6ac0480a32b12029c92d4e63b832025888dabad120501202b11cdb444884a25014089f252e55893229481549948ba6a4e49cd74816884eca4cf4058f412de18ec332d4b3f9ee31eb7571212c431906af6796745dee9123d0c31e122049920e4cac458aa65233c912c4a990891394c7153011415c92b5891b54ca45c95248ce45c9122e4b5489613556254c848f55))))))
(br 73
(br 69
(k 6 12 0x12903060259aca7210e8bc84acc04f228653352821e66a8ea535115b358fa59c645193e57891304d159aa452d5b29921554591f4ee52d37358755352926566b7)
(br 141
(k 6 8 0x16329094add524acd45466a4e457a0e528eb445095248a3a2a4b128653211514f5339aa3a047d9e3aa923e97a8652c7)
(br 61
(k 6 10 0x8159a347f09f9489d979378ed9d5d28a94b9446682918a1102a994c842ce322cd1a304cd54c5c4889d608b75094d26f174a55335)
(br 173
(k 6 9 0x16e771175496e46acc84afc1651247d2a3e87f4657e14a5947c7d419192a48d5996c31d5118248cd4e2354589548b98e718c8d14d56e2c51a6b)
(k 8 16 0x8b98e4e66a27cc7a89c44d58266c648d21eafa5e4866eb717b58d66133015a97e56921588b118f51388912b448ac4550f29ca52719a88bd0ca327c24642b11024893224562b38c87725458abe9ad9c9a9a29098f4324263d54afa6a7d23cfe166d1122b1469351379abdd511673d22ea69333310962ecea8ca552cb0feaf952a88a99a8d12cd5f2a5512dc5498335258791c551183352dcd618f1754463aa454cd4b632c4b16d350962d9fc2595143cb6a90d135adc9e1c47f2dcb12a494a6b0142431d5f4d6024a55284f14ca4d4d11da9aa462a63b210cf9ace509b68c718e711a263abe7f18f514d431e728eade8226a9d1528131c31d665f92c6898e1566a3891a6b1026a96d234b)))))
(br 89
(br 84
(k 6 8 0x8117294902204c2f7252409aa60bb46a88d2a95a2352e4a5029d1339aa7aa88914ae424ae324ae52b1)
(br 91
(k 7 12 0xd129a91d7491c84afcd468aba3066b5b22a57521aba1e487062ce730e6a30fa4292c97aee5559fb39ae3e64c9ca8eb73b0d64e5461ad2f4b13a20c977b89758d4b12e2bad89531c4aa144e9dc9f2524e98e971324f92e4e9cc4bd2cd72b12a518611d50a4d53a7b09560856c05021a52946562344618e7530de5ecad328b)
(br 70
(k 7 11 0x952949d202990c784a444893e4c88152a027b82a9235b2529ad14948979ccbd3ad127245e12808d531d2920642a1122958d63d9da52d2b7b89ccac6b22e7b4eae48088b2751594848d163225c8b24642b1)
(k 8 13 0x26491254a31628f13a9f20247d3a505633b0992c5464bd2c40921349213c89d9c8b1286520eaa8a44ed122b109f1a6729d5c82053ad113ac117a4053e911213c95faca52b12969d89195ae4c73507b679153a96213a58a94459bc9cc8c5ccd6ba129be97495916ad9bc4e96323296afab73535935283091154b60284a64b92024fca50224284ae4378a19189d9a89f40ca45e9aa2449d4fce4aa4d44ca049a902659ec408f791a6b4b26b2b31c9c7ba2a4d53a274c140827c8e31c5c2ceabd668b2b4c847a8abd13a9f28a994884ca4495ab6f73b44ca521d4699aa75721458bd742468b351464b92245c844e9164b84cd14b948cad6319))))
(br 81
(br 69
(k 6 9 0x274812a293a2484a4493a644a6a2939299aa8480935396522469d9e47293f2922642b12029ca121da58af4871633b908b12b466a0652a926e4d6d64d521918b3dbc9ad6e7719)
(br 61
(k 6 11 0x914e5190d61de3e3e94216e6b1dece1fca9aeb44469528c919544a994b949ba669c939a0a3a9188cd06d64a54148e9659c9f266772fe7721079275a24890141c831dd421ee611fd5335)
(br 157
(k 7 13 0x1094e4a8953294642e4bf2c45a97e5898e864695247c3bd6d6ed12728c8a1d9da2ae87696f29a9af423c409accb449294653ac710147a3e5084f1035359c9f31c4897215d6263a1850af4bf2c51a59d373dc80a731f5b8b18c8b11224fa72f72731f4cd53212a24e85c953af3288cac4a9272a1b688e93f214e476962a95e92113b394652335)
(k 8 12 0x23b213449bcd490a6a484d126f3513d9c4868255d3791a3a2e66a9f121938bd8c9214d56e772829aa3aa6b1c8e94a4692915b014085ac0512287092b4bf489192d4bd3453213e87b448c89d94cd41e53e48c85621517b9132920248ac552cb123b8aba2335d5e8a8a3329728cd88161ca45ba3341638b1272d113ab99a88d1192a6ba4a6a6bd1192a652e520228a819495350d19a0b1c5c96254cd4b75b0fe54cc72997e17a63b3c47d7a7f26a298fea2ccd1e234475024ac8447642bd202a0a468eb445ca0268cd480b1cd626b014e5091632116254ca5963948ea46a0c855d1caa8cd43b65269d6b9ae8ca08b92a66b67151b799e8fd4c67b1cb74b))))
(br 97
(k 8 15 0x94a0290a0425f7b3da56ad979a5d64a5081808a184840ca5091425cc86be8d08b958a5252a1909215e85e94b414a58e16a58a5458a5c95a748fa94fe2f45656250ca539143214051b5112e15e4ba564225441a062e5e883638a5ab4952644a93a4ca1c832bc4094baca5cc62f42562e4257a1ad8f4b29b1b106258d68dd6cfe484bd24256d4b84c5c50b1d1b4311da095394894a2e561169723a9590adc4e84ec05126089d5c84eace3ecad624a4af2e491903172f499881b38813ecad331913a5292113b1912e4eca56223c952758225ca51064e5ca9d5c880aab215052908b4ece54335)
(k 8 14 0x1634311a4cd544c9f44e86354cfe26a9d2958e8712a4e88ca45172328125562162bd2648d204589125b1335887f4cd023dd334692c4c91a7b548a94243dc054a8f09ad9d5556895a749523291232995893511e6f2aa478fa815494a8b1430963d9fd6a1ad5522e9ad0d5a528f72752954a5c4251e2743f91a815694a2747f549414644c953454a44d6028ca529d242879324d6668f21e3f87f2a60e209414a53b99a05629f))))))
(br 141
(br 77
(k 8 14 0x49b2c409da1cc39286a4db48e906651ed27292864b4b3cc6b6121a1a4e52bb1630b554d0e5217f63091589534398848976aad0e42f70ad4ae5215b29a894324e8e24248d0d315dc64a590e4aa429e849d1d3d538951db4d27b17143a8a7b3b12a5fd1d7624cbf15a4cb2cbf97e62d451c84497639cc84ce1c5fa435f556da57d4b32d0ca1aa651d862a499285275b94c2413b47495355886b1f54e30d764ed25848e522ca99c8d547535186257535895353d1c9a94e475355dd46421c46d162909dc90a0495ac6a9a2c41a862b6a649aa65307093a19434ad864f53a3454e256c32429eaa2cb07353b4562277434ac05f49d9d4ba1b2c1956da193d95b0d770f02bda2991a2a194883122938e91907f72ca56315)
(br 97
(k 8 13 0x126ad88f99d0c668ad2bcf24283fafc8323d3b1927251e3246853a889721c93a193d0cda3c7c769764ecad0612aed4cc4f55190a6259e32b1139a19319a921a8a331f47849916b1275970f11e4a6564a642242b1304b9126a10bb9089d948a19c9c448562639a85cd9d3d0da4852a4857a48502711325c840ca5215898e861624a5432146c1c9b8cb23e8616e54e86890bfa3a5e7f14a938f8ed2953a47c9ea3e83d0d375d95f0a1264e2468ff4317a63a435117eb794c24609325092b4c495ca56315)
(br 93
(k 8 14 0x121196b117a9513fa189d49afc2d56250943908b12a4a198898d6ccb4ac959214189356d7f437cc5c8e95196891514cb9a891a6b434cd1f26aafa8747143a3a6b5190822d2254afc52e6a5ea3ac12e4a3c8672242a9242a10f25a93a2872354ac653070911fd4a28e911c454d451a949514a441cbfa1d9d0e50d1f2a751322575535564644d1ca2aab29908a4ad27f22e48d7a912a649a872116ea1d16960fe48d2263cc4b6abb212a2a3d245e9f246d152a15350e76a3af42858f4d1425c92154ca67b0911f32eee294b124c8f94b65ddcbe4f4b1162953991f2a6a74ac8398b41d0d0e2a71f08d53b2d439dc3c449225085eca56315)
(br 85
(k 8 12 0xb117f2948428654a4e522434399be412b634189ad8d22277515254d27743568cb95c648fa664ec9dd1d3da492d4745566a8ebe6a224c9a8a1ddcafa3ac4a79089ab667321c31916a9ddcaf2a73b9c92b0c68b8872be57432422b5633310e48487bb95e9dd4c5fa4e530714318f4d0c72f25f538f8bd485533b4a9a9e8e28eed5367a56c4493d4ed0c9ed8c50d6e52d0250d5ba3d4c2febea39538fa0eada4e53090d12c6a9c25195e8d1264a194951272c18e895c6449ca56315)
(k 7 13 0xa91532926349153211623891a54be44994e5492b0e64091e9158c644855f468a527490ac66a0939497d3b549792a62a46b49d9c41ae699ac755a8c1c549828c84b4ed2324c45d1d3d5393a1cc8c8bdd0d67a39214c67a50d331cea28f23290a4c1cc93a8a2d630f12e4993a5294e2b4a7126a994a7b091324ad6211eb1938b146853af468ac6a315)))))
(br 145
(br 97
(k 7 12 0x173210b18aca450a43092f6a992110e57cae0e4850f8b92912abb84890c1c949da5dc251a42484c5cff432729893d908b1304b9242a12724f642712428d8392d4850f8bcd4419534fcb31774714b7caa69f96690ca61242458ca5218aadc3367e90a8a16695ac4515295997a95a662a23ea3a661319)
(br 81
(k 8 15 0x12935494d64930b315b5ecddee4dca7ab6b36794f56e5253d375dc9c4ddee768cd4ed6d1379cdee3e47c93d3d374c652a914f4ee3e47d4f4de52b727628a9caf5da2fd5b4ec56b2e522ee43d6c43d2c59cee3e243a11729bdd54929e43a0d774324247c9dcf443a776d5493b5b854eb6b3242cb9393b27acb53c9cc7e6a10647a7d5329e9391f4f676b3a1c3c122bdae88119e91a4a425e4a6ab31f9f866cfd21177457cc64484d15f89f54eb23452617a57b449693d90ac4b927290a866a4a4344f76353c9ea52871294593f3b5484fddcaf16c57d2cbb2724f53f3ba1c1c132d1166a125ab1938bd2245ea642457a1773f598bb90ac6321a2992c468a856f15)
(br 101
(k 7 12 0x3e4b1129aa88f2761e8ba1221f4713a8ba0f3d21329c4aa4346922c6525149d8789d4dd2984c9cbc85153358a752959848ac4a727c58acd1e2f48119e99849214fc58d15f31912113b7913b558384eccc4ecf61f3527e8c89ed145167a8f2761e52cbb2aea2ca61343)
(br 89
(k 8 13 0x12d2f429c9d2c5a3490b72a5434d68a29c9347cc4ad93dac93ba5a5f390a97685dd0c5dd3e7a53e8f21126528c14c9394a44857ea9468a990f4ea8b1f2774729f295b89d5cd4f1ee5da535b9395b25247d2d3b17248a4e5491abba1c244a49491eb64a4aa91c57a569da9663a192718d0f9a8f9145a1c24a1c851a304d1122bf54c5c2e4e5ae94753c4ed3b5b50e922fd2f5667e908609734548422cbb56ae2b1c262e2fdf3192e62ed6ba7ab649d1a30412741565825fa644591e55d334e9655668a94ac63251494a2c8ea52852756f15)
(k 7 13 0x358fa5163eaa943350a190a52a92524a65aa28af68d8f4ac9f9cd0ca18b1284a9948bf4dd43908a998820c93a1afdf317090a8abf7cc6460a821ac8341cbf11aa79094317e4aa42a911ab92868a17f274645faa45fd0d2214e52952bf25217d27a3c8494d64a4d2cff0912b29e421cea6162d51ce8a27d724ec3c449225551f588b749d4315)))))
(br 149
(br 97
(k 8 15 0x4d53b332ce439624a672545879096d5449c9338758e8a0fe4b96743a5846aac9953667011324683fac6a25bc545650216281565f215fbe8ea50929516ce2d4cd515f343534a195380d5e66204a59689b8ac5c485424ec9926b01304546b29ea6af914260b1d3a4d4a8a3e99c649dc8459ce5722e481284466b3171332f1875ff062c63e47c9b5dcec589424c9734d09752533589425ccd68a1fc8b116b31327ca7290a0c4d5f29ca424e5215d8813fa6ea70f1022a7214a921458871b4a9a8a952f44ba044e8814c8834b98e8654d454cd2d4e66a0812e68f21469014a53908b40c853707)
(br 89
(br 138
(k 6 11 0x1512035913b8c93251d1f45eb22768ec9d17c5aacc713b4bd175e88ca924cced2f45d62466b34512f51d6e4dd4c5249958a2f29)
(k 8 14 0x1291f327156132d513254aae4f1d11a13ab72359f3994527e9cca496d4ec633c54aac99938d09334554e771f13a948c72ac7318f634ee3e2c541939332f458a425ec9df31915b58e3258e863049d9a9434d69633eb19365f286af0d14da7eae465311824d6ba2c5414d68b0113da2be64e13a50e8b194c529292a998e559353053a2c6c7acf43a296a54c04a2be66626ca93de5b172a24be422665a4be722c552142cf3b4bb6396556458d34ab9214aa7a16e65205633b1594a93358cd44d49b6793553cbe8a12d588b14b52a9ecec515623c92b17099d15623ca7a4acd453a6a929518c9459ccbd3a26a7cd454909158c6497ce447d3d9da5f215c92d4d49abe47c8794bcb168d4496a0256d3368d249ea5f392ea36abea49f297c86a70f))
(br 101
(k 7 10 0x10f22f532c645ea67308d4d4e643ec6a7ccca29f29ca4254e521cc9accece7d28a233454a6c65152999917a9cc44cd7354e4260d7354e2e34494ac62a87d548e94549e3252d3319359d3b809f3458b85db1c4d8b14f8b15dd161f43)
(br 93
(k 8 12 0x83b0483a1ed531c8a89b8b83fd660e45d1541ce76321eafa8e4550f45d4262c94a84fa45eaa23f0113d9ac3c90c1d15b98a2ab2954f45162ef7b1a0c5d4ba9dca720e3e26c838b8bd2c5298a9353e41f4a19dc84b3aaa50ce61f5311f8089ea0cf98b8b18a9474a47f2da8d28e94aa4928e657cd60e13b35163271cc9ad3e1f3323a21c7f2a6838f8f98c9451ee8324ea5a8a9b8b831a1d1f09daca7a8318e9b8789d2fac5aacd526a9ca43451aa5eca60f43)
(k 8 14 0xa3a772704d9074393c741fc97a18c62c49539a66234a5d0c60cccd654d3353897a42c7305071f0a949d8e6084cd9a5ec7df319063c06663949d406868f831d8d4354d361830113520582f741c5c90a7228e96a7383418286a2afc8539a98bda961627f47ce643936296cf57c852d4e68616ba8c7d292a32128629e2c252cd5896a4d582731299a88d2a64292abe67070a75e9da8ba5e8e8a726ec629d072529ba9897a2ebd1331d4a50651d294766715)))))
(br 153
(br 93
(k 8 15 0xb917b59c9f55cd435686a88ab9ad1c27e862e537356a34113e54ca4306f2b393950aa32545455c9aacccbb393b276cb232b3ad8bf9b97d2845aacccba18adabeb327a6596359d0df22a490a5343242a0a5335838afa362b171172ce864a53b0cb2ceb6a1c5ca0c651d80859ac4a18ac9c141acdd5438c859d0ca09354648d2a6d69ca86ab0d59ccecb6a6aa1d3602274aca5b012b3214e456d6b9a917a1d060e8ac7c5a9599ca2a2e519153354b9466728a9e6ea56d012b319354b926b4554ea2514b960860a545ca8d3d1aa5cac65a25af912a32d1f589471927a51ce53b0f)
(br 97
(k 7 14 0x41a3ab1aab431614bd578c91a59d5b9a89ea74c116a60a3cb30b53595659d2c4e98259d6c8c91acba1c0446c545d5438c88d29b3509aa74c155a76a6d4426a9d3055645cb3a58aca0cb3add0e024662b1f08fa2eab56e8655492d1d399a92146c1c59d0719b4f5acf626b672cd170b159a2eb7a3c8ba6a9d16650e2f45659af62d1f53c59a5c53e328f28e7627b01167394c6970f)
(br 89
(k 8 14 0x135b9a872726a50e4f1d28628663938ab4ed524e4bf46c7c589825f97350d5b2b66397af99393b304c71724ed8e5ebe63f1928a94a6230494aa4b98e894aaec61732723494aa6aa28b35063b9a86adc9c506baa2c642468a8d3222adee1e4b14ed965aaa602514adc9cadd7caaac7437cc5c9794f06f0646458aa48d4989526b3d0be53acf2f18ea284acd53acb3d9754bc9792e4f4f653539d791e4654f7347c4a9469e9634f9d84d5f3515250111aa1953394c6962fb27272a925e50e2e2b3499dc66b70f0bad267628b3b5063e59455a7665a3f414752993894ac51b15)
(k 8 13 0x2c5594d454c744ea4254c6480aaac58a2c051dbb8ad47456963018c83e526bb92c50eee5f4ed521815155d80a3b772033b9a92115af91cab48ada2c051546c5c90921549554945569f219a8a999e94c86a307156478ada86ab2868f27c94a6b210a1ab4b1a0c642949f90a6b1d808ed1469bae6addac27e9f478ac9c4055a608935889ea7d1524d8e13545d63612776f478bd535352a296873c5a7ab1a285894b5916260cd53b0f))))
(br 157
(br 97
(k 8 14 0x2ea4696f511124e977431327cc645be7250cb34d68a2976d90c045451a2cd215bc548cadec1a8e16d59add192e25ae42ae975a9d44db8da8ecd63e31d532daab88ca3b7b31cd68f2a6d785dc86daaba6c479362c6ea52ace861636127445d159654cbdaa63d91945a3c50a2a4e88b58accb7b2e9f0f23e23a63a19294951d4d97a274952f66b0728622a80a6d432828edf5025ec8d17680c64a291f90d0eb223487a4343528a2c066b17)
(br 93
(k 8 17 0x143474a9a925ec244dc5459a8650e3a137370913e5212a546bf146a9b2ca48c75f997431755254aa3ace1228c90c0459be63217eadd4c58942a328eb38ac9caca8e5b815a8d5350f162a671166a995951aa4b1946a9c9ca9946b70a32cd7aa0d0eea2878b26aac9b51d80858c04f98c8c72acacd04baac51d8ac7c68d5b5f93649c36a929ba98a90a5adc9cada3f194d56632c55afc3e68a526129b212b3a1c5c9a91747c47d1a73b18ac94a8d1f24aa6ca923f35519454b539a1c1c8fa0e244a928496a6a9d26a5887722d52d5121aca969e962b931649d15466e6ada3f455987714a4da3ec72ba4252d90a924b66ab319683a7d462a29e93aa2a8d071471f2ea52a4e0de52b1d466bd4f4facc8b93e6596d2458e9ba19274b535286ada6ca70dac58aec8515bac7ea70f)
(k 8 12 0x203214751522b372329a9192a5355988d27a59aa6a61ef215747bd5c7bd1687172c649454a6b2951929a9c1ca2aa628f169b9174068626b615155311f8b2334321337679194555350c84a2ab3ad8b350c59c568f27059c0547538695898e27a98a6a4f65a51ec2b10a8af48db7c548c91a9a95151d3db0a9d1e232b1233354e8589cc9a94bc5935bfab6b329a2929ec85629aa8c26ab367a7a11e9f26ab358d0e8b0f)))
(br 161
(br 101
(k 8 15 0x546422b6132f0c30cf752a6949294d559b09e4e5306024f45d9dac7ca4c5a526bc5fb0aa7019f8e5554bb2ea6092f72a7f01a2898a6eed25f3d0e24d953291f2526ce3aaee120b5a5a42abca44c4679cb214091e4855752e536119a57557d9aef53122689829287326ece66d15ef172aa4c53d2bb412ea97c6494c849fa931d808ab4a53754ca0daca098f94a04a0a9613271594d59e51d51589351123a926a51275491254522bb63935125a3a6a51c96cf551b0ac51e25eb156496a8e67a7b354e892a7b1719eac97a33d514f5632f1774d2be8ba9a67cd68b0f)
(k 8 17 0xc72ce8f11ea8a7a5ed9e23a9cbe4e54d4b32025ed9f992a659ebcca4b467c86da54c9aa3ab3aba6c5094a4e91d5b49e99444962631b4954daec8e8cab68655b4c65b55725c935991f4b16f58d5627e8dad921516962ea159ac9eab290a0d764fc55977098c86392a5157abb52e1e121b7ac6ab0f9aca42bb1596390659d6c68d8f7caba909674b80c7c9e8c11064f1778316152db423d375780881136b1126acbe4306025dc868a56c9ea6e7e47d012524f52944acb59089a59365da4c5da3e2ee7aa58493d27b4b136bb87c5c2ecab388559c490a3a8ba6cda1ad471364eaecab3191f475171375d9564dc852a21296aad5b08990a2e9b408ab56d7b07))
(k 7 11 0x166252b354e4228c3b91eb9a6f53102b384c9c4785f469529a8a94d452ae6adc9d664048d4d58624cf766cbb05f7359d37a9c5c90b0651537c9946b18c5c8525a9c1c2c66245d61479354e8bb6392f49c2759ea3cd68b0f))))))))
(br 106
(br 137
(br 148
(br 162
(k 8 15 0xd12644f89f468c72f51217b41112d15c84dcacbd4cc2426cad5c8592e57110657a03792ce3ed554258c8416612465324d54226a919268dacc4d493cfa36bb236bf689855c477a36d109fb68f695cd5629d12324da216e59c84d15082cd4650cad723452b4ca1431e5a4ed2f8d88908326d1227d76498a326c93cf9ac2ae24ef27649c6da255446d3b5bab45ad6e91a7697ce438c9d9ca672b1269f5082dd5a8daec5d851a0c8d2156e5eb8c5ba464f9fc638bb3d91b5ea4e42224bd2744e9329f4ad62a9)
(br 156
(k 7 11 0x1129094ad112d68a8208d9e88daaa6a7990ae43465a9915e694298ff8daa857ade7a2e40ff8daa8c6e067b213ca844c8bb1acef46da250a74a9a6a6394b4dc49dac4993f532b72330e91a973b1469bcbda247452d375ba473d16f55908b710699af4639665bab42aa345ba7542a9)
(br 144
(k 8 15 0x46cbd26a2a86d1855a529592b31d4d53d33ac387b2f57f50d5746cfe59d33add54f226ca5186a342ae49e92d56a562f4a3127a50cfc38a63fe3459cb6aa4044fcb53d0bd2e4528ea25d299d61c7fc68ad96d54f24f48dd550aa11464391e2ed2613f352d33d27a1ed5796d8496d645e92b12a5b553cac42dd5a2b53e53d5329f4b2aea9a97695663a2b49f13b4fdc66a093bd9eea7c7477a7d2b9e89b16eef14f5b93e91ab454d5f5bc6eaaa9)
(k 7 14 0x17b4113e4588b959416397a891a52149d8b97a5b55526e56992c2276cab6885a6b445ba762dcef2b6961de56c5d3b998589429f938689624ad42b716250cee3618e7114b35a36d184aa48ba6a2a58e4d41acef41a3a5683fadcc738aa45c4a98e906568e299b08b9a082369dadd5a31d3ea95085baa55309d4fcd5622a44d8a326c9d35a36bb0d68e976830553bd52428ef4ea7da32d))))
(br 156
(k 8 16 0x306306eec3142b7183530c16187f152e33dcbb5baa62e4d1678a92a661b0519276a9b44723449b790da2feba6885995e795093b13e99276a1608b3b5227d42af54d3b48c048c9722e542689534ecd12e52254d942a6322e24cb0c38cf743933534ed822ec2659f534eda29d0d1ae85f976d12e4c1312acc86de28e7e1b57560c991473b2765d8c32fcbb27dc69e9deee4f487b069dddc608932eda31f24251cfd6e38c689728cd953d26a3469b5b9382dd4669bdc9f91e50aaae347eae4fd2b34467c85199bc8c52ac2a09354893247d3d4cda213257c7c4fbdc9dccc5bcf58216f213045ba771f0bb5bcf53354c749aa3a2cb355ca3253d552aeaaa376b1a2225735b4ee3e24451926275664db4519122b9679714767a2e519998d11a34d122254d14ed044d96f592b628656554a14dcd6032f)
(br 140
(k 8 15 0x12fb8ac34d0e24c92340d64ba92a4e97259d4323d124cd04b391eb7af25353580935ad9352b29ada57599b04ba8c12e45d95a15f61564f227d82b19ac842b6bb13e57ccd8250ca31593b4892dece59a869f23d721273333d324d427cb39aa4233d0279266c11331fca39aa5e9d58cb42e4b1378bf4cccf2c50220289304b92c56e2dce34cccfb582ed63210c24c8bb2dc87b3d629d2f213abbad84fc5cc7998775fe02c19a92b27c71d6ccf91d1453e5a584e24085bcb56229f3b48cb329e4fade42535454ec4f8b3791764be562249b4fd9c9193e8f7184fa2f354ed232cee3143b09024ecb32de42ed316b3a8659ac6b616527e6b174bc224ad2e49b4fcee66a9)
(br 160
(k 8 13 0x404b113ad1256919234be5a928872d29ed7cbd9a8b18eb043a8ad4794a509a15e4da5e45dcf50a26a8ea479726a8e97991df4ad488a2a45a21ee9f21426abb4fa4496a4a9aa8582b9076da53a4b49d6892b246bb07238c945554323d371d60a2442868cd53a9684f92295cd458c75829924259889304b92cb8b2cb552ce562866f09b40e842bb6593df4555c61434aa26028facab716e5548f2ce4e1776723ebe47e86a58b85daab1f2ba9fa57832875b2ba9fa57659192755d3f1454fe0267dc5630cf56ece59cae5f09)
(br 144
(br 145
(k 7 10 0xc108f1d6baaaa442b7351633d10f4f9775d07f5887f50983553cde465c69206f22869bd54bcd174224469147a19e89a902478fe791469158ae4aa8abacdda2ec9dbb6b62f335555c61775d5544998c8b97b819e88f25424c954ae7ab358aa44eef2304d1284ea304a9588bd1d53b718a12c59e0b767de4752c6b759)
(br 157
(k 7 12 0x910f3790911e54258da457d431a67b122935d92b2b56ea907950962286b98d6bb2b553592b25c93d2c5522e4a936857576f733c4897b6f2024fd6750cb35dd6c54cf6be99cd42dd438498b1b5754ced2162ad5c937244ad27d53171a23043bcf2b1b48bc963612e258cf5725ed4f2c29abdcb4ccc1aef247a8659cf5531d)
(k 8 14 0x4fa145ba5460a04d109b27d27aeaaa912baaa93d14250efb55bc9e4ae9764895a34491848569a4b12869be84bfe24f36906f29576205a1aa8459769f34258d572a4f5454fcafcdc9ed0ee2b90a2e44f7ae8d6aa8bb31d22568e316eed1c73d2c53ea929ea994f19f4b2be67d4eba9e8c1102a12ba96ac6aa62476a7ac13445562e67ac42c62e4395a87ae269b480cfaec04ed508cf5895320287b3da2790794faa6c1ac9555145c555679c65dde40fe9f3c899a7d22b113e246bb3d5c82ed2256aab172d22eef2286bb29f0f7690f589559eadc8b89a2ecb7768a9a6d6250d559ea7d533503f84a96d55624f5a20cf3cac434d353cb06d215e4fb040d6cf3cac467a66d1ac89f3dc47922cf19e28d86304914fccc38b1aba9432dd0b3d5c97b3dc9329e4fdee50cb39eadc2ddda59e6643cb79ea7d531d)))
(k 8 13 0x2d263aae5566e55e9aa5c5c4fd82b09a3231a6584d1afa873b13b26d9f2f2a69f84db3e5f2515259854cfe9a2a65667ec15848f99ed19194347c5496e2eebf2d167554b3b8ad32b16f4d8a95da3e26d9e584c171cde2e5849dc7c9d8b34db3e5f452d2a69755a6b213a995644cab215b4af32995653b5d9a98922e9dda5591692762e9dd767a25650d5f16f6929b619bc5c59a2f3b09da4ca35b8d12551aa19434dcbc30982488c11825fa4732124992a6c1accd430c894eed2accf68b01))))))
(br 131
(br 97
(k 8 13 0x4952930440aa294cb50911fb3ab22ce9d9aa026085da3e893055923f6784a54405294e9414a65a45c3792729848b3cb4c140496c252a494a1c7d1d4a6b2872122e65227602bf0b996941285514053a45c96a674160cf44a542408ad10295252a1358a13a88509b5c9e4578551c48d4584a916d31167126cf22349b42a841ccc722e6a91a059e136a527a9aa5426d2a42b04458794fae5762a2a5254813049aa461cc7994a852721)
(br 77
(k 7 11 0x13313b2d4d4a0a13250b18b85cac460a4e6b2113b16341609431734790c749da8e2e490b1c50e3ac155cac5f97293a4a33d2549e6a2e4bf948c18eb4c378f611254942c730556212c12fd0e2a699aac7b21e762048eb0444b1d271b2c62be862966652c41a872b4ed3367895d1c6993b31d0c4a99e4ad438ba0d0e121afd0c9b8cd96d5f4de873b26f334f93324a8eced26bb)
(br 105
(k 8 14 0x90a4aaf04892aaf29e429284bcf53f2432b1765fcb46793a53c950f4712146d25a385f95f21496a6932a63592a43aac808a12e2b99082be4260a4ea62eca74b52b46d25182930b990b3e8e122bb12254c84a0b0493c0557350ab608a72ac935495180855b06831d2662a4bd5585ea4c5eaaea617a5da4c5eaac27a7e3bc8ba18bb958bf50555a9a1e8f2912d84881306920954492bb2c2455b0682287791d45dd6cbb95ea7d1c5f4a1bc9553accc50d726094229d533d90824d5250c865323)
(br 93
(br 153
(k 6 11 0x159605612769293d5654b296acb466b511435566a545f3492764ee7b010689629d172c19a94396d04a0a8e27ca98b8a927d1751ccf9a8f92e55949c9aa4ea991c842e57e2a5622d33515154d564329)
(br 145
(k 7 11 0x12750cbd45d2b122b0be4609f25e446d548ea6a96d0da34925a2fc9388954ac68b2928655d4593d0467a522e67a184cf13eb94f4e24a53d2aa6b9c66a27c94a7b3514f4593f433f87353d3517343469432875b4a4a1cf64e50cbc8c258d1ca1af258d6c5784e12a3bb5c5593f4352863498a3a3c9558cf427c93c99557c94f2bd2745ca55321)
(k 8 13 0x24cb3d7cb189ea6a7322565a1c5c35c872262e9fac62458358d260bd45a2eab1162fece93a1d1c9a93527ebe26e9fb19631f4afa8e67a2e33ee6b1d55064842ac83b592dc1b3c21d5621d3f5f10e55a13172e6b59211164f94c90a0d5747a1cac3b4a5939414951a1a29d4b4c19a8a945cafa6e9f17e14a9faf9cec64fcc723494aa460ca6ad88dbe6e7354989eaac2782f9aeab45a2e8726a9f0cf45d164f53e530c72fc5fa2d5643c6b8d75f2fd0e096aca6a6b25a474f98c2950e4252d5586b23d3e732368e8c78fa4e873b)))
(k 8 12 0x4eafc972bc57c8c45d5e5fa1c545432355e52d1ecf10e56cd62e4f651d2395a7c48c875f92145d2357943243352348f67890ae415b58cd642bd202c14fa2c2435351df24967630457ea652d9f219a88da97218e860a7c9aabc9a91abf91a4c9a8b13e44898254cd6422a3412aaa3cf52d1224e95260cd63e4ec9f2b64a4b55105cd053da3a87218e89ea67174ec173775164335054cf6422e4a9a8c744e90a54d43af84cafcb12f6aa50d3396ca636494a1d049aa4b5d14184909214a994d145f9632d11da0b04285721d5822bd9e2854e2f4c14985ca44389224aaa563219192750c90a66515334e99eb10a98f942484b1a1ae44a55229e12bd212a5a7a90b1c8b9272a458d0e3a133419a92191b0656ab)))))
(br 135
(br 151
(k 8 13 0x17e51b8cd32428198ec314e14f674dda62fd37618a8cc430ece4e5af552a33d59c6ccdaa6498a91ac90a8e4629cb31ada65755345dc638c49ace375b13359a0648cb1a4c53946877194338c4e8fe43926519aca192d8630e374b099dcd5b50d662cca7698b32fd873b0b908760860a1d0639a9dc613a8d2a46897a6313acf1514f5ae12ec63984ea9c979dadc54d63258e69da7d6619e832cc9f0e6b1a76304b943a7aa7698a109941b3c4396633d07012633d10ae36189128450c849ca6290a32cf0b7599870127280a633d38c4eac5472b)
(br 142
(k 8 14 0x9926ab11324f94758a2e45cc7b3a6ac115996ad2a8aa4ac94f2c238ce22c2a8d0d55bc9e450cf3595893713f4326ecf26a5e4b1aaac2acd1c4ee9ea1d441a4f26092242cf5724dc34ec2acd3c53ec2acaab4716646d762cd6234d4f3d143bd84f61d472de9e4fd4553210a7ace8e1224a973792a67a0a1aa5773b13f3346ea2d11628c8d1ac9322ed1f4cc29e42b4cf4bd947a793f5154cc44a92e254892454e2453e484c113e915c8913053213ebb6896710e4a9a298d64459768dcf42ed828d93b2dea34b29e9b859aeca7a38bb9ec855339)
(br 145
(br 152
(k 7 12 0xaaaa4752b6a399f790bb359356086b152bb6885d94ea990cf44d4cf486f22ecc34e835a42b32ecc39ed2c13ea724c9d33d6633d86424c13449eab2a95da544e582688c134532bf09d688bd48933424d14c9424f53354a8c4e94625ac1ac95f2651f22f474cc4fb8cd092dafa66bb28d52b1)
(k 8 14 0x514509a2accb4ac97e3454630451b447cabb61a2a4b090a91d467de45c952b1ae8bb2c4e333e8a2fcc12ec49d47c5b8ccf2c6c2162aed1eb2153610a92c5775d56ce3162a2ac22ecb1acd1e9e5655d958a956456686a59c75b29e7194e58d1cac962cfaa86b97a5852a48aeca70afac4a13cde46784f9d4bd33d4e4d562b9069d0d1b5d9c64ecbd5398b2875f58aa67b2109daecb754861be5325c8c097a5fbe44cae52229c9d2e5425649ad2c96a6a950959aa06bf60852cbf1e53ab31899ea964ceb2bb19e4493a49d4ea3688a3aece333c2eebe5e99f3d2b32b1c667d564339))
(br 139
(k 8 14 0x52cd72fc4fa2c11b398d645a1c630915894a7b5f81ee42b9242bd4fb8c2c6569d8adb8cafc6c4acacada068d8952c6569d91f223044a9632d1f28c973452e9212150927a4aa74e62af3104aa666227632c10b198aa4a2c26ca4cd2b4ed3eb328a988812864260862e8650ea68b24298c6c9ecadc613b52e87216789ac05092971927b314eb0c9e88749e8e9b921a9898a1cb29132717273172c3a1890cf5374b535165a1cc636404f91631927a58cc65623c47986a99678b1665fa966d14390a628cdd67626a96c6454cc666bb)
(br 154
(br 150
(k 6 10 0x13aa112a4e95954d44b08b913a99b898227c4fb0439a9e4fa74a958c64a3aa6af86d2f2a8a0d5fb595328aa7d0d762c46d57e7721142254bf13aa8d65833912b5995f20c4fccd76d1)
(br 78
(k 7 12 0x15917693a36f9058e66b24c953312b27c8b5c04992a4c114667ac63252e634525617654ac4c18c8991a6a938ccf51e636912a46da225699aed1b488bcab3010834cd76d13c8b710e212b49dcc4d154d442375f5d9862375f13e67ccd2a304d118268c7d25ac8c32dd7e133014645db45462dd194944cc6e9739)
(k 8 12 0x41a84d12c450962250f9508a120572551a2588a15cd14103795c9b42e6a2285195a4a89577a4ed1b68467a0c2eda68dd7eba2e4da28468951405bd50954569724c9b44c859c05425c9a35d9c9e45a6322867217351143392a91b4eda11424092a8314b9cab25cd7c99d289512aa727c499725393e99369211427d0399cab2952044fa6423d665dac68ac114f90a7246cc729cd327ab28bba794b9ca4e8e1aea59629ec6c9e9632b5b8a314ed340c564a3769b45653d5d93d539034ad1b58d7c58a6449cce762ed2b49d3b176b92869da56872953ea91464399e4f8c147d25498a9a667b5ac57e433b4ada68d8368a3af86d57d333dceca1a6e8fb3c47d378da4c9ba5653a7d7691)))
(br 157
(k 8 14 0x2eccf27c679864f97447d864cf1e8118630c9f5984fd0c4faccc34cd77470cf27d661029d6189d2a58713ea735c95a9ea1d5c90a3f475dd645c8baabf394f52d4c5335d845aed861a68da5a4c456286632b88fa7a63ba8a7afaed0e29cbb4fa945d8bb6dcda27b214c52d1771b466ea2f4b34c91b28b194b666932569e856716afa67514265a2a4ef0b1a8cae322848f1475d4f5451766994654cd32cca33d881284c16199f8b0b0ab34f5485d966a9aea8a6d14a408bb4888524479509691e49158983750d68d8a723cb35dd7e422656114b549735112b5d972913042a6ba244c1bac8672ed)
(k 8 14 0x4cd4b1aeb3a6f2b5dc4ba6e4fae22b4a12e4ea5edac17b6b95adc4c53d176aad14b1dad839592ba59394f53160c95dae8629e66cf286a588ca6229cd79cdd52d5542dd3a429533d95d7c99a566386f2050e4ce6e24293d142ee869bcb5392573d5b890d153d4e44dda681a66a1cb59e14b9cc6c67a7a9bc848da672d49d4c244c19ca324ac848bb5150942b0c849454250a48b3c4f5524ad0ab72725465b537cd3447d76262968b393aec9ea4e56e5b5369921464adcb60614e1a3435dce45d89353cb63612d5da554b9992116ed30c190a5b0313d4652d495168d933a5b0c46e5a9295b52d1b9ea66b32662458e59820d0eafaa44790691304b190aeddb47)))))))
(br 132
(br 139
(br 165
(k 6 10 0x28b2d4bd370b729587430b761cecb1adaaa9556b8bf24eb335eb6186bb15661d5687232922ee8a556531b28219ea9dd4619672f50e8a5d543b489b286bb52541488c32ceaf2b)
(br 151
(k 6 9 0x2a67693a9494381a6ca195b4a6362836354d4395aac8d8c755c7925656b30b347ccf4091f4a56e50d4ac3)
(br 74
(k 7 14 0x3046196e50d455065693a63013b4226d2639233f96b48d47a29454c54148aec96a624b557a086323cd1246a3aee8b1f091719da3b51f3f93a24576bf26eb8a62a4a820e475204af93693a4491aa6ba2ee5a38d011868b211224f9419588b26e98a56c32ce02768ed15371d1ca2c053a122ed286b717e6196747122a55d8bb2dc8d2a63f6708f9ed6e419164d85fcec516868fc8c919072b5d8bf2f556f7)
(k 8 14 0x1955c686286bb9dd84be9db4950454abf2d16e26f7b4d8a9aed295493735ebe625295c68745152c1aae2ed2257c5dd0ef280840ab4bd2868fae4eb5d0814889fa4f7d24ea1e571a4fd43bc8a1ae4d11c6a994d54276b74f906458b740d361375b47d3b0a948cac4aed2909315052222cbda2d0d7652454d544dd6d1f1165e9532b55bdc4d9034ed5656d432873b5d837906bb2ae562ec5d9725bb8c5b902c31ae175371b909a15d43dd7d4927cbaabea491b4ec719af2ba99494acd723e86bb16e4f8bb31a6d0317325e8e4051f40b0ece871165d92227ea6c9c94a6e8dad9378184597622d22e323e4eb0e8614a4c93a831562629945ab4a28febb2ca3093a919185293156b8d290ab4889152936bb26294a7636274a5264405164eab493936912ea50d19a4aee76bf))))
(br 141
(k 8 15 0x9324a93a728724a9cc7c69906a19865b926bb2424388749a9c4dc53e575d9096752e7252cb59769fc868aed23e4fe422ed1f4a91fa58a5aeca73b68f53167439474a969516962ce9528b4b76d34529262a5438f8c7a4c56976a55aea22cc5d94e871769330e8e29d4b2629518b5d55fae943a2c85db3b1665d8b34fe8e24545a58adaed47524768eb5d14f55909373b45157653d1c90b8d2b2309b29ebe2632b31eaa274792e4995f8d12ca346aaa6da495aa62fda345a5842ae4afaa46887f29d722dcab28aa1dec4996e559af4f48d535590ca459986558c32d66894aab4494d545951dc596a2a6a8a8d28eb9a97534995d2449cb0531173517685794ac315e9b1a2ab145429a2409454cace0215ea5d255d23f6511fa991b454e852d1c9190149acc43a6c52a3e2968eab5389b52e532f)
(br 145
(br 129
(k 6 12 0x1dc76ab68fcdc7b91267a3f571674711e5f9662ac7baf9fc4c9124884897244d053953549b686bbdd473b6be8d2826094767c649ba567693a2463ea9)
(k 8 13 0xaac849bd2453cac4f89512ac125aaeaaaa92e642304b92268a4ac90c9c4fd0c4f97a8d1434c4c6a6aa522bb0a0d25535e8a99088d2dca995aaca18b75495b4dd435e8b91aea92464250c8b4ee7e50ca92de56a31222a6569f87928251e629920426662a0a4455e929facd7e204c1506b22446b1e4358f2b30f2a90f32ba5845902c111a0ff434653eb915a91286aa89327e7655a52a990848982504c12cd0c6b1824ad02b30ed276928c947a7a3c4ad824c9227d4ab8c408abd0cbdade822a52250cb7089a0a62bdae8950994adec5c8bd40a8c28d53311529112ac1958b92dc2652b2b1464aacc989593dd4ba0af6a6232146892e56f412445e952c19f8a315624546a915659d0da31f))
(br 143
(br 151
(k 7 12 0x2debed44a19522cea34b286548b9224d12a6a2ab14615146b3c359464aadd6646498df446d0429d72632832915252ea2a1b44a1a95572b048abd5d15f21a59219d89715e519bc25512609294ed52b714e9494aab958a5a0cb3166a7a9b4cb2818c792952b2b14ba8c0cbd4496b608bd2cd7250d32c3)
(k 8 13 0x12b286b709fa55125cb0c244b995ab6a5b3c2e5464ad4c21d524aa06698a955895598892e587472869f98e52ea74d0bd9eca9d6caba89522b363087558ab5dd4dc654433e82ac893a38b92eea6e330e96156e32ec9098eabb0e8616e61e0c2dd476b141b5d6415743addc65997661d1c90a621569128e835395be430d8e31d2a2e566484c15494131628290a5671a34b9a9727bad44aea4a9ca6eaa95d254a32fd59a0d0c5d92643956a97ccec5c9322b4a52645c932b3156a3aa6a97185ed4da62abb762c999d959594b6acb41286ab8b92a50634455aa55e4cd565729))
(k 7 11 0x54aee772128e306432b2762a6d327ee39b841a24a90892653e54b8c449324f9525057ad313154aae57291311064dd0da72f02cd9e1574376d1c76d044895238c9333df33b908cf928b32b5470ee41936f71362468b01166cf28667c965f03)))))
(br 128
(br 141
(br 72
(k 6 9 0x2fc937cd4c7cd1c2953148443a6290aedf33b15db4a921572750ca49329b9895f286afa6e43170439cd7e4188d4995149d560dea3aac63a4d372f147a4ad21e44d9a7499083cd24a4a26a31d)
(k 8 14 0x2bf557c945556722be69d553d94a845694a811b49da8e12b492a21b692892663a2844ad242bb695267a890fe93a662e5543724ca56cb392be4f5534da4f4514244d465ec115a554aaa054a50d19588c75084c926439db4710e499db531862b4a55f89959cbc4495a4c943291773b9c849a5459a6424e42b1242a1609e44094a5555d4a4c75089ea9a3c9121275315747a49331d2a29097976cec3c9124c8b7a4c5d2f608a4dc54d29a951215b98e448b331e52a11665fa668a850afce5f228aaea62f9a981b672aea8af99d8aeda5491323e4993d94926657318b9451455b5f3392e351978f90b27ca8461a6449b445a5a2b11124c9422ac9368ce6529d))
(br 143
(k 8 12 0x56416f2facdd4619a7551f2276f9186995666a9883cde55990d744c9124c49bcd6b253632c114326b994c8c110a60c5ca1cee3213a60cd52fac88594d144e89aa56ab2569daed2213bbcab335474f213a813063213355d04914bd1d44d44235191eed626acf51eb6244c111a9d5595134e962828ccd52f29a2668297b0e662444d4b761e0c9aa322dc91a0dac2dd865588d2dd672f959830792459f3513b2916e48d0547a1899aec305866997695176d10da4c91949cd399ace7739)
(br 139
(k 8 12 0xc352cf555344598619e4855295756a04719662b576b1252428b330cf2a117e2fdc61acad2bd3f38d3b5da44aba4e9fa9630e865e49ad26666254d2933d2fa5bad6a6c6449e9331ba8a6c64b88b2c9e93312e24a92b68a933db4899dd56110b3d2f279464a19272dd43baa7a2c6ab4990b044aed2a4949989990f3799a8b72d6a396f3d1f23de924ccc430d33354e8489f36915a49c76afb4357ed228735bc9e4c492a1e562409234990d745d8d131e064cd86232b12844aa5e89719b1185699d857ccc63c9e56252a11b6421029525244a845fa650a4f4cca64b4a2493a869ad244ca6ab2a9b19608bf4ac5fb8c4d692275f244aed2345)
(k 7 14 0x139565294bc52933a99392735d4f54515e5295af9a395f50cf92933d516762cc81102ad294a124450cf3791226095550ce4254a52c4f2254b160d666a157432929ca6ca8d149cab33515624536a5d565f031494890212361555695644d9a6a1d260627697a7e95a6d352b2606934306d1dd365252a4ad3ef7608811822052214559205ee7912289a8c745453a51d334ee3a2c53915a58c842b2b190b066b19))))
(br 139
(br 123
(k 8 14 0x26cbb13e418e3458e32ab1b4d848cf4d0ae258d551f5584fd0d76b90bba18e3286bb3c9554f48d9c62fd5f20d77435cda4419161074347d762dd274d525554ef47d562ed36a90a2cd52d5d84f96ee30b7718b78da6c60877a456211eb3d1d1d55552ab16e4d97e57d7f51d55a1aee43490a171a66344b128656142e34ce5a1163da7c55686bb28699a6c54aae4208d5c96250c8458a7426d724c94285a2ca44589f13ab7718bf38d36475354a4a4a53215592914360d2448686b95dd042a56e4f84eac41f48323e924ac834c93ec11424796ea9558b74ac5b97f1b4d891136c13452913a515a21644d9a26960d2450cde4ed2350e4a9faa57731)
(br 129
(k 7 12 0x26d23452a44d9532d0b1b493d2c5722c45ccd5360f251d72b1af8f95a458ae43c8b15c9cc558cf419377b0c133d627c8b15ca7e863051f155558bd4fb8c4fa46b154c846895f05cac53f4390d2468827cafa1ae549908b12753514758d0d834128e4f8898f99e2a52d3053a28ec11331fe5a909e4ab97aa92756319)
(k 8 14 0x4f48d92f9fc942055a4c8d14a8a11326b09935d2c71cbc264e64fa1c598895da550a344f2102c32ae998fe73176890ff2312a97a7d3b2d08d3694717755428a3aaab32823a906106e333eaa6b93e855095d097215c667d550213f3d1da9ed7467d5409e9b56838ac3435293d4aaecf227cab26c116a52ac9fa1a4e4daed232124a9e931ae8bb31c8116e63a849ecc65a46c5de9c8d9334ed777b09eaaad756c9fd0d772317a5ba465da7e42a91324a8c32ec96a673d176bf4bc95a36871028ca62954e8c0ad2b3a549692a43d2c68a523449998cf4559672f42898cf4b3a96871672f2555238cbb1364f577314882a6aa831529f17e913b44f92261b3c2be464f9722bd1b48aee4345)))
(br 140
(k 8 14 0x14727699cbc4493a6b9213ea632b2ea12a51aa68b2325a51502177459882a66b690bba3d16422c683276bb2b4428814e96750cb354d1ea31b02ee9f59ba85c952a7d64b89c5312065a2e4102855c8679e52b2d2d65ad56978b3a3849dd5339daa44eccf3c86112a71449029da8c7c2e53e2e68e2a32d2759e534a8d1e3e2af5135d414ec544a9b2d1e6633c60d9426693609537912d4e532549829d15233ca9a294f35cad27e4238c8b2673b96ac66a54467a6451ac53928e9d89d936579564fccd264494716da3ccca3d5d62c11468f933254a8af562a98e9454e4a5a6eabccc8f9634733e4703)
(br 144
(br 88
(k 7 14 0xf643ae42774919e8da773d4ac5cab2a4d0e3a4ecad4745e99f479a9492baaca932b51e5e1fe46791434d469ac94726b69256a3d64f22047d23a9b23b43a4b046795107b3d28f5d23a9ada4f251cb5a8f2f0ad1751e8fcd447c8d726958d48c33e3a95a8f2fa4a441dcb33c88f13e9b3890248cca4a93d25e91d1c91cada253d4329e53ec238a8b3548d7aa9)
(br 84
(k 7 12 0x8727c4d9564fcbd2309f26eab35b046b91ebd2721ad3e598792046d2568560bb4769fc304f9a3aa62ac9f9d8ab17a9f9a8a32a2ab17a9f97b8c2769f4e666598e34f43ba7a20cda4ab4c27e767b6084de6a2865ee307b2bd1f335ea4c9a8872f2a8aae5e21cbd26aaba3848aaea71f)
(br 104
(k 4 6 0x4e4526a3552a347071a1aa24cd271d11b23)
(br 96
(k 6 12 0x204912b213e753ca844f895a6e6b2fc9aa3d562569f2ad064bc4d4dbdc9aaa64d49aa1e8e26aab9d8952849b97b8c2449597a6b1f11d2a72fa18d318ced5453d9a86321d391a53693)
(k 8 15 0x8d2d2ae8ea2af7753d3ba8ab4a8a6a968af27e7a952945f86d5694a810ad6392f51c50d0647b3ca1c7c568ab41a4d7a4bc49c7d7e91147489471750a50d35122469394dcbc97d4d3b091579564dd1d0e3d8751e48ea453e2a28524451eaa47a1c9f13655556136914fcbc5548f5593f237b88f2cca3a7b2b08d59a575f28e5663a2ab2b2ce5f510b3a7ab7350a5a5655a0cb3979478e8a3de53d9ad0d9e51d43122122ab21dde15e51a1caba188d294b5a8e91a8cbc21cfe27b6b2ac52d6d9f358fae45ac8f2968eaaa565ac8f2949ada4d25c5414d6721ec8711e755c848d9e9d8e49195548ef27513e568815665f513b49a89f35e7691cf4f21e43a88b9e8d24f6725453d3caf48f926c728e5ad479791f9aa46b94882cd6479083245474ae5e91ae50aa1)))))
(k 8 12 0x5445997ee3275251224eaa33513550aba1fc21d8ea914f979639eab335a8c7c9a935a28a196c8ca1abaa8a4612242ae49912b35d362c686891124c9355cc7c6985cd752d9ac8d83411239682c4c1969434cd1f4887f55d33048aae5ea9a8f1f54d463ad128e50891a885eaa54119e2a65ea3a442a7222f4c344d463e123412864651d2f0917b93b3512f30d479ac7c5466aa189ea64894d86d3dd1f16952d2626d133354c74929a65ed3355e6a4cd5754c8d8247c8fcbc54c8c246a0a4e662a63f1d6892f1db3525e28551564bf28e6b1f1529aa5b231a23c89b60933182a8c7d521de5f9ac4f4a9b5a8f6717e8f13e67d0c51d4148d56a58f71f48c757339)))))))))
(br 103
(br 145
(br 140
(br 88
(k 7 13 0xe693acc98a564754f478959ee3bd5c56c5d662ad458f823cab566623ed3d1f28b3f5395d27f45a3c0ca18ee22cab478a3acc7d14765a3e065663f150bba5a2a938a2af451a7c6ca546ca8ab39f84893f8b2c35f2be4313)
(k 8 14 0xbca3e47ab4cd27447855a355a2048d4ea4413147d2a4fcdd29568815a913125a0a048d227354a53ad91374f88122c8a90290a3471a068ba268aa4444e824d5229d599150bb4fc4e865c48120666a5e918f82cb7147547a7c0c81c7c8fc5c24ebb4f93b1347ae481a2e173091ee89a74cd23e1469d2d566a190459a2a8989d2e60651d2b8b9868216a8aa13594a535173392862d51e3ed8423a6e40d158f881ad4ab47a874138830c54e51e47196e58492504c34bcc23cad4a0a5e4f97d505291d53561a75025044adee4bca38fc249585f4ec8b1d6965199b032563dc79a599b1708f5e95f49d664dd274f8938bc4d2217b091563351e4ec0e6299))
(br 88
(br 148
(k 6 11 0x2424692113f2d9a8bb176a32ac556435715e7bd152da1855d54ad2ee4f070b326ae5a288d4d4b71ca7bd7caf9096d5065a394a0ab4ada7e4f131272dc4799626567438b9272de2715)
(k 8 16 0x8d11651976b722b4312d4fe262756154e1e2cd1f81cd43fa4e1170f4556ec5935bc907aa8b345cacc5507a188aa4f434d48d22ab768d244751744e6a4568645e4e4b51740c4ec4c526871568d042ab074551333a2e45456e268a9e4cdac9714741acab519765799b59af86745c125ca4dcf266d644b4892e6e22cd558e9074550f44eb35f3f851d57070afaca831728a9ea8222ab51c679336b222c65a05b22ad727109155a2e22ca3878f78a859aeccb89a340e6a7aae0e899ee2ae2e7fa194947438aea56d064e45d0343c50ea6719376c9e4488e241d0343ec256ae4878817290f6688795a318ff2d3955d3cd666a1470f147135bc844d543598e31432dd35a4d145b81fd335d395459aa761e1564ee851d1e490d64995260731))
(br 92
(br 144
(k 8 14 0x4ada10f26920427d2f33adea1dc453d5b33a2e41e8612b5094e8513e7124ea1ab50234cb749c83a27435e9033dc8744d4b411c61574323c96a860e2b52750cb78b8a1204bd22e8d8a8a12949f89ca4469028b88d83a262dd6d20f430ada1a06821fcaf11657c54284afa19e57a2eaaed0ca1a14b52867952d647194f81855d0c8f8384fd0e1e27e271d102488e24750713ba7ab7032f29ec3ec250c8f568a19430740e7335)
(k 8 13 0x2951d0b32ee1e5c56181cd4a1a4e40e6a1771368d049694a2bf655842dee3455e868cb4b09a345a693f5bd1728eaaa564ad535996d5eb4c5ec9c2275528b2b51d665eade8309166aa907a18812ab41282cd2834b10f59cbe12234b768d2483a1e8a93f54d4924f0909948c3c93c4d6616d49d6661c2424656a4c557a1fc83a274349c89cd53e256adb4c59a575f2b335818acc3d1340c8eaecab68ce49e8509a3394b6b228683d152d8b85bcad37102cd22e5e9a34b848bb54d35176d14ae26177434dca4b351317a388d940d662b29))
(br 104
(k 7 12 0x2b28bacc94a12bb212ab10944d0f5d9394857a59d7c52a6216650c4e5225296c1d1717713a090945d13a6a3b2723e47e2a2ce2e5161e4dc9527635a8c42acc9389adc5ea828f8a0c562e4a45e976a32b29092da5aae0e08d5d93f295648ed049493a9bce62654d4587d0c32d5e2bd5609db7a8b39525295d8932f494a6e4eaecafa7e4e64eb3242b78988d1b24ca93412429f8b85da75535161f35)
(br 132
(br 91
(k 6 11 0x45a948b9169d02f8d243a06825288994690ace525ea8487a3e25e85274a3598b38b8811cd7a45a641de2e2ec935e9414851689)
(k 8 14 0x10251c842cd034121e90a94bd10243aa6556432925240e824854a30caf2ed42205415ea245690327d5e1dc6b1168f5e8a73dc97d1d66991024c9422bcbb52844e824fa3c735ea4423d7a5d8bb2f51211ebd4c8a094ab314147af52232c44932c32ec4c942bdaf9fc394812f6562cce52f6a681894d155590855abcbb142bd4487297aa14c8a12f5224847290290d054d27e8b89f2ee43292f440a82668af2ed424e85094e494e57a892b22862e992422bcbba0a9a5ea46da5542047323d7a6b18657aac5eaeebe8d282658cb558a12649ba7c46a2d5e1424ea7d7610aa52745954152a445292194a84ad9c689a9e6991a99598cb1cc98a3c51d02264a109c7f47d84485432930a3ecdd7b27))
(k 8 12 0x94cac8d11543e562b29ec562e9fd0c43d1359844ea650e82b38badc43ea6286b332d138ba7f272b6439852836f07f59d66ae5384facd038b8c32045062e5b93993acc4c95aaca72958989d9164c6debea74206b35387cd428294a056a2ad5a15b4349d414d52a22645cfe2151b432272720687cd4b75294349cbc9e43fa247691223e72bd1035e55a429b226f1341d039cd0444d07a196e365154687922489b8c8a8ea44a3d7a4dcab23d4b5908f38cd93c979366b29ccd495a6e2774f4ddc610695a0493acc9f89846aec9aa7a47af455a7c27cd645a5655a060e29655ab445966bb33699d543891a9aa4e9f8bca54321))))))
(br 139
(br 147
(br 137
(k 7 13 0x8f2aa3d894a6b0158d55ad8408fe16d1e4d4f7010d63dd8c90d569609d2e4f74b95acc1ed664f858c055547b2c1ed0652d430ed2dd0620cb3398f753d797d3b441a9535cb8b930ea5acccbb385897a6f3b53547aec4c847ab4b12bcb5e1cb616e813449515eba93387287af37941466e60b6af2337517247a6490cce9611d430b9238bea11f5069b)
(br 101
(k 7 13 0xc3ad74328699d6c7690220c8b26d4a9a8a9aac52a6aadaa6b32a69b23ebc559476cc4e957731575b59a5671961297291db4538caba18b35cd2b2434338ea79717d15659cec98ccd53b993d2c6562948ca6440b6445ac6865f242949a26c93b08955d0d7338d5380871d4e13672e69d97399aa6a18d92c62a2ad3b14a19cbbb3a874b08158d4e0252e128f)
(br 113
(k 8 15 0x14aaaaad7b4cc55af75314aaacec2ce764de8c43d36475631170145557430b34a9632b2b64ac58cd654cff4356d5658cc18398e46d4f4bf430fa59d6d36472560de4e916ab21e55a6e864aea62ac9b9d87b20c8b3369d8b7ada6c5e54ca9acc50ea6204ed29535ada6c8faf15b5994d4d440a6ab14bc7ca3295558cd254cdaf6335574325e90d4c2c4b30bd6d37970de3991656cfe12a6f20460555ba9cab191701455562e4ad0adbaac2a69bc569fd362d49e92a852756f671620b6b14588ca5448ac5562b47cac536464abac301426768f)
(k 8 12 0x6f2ac0d1399bd0fa1a6ca59afad90fa1acc2575e52d1e43d5b4d8b1a3aaaaad4b2970f2322ac9b98dcc5d94b4d897d8d57431a72390fb3d6d67331452e49d418a5ae441a75362e57d11972ac657d0c3de9617d3350e7a31e1191c9e97d2a8309120ec6a98f9998f9a1a6d562c651e9797283672137d13550732beae45c931bea742967aa5b1c66931589015075e50d4dcb9414c6cf5314d4d61e535414d5564f50640541a5d15672b))))
(br 154
(br 150
(k 6 10 0x40a64478fa4c89f23c993c84fa653ab10ad16647d84f2162769e5422c45894b611034793ead5cc8439996515617b92b87b64284b1999c6a5ca44eec2a6932d1)
(br 162
(k 7 13 0x2443349d2b856a44cd9995eb11425892209f58b34668b358a449599a898ad58a763227662275a2990b8ab4d14c9629099a296b14eca4588b166811ef72bd5b014c4d148d242bd335993b65a024cc9dcfe262b3695054b81b6490a7e838ab52e063461eb9)
(br 102
(k 6 12 0x275325bd376644c95e99d7562265231904c91a91205b34915752d334fdb3412baab8b187a7f310b1286669fca42bd6321)
(k 8 14 0x12255d4bcc94bbca642b4f255d33592b268d04588b1344f33109bab5331927e99ca424562ac841d61479c641caf9bac4204a5e24b1bc88395eb13b6b2a1344f20c34ccda30c7b27cf2a115e99ac652142551612b4aa791024ee4a56a44578e2b0a4a4a55a6d0911e70e57d75732131292892a44954642c7023ded2712dc2873223ede9ba523dd2830d3e509e48b2bc27d624889bac52a44d2b4cd438113e52caba97a55689f58823ef457a677b27d43992a89f0b724a7f3a9214a449252909c561468b32dd02a1047e65213aab494a64da2b457ac44ccaf58c643a9022bd624c9c4369064c9fcb7aeb6489afe55d4bb8a561e4b187881d2d334ff0252d334fc65c3ed216f194c5297296f4dd411025c8b0cccaf588f72d23c922b14cc644195e43cf74ccc6ba9d))))
(br 91
(k 8 14 0x28a9b54c8ad0c9e9632bc9b979154aa0c20d5e54c8350d36bb1164e8955944ebdc2597352c951be5ca6a92a0ae687a976d50ec60c7a58b6852743b8de8b4dacc28a9697565598771374aea6466869b5dcec96a7e1429b4ee421369da867a3e5194852a1ec9727562e30834b6569d8f62563d9bcad8f64b656831064acfe254f74b5995b2aa8e941474974b1214b66ea5cec41a3a7b4991d12d94a326d27e96b1c5688541d14aaa3b214d86f1363289b399214b6528318f4b14a9089b9fa5b372757713)
(br 140
(br 76
(k 8 15 0x1ec3994761a0c72a5a7baac5c8e68f27c9f9ee72a5a84a5ccd282588793dd021672b98a744793e1cd561749d4254559a44b48aec04b13c8b30e69323cc2184795799a28294df4ed1d53a514af12b599969f10665a3c2691eab23a93488e444c2fb62315a4479841cd1e795a8b144c794ea124bd134895912741669c42449da28af2ad9a4ad2f84a349ba86102c3958c320c5ea4e267f1ca2e61222e5a1572b44d9a9b)
(br 88
(k 8 12 0x2eaabcccabcac5851e558bad37664cd373b242586ba5954da2d0cb6a52988d92d69a2b50f4ae5a4052b43da555e8a584a1d7557286a4dc4989a52ed57a2d9496a7f4d4a4df6b09f908391bed209f47da44a913215a837da53a17294cb4b511e4e8e49699a5a93a6f3cd64209012b52bba8b2a8294ab666406922d4d92263aa74a69e7422ba43d2ba2e2ca2aca94e94aeaeaa4dc439a764dd5ed627c9693a5a9e6b28113a96a7e30cbe2753f4b67650c90d251d14356ac3334d95f47)
(k 8 15 0x3aab495274154a0dd5455693a8d09f13e8f5a88f4a91a4dd2923d5a25b314e9296c9e450d1f23d5a5a8cd2d494dc4e212d575f2ad2d4aea8a84af6424257d56423cab56a4c4255b47a0a244b93e1245d4a9416c897a6f61124a29749fbb5414a6023e47cad47b92aab4e9212ba576c2909e43f85f1cd6b014255a5ea04579664852f5a9215693a668813344091aad80846ab49d6c94d5049d15e4faf6129112bcb89b3ba6e38d132269b20626cbb899aece1564da054114792ac2a6a4566515812bb7117b2115d90d0686274918f9334ed4317320d3e5dae28ec4d1eb9)))
(br 161
(br 77
(k 7 13 0x4752f1572b13f92be44cd3f6689d0af4cd62e5a28a150440ac62b291295062a29b254568ad11320b366ccd3f7c8cd274f709f7299b331233f2b24a6d640c54b590345588a0c554568cc4514b937a6e2b4a121e55541baa3aa4ac4b97193752ce32ce66112e50f947529bd8f94f8a1449e4a38b32e50252a2d3f6183cbe4a512257ac4d165857ac440a52a13447ba7e57ae62721)
(br 63
(k 7 15 0xb330c12d1e498831ad8659d2c0a597a42b52e5064785f1cd6623cb1ace660728aa814789d59c558628a99cbd3d1cb2171aac2f8967194543c26eb1bd840966b155c55868b0b1c5533558375982ad1715103454cd872b11e4dd4b516260ce3cdd48aa8b6311ee599a56bb)
(br 70
(k 7 12 0x87a669f9cb1d13f6c89d162e5a299b2928a66c9458a8256458d2440927416c94136459ac6531504bcedc656d4b6196654c931673b09356a8f3315ea5a1e41b0d7609717d3b56be4d9344b16584fc0c25562cb1425cb0d161cce332cc3122244ab7519661b9459a2c65abd5721)
(br 56
(k 8 13 0x4855b15f4b24c5c96257a2c35927130c71e4913592b0de2e9ad2e1ad1e498b145b8c9f883a290f516765165623c931264792d2ba58af5153f43d16c308f9897522caf38c20d753391657b0e4241c831628f38c94aab2b8a87330c9d58caf99aac4dcab298538988b2acd628e52926c344d061cc9327ec31b31312a58ccd1ebb10240c9f2055a52898a651d4a5b226e40a52ad2adf226eaf242ab6889d2ec9f2acaf0de40a2d62cb)
(k 7 13 0x5242d54a8916a5692152a0490a622d63a2b6524dd4b2ec8b4acab5292b2cc35a56b522aab40b64339ca256c69f89f3c8b3668bb4e9751e465a9703122a5a565dccd0f296659773f56be41a5224a94b4cd457ca522cc39aad022ad2b52b444789723c489124792e45dacba2ec3e912ab1128b3788f2ed2b21e496428b5284592ec32be8e12e39aac3e9128b40ac430e969597625f032bd5624b0330d16b9)))))
(br 77
(k 8 13 0x163294bcc5b564dec62cc9bac5175316322d425992928321aad6c4b6aa47d2c2865a68a024dc7bd26433b1079093741cf794ccc4b52f848ed07958d66424bd371a33394c4c618d112961a266bb38f921329aa8bb252c3253135084cc2496be4379634cd572959cac2c6622ab294f43e9433716290cc6a627a58cc49fa8b29175aaa6321ad92127aa095590a8b374bc90cfe26186471f48f14d9496b90c4e962133d5051d4bc76b16baa3b212a632cbb9b92171cc67622a66ca47b8b12d6b9346aa2eab0ac4b93451e5ac7b4bd43211a251d6b564a5588f956643319993d4551d1754be128ed04a59575151561937506c61f4a199ca44251551586252b199cc6577b)
(k 7 15 0x5249fd04e527b0127a2ece39b913978d1514acd0427d66aad26570925ea094b6585599661d4c61d6dc64fd41196294ed5dcde262ccc4a7a47eb2a0ac38b1b51d26e87dd471d267614b413b42c6ab5999c84a4a428e899ac901485631512fb1945ad85658657c25159589bc8497ab7458982ae42a0ab54d5866729)))))))
(br 142
(br 135
(k 8 13 0xa515a5a9494853124298a95b2792428915a6ca442ee762a33b52e2609159a6cbb99b441225aa5b3108956549a1a972158b8c5a95a484916c8b513645b6489c85622eda22449092256b64cf9b2a3b458e22dc75315a484ad2d5b24c84aaeda250d33266bb26ac344c90b8d633704b3b4f244d55a89a654ca9c4c4e5c61a259e6e2669d0c7ca6a68ccd3654c1a79b4d8e334ef7434589b136c334ca1a3e89ace762a269d4c8fceca9a765895a2cd4a44d3b4fd0c9e963335d85aaea7958c90a2c59f3659d55b7ab24bd83a1d4696b9)
(br 131
(k 8 13 0x38ce52124e3fad490aa2ad0b590838ab6a228647a5aad0e2b580a245696a242ad2d5f2911136393e8196a44d034ac2b6aa2b49ba191f2152b6496856cb5f26ca6426ecba58aba18cb40d751964e52d5dd9d4b9d84552a2b27190aae5623494d453550e26d12266193b286c3243134787d23c3991f55187439b92b25b3b50e521bd59121a1d1d3555ac444c4ad5659b390352c61cec5ea6b1347887122792c63e4ed030b1818b195aac5448b9093d9c8ab2429b96b0c45b4c4d49f4dc4e86b9)
(br 137
(k 8 14 0x121242a52d49094a4655a911464da0623d6611f215a8448faa5a769589acfd2f4db1ca5aa69491eb352b642556a969b228248ad632992b29694fa08a7ddca0cee9631ea61f4bd1b24ba9496a66521764d8932c9353ed9c9ac7c658af2dd37439bb444b6329088729af72dce3a989723ebe9bc4b8f725cba37d644d966b725a90a965225453ec2a6a4a66d8752eee7724225895378e52466a52a1c37a96b99b256bdc9da964da5d1e2323968759136a1a942665b352de6eb114a479225cd374f9390c3a7aa69bc844faecf650ca89c4d346436a5b35166b79d8774dc5dd9c4293e48932b31b297a9b55958afa76972bc8f135b396eb311e4892ec7242bd34696545412444d642a0923374bc4fd79358971ae86d107f90921369229f06fafa96bb94b639ee5bacd36b9)
(br 143
(k 7 15 0x172989294dcab26562b517d51c93a8a442b6a28c951465315894b6385aaa296cac31da761eb2c1a5ea3d2c9ca5a48a2d7252ca5a2ea628343464b50b948ce4a992f51d534890b514b5570313f49d6a50d294dc9aa8669d4e5a2ac93a5b53a8c046c951689515c8ab2e56315)
(br 123
(k 6 10 0x2d48f54c9913f4ed1eb11662cd6755656b912f95935a5a769492ba991e9bc042b5321572b252a4ced622aa94cad7315)
(br 92
(k 7 12 0x1ac8cd9c90d54359514d4d3aaa9c58a669f8a7b3a3ca58ab52e669d93b9facc768ee538c72b357133475995f4649fd46ce11b5f34d51242366a32f2a357aacac4b9a657d2f55d4731d065982952e4795e8334cb3a5a7655c47a5c979624e67b475588725d1743)
(k 8 15 0x4e4b516aa5a76ad16a1fc7156a028ca445455a2d602892725aa028ca64a1a6223291a896a50d35969512353590ac42cc6bafa5e50ca1d3c9acbce3256979ad2e14f97a7657d3ba1acc53e5e2ce772b2be97a0c8c8d697ab868df4588d641dbc8c9b2689b450c8d6894358cf557a38d34653553aac9096226a99a7ecb398a751d564ec8b55d47a1d4c2d4d93c941544a1c051214a5ed44794892b10659d0c1b5228d68b1c2ccb52c6c2a998759d5754c9ea424f563475591655c59cc7a7ac643d7e96162d1d1c5392e63855d44d3ab8b0ac68f4f12e639211564392eb1ab8b1a3d0c2728add5634692d8cd9e7652ca72a24eebf672323c9ca14eab4eea35714b3c8d14a93b58d1e664ec9ddbc4d54365d4e7e8f)))))))
(br 148
(br 143
(k 8 16 0x2dd5128293aa34b14b2ad0656d4c2dea293cec1f5594ba96599762ab6352d57558c2ab2b7b6881294718a2ac8fa8d15752d56b7a8cac4ca421724cacc49ab2bda99455054b4e428ab35795b4c51d8e45966a98509b4c39d9692dc59d0d359588b07b2ad66a12a63355952e862ce9a81265a70109a9ca831bc97a1a5e3966e504bd16e698d135e3d53a58a312746acc9334c518b5a3566618712dd266b52eb61454d642ad2a2e52aaa5ce67634459c045997a83162e53d86d20c599a25eddc2f71636cec9aa4a4de864dd4ba6d4d77130a6b0cbb9fa5a2b4b516a992c6031918ea982d956bb9d8b1a0cbb139a1aae5654d2b25681286a9af5a707)
(br 131
(br 161
(k 7 12 0x13b24c639354fa6c5e9472f76b0a541a2cc3a5aa89169b09f96916a895eab9088b31cbd8ab0c45513af890b0cacccd062d6a3c85494d66e2a257c85594f556bb24e28eb9284f9408a12e4f94d51614a51a728aa2d7ad309b28caf6995f5d9512bd561a37d1635557e2b2b)
(k 8 15 0x14156c6898f672b73513e6387d285a256ccb9ad3c27ebeb59a25ae6b370931eeb627d9631c90a6a9f4d8ad49c7ca6a5ed1da7532d653541546be136c3a3951242a8b4c4d93d5ad4769a6b7d135a9a8f690a54d672a8a2669af75fb3851af452a2ca3a9a9ba82810bb4594d5a537bda6c90a2a564a59cd7c2ad165ad8e4dcab4f9a3514d5422d3514d48aa735f3e953109455863e5a6811a29d2a6c71212c586698f7a9aaeab2b090ded362d6bb93861a85af2ae6a2aa834dc5a93a66aaea228c2864281049c8542bd69ccc5d9567b8c39ca2ab695944d151f2a99c6a2274cd4966a4cc4f97acb938bb4d44fcac5da2655b1d373b))
(br 137
(br 169
(k 8 13 0xa1a9abb56c4d8506cef7a88ed282a59396f2863469a3dab64dc9cdf9b0bbbb92b1ed6e2ed9b7b8b31ec2fb36d7aec345423ea6e4e97a0c4d5769d8bb20c5ba77432ab35a78729ec56e86b0aec2656668a6e4e5565f87176c3963bb85de1c9aaef7b438c495abb4ec9daa2cb7b92b48495af495acd6e13665d364f5f26a586a226a4d70ebba1ca6ac2f72debe5ad555864f4b202958ad162bb5e8c49b2bb688bb136234bd5d9b58e2b44d91e8172850e429c935a8dec5d8c74dd8c4dc9d3f37)
(br 154
(k 7 12 0x34ed72b52d3b1652c69652ed6594b127e776729652e669dddc5db0e1ecb159696595a6196970ca4e57a4e4f74b172d3b58c72a387172d352e762ec1ef325ed2cb69215ea5c9ce1c4c972d3bbd3ca5866d9cf7a88cd1a250d62e5a2861962b3344ada769f968bd294bb9864f8bd58d8427d425c962ad90d7c27e5a394bb18e5eab45c9429f90cdcaf94dbb8a8e1ced514b39a6afd6ed727)
(br 149
(k 7 12 0x34e97671555b8d3b3d3c69a7a9c84d8df9b25ca093ed3b38d35a5191a65bd553905bd552e2cd5569d069e16eb89db555366f6b2ce16e9716e4cb4e9e2a37f9bcec2e4d116e9b965a0c26a259c41b1cb716f411cb55a2852d05559ccbc50899a8426ed6a6d566e67d3310992a9b4bb39154856352d6f5f)
(br 104
(k 7 13 0x4dd994547b0f68adec578ca4bd652c7328a8f62c4bd13a8d5d8a52f4999c8b12660233284ad2a8d7c97137374fd9c5889d92743585762c6020d75f20d3725d3e29673212b2a89154b551af9675dd5fa1872d7e9610672d15514e65e11b5f272b750c3e942b3a8751a78a8d9d432866f71)
(k 8 16 0x9ea50e2a8c24294a2ad602810e240827e4eb509ea58090122aa29c4a2a06329916b2e8772ccde26d02545275e93b276aca6e2a5644d9746f13647a04f6b11122eca2cec49d42408a14697a6d17333b3b1c5a847a86d35694a0cd35b16aa91ead5fc23d5a2054b01448ad2aa9c98e40a95b24cc15ebe2369e93acca1a720dabb56d3b45450ebf455555a57d2741af49da2a2e3435fe8a969414ceaa0da3c936ad4195580a049d8b3cec7ba787b26657a6c4bcee6e26c7b93a7d422bc972949b1027198620536ad2ec50ce2296c256a7cac96e2dd3d52ce57226d151ec3da0256a0425d5a56576bd0a1ab561afa66b316b2e89b1c6b21975f2c256ccd0252a7d6321)))))
(k 7 12 0xd326f3b1a7532d2becac9ba9632e76204bd27c2ed7b6317655997531064da8c103631334f69841d8c55556a5d3d6e296c9d3ca5907632bea21b4af102994dace570926e4bd372e4cba189b26ebb32e7662c5ca0caf15669a6451cdc15721509a22cd622ecab5cda490972688ad58d565715040a6258a66562574311659d2e0319))))
(br 151
(br 143
(k 8 17 0x2b249c842437d54cf61eef6959632bc9d4b55735256bd8a5555564f456ab26ccc4bd8b9b594a68d04366faa2d549c8b198a4b4b38824ed62049329557411575552d1b5114129535565395cb4c25d359598731e961ccbba5d4755d0c6c8505595ec845bce5726888d2b3432dd631512618f2bac94b14aa0aad6e504a5156a5a345196652d4155cac5292638b0ea225690b32b94dc2832b2cb4bcbd14419675369c2452e8aa99434d457a35562ccb1935546fa54682a5aae565453518ea99674361c049a9c69b9395c89ccd44e972a98939bdecf6364d14045bce676274b954eb7130995c863a8d43558a8a973b22b43618b9699754b51571a6719)
(br 137
(br 140
(k 6 10 0x4d4bd394334b54c962e317a395352f6ce39716a1cdc2cccb26e7e958b32c4999aa749fa6a187675ea8621ebb9dd272dd66b92569a97a0d6a1966b93651ac7)
(k 8 12 0x135282890ed5c4a2d0732516f29926a5aa2a2d6a25468b591274fd2d2c3459a8b2c942b52a638b761cafa670f59cd6a25142b66a9526a2de7eb31225693b56eaac74ae825044097263c552d257250b12b52a4ad8e43d6735acb640d924533459aa9a4d52b406b20b39ab64890d957e4a96d644d52d599354b536b9a894531d372b6658c74dd37631376caa248dc52ba0b4427b2b4fd3e2dd6627b6552937277251273d08169893468ad5bd157a2943468abd05ba049da2a5a99ac85bcec9ea5b5b32c6396668a6e9a4fc5c93e6392b58d7b670bd4fec614ac727cbd95a8431d7158f0e2dd0669ace83090892458e244992866e264a54e88d0e3509229ba945b8b739a6e998082ce6a9d68896a944694a3996f234a52653b356c8b714296a942ceb61326b11a5e9327bb58d121e9f21e69acd36284b395cd57339))
(br 123
(k 6 10 0x95a949baf5270cba7a862ae561569b9629ad66022f54184c842e5a650d96264acac4bd95c5434e86166b92129d262ab95a6719)
(br 129
(k 8 13 0x15116154d45546026ccd465cb4809b2689355cce46cabaa28cb38d67a89a651d67a1cc44e65632ca097a589fea22cd6d5451a2e5a64c5511b359063acd565659741a1c54545313461e54613251961572b156e32aacb0af4185cdac79719315559671a882beb32b2cf4953cba8ab57d54599975f12b38ccbb38d15094f08479344a55985c9b3412f6ab514694b2d6a5e8c51d6653d9ca594e29d4759d3c50a8a545475c9572b698aae8c2aae3a58b3559974f9a94b2ac55cac53d8ea3acc5c89731e9651cc795956832a6b392ea3b2e8721)
(k 8 15 0x2969594ab512da492244ab42d632990bd4d642a10bd27e7290ae48c895a7e620e69aa7c9b17a4fa8e42b103caaa7b0ee9bad921133314e696465351575b92c29c77b388d6396eabd8c5b8b7abcecb1aa614b53ab83c96c7b1dd8e545092756e9b9585398f730d1554f75b2329cd2cadcec234a50f647638bbd6c466b6bdd9cee9b99acc275665b97a2d4bd17a9a95340a6ea19089d13a998c92b16753848a726c4d94e2953590a04aa94ab32f572d307b26ed6a593352d3b59a6e18ec5935486f69b1673b26f4ba1835a7cb194669db7d789a9aca326c7bb3b1c26ece87137371369795b0c4b5663ea76a5a8626490ac5c60faaacacaaced4b17a28c9158897b3858a6ef7439b8a5143988d1a4a56b10b32b5b28c88cd75514b563354e884af54d4d4a8a5a4eac68acb)))))
(br 154
(br 118
(k 7 12 0x2e5251274ea024e5724f4a8a5a92d6449527a8d2db30f056ab228aa9d9cb7a8acca9a6e956cc4c809395c8a9d650f2b3136cc7c2761e8f84fa76271921e40881364f23e5225e8d90db590af9b9e54321)
(k 8 14 0x4ec63d7c4ad3b57262bc94557562a5d1ca1cfc52e9ead8a3a734f56e7657cc39a75717347a1c84b3aaa4e51e5e53d2c5429b8b9a38ab34caaa72a3b0c5caee8659ca1172d32669daee4e2c4bfa8f2106159543392429ca444e54658a764b072869d9962cf435d8b59452e57665d0cbd977534ec72aa34b90865d0c659773b13b4b163338c93393833503454dc5b9760d8e226ca8aed5a4c8a154d459ca74a8ae6570f18e5c8b93d8b94589c9eef6958c754cb9ad8a712250b1d5613961d0d2b4ee022e4b3256c32ee1e15733306b5d0d3b332b92b699a8695df42758655d4e0e1745c9c463a6ead26671a6e99536331f))
(br 118
(br 166
(k 6 9 0x287675646ca7a9ccac32e0e4b53987c9ca8a1f252025ba4ea1c7c8fa4e4ae03130a5a042ce569187869d2d431226ccae3e1232b1225acfe2719)
(br 163
(k 7 15 0x59cad3b0992e6569dc546c92d5c8ab4ec59d7c61a7699d442b5f223c812ad426cd0e4303133b3925485c625a92aceb659d2123299a4b594f68634d03538bb34c90b8ca79bc3c71ab28085d5574251543d432126f01698ab938a598e59b8c43a2a80cad6e2af5926f4b8c830ebaa0a732128290d653da1c7c95a5a50e3e5464b07)
(br 157
(k 7 15 0x4deb3134550f50c845095a87a268fc042ed422cd4a204b356c2411321aca728495d51490d6487a0339364b9a191305aa86b26cc8515a89c44f61e89a668f8f912ad921280a945d966a1908d350e4a8d1594f452943214cca8cb61e89a6c4b61e4250f4063e172b389adc9ca2a31c5daf61280822d36bb87c9c568b396eb39f9372de561672b167498794b1325cd663f19)
(k 8 15 0x1194ae8699c3c96a4b071338c8ab2e490df4e34de871f13d4e5272872125681a66a1cb61e50e3f5315157d3329eabd0e4227e52e4f0945495a67197b895aa32514332ca9a86ab95a67278389bd648913a90a6e9389f96856c8527488ad2f5130912b4a95150c9b2dd66d925696c042f66f191255984f9c5752b5274b6122f4b38cae62650c56c84a3298d2ee2ad1224cdb25cce4a1c0445ad6558b750eb75517584a3251602838bac65272dd43c190946455c0507b5896ab2a341d01a9cae3f41))))
(br 143
(k 8 16 0x274b9081a9a9aab4ed3328ee313a5c95355a76999c64dc4e95a5e90113b0f9895d90a7b592ba98a7b5315598a73470e35697555d3981a0e80d04e351176559097193b38d264ed3d50539aca0238e4e5549ddd45649384a03412b249cf455a6f39a8a34a5897274a32ccbb282a9aad0f15355c0656b718ea9aeea395951d533888b2ad254e51a56441967534b49bce61e2ac509565cd654754d2d12655ce60e4ed2d28e55a6f3917d31d5633559a9a6f4180d0c6249971a86674ab95da1ab428ccdaea64a8a9e2de9623466df6d652f06bbdd68228699ae4c728699df45d56aa3b8d37ac8acdfca8d94559c7759d89951cab31d372e479256cd2bab48e340ea266a469b19)
(br 135
(k 8 15 0x514aaae43e8e630cd39b98e4857232cbb258cd484df6b19659453dac9a58537166c73c9a2aaa04909378ca4c284b79c96598931bea8a30cd39b97231ca1a969dd14a198669cdcb99085cd14abcec52d3a63cc45deeaa1ac33318665cde321d5452e53726e699373b2d6bacce5b590ea50d7250cb763933a28cb9b8c7286810b3a1ae6422e499d85572caaed0e324cd5b0b95dd0e4f47151998c196f454dcb9a1898a05372e65627695a6eb5262cd0c798a6e918c8c1aceb0a6e5cb4c4e52da2aee4f4d27216f3d0a1d656b2dd3b399593740c2cd1634d37434ec9b8ad5c95540cae422844dd9c69d5440a76205a699acc4f47317669a25394dd0e5b53)
(br 131
(k 7 13 0x5154b409732b179225a6a8ccc34e6e29f5599a57430a8ab4a155972556669b8c715a5aaac95ae537a1d0465849ab2d3546662855595869a6c69aac55cae87530bb16a53b4d1e0feb52b4b14089b57d51177435cd1c63eb2a689be5c8fa989d4cd5352e8e5f5592049e9373b2b337276a5d1ebf250b128cde106b52c5022666f204574de2d503532fab59034d6989ddad7727)
(k 8 13 0x52f1e5ae9a2d72b9d9314ec98d66861cb599993350cb3a87412874d1664051f3ba79332b3432d6546b33baf96b2a37d0a324dc64794f3b25696d3496a662c663599f8a0a9eb350cb5a9aa1cb4a596158ccca6a8b31a3c6452cab498a1a4c53aaa81a09672cf3b4ccb3aef43ac943a98a5a056b28741272959795468699d64a1d4eae2b33316695cec59a82a99794cd5bacd0ebe1665e96ad354469aa232d14812faafaa24295ab9145585a6a8abf3b14faf96155ea33308dbaa664f533daafab7ac263aa62cc8b5cd0e8f21)))))))))))
(br 139
(br 94
(br 140
(br 132
(k 6 8 0x2ccab0cb93a5e95bdc49891a3d564ad6626490a249361c7c4dd2a3e9520e559484a6d05121ec44e9a9f2356550522bb)
(br 144
(k 7 13 0x57492a82ae8b516abba2a242b525ae8892ee8a910952824dbc92536abcd74ea5747b8f7aca834544b04a297f5a4779aa825a477234a3d84e3204b48ee46cdcf22ecb0d75250ee93d156a2be9995f3550522b11f2ac91fa28f747ef22ecab44dda5652509fa7cbb38db54528e6ba1f35588ed6557d15a2b6da92d654911facd1512a90ea494a92acf747d1224562b9)
(br 162
(k 7 13 0x253414c5322076958ad423d565997665823ed293ac61e09fb391e895e44fd333ba4eb189b04a69f244d1f24cb0a82265415c982f72eeca3dd133e47ba3e71a66f23e4b944865bdd0f1ef690391547f7b9f2879dc48deea39f258531b2a83271564fd66b929a92ac2d8a828d58a44aca961fd7e2cb334a62620687da4879dc92a3455a1e89c9d62a9)
(k 8 12 0x122b909394894d85024d522207612b662a910248a8299262b0965696b23de82095aca827524aa0a9289266505437bd9702c112931a58525d2ac43b5613493258a4481cc55249c7bcfc92c0cb09c4a6a92912cb315a95923cc74dcb3a962c28f28e99aaca6cdd63031264cd564cd1ef760da4489724c961266ab12a27dee5a5630308f7bab6163355648399c4d82594893e448a6223edeb08e347e6e9921e9f90f4fc48e546ab490f3ba4eb15a9274ccb096240bdc2c5c65dc3c31d375d9436593349c4d535d))))
(br 152
(br 84
(k 7 13 0x4f49edd45567b5d27b4513da3aab2115590a8a8da1c4398e5b93e4cd2147d567f15650d96b113e5593f5151b6249fa8b4365a4c9996a122b14f6ba59d3da291b11f6127a3096271494ad90aec6389f9087b2468b588e349887484438c190cf499926b15dc3c23f212873d5dc249b96aa29821857928e9acf64247cfe27cab47d3349849a3cbf32c479978911623cbf55997432d2a2cd56303)
(k 8 15 0xb143d3730cb32ac1dd5359c6c60b8c90a8a87a1323050ac4d18aa1e84cac9589534461966b13e666524f98d80e33348be68a2ccaca7a46d2abb878b31872b4ee12ef18695a362c4f999a8a182bb878bb848c32cce31ac598b161c6c608c358a2c619c72b2b2a4a52818ad7ca12ab12958949609a2485f24f5218485ad153787aecfe244e5133451ca1a47990a84484c2116f94a5ca394f25a4994a56ab1162879034fc81a1e6920679acb04e3430716095926562284b11633d176a2d1e1f3518e27cb16587189158be509559094a47f27a7ca42e3182116f9909414a62ab15992314a91a544590e4ad9c918aebe4e238cff21048d15f294a133d5dc9c95a4634448e7aa15d84396a90a2aa11829971868c550948566b7))
(br 148
(br 138
(k 7 10 0x4f9860e3215592559ae4a094184a64b093259d594bd721c4aad843de86938bcd0e8aad90a841fd66658875db44559765987f4cc469373fc8ca4caebe2bc55996711765994748c93619fc598ab1be8e2ad029187949a368650465967555264eb1)
(br 132
(k 7 11 0xa92e49908915aa92e6da234b72e4a9a2c844c961595a51e895d649fd953d3694d2573d2a857e274d264ce8cfc4d5a4ce4450d1356c868aa1142152ad036db55b5990893b0a044b92b3f8a2d35615db445588d2accb448cb7b94758d260b789a57450b7a2a257741)
(k 8 14 0xa5265410f7b0a82b91815868693823c9356912bb2aa95aadee1594d586498935dd1449cce26b10fe9391a174aa9c4aaab5121169f13ec30579c4daab2cd72554f7127131163f88d1fcf94992e611232055a2366a27e4e3f89aa4c9f389e56225c4b9b5a22dc2dc7a2ad84a28aa710692aa8aad2363dcfe13e9a9c47f235274592e6d15a166ad3f8551b4e20dabb2ce4e7950c847ba2632d13389136050215693a7f571fc55ccd6232c838cb7b9c4a3a6a49ac4a5a7a2adeea1b489ea5e89a849fa6624df224d274ce26b1a295344ce30af9eaaa2ee0e2fccb7ba27610af5d9962eccb8389f7b89f899c45b93e3dd763dd9622caf89ab642a92361c6427b855ac4d109f589a271a18a15b8b1166a1938588e3612268116250da43e513589434527aaa93d554423dd1338c8552b5)))
(br 160
(k 8 16 0x1fcb71c6711332af234be86af96f5916e991de205479396f4905ba06b2a48a2bdc7bda4e325071a19479396f1d1ee38d37514aea8a69ac8ef2dd32a4cd4a296af92d24d5822ecb14d68a246ab2cca4aeccb8ab44388c338cfe4696e2f2c134454ce5a1a6ab1ac93d27aaa9752f2d25aac4d11c644cb13456938c9c7babe939fc8d07160add1257c7bc9cb7344919539391ab1a4892cf43891a2dcaf3096a8907f49c8dba88956a45f247438e752511340d16a5a761228b39556ad5cc8414ac32ccab3f8e551d26187434ec5fc8ccb8a96319655cac95d1dee1d56545493cf456a9a15b4530a2450cfe5ba4ec11de31e4e46a457709)
(br 164
(k 7 12 0x5147b976585020a5df47bd35776148895bdc2888734937acaed83091ee3dd3324a56a1ee3549431ee99de454a4e5ba245496e93cf58238d720fe5bb04558feb12869b95671aa5da58458952ad0fe5496ec18e8b12b6a59535db04b957c4ed335d9c6a91128497216d569e4a958a3471adeb32128e959265891d8a99623b1555893234959fca3c9cb74d576d1)
(br 132
(k 8 13 0x7b937768f7b68bb4bc5dcdd3b08faee6e9fdb6b20ab3f96f431525bc7c27e86a3bdc49e869b94349cb79daeebb211ae878b3a38b3958ab2ccc34ae3e4adee49cb75662a12220ed287869322b299789a5c6c93a3e8da3c4ed2b5089f294a948b1c3055f52e86ab0e6499862de27375dcf48d926619662373b1232b4dd764ac479a22a672c8d2b5dd0c7b8accdd775f3f86892148aed15242f7468ab1263faccb0a42449a260aed6e2648b24cab47ca687d44c87608c756aed5345)
(br 144
(br 84
(k 8 13 0x11347c5f93e2c55e8b0de3d9164f5334f88f7bb2c20d23438f61167b6588763889a0d6e24687d0c458f77726e56aab130f645a1c3dced3ee3091a3d5e23d3e4f483cccf76593b17c4fa44877182951eaaa7c4091ead476269313558935489062ea38a4483aa9ae3b4494ce45b8cf74f82fe7af71ee99a4e3aab1c622caf4fe7a4f6aa38c71a8a6711e8b46d3fa1a3e50c9ec8c57cce0e137478af9aab35d27e47516579acad898874ec8da2c9ea869bb061e57c0d656c4d4347c8c8faadeebb)
(br 92
(k 6 11 0x161575451c7b916e93e84584ad1c6aaaea8a81116554fe488b78f962f90e33dec2aac7427dc628f61494ad58cd46395e1c77b1175b1caab52d5f3f87b9b471966794696e38e6b59)
(br 68
(k 7 12 0x514258cb59ea7595a41e4b5acad2b1145acb443946d185762ad165159962522f908727d76718f92c58622d1b3955626691a36bb30cabaf9fc91a26142c72adc6345693e4e21c6bb2acff2715556856a4b5915e4992e79589a22b24950a348da4624e26285c6b7)
(k 8 15 0x1612ee9db0458a84d111e4f8ed4d58218ee31554268c9c4790249ced4d58223d62689fc8e9a28d0fe5b872a8f3d574ed0f738e7a38ef276cd5421c4479fd624f535688d0963350d2609a2589fc4798e285c72726a68a34f3690baa0e8eac51612339ac576145575254f956e3156aaabaa2a4caaabaa2aed220e248d47b0ac4728e29109f38a4a56a8430cab5894351459ccd775f3f85dcf51f142246f224d4748d4558d0c51d775f4689e891a968f20e86bb133a1a7aab14771962b39393d5bbe42de2a3a8af9fc2b4eb352dd8254c5dabe7f4d562688ed284475c64751eb1344395621c75b52cbb609a2af9fc3b582589a3350fe4995e4b9a28d3c87f1628d2ddf359))))
(k 6 9 0x4f49158446d64499222b20e28f49da562a9122556c2acad4a196e93959142b095958da458d75522c45d8e2508891c47d58aa42c6d291a29615656b25))))))))
(br 91
(br 137
(br 93
(k 7 12 0xa12c45094a54b644db0407f8cac68a650ee4f88d1b260ac68a2c51d1414f4ee45b64d1a99cc24cb12d4e632850d5a8d11aa12429a952a524db24b5872925222ca930cd10e632b054b9089527c9b1cc659f8c11a2731965b370a2cd5829d06b378a14747521290a35062a7214fd2d9b9194b52748696c7)
(br 73
(k 7 11 0x5149bb34c72435b2aa8e8c725d2c4f8964ddc3158a0c253f486f6404ad4749f39a973b2d64fee6a597e19a639ac329f460a866e41a6c304652064227612219232d72d13b09b191d39955476967b11d6c8c136a424b465166813f98e8b)
(k 8 15 0x1432b20d1d12a4b8731ee76bf202aaa3a4dc3dd9ca0a84a0d56564055547676c12ae2ae96a4e7320e561ce76c72baa2aae3d88d2b2992954d9d8419fc41a6e6b4592b5569656c56c7d3d297299691d22d4b175aad6d3b9093b1629ea2e7ec314d4d59a6381caaea0c049f18ead556b650435ab5550d71da58730e75b23b4b3d8adaa661c97b1a974527b57232a0cb476953a09579e957a5c24a0c9e5610c35ab68f9cd4b9d94154c7f3b45f8de4b9064ca77011062a49980d54118b1206ae26682ad121a5c74335ee31cd620d233fcad16b3166508ea4dd3e66d062049d19b292aa4ad665080c599293e943a728655ed695a76737b8d130c4b897689cc4a59b37252c73592118276c6493a430115a3364e2be4329ad89d25caa89aa0d42c7040d55068eb05c69b)))
(br 145
(br 89
(k 8 14 0x96aae3bc6b1ecb7a5aabcad3e62eaa569cc368fe4aeae0f77f2e494d4c8da2d8cb1875aa95a4fc9c549165d5253f85da295f5b6ae8d87f20d472b49f9389f38cb124e42f90952e4a13e6825051a12760bdcbf255322554a51495a87a10ea469b45fa0c9994c242e49d3594949531486b6294fe4ed260f6c1aaeb1a385c8e6b108b98a767b0f1a290893486b24c8992843f93a45ac65214548557c4961cba875b286adaaca1cee8315)
(br 85
(k 7 12 0x24f351ec4a4d23dd9498a5290d4c5fd048ca8290a34b289d3d965252694c94a4ac56d0d37264509a34d2951a334bf35ce522c95a0c245695b41a5610e66d2c4e93749afc49c86522aabf719212557650454cb9a5cb63e1432d49d219ebe4469322b48335d553445fca4228d29917290a368315)
(k 8 12 0x13d256ada972d0b14a6b6a5c84a5cfc20e869bc6c4696f51d325292b13a5cd2d3b8f8cd14d556874b08b4cafe5309286b7aca50e8e172b12767b0f162284408ee45ac4adc865217ba1a2caca7a90d6d3ba0c5495a8e2435b46c4ac2515618549434c55a2b4831d6aa24e8f1b4ec418ea7b5f8b14d4456569960b8c4a545275f25491b2752a25235d3b2b4dc4ec7cd627a3b1ac505298a873275f35b2524ecac4a62b3713b1f3b93d49d3b21c5092a84a2ac326ac1718f90cb291835b515196871b1213dd42529cc1cd275094a4ab8d06bb)))
(br 157
(br 93
(k 7 12 0x4648d28649aa6ed29541262a0a3254dda52e8452852b0c7bd4f162b1218791b8a88ad051a2a721465da4254b752829a9b44850144a3254c7476a6a454a1c863a4fd45484f728695c3ca991b2766f15589014254b49)
(k 8 15 0xd697425150734d8a13d84d92a6313650d548ca6b3f2d9350d3652c47b5051d4b884a2b6b5566ec127a5062ac7126294a93d852aab274fd2151602235418491d23a998aafc18d6b555822149d2a57e23ea1aa6631ee8f9cc58d82e395aac608bf8485cc762a262a4c55092deadc3e56b3073132932aa529ed7e25c733068aa4c3ea62509ed826388ec0509293212924ccc5361cca3d0c5fa4d564046894a651267b455671b099849418a91543d1b8092d45496a2b595344cc742761e2e49d8aac5352de71915a39158ff0cc624301287095288a94a47e82a6c244df16515094ca3a51693012b2a4a1331aa88cc267ec3))
(br 141
(br 89
(k 8 12 0x12f2fd2111acd252b12929fa54d5ade4ae8e2527cc06b67194b1ac6ba57472027cd6ce3d391c90a6221521335f221466db466cac7b8093126458d2458ca62a5d28e20c7ba9a865cc32a2a3da4c6892b1ed82372d22fcfe54e8a23b193508bb3a87299394548536f724a949314a494be4ca3e5014244267aa2f6c9ea53993d887cc52918266c0466be44ac265651494c26da2535f5a5558ad944865e9f9431b420d83690ce8090656d15217b88aafc90cbc5f8979786c90bdeb616290b04bf7187b9c6add152112e5086c4e92eab3588d2a63da845fa1e9d0be5fa5cfe73)
(br 97
(k 7 15 0x97131b3a1d21254a3a5251e3a4a55abf27e5fa6e28495959dc4aa8e24c89949769b05dd0e425f92a8328e287319ec3c1555a9b260cde3a54c9d0c652aaa812856914ad909d5889d40d24304eea9a66621432117eb5274cd9494914b654a44598e4ac7466d367b011b2a3965528b28e644a1ccd28ea1afe525b49b9ee9b0909ecc5325c89927a6cd24a48954ccc5622fc5fac65315)
(br 93
(k 7 11 0x609bd5f4dc55656779294d5ae364c171a0c18c73588c138ca5a0d2a11ad17bd8c4d89ea429b3987756c90ab6d73bd07530876b93635c689829b318d70c6a9a6ce67191d0c1399125ac854b156a9cf446982f741d0c77877a0e861dca1a6e6e93)
(br 85
(k 7 10 0x9b4dcef35c51daf531ee9eaaa404f7a48f7136cd1eeadafec63dc7fa99cc4a9ee779ae35cbfad89ec045fbdee63bc4f6b63f9ef732bea6831de5f8f94572e4047c9cc2a73d80a2a83ad85fa0cfe454405156b98c425159ea425fa0e8f43080d6d3719a68983434d9732da8ad8cadd4d435f832ada8ad0d0693)
(k 8 14 0x15a8d274fe3b8874b89aa74973986b14b3122b5522a7d4188113a4bac43e8be43a652610e9716a3fa94953dafc1153b902992a6624c69290a12c126e4aa422867ac709710f0643edea38973bdee10d47a98f70f74592c596023a9af832ca4496b5308ab44d617c6898297a38b17b98e861a3013b451549c18bfb5d8cc1d0c35e027694d524add16c643ea60cc6354e8643145b1863a1bdce617f4710ced17e26bdc8a890b45ee750c73068621cf750890d1dae894192f1064863ac17195b1f3434dc4cafc4091d39b444c53284912c12b650c5e42446942899bb1d269b)))))
(br 149
(br 89
(k 8 16 0x43d09142b289d24aa13993e4b5152ecf4b28e64f89d879434f62a2ecbc28b6349e8255c13e41d6532a6a3b8b2b2a4a6229759535328e945a0a6b632d2a2c9c4ea6d82424a9454aca82b91065a54bc5ac693d4c4093246d15a2f7081a094b425159490f9a8f9345414051acd09bab84d96c9752e8a1cc9f0e64dbde5a2af5329745938a4d4cb951450c99aaabf298a89b232b954c1acc668aab4587ac4a1a8215a961849d153b1a97971b8c1334c7b58c31c6c13194a95)
(br 97
(k 7 12 0x51d495d54328650d53979194c5494ad8c293594c94b5d2874b14a52e535710212f294c8812e4997c95510246d044abe452e5e25d0f2984d144399a2752a365195b4add7d629e9572044ea64a584cb4af92e292c1264b98e9494c562284afa6e4bac65315106454c0a6f010e655516b1358aacdcd720cfe26b3d52cb11ed770f)
(k 8 13 0xd76f1fcf72971f0fe7b8f796a4e4251522b2f19af7b19cca39158f9ee35cc614160bdc2f9af1f39d4c4f6128a8c618cfe0c71549e8e55c31d2d158fd0c253094558e141b1aa6f74bc8760901455a28312e41a128a92f4f44e942730832d941bd8a139a1ca0a3a979624ad8c9e9624aaab27609092b2954bc5092dc5a4f3d63b8c43a4e4dc953dd4bb1863ab27ba9763165234fa31d42aae0d062843189b35ce671ac441a5426cc6718c141a1cf7a988aaac87a97832d2a0a1f532128aa1e589ee20d0e578e393863a62d130537af15f43cab398c67189e86bb)))
(br 113
(k 8 14 0x18b47d379f92f4de8a96afc8a955a2a4e25aa2afcc131ed67b11d2c4954bd8263a6c1029d202a92157e4d4bf4bd82ab1ee47d374aaec27a732f687638849ee735f8f9242b90daa12245aac627a6d2651dbdb0c4aa8e265ca12b158eb053611d8ab04456ca456f6bf5593d26ec31123eb64c15dd0c4858651d554750e516c6938872629bd8ed6274a92e44c5274ca3a47682c15582567a5893790b0c7bd8c418ee870ef275d8852ec9d25e9090e4ab1c8ea1224f1d80b0537530956197e1132da2841b0c9b90863a6cbb9f8b92ecc79384ccdd350b1ba93d55506a4c84305365dcfc55976638b14d583278084952f49d624c89b58d279ab04939411eec639afdee3029faaa469374cd045cca62b5b)
(k 7 11 0x4c53d25309129b292944c5494aab454fc48495418635553f2429fca57f7b129cb97e4a58e455019b9094842dac6475294b96715a39632024762a2fe537b49a6c948e522df22aa7cb968a484d94f51f9f8acac458f2e58eab411422fd215c88b58ca62b5b0c19e9299085066eb14a62a4c5374a612535354a49bac68a0ca3390e834de7ebb2424a53d364bb9f9654f61e2e5294de134b)))))))
(br 97
(br 154
(br 131
(k 6 9 0x24ca2ac447d3d5c9794f5424995928e792e5632127e498aba672d28e6b95b210ef4ed156214a58cb49d5cca45e5599089dae89d3068b01)
(br 137
(k 7 13 0x6097258ccc4cd62bb15532d2350d25588b149458d0d722e2bb2875550c841264e9625dccc5dd6c5dc7c2e666a5a433d60d04bcab2c0a960c799a96c109f99a76ba50e422644e98359a2c045094a8e899a54af0aa5891aa12957695b64568afb094d9682c5ca3353a57d0c66d36661322c55b435368b29)
(br 128
(k 7 13 0x2075752c5097b27d3b332c640eae13294ac53d286abd645693256563a5998a1aaf99a5b94265599996355d4b163336095752dcb81161ab84cab4d91022b5324fa761e2c4d92f66593e9d12a58b06675d159cc8c74dd29c18b1294adb6872ac4a5b094b9795914329abc844c929588a1908a16c894a045feb2992b272ac4ac89958a353a0ee72ac58345)
(k 8 15 0x1433124fded2b2ec60b1c9eae452e576f1965da77614dc27cb92950225a810fe8b2556227c6313e7f60d242549d2b5824cd324cd725d89d13ad9334a3cb45cd7499a8f4558c644c9422576f5e54719b3d588abdbc22d6252cf5476ccc4332b6de686919572bab6a76a5de56f6c8b11ec6cd5e8e2beb1284b99ec842548d4f9321c48d5094a35d1d1419ba62a4d1c56ec2a2a933328235e422ae633d5894726eadb64adccd2656440a8b49282a4b04235b25fd5799c64a38af9ecc53a2b43fd6e3f03))))
(br 140
(br 145
(k 6 11 0x1212ae4ed4b52545baccc264b9a0a42409623354538cfc2c68e11a9d24ca395ab19994b2ae3f0313a5351a5643fc7d330925313)
(br 73
(k 7 14 0x1012543aa7447cc28093a56a048911f569015a84ead4ad225f341166578449b280a056a4dd5b1d13a56ca44ea3496a1e4856511e4a9de3bad45a48d87b2c308ee469cec24852d4ccd78771ec23c1adaa0d6432adaa0ecc9992d32b06b6a83479b8a097444e67651b34d13a8da2a52b10af60a62588a2984c1a08e54b63a94933778e212930a6280ad4853053626cb12b4fe99)
(k 8 16 0x133413e48fd3458acabc8b9274bb145b48ee46972b1998b14748d266022e48d26446ac6b623c9d2648d8fa5213a449215cbe4751c6605093047980a3e9913a449728d258b9266b10925a521da85aa64b1a2c04daafa2c68a5cc7cbb59292516ca44d032eaae92ba2c068228ab2ccca1c7df2524b931d618e91f4069a47c3c945b292db8ac51d2eac0903b1981ab8b123f65a2a43410d9a2a5b4d4a7421f294a74908f24ea665165227565242898fab459a866ca524863eb9be9211632d424bcab73f28a13aad84a42274b53cc04608790f2ad808e52353a1e4c158cccca8b1bf8ee469731f4a6b2811623968a2c64212e5fced4b9f89fac456d5d4317658d86665845b6c25756dabccd2180898a6d430589ed6d32cbbb0ccc5893750d773b52e1e47ca1d054d848a2ac46093a6c94557563612b7570d93dadaabd360747)))
(br 161
(br 70
(k 8 16 0x113246495271528ab927e99a2614329081aca52b10ce4592fb195f418a8b15063ad914525281b8881b09291024ad8542264a10cd4f565a391f4aeb22854b692b694a5697d8c559734b1655564757a0c245055a5285051dba90aa56c9475556154d4547456ca494a9244d04459030712347903130d9acae30f588b11764568e22509aad0456b1297ca5420e256a5f29252b8ac44550745a134130e33a3645a7f1d5cc842cce519a569424b1ca54d454dce6395c63951e5dac84e8f2b1116a14989d2cca6a848aa423cac4ad87945ab5024a487da56355c58ccc58c868e282e52754b01)
(br 77
(br 82
(k 7 10 0x46d3f27499a828ea5220501276b198b944be929892b4be7a1027c9e4bf94c242e67a2e5471733d5d91b23cab584aca3a712b60217649be4b123655a5ea12e6661f2b5124851623ca5e7113e65ab65321)
(k 8 14 0x1731d05cc857671be456d7671a6639562405094c53226652454e58e9334749e8998aa668f07f56e2a40666ab10116331728993e51da98f99eb8c90ae4ba13b01172bb0f2e30eb291831d0c12cce522e029925d64116b98a8e5808b9474acac49913a449632911e599562b35358c04fe0b1acc54949295596658c06b646c5891d5cc8487a437d2369f9494764287e3c84a1e265294762a9fd65c6304509824b0977f16261094c055a13b5958b948e88927e42b999a0494892d04525624ccc5298a92b3e471a64b3ab25fa9a4f913298488aaaf3115758a5c92ace1e2c51d2f72923a94c545cae22e63a22ce542653570a122652718b941d625dd06421f29533498a52b122aa0aaf212fe67470a184912263014f4bb243337c85acc5322fc9d15a8122499242a1948ad132c18e8791fc8905d3fa043fa542eacd6293))
(br 63
(br 82
(k 6 10 0x1314047293b331016b91292c6c204f23382d9e69619c5c9e576558894963627d2308f31cab2edd44a4f2ad49517212caa68526ca91a66b21e5122fc90a2d4b4aee709)
(br 145
(k 6 9 0x5dc85314953d24245455c854b40d04425126c89f5cca48fa2a4251546e5298a6490a361b3591565dd04abca62a51d151f33d87a26b1)
(br 73
(k 5 7 0x10923f874dd4b05d569624fa2c23cb3588732d4aa92c6c43d62bb)
(k 8 15 0x2922acad808d798a645cbe42e5f28e8955892b16c84aad3227aa9b04b93e42ad1e5152a4bac484895b960298972992e8b91d4849418a8b52b60298a6420289568895a9215cbe45c95a559154c92f1d25d6417315425561572124258c5492c3d162c63659d2f2c495958d915611e8956c0444a4af92e6fa0974b4ac478971b13a4ca2c45932c08e54051eaaaaf1e2ac27d5b2b13e8b5fc4ad5a2fc8f225564056a4b17e448abccd1e2c4ab45889256b62b49595b94252ad2c6f6ad8adc55095155695d4c3391695ab689a1e7cae6b2811b25c8c1364b98e8b92028ea833720298d4d615892b2b3314c8b19492b3e455972992aeb1ca6122249527c4bd6c8ea5247494ac6ae2e509a0aac42556bb9093724b5362cb3162bb879292649b92e559ae5f966b18d8b14ac589725cc8980aac13aee6747))))
(br 56
(k 8 16 0xab2541d64298a4a55a843aa4a98ab4a2a7a4864ab92b23e67a98a64206a65c866d4cd95a4a9a24b9b8849aec83a2c977c851ee3219e92127ef992899564cc8caaba56f998ac43a932264722ac9f14269142752c48da7e72a6646104a293f4cdb35915a50c84b14091b2af214ce8e1454855a58db46549ca4a5947b4840d756363923ab8b5335294c66628444a04508bb5cca4b190d044a531729414a5315a8c72ab294c4b4aae8798f3d8489313ebb203592c41faaeb68894fe7a97ca458d0642a516a295012b294ac45dae6422c498a64b96c8a9a7b592e5831d)
(br 119
(k 7 14 0x99d044f5324bd2b28f6955e8252c24aa912498935d8728895ca068215ea125451e4640a2c5da4d6224cb152855ac445ae63b210a5508b18a9615a442858973555655ab0dee42424a3ab252c86aea58b1a289d2be67291334e9024253253541609334a5421170f0b5ac90249c556331)
(k 8 14 0xc12e45060238e629916a56972f917294a3a2bd41305314c845475622e4f92822b60238e629912e3951e5cac4ba1c68f91660a8238e62991825cc7444972f925d643c8bb2d5125c84a8d93ab04b98e889242b9949313055d58c15731a0a531546c6697f3343d3211c99d94cb2243912e46d165d58d1c4c899458f926495419014784a8c14b91f65095959cccb598405328313247d3a871324052a8f256975a92113a44ccc849ca6b26654e42e3266a5c7d5622c4b9177f11e45b944a92e6110faca8f5358858a5c45aac995ca045d8952c65625d3d256362ec80cce962c49ecc67e2027c9633d4944a9f24089d4c963318784ab64b12e42e50abaa4a390f2405025c9624f202998835da3f6d0f92e4b1459ca57d06422529ea9383102652d290ac6a5d04a5ad287cae12a5))))))
(br 70
(k 8 14 0x1412b3151628ea82455459ec044dcbaa0f2b48d2fa09374bd23a6c2466893565236649fdc49fa061248cb8b0b47a289190249ac4a18aca46c84557672d6562137acac452ae63a0adbea4d5929458c8e522c52f41e832119a4e8a6cdd2b4be122c50120e41933099492911301424a0a52a1116b9909152570922a5c55924c8184ca463d022c529ac8b14994b21b6a6caca82163595062a126b141c99c4e522673d504cd282e513aa0a7b452c251d3256c56020a1aca46499032928e4992bacd04a0a529ea9446e6e97a474d848d9123acac46c9752b56246d731d162509b1388a142b122e4a156ca499a274190d7c4ee6e29656978892849993348e2ab128ab99484a6f61e4ba1fd1258646b114a588569555922652a121255d0745ae642ef)
(br 77
(br 119
(k 6 10 0x98d1d374bca092d7ca5298d4c96a8a90a2b5b0b1a3a7a43d773b2422f6add5d2f52e531328298915516532b0812851d7c8b914b59474f9908bb274c12c2a69f28aac4a19892d162e52765333)
(br 182
(k 7 12 0xb54f4b1aea8db8c58a824ad42bb0bb38e5b1d28245533092762c2abd654d4766645509978a0a841dd13295024cace570102a6e32acb92eac6b24045c96315409414743f976b1499332ec99a5e9dc054b21132225424e9150eecd486fa2fc58b34e31632b17f33a3889cb456c854a17f1b44c2cd633349933267134aeb329)
(br 175
(k 8 14 0x4cd7671be4609731d2667189891562425314c899948b18e93338c3aca51d2028a9c699258449731d2665589771972b120284a62992ed6428706a0a5622490ae4a194a3a0f644b94952cab3589094c5294c880e0d414ac284b33d85fdf54d348b9224cb3aca51d2022fe2a71a64962ece31731d264405214c5ca4a8b959ac4bb472369592b46e2a424f91f255d633171858cc41fc9758c866628479113568e51dd627f25c44a76021d54d1723897f7d26646d33d5aae65d1c71a569994b89d66528125a5a8892d49790933988b19492d4c52912b097189e9fc9712f090fe55d2f212c24cad60256d2b1379092b1b106a58b54860287ccc3b93e4ac4d7617e43d6331405094ea9423b332668dcde0246d339887296640ac65223a79225299089929450ca61293)
(k 8 14 0x5045697671be44c9f25cc7415b41476025051d718f92e6661e5219494145490c0498a4333121a0a6f29d087f1219da7ee323a90ccf1e810b9284f6497069590120e99c84999333158931a69374ac4ccc5215fd2555e824c501504baa82abc863a4255732cadb8cb7ae2be8bfb4c6ca6cce534724a6647b98a56404b92ea92ac2f9a09314ac38e637541c8aa425366333589014ad2f4c53226701133312025cd047c9125cc863a4cca6d54a6da484d2e535909f7caba4748091d13d3f9773358cc4989625fca5ca13358a03314a53a4bc50cf44e977311313c97f298493d12f332b28ec04bb2ae97ca642a523a3e6824cd2f4544ea6e97d0460a2b1d808b116250be45d9622854a8e9e480982999885297f31175a0a9b374be1223ae323a8123b1b90890a26831974b267372fe5293))))
(br 119
(k 8 13 0xa143d451428eccca289ed654d4c93d52c2484d241fce324cbb968a39269923e8aa043fa9612247150958aa04265338aac5834127655e66112a12e42e62a81a0899a4cb49125cdc499b5a1dcb92e93bca9233ad6483d056247c9b902b15293b8ec84529334e89d40982275090fe4eb053227481264a5508afa6f3326655e7695c3caca571558cc42750213a52c251215b89a9695c253222a9923cbb13285226a5a56516468b2757248d454cc49a56586471558945454a2cb45864689c849695e4eccd4329)
(k 8 14 0x20299475293e448d32b913348e6e4ce26b117e4aa9448d335f96648d131633335d6c52929172992c62a213ab1cd63968a52c47c94a58d254d878f927b7f5355799cac5fa2665c99d9d5b44cd635c51d0159d6d133d92d4ce574b2469993348d6626691a3e6e2b341475294b54519aaca7b092027cccdc64cc6b1559ea5e832ce56ab12b44d3e13758c8d2a2c52612b2b4dd1352aeca28b3afce3a48e3aaab620547958a6d9d559b92915b1d2b65fa6e95ac4aa11f3738d122fc4ad66b14864b1b)))))))
(br 124
(br 79
(br 93
(k 7 12 0x4fc99a7f5f1bc54c8c2d4b139d1448d2a44aac59ca42cc939d93f4b6668f27a26c56ebe55c844dcf6664f5219db1c4a8939e9472866f9593d5654724e7691b444a9435893311ae34a54a2c44cebe87a473d15e50d334d9239dc8552cb)
(k 8 16 0xa1a3c47a2c514e6408ad2d51e9b16a56c7b4189792ced4f4664f296ccd36c719ab909b4753f4252d1363da76b524aa921c4ee864a56a277435c89b4ed532109bd792d5166f2f13646a862669b4ed533d63b8c23cac9032b11f236698e48da2ab0b181a76958af1635f9989fb1d374a490a6e63902949c43a9269b0e2ab09b489169eac68625249ab44b5213c94548ac6321294393655d419dc84ab2bd1a1ae57a77214bc4ee429792f0afafa333350d3b35c049e8ab2b49b4ee42564a597b8c4852f7193d8092194a24a1a764644dd0e662055a930790dc49a6c99cecca25a714954a0d4771e52f3eac552cb28e9e9454a45690a9d998a2ccd3d10b2991842a7458d1529959270812954793945a1ccd23689192359633572b3))
(br 76
(k 8 17 0xa5a3c45ab4ab2cc4896ab112e559627112a555434c65e5595e568914b5629b12d49a7a3c945364e30f64c49e3ca4e5e4a8489bd2324d62a90893b493a595d4b65e1e4a928a9158c649ea82949caa284b1626f48d528d13b4deca5aaf64d876ab69ecc51da192dafa3210649d2d3b0b1102939fd0d962335d1064c53748c2484d144ecf284856aad3a2a54545c9c1278b658a949d16ad9279dcfdc638d451525ac74a2aba56c7f24db22a4611527710252c9dc7314b41b545549695a93a96ca6365854924f411dea1a4ec897956ce351d1fbaa7b3127a84a8b292bb190fe549df2d91afc2328f589034588c952cb49849ccc8dca53611f81a366f07d2356247cfe0fead1f53b232044c6868ca4d56cd156123091074540c9b122ab5fae42631b4cd2755831c9d66157316693d08559ca4589663fa4e4dcc68a26c55c9e5ad1)
(br 82
(br 147
(k 7 12 0x4f4f69dafc59d3d7188720e86959ae6394328698c6ca1c8c4a90f3b5faecab89532a82958d70bac72e4d12b94b46c4a8ee47ced2b31891254d72e49dafc1e6668d9419db1cf6b312f1ec87638872031b5f9a29b24243848b8d7e15a38aed2aab)
(br 161
(k 8 16 0x26c97a7ae313624e971b236ab0b53cacc21c80963832b8ab718891e456a445aac52639458c6d0343e8e262569e4812c53624cab2c4e212321214e54686c9124993d2f0b52cd267913b45926b125552cb1561cd25564893f8e320d0e274ab6b82ae669dc844da674b2773d21d8e0e645926c714b8d8b19499c2b6b3c6d534a6429e8b5589bc5a95b254671e44da2e424c4d9574b59f8ba8ae419c6128765aec38d0eb91ca848abb9490d74a0e74e20e32147490a7731ba92119691c245b4deb9c6c5dcfec23944a64279162915688da7f5d27eb54864abf1665d5695aa12d1)
(k 8 14 0x14b58a7a2ad2a6baec9d95b4a636bf1ca394a0dd642485de8d12b98a524f612ae9412bb314956a2ecbf908b52ea56cb44fe364767721b69de9b2769fa7a909214f498a3a2ee424927a8e886c22ecb924223e7a8ea52cb252c7388b94bc7921d0a4fc5dc864a48496a42949c435cb390a3a94d86da2e49da46bf77aa45592b4cd762fd6627f3127a1ca4994a3a98d84555315d972639c4978f243a14a3a6e9e8bb9fc955238c3da56b30bf97aac71a566391b5f9aebb3f89ea8294b6456a4a2ecbf31eea364c742c84aaa7b09252a0b951a24223d315aa1e1ecab99b2c35c7d2cd311667b3c8891c47b2e90ec720651e36bf345375f)))
(br 88
(br 101
(br 161
(k 7 12 0x81a66e32fe46a7b4558448a07530ab9997f5a48d4f68ab0903585375170e6709526d6a0e7212d57654c4aa6cb6aa68d4886f1264d97c3e8cf3b54c6c1bd1e5990e149ad9db1b43d33499e4478be17cae11a8ea8a912a4cd378914850f498cd0ae8ec850343a2c38c6b47916176c7ab29b0be8b3789997cc78adaca6c2fb5d262b291a4d0f3f)
(k 8 13 0x2d4839024a917211234524296ace486aa48438cb51f6d1478185dbb6a6245c65ad532ac7b99d7c90a8a4a4cd5145d95a5552321b6857c8490925a2a46be8d107c389e206a6b0a9a11e652547d3889151d2b928c3aa67b564479164da04123333393f46d1e2fa4ef64f57558423cca4a9c54db6891a3c11f33aca8e91abca39029bafaa42bc79908448874092a8f4c56a4dd29668485c68f2ad3748828e8f3292a711274d16a46c955212a489dc4cd1e245ae98dfc4892b6915248a368b19))
(br 104
(k 6 11 0x49d2d95a052310e24e7321d6a4e89da2a5abb0bba1a4c2ed6aa28bb96a6c1cc8d25aa2a6ebe51523a1892a749b2864eb3)
(br 92
(k 4 6 0x814848ca5248e5a9d28a90a442055653566cd)
(br 102
(k 6 9 0x99a8e9e95e8da6c9391b1032b4d8568e3232871b478713eaac918a2c66ea1ec9125c9491e932e899a3c40aac90c6d5325729568a9e4440ab2732529ed969ab3)
(br 93
(k 8 13 0x4f0de7690f52d26a39942b927832442e931464e29294548652486c256c90d0ea7232a64b53a559194b5212468b3b1529689d2468b2b28a399474895b50d0e4fd2d2ac90a7f6125a48526acd4c96d1676286b59bca1a4cb296b478d8912428d2c21ee4a38aa45d5619ec9c2368b192766b90e394b53992548d0e46bf11a478ab1ec8da666f25494a349da2c932a82ad1e49ccd23578a2a349091e46c9c55927433988d49caca8e49d0d0e4f5492bea695b31065516369fc9522d9)
(k 7 12 0x13747c8d2b635d0ca2acc499daad8939ea6c408de439268b0d63f9261c67a4de3eab2c64fe8658cf649c871cc39dac9fa4f7b4589d245560f272c84a3c9d454b42463254a4f3f9d89da447d1ccb2af639a1eb6e315b155addacde2ac59c043d90ee32d7294096556d291de8d2529b1c6ada53434988d50d2726c2eacab3a3c6c3a9754952256a062ea92b95550fead24a91558ad1d50f28a90a456723))))))
(br 85
(br 102
(k 7 13 0x8d56446d226f1ca9391a8112226d27409d4809229588dccca91c6862464e2052346b64459b28fa662065647e467f2ca4cd1b37ab20ea12748ab6668fcc499a57414b529408b32bcad91a744c5214f5334887126d1a1c5523653d47ccb243232426ca531b1ca2463733a1899a463293)
(br 74
(k 5 8 0xc6ad2a4548ad1c53abf16a244a1768bf6746546e460e2652674149aec2d491a68e2d1)
(k 8 16 0x11e6baec5d92d81a762528124e36c712b0e6b22d50291926d11521525fa18a946b2c228d2328da469094b58e5d93a5089d689733d11f5692d2ce662b4a12d63616d245265a53d234d624640a2448a4c9ea92324d86b46ab5962468322438a4aa114244adaaba8248ab4b55d973211438f8a1a42b3999378d899a44972d41ae024a5127184b9ac9893d26a965891274b51965a93da25ccbc84a8a2468f23a9108b244de47d021768f24646651f480a355220484a34535c68fa45720fe8d0fe8f1723652d424e240a2c1fd27235b28f92780a455a1c4ad2f651527b2b8c719773b122244a6244e22455b231224c5768096d94c6d3abf081459014890346d2354821135294e89122ced47d7224491aa4458892148d5496ad935d761558fc0c5f9371b6388d2d5961770949c4ecb5a287)))
(k 7 10 0x50b64b9121568bb2cd525652f2253ac727681a465c86c90294ab3215693abf0abd6642cb15a4e82449d2ce86b508323d6a46ce344aa58e26c449021cc8148ab5961c4a1ad44a93a79246a913a910f24aa857693))))))
(br 99
(k 8 15 0xa5a7a65a774340d330a99e8892a4af650896090341d531d1194d43e266a99e9634ce4e7b08b246422a4b59e927242a94ad4c9892b40d0e4a8a91523059743092d0d355696a26d530318238d53339089ba6c4853754b8c93b2e5e1c638d0aa91294855260ad4b99ea7c599564857b1575f3f884a5290aa4b94d8409232136490aa425479a9aee4fa5f092e686484bac250f93a949a88ad0d355593e0f2449229b1fd195a8c12453a5291b38c9091b38c476d0898d93b7193c7184625a762cd367b2429154a4c4e9125c9022864e9c4812528c902a92528c94b40ae6c246522424a2a44a51c6c89124faa6428d)
(br 92
(k 7 13 0x9eaac5162643a5e9ea7c4f556d914ba2a5a9eaec4dd2db8945535374b52fb0902bf1334ed7626f034ad56294b159d64439064f956234c158576274a5598995845fa061349142598812855644c38d84815fca42749f5992b425562ec9b2ad7f19)
(br 93
(br 96
(k 7 12 0x27552aca3a9ec044753d80d241bc874d865174ae9e523210874d879365225253b31242aca9224e9ad2493c251648552ab0e659839a123c9dd360e23fa2e8660c90a443f9ee6a057348da4e93c7b54a4ca49453984d9cc4d9966e559231278089184c4c3ca2733479011ee43cc53a9f)
(k 8 15 0x38d8494a3650ce647c841fc8d90943388a1c5662930e2ab1214c5264fad44a94343d1390a62a507d12a45a362a8788d21f35ac879276020fe46cdd0f26f1328a87ad2a4984564e252ad421c8da4cee38d1b23d164f9e642274acbdc1e6d2286ad49692acc566244c23cc23cc843ccb43c88f2ace2b51691e6ba96a7632b111e4ea6e26e95276022547d9092952899a12a2c043ea6e949471ad1f21469234ed33559094a52123a9aa3294a43332baa2a428ccec94a3290c8d2b6b88f11f0726e1f48d24a9347c4db2a92628092140632296124d5094c42ad5321465ae29447957194c5b29113580a52988ab24e421bc7b106379293da4e4dc6f1ecfea52ac1cc911f4e22872344cfe9312743d0799a569f145566429a91394a35b2a1))
(br 96
(br 79
(k 7 11 0x9b937af9534de869b242a928683ab6b7a6f3526a0e35b22b4724e86cb0a14d9355993549d973316658a7a2accb2ce43231365890e425499e99650d3559cac23e7a5166a4dc9fa6f2d11f3d848812c2a9a3cac953450a14dcde4313)
(k 8 15 0x15d2b3459aa7b0113a4d603491224b879524892fd3651d1d2455e2456721196524409e4bf4d95e57c31d0d67310a12bca98482bf5d4d8fe939533d24e54c7419475276bb35809351530928693a6b01a48599df4316677cd47f17e57c9ca49029a8af2ccc63d90e9b98a642a7454b495cf6122be4397e9edc4b124e5fa7b091273da3a9e91d5f93558a6426d354cd666249d3528693c249a91d5f91d5888143cc6924d4458b322ca958cf4bf1528780893a2ca913d49cf658aa649ca98edac1ed1d278a1c750624493a2c9ba998c49d622033d49cf624ead24f01a98892a63a8f90aac60c59a44408ab2bd1659c548a92271091599fe86204914543b9037b12259903434d8579ed521cc8f196579564f07f59996579ec81a0290a466a93))
(br 95
(k 8 13 0x43c3991ead27440e4218471b093a8d2621fce22353aab28a5a93a52c0443d1d819665590fac8d72470f2b2a48fe4b8f2ad908792760224ab0c750111555e8693ab6624044ec3c186429696a4ed8450e27372ae32b10ab38881a4a5240c56ac66243cad2c27120456cc6125744e96a42d16021835b557aea74a4a9ab4abab54b63299276458f61ee664ec8b1ee464ec12f019d88d265166310145a1cada12908429e48b809067b71837accb6a0cb6aae8b8191340d36102832671d20699c0556a9)
(k 8 14 0x46d1349ab49894a4fabcab115559c45593f2715b351612b88b122933995e55a3424c9f56899245665589f0de41a4cab3893613eab242ad93c2452445aae44923210894293548d155a26b5d10e97d153a16640d0c40c9d6b010ab84848accab4e8935a818c71aea74b4abab54b5331923a9aa4e46ab22d452d3a9ed16020f2a4a8e808d94563a49d3e8b22a308f2af081a1a4eb513649c9b449353ca46425149d22a95a6a27b5938d0c4e94357d353c8914ca6c50dee2662b279896115a575229593f1316a4ec0632b1))))))))))
(br 142
(br 97
(br 128
(br 143
(k 5 8 0x52cc74d4b318e54d572b0c155951a9c0c31cab95c5455ea6558ab63a6f33)
(br 141
(k 7 13 0xb0be53626d261252a792241fcb74b926585491e4891c52a810ab116ed1d512113494ab04baa9a0c25d255124082ea9a9b252a69fc8d242449c4f2a516e25536a189b50cafa872d2d4f20fa4ad25828aac4204b1a4a521373111ab30de8f0aa37d0cf241ce329252c8f4323d12ad16a26e9b2dc89968d328e9b8196716f3150e5628e9b2356699)
(k 8 14 0x14f51c3fa6a55d474db1c4b98e58553b396f54c36d868e5854da78995d551306af3329eb38a7d1d5659ec253ea73b2a66388d2569b55cbc5bd1e13d5851e2b4b194d5c5bd1e2d4b12b6534f2764a9024fcde4212b37102949f499a6e94d9cb39588123d379a95f10343d9c96adc3fa52484b347d5c50e429acdea6254b507940ab453512a563c4c4ed822872b31e2a2569b34c63cd44ed474396895aa7370934d9569582b9278726f7b11b6fb596f24ea626cab1f2b3aeebf4309b2ae86958c1a9d1e4307)))
(br 76
(k 7 13 0x2d52d182306624d4b53067a3048dad52da3847ccd26162b954cab8f91b23455a3646ef69b0db356cc0c989828c85aa7319718c18f83acd4b53048fcb5622c471205032a69a96e20536b327db30f1c6306822e49eb06724e52d464b1949534d52b40db31323e256712069593e9b235b307252b8a622ce825243f9365bce49ea5f3131341608c11232de7260d0572504aca8e5b92729236d2cc56315)
(br 96
(br 131
(k 6 9 0xa4d0ca88b1a4a6c4d9b22ac9f26d76293434d44790255a6d632104b4c74326d125b4d34d543a491f50d734105c95663a19a62ee6a3b53739)
(k 8 14 0x139151a9c848c96e07f3c913215892156a4c2e9022c5ca204a9dc55f4ee421ed575c54d1633b59a6cb4844ac6929e9595266231cbd1d67259d494d63295162b69213d93bab97a9708740a469d94348dda5d93599a7c1634f4789f6ba3e1571f296256c2930abccd47b0ac63269840b64931b2586b2a4a32b19a895bb4891ae930fa58553409568dac537032a6566928d84a8ea3ece549698a4d0d3308745977531c72347d1b3f8971129527d6e54d332733b19695c0d1b4dc545856221cb4aa77157caf88238ac279ac85bda4a1d65121d572136a1d553d4d410e814d95f498874bd6431d2e31d264dd45b24fc9f9b2589775118e9b976abcce324dcc7126c8b64719434acbd4fe6e26d8e8915799c6422a814d8892d4854b8bb4fae68216e4f95ac74dca1c6c4fae42555e5992e4f9d4b5943aca469aaf67313))
(br 92
(br 144
(k 8 12 0x5e46b50c5d9b2588d92c4a79d06b5bdb225dc62b44bd8563871364b9125d5396c8a325d6255c54687675ddc49ba9e5eeae4dcbd96f57a98d92ecb1afa467f12e2053648d3b4f89f0ea9b25dc61d53b2bfb31fcb3dc5760f438aeab0dc43a97a7f1672f58c3c0b15690b551564fd0e561039d0b14d92f872b24096e7f898af97b43137534ee1e23cab28c9ca7e471507f4288d26eea2048d1d4e29c87523456a062a236459c4568ea38984b387f4b92ba39e5630312d65c8ddbd472ed1e2a76f2ed47b392b2acce9514f6e227d56bb1292f73a55d1e8707)
(k 8 16 0x12d1598193ed91ca5ace444d07ac8d98ca528107b55e72a6a925a8a572883a2b493c856a9b290b5b8a53390eb193084fb64ad1c68a89b43c6396695c4d076ca1481aea41d494296a72c950225a8501947a42a049d90b7181a6ad917a83ca48794323e2681c644d53f89a0683ce4e35116a2d4b8aa72d17b54e268dc5507948b54b632295510d647a86719cd843f93626e1e94801938a4a814d6a220535aca93036c894b9428f038ca5279968b0ca62ab10b32d67e4a65a2d6722349b4d440a6b510e5a8c646cce6064b53f16b398397521489ca45691246ce62b41))
(br 88
(br 138
(k 6 10 0x565692d289ba84a91230d249b9e55a25f59526c3212eab087956cc428699c8553899498d83f8ab45a348910261113ac9e55b29)
(br 150
(k 7 13 0x2f244838a2cb36ca82204afa86e52ce528cc4c23c9ba993172856c84e54089ba9244c852a0d89c4ad586a3210f3353951625c4b9e5670f0e2a691b3c96a0f35151e4298a330306328e869a8d94a53707)
(k 8 13 0xa1c6c38aeaa6c3c45cac525538792589acc9d9161fc8b1cc43a76a6a06a624c8b1fe361fc9b13681097479367123557031694a5378fa469993f8384de333f8993112f334ed3715155e62ef2a2bd878779fc55a369b46606b51619a9474d8a9a0499a6a8f46c9acde1e4d4791023cd65492369b95f26b795a4f24deb2a4c3e624ce52e50f236559196a7ca455ca52de5255eb3b1388abdeccb53cb530e298fe79b087956863112754ecb48b5ac959d89c44690218d5f4ecba54d1b365595a4e375151c6aea545ca5456a51d3d30ea9d44f2a4d842ae5edd4f2ad8791b2ac55a36d89c48d95695953a7a637511b3cab4a796a4f5472d4f22d69361819471b23c96a71049d4d372ae7a2bf1b2ac49d4ea24dcaba3dd4ad27aa394394a924a55151cf25ad860f21)))
(k 8 13 0x139484950c276a52b085d9268fc3d07a88ed5452990ad4909265da3e1c52183a06a512d9892d3885d9c7514a642ad14625ca3308d67191f3f93b4a4874995110a719272108549cb55a27681c84e32067f52a04214bd2d4428a227b395297a610855697a71a895f1d53b2b49ba9eb528e9eaec294b5a19361c49b5dc1c4d92703908a8d352524236ab4a540a243e8f226d19818714f83c91242c85517c89490e9707190a8cab2569da7d02262409e49acbc22686b891b54ebe3a9532367721095a36409e4a34d889102793f890dd48546c0c51a7a10b2146849c84a34dc1c16e3fa14b8a77752e29da5339909554d55908f42d4442ca50218e59a077108963c85352ea9293f4cd0a81a0c4d4ad9))))))
(br 94
(br 138
(br 92
(k 7 12 0x9138d45490625e54154559409225459d10345a5655d555a2f68b10258ab36b2aec213e5ba2c7b2acaaea5690fe3cd64e32111f46d561576b378abac88daacd325e7bace8e146ab34c9bd7caba8f43918369c44c9856f39132204519567136858a6497a8cc21bd47204f329)
(k 8 15 0x1432873d13d81d04a990f12691a8e7faf8d35ac6f51ea262444e82b2e15314f4afa8e91923b5d8686156895bce4a196e5692a50cb73e96a584224793edd43cd564298840964409a45ba268359161a196ea0a62992865872a9eaaa50cb79ca6241d23a0d2426ebb46c27cfa5d565dc9449be248da6e2cdc412523419c95f50cb74844dd6f4e4e341156a99558dd45122a68f4dc5bc6c1e49149cc4c48e3414c923197434ed2b17e9ec6e92126aa9139b9f421e7238a24646c238a049994b44224692bea8cc6d2151a9ac32128731ac856ac32134531a496b2054722693102ac927b111a348933889f3c89330ab446e8699d8449a6652b1))
(br 137
(k 8 13 0x9b87ba7cb5a6b3b4bc478e7231ee31ea250e7ab76088916ef72a248b8d7339182244c19c8b58c749cecb7a8c64a896a4cd751133913b63d45834105c93361388934093352d622e4d19c8b5296296f74ccb5aaaa6a32916223d525c8bb2c67a71865ac4bb38c71c8c48c892c4bb549ee763442b53b94ac4204ad0ada58f73b48d1e48cd6a9499292e4cfae656d4c9e9c72312938a7218ea96095b3b4f836ae4c127a2ec9394aa56f21)
(br 131
(k 8 13 0x276ab11e409574111eb3ae4a4af23093f44889608a4aac9327d6223d73210a95884f88dc8d7653aa42ace223723b0ac6422c5720de49b12b4aa4b3d2455ce4225574160cf48da56918ab26b21505825c82b2a4d0d3590aaccb58979554cb182ab53961286526463d88f49c6c589a2525414e582ab286589395058268cdd77471525a8b9182ab9c863b06831f1620e2a99c9395a846d2b549395aaac8da869327e4329)
(br 135
(k 8 11 0x891321233913f215cb8c5995a4c8914644c5194ab06663063e93102236a9989a248c9f4bc464aa2f8fa95131465c68760860cf4b3996719674790a9c51951489525a9a222d1b087a1b8d37989518c84993f510e260cf417e659c6ea565825d55b4790ac4a89515a9479089ec851231d5346d222628f46c9bc640e31b9e8712b6a3215488714747d4d1b2733768851ea2b52a2a906b9e4b53895b215884f6de27b39526a68f27aa893d9ca62126931b13e5bcdd82bb)
(br 129
(br 144
(k 7 12 0x5fa3640843d3d1ea911e59ae4a39592258220535565475cb8c9987922582689529311a2e66a1273310649d1c49cf552a7099a4c97d1ea2aca829a8b9505599581c4f21c553514d6624cd51156afa8347a1843aaea3b62712ea5aaae2d68f613067ab1)
(k 8 14 0xafa86b12676111a3897244d444cc645a55958cc44653227a99225725449ea3299159a8ae453b44f33929a8ca6223e6f2948fd1c93163312be9d8c75bd61a3c64d1a891f0e38ca64d12669d93e9a8a1b8d1fa391f91ae6729123e9988dac6d22c4a70e256a4ea22669329c8fac24891f29ea2b99c858da422523392bea3a77518c899a4c8ca9c29671496a22ad1bb4ac662a92624894314b5a552a1cc5625053968858da5398cad44d4a1a6b592644391f4cd2655d3358aa66258559133ace045bcc75868eaf8e34ce776926631e8eaf94b9dd463210e53aad5331c4cd3d55aa663e644ccf7286e3b28a5a7ee350c43aa51231ea29e8b44a8a1a7b477193d7b9514653553d86726d46122444d4444cf49aa868cac682c1))
(k 4 5 0x389236913f362712b63f51))))))
(br 124
(br 140
(k 6 9 0x3c97258cb45c5312c65a43d03b4aa4488c0a05312c65a4c54d16359586ea196b129291b4ad49da661264fa3c5db1cb9878b7266ab8f89daae0751)
(br 135
(k 8 15 0x2e48f9b22fd4e46cb95da945d996b116665a64236afae2630a7b09733b17e5d8f6379d54a46d612c27b176519bd6216a8f1bc5a9727b4cc8c3649187b3aa9d4a364a74c86f146599967b58cbc5497231cb50b99185fd0e76bb5289da36bb5889b28d3287043a3d7618c5dcec97a1d6a568a8ac2611c49125f71122b89d45da1c4e58e3991e167214c4911c4ca2ec99aa6c33b5288f48d1b25ea3ac251e6ecb08751e3628f3b21d1ebb58847afc99ac2479479bb2d32931322c49329d3628f435d8bb918a724cbb69adc266d116a6899761479431773b17733639434ccd39b9729f)
(br 129
(br 79
(k 6 11 0xad157a1a669188729e5eab1636134ca3a02b50a321d0a92a7251d3b276a328653a9f2f5689b4ed4a5ab1cb9)
(k 8 14 0x5f89163a1ca92e44d875b88af98c5c9d4f657c7591846d665a9727b48e762b48dafcb511a54936c72e4639725a8b92d7062e4e3afd1c5cc8c5f98e5aced0ea51a22e53b3d95f4ee461b248b2c65ad4a991ed12e50eb112e5f9a2698af28ca711e6f91854a7296afc69ad4b9438b32d4b93da6450d2e4ad23439514f60e2aa52a1c9aa9e5e14f21254b11553fa1e9e3956315597a66a1d46ae23e910ca48c1c2869dd44af572da3287f22eae2952348a1c48a9d7e2a4915c8b14b41fe864dad4a8a7291688873b50129eaba5ea76984d46f4890244ab44692242a944dad4a1a9e50dda1472f8092f4ee7a5452d9992f54e3ea963aac4ed62529324d51a3644b521589e491a888dd4d2f4ee864ed2f4d880a8eb56989b136b54e4a19372d123516883a90e19c659da945a88354aad8e93))
(k 8 14 0x1664da946897e992c4598bb9d9ec32cbf4bd3b5284dad5322ed62870bb2fe9e9b865aa44ed4b51978d12fc992c68e2a32f18f3f1624cd1ea6932865d50231dda21cbf2554ab58a8e345fdcc63a269e50e4e2fe6e32cbf26ec797aac4fe4212ab568898ad47f153216992f29ea1a1d8e132b52a57eb713359831d5355ccd3b5dc7c5d953658996989b0a5b1aeca31435d946879d8518b95da9465946b1266462654352c52d9669d4c26ca90e24d953514d59631c5fca5615dcec5dc8d262a424e769a93b5a90a4ed535112b34ea327296a194b50ebe919014a495d46772d28650ebea9a5250ea21c4859ec844f646a992947c28ea2bb9dce55615f2ad773b4ac5cc8d3f07))))
(br 128
(k 8 12 0x62541312bcd549fd6440d1248da4a48b52b5124889158c845593e2cd3231d122dc710f26597e812654a1e5632d1715867a2fc52d6aa7855b1e7b1b44e4220640c43612c234e5285292adb485aa9ebf0ab24d6aa793ed310a46ec2c796aa45f4badc5819e895a6b894c97f1dd2710b3d6649ea5ba9548a959c9d9478da2693c845bcfc4fb4258ae353b49572272125e5bcfc4fa068fcceb22a53526cabd0c96c1e92c10851f479aca9252519409194893b31c5bc6c559532ad3b8ddc42dc5bd1d2f8de242ad8e5fa055351)
(br 131
(k 7 12 0xa1b04a397521ca9a4e77512a6a3d6451d0e918c7499234f85c912ab12b55a2c22556c711e2ae869f60d04488a9dc682a8855ced235c8a90914d8893191663891d5d52ab152992869f60ce45c96112655d455329)
(br 135
(k 8 16 0x2c4b32ec38963591132ecb35c93b4cd8e4d6361035f5c456ceea7511515655a2ed4a4f56956549224b711e9f6094316e60cf42cd6e49d3c9d94f8db1c468b522431e9e5a9135348d264fa3c24e761a6b724c9fb8cdc2cd1a4993e8154847a6e6baec5867615271b8afc4ed5a5a9232c34f225493eb0563212365a94ab8aa24886998e9b893166b78dc855257d234bd3b2dc54a644cd1e9f6084fa65710b760d84c4ab2b8d444c93e915cce45467663869aa66a34e9319)
(br 137
(k 7 13 0x1725b85bae56f9d8932dea75116e5455a528acd4d232dcac9129f6093d0ada9d45790f3692245c6a759588bb24c60adc919264fa3caf8b79dcdc5fa05532115a9b8d958937352b0da55913e89608b7176a9a465bb057341058cd52b969372e67f1916e5a94a4ad724c895b4c90afd5329)
(br 129
(k 8 15 0x2877d10e55c6c50d6b532765594e21c90a5e9f56b1c3891a439265a932bf0819aa861c4814d86ca16b2286a9a047da48919c89ed0d1215a691e5431233515a71043d0ebe97a6d262aca4ce431ab2a4a7296cd431d0c51d2f98971525359ca6d322a34f18f2b2beaca5e31e7aa9d0d3ec12a25f840956b514a112850cf39558854e5264fb1c2675755afe4226c8925641aa67d08a40a14a7a4c9f13e4c9572b24c9f5573960aa48d95950ea60e2ab54d6922559526424d42ae8e97d0e625642a69256549a1c84545362b47d9a949a1cc4a8a874160959156a9d445593ba4a862ae7b211b34126a4eea2a1cc57eb109b6096227aab21cb892521c9f1ee94c8e3460952b8dd6a22c551ac8abac6a88ce45aac91a8e871ec56a4a9f13b51d364fb068214a871b2529327b122a8a8226ca9608c12a57eab18263a7e72b9)
(k 5 8 0x12346d1f2d49907bd264625ec78da3ec1282526623bd2390ac4244da40a92b9)))))))))
(br 145
(br 97
(br 131
(k 8 15 0x1b477204bd272968a3286428b12995c7c7ca929588f2545594a8b90aec27aa1273417ca569d27284982143294ce429312da0a7227a99ac64248424e42a12e43c95e99ac652ef15966c7db893db096255e822ec56973292944592ab11125d9634190851d3d5893d5dc857a4e41ad6f2ee52a3c84a3d64364c117b0258cf4cd958409164988b5dc8422d3d5da3ebd1399493a4f5772b69896a72a2ca4609733d1471573d90ac5df43099d653d4e99a4b494b35622729d5c91326741608a14cc5cab699a7a4f4e2bb051ab479336529e8ab99ac643351726c840942a0cae120449b5092157649a8452abed92e4a1856ca4a0d24c24a4f266ac6428d)
(br 137
(k 8 13 0x485392be7f242609b3352722e6426ca349cc644791f2ed724e652d32529c9094a5395e9292c5ca6754f1fe4257c7d1a646a86564e49cca4d99a88cce458b949ca3284af46ca128ca549ca528ca7c9aa1e20d75a7a7eafc86ee872728c85092652a06423051927f2b4851650509465214a8949acbb22d3e2be9fdec47cf74b22a9e94b8fa9e47e7e8b59adc3953f13e304b1729667fa189d9773f8c890a2c9f698486be8d0fa38d1f192525885cc85535ea7f43252d34380ff21afa34b0a8a948fa27d1e59c64486528fb4cee5553f2b627e53210d63fab68f95394acd6f572564a555276bb4e4a696faa8fa50cad1629452ae440a6450e42b1305ca4ac5894b214d52a54d3f2a61bd164723e5d8fe46a6a8c9dd7a50d5523cc12aa22d3b2ee8647ae494a649c93994a853f37)
(br 135
(br 91
(k 6 11 0x13babaccbf4ac909f29ade44f89cd55676505cc8563150a5849f252d7d51662514b99cc7c142f92c53a0bb98a42b1a28b38d9214e5733d10e3e53217e8f9ed1555d62242754ec9952a9b47)
(k 8 13 0x1b3314247788d598f92c5354a915409210f6ef40d1f6113d7ca4260a13452d6a58a3958750eaa6a54484e647af5775313d3fa665dc6c778932ed0622b434793150c7f0b190a128d71935212acd0e3e1fca5a4c2352abb28aa9c7dae4ed4b22c7f27ad31c66c8935bd592fe7a8fcd46ca128dbba1c57ca5a643aabe4ca7671a185fb65652d71f9a9a65145dd8448577536b8b29598fcd4146bb52c3597e8b3f8e347ce3430ed909b28d34d0f570b92733b2763394f2390e8b0bd98a7290d2dde10f535bc5ee2d1b32cbb3bc396da14b21396ae173214c45cce57a71a1813d7c97abb47d0c47d3cbf47da60ea5ec842f6428499c90a126ca1d1b47))
(br 132
(k 8 13 0x17f370daa2c544c9da3b547af9fc2cd326cc64508a1769b28d13e43887ab921a382ceb2a6a66324a4ab26494a1d192564ad0e3bd7ca99214fa6250eab373f8ac97e95253211664a656af8d94867ea3d2d6e28eb31432b2b33f1724fd3750c851ae3126ac8a0a048d2f49b93fa28bd3f8bd51a663218d4c9fd452b757132e5077ae877a9af44e4aad16aea3cada64fc2ce969bd5c504c1634fe6caaf4717655a96d71161327f7c87f5ea1e862649490e22d4b4cbe421ca37c8cd21ca34589d4acac95899a5a76b35bc7cbb96e29a9099b4335c408e290afe8e294bd254cd2fe6e0bda2aab219fa5f1b)
(br 138
(k 8 14 0x4849795934c7f90921a49651a77156672bd0892557a2328914755a775952503411432dc8da0a52d91611564f94721949614857a2344397eab2744e6429f1025ea8e82b90ef50d212e6722e4aca425cbbc77d0cb7a085b856abca18afb0a15df21046ce642a333652a1079a4aba4a8e328ac1585714087f2dcb99c88d1fdb25c5592e5195e8ad8f6559a65ba8650cd32df12c1041204c1ac871d5d331fca3ba85997b6b4fe5f193668294a6457561175b288d984d9b8d242fecb4517f1dd823cd663256549264b750c4fe8e0c28f4fd5a5dc668223c7f2343a88f2e50e23d5555bbe424945251655ab4aca43612645e8b759c6e52b1)
(k 8 15 0x13f26ea3cccada6ea3921a284fd5d3751e6628e52d6f792ae8f2ba7d50e7ee32b22eeae565464de671f10e5ba6e27e8f5e5432ce8f1b13e27db299a3e54d450cba9ac2a2cf423ec2a9a8b3326a54d1b5167a11acb2c34b4ee674f26a2c575566669ecfc4caa6a2c7dae4e42753e9ca573d3651f13e6597e2fdb28fddcafa7e1b34f4fe7a8fb5d0e48539095d55652ab5b9aa32d91357c9356ca7290cf49c9564e6b71f232b68cb3d919ad957339b86b1625c9fd6f232595793f830656aacd6ded911a525196cd6cb58cdadada698a6dd4bea6e998cc7c4f8ee6badaaf8adcdc589b3612e63333ab8a2983314e458c849ea3ed305c9fe435f1728d15d48562274939994d6cc668f03))))))
(br 118
(br 137
(k 7 11 0x25b5553495aa65c5619fd142a7435e89f2e489608b8cd5b34115a4fa6a2fc27e12bd2eccba9859a05412865729059d054d9fa6a2cc9fcd49baaf4daec64a9a821765195ea93d8d917655d66a9166a1468dbcec8714659e2c6594659d7caf589534a48f4dd4a2ec5dbdc8715e48854d0ca15dcdd262a40e256a3d52bd24e3c91223c8154b04589c645b2d3f21)
(br 135
(k 7 14 0x2c44f54258dc4a2945b0cd4599534acb8af68b0917ea5ae236450d7e5dc24b9b085cb65622ccbb25ea5c25834917e849b25c8b52ec5ec24d92e522176a92d45fc24d92e6c21528196649d4e9910e9da4c9ea7d833908729d262949f59849b5c23d5250b4d76342b8af29c89cdb579a2a6b43147baa8a9ad3c9c8a12c6eb3d163495e8d914a1ed7aa9116b15f8a12cca717659ac42ed1e9f10e53a4d8321)
(br 131
(k 7 13 0x126c12f45ea7c60abc3593b498a945afc12a5cce529141a5c257a58481504b15f85488aa993f3926b4160aac23ca15555218c9faf97b17a8b27e86272bdae858aa460af69209fa0b066a234a2d0e56bb212a4a7294a4e468c19ab2c50d7996a6a4b4d9a4a8250465a444eb64b99c8bb20654afc4e55254d45a1af6124e52d2d4811534d4ef38903611734128652a3)
(br 138
(k 7 12 0x991665da845587f59ae427eaaa49431d53b9c8d349d43a0b04b08bd9c8871723dab665af6832f093609032f5722ad032f4b34cafc2f53248942266326ca5448871245324a542232948911c5439caf572a3081b669250c9f96719286c1a0ac42a6ab0ea45a7ca18fe9360864c8bb0c647922459a0677d2562282a7de4b0ca54321)
(br 129
(k 8 16 0x9925a9f121b7a5a3eaacb92f4aa8992e672bf13da2a5a1e4912767211ebd2969792ab32fe122f648aae3c897a452b27d33315045aaaf392f6abd258216a89212911564f94f49b041e5825995ea190b4ca4a421f339424489822cd4321698bf096a795543b2c2864284af4b93fd7c0876ca64b15f89d2645c52256a56b16597a09d6055da0a42d90d95e6ba992a73926f496086c8a5a5aab60d054917f395ccd4968bf4b612426922d4bf5845ca44ab9169db067223cb32fc4dd4f47af44fa8e9ca56c190aa484a422ac9f5c8a2a83094847520c3668290ce57e485968d)
(k 8 14 0x16d243750915e96234cbf5a8bf4e9434d5535d11e498a76097e13723d432124291515761825fc849ba92bd1825c97b2b55823e86bd51891262aaa8495a92991731915649aa46997e8d0ea2853e22d2743598a9284b332c206a6a0926c128a2b6ae2a4b3a49459f851c8346aa4ad90afc599962a4995fa5446947558bf32d2b2aa98d2521439274b718991464aa5f532869fafcb916654b0495aa6465435987b3e52b54d56244549dca721d46bd8f85ed1d3b4dcadabea991b4529eaf937b0db41dd53a78bd2968e54ebf5d27ea996d576434b15d909965997a951964c54f59cbe3709))))))
(br 140
(k 8 13 0xbf2dacd5144c4b350eb6bb29eaba6e538a7659725e853accada96a37793729e37331454856617923d4358b2ca1aec24cb7a7ab6a1ace3617aa713fa28b9aeac6074713fab97e214b2a6a99a5ab258535908ab27c2d68298a644ceaeafa7ecb15648976bfba8a92545bd2d5916190a96acaf44aa96ac8a3a56a924562cb176264b12de8ebfa28914c54127c9fdc4163274ceae50ebe9faecbc8bd2fcfaa18a0afcb12dcbd939417297347aeb8caba96264b12e44dd32bf2f6ba5d451916a59775d9f84e95eab2e4bb2f6671f)
(br 135
(k 8 14 0x26a9d54c40b2c9a8a78d9655252d4d4b7ce53a2dcb126493a9acc599962cccb145599973119655d672d5885bb4c4eee6556b64ed1ba7acc1fca93091acb53d1c2648f54cb9599394d5471f2b645997166732b69d85ee5ccaa7a28d32949f10e4994abf14a4c56651942b709959946b14e8bf17aa314758a3e4993b22d4eb31ae53b2d1e34cb316253a8d733d0d71632751d66276b30bd599967b53865a5a98ac4a52f54632cbd34d2614e58d14539268f1a269a74b94fccc93850d31baa54bf52e365c8914c53a2bf310989c4ada195293cb4439459dabf355893913da9a3c999554e549a3c6c426ea1cd3351d3d9c8e3455e8b14f4a38e74514f1b27a2890e4f5a69d5b8731619ea668f0b19ea669d2e53ebb)
(br 129
(k 7 12 0x21c9924c9f17e5c966294ab27d4f3d04dd564c94ad90671e51b90a5ab13fd7c242a79e94747eda2c4d9afa3492a622fe72262bd36498a5ab1a39314b5398f8989431f2629d13ea72421328f4dcab6597e2c3215eac67a4c447956bd2e458d7e66a9155569662c4ab658b0a8298a64b15f8ab14155b34b98f8d755ca7162cb2e666664d948435efe586c6aad767b35)
(br 131
(br 85
(k 7 13 0x14355458942a1aaa8b16f516ab2b12128d7a9f17a234d62f4cb4389593f394b5215186d2a49ca757e2a4b5588ad29c58a759b2905dac45d9627158485908bb27e4e284928d6b1969610bb54c8453a44a19ccf49a85d9725895c6bddc6baaa3bbd8ae90256a8c58d2ea613b354fccca0852aa451cd65a07f5191a9ed0d35142a99ca671f)
(k 8 15 0x4ca744ca9c4a57a931438d8bf2733d9493a46ca2a7b29077439268f5e83ba3e7f06b3182babf5b36e6b3b916959ec4d445d0e42494ad9694393a1c549459aa86935887327b292e49d1454a57a8f4faec4a481529322536d468d72529ede49ed5449b4c127296baab6d54829652bb2a6358faa7096c86529faf9291624fccd3d9ab2c5c96a4a49d5d9271965c977212562e5172d5888728a9b994439268f2e57a13b394b4968af2f4b59cca49cc7c2c66a96ccc94a8a4e9729bcf532274b2cdcbb0d19ca5a588b1668cb2e4bd2ee432924e548b12ee6b331765e9729bcf53ea3))
(k 8 15 0x38ae4bb32c569665d9729f0a969976b712240a525c9274dd521c472a053a13aab1ed6e1fc4995643a454a56d39272a089d98a444ea52ad116834cafca49663657665a42294995fa54a38b932cbf4392617e43d5d27558aba4ea3a7ebf4c9474e4b2cacbb3643f956bf5bd2c51d5f365762959613ab72957f5917e2447f5284eafd6e28b4f1c665d7d3f948912b5556c95310e2fd4e5bd3d274fd762e453b4c5eaec486765b97a2fd32b3a3c6ca08bd14248aae72166992f46b9399b9811f6aeaba1937122a50a35fa6451af5522965568621c95bf9724694121c95a9aac1fd7e4a59a4aaccbb0a0d4d56a58f62249fb5e564a5379c8937287f19a8929d065da8d6f1f)))))))
(br 124
(br 140
(br 143
(k 8 15 0x46d33282aca6b2b176d716a54a42bd1358dafc9a8a317ab395a862fdc6bbadc9a8852d458b369a26e99d2cab4ad5bac9214fd33a084c4abd456a66d345c8832edc650e6f592aec8acaa7cd466a062d67e90d06d650c8b29a9ac6c439aeab2875bbbb0c4847931ca1afdc65d9432bc2b4854195e9d12b4fd358d9c62be6e95172c48b93890a3369a970bf2c65a174815a99a99618bf20c8d9732b1334318e59d3f5f97ae31064cacc52d2144962bb5b8c74fcbd26ab32c6bb13a2f66e63c0c56d865dd0c534995eb8d274718e5e84b234b9558ab9594b048d4636bd31dc62f463aae672f1a10abc5dac3176bc8a5f9d342a5a5eada8951a090f0c3bfcfeb213fc5d44c5da69a123699a8a6ab3692b2a695b51b285d9ae66ac4990cdb591e5daac56449e9d8e719518db0eeb3b)
(br 129
(k 8 13 0x99d5c9aa820e2baa9b515885c9d4ab2f5412af3599b0c9b8b1a89bf55e664855938c71aa2b11624acbd55eb2a0ccd3e11f375449bb8ca0aaf3355d7ca295a23cd3598a2b356a21cab5f8ab95cd59aca7a4d5b618b32e455afcc72aeafa7ebd71840a3653d5f55ed62bea7b5d5729d1e9fac45aeae9fb8ea2275452acb9157b0972a2b0c4fb1cbd99cec9b969234b95393b998a92d4b9ac8b52e6424cc5cd9d4b4c89f2429321c49ccca75e84cad447ab4b59a5b0aaf33618599169f21c50efeb491a931451a89beac9623ed250c612350ecb15148545549514855d5148d488935aaf4bf8b5b485ad854d25a9930b0c61ae56347)
(br 135
(k 8 14 0xb52549d15a4ea048916a54912b709b61996958c39da7c9aa9a97a642d4bd9d8b726e3623d665353530649ced86ed0ed9da9c5987b4bc9f658969e4b52758616ac376ab6126516b22d69ac30c35266ea289f47b2ea2b1186498993b4a7166b196a5e59e6a08f49b2cd311eb31da5a4b958b0e7630c699662e586ed09bda4b9618bd55c9be1d96b1a189db0ccba5d1c2f45e9ee5e35c9729cc717b2f17b47498bd25e9d93b6997ab318e47b2d3e274b11d4bd2c35f2be4ccd4588eaaf8b14c97b4712e639af3b61ccc28b2b4cd4d15f4ecd5861ecb110ea2af4a290e2f58e931514cd8e516aec313ab0a8a5c98e9f9d8b14d427d664994f61cec5897eacacf4316158ccca8d2e8ebb)
(br 141
(br 151
(k 6 10 0x2c656a4c51d2b698b959936b70915989b122b35f89321d96b1091698aede4aecc4b3659755752d5fa642cd67a8824f2e9fa44a9a69674c4b3aeaf4599515896d5365231e66ab)
(br 157
(k 7 12 0x10129d7e990e651d6628eb366ac46997659af432c71afd325886f15269a87475ea1c5697653d474dc53966cd1215148748afd620b3a5962cb33456afd32122a939454d4521177455ea4c94a662c57f5a4b939475a38a2a64b4ac4aface022da5ed1c934cd5a254a3d3d435db0c32cc32fe0254447c0533488a6c05514a4a7ccd5a29d76ab)
(k 8 15 0x2c4ed0b35fa045dafa409db4d2665dcd45f8bfa6a6b6b27e66a96588cd2c6ee136bf334b1af8bb177455a48095b7719b5fa692b2ee6ab7162668b75ded626d4b2c42d56ebf336be5b67e4acad2ec5d8ad969e4438ad4aa14cda689d2ed374fe6ac316738c8350d325888f59c48b4c90a0c5496b435e84d97f6717e9b9963369e2c4bf3373a32d4fbc85fa9f8b26c5a97ae3b3a3c5e861578815a9f45e96a5c895b39625f99b431624c9ca264b1b4972b3619372fcc5ab6a7de42ff1631d5b53ef27d2425e97eb18bf618954acbf29ea769d9c17689c1a566997b4329658a42b35b881224618916588d66976b116a569625488d44adcb3af2184912c8fa59d1e17f67a1966990e22675d11a59d16422ed3348af52747)))
(k 6 10 0x56cd343d1c5d90e2ed562ccbb4fcec2ded6486be9d85cb0e8e2ecc32adae244d32ac2d5459fa42c33e861d1c55d7d3b98cacb194734e9634e76958b194ba3ace672f)))))
(br 135
(br 151
(k 8 12 0xa71435fa4c831374f94a2569f669a25c8a724d7e9b1335890e498a56388324d374ad6e54d7f1b2cea18a73b45554ea9b645e8f649d9c0fe7b24d375b8d95550c4fcb49d936adcf43454a4c93e5ece6662b63f88d539ec399ae55ec61ad5b4dadca29729f95acc9b922485355093750d4926b55a88b5b08b3236ada9e8e26e5ca9c5ba767a4d53999b4c569665297a28d624cd614dc992f4a2ac4f62c458d1450ca358cdc80a662353b4cd4ec74f8a52644f9330126e2f636a7236a2ccc50d4b9b93da29358dac526cb)
(br 91
(k 8 12 0xa6a8f6b2ec51cc64394bafc845ad16a594d5dc7c45937ad97656cbb9388b1175b2ee4213a8b12a44906bba1b4c22cc72ce5a17e13cb3d5984a5da459a367229652eee52ebf3112a5897f2d19a5f8c3a5ce69a53d5b2b7452ab4d1365997e60d5bc3a8f431de53d66a1d243354b2feaa334bfa1ce6a60bfa1a6ec334c53a6c58a96bb9ac6c439452e428977832f6d64f57d2e6be2729921d6b272bea365cd7e6a51460d59a2a6e5cdac66a965cd7e9a0ef26ede4d53d8f8833fb0c485da9eb4c45927ad84e98d4d2f4fe20c998f8d946c8153acc21d3d484b1398b152e364eaeea72b)
(br 79
(k 8 16 0x15b19645d3c61cdc5c98e9b8d3176c3a6a6b430bba693217745176c72e6be26cbb61ccc8194640b0a9a926568d31ac8b2ed3a334a34f49ea9d8e29cb15c8a30a365ac53d9b8b153535a2cec5a53d1668d2e68e5ad5f2de40a6e639725ed1cc18bbafcd68613659b0ccb19659b6459a9c5e8a365ac4498cb2c6c223c9b29d8e4f68a5caee77210b351e6614658545a1aec5d9725268ab39dc9cb7a6a5c9454dcb9534a2a6e5ccd58655d872aa30d43371624d577452e6772b)
(br 73
(br 163
(k 7 12 0x13714e50c4793b674a8b350d7ea599b39149556ce2c6869bcd421d6a5693d5d8b332c53afd322626510e9d528995349aaa3831eca758cb45095a6c89dad4ad5d82baeac7087b3a62599948f528632eb3b176875888f1525d6a2b129d7b21166286713bca8a6aa59fd8646d771f)
(k 8 14 0x52d2d47c26cd38dd3425f061d69a52d0e47d33350bf52ccd9c8d918f33546621965dac4cd52e6a2cc6b92e9d0a75897f1b26240942c714666ab29e963370a1619322a56345968b31dec316f639358daee3e2736f15b3746c81514b7a3615abd9b95ba282ecc643a945dac469b0c9e8adaea8abddb95c2b5865157a6d14e194b5284bd69d8e54636236a5b095ba2dd6433b0538a7b3a54bf52ccd9c8a1a92d94cd519a8cd2ed3d8f8d31336d4d49bacf432e27112a51a7aa1204388b52b5862d5db510bb9aaa22fd6735d37a1ac65a294b108d3c916a8af51b0ee53accb393563859936c735e76bb17a2b6a24ee6a3f93b4db0c508bd76aa22f67a35d675db4e4353))
(br 67
(k 8 14 0x29cad94e8da6cad94ea313a53b4c2768651839d0ca35887334c275ae18d361cc635fd0c47d8ea352959424aca87214c57abb14e8d8a514ab51164c93ab92f5a614a5e8c74320c50d315297ad35dd1ca2a7aa7a0653ea60fe9b29e8b162bba1851cbba7ceca38d64d91625484a8d7743272a1d2e4228ab12ed2d98877a6b3b2a662d16a589d5dd0e3e11e5f937210b6d0ca6d44d3a394d768a8d4d4d40cb42b4bbb4aa647cde2b5db394c447a0e5fa3f358d841ede5da6a9d2e45ca8b3b2b22e5459ae0c77a6a26e0226abba897d565359ed4e56c3)
(br 97
(br 149
(k 7 12 0x27b5f60d7d30737307452e4668ad4e57d46cb9af84b95c5c9d55fc1850a029ce0d5f4ccd44ba6e5ca8b4d2ae4b9839b97260cabaee8b3b0de419334d96f458992842b8fea35149dae2509629d0b190a05ae4d4599176f1fc5149d6baeeae4ce6f53)
(br 141
(k 7 13 0x15d515494ccb3aa2698b6d0d5134ee2197672cebe4ccb4a5a425f9834854b2fc5f92f5626cd3b4ce45c921334b112e459c6862ed3669cec5c49931e5a50d4f41cc79cd4c989332ed365c4bb3f9a74d0e665a722643193669f6c762b4950bb58a744aa84aa254b1334df35)
(k 8 15 0x14714f4f6de1ed6d55cd3a39353bcd3c19455dcec4f6de63f065d9673b4d92ee6a64c8b34cbb1769d2e4c74de8e364bba6d0c4d8d317e58a7b434582fe6e63e0e7614658ace9ed0c9ea9f3b5dd4c479463d89728e765353b4d9456595f4ed4d12b475dccc5ed6ba38ed364bb1bf63f06afcd43a93731cb9b8abe5ed1e86545474d69652c8b26c17b471025c9fd1631d6755d475dd0ca3976d3a98a52d453d1ea129e810a54089b50c049ea9e80a24529425ab641464bd0cef2babe2f557baac44594628f4353d1e31d36bb9dc849c9314e67651cbd1fd332ea98a7a9c9df3ba89332ec9baa73b9a84b53da99214e458cf68e4d539b5a2c5eaea2d751b6a6a54e7a5be733b52ca9a76a3aee871f)))
(k 7 15 0xb32fcb91724f465d2cf2196b30b31cd8e8daec69ad45d94eb99092a048a437546aed7e0896393a5caed46a51965c8cb5f9394c56a990cd344b9599465851b515764dd4565ac45d8952fc63a8e729889cd748ddd45dd1642bd)))))))
(br 141
(br 128
(br 152
(k 7 11 0x15f145afd94afd5432a72d7d564dc66963771b263d7d6f4d2425f8d3538b110252afe4e5f48f94e812caaaa950e31cbe95140a1d8614ed32a51f4fd262c4b890e21f22bf27eafc84a48a7afd9d6f5329ea5a9257caba88c71564a45d4cafccba285fa6c63ade9a166548ab4dd7c6397eb7546ab2f0a74dd362468612e43a6eab2955230ca7a6eab12d5fa65a73b)
(br 148
(k 8 17 0x14259d0e5f8ce9c4ad58da4c090a1fc308f2b54cd3256d24174714e45bab499a7856d3d43a98a9d0eb626692be82fe72b527266e342de72c70c32de72b0c86be2a69daa4afaa6a12a6284a943d9c549a2bf13a5aac6d36d050d6f6d3034b5a67254d5f19a5f956619635bce8ab2dd9d428874bc2eafc4e952b14cd14588b1284f22850a08da2ac4ad6689318e5fadc37912ab54d344094a2fc63b356e13345be8b1b4844aad534ee9765136264a1698992c45fa96be17e2fe0e8fa4ea62da9b34ca5ad2a2a1ca1ada69a4e8e52cb113252afe761664dd7c469376d978ed13669e341ed524d9a66f08590a25560b326d8f2f1395095252c844091a54b34b112151502388b54cafd6f55)
(br 144
(k 7 13 0x17e58a4ce0912704894daa226cf6958b5285a6c313734d83318412d246a0c95abd0e26cb3afadc555562dca52ad8e294b12ad960eaa52beb1166ab5fcbc4ad3f4bee220e2858ec312b4194e5f9664ad36b7af8933a8bb2fc56942c3286afac4698822febe2ec7341add0e2dd4552d2b28aaaabb3914f3329f2f55d4c53d43b49432bf3954561b6858d868a2a6ab30c54ac6bb3b)
(br 156
(k 8 12 0x2643194b334bfaf869a54bf4cb0c2bcad2858632cc32fd322fd4a87169439320a7b3a1ccd2febeb72ca2eccb4395f34d891a765a589330cab1225aa957e24cc366cec0bf3dd7c5fcec87528873448faaa59afd3221cbf1429b2cd6e2aa8d49d572f0bf528cb23cb350e5a2dd5f5a68a2deaa5546196ecd2aa59afc2deab2fd09491322854a76dd466a5f5557712284b32fccd16eb9aab672ab4bb2d4c2ccbf4c8bb1fc9b34c6697f6b1a654a4ced5584dab4a161850b9444b349799a4fd555faa56f4d)
(k 8 12 0x544d32a269dc4c4aea56d7c44a645095a32cbf4c8cb588bf52a1c34d0e5894a2246ceace54ca4c18ee22c4bfaf8c334cbf438bf4cadc62499aa8a5d5545b889b13659ade9210a56a9459adcd5a4eaba8cbc9795134d8626cd325ea9558d91cb4531c5897f695bd3460e86aa861364a9b8854ac6d2266ab296a33b286af95b979452a4d9a396d5358d296a6b1ca6d1533c0834cd1baa54a3a9abf14dbaa662debeb1b48bf32c49ece8f5545dacc6696343a482e90bb9293895342d6815594a5bab6a353)))))
(br 129
(k 8 13 0x9c9b2a8d7c4db0c364b1af8b127f1f36587351b2a893550e3e2a2ad4e58653d3f0a6ad8c741a871f49d4c5554949893b7af2132c1ce563263557685fce4a6aa5358f8afa349ca6ca92ab356c8c72e493172af863c7cd93a856b1cb943a94b12aaa2953988c7235539caf46888763995235536c962aba8cbc2f52214ec730d5aaa82352659ca743afc52b1c498f629d0ebd7184d6c69ca445f88d2958ead2629ad55b25546cce431db2589c653ab6a33b0753954e2f4529625e9ee5e2e44b596990af2d59626ccb63a942d2a9cb596b10e329e725455d5155590af50e18ea52c4a28d3277511674390af52634c2beb196a7290a6c908ad5365a9cd442cccb58cd58747)
(br 131
(k 8 15 0x734cc9b0912caaa9494e4c847aed7a32cd34189b162cba9820d7abba18a1aee768729a2968334c58cce6a1cc831db43af89d3b494ac45566aa1c7cb4aab33a988fd4c5dd0c4e92a58cce76ab2529a9352ce5890ea58872957ebb12a5faac5d97e9b9d84392abd276bf2aa17b2199b4c5fa6c546ceaa8facba98b52aa3eb2c48afc5d93765ac44d5969912969952a1af68e93242a293b6c4ad96a721e45089599a4c9d12623e8e4392abb6985dc8451e42b110ebbabe9d86117b692e68e51539a99c44e92699976d3a183a95ab10ce3a95a432424accc4195a9315f9092abb4d851e42a2ac493242bb16250a766ac3)
(br 151
(k 6 11 0x256b74a4499475ba9c284915e85bd3d49a69323b4d9b98b724e96b312643b2c5b9474a5329b14fa2a9a5454d8f94d28a914adb2ab)
(br 163
(k 7 13 0x5fa94992f45c943364b9242c728641afd4a33469936bf4c8a1aed7a870972757e1432125450e528925641bb45490a3fa92a769869a87215d844ada95d0d365a5552ca9cd2d66b70fe1332b5b9a617b21334ce1672b4dede11321254cda1840a757ec32529f93f17f3b486d2a58a597eb717ea52653f28b3baa9ab17a8d5a66e93)
(k 8 13 0x484cd1674b13f5fa976b17e4e54369843d2d215d86697f434dd7c52ed658c66d0ebeab286a8a7e50d4b484bf336bec312aa599a256d631cd3296bb26ea1a6ebe19a5fdac5f99aa5d7d56307374fc5d54b98aa35f61d340955d94ebf529325e813a915fa949092aa5af4244ad5fa65262342fcae5bc48aeca7af895a4a9424d7e5ca645daf50e10f4b15a5dc845993749afccd5594326cd361cec5b9266186ca1e964ed4328aa1a775f0b7a1a8a9dd3c6189b5bcfe425148fd2c5bd9d214a955256d912b55c7d9b53))))))
(br 143
(br 128
(k 8 13 0x14b1ec8b51c17f4b49cbca0a9a9a9510c7d592c5fa8c5f99a8d978a321ca1b34d115258c87a8afea62dcac883409535bb3656ab1562ea41aac26556d195846a5ea9aad3b99acc4c87fad95613aab9995995a764e5215b8a9a8e7f4d52b0bad4d3555a9b334eea2256a30b5ada5655b34a695b2aea775312284a538aea16b5b4acab4ed5b2152cb7a6e28ccd52e524c8631fd569dce49a8abaca9b33a1b0ca989aaa6ab998b592da9d0d8630cb7a5290a4e99aae76bb)
(br 131
(k 7 11 0x8b52d471292f4b121c939daec569414d6aa2ee66252bd2524e88d53b36562b4a0a7a9ad545e99b2ba98296738b4a494aa72b9daac55a5627a9ca82a9aae664a5399d890dacbbad7415649ccec5cd1c9095b9fd4c51e5a64d6f90a7e999479c98e86284b92743c9395453a669c4273514e98e6ac3)
(br 129
(k 8 15 0x18e9b8c7b59ec5ccac28d0e2c6c715f3749d2c4193d46939a8a8650c31ce24e51b51a0846d4543a68b9106c79a9391092bd2221d06a9087518bd9e9721465ca9499d54fe425394689120d535115ab1a564b6ab431556697258d3963cd65eab07f29c830bda8d2c2a57a689ec5e97e8b4995158c50d224bc8729d075512da88c79aab557530bd5de82156ada9855ab7533f8990ff5b4ac9caae6ac302b6bd63a0c57a2d0e26ebd34452d7ac74994d5458747)
(k 8 16 0x2a2a6ab2a1a963d9776b2d6ab17608b4cafc5dd0d0e49d1c5190e5588724d8f5313751c87a5841a725dd2d6e2ad6352ea229741177532b6b58bb2aea6732aa5fcd72ed55a08a3a6835e6ea34f6b235d6b56c43aec509464a90eaba996b2ec9bd6e8e8902954741449414c8a350ce4a88a1176b9a0d9686c3039acaa7acc3993abba98a7accbba389eade5e33466d046b8d74baaf5917a55c5db5d462f4d14a8d12f50e265752b59b530cd2e6da5f5419ecbd5650d6b06cd46d74109d5ba8638d6fb5d641034b5b97528298ab6a22dd57a1d4c9692d5b8bda8ab22ee874761cac07bbaa94ab2657e2fd7224e53aae56172bf10ebd17a93129b594a24d8e4394eab5d8c72eb211b715b7538d444dcc62bab2e2c4bdd49938d0d873b))))
(br 144
(br 129
(br 163
(k 7 14 0x9b951b992e69a7ca89a6c324c619354d959a89a67517d6ac8d4f53e5898616a5ca7c9330cc634d513adc497a5631cb9b892f4af4e8709ba7c877192621d2f24c9ee2476b4d5227ab14bc27dc658a1c93a19311c653d54a7d74baac345a8af4639da6c8bd2e5623b4d92c50e4dc8131cb961d7c27d8e2c59a31d5f2f2baac33d2d29ed75455e9694f5862c5733b)
(br 157
(k 7 14 0xa1d054b1a652d592c24dd68c31869f3c8499bc6b9225726a9f4784110a5752cdc479ae38d531c653ab66d27b8b5d5a61a6935be865d53d0dabadb51a27cad15b692674b2b252cdd5218ed74e66b4f13ed691e34d4a19a8d2a2a914ed3b4a96a0d5ca886bd0d374aede999350f3ad172a55aeb75f)
(k 8 17 0x1434cca1d0535136a89374ce8227c55ddca7957339ab0c36551505359b8a09fd352729b998479b258a02509aeaacdcadd0c4091e63973332564ddb34118e5c89ba189b5ed5b9bcd53e1b280cdd432ab3308d6cd053555d7c15f062c4fe5c55f2f6b62c3014e4a8ab49ed555618c75152a8af471936ab499bf2aee32ab6f18e45a0e9ba4e865444e6be9b15ea8aac9399d4c528b1156a56599a57cab5f8b1294809b24dea29f2a291b895f2ac296a38d2026caa371568872acd3334516a2bd2e656635834ce722fc2b4a9a8b64235525a9430129eb3aaf330cb6ca669f0a76597e6c8b999a94bcaa299af6ab2f)))
(k 8 15 0x1475dadccd19ab915a5292910a8950972c30ab27e77274bca18bb68483998ad287595065650c80a8294cac50e569faf8a524cbeddc10abb52d7c584adaa8935d8ad80dac4993d5886d1e577352a25a4b9add6426d6b498a12e2b95d9b3411012b783528ad0a54497685b5937514b9ac852aecd9a0cac50cd3546b22ae6a2ec93366823034117b594d6d656455cd46ba7341bbccd8624c95a8650d334993ebb1334f926cb1ab163694f652185029b959224b15c937162d594fb4ca458ae4bd9993720458ae656c3a38cb0d3999012c4a795aac2ad6a52c55ccd969320249947089adc0445936d91369311655ac68650c9b1431f5124094301364b1959351575199b0ea707))
(br 147
(k 7 11 0x50d53099a3b8c2ec9521ea72b1565984aa94bd17eab27d773b1462854a5897a50d0e26b3b4f89a94aa327294a8ab58a352d0c589352967733286a5abea9b4ca8951a0a9a28e765ccd3af8b1a9cad5707)
(k 8 16 0x4fcbe9a2a0cf4cd0abd96bea9a8f4b1424497e5c92b559672f0a333586558c3a392b102529269e89fe0d3d5f96b51c5dd7ece66b0e8659c669572b32c4994ed3a98aaa8ab2d0d5113e56a6c95aac54b2c9e99b57cab518932ad7ebb9dc1c2aebea989da74a79e9436c856b64ef97861b645589f5d8bb5e986ef9592b05da1ca32c656ab1965657624cab7789bded5f4d824d592957665d849edc45dac552394b0ce55d9acec9995f6993f0efa0cec77ade2c481358812c6b65dcac779a7334d827543399ab0c658872fcb155899b4d2613fad8b1999269b0a19ccd587532569995f126a94d596294936992b2569b34d3561d1e0f25)))))))
(br 151
(br 137
(k 8 13 0x554ad1832b15296887a575f126468b35b9d4aaa1e6b512a63122bea2aca1f4556860de5591832f67aa6d84a2a7b51b18a14f427583590bda2a7b5195c245495154d3f968b3254a99e9612b3455466b01050d5a53559b1af6ba0fa2f54fb394f59d455953656202b1d84598b94ad5a80d467e2c4d912b58d766b191965fa6a32e7e4dc659d465d7d4d2d6ad996bdb182cd729ab049ab66aa15d58d73090bd84d145ccfe5741136364a9aa82f57254d45411865057aa19585ea84b1aaf61546a729)
(br 135
(br 170
(k 5 11 0x153524a9cf5351865f8b6a4eace654526b6109fd5aa693a7582182b0cd5733922a30ca5ace6ad9)
(br 82
(k 6 8 0xa6ac256e932d1862ce5ad90c759a5aa4c2431cbf548b9366a2b092339073618a169848b1d662ce3721)
(k 8 15 0x10113ab112e5396ec12c6bd9ec61ceca19674b1c66192b4f5671b10617a2c94295d6d4b71921305a638d7b4ec50d2d868d8c31c779236d709f9b9f45666e92a84bdb1695a76a5d0fb27909f549221b3491c65cd6539608c109e48aa6024ece356d791c78b2f767276ada9743b088daa444953011a65ea445a9b227cb734d522d522206bf4cd8452dc6b3a5642686c13186c953211266197f010bd90a842e6b22e69256e72c13ceb4cd8e334cf640d2657d4d296bd6192b11b61926a689328d7c56972750d395a06990c3958f630e36bd268b3d14e32747b0c199a569b1865ec6c25d874b3185ed6ca19433727427cbd61ae45ec6cf3970b9126c12fc8d8a8c65493daf5c64acc5acf491474381860ce4a19435493750c846097b09698b928695a1c31d4ba194595e0c95cec38ecf5f2f5876b)))
(br 128
(k 7 10 0xc131cc19d45469654535c18c75872a874eca7a86b0a6e5ae8a26ea75f12159843c0cb36588708754a4c44add8e16e4dacc59926589334caa58211ab3254226cec71370315b59d4c4ba623e96650cad871b052b1c9596ea1a6a9561863b0d4631c58b0caab05671f)
(br 132
(k 8 14 0x2a71512651ca44cafc90b04b309d608c14851250d3b0932b50b0c4993e5188329d6e6085c93a5053e3dcad662cca1af596f7197272a24c52b568bd9c941275532e56b4fec61329ba38c70d25ad8e136632956b4084fb1e56ad10e5ed1e430317e4e5462b5260a1504c15bcad662dd2913b51d14599824dd6f536984392e2e4a141cad5b2eaa3ac69cd2c9c97556ced871f0b76999615154d6e7353d664d89ba85860bd98a445e9724c9536117254d44d696fae8915e952c19c8b319d8529b6f0d29493230502931294c68a284a9a8cac598ceb792654ce55a25cb732c242a92149d5b8f6b326cc36b89b1667b14e2792a4dadc5297a658635ad829317a4ab0ec612e4856e60b4cc30fa54a6c358b98c95ba5ace8f1b)
(k 8 14 0x4cd758258cc45c98339151515524499729692545372b4b5304a2ac438eb2a113e699825eaa6560eea9b0471a6ea99c94f1d446a1c308afa9af68f21182a88ad18254d533917b47908d91b258a66631b1264f91b569411e4a0a24ca92b3baa7592421dc4fd4d7b396095d3645e9b36104fa0493872bd98898ac2bd9cb053256499504ac859bbe5321186d95095d4643bd3f2f6c6a3d04599ee8dca471922cc89112361123515ece57226ca31414c5de8fb0c54606cb15fb5a7eaaacca893f3649998c6d6315)))))
(br 163
(br 135
(br 91
(k 5 8 0x2ba90a929acecbb26e4eb4c4d8bd598bdae9439a94356c59d3ea71b)
(k 8 18 0x34c99aec4854a46d7a172c729d1a58acc3d91e4d47b419662b4a563a0e4b859c6c41cc7c19a6abd0d4b40c6c9824656263b889b1fd9341cabacc5b5154da365da9663af850c8509365190f659a0e2958e4be0c5097371242a5a7b5f3a8ad2c4a112a6b46cbb1de639767b2429aa0663a6c1b48d90375526429aa0663a2c2fd1f90a6a970c6304b92c51eaa92d52ace762729ac7c4a9625fcb5254669a07920c715094958c8519143095eb0c26ca78187b2b43da948ca344857aa70b145925486961ec83adafdc653d1f26a5ec6c63957909835b5579a97b4325b0326a92d2d865754918721287350c111eb190a3284af5762fcbd242a517e8d142c369a1cac8b390a7a2744acdc1027513747966bd90d4da64d4a9ab72d494a9ab62a54356d7b217184d939b5ab721121b5ab72d818952c6669f))
(br 131
(k 6 11 0x1692a495cb55117a54a8b091869fa6a5ece461a769ba5a565b2a0a73150c39da568a8bd8dca430db230d724e54160c941832b559434d5871f)
(br 129
(br 143
(k 6 10 0x27b432a53517a5892b77163630bd9092a58d3c485315e9352a582af0ea22e56568a1305a62bd1a2be6ac30af719722823d962ab29d7a2eaab16a5695646a0d8e2b48d4d58687)
(k 8 15 0xa52f42a56a1ec27ac453ed3414f426c83a1a675360858d3caf6594313da1a253925641aa57a09ba1d4d411528d63aac5e847aac631d536284959666397a7517a65d469e304cb166bd57a7c2ad822faab5a95b2ad8e38cc713d4794aab5e8b12d4c72f67628698acec795a1c2acbdce8d32f6ce32d4b56ec29c8c75158556d6b55e562b56b29f6155d399d8ef1675f5453599b0c598952c431d533d3644dd2b50e7b090f646962a9c845469ea1ce5562c53d28b090f64696321364ada9e11aadd7d2da1ce50e1f55512a4869e65a3c9bab6958a13692b56d55afa6c4d91ab361c6c4a931588639d4bd90898ac4a991a95143a99b254d6250c85561625c91aab9d895262b11822cd6250c8586287392cf2b0c7a1c84caad3314b50f15))
(br 128
(k 7 13 0x27a2f062c4f6c332c45b0430d2a458a759adcb28832cd333d844ad4ad6194a2ccc11064da256ec707b234b155844b1cc15b9194a58556d4d61caca8982699964867a15240cb53d34d2a5883da2c5b686c72cc94cad865d4beaab3d0892665a952c56f5304ab4cb35bcfc22c955b8a9b1c9ab4c638a960cad564ac8da56b74ed662ba69aaf43254812cc2af21a1b1d35095234d611a95418b159cad871f)
(k 8 16 0x8ca52bd304a993e9daec6089f5d8a291aa16195994a322a641aaca2aec4a5564facdef2b286a99534ed765f52917a6096f5369951304a0afc9d9ec5fa1dc72717520d0e274972a4996097e4f44797f212baabaa64aa963067a98ab72b55890a7a4acad6614b4f4955eaac256a695adda62434b242a9b4c1d8d396ab32b4ec484a6ab75929b3d44a72b2d0d871f0afd0d8e516565e8a92cca2af6962448cd454d4a8bd17a50e44c127f619e8b4e24c1584bb99b3d986a9d745f55fae93753ea2b0dd4ada6e624b7a5abf4590c6c69895186b115f5cd862af43559a7599595332d374ec4f91a2e686a98c132d06172ab2dd672b7b8f72126ca54a8ac6362a72b1212f6869d95995b0c5092160b4c2652a5f89958ace3f15)))))
(br 157
(br 91
(k 8 13 0x1864392a9e9ef2b49c594c3b5919a1aaa2acb328ad317250b0d5a31c5197341296c14c6731f10e4a8c3b8ac6aa8c1284a95d8bd2554b9cc6c2e4b1319419fad631eaa22c957b8b32f6371529eafaa612a90962a92ce7e564a9a6a95e858b2663f0114aaa8589826ad1fe198c4a92b4851663dac60e568fd5496a3ea561890cdd452728ca75a613d2c4c6aa94ab312653a6e362b2a5ab4a52364eaa4809b24ae12a13045d55f526424dd1b8cac5770f07b61835d54a11f536498b1305762ecad14a56c8426ece4a6aa3ecad1611a9aa564667ed311651afc90a02c154909485191094a5413ad549fc0469ab44a6b72b5988cac484a8446d52425424cb4c56afd2a4ac38d37bb909566a72115a2b551a9ca51917260d057b13)
(br 85
(k 8 14 0x27a4a5ef2b256275395d8bb55495dad4d4e5ef2724e5497e5545055a9caf4b3698439434658ead4e586282b29876b4a49c9414e53dba932a5556571f0ad2ee4248696554bb9ec6ca1a6ea796651459d4d354ae3f01137af8c130cbfa78a94052254ca9b648911258d255a2836b2beac9b2a4eb4a5959011754d6d2bfaa6c111aa9aa672273ad27256a3ca59296f57c7babf670d64dcdd4f0c749887b7d0e37032e2b19229592b55c46d3e722fca3aa92112b2b1754964ebd7b8a9af4b331ca1ad64e6ab2b8f8952c637150ad2eca1a4e8fcae1223ea94ae0217a91264a9153012a6548bb4397e46d1fa5b045e952b99c8b917695aa65307)
(br 67
(br 70
(k 6 11 0x11e3e9ae6caa48d9c6950d9588a350b0c4ab2c40d624c8e354afc61a5630cbf81952b9136619468a91f1871b848b942606c7)
(k 8 16 0x152508b4639145119663a0463ca4425192e48cd36e24c519408a194af4899c681a64819c6778e2485a6a51965f96a63889aa5762a5034c8bb5e9a45f99617709227195e8d9425014652624f39495314054a2fcb917e5d98e9322a5ca128ca62bd348a1176a9262bd26280a948b6523228e125c871a06a9284d238cb9596b22a4b928652304b92fd3247d0f41c90c4d0340477a0638ee24ca537724a98a0365529ec242a35689d0efbfad23bab58215b01449b22b48495952e72a4b044e95b610ea165354ed4451a057240d0f4ac5ca129492ba19a63666a7108181a569b25298bbd42c310347e427798e40d0717250cac8cc7d8614ec12e493a857a44d0341d0152d04aca923068222cad2452b2c2a28a78dc3ca295a48a570328b159093f244ad4ac4eac25c8a78dc3d158c903989214ac5fc0c40d7e60aa602b1))
(br 61
(br 187
(k 8 14 0x89a92b32368aaa293929549094e531aea92bd2a28da4e4661ec721e5d63e296267b90143c2fc568d21e80a2ad326eda43c4998652b4c61a3487a6ef634c53ec2bac4c9ba9f1b3dea243d1b47e3293c8435d7f4dc619471f1a659d3e1e4a60e5745dc846cd4627351275daaa49d1f9c85fb4c63acc58a5a8ca3ec3878bb54cc383897554ab9ee484eebb1a69189bbc5396d545353bd865c94b4858e2a57a25c9b2cda703)
(br 55
(k 7 14 0x304b92429a93677a8477a326994450ca45c9423f07126d4231d52930952a66a4c5de9390f405158c8c12fccb0d85f99713554792ec7eb11965f972484d92745faa4a11525fae47e8d1364dc389370fa88c32ecb92fdde939a626c9c952389375117eef34d270d89b1765faa45d97eef34d2716a944653158890a5271509825c8d323294a1e84aec4097294a8d52bd166147195e9825c8d75f99699)
(br 43
(br 199
(k 7 11 0x455134046b97ea59014bd3c32d2e47d7f073365d9554e5015f92b4b8bb40cf7a591340da7570bb28da72713244d264b54a4d4c7142d725d5761835d2628e844994b5912681266a6142bb2fcb94688dc8501465630f)
(k 8 17 0x4d4b69de2fd529adfc2a4b13e91e44d421f4a19591baa91b809af372064695240c8da34a9b6a329a90341d1377d3c3aa726ba56306031f04598e9325a8aa57534cd135d8bd3bd19618c729e062a5354654623cbf35da70f04bcae2681909455ee2b258aeca787d5c588f75291647947270a37b9ae14f7f26b4f838d71af4f61e1e21eef20335464d38f8c12d4479c649b0c2c4c1aca325c952bb32c54afc81a9e6e405251c64857699c4d1522719095d4ca334d7653c3eae22a80d4d3338ccb34ca393f5c4a5522fd4bbf8a741cf75fc95e1e3e17e5398e28daf7f15240d1a8c9a7878791334c2a51635cbb77a577321e3bf16bf8d34d70f532023bcc3d45654a5774b0d387a075b9b8b129469a2ca728e4e54d2b26b071a7031a6bdbdc5198669c3eafbf))
(br 31
(k 8 14 0x18ba597eef09752cbfb3c7cc1b0a32ea269a32304b916ac332f6e3bece41d49149c1adb8d6158bd7cdc5c93243d01529632721e4a6da2730fa8a329395340da78726a5d533a8a32939a7571de26ca934cefa9a8232cb91725fd4d324c5011de698ef34c2b5324e77d054a152c72fccb2e51a26c9ba9e40eaf5134d1910750bbd8650487c844866a93c053125677c6563a72c2809425c8a72fc939de69a9426e6aa89a677a4c5f9728da9869a4ea51425ca36822249a9dea11de8cae58661d4b0ce3bc3c87afc8da5d638f)
(k 8 14 0x40c9b13a5cc6451a06d302d50bbc40d273bc7150893a8d72565292136554af42ed4231d522a4710acd326cef0d8a95e86cd652918341183533aa4c24294d455246d3624294aa4a16992b2430f778baa930946c699470f4064ea513a548bb508bf5c840d8ea92e4c63aa34466c260a622fe024ad0f35c60c06ca468bf2e6a6990ef1c542226bb43d525c8ef142351de7728d26484809045fc1c81ccd49528bd304cb2fcb94c850aec52afcb90a15d8a92957e5ce6d1a1764726cd3182ef1126c9825c98c339ae5d8b45caf58625689a0683bbd514645ec9e8252d0f2fcd31aec31a677a4caca025497e2a4b9318ea8d1725fa66a649ca32e45cd4c60973411422a4a130afe518a7a99193be829314693972a9a645f8a16b90f52d8e3392ec30b32fd522cd422fd728d30ea586729e1e5f91b4bac41f8f)))))
(br 97
(k 8 16 0x14721109526ba7915a9d294a4a32b525659a06408812d4a34e91f121308f240a6c90a728d52b64505164793a529212949d51846a95b2116ad2950315a52cae028925640e6a8092b40c5ac049b92e565692c2d9abc3c4693715908bb2b52b26e55ec30f47d1b8ca62b11dea18799a87134d26116b152d3a4d52e0f2ad2ed011032b2de4997699c3d36c11354ae0240445c3db95c5411137926f599091b47e5240c8fc852b8493123e81a1f212a69ea869ab6445ca495a070938895a065a61f214c490a3e95c2456a565561329778458ef0321294bbc36a6a9d20659c6ce31b2484a384a52814d8ac913214a4d90a34092a90c251aa126aa8a922872d47ca8a7a51cae1214696a4b2ba08bb4ac84a2aad9492b12f0f8c8bf52ca891fa0a8e72b9)
(k 8 15 0x4d4a953966c11b260a02bf32c548c1568953bd424e8cabb21e83854ce606c71b221294af487b1d5231c87a26bb77a32304c70ee63aeccb3891f2e6adc3c87c0da65724a8a892ce531609392ed1f4c61247e022ecb346d1f44e33651b230501425a63dd0735cc7389074d9de31cd74dd073dd521c45998e9b10928642d3089acd82509b3353bc4dd073dd824858ea93490913653966c12b294a12a117659a36719024258ea914ed9228d741c6c8ab3508fa2c2b61281908a781b4c5e98e710c72ce12ef1095e982599373dd7663aa4af5324a8a84deda5eaec9140c539230f137159094950c90a6ca98090145662177131770f47e32b11399089bc55ee4960e0e3431295dbbc59a6e2650cef8f8bd2ed1f8cd0438d62599194d444d1b9b9ef212cc34d1e4eaa5761ee2c637212cd9613987a0684aa58e8d))))))
(br 148
(br 169
(k 7 14 0x156bd32cad8a3559c656c56aad4d15b5769c7c2dda665c9c5549f2aaab7b94b5563f2b15f4f4a5d16431b2be96854d7e8aa5a7a2ad1b30d2b8fc0414265cdd2b7ba371512659c51d653d2fd86256a32fd3d55c1c56ace838a5ab4bb4aeae2f66e2ec55501afa9e8f9ee1775f52ece7741c548a95ecdd2615245aec53d66c3202bf0b922499848bb2b52b54af56e5553716e83aae1e66ec332d3f13)
(br 175
(k 7 12 0x2b2aaa7a0994fd662b2b49c95857bb955177214ae82256a92cd1a12b90a84b9242812f44ad425cacd860bd509532113a54cd48aa432b4fc4c9092120269bb8932a4d331d1a2428d55843d9d4b20284c85871b09cb2c50aee562728aa7f2b1764d96795d0d1b61851cad5707)
(k 8 13 0x46d2113daaa6e47e832b23f0126e99a4e8dc5499c1c8f92145431d199fc06362ec9f17b5515b52d072112d545524e8bb6ccd6262431b26e4f8f747e832b237151218dc042b49f908a92c680ddc9f9a869a7d4195c4ed6b71134e94a29496a42a2c05024ac516424094a2053a5ec25122568dc2447e87072665be569ac4d724dd4b2e49b8a2ab63e99a37214fc80a0f3520e80a2a29b3789cad424fcb3a2a8da670729ea58509b34f4dd5790850cb49d3666b132868d956486b71fbb8acc2519115a1a5707172142ad90a6a093892b450a154d95c4d1b16e256894e68680a2683c7ed6c3)))
(br 154
(br 169
(k 7 11 0x18331186d92a29cc6c9b8ab56a73211322dcc3a883ae0c99ac8c13667213ec134241e0c2a5265b96b4faf48d9434da975f90c3c5d9362de569395f2be55c0e422b693152ab8fc0447e021ee5fb04b99cc1c4ad832656e4dcc3166b7a89595a45b986afb668216e992a559808bd59cf72bf3730cb72d211ec1ac8bd54a7e4313)
(br 91
(k 6 11 0x9bad6afa9620ca2d7c9597669dae86297775aca5d7e370f26e2a4c12751b2e4d093337bb8b35642ccbd4ad83411b3190bb2b6369bc84a2c06be404ac953211531928a9bb66d713)
(k 8 14 0x9bc0d191375c8cb2ecc180a322de8f5142f5773790c4c18e93ccd7631d3349d3631e570f25680a73072829893390a3680a0e2b254a73214048dc1ebeab2728da4247e024dcb1a577b46c6ca429c9b495a968318e6bcce1e50c578ef67133b3b0e9713e57cde26525410bf5cce60e4e5193648cae45c9036ce54609b23654241d73832325c8a4c0db244d1f41d1bc190740d1bcaa1c9c8a190af4ab1826cd36ee2de90a37032b2908d9484da534bd9994b48506a4c3c8fa37070c1a0860d648da6e7990a326cc4ed614525f0e197615bce3bb890d8545b39219bc4c81c6c5d9334d8b3aae4bb8d6f9585ddbd45a58d9486370f0b99cc1ebec3)))
(br 160
(br 169
(k 8 14 0x9b8c15a579a19b23067321049957374fdee256d350c5c4bd95adc6baaa931374c55a6b8b714b755ad4395aaaab8f8a1d445d656aac7c77a7c8fade4f090ad58a869fa66939274ddee5c455d563f1517153431d12ab8fc0432e4a47d2595c1caaace406ae8392b9b91f59d073dc5da3f37499212564aceab88bb4aebea6b048096257d82cb0899092784af53e2cd214ac9598c92a4295dc44da9695d7c4fcb34ad834d0b984af56f13)
(k 8 14 0x27a839ef2b84a2b27286286a5c9e128ac8495a4f1914d5bd7d5dd0731e86998a1b04bf7184e95a6097249d7b0941c93c06571f2068390753d574de2640481a2a89bbd191095e92b438e35bf1f438f9374fc8a8d310f4384a3280c7c9b91950e3e4960680cac50e3e92c1c4fc95e1c9fd5d0e4ad2e8384dcac4fe566f2569f9bc4f064952124b0724296a664866f1328655943b58d350eb71fbbb0c273218189bc960e26c5e93760aec4667e90b2e262f53393907056d9d552866f139592b24a5bd374e451cae43030a3496570755818e9bcae4303316b093f4adc64868a4842b6ceaa9432b9bc4c4ae4b0761d7c50d193de569380a393aaed72b2ee4ad7153587438fa2a80890a84b112b5097ac12742f6be49ed74514b9f95f17a8ca5b6b95ae42ee425ac4ad7e56284b95ecde26b7))
(k 8 13 0x2570f25a98c9d25226a1a571913dbbaca588ef50e3e93a32095d2eca58c6ebeab09fd2d3d8d89ccfd1f8094b879198984f6eeb2c6d270b19fa3f0143c95c4ed646d010c72e6570f20313afadc9688dcdd2d8492d4ae0225a6ccad3f8c8c19c881a7f1b25b132029ca631f49489c66ee2871f2564ad3669c6d1312b87a2719b5895a970f2124fe33131394c6564e6064c539aea7f1bafb0c81a921625fd465a47d273026258150ac258d9724cc32dd832d8484a9625f9572de26153892e2b4b13438f853d53898dcb53d808153013652a7bc6d279c881a031b09eaacc32de1280c7e6353))))))))))))))),
    (br 170
(k 7 11 0x5fd2c6393e81a1d131479dafa8e8bf2ccc79495331d3f526b22ccc74fd496ad1498a3a10f1754e52a388993248acc53943032a676c5087368fa0da30b24514e84f97439448a9435030e6b327d1a23522550aa4e8af2629121c5998e9fe64da18a6d1170a4a52d4c6e244c63a1eba75)
(br 178
(k 7 12 0x1b45d2a43e8ba8915943a5e8d13e4bd4227c874891b434358ba3ed25324e54946b14525394691211b4943949a58989b4469134997b54a6a922a49b2bc735f84f9679917f5d0d257aa495a4f499e88b262932629f235d240c9f13e4523647aa498c350e15c548af1b08a5361aa49cca4b565e8518e4589b5d821e066d4354e0ef1725f0d5792b4b5274bd3e65)
(br 162
(br 98
(k 6 9 0x24c45adc5784b1dd0e9f12d4faa4439591452691252175261dd6ea10a99797e5ad29a589f2a626990ee2bd165253e47d1b44d668d)
(br 106
(k 5 8 0xaf08d2464295a2cc7136a18471cd0a4c86d287212275d5251ab32569f)
(k 8 14 0x2cc174d2a90931dd3ab70ee5b9ce8709b54b2424cbb38c9d23d522ee1a13c39936bf1ac73c4d668d09322e439deae44dce1cc87a4a7c3b88d54ce72570b45885aad8e39c97d24af4b53e6523a39d0e50d924756e44d074f89321c4eadc5bdfcc226c30adcad16686a8486a26d22b4549f4731265ba6cb8ab2e909b1cd3e57d6f1313f2fa989b34c5093b46d3ab73b890a5ea11dc485134595244d667d16686a425fa5e7312f89abc458ee4fa1a1dc9f0aa9227d4287469145b84756e77868ab12623576699a45252b4fe9e2ea1a8713b55a6c25f734ed1f8dabd522570b4742dc991289b1a4b687aa473a176d0a27125654a4286a351619686d0cab063a19a64da64478e739a344d87f39add6641c4beae73a5b1316bd0a7e8ea629788796c2c96cad3e85)))
(br 98
(k 7 11 0x5853131a5f6c2bace549262a493115339133499795394895d268f6d129b0842e1571486b22423fa14de90a99236931d26e49e8e153712a7599d9374fc54cec5795743d2e524a4710da6912643a44a1266622fc9da1e7256463c2d3b51e935d08f4a4874f89f549295095d525332d)
(br 186
(k 7 13 0x1491f44ad2fa4a9a89272a6a449796126ea3d764221f21147909524bf43b515336b02b485190e6454864e5643619e9b525f61969712b36d2b2b8956922a7b54dca19969baa66acbc2a721dacb69a850a15a67aa68b4cf539cc98925f9912facc752d4e4dab89274b539536ba58449e8f5d11250cb45591255caf5694248cf44294248913d0ad236a892865a97d364275)
(k 8 14 0x585314e5490439b6b2a495931a2ad251213f43a5f5948c7494a624be724be936d22643957a589b25c9f24c9da464255c91296999893b21e722349959cd0c854b566935d2920eb5d435494c9124344f9372148d345b86d1fd574c90d23d3e4ecc91669311e9f21ab721a994d86d1667f27a42cb72d8ff6915fa69272dc7fd293f4bd49b68e32127a4f69ab68e357398a949cb713b4bd526d55d5e34c90a2c4d9a7030ba4a47f55d0fa7aa4b0a529f25f0d4389da5f3d2b2b0c744dd35222c2616b2a4c7498a936d0feab99717c9da4e4221cbf52d2198921566935d0fe3b93e17ea590e97c354912ab226c4b123691dcdab2b5390d35aa85)))))),
    (br 84
(br 82
(k 7 11 0x28c9ec4c89d442051b3eaec97a261d34555cfa44abc38d133e912b722614197c4e1a23f0b1c73ba4871d1485a26a39f8a0d15570524092e7f28e0640c4093b672a2b32070d1571f95afc9391d47e06133274bc49c7e162544aa4d1f8d84ca73035243e966a1cb44e5471f95b1c9588195e6e948aace5295043a48797a27458d838894b09549cd161a4b44bc4d0b46d1ec5)
(br 74
(k 7 13 0x2ac8d117ab94655a368691b6badc2ac93235aebb10e23c95c3532468aeaf66d28d56bf0da51aae4f5578ba061f48746d37274ab95897d354186b2423f175b86b9374d45d260f6690f67d26d320e92faa27d23e915582ac8985a4c9ec0d0ec711b2068f435320a6a7a0e6b9375328c8d9dd26c5)
(br 66
(k 8 15 0x535415247d17e9b35c6497e6d1ae35ef67f12bb091e7195686a8c59a445b8b75f9935710e488d2244695995e5b8bb2dc4c96e55acda62dcab2ae87a1d7e2cdae4fd0364e14204ab23c55b4d6643c55b5ccf5b89ec3c9125ed712d4095647b3d762ad3f40d924ad2d0d659b8c8f0feab2830d5fd94459c65591325e94db48ed443da2e55b4d6642d1726e1a49121d0245d1e55b3c97b5d7621c71956cf25e9eb5d6e44c874f52f10e51c0c1dcfa4dcac1762651a5e9ecfd9245d292523512f4a46b951c66b95e7728c55a533d216459764392f579ae8d5fd1449a1a1330d12737147292b844cd22ea4c81a7d1ec5)
(k 8 13 0x12962c574747d2826d2a61c89d1b6825054940ba44bd0238897d054934889578c743ab49d92f3a4408e244ab4af9b59e4bc894746d9e895a5e352b51b610891d27d1759e47d29bf92fa9d3447d2b748bba5a7a97ce442d3e46ce325f0b4988124c67a356639c69ced4913f2d5d84b59e949f4679a6872168db5d6e44cb715a9ca357e25b610d24b4fa24cdb7508334ab45d483585413484d975026e52d3ed35922169311223ce231d02324da4e86146a1c448bf408bf2ccda4ea6c718bb2ce962dcb3898bb519f42058e2356691aa9544c93e4992b9487b21c81a7e9313210e774995e3646c4f927031364f92f49c2d8e4e4439c42460699126488f210e69389549c91bb08e26d0498ed362850e5d8684b4872bd26e9206a3276bf2828cc4d1ec5))))
(br 80
(k 8 15 0x13ae9024c34fa2ed341fcd25790e4e8c2ad25e66459b32595767a9692ba090d22e869dc8115e5ba7c899d251aceaa751495b8a4974795d9162ed022dcbb2048b958cf3260624e4d91a65abc21da6b711640aee1a21cc90cb43ab49391aaf26289a5e7490f3caec1f5a66badd3e544b71029b1299e9d251a26d32eccb35d6685047c34818990e3092221abb3c84d8e25b514916587961a9429e1a25f0325e3c90f173b91740c5654b5d94e51cad162571310b2f21d3ec512d184851e4d75b898c5cd75d842946ab0e63e93a42aed9227ab324e7192f3bc348793d4c52251cad8653d2b29e95d25414b58a95)
(br 72
(br 78
(k 6 9 0x22f032171f24c6e455aa90d2054acb23e5991347e065361a51d0b4eccb28a52c7e56c30a510ba294a692c9022961a2bd2abb)
(k 8 14 0x95c7d4657b0c989ce579179daec8b98e99256868435969f5d93f13e4acac4693e47d1d49c0c4990f0d5392f44d1f4744fcfc514b24e531ae92b1728eaf9474bcea4389c9a5598bc355e10b8522ea594689d74318ea9d88f8b9b43aa2e13f9ca632f4cc3461a5566c514574a266744d2150e099a2a82c51411284f21c9a429c70a4c4391a40a338d053112e349c93221f2fa18e9afaa345146638e928d865d966551768586931071a0a629ca9b8d2568bdd4328d24c4e202a3930834638635353b619552a30cab2ecb340a9418a82988349543b916598c68a4291710ec723e4760640c4eebb1f95b0cb34a9174ac5190f5465ec725610e3d1758ed52ea7490ba69458ea9447d31466ba8ea5465a1502ad))
(br 68
(k 8 14 0x42d463090b24b1c0c2ab29d8e27c1de56a361879184855ba544ad0dd291a38840d7e5b98e7f2165f96ea312a638a35ba2caa0ee73adc2aa8ebf29232e5681b0caf3c851adcbf42a94514aa28a552969218479294294ac87345a48a5b8954ae9d46222c49184b8a92524925c54930d1430a948a354750ba2294a614085790361d749ea3a611711c91fac9e4619a625f4d45c87639552a27c4593e452550aad051cbe065152d95a1a28c6939c7713703638bf35c8f8eec75b84f9145521496a94528ab556590b46c6939c254698f9972b11a46e170314a4ac35869d)
(br 64
(br 86
(k 7 12 0x234822eb54750439fca3aea541b9a09d45292a4bea31d536ea1e8a19fc3baa651c2c528e922a6c114ba8da298423f5da4a9a3a9314a51d529314644c6bb4d4752a79127a4a829888fd26baa68411d245a286946531524498ef4d4aa745288e3999623e8eafccb818cb4f8a0a9375149bad743faae51c74ba9d3459587323287a3f494756685)
(k 8 13 0x4349f12961976a329c3494da48a3ae9750e6a33085da8c9f3c84f946bb23ab342851d752d13e5393b5195425a9ba69e455a15929506aa6ca75f8855587326d66992921068247e6247d31526ba27c59a064f90479a69274c54925a750931dc8274956aa13ed52923490d4b5492a94d3548a4107f22ba68a28c519925157eab196b328a87946bb4288fe151930acad2428d576acc497a3e656634d43439a9e4fcb4498ef554aa74a68b34c9aa46895a8c8593693afc5597e87ba9412ab490f52dd681d6828edd52d4a8870a7234febf1aaa317e2fcbb4388fcad477512b619665dba4a68e213e7f28d860d47163a54aa534aba5745434a793f2d21a2647196eb45fba53a1278b8a343f5a49dd2bf14674aed0a21e518febf0a6c2d7e5349953b1c95b0cf2a5))
(br 76
(br 74
(k 7 13 0x5350d23aa6aaa251662956e51cad5f886d258b7525686e952d0aacc57e40d1b638ab649b4a6aaa869493246ab0b4d475550c9b2aaba51285ba2ca31fcafae8c7324da3165a49093294ad638a76288f38d0d5f8c746ce34356e790d3598a72dc39acd8a2ad9285)
(k 8 13 0x4b418a28894ca194c5469243a8b7629e45784bafc45a1d4a0e6c5248a514a6914b2d4e83bc0caba1e95a068b0e611ccb1ce8a11c73aba1eb310e16d0f08a5e9f429643093a19459a347d274796a893a3b5152823c655298463a06796284eb5440c9f5396ec500b6ea4eb1c8b3ca943a0e6c514a611571fdaa52a14206bf428c76aa74b3491465595e08e93723455285794e651d453b14a53c83d0ca468eb5d0a362d149225681afc4f85f9a47359b145fa950a235552941fd275fa153b0d1364357e1cc46da69b465435990b46d8e1465fa9c9391aaf17e51aad9251555216651d53a6d))
(br 100
(k 8 14 0x147030872c8da9f0b20b34129731aea9a6e4692ba96d8486abb4da290345d895854daa90327c45a062ad3e5942a74a289f4294d10b450712168a45b89315d4ccb0a22a143885f8c50b45aeab415a57a2c9f8b84295d9da3e8b27e562ab4123e95871167324aebb45819552ab1d15d6aacaaad04958e34586a3498a7a8694d5550dc684c6aa7069a86e341a2571f40c95ceeba27d0328228ec32b9689327c9da8c8fa0649aacda4b55d23a4c69a27e5b952b2a8a824be9b7513e4354e51d54aa09728c6b7513e519c48e93b9eab45b8fe45d0d4dd34f21658546456cc50d23e97a634d28298d54a793e1acb53a21ec18ab32aaf1716e4f946569572b15a55c0d0a95)
(k 6 9 0x1cc8f13e851b53690a8d10a31d2aad1164a87f8690aa510a2de8a52a745189f9669f428a34685dc343facc61a545fa154a31cb72ecbf4e9c422e934a91a30d1b4dd0d52895568a55553a79)))))))),
    (br 150
(br 78
(br 82
(k 6 10 0x4e4012735127271272b12922c916818c34f8c30e2bf7ca2421d2f44c614e4b249d51a4a6449d8e322659130b23e38d8f275f8e71a586811761fd0f5f88da3e8723f2f35c71c9d8ea9)
(br 152
(k 4 6 0x85c7c58c6d1318e4fa075529a2153345)
(br 162
(k 7 13 0x204a90434d10249112cc952a489b40ba471256cc902b8a92bf947610b17cad294869a4ea8913227a9b4b234130329748775a6c24519244d1fbca52324a90a91a886ea2a529389132bcd70b187dfca3b085bc4c65c9caf4ccd43a5120e6a7be49f588bf2dcc74c9949596644d361419593e63a1c5b9569b938a1224c9144996b91b47d5e85)
(br 192
(k 7 11 0xa9c4ca9c7c63c6d111199998e4cc7f42854a14838514663a6649c89a4ea31ae93b1c232c3a79ae89ccd2a53d1314963c9d0b752269384c9f44c962412762662693e7c4a49989ec5466386489f549c6b789f94c4c63aa71f99cd412a49649d24cd524493f54d1b29f1f44463c9cfa40cb4a673f31d494d48355)
(k 8 13 0x124e91c429ea9a0a92505b9b4a149c8a12be9e46dae89983939393a8d749d0a35c6bd3ca4c9cfb7524e42d274a8812654635d2797887a1693a549cafc93cbca7aa6998ff1334cd4a48ea18f071867364431ed2a8a934f24e9f4a9891c5111d6aa44c4ca8d2f11394932750f22f2a8d35891089238a5431d32659a8b88d753c97c9e920e64fa9ec9206a2950a7e2492888e274d54544422492926d2744d025899153c9f54cd4aa1ae93d246398924a23691d4bca52ae89f626d235e92850492669294cd4d395)))))
(br 84
(br 82
(k 7 13 0xc893f42d1d47c47c3eca47e9e0434d11e712528544a72bf25694a3640d494fd1e2ecb327d02c50278723da570f11297c6c8796f1fa2851a5e27d0e8512bb2a9e998e855d4ca346d2b10f43b8e4ec711b2269cacea6a4839506069f859c4d47504b09331d4ee56cf)
(br 87
(k 6 10 0x181474a4a7e236690b6249f48dc752a47434a3a4942da471d5c1c694cd53f89913938c53e63651d2f8fd14c891b47e9e4493f33)
(br 77
(k 8 13 0x14d1123894940941368fae9272474ba1d37f2275333c6498f273ecd4a69d21f5324ae3649d8e44c6913274d151d47b14818fa49f024cca8b1e3a1c48e9b44798e7d9a883c9d1b44c439c5612766bd345e5494091ee9a289dd34a7ba539629541037caa31d23695c9d8e2573b29231c9c44d27a295489a4e389a4438c72cd324993f1d4084f98c81a1ccf479274edc649c74c75568523a9390f4ccc78d9277195695)
(k 8 14 0x46c9dc0c1bc972ad2a28caa514a2dd50a5d0996291f42d0346d2a2dc9914674aad0b6514669895215574f2069f19e8918a9d8b72ccc628c40a569faec95a7eb7256b36784fcd65234d331312f5d8bf3168a315462fe062c2a2a3e7e1f4a12c271a051b95851cd4952149a98b2946c51b1c3eaac83a3e174a09c4aa1c58a4ac5fcfcc7524a0a8e97dd50a28dd24cd164e1c4a4ba56118f3529e4493f551765b98e450f228c7d4c8e2c511e5590363a542088f408bb2ac8e4fcf91572b40eca28cd32ae9e23d3e858ea1c505269991331e6e13f355165221e89a4c9f12624eca4493f0b478a0c2c99c7d560ab59d4e36d7))))
(br 66
(k 7 12 0x3e52b23a9f28cbf236b7136988d726d273eaac27d6e4747d5595e890af8e8ab3e895516629910e40d26124714f84fcad03649451246110363a36954c85252b544a74fa1c13f2b5d9035389f59a6d02c52524bcab2bc518f2b724e81afd1232ccca8a309653210eab2cc2ca6259aeca2a6238e4e81966bf40a945ba5621d2f4fa06598870c8b713e81abcbb132b33e96529345206c59887921d4aa1)
(br 60
(k 8 14 0x13ec31f4d709b5d96ee91464f9c4619ae8f88f89a374d0bf2dd2a4c4ea9918e4f8554752a3aa2447a3628caf74902256b718e9589b81a9d32c52064f8c0a3a5d1f49faa838a72e34dccca929cd4e6a23b5346c9ba372b62ac42dd2a3a98a176953e8c598a8444471253396191b4448da5271237395d91b6590f4cc5f9fc718c32c502a381822ebe3a90f11097af90e94ce4439c442d4ea493140d1b4aa648e8471653188a9a49d3281129888c3a68e289638715d48d9027ca6432d3349277399585392744b1c619ae67cdc88a9a814a53ea5)
(k 8 15 0x9f1c48e9ae4f946475311267d55b24514aa3a88eaad2a892a61949ca2295b2a6a4ecab12744ebe30d1349e76559c7531274a89db160651e5659c6f0220421d3e59d54651d22acaf9579918b0240cb3b481f8e6a1b0cbf24a563a0b34ad549ba36c5989812be28e761250e812828918b7518a5049222702712922ad3b9591343d3e59d868ab111d514bf328af2547564a64579351c48a6286998a955144a8ea9a98b813487488b3504cb4c7f1c702d4a54fa1d4a7aca62a5662a1)))))
(br 156
(br 84
(k 8 14 0x1034fd9e62c6c55c7c156bf99a862dc30976cf162c58d91b948bf3163e4ad1f2068fc6c54e368191b95b3c8db144ce2e94a3e1557325e56bf52d14a1aa687a3e1434f57659abc5595d5dd250743c55c7e660bb3162e4cd455babe36d723ea994939ca4a3ed32ae662d2915eca1d1455c7e36157355049126ca59593526ca51dcaf71c9c4a51b698bf719465592240d1747c256aa4be8a9ab3c2cc8f2ae2e8fafc2f73f8da52c5578bb156cf252c522e4e956bf4d91720e274ab8baec2ae2eb30ab5d96e62aa69fc6dae46cb72365591e9492fa2b3c8da52c513349d2b8ba1e8fafd4b3b)
(br 78
(br 68
(k 7 11 0x4db548fa36d72368f8a322ca6a549f958af39d1f8692f46d1f81b0c699c63554521c9b21aa5958a526e06bf11f6aaaa47e8a6b88db548fa564e1648fa070d1874952b1ca2a0a514da516ba49d0524f5551692cb)
(br 76
(k 6 10 0xab8ba3ecb145329ab3346c22f3b2ad7e4d447e6b456596eaf2aa6acc48691615b1741d3e21d7e21d8e21d6f270fe9396ea5)
(k 8 14 0x23493dd457d1465976a511a2ad3617659529c43eb8a47f6aaea9a1fca3136418b2d54354a5b55129a9518675296ea24e8fb0caf9a97529555749e48f91f95a065395a47d0311e4adf247cf28ca8c255f246455a771f9aab48188d8691f9aabca56187392688a770f257072762ad2f889271b0af93a629dc5d7635c5593ed320a4d65ec35983c90d2ad54434653491b4512b2362e49e1aa512f8f8af49e2f3565a444cc9123f59ae848d74b324f3f828f95254a0fa3cd254d0b6c5e4e47e635d6a845c6259256535598b92b1af1718d745fa4e2fc97ee61e8dbe4939272361e8fd268a262578bf38e4e2445babc9215ed311a38b2dd23549f3cc5c8da3e27e4f3faa85148d57877235af1709b9d9af0f186579aa2be8b1f11647d2a4f8e38bc9e6ab1)))
(br 60
(br 88
(k 7 12 0x1965da453116e7d13b8da1e8fd5535236a50fa35cafaa94a294af1aaa9b5caaa0a5298b311c68daa7273bc5c46c52b8e4e38d05314a59893b4d4a57c89db546aa96568b26246d8703117988cb939ae9f)
(k 8 15 0x2aeaf2dc6b90420ea47d23f591ae26cd7aca245d91747d5e910bf57a644a89a9598691781abc4990e46a9c436b2a34884aa9cb74cb148fa3630c88b8d3746c5a0a4596aa5247c7c8b4aaa9ad54a8d7554913a61a262cb38c619c69516d6a8e34eeaa356caf91c7491aa9491f4a8e917691868e3434d5a48971a18a45d7691224244898696430cbf4488db15229521a4a67a0595fdb57d4f5aa2ecc32dcbfaabe4aa9ab492a8d723f2729e6b8e346e4ef912274959cc8b749df2591ae38e4f49ba859587272dc7c9642ddc7491ea94619752eb3d52861c7caf116a6cedaa49d3b13e1c9321e9942ed1b47e629da96ca23f31187752ca47c62d5ae849e2eaf263030f9c6a0a4669aaecec4ed5d535871f4a8c6a9452dd48ca3ed54169249caf23e7488f31d5348b0e6aad))
(br 82
(k 7 11 0x3b98f1727c95b1471117a2a3445d1fa191a638b124ea3618439569dc6c20d0f175dbe483a2e8f853e069dc6c38e4f1728693c7f1a24f1124f1fba881b0c47b3caa952a29f9314589f955416361c7274c51625c68a32ccafa9a82b0c93b6aaab2c24e3687a2ebb2a88fa2c5d90e829d31b11aa18e393abe8b0d)
(k 8 15 0x11f565454ec4da573121a59a8c22f274c53e59946bb22e8191ba2a6e47897c6d2712646c5c3ba9f1f86abc6ba7646d1f98a4ea70bb4d65e4394647cc723ea329cbb1038da2e1dd4f8fabd2a2bd32d50bb8b8c5599170d38bd5465314d5414b2414d5d691b09db4cc38dd545d887b0cbba2995f22349f88d8bd546197640d2b45e8a653550511b81a561ae9d9dc8d2775349e2ec5ae91b47d032d6bacac61acc838af8baec2086224a0aaab3245d03aeb152a1674535497c3c3548f3b8732ad1b1711f191aaa9c9e6ab10599568a45d5928cb10c5aa4ed2721e8b9438fb55f2119c6a9a82abb3b2bc8c8c793c7d2a23234e3ec32bca9c9e6aad)))))
(br 84
(br 168
(k 8 15 0x14d5fa7aa090f979658d85bccd3d4bd5f450af28636d713f8c85155e6b94b414f63695cec504a6c34b71415167ea9cee36504afa169dcfd03998cf4f48c91b38e829ecfd539784c9d2c4d34ab9ce9dc644894b411673d9593b39c9dc0c316069fcbc71a1a40d8139d3ba2cce6b13105a291b42e8251d2fa493d506ae4654108735e6a97d2485abe8290b44d0f573b9354cc51c4c439230b216ab7384d9af4518a910c99a9f54246c719568d8e346cab4d9225d26b9126b659d907122a2c6c9f9459ac4d5f2721a52d8e5588f2ac27c874d95649b1f0e4ec63cbd3db68ab4d53d4bd064bea623cab54d072a71318e3e8c74894b0b9f8e7292ab85923dce9dc2e4e2ae9dc2ca2a1b1314f639925fc0e664ad2f25e9ec0c97a4c9ea5e2ae66af14f9f9f2a9cee371d)
(br 174
(br 72
(k 6 9 0x45cab11793a269d849a145590e956baec9d859cfe2627f414d4899c6af93b3ca692b8c9370da819a834902851c682c5073cfe4ec7)
(br 87
(k 7 11 0x47d1314f34adabd93f282506ca9dcdc5067f1f27f29a2c6c94ada3491338f1a38ef644ce3ab91720d4344ce3282e91c69927e8ba6aada2c9ca7a764a626938954d4c526a9ea5255c090744d1b13a9ba3686ea4414c594a1b813498511b0555444ec271a5335316da45c5b97e62c4c35d6e6498b1b20ea1c9c8bc7e8b33)
(k 8 15 0x4649dd044ed0b3d2a69bcd49a90a4ed5723294d24ab9527a948719a9194a53d253353494d465294f447aa663a53352ae045050a629131268f8d28d3166b6d22e505358fa52214e92664e2de37452362772b2573f46e264d462ca4628ad16db438e1e38eae639295195444d761c5a6690bf0b75fd6b50da641e7fb1428a4b4ce34c935505d228d5b4593a1c4652999a364a52b2533328294c6e7646462a1a4ecacaba77331269dc6e2639c9a98b6d2929d9ce5512a3895a4d532690c92fdb1428854c9414d5d256d164e9b)))
(br 162
(br 147
(k 8 17 0x9f2c4c923a9aa0b7923f292caaa8da5298b4123ea497950464e060a35ca3a1ca4cd541628a53142bcc745d53828af9ade42960a4ad132bcd79aa7b8118735caf9aa7b491ce529ae57d046a163a9324ab9ce8fde450a3f4138dd45588f26d9e294ab6b871b3d5e524cf35d6e4a5412373d415924bd1f25e9d1c73f638e727657dad5741d2f5f8e32267191338f328b105abafea196e6297ed3226979739e98182cfc899c6afd8897a16899438bd947ca2eaf226e747c409f247f422fcc745e0a46e3b790d27c93d64e0444e7e21ccf95d0549baa144767e4edf2474b1c089dc749dcd6f221669a0692146872569b2949aabe82e918e5298a31e0a2963a9a93f14b1d10a52cf48f95f35c0869dcc33d0a629ac69a069215ee315ed394a6444d76215c651847b3cc7488c7325364fd3545d5ead)
(br 159
(k 8 13 0xbb2c4a34bca08bf389d25688a31cbf428e94bd8a870cfa08bb428e94bd8a9113b5b9926798a2fccf17e5d96497d0c2ed7e8d43850d76cf31523131134f6368f91345d765989e8b397c6d1747c46d1aa1c4d9e44d1b40cab6491f277175f8a0c6d2962abc69a76838b1314bf162b38f8bb56c46cee2627a4f50aab0ee9eade36d7048c6d764cd2f4751f11b2b2ee46a8d295f90b46d2b638771c67d2248f6788dba50d2ef414a58aa5)
(k 8 13 0x978b3a98bb2fcb734cc59588b18a5fd8c9d34e6b1326a8fa5e94b5ca4a5242cce459294ea9418b2f4dc6997e6058b3517e67d053d898cf324bf214568ad228c92fd0a62d8c26d7e6798a8b25644e769eb4e3a0ce257414e91db1afccf3154a26d1711e55c751f57c0c8e9ae47d4a29493226e75251f2a8a55cc8bcec52d24a4c7ec625e4a57ea526ca4a768fb5d3a4a51f44c899373b17550e3f1d698bf8b73b91b3527a9a9815261b1712f2fe2f29085264ad8ba071d16e97a771f57ccc8b9564ed7622eaf5b842c7448a948e94a9daec52adc4be0657ca0cde1a20b3d4be2eaf678b2a3f2f097a16cb1d6389da6c8b96e43517afa86af6489d9424bd5f1723e57c3450a3e9dd4dae2f2b0cbc9db02b48b14bec31d4a42bca197aa695d058b1b)))
(br 82
(k 6 9 0xd72669ba1499a74a7a4f492c240e931d25e8f8cf31e0644d1f998cf31cc58d8c73a463a164f411d2de91349d1bba863c6d6124e8ba268de650b3d13f31cbf42a9b29)
(k 8 18 0x13353d272668da9e266d4dd49d89d3440d4d435234108dc9d13ba927c09233d0919ea9b19312cc989249d24cec246d994344919e63ba481d86aa40d1b13dc4926ca5071a49d3340d6124ee923640f3256ac33d27e81d06eb1d27e439368693fb688d90e489af3f31d03102349230d10799889a9697cfd538d93b81db6824fd035b692324f915e494a420db5811f224a52690d2919e8d4c4d19524349233d23648d04b0864cfd0358445a06831dba8a6c64b6ca72a20624c742bc926904934a449ea334d1038ed248d8cf31d2341b2a142674d5061aa988cd3448d053d9f93f1299fabe9e54c4a4bf3255f3f9d89fca53d0af2467f4193c1426cbf35c99a6f4f27f19a69194769229a852448da4f6d13b49d3346d0b1da090d1ae3ed4c8dcfe52c5)))))
(br 168
(br 78
(k 8 16 0xe9265032173f0a2ac29f64cd4819539fcc4a4888a84e726b3326b03ac911a78c3a291126b0f9d90d988488f35917e99262c989cac1af358789fd0481cc4659cf358986adb55588cbc39a9ea0a624c6baa2889cfd3e59ca1574b6d053151656132cb5154113e2949b21d97116395732ce72846594257c1c2b4b72feae739430f12a4fc4e6a1e431e22910eea117e61a041cea52bc875f871c2d8e9986c9c12a913a4618c3639e4998892f3a4c9a0844d93414368a32aa512264932d55155598c6cb693f31d2bac8fa0ea4a8b47d3c975082d50ee7d408c70b4829f53230d052552319)
(k 8 13 0x98aecbf3141150d74a8431d4a1593a65693a94a1868d57ca644aee2c2a927cb244752723b4920b994c8a57c89b35c55a1d92810a24d42891a59ac91b23a89acd3215f35474f218e8dcac4f98e59cfe3228c3b91b42aec8dabc9904fa557646d5e796a90d2144170a4aa1a7127e81a564a85dc9c659455986ba4a290a4f70a2cd0286a648d893ba495a8d8643c32e5f1b5d98ef9095b0c95aec93b1e22266623e67a33c993545d9c63a79529030c34a98b2b18b354344a92756451869279aba49a8579355da54722be227950931233a528243e7a5d63aa5282d50ee46d9663a144c5f26a90b5d10b4c53d1871d7c89ea3aa51bcf21bcab21e32952628e86ac7532294954151d3c9052146198e2391e59a5632810c72765095e65c1e4e143274be1e1e63a89cd55a91))
(br 162
(br 72
(k 8 14 0xa515b3110f1d18f050c7408c7a0a7b8522ea0a7a82d7430cd357aea14b2fb0c3486935bc90db09359885694b312889fa7cb329c9aa0a42ab48689f2ce3a4ae62a52750246c9ec0c59cfc93ac298cd42ae632b58ba462893e146d09a42a050d8e94b33cc735453966c59a86d5750d20b3526b792568eba6c21b4a58c535505cccd70251d0b4bd05303350c540aba9aba4aea6a86de66299046d7659a15422ecb310ec34e88ee053123a5d91b535866558835ce235d0a6aaec43b1c4ed6251b0d4af905290a6ac753d2c92b2649e871cfd2bba91d4f5aa59cc941416ba22d3723cc721e2be062653e63b541653a5515b059a842a84a6932c51d24ca961a214d51d26aa95f35923a27e562961a565417c8af6795d3e59621c9d2b58e89)
(br 78
(br 180
(k 7 14 0x5645fa3689a3f3349c113615d7425cce747e9aaccbc47ce7a6cdc5998e9d8869669fc4c59c6d1f2366631d75102852b64e20444b33a52365f0525e4bc4bd0799a6f734ee363e4c79394d31cb38fd044488142a9a5744da055b291aa2cdd245d5b31)
(br 48
(k 7 12 0xbaa9a56cd44d50d3490b6111f4ac4aeeb279ae0495a3e8da4f4114124f35babe48b98e196c73e5126450550903292c24150a2bd5b490a32ccb76b855c2d272dd4a43927234b757a642369321cab4d87b17e872664e2cd6ee9)
(br 192
(k 8 14 0x4d5314fc5562e8fccc6386b1b0e95986e3f98e1664fcccc7bf8a11c46b951d28289acfe275320a3890a4d6c26aa3422e1a3547398c8b7c856b2c8ba0eaf214e74f8992258f2726622f5d938a129a89869490e2e926474be66214a109a4b6a647129689949131866b8d7cc8d72c4a169ccc649af3f1aa32d1335d33279a8643886d21489a0a696487cca5420d27ccd56227cf931c95a4f0d448c43e65245e6245d1f9a8c92861a448b309f9396eaf3e84d67e8dc4c7c8892ecc94fa1b27439131326ac9c52e6a98a1b3346dae46ca1262b12258649)
(k 8 12 0x4d50550531263b915a42de4215924351349162f923e8da1a2cc9f31e0a98ba42154d409922beb722ed350d132909ac4ca54c91247d2915a519dcaca5298e5473c9f7214a992ea82a0489a483895b3541444b55425b4714286a90ac92b2868ad82a244d6eaac962f912f82a62e911222681224a1749593890b2918e645d97e5b886ba64e44cfa062a49dca1236856b89dc4c8b9358fc0c86a2f271f31b5797b27c891474d16681ab561619291f4659124f8cb47e1ad716282b0c9aa1a26a5b9dc8d8ba3e43636afd895941432d49284ee42b5c39cc335e925090a8720a749f44fe267191747e6681abf3249))))
(k 8 13 0x2ccc7102bf24e5f8f927d6e5786baacaf16d24964814c84daec4f8eeb722e7ca06af46b24124ac86381aea923891342c4fc5d2b15f03648248c30d4c843936bb2526b90ea70994a536b340b14c08c0aecbf38830c3400be5322bc82946b70ee81afd123a5293e40ce647ca526115650d662367729c9b5d93f5fda502a510e38c775789b13e59abe52434b3226979d23112461a085b9569b16e8710ed70c85babc4592f4f9670508a36a927cca4fa196b319eb71d2bb52895a1c2ce5226d33132265190f4b12b38e7e57cbc9fc1430ad22cdaad8cf662a125227ca17491b2267322e81abd923a4732bd12224c9282acba4649137113657d745099349188a49d22776918652a5081c6cd322ed246c8b30a6c50d27b488b24a1d02ad)))
(br 152
(k 6 11 0xd342cacc4d1f28669a6f032273f22254e2f2715374c6c4ae268fa1652e3644e7e46ca49332b31c9f45e4ed522e55e7e45c8bdad5793cd41d36b55e2e8f9179394f445579f874b1cb3c5e365260755)
(br 72
(k 6 11 0x12b12a82c446192a8288da272ba6c6440eb220b59899376b8f99d8565192ed2a4fcac43976f9088aad4627d0e82b1e4f4115e89a0623e8bd64b098f193e66647d3b35d138785dd4c5dcdc8fb1e4f35)
(k 8 15 0x52474ca42bd0da488949d35949249aa5399087255059aa329492721b4f4eca23e511588e25551221b4d46432499829ab2924e4ca32266533520e049a93330caf13f13d89354654920a9a9ab293c893c150d466d243461a4e86d246a89b82ca535ca9055d495c3549464898992860a44dab291f294a7e44e0654d2931e4f35c09a449daa24f6911324ad2d55d6824ed1325621ece51a26d59491124f412668dca6aa31c35e3294ccd0329e9d9996ba270f11f7c932a0af24cd1394c9e6b6d061cae220794a9ab954149bc36922ea8525493c16322568f858c9d13c291f44eea82e646aa0b69a0913256d527f0594857c1d574fd0f40cb1264bdaae6388f9af4f50e669f91381e0449d0e4d8a123ef927cc740d8613f3340d5e790e23c9322a9131425994f4de3ec32bca7a6ed70ce666b59))))))))⟩

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := by
  intro c hr hb h110 h127 h112 h125 hneg h
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x400c000000000000000000000000000, 0xe3210000000000000000000000000000) := (br 136 bundle0 bundle1.1)
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x110040c001000000000000000000000000, 0xe7210002000000000000000000000000) := bundle1.2.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, true), (97, false), (132, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x110040c000000000000000000000000000, 0x10000e7210001000000000000000000000000) := bundle1.2.2.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, false), (144, false), (132, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x10040c000000000000000000000000000, 0x10010e7210001040000000000000000000000) := bundle1.2.2.2
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, false), (144, false), (132, false), (90, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H3.result
