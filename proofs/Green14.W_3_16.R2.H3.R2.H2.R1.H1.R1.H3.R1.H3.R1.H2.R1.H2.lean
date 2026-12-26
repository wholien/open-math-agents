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
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2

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
    ClosedState 0 238 (0x800c000000000000000000000000000, 0x1f7210000000000000000000000000000) :=
  (br 130
(br 152
(br 145
(br 157
(k 7 13 0x14a58953371375397e8b17e2fd434d4b7ce85ba7f661375498a9f2dca7c38bf29cb7adb8c5396e24c9f096a7d58b7ca86bac4ee9eb4c163494d5222a33516ee5ab86a9cb4318b731cb5b1533790aec608bf5493517ea909cafd52612589ab0460953514872a2a4a118254962bf5ccad72a7aab13954a0650d8f525ca11f611aed52ac27d8a54cde4239456d9254c866aa3)
(br 85
(k 8 17 0x2fcb31173690290a9220ca495e8f1f5ca9a99d1226b90e654d52a4855a1fd33194419ec9ad5ca724e9aa453a3bc56a2c8fa554ac90bf4de061de9aa44878f8b31671f4dd2606d5fa6a9157b04669662cc6bab284a7294906c22cd5a21caf71a7aa12123bd174092aa488cb3466a74c19aa6472a42122bf818c1544cd8f8b324272c74cd1ca59b5d2621693b354258519151c5ae6bf38d5eb11661471f4dcb38c9032143955311d8c9b937524d28f92d270b1489275ee6690abd7e47c2950a50ddc41942870bf336a29babdc621caf2967aa9)
(br 165
(k 6 10 0xe314e598b1acca7ad9af031c6162e3c789d35e06af0b14e8b7779a272858accbba9c7c2ecd36886baedca56cd781d5cb19ae2c55a2137716e872bdc624509335a349)
(br 93
(k 8 14 0x1533951709f5397e71a3a529ae2a50b570f62cee66b9c62f6e509fb9aaf21152599c7532af359b8459664fc84629666895353162e51ca8bd94549a272a2e9ad5e86af11e23e6e0d52c55f435f935395ae2a56693153a88e52a751ab93534cb7a2c7c53921188b742f3a2a56635ca515a9e9c6af9aa8438ef62c6eab18b716ee5ab876a8d2155c354aa3250a72aea6bded0b56ea234c9b9c6a90e35498a69eeca9d6e725ed35162d3212b742e8b49)
(k 8 14 0x1da2fcd15896eb323e5f9aed32c2316329e91f688932bd7ea314955eee29d0ee314618258a4dae28d6f594932bea3d257e28e870b1492ccd340ca4b3e54f1b5149d2238cb334e422fc5bacd0315358b4e8a1325897d27096939f46a91eaf23ea521d4629c5156252abc16291294be4dd293555e438a2abca193a8ca18be43b4c4c92650d9e515212595e93acef650e168b17e21d4e29cbf2930b458a52a46a93252afca49428fb148f942b12dd465dd4759549087539af5747da611e990f6a4a3e6687b6bac450a94b1aca50a92cf2dd660e643a842dce643d5c6499a84d25c75b)))))
(br 153
(br 82
(k 7 10 0x139214a79395fd4c5f936ab1973728692aae9d95f29284ac8615453d549472b53255d3b94b44395693c84ea6e71d35255492145e7213b252b652b11c6518419c6a949d562a64f63a58aa5962b44ea8b7550e16c9)
(br 87
(k 6 9 0x4dd4b26d3b11e2fd522fea24daac274f62a6a654e2e9d8950b147927546aa94aa556cb0a9558d13156ee30ed4f852d26a92859eb3)
(br 77
(k 7 15 0xe50695353b90a2f491e48ea4e2ae42514d58bce44867256c6529093559aa4dcf213aab35479ac89355c48526b12de3227cab2dd3b9c8cb55d3b94b044ea6e3949f948936a8b36793b182852aa3951e94b2c1fc6f60a529355aa451c72a4d622c4b36796ed110b5596e206c18e8d128ab10b356d566ab062e32e4e32d4355e5299139588c1928ab938c1949492a45bce642a1)
(k 8 12 0x64a4294aa42ad52b119e16717166cf15359b9eb6292d3162324ad1aa4eac57e9314364962a385867acce334e961629f13a9318aa30d554c9d58b4e76166cf14e13bc894f5171b248c9514f5521bcc924c49c85554ed62bf08ba72b38c8a19389d8dabf2434f859a6c155a4432d4b4984fa0459d1c859a65999693589031270b6496934cb35b8b3678a0c65294e45460685b2424e1a8193e9924ea10c232519a893a5fd2594aa4548fa49ac556cd))))
(br 157
(br 81
(k 7 11 0xba9a6a9d3c3264292d6c45aa64fd0c509924a93e4853f54955689cb2f152659a654c629dd3f5dc7c24cabbdaa64f97b157536592168c9a9dc5498b5327d7737063604a590a3a6891d4957e2649bac4a527d8b03)
(br 144
(k 8 14 0x6ad0c4f97e6bd4c5f96e35cbfa988ea9cb72fdaa47a4c4991e6aa6c5858a6897e11ec134452afd2623d374dc0c5a526a9853936c115a9cafe06ab26e425593244fcdc4fa3ca39ae9cb568626a549373709b2a522b6dcc15ab19b91e2fdab434990b2e6568b12aca55faa4536e65fb16a6bb1562ad73499610b149cde861a2a51633706d53aae811268f152aba9b2c14ec9488ab92e9b176a193662a449cabd62156bd976912bc9b54855abc911ca9b50b8c4bd364896e15a6d1e43c96ec14255916ee323ec2304a4a72b11224daa5aa2d2c1136a9558244a5c6aed1d4e458b5ea6d3)
(br 171
(k 7 11 0x4d98a27cd1719965dc545f85baac54962bf718c52a4a1abc58a9471a6d7617ee350d53658555de2b5978b1ab432c6aaa736769c5cd6a6a5a5a213668a7cb4aecad4e553250ab648ab589535d99653da71d)
(k 8 15 0x22a54e136312a688cd549cb3f13f1dce554d9b4b1534a953392ea1a303426c6394cd4269634ce39f8acaab752528ea3f511c74b1a73f2ddec29c9f26a992b49d255822ad0338ccb2ed9219a72cfc4759a72a2b030cd3963a8fd2c53ce56225e2ee4b3f4e5521829b16eaf334a96895313665b4d0314ae322a8bd0c3963a40d3f8bd8452c52cfd53250a964ce4920ab81976c91325692ac12a2a599a9ca2a2edcab120669976d12dda42fd264d89f2bcbf0bf40a6e4ea4c47a6e4ea6e0624d531ca9a992669394957f03558a93142aca740a9254b24d11ca2a64a4fe2e8fac5c62731d27e9f1094092a32693171833513664b4452d3f84aa29caa5764d4a934484a7e9cc5c60c74a58aba8c7da691))))
(br 113
(k 8 16 0x126648c990a7f4719b1377bab868992bdda45d8e555cfc314b74d8b15a464ead565dd5ec6206b0a9b451573f0c94899a528b1294ab2dd3757ad82deae85524cda84549455054a58b2c2c53665a4e86196c934429447ac5965f0add24a14899a354abbe864d5d4a17757484d1acddc5895a55976871092c55655d7763a9c5c4d85298a6a9ab4a5a38b35e77a9eab2ec3bb2ec63165da6ccba18354b14894a57aec43ac6578a9a7aaea60cd545632512264c7457996abc66962ae45e9250a44484f66a96e55a6ca5adcbc55c8badc658ef2cd572fb18ef5c549a5852aec5895259aac57d2c2ecaf9794b4996326a872bd5757057e6d8b5592f2ad76324ab2c5962ae974da9c7c26aab2eec6a18ab23a9fa5925486b60e526ef666d76a1ab69faf85468795394ada8e8e12655abc8fa3b6353ea737)
(br 105
(k 8 12 0x14a27562cb29e23ccba3a7e93151a3a7f490a2c5eaea7853c2ccf9f856d3c8f8cb2ae9f6317d2955773978b32b48f2cea7aac9d16345a3c0c8191621d9622e81aae8514a43b2f3607358877d95495d9972f13a869165257665c5d27430cd5698a5988faecb3488913549e95aab608a7c852933cd52ad524fc456869fc0ca394b170cb568cba7cbc5d95b2729a2ed172aeae2b54f97c7d6219659ab452ac5a3530a75cd4985849dcd4929f57145ca97bb4aa6cb97a4e52455d4e3f4b)
(br 101
(k 8 14 0x21c9b157732af5b33ca89529b8c58bd4c56d369bd1c2a69e26cc5b989d2aec6295352daab94ea93169bd46a72f11759cb3a0c68a1b632c6a6d4ca9a8e4e16252c8466d45452c649961a99ec346c2bac5447db493a8b41a38518d1b1d3d5b155295565a53aa2dce5f0b1263349b15a9921dce54d2f45c8ba4c7d35c455578babc93a5e876485694254a6c64952af679594e450c2453aaec91265693549d5e59b44ab94655e42a95292133c4793a94a8aa9c2c2434754d2667cdc28c93bda0659aa72f2a727272344bf2b6a622ccda2c5d634309d2ad2925255c64a998db9a9f1d978b4d8c55acd4354e4e2cce728b4754e6e39c68d4e3f4b)
(br 133
(br 164
(k 6 10 0x1432dcc5132bf0a96494f628a75893f3164b0935897d6353d7e911514885fa4b51548ad26525535631d1436796e152d533ca73bd7624284b549d6294f4fc5dd0d7e9b0bf1439092abb5892f50d92d7)
(br 80
(k 6 11 0x15340d6529e8f1deb9897a9f7339a0653d269b097dce4281b5cb9893d86a64fd2f49a9c459264d89326cbb7395116db7c8545b993f54545b2d0c3e90e488c52ed36a3)
(k 8 14 0xbf14aa715a54a7c2949f539525f95a1cc9d58a2c4645fa3c9d5156252a6c47936648b3cfd4e13647b044bd4ec9a7963136a7969acac6a9cfd7eab0475435fa44a56498a314c934562a328e59e7e536a654ca310651a6eb61223daac8b28c5a545246c62c54652ee69b28ea5a3e9e54ca352d4e1454a5624c92954a6c4d84fb04a953aec5b97658a8e86e721a8b89faacbbb193f22ca2aee861533f5185db04d12a6a651c2fec73f54c5dd0dce2a4a726c56a2ca31826497eab81d942b59214e55b34d158821d569b27e97a9d8250c14a58a46c6295373f5f85672659ec6a3aa6bf17e478ad538d54dd0c26d47b1aa6162912b686a5d3dce27f7b1dea79af6322aa8ac2a6d4c769aa28a9b5b91964d0eca54c608c1246a2a2c3517115245aea99955fd691af53a1a5e17e91a7c86e693)))
(k 8 13 0x1372c74f0d19bd1cdd9075333d170cfa184fb142c642a9a9a2c31ac658e7e18a908d192e6e861214fcdc6298210ec1346869fe6e8e23d452762e4dc9d09d58b34d109d58b065e9b13f4dc9edb55228ecd324cf8c93f33d47a895547c3249a47cc652cbca3cdef613319424ab93747cda4dcef47d22c11359f93f8bafc97a8ec933ec62fc9ba3f511073511fa791f4dd3f5fa7aa9a9aac67859a8f377391f45cf61369f053a6e6e9f892a6e86e710e8ca428bd1ccfcd89f23ea31ec8fa2e8ba9d6c515629f99e304b1aab2f33e4a2ad538f851d56c132426d5647ac63b4b))))))))
(br 157
(br 155
(br 93
(k 8 14 0x28aaf2ba8a8b639551ab94729091515de28ea62c291514a3a4c24394ef54d82146bd84d042fd4a5698a2b4a531522575512c29295ac4a2426ec26a95b2909f4dd25621ec4fabc84a558214aef13f270772bd3ec56485691b27126ef09fb09c6c526d421f444b5256abca0a6a9126c42a4aa51515655e5452224d365d52552e345794ac92831d126719474754c841bc7b4bc54a4c2860e718549f4a13ba7d5e28ebd25ec924e2f51a54a7e121dcb128e58a7d36d1)
(k 8 15 0x4d45589328cab578ab528a31925e982932c24da7dae1ae9327cab568af294d726c4d947431ae344c13270aadd868f2115daa92156893282abb1c944855e5393e242af1929f29d2617a629dc39521578d52c4fa6b94352dec5e96252c0c6486b364b15e92162a7d46515352a5092f6ab9472909f9a9352a692d913e29d7a2c4a95f9832155c8c57890abd26364a0b4449c85360bd6cd254111a72c85571b24623abd4984e94a58a4c7b5f8ad475231ed4e1ec9a95293518b132490a3a52af464a1247642c54f90929454b34a8a6a54afc52af556e3093518b9a86dba4d1612155b8c9a91d35e429319523527431ce49956a3bd97b24cab152a394771e0c6ca8a39eaf631ce55dccca91a73d0ece3642f612a355c529ca64d5b6b9618e8ab56c86a6cb))
(br 158
(k 8 13 0x2ba4ce2445e36b796d476c3690bb27d5ea92c3591223b9162fe0617e91305de3153e244a354892d848ed4c48982979438fd1447d825491f48942ab5ec242857a2ecd74d46bd4c55976ef13655b94778bd566a672a6a9f6084dda5570e5ab94741285532925e938aed8454a44a18b85dd4d45196ab5e832d5e6bb04a1948a2a44a10a948945579af51a4b2416f45948b7a08bb4547193f2331aaac6ea22b55558d254bc58e1697ca612246b191b4a545a1aeccb252a2b4c9aa8e4e2fc49aece71295d9458dadd3654ce35145e99669a4e91a37515047295227ce5a2ca54ad123e92a2e27e3a1515e952ab8d852aa59629cd73045454ac50ab8e9aebf81903252ac903a8aac94a8e46d9)
(br 146
(br 104
(k 6 10 0xc142484d1c6097ab18bda3a44c6b424246695260da65251e9290ab49488f50c46d55c62cea1ca48f699469f16351d7a5ba4e58d5551d5e24cb12dd36bb)
(br 144
(k 7 13 0x549423a8c14893e9b0e34893eaf23655a942a49f28ca18491b528e34d95f56c84b0252d749fab761c683eabc9b244a52a4c128672bb0a1b09611aa71d6457ac38d5d891564a59cab4a79de34c6aa36bb4d851a44d32ed1b5f8a52bd962bdc7470d51768f2ac2ee871b588932d3950f29ca45596089328d42d7)
(k 8 13 0x1a6859234fd354fb344fa744d49c9b49aa7f5723a4fccca35894228e82a90b15f98a2048b8b832cbf9cac4558bf31672aca44a127341548a4ab2911279ca52b11af61185b4aea28691b1aaa9c9af415e8ab0c571956350bd7195681da52711e6ba8d3ed90bd366c21df492a4c52ec3551e47d56bd17b6148828d56bd50c242ac34cb7d8d56ef1deaeaf45dcfe1232cd35bc54c6c8193e54a743bc9f2a536d524e9a96955ddeab9c89b2ecab2f45489b4fcd45dcfe5220481a7e77e1448ab2bd2d2abaa682c1)))
(br 131
(k 7 13 0xa92f4519572715627cef576c3234543bec2a7c744f91b578ab66851aa63b4917a2853e14657a72bd0ab6693a9f5889fac5515049c942a09b5571364e49f55ccc4da8d532908ea1caf5e8872bc9fa6d522ed3e1355753f439454faec7797a4f952ab9c89b126bb32ca9aae82c10a338ea623aa9a48a338e7ed914628d0e50d352c4516922a54594a82bb32ca3578cb66846ea3451b254ca48dd054ad1)
(br 143
(br 93
(k 8 14 0x11d0af2dda22dd8239d43452ba9f9de2eb4549ca2abda351054d4522508af648bd2dc3bcb7a2abda349142ba98a349921437531736524c528651c9d0e5d549314438ad55c9d222acac8e7731575333672d0c5fa4d5e2054546cab52844a92b1285af210935794a5ed211c76928ed635caf2965e4244597eaf35ca5a1ca4126af2955221542514a31de5ea4438d2251aa4a18487197ea92865234d5317e29996930cab997f436085babda341)
(k 8 17 0x3da5c9323a1ed4ab706f918bd438bd1d4ad4756e16254ca50917a56c8526af10e3b4bd2fce752c224d1a598c56a3a7338ea610ec915ee535c39ab68629236da4d91519ad16c6294af9982fce343235352a526cb2a29a91d549415253548466a4e52922a98d84a6c68e8ef4d6ab6b1de54cbc90d35c6365291496cdd46cd3646ab12250582555a2182d7908d11af21a68a52b44855a93182ab2dc5ba9e5e304d11235558cd7a1b4c4d5562fcab14ae71563ba98e7152ab319160bd7550c5f8ab09d4c52cfc9a95277718a5244d7699093445593ad94a646a3))
(k 8 15 0x296a2b44c9116718d7559a3231565ecb096345156516c29ca5e9164c742448744aa2628b3a449ca9a7d58952848bf4d8e32ec40d92ab578c918aa16bc84486c297ca485825cbf6ac0c2fe06ab34ce3908ab0b731642b1116859c651c8755448cbcabc2d56c9156a98ed3c8ba528189089f2dcbf94c2d234984f92e49c5c609a32369847a8b2114590cbc47a5e4fc9c2961697ca576324b72bc10249c5d62354c55ba6c26e428acd490cbd2906cadd362f4872dd5e1b2b1545295054b1b08d4f853ac59a15a5d9cb7b1de9f5792952c8dc743))))))
(br 107
(br 145
(k 8 13 0xaf2946a8a75acf629cafa5866ab466ac494af4496ae97a9c14abd486bea3afe169311e52ced252b1274a54994e1264953d3dd2d5b4fb4c4de8a27ec19c8a2ac63218284d1652284a52c5ca4252a0eeb1285191aa5894a49cde42bb0b11aab5b1472afcf60f6b12feb616250c8576a31295e97612ab1294998d850af46c94e34cbf76a649ba3e9288d26632b1252a53d88126e92a7b5b0c14e90294d2d3e2f44dd534093a23281304cd2fed67b051632815ed2ca291948a42bb49acc12351779519a85ea2a66d46722f49f09359ac44f966998c84952250af44c942b384847d63451cb5728e5229c8913d9aa545e8bdaca7c1625ecfe322fcbd9aacdb215e50aa2778ad9acdc24d6250c1c5e95a58c6642ab)
(br 141
(k 7 11 0x18c37a3c9720c53a2c48495589326a94a9b2ec3666a90a5232c9b2ee8e8708bb5894d9c1f68e63b188b26a90d1d06133194a44b8b15f8fb47598d94844d55190c1c2b490afe6b1f4f6a6ab136d185598ec64850626ea5af4b12946ca5290aad66435494f6a72f)
(k 8 12 0x56c92a42458b129536adcdc908a6c652126d264e5359fd1c12660c868e2c4ab8fa4e24294c7c90a53494f65e4740adada2c939bc86075311f52566a990e51d2f1675320d5624b2f25ea9cdca9c7d260c92c5269fa3b4754e060a9a464e122bd97c24c10ab5163247e52b169d2c505965d8cb2ee4232e5217b5940d07a3881d1d0e15b90a2c92a6d4754c93b4d3e54c394bdbd92159921a9a4c4a97a8709515a52a96bd4993ed397d0cb9ab63050da9a7a14fb1c65219a9639285ed4d352c6a9d043666a4868f0d28ea0c953d93899304c90b1a28ab2eedf352829ec952713e59c9fb19066993da9ca69614f8f27c31d8ca493ed309eb2556831a6b18a6db490dcd63778a7294b1319733b8bd4fa4e5e08f2745ed163223d6f54d4590cd4d193f2f17a4f89f8c8b12f48b14abb77a7b2913a948b16ac96870b)))
(br 102
(br 100
(k 8 12 0x48c2a64697a9cad9234dd1662d6321e969f212a88a2a66af29c9ba7e3215a9f29c4d68a99abc8bafe930312f56d4b8c93fa88a48476323e8753e6a2a5514bc544a695b498fcd4a3cde06524589529aaa24b53c12359515518c91f45e9303998e317e539f453a3c4d53e54c1c50a064f8a123d533726aa8a2e4a46129294dfc94d4d531f9182861a8b91654ce48ea8aa7d252909154d4636ab14e41c50a9d5614f1912986a334f25286a33434991916594d0d170b)
(br 148
(k 8 15 0xa915b4b4cc50d4e9297e56c2c499164d9531b14e52d3e51d2f46d362a59629c9f858a4d0d1f699470ce7295a930f64da7c50a3f2359ac4a19b21cc83428a797f331cbab9b2b2d0d262cb434588547da691892a6e3648c4ccef4950b655248dc7d66b71a691a362c4a159b3cb4a66a289aa7f2509f59cddb252d1b32c68952b35792f34ccb15b0b10ba1c8eae46cb70a965a372f297238f8af13ead24699acd42a511a4c8b19b88ca644c93a26c8f20d02c12861a137b29238fb0460a0448e6e8fac441a856638c50c1c91a67374f88da677927f190fe60d444c91a599363eac42ea4a4cb22264821068e93f252669281136c890d54ef24fe324ce93412724fa8552ab)
(br 132
(k 6 8 0x24b37296cb42c9bb3cb726e51c4fcdd3f92937a0a72a507f5493f929412a69196353dc73f8f94716753524abcfe6eab)
(br 156
(k 7 13 0x15650e8b171c655a7c5a4cf11a931de9265acc4eaa21568e93f331fd6224f33a08e729e9348aa428b1727d625b87122eb155a6455853e929ac6d23548bf14acb50e2e294ab4f8ab504a926a9393549cd2465373a933679334fa449a87da4a7e46d3348e4a247494fe6e49e86b126ea5156165624f94aa159b648b9522cd6246d6e1a74b28b1b13a2be3283a4a9bccc50c8d56c1)
(br 160
(k 8 14 0x715e561157590ab8691b9ba64729064f86d5e452474e250aa44dd6246d6e8913346d6e2064fa349d22a468ea915584fa9caf236b7053b94721d43aa3a61244713686d27c8babaad3246ccf2f24eaa2ab2dd52514599d4a4c7451cdaa489351d529aa44a193347a7d631913e20cbf539525791b45d2747cb31274193eaf5286596672d1c4ca32752169f589615151b5bb444894599848a8eb397a4e32c81d8497b8cada9f1b92871adea7ab32549e8654c54d565ba5f558f855966911668ca4b474748ea7e6ed9)
(br 164
(k 7 12 0x7396e25eaba8a64a8932912c64cd715144ce6a91d8d3e22f4553d7126a99a4763568ad26e99d8d4fa39515163ab122e8da461662357eabb18b1aa8237539aa476311b55419374bc92ccca2ac7234f88ccccb3ab7354dd232368bdb492d3d59a382ad4591cfc48963378eb649194f3968e48d1721d5a24763247454f8cb28b1b7396ed1)
(br 168
(k 8 14 0x2dcb154ad24dcabd1eb325091b1a9e39cb7accd42c4b74cc54236e72c4b74c8b744d1451e6e99996858a98d8699673346c99a7f455b90d123685ca51d6639122c2abb5910348c3392661245ca4593e990c24ceae3f8b348aa556267571fc2891a916793323b57514998a99f9de9126623dde689575167fb92ba6893563192ba8ca8a2c69f28f1925f1d26f45818a1c9c5a5275599f332bea3cde1aa992338c99a46b32325563e9b92753e4aab9f8a7d544f9236351c93c344893ea3cdcaac7e6ad9)
(k 8 15 0x40e6f5751cab9b34b15a52c9d4dc8f4f8cb7395752d565bd8c51e1a5b483dc6de9bd3c51d719f855cd9a38b12de87632874f9ad844fa8e27d47286a5d8d4f9ad74598b63f8b33a83fd8d274f8ab4de3a4d55a2bab1266c228f1b4dda21fc55a6f5760881a2e5927e8baa4d11b2b1a9f3548d341c5322cc99488912748d26457adce7608cb2dda2246d14d49aa442dd35bf93748d33b1a7c535613eace27d1e32d674747563450b707599a4e9b93f4df0a27d47ae96327cad9a952ab608b7688cf13a8aaad2209f9b917a3c945c50248c7416763489374f9995a6ab3523e9bd15b359))))))))
(br 142
(br 96
(k 8 17 0x1674dc81a173d27f25119235568591f4dea647d37919cc558cb24c48552ab2ce362324e51a6d486060714657ab31175488d54519818a98daae6640c8faacb391abc14f0b49899a9e539335053d45e3f191068d29e5389383c2caaa3f232431b5590d0aa3891aab1263d8bd2c696273271394bd3da88ea92c6557332a23aa4b2316255c6d6647d5348453c2c90a831b5d8bf41d4f2831f69a44818c59ea1a9293f46c555575319669d2d238390d31440d56659a68fa7827b19234a955c0c40ca955c8e3e872ae8192546537589474bc69a074b2b23793f40a8e1251e8ce56a3d270b0bf29ecea796753e3240d3f928e52a67a9bccc818937289345d024855224d671b55859a7a92c6c4fc9f53a9e4f5258d89359ccd6e9b)
(br 88
(k 8 15 0x2c3394fc9ca7e42d3377d3c27f2377d243c9273167257cc515f2354e922aaa4c8ca4c6d53371459b94f1de9fcde723bc56a9a9ccfc8fcbc57cde92c926e2ed1e1164d976a5b8c2f4fa24d66ab20699a3c59d1f246b35590342d3347891cfd414cd2f71d4422ce3c590317ae32eece8f881ce4ad264c922ebf12acf478bf2eccf59d152214d266a252d2322f339caaca4a7e99a973754c64a7aaaa4a6e9c857aae77d3d494de427290b2329ba4b3324b1b54ca423c47966ab2cea0a93459c93f38a9a485494fe0e504a0c5c4e4db490bf55cfe4a10eab19664cbcb7293238f87154d3f29a4cd266ed9)
(br 84
(k 8 18 0x9bc249f9cb2910e4db64a498a0e359525b2364e559569526521fc94a6c94a1ca5b8a04868e21569bcf63227a9bb66920ab9e98db2aeb191758da465d666d99c9592734916722d2555a6f1925e9bc26e29121616f33868cf2468596999afcbb2f442a3e5e9f4af21c9b55877a9255c91a8e7eab354a4a7b538493d13f5d54d55c6455a0ea78cb9ece43e9023550342d1b48d25922670d12f4cd0b48d22294870fc8d40aac8692fa4c6ca4a3e17e65966ab46e7b536c8a4cfc65d2d5315e528bf4dccd1b94d4429f3f8592fa982de9f398d9551677316ea8d3caaaa36799891d2485a674f778a9d1d3929ea9cfe0e67d2715555966af139565964e567330932ceab1b9bc84b7a5217a5997f6f3560634c94a7b0ba98abc24a9b6529a5894a9465966af1aa9ba529b999252a73d4dc1b485a7a0e2ce6f214a63741)
(br 108
(k 8 17 0x42c4dce723112af146538ce4f921408594848c9c48147ea27d10744842a054e1565193e711468147a1c58d4f8c85f3f92e49c7f2aaa78e6939c449a8e918339c47fa8a4eb323e71a24388c649eb2a390249cde8f55855ccd235784bd23a5b8d074dd3e23f034cd2320f0b51a4440aa24dd5144897aad0348d331fd2742c4e57a4087f42e938123ea49035148b24a890227d124689728ce7146c920626e6691a169f48b145e859af68216444af5224de4249447a14c515659b2d02a5099d653921749145a4e052223ebd0872457a5b89b2bccb55c34408c52f52349a891f41d375268299)
(br 76
(k 7 12 0x15150481071a8a824090b452823cce41673da296552c8b9c849accaf11e9fa8a4412342d3355afc9caa2bd48ab417b5148b14b398a478953893d47c8f984a290a950a349a894b294d53168247d3740847e0685a46bf08b81a1691af45e94ac548c244a54926f092ea394e3392928490b45b08851e45e9ca611ca71206a2515094e4a2d24a4e04a290348d1b9cd848f9ca465024e52fa4d4522c9)
(k 8 14 0x32ce240a42ad24a4991623e1654d4b6591f91af448d7e6590342d235ea94146a238a8290b1427d8a20685a46ab1ceb3156bb33d5a24aab22c81d4c69d2d0b17e28cab9b9518fc8d7a12a5ecf46297e224d348d7b1f4dd4a910af29507b3aaaa484395e892949541cefa79273166e21c25cfa43c85021e44494ae51caa2a1452a923be9e8392346e6f2112a4f5caa29091e6727112f4de4272a8a81b08a6d144ac249ea9f3911b3568a246ef9cd2483a6e9e9398c89cb1485cf693812924f612a295352c77c8cafc6d039cd84184893161a838e346d339bc852221683d3c12355cfc5dcbddf4912f5d5394492a84847a1caf4285faac9f206a493e7d27ea4a3d6731523190bd396a69f885a3691a4cf4a5a46818ab3e8bd5255e52884a932354d2f48c7ea2c9))))))
(br 147
(br 105
(k 6 13 0x2d2909cc7d28217ea1aa642515a2434ab1a258933458c95384a444f946838a929eab28d1e8715284a948491948887294848572ec898ca457a8508323d4a116a526e2e2949b3d90e4e556cb16f1f)
(br 145
(k 8 15 0x11e2f4af56d4e5f82f9164894abd286af2860e12252af4a1abca19e92113e91295652f63b97350d1650ea61ad3eaf09f578478e69f4894aa19baec5457a2445fe8e99abd7e538af2a2bd2fca79e8a992252916bd1534d5339085ed4e72a1155a9a96af838bd284d917b092944593e14d73a9abe6eab14326e9ea86a51398388ba1a1c102399dc55afc4fa3e6e11b2183883a2e86915e9074f5434ddb220e8727a2ae6e9150854e0e3249f9ba2c419ec27e6eab57a8c2c4d148490983395e9434ddb24dd42274ab06ca7d433784850cf46c8cf344d950cdd4a26e9f09f9ba86cf09f9ba955eb3)
(br 153
(k 7 13 0x14ea528c41db253d429b0d927aa92755653877518a99063db3d170a1728835492aab5787b135486ce8baad36cb1191cf6b3d8739ed6b54eb646541a588f943852435927b1733ca9a2ea3afca8a4a50af5562a4a13449bb6529528cf119a5a7d5e16ea0b04d14a4a38ea4893ed92bc26e9ea4ac155a8536b3)
(k 8 13 0x9d4e4872724e87d3695350d0e52da454e864394b4505eb0672a0a329122eb195141d1fa9857b24d922e5794abf41aac6c9172d2489b3633987b2ad062dd4745e869b0a167941183394655626ad928536272d94a54a33d5eb30c6558632ad060e6cf106872ceabb18ab5990747ea663d670cf1418baaee68321257acc83a3e9bd4e9614ab354c24a8322d4a09d31b24a0a94b1579371711e51516519062c4ad4d9732a73752c31aa68357b3c86818d470dbd8479cc838b9161a30da9a1e86cb17341947a994f51947514a390e48b66b226ad130443922d9a889b94845929505575358c2449b50a0c3667ea2a82a3838729a2832f6b4923631a2a39e86594139d8c4bc65d1ee61b268d4541b1a0c3b9164fa8e4b0b))))
(br 162
(br 82
(k 8 12 0x4bc4890aac9332308948c6cac8894890b4112241a728b8a1d445ed66468fb6420c97ab448942bb8f85d8bb71d0d3791c2436497c7d1ba88a892fa1c7e124f53522e2fcbb28e47439cb243261a1439cac4d98393540cd31931b8f86c9931b0c9979ce3255ba3c0c17673cf96dc589f4bcb157c8e6f211573be86214d92760e20cc9236e52ec5daac62d1655a965dc8c91adc52d1b2ad5a649772f8f8ab891ab63ed12867b29)
(br 87
(br 153
(k 7 11 0x2f4c1344832b4c916f1f2869eab2344c9a4a83170ef4d4b7a489932455b66a22aeb3230c9c08cf2dcb5a36e727da2344d92ee4fb26a22aca1a7273acccb60867a448327e822f4cf304c927d63190b38ca4729)
(k 8 15 0x11f157372532f11fa592f1926796317a1b2c32e8e9a95f51e4248535a189bc865e50d3d8b89acbe3f032324292a448954d4a1af51758889255a24d4b7508bd33ca0a72c12869ab44a4c845599f194889339cd52ac4aadd0616ed12845e9cec1569192868fa6f352dd931b05dcde12948b34f6be41d1f4f472a0e2ae3e9e9c6a25945db24cf2ac9f13eb12d65d8fa2c51e59ce4bca3e479673d0c12c6ba2c693298c93722c5566e94decb195f9bdac3055659d2dde072dad7b45a365ae96bd2fc1c4ef2526adec569cb6b45a8c67acc4252264982588b14688d27cb18caee8647d3750c38e3238cb39ba0e524d9a1dac2ae3e838a12ce6e7188b25264aee877b26e526871b2874b9a94315651bbc5da9645c7d6f23))
(k 7 12 0x2acc1344d34a5215242ecc92de46948b5a965dcbddf430c9519c6a08b31465b8a35fd7b439194315db0983239cc6428566aa897d8d5548848d56adcfd294bd9224671cfc43ca450d96a5cbd5a2f4c92dc71cfc54e872950491a972f5dc7c0e7acacaa9d0d578f90b94859c0d532c74397cf45f9475e99252d9671817aa32cd1a2cce38b2bea8d8e4737)))
(br 167
(k 8 13 0x27b2915a32ede2f5ab2585d0c568c99ea42819c73f04fdc6a5dad565b8505969315269aaea71f14b949494e9251538b5850b2734b559aa2b665956d3a9cbc929479089b52e5e22c9b52d264bd4754d56659c73713626d8b52c4da969328ea9aae6e5ad4b26cab9792f2ae3e28e55c1d1f4dca59572f7183dcbc38e5ea3a1c4be064d6a64be96ab65894acc33d669b0cf599c74b19ecb2428c9217195365aae660c16a8ad5e992484b3a9a4c0ed5e94ab326cf617ab326d272f192143689035263290acca489390a6d2226d5acf1062b50d48536b724223c7d8caa25b84dc84ea116bf2328f2429b48818d524a91681d1c5057322553531532f41aae36af)
(br 145
(k 8 12 0x5d88f55963599c73f17e2aeb671ce45454d2ca6ad267e94c7c59a525742cd2250d26722ace323e71acc55976bf9fc94a493f54e522cc9d0a35ea3d6f8c890aecbf14ec9176b7295c61ab49296244a35dcfe4b43052c84a4a44a35d8b30a5458c93da8c17a912954624ccf27d6611abf2f5564bc584f8f6b32b6a3232a8aac38ca3ad95155ecce62cc359676b1675b17e27d1e54566ab29252546bbb185995327d4628cb3bda2c519676b049dcd499095352522bb09154aad5f37)
(k 8 15 0x47956779c73f0b1b8eaea5917a1859aac8bb8e7f3928e57c28c31e8c56547ccadf671268b6ac2e8657e7f2517ea5824d6e5ed9451d5cb39de5ec949f957b3957a9cf68729056dad560b8a44a1b1aadc627eab1562de7a94d8eae35434d76b739e86ad82bd576b39e9615aaa97658d2673865d4439b4d573d0afaa977411c650cab69ca6a71f1660c652aae3ea18358fa50aac9d13a948a3419363554f4356e163548faad292c753698c913a4f6a6bb2a2a591f4969a40d539e89d54692ad4e5972f048d651a4c95992947908b33055351d2652c9b97919137214953e5054d4bc8ca43470c18fa43535594724a94aa6a3a7ca393657aadc627256cbce312659cb373d0c4bd3657d2c50ce657915b1d4d9737))))))))))
(br 139
(br 132
(br 106
(br 149
(k 8 14 0x4d88d5c87144933412e2a0a04aea72c1344a191f4ecbd2be8215e93d0455d2cb77b2aac2a2a5250215eb29c4aaa8681b0826f6eb92925789b96a66624b4bd12e57b6ec1ae4558af4da645b91ac9a084fcec4092b6509562b2e85a874913655abcbd608bb235432269b68d1498a82348d33b9432269b2ad5e56c68d1cbad0545968d113ac1a489727c8b2ecab5eda44393e45820f3ab4adc9f718a515eb4d55562969ca771326260b4d434dd5c2952e4f842a7dc61524393f3b276af2f51f0af27492204c63ed25762fc9f106af458d348c5e9cce320cbf5589f1a4a4aae7717254976852bd3691)
(k 8 15 0x15b2ab5355c64aab4b1675cd5ba696955e5b3b2ae2af5590cfc918b9224992dad196856c867e5b460d5653452da2c2bfae2bb32563b389b5b51e49d29aad044896dab929a2ce44d9572fda62d32d25b572b74971c34b295e9d8b095abb4593b698adcb557176add24628915496f3b719574fcaacecb185cdee76e313f55e269d8bb71d6d36264459a226433b928eab8b79de7c699165da0489a769b5fcc407b9daddc615b4b4ecb7296976985695e52d145495a52c84469a65556b2051d54a45765049dadcd313b7189144aa5571f169106b713a569d5674ed76122a2aed1612ebf20c4bc7da649d294349da165d9a7314d8516caaba1421576add251f0b74b9364fcedc743))
(br 94
(br 85
(k 7 13 0x524a4d2c49c2ca4cec2a51e698ad91f5334e765048f91c7c4f60646646bf2962c71f8191f91acc8c8489d53b8e93d4655a52d3b9cb2c3e9421428749cd621d965ad81294524cbb5a765253babb4ce6292a09acc0976528a14ed494e541359cca0afec61cd1f07f39a8439ba4cba989f234bf9189128aa4a5e62ea6ab8975b9414a51a515418c9cc4f8fe46945525395056e50633632d652c9d672b)
(br 73
(k 7 14 0x485410be3b90b65842c8d358ef13216ef2fc85a32cba29cc27ab3d14a559626324bb4e56351e8621565242a58fca4a19964a52d89c342155a3e8ef438ef2b4a948a04a290a8a8a99d8cb2f9233a9428f)
(br 93
(k 7 12 0x52ca48123c1e953ae8ad5862a14b95d4c95acc5991f432dda42253e2bd2a2bd1e30481b08892348f29a9568864982af2968211a4788d2bf634fe2a4a9cc4a9292a9f440a95434527a253452062624637c4d1e599295168634e3f211de254a5a294344c35a8f2b868a94085b1bd4b48d1e91)
(br 101
(k 6 11 0x10ba99cd29094cae1662a84474a29232b8598aa52a4568c509195a3b0b52a1c24656123275291949d5a54a2c459323d98a25681516324e52ba19534a64eb31522a6722ce3a8f)
(k 8 15 0x40d8c730e68708d56a73132963dc7c0f6a5264febf12b8aa5a256730ad51d42a09ae8a52d0b060da545398a72b3f92914c732b547474da14c811cd0d4893b51d1d90a5c0fa734a656a5a7621a53898244e72b13b39a5286c4cee9f09f898e64ad29a189f47c4f95e8f0debf8185152e4fcad1f122bf69a2ca189cd5d438989f9191340d233d82bc952952250ce4409224e542ad51d16244868c5596ae3454128491b068b3947547a5854d5ab1c4c2b53eb1a8f23ad84fb4cab9b289adc93d244896e93ce49cd0c52d0424672a0c3451d4150ec22dca0c9d43a9a04245322dd2e5094a48d3eb9161509436085bb04b1a8457d072e284c116f418993d10b6510b59688b73154352d14a294a678732953e10b652944f9825088529683455b8a0d16da25c9f2ca52a8a91a827358cafa1ca656b3)))))
(br 91
(br 93
(k 6 9 0x9db8cb295e9dd0d1f0a14a84d8e6a147e2a2049f45471a54a52dda44a89f204956096130462d05122929f2828125542204c9235a34507d21c9b71885294e65587d21ca526d0321)
(br 145
(k 7 10 0x27c8985b4389f39cac4693f3b14a7b0a127e525054d46871dd55f528399ad32d30bf398bf4e9a611b3b71a4c1ac838f8a925423676e315e839596523464d057eab256a5842a0427cda419d652504a4d351a274ab0d6559f4b90d65048d55916734c92b2ac7b22d4ab3)
(br 113
(k 7 14 0x1632cb4328ea9945468734f88d27c99ac96955652272831a441ab225cd3530e69f28a9ea354a305614f5472c3498e8a294ad94b4cdb06a9a8549a0cacb189f476a62529cd4ed614254ca51d296567b2921ed419889ca8363192872c7279588358c3fa1d27a9aac55e26a1a6ca2aa61cc93468974f89f13f594c8a4a3499a689f5644cd354a182952928127e3a304aa94a8113a950a54b93a9f2a6833b)
(br 105
(k 7 15 0x28b492aea2a1494a82a108196894c2ca2ad3535094514939ac75742a0c28549b485f2927358eae2ae7329363a288b2ae25b575a545c5ac693caea651696b312d5265655d45a5a76bf2aea29453494515594a5a98d5d0a1cc55e163b252a09acab9ed4251677132ae2d345526c689855ecc41e2caad8ea644c2e68b63a59132fe771f0a4dacb4a4f539594924d165a55729345a5a7743)
(k 8 13 0x7325343106a993b1ce868b1295f88d4d8e64ea4c5f8bf10a4aaaa52a0c5150a25ca0a04e641d8c14ce63647b33d075395aaca294a96a92515574288328a9713a7b2f8a9cf54951543282586865a6a6ab92d55e8bb3398314a547682d92ab6955c8ea8252557d3949c68b4d2c60a32ab282bfacd16c60e645d5d492aea2cb4a2a853613252b64a0da64eb32762b5b22fc83428b92748114a40a523b13bbdad220eae4fc4f95b574ee8ba70d25794255d21429cd361539690a50945abcac4ba6c8b25656ad24e555ab9412825523fa7256aba8359a2d2d6622c3b05f4b97e7309b4195a2353e8107faa855a290a4aa752713)))))
(br 103
(k 8 13 0x34c54a4cb19554e6969d8ad9fa6c5165a52d5e5a4a9a7f45246ca34c9b9daec52d536988b2ae464f49ed2d03b389faec9b2d23168b4b89acc263574fe062e64bcfe262ac48aa489c9c4796657a4e89b16a6314a9cf44d98b3152676524aaa733d28b19a5b2c2a48d5d862cc53d18aa49418cc8cb2ab2a6a8313599034ed4b6590b4ec9fa969dc4d375b09dae4ad4b91614a54a2ca9906976585052969a26b92bc94ab53648ccb26c57a0d5615e93d053b52c2dda44d9a614281526168cd14b2a76a4a45761525f44ca4d8c4e9569b2466c922c6ae6206b29925a62a4ea50a51c6c248c745589991899a391949d021572752d041a36d4693654ca5672b)
(br 100
(br 85
(k 7 11 0x49ca91c69dbbc4ee16274d227529a0afc93952cb1421fca949ea64b6b6a5c34505754299549d2a48d952e68b19087548872ef27ad87324d5385a962ed0b49ca99dcf4b19392ee764bc91d14958c89ed55531f0a943a4e27d272a6761acbf15e43a0ee61f4a14c457d550b2a527a991f17e34a3f3b282d921693939c09293ea86c62a6472b)
(k 8 14 0x9723ca3ab656c18d734b81a0c569528b09dd1495348e62530b52a4c898ad2a45295a4b5532b0de9194a569533b718398d92148f91d5c54cb439a4e9dc2c3162703459430e246c4ca9226c149a7c4193e20c50d7250e8a8b81abc4989722c464e293398a2c6527438a0a54ad5094349c93ab454c692434147516c552891514328ee8f274628692e6aaabf53504c74315350cc623d0f2713aa2c655e0ae37a3c9315e3e9b4262a524d1e40a532109898c6f479029154b2c4ed3e5094a30a9531aaed55150954f9425296ed224caa92aa927cb6a82a117294a964227b3b4b4738833163e9698b316769d2764ed724ecfa12b0b234e6a11194e959429424ad1aaf282989294f54290a968a48c4392638c93c7b2ca1b9c98945a184fe1cbf48e562fd4b9ecec2bc83378af318a94388149c7d22bb))
(br 85
(k 7 13 0x12b3f93ea129681a769193b364be8ea9da14369665493ea195b0428656b911a1168311aad9183e94a8516e56bf256bb2a6a5a76475368ca4ecb13f52d7e65a76e7098d8d53609764f5492e291102ad13656a922a67b556587358d53ad8a5a77032068ca9363048bbe76935f8cd3046597e832ae35b4c2e4bf3350a6c943631825d850b050665d4e570b)
(br 115
(k 6 9 0x5fa2c5695e216ad2957e931723455e226832457e9b091529521332956b2c4d91a54a86296c114ad1122bf898bf1ec8b2874b13e5291b5b9194b1262b54b4365acca9a9621c98a530ba194391a76bb)
(k 8 15 0x2b497172bf26c4dabc3a8d38a98a4a94b12e39caccb26cc618a2124695e3438943593dacc515292055a048a2c672b87b3fb4d662622ce72a2c344892e579664da3d8a5c865a0d392576514541c2c1fd0290c74419ed7e0f6a1085b289d9da4576a512b50972039a8656d3048cada6a1acc55d49b39429b608b2a5aa4a84216caa4b057655c9112d525734525689c342d90691a3d8a9f14b5f8bf4589714abf698af2e447b14bf4d85b1ac8b1432b2964d98ca192b26da61c4914858a9f18a5f9ed665a456571a49725c50250d145494321276915da340e69489b4e902ad659452c68ea151511e75608a51024793a94ab57e27745484a92849da457693))))))))
(br 140
(br 162
(br 91
(k 8 15 0x4ca744eb64bd2169315a4e93285162649326c899428955e8c92ed267d1326c8c92b50a264ad5e94b42cbb49a1c4c84ccb4d92f4fa38c8317d0f2716612e4a4c54c92ac113eb13e8a0a64c12c50f1d14947da644d0b4984693a39ac56650556cd11d11a40b445f9a2476aea4a650a1c659a66b116699968d1262b12169949a6c4589d22d66235561629d4848eb66922048d13246867a388d41a3a56d94419928e95b57256569925863b4942868a8285395215e8a6c2c85d951d1669f2c65a2744ea9645b4cb1accb190eab8fae45687327526182948e64ec4d4348d7648c8fccd56af)
(br 103
(k 8 13 0x136b5ccc698811f48f49862abd3659d774b4fc4e4bba5a7e2728e976819a74b2d64e69733b3acc99a962da92d2e264cefecb17b5ad4b4d976c18ab29257a6e669184dac4996998b1839a8912e502acd9cc593657983b3dbcb08cd589a36b16b2f8afb3d1c6cf164d95f5759cac2bd762ee56659134cd36564a5aecb799759e4e4d95f2b51d675b17a589665d8fa2ccb12ec5dc9d31488b32c53626c59e56b32ed724944aefa92e5c4c9925897c5997767579312c59b43)
(br 100
(k 8 15 0x81932b92b42e49145898a4526b12262aea4a5ab92c5c60b189a2c83818ad2c5269f08ea1d5a23c45a1c49a4562cb116167a5a0ca1a2e0652d5728f034cc22cd2469634365abc44d8a55d494b512214c1948b92467a504cb4b4a0ae47388da4a5b2729a9acc53a66c932276311f45c8cb5916b3d0d5e27c8f1228b226a1d9d62bb0b13e97f12b4cefe892c44cefe39984e54f5221637f3953d988526ee58d6d23123339389547d2b07142d2298a82bf12dada6691a3d9a11666c8c919973340d5e0b195a17632733311fbb962a0c8c5f93f8fc0d72ab)
(br 94
(k 8 13 0x11ead27c46a7ab31a65d9433148f4fa1c598d14f9767d12a728599dc8d395022d4b1718d92c49947a4423ec116ab1438495615aac459b04fa5953d16638c8b49556d92d21cc8f3b91ab113e5990a7296a9948c744f860c74fa2b49f246ab438cb16750c8f58aec2c4f67393eb309e9c9236c8ad52562ab48c9c256914f81f50391a7d1612b42d2297698e30e31c6b1cacd7670917197e779f456cef91a3d0d28248c7d564b495a3a854844298a92a4566b91594d49312723296adccc62cad6611f234ac56d1f91a8695b44b15d847a3f234cd5624c8b2ae06af)
(k 7 12 0xb94742b4b92ed3e2b526810911f495abd666c84969a93acda2246bb29ab35ca345c899b2d5a1738d4fc56845b1657595988b24c9b57a64335b24c94940d3334d720b926c39afcb395d8d030af6099666ad6b0a733373aac5591658d222accb568cb9c84f93622d225cacccb2ae565d88f17e65976ca98495848a047323e3a5d9dc50e565da8f6919a8d1a65dae616b1)))))
(br 147
(br 85
(k 7 15 0x2dc23c9543972505494e522bd149ba92a51c4792a59a5f3d524a4a7a87166b95e96f5b09e91e9ca457a33cbf28ea49068f2bccd26d966993951d673316758e621f5312cc5edf4ada3a722c67d2ce9215e5ed9cb3a0cac5999619acb2ce664ac9b32da74b17d1d57a2bead9225caf5c62f4adabd7e2f56723)
(k 8 14 0x852befab919f6115b290a1b255e5a857d0d3325699df53a132cf2c457916478c6b5b2447af6c250e52cb19e2972d266855b88b5eb4c4ca828ea5227c40a469909b5ca528d7388151d2339c45ae5295892311d488fa811230d16b2913e45a56b95e8276564d97c27d724ea53675bacc506c25c941434b49225aa74b49225aae6565845ccaccb0b15aad248b4e96292579492f565c18b3b5cacb0a1a94b2e862fc59572b0d0d5b91aec51cf64382ed227b10287548bf2cd321629121d2a1624eaed92264952ed5b2665aa9296a6d6ee3))
(br 152
(k 8 16 0x2ec5da4c948c1345029f182436ea23cb962a64a6a7a9f881a0a6a949631cc99a5a9b4c92b2733373aac4793f1976f55935254c5b0a525c8b0a3d2926aab2e5ceb108f2ad624c93a4a95d1732d12b39b28af12d4c9629b2666997690a44b95a88f2e58aed13e2ad724f5225e5294f5524f55d1d53a244e54a857d749faaf8112257c866a2153515e2bd964ad235d9dc26691afd2b55891659777f0ada467f95039bc93ae51c64e92355cf6ea22c44d1e57962cb15e4b53e4e53abb62b245d8fa2cd9a5954d0b32eec28f27e99a729d2ee39aad2213a75226bb8beb5116c55c8adacc9ccac65977435789ccac6595e49d0c2ad5e49ccd36cf1264290b17c7317763127133e8254ad3153b1343849a745f966ab6691f25a7525a8539445b15723b4b1264609a2304b54b532852165da4d3626691aad5eb7)
(br 102
(k 7 12 0x12923d5a5793e930ea4a53246a6c99a561cc874ac9b136b1afe16ab09b94a1a4d51d38846d6486a5255c75820ea4ca7459ae49296b2913659aae82b72b244c38db559a089b2748f2e522cf1562ad8224c5c92a47aae820fa95a3e1c4955f93348d1eab48b245bd56718912ac8f38c55ed25c6ba96ca66a0fe9f2b4914742e56f632aeb49472b6ba96d664a2ba96ae48f6296ab1)
(br 92
(k 8 14 0x13917a214bd2bd6f412d272a66a1a822f4e59cd941f48f2cec29ca7f2d0b1a18bd2c6969f8c52d6835d1a65d8d32ee8632541628bb479673d25a428abcb539b285ece52d6296b4d0c12c692a6a7a156852d682283572273f0b195f2b44d6655d2f1a194549832519eb5b493f51d3d2af41728bd1942ccd3a591644ce34d976c51c725182a0b967229a810ab96a81a5a9b6118ab196c745ba7a27b332835717b3f52c99943aba969fe9450d414f6aea5a7f817285b97ae519eb5143ab8bda5c96d216ab8a0454d04b111f2bd6ec1ae961079b0a0492b449298ab19685a9ca891927529a96abac509b62ac64359)
(br 142
(k 8 15 0x11f571525a8c90e2991295dd0230aa4b5b081769359af4c910226652b72564ad1f2ccbfb18bf47eee39aad8229aacb8d292ac549756092d5d56b61589f413271b0899156e536432cbd2dd32b5252a9409392a4d92d68227cb723e47ce347aad8225ae32ac559765aa3d6287038a82b54c8ab4a4559c48119f415492d252a92d5622ac99889d5c40ccd0ab760a6c2ecb332e9632cb399859cce1a4cd0355824cc9a5c4ca3c0c659573347abc5a9ca2d4e7176c9272bd869491a69fc2c6591f69d2c5997e8fc0c248b34acbf47efa2fd1f3a8bf17ab3b3ccd5644c32561899974b11fb78bf305570316665a1a1664b58caf26d5733478acac689cfd3328f391334292a4f89558b25c691)
(k 8 15 0xb51365527ea1e0490a463b67ea5a9a7d25a7296b592063667ea0aca92a9a9109b595419997950c33cb16a4d250702acabc5b99e9b0d9b19922d5767da587d2a4d925a6cd94e516e58ad6af2909cdc522325a2576822dcc960935193810fa33d676d1395053f9a8b192a9a9125a72d66c20cf968cf3266b4b24696cfd3d19339b78cb36458aca7296b57296a0ccd2d94a74244955d9261cc95a1c914f8b12ec4cd5796a7a9f6489f9f4aba1c9b5bb8c608993b4409da4cb3c4395e3e8599dccf39522bd2725693e15caf5dac44ce6a96a9ac9b09635b45ad74cdae35b12f5948c9e8c99cd5c26d9e3049ca457a4d5934bb7821c7d5e99e64d2cb29ca5ad5ca5a8333948cb2ec9f1624fb25c68f)))))))
(br 142
(br 108
(br 89
(k 7 12 0xaf9fca90cb4895f3514b898ab999352a44c94b2795b9c2275f3f94b29739524a4a0521237416291b4ccac89fa48a5a0cae4e272a4a8291099a2abc90a966abd13d4ad4a507124ae6a5cd672832b93b3c22c932663647c93cf6664b45f157b9a5a51557d99cca5a836313f279588b52c4b94a4ccae26b7)
(k 8 14 0x3d8c6369029710e3ea6440a956e27abd96e7b25b2b2e64bced3ee30a5c4c835b93e23cbba7753122835f858afc9f818b127dc68b1494f6a68596327b539d8838f9253345248b49506910e62450699c6c6693148c0d7e244854d4a508f439415252252af44394ab7718b19cc46ccca9ac6ef38c3985c9cdde5654971a24ad2c671a6622c64a44e6bf1274f91a4596349c734894a3255e8395aac42ca4cec85af5561627d24448898a4636ab40d7e106af28a54ce68687d40ade260fe9a97aab27c3eaddc69315e22d5a5284ad022933b54c2d562b442a6a3eaa48d91e4ce6aa2abca09224ad214d662a56489ab244992547c2d6227a4495e46c8f488faa912e4991e7722d9ecb))
(br 100
(br 93
(k 7 12 0x1572b09123d5661cab4f94b3b0a5959c68309ea62cbb39314f5c638d1b27aa4cedde554c54a462d0531959494c63f530efa49612fce3988456d2a2d24a2d06562933b8fd8c9daa64f6ae55ca2d36524fc4ed526296f579892d25a59e8ab1d3452dd45f92db0a7b57a093f54cc2ac25fcec35b134b9cc4c989314f57e46d3b778a0c3490a527d10294cc49da3e2616f5752c55cee3e93)
(br 73
(k 7 13 0x10697a169daac3e94a2c52229486a624ee7aab8d93581afc668d6a591623e762b4b15f94b4ed5e6783e97e7328b0d0853687d90a056f130815ba071f07f4d5564ed3e4ec731f56ee312e294b14883b8ce39ac48b25c58a466a2c51a4cd212628fa4552cb)
(k 8 14 0x98afd1f04297b135b89d90a5ec4c41cad3e20d135f89f2273147e068b28a5693b5288f22d622921ac739da5c319063ea54438fa39a656e524a9a2d2b2aac386bb987315a6b4bced3ee312e5152128290af4bf488bf428a521d5a2529722c8f08f98a42a51164b8c392b7747a4552294a90de91122872928fa628f588515230d23c46c8f4358aafa344aea699c9c47d49a2cd49993d8d93329555948488da6347aa55ecb1222457a5784295eed4a4b12c6ef38c9d9529ab2e622369dcc4b1a1654e76ef2629db2c49cef2dea6b1848bbe76e3a493b54c9da36bf2761cd3b52a4e9a83094a1ad5e8354b2c9994950676e39e8c125b6126b591da58cc45e997290669cee62bd73418b74eccdb19c74912d30512604bd32d494ee7a5265255563419593b14195adc52aaaa92669dcd63eab)))
(br 88
(br 152
(k 8 14 0x95244a557c56ac281133b0aa68f2ab1b2b2a4965494959c8bf4caacb91de2a6559733b13655cb44d973490b25d93652865236b0a04ab48a4d7e17255cb54995933236ab1524c947b4d844995647d4d2965c2c8d9c6116bf17f7322b411c65b9d8bb26c4da36b338e5a4ec8b2ee3e584734a51b38d2657adca3ae6a0aaa3ba3e4ad555047747eae2fce34ac48a425acec719dd1fa485c90e1dd366d2d4a9968ab22699a6d5ed513632294a6e562ad6629455d65474d596cf)
(k 8 13 0x14d5552d44d1f1565ca372517247d13a9d6446d82729524d65a4b6276126a93a769f895548ab23d1b6094b17255cad1b96d2439552394a99692b44ca4a3e5565689af454a92d5276a4a3eb760d048fa4aa48b317acb16ee316f1f1c674a3f4916f136085ba6cbb27674d24559771f0fe3b522669cb255cce4a0945aa9414e4afaab45a98ad12e56d8555a589b2fca5d84a2ab6ae2f4b297a932bccb928a0a8e40af44d952cb0faaf958959fc95d5c60d1495ad6922049335495a96b78fca4a6a82536aa272549734d9d9612e5454ec5eccbbfd0539a98b0adaaaec44d9665b97c9d9e45b9764fa4caaab6ae29aabd545bdce7e4ee9321))
(br 96
(br 94
(k 6 10 0x2cc9f2dc899d2868a98f8e344d1e8716e5489325c992a65211eab74a427d0b3aca924c9129095f4d5279ca4424e262573549d66af)
(br 91
(k 7 11 0x1591664dca451d6626e622ce8290d5c4d8a95f9c628b2b46d6614595acc90b8d0b491af59dc626d7e2a48589cec256165ce36599314948726dc626c4d9762fd0239d5d3b89a4c4d8932ee26af2569d97656539b989325529aa859ca54917739a58ab52cbb4ee831f)
(k 8 15 0xad20c44d5e4fa4c4c51fb1926bb2663d97623cb9a58b995acc5654915e4b952525372915e4d92547d3d5256654ce42a4b39ea932146840ab45696a9b2bc4d91b9aacc8faa52624226e6211f4594c4ca4a5298cad3e085a2a2b2918a455369acc532ed0fe2ce9da1552939674ad1f9a892a045c8fa39936b32669dafd1f29226ca994a632b7696723d0d25325102369533110254d248184dcc5492772540952bf15a449271cc87419734cd36204a95fcae16ab04fda4a98984da65492a662136772a495a7e522a44dafa6f13654a0454cd547a08bf26b1347e72d5)))
(br 84
(k 8 14 0x1894e54912b4cd5647d649925a2f6b2a4a048d8cb2fc2ca3ca4c6d2240dc42bc874c8992d29ca95225dd036108f678cb2cc6116673a173d5596f310bd3693b44eae54d0d46c5295e4daae6646cff412d272ac23952da08bc8b7296ca2d4d52967b691765bb94a396e3154b2d9892518a92a446796e6acc459a27612264ee3f419cae49ea729f86d196b539489ce4a5a932d0cb5a8932949972a5a9c9c6c21c4895e54914d5265b612929fdc5022af3d51d3f2669fb34e5988586969fc94d516a52aaacd2a699b948fcb46ace68329282aa93350539ab8b0d36769f8b72e65fd05394fcb997f3ba98c55552914a5bae45da3cef14a5e96e4cd0355afc47a52276a5244af55b2c4cdce5bace7a554659673d3be9223cb90a55faac3494acf14a2d4af77b549eade6321)
(br 92
(k 8 14 0x184a2ad48fcb4e53a47696e67ce45a45b9e57e698e574a04b89ca8a8af2f4e717a6f565473b4565ce6791f76dc672912928a8bf728712056a2929ec54a494940cb5d244c72a4a899c45ea4aa4a26919cd84898cf2f68a8a8e545440ad6d210b2d74859c951316f1f9cd046999e6645920454d2bbfa36abd262a33ce715eb766869ad45f9a6d69b46a87f5b83fa14cd13eb5e0a04314622d557308cf3c957b4dc455e568d8eda9d265a2ddca39c89b3c48b54a4a768f95eb79ccc49d9162dd364ec5bd4c5ed5ece54d3f16eb5d5eaa5355754c6996f3bb0837ad63148f5289b5bc4cb5a8e39cbd5296ebf16e5eb8c5eace7a4ed572bcab39c4f966cf2764ed574295eb79885eb8c5e96ebf2ce9321)
(k 7 12 0x2cc49a662cd9e12b98a54bf85aac54d02a09322ad2ab72362cd1ec50b35596e27a9895e5faacb7728714c4e51e432cb37699e919c85f891659673d1665fcc642a510b988b7699134ad9e2dc42d22ab5fab4b08aba09615065a9c840a4c659673d52642bd)))))))
(br 134
(br 152
(br 92
(k 7 13 0x2e677176d116e4f8b7698771426a99e52a0cd3106e75d93334c2dd27bf9272a6ce83558ab39ced0e655e269387349cbeb759cac6997646c15e831f6a6b1cac48ccd56bf28248a564e4b3999a62852d39f664ac96c4d3334c9613d412452b16f1b256b31632ce56bb318a6dcc8da7ea2d0c8da9b338591b0e6b19672b29aaba733334d569b)
(k 8 14 0xa3caeae51e7e2d4d599da495d747396ee50a55f95e14b2b598812645995ea56789b2edaa252a12b254a72a528e4fa72995bb445a94227eab9d66a51c9f9489cc4c872bc55a4532d90875b93e38d1608b48aa422d525fa9417f434ceee97943a086897f431ca52aa6a6af65889adc48aa4af498969f454a1c4b53a11647d4d42af05bb49695052daba8aa50718a8e75a6721dab8da541a2a457646cb0b2c4394558d3356c6ae452227499e7d4ae30994995e1454a45499ddc7348afc1cd2232d0e20cbf5789d52cad56c925659d2528536122b316650a6d320ee911229c943535393c9329b4989b13676ca449a044da656e136990994895eed1024cadd5655c1dd3648d244d956a1176af6a854b2c42cef4d522ab122524a1bea82bb2265793548a4d92c1))
(br 162
(k 8 16 0x22657d84579722e50371192a10b332e56a3b44af90b32e969126a4d59e44caf2e57a11b99173815a56e089abd1a4cadcbd6089d30460a1c9114d2652213f4d4ea945357655ae44ad56cd1566595344d33c291367abd93411765ba4e2822568b48942bb28211a914592b50b2c99aad5e0bb629129109f48a829d5299a286af24e28693d9ccd22aa157b24ab91357adc9395ebd6089919e5ba9449caf5db2460a2abd688438cb2cd5e8999b6915e66d7c65a2666d2db244c469324ad7a52acc95a66ab0e722c22a8d95a85927694abb17ad35cce42f5825c8913341dd96af2e59349)
(br 172
(k 8 14 0xcb33c9caf42c2812855329169a08cf2dcbd9cb445a557968a1504b4e349155e72c9296a1a7e494a5cd4c59cb646c9922c2e9324d9408d32f529324d95080aa77a8ebb2ae72a4b244e90ad9489693645da56b5ce5a32704d97f0b558d31a2a0cad6e1b2a0cad9e282bf14154d5b55b8c55cad92cd1434d9274952d5f8b3272bb2729b898bf14189a6c284919ca82bb1b239941b1aa6ab19a5e9b25b6520c55ea46724e682b395939504ab25655e72b72f5a6b9)
(br 102
(k 7 12 0xb89833515db1864d8ee226cb7688c960873a7cc950ca4508cf9a871a369316349dc695aad933912224d3e297714e5554ad6e4a4b96789364838942a5264b916ed14a455b26da23649956e715e9488151d72cf12b55b26c74116e12755b8d9349)
(br 147
(k 8 14 0x9aa84a6a44c10af3669b6108128e51cc21f49b21d02a936438902c9b0947296a3d85430bba5d9d55688af59d432cb55608a3d846594771d55671826cd0d432907f4cd926c8c9364e2266af2f4d96089b1926ae24a3cd43f9b34d6897d60d2951c558abb49fc326fa9acccd950860af4284e75d9965553f51d56c928f351b219753c08af60bb43057a4cd476595e6cd35233918126cb9408b526caf2e5821c665a1caf2729b508e917ad90e3558e35d93565b252349)
(k 8 14 0x306969fcd52d2569aa5b610396c25f93743ab89f3955515560d36662dcbb0932a8d2af1ce6a96e9b14268ac257460a046c99361256a1c09695777a7d1663b4b74d976b91ca5865aa5a5ca424d3e2e57655d9252c4f977574fcbd354c9608a12e45ca745d992a9152949d25cad45cb06d2294e91d2b908d1a4b95bb06bb41048a34a515ea112e24516a96584f916af49877da454a8662d5c9aa45762a49326c4694ab37381bd6b295729b25a55c9157aedaa2ab33177434fd53678a9266c136452ed6a99559a855636822e4c1a6a457a34cb30b3958f76b2d2ab96649d2c8b2d29989f4ad6baba6c23553abaed6f39))))))
(br 138
(br 92
(br 157
(k 6 9 0xbf42c2dd275faac5fb4c4e4ee48d1e2ad7e2c63ebb19250c8d246d54f9565e8991416892140a5cab27d6ee3242988b79c9594c8d5565622de824e5da9b)
(br 162
(k 7 13 0xaf605572db6515e5ed0c5095e2157b2516257d55609894a4b4d94bd688d12451f4f455aaab4cad934927a4096ea394714257ade52575497694757d5558881d754964cc4af8a1b24bdbe877d0e5250d2547eb32109b9091f55f424c8bed4c57d7d69c488d2577d648c4d25da2865266521ac8d12beb4d26ca2564592b46d6e5fb8cd309795a36b316395a36af96e69aad7b392cead9532075b98a3f41)
(k 8 13 0xb2ca52109164a5276929b2d24928bba19439ed046494994927a0b342577d6a962678a0b3c5689f5da56d5408cf08b205a6d5a388b27cb14a43f947b4aaf415b8b517e6d27ea3a055d21695d25da2fc81a2c5b93ee3256ab286bb64cc44ad322fd622855710a7f484526529c8d342e62992c42fe17415b82ed664794934d37432724e549948beca5394ccad9e2fc56d07030815b88b25b2b4fb8c8f92795aac504e22450a9caed9226c2d557a4c2c558c159cadda27cb334d5b16627dc68b2064e646ab14752652162b316e6995eab9ccad7b59)))
(br 87
(k 8 13 0xa9969244b5adc6c5a464a44b58d894b24a9ac5974328650cb4aae48d4d7650d3658d5659cac3cad2ab96acd0cb2cc5996ed25a8b34889b2cc4849164b2e862ce461d2689936910659a44b595c9c22d7e46d3650c484c6679db536582fe86d52871b05b3b8c55f91f535d890a6cb723f3549d573b2520915da06d525681966bd265a22aa91a774326294cac9b13e5eaac7692b5eacccb6084992ba9a46a1aec3ba7c9094398a45621273b97f2b0bda1c7d032ac4c50334448912acda4819a355a1b2d9345)
(br 77
(k 8 13 0x274ad4d52915a991aaa126a1475dd25396a85bad4ad276524cb4424c3ba7c99768812656e1ddaac12362ccbf56e0618d03284b9a82cb15a7696e72a4e8639c7728573156d3143431423bace56b11c64a5d21a659a8731485295882dd0a3bd245ba84cb60898a42d50d338e93350b7a49124cd04a1ca5a32712b7396e252b167b344ca6a46c8d9494e4996acc56218aa115698ac6424e4769ab735545b9ab41608b72629ca92d52933527298a56b1265a33b)
(k 8 12 0x8338c9f08fa18d195aec719de47aac3252a2c51e07739ac51655b2c60850aacc13466aa0855a04a1344c1949414e4ac895b3cb7a4a724ad33310b1ace5729588a1a3e9327a24d3d5257e959492de3eab64b342accf9a841abec1769496a8cf3444d556c14c93542c71a7c27c935da84958fe9aaad9222cbb26a6288fa1b2c26adac2d7e4d54365a4c67acd621065f9de1934995aec2f4c95db8c3b97e284992c51e08d39ac516cb04ccc5822c4a1908cb12f71cf52b64aaca09ce14926583414857a4c52150562b393885aaccf262b1085afc8f55b259a91))))
(br 144
(br 114
(br 172
(k 7 13 0x284a52bc4db9c3153e57976b11352353e28596235262be8d5daf4498b128536cf0c2af3875f55fa29615b69a584bfaa8bb778b926dc7431795e9a22048f2ad42127132ecab38d622c4bd5cc942ed8a9a8ab15e4daed622ad4b31)
(k 8 14 0x5d94a24d5e2ec8b24d3ec91164d976b103148da9a5d9627ccb458bf2bc3fa7d262c576bd16147a522eea6cf1354feaa32cafa695b928c914255af4a59e8bb17a52b2e87271c65591f18a57d0d7259e8e1d262d3543b0838d733d50eae38c9eaaca6a82b9ad92d055ae59252cf6a73b25aaa92d28eadabe96aab71648af2ac5ca945d9562ace72dd7226cab9cac69a16f6927a62962c99acc4a68c15357a1f487156910bb4994365956af2c250e9aa56485e9631317665956af26c5099258a96720af2967250e9ac915ec1157aaa868fac65215685ac44f8a12957685956c915685adc2848b245c655af57345))
(br 116
(k 8 12 0x50d3f5344fec28f286af955abca4598b7459294dae49cb2e197414fd39b9939b085ba2d5b531224a96a56867a3cab9a848ce49f2b54716e54d0233d1e559734d11e55cd54a32c9313548aad9331286a48a4a876d296aa26ca529a811668fb088b252a0a6d721414a596535414a56669d5434e8698d76a72726a2acb9a695a534a54d53e14acb23eb8a4c7796e9aaad925248f2bb532e492aae7211f6146cb3ab67797eab2e68f3b)
(br 147
(k 6 10 0x2ec5894254a6c136c1284c9be98334d23afd14a6a7a59d59a1a932917698d4c4ce7a2b4ef2fc9b98a4aab)
(br 162
(k 7 13 0x234c1284b116e50962c92ec5098258a7c4fa1c5093e5d9f4ac992156c998a445e89f1224fdc4bb51d4223f3958a9444861468b723547428ef23522077659568d6c97d57c9dc8d8228e8d314b750865d7d2d48d62af112225622ae9ddf5829b)
(k 8 15 0x1aa9497f24593572c26ad6cae95994867dc58db0d0c245aa949712ed825856232cabaed934d2ee858ad588c92a53e56454a8761479ab3f2ba2c4c950e9a2b5712ec57922c99e852cf4589534d9fd4c4f8b15d850aecfa23d0e3045dac4a157856ac42ff434fd3d3552556976a3a854a23652539b4a5abb27cad0f2a4a72c1285361e53956423cf2aca8456ada928f253672acac42bcab9ab25233112621d5a21c7d5d8ab1973951cad0bf549234b56250aed5e2b4bea46bb1735894256cc46592655abd22162ad15958952bb1965fd1ca1ce54a1aa8da5abb11a912b44895a5db042068e5da845d92256aa5373b)))))
(br 146
(br 114
(k 7 11 0x29b3b1565cd64548508b3592a5822769b2bdd21a2b12f573412826785cd056e2dcea1e4b956424d368d976b733d63311414694555c71976b733d6249ca2956af2e57b3905ea7d0e3e8b12dcab66846962cd4c5361625bd5d1f2f572226a1a56bb26cab32d5f29)
(k 8 14 0x276b92c62ae56a3d641e6d2a4ab227d6351db227ea4da4d94b545588ab17e4de64a2994a1d5c40ab26ca8a915ccc44c53624531122569134557945938a2abd270591e6e2a4cc5622bca56c89b2ac2be86bb12b50e8aacacd73392ae32c871f68a55d314d85ba8745578a56c957548a1accab2569b5cca49889db0531a6a825c541245315296327313256b1a8e9ccec2453731b78b32269b42c42ede9d478d313dad869b1255e87590572795acc858a52c4bd2dd668b10255c914695d4e54a58a6d72294b78bf1972fe9696a732b5cd649c8a59585f93775524afbe8a3aab5952539c5cec4d97f315589b2cd632d2a38ea524b1aab6948cec5f84e562914dcc636575552973909f4dd5cab8cf13eb766d8c58d473655da5869ae673594c652e9))
(br 148
(br 118
(k 8 14 0x1530bbc08a1579363e8b55c8a152d2c4da963069aaaccc4d969aa8d9528aab049ed856b5712d36572408d916ab950943177792af5510e4dcf455936524a15dae4a1a3e48d439eabd834514a5cac22ec871f49b28aaf1565dae582515552d4a52aaa2abc95ae5435927aaaa86a48a1b050226cef50ccb50c9c514a56c89b2ba576d2d510e5c8ad57899d7d694dd145686aa847d2b68a4ced3556097152441294d51373528ab4d553a2ec4dacc9592b4cd369f2056b31)
(k 8 13 0xaad04a6afeb3b22aa8b3a1955a4a3f630d99c860abb7b2aa306f67f3645e96eb5a59412caaed2c4096260d342f4feb898355998a0a735d5344d8c156a562e4a5b0d56af1314339d0b32542267556092b42c9b34c34d4395acd721b24e9ca5aac46ca049ca84a6aaac189d64aea9a4d54d2975db0953b685ae1c7f306aa9e955a19552d693272aa2d4a55573232dca09babd353dc085a9cb415f47396e64d7c65a92abd56bb31))
(k 7 10 0xc08fa5ca776112b5895551c5ccad422c495a85b3590b93668a2864f492773916a26caf4e8872bd92295b227cbb12a7d13e93a1caca72a524eaf1764fa6d6217e3653e81a2c5aaaca296abb0b56296eb32e22d6ba4ce9240a6d7331)))))))))
(br 133
(br 132
(br 104
(br 82
(k 7 10 0x324ad146cb34c5ea4cb2a9a409aa116b925693a5b5335457751162fccb262772868f518bd4995c568a75c8814a57a51c4ea457f5f094b24cb568631ab4d4a57e13db2a9b5b40c4b6caa6a527f4bd724b439a6c9792aa30fe4aa2d6e83)
(br 148
(k 7 11 0x1432c73d13b95a624bd57a78c92d2a8af68715276a794da189f3255d5366258e7a48d695753d95d942b6869da6295b542d367354cf2f6565a45ea8d7629e9ea9b7d1599da875f48d4b568cf0b9b3a9ab710e5caf53f252861e89ecac95aa743c38a9d0cfe52d3150ee355)
(k 8 14 0x56cb415b3b51ece4ed47478a7ab73b51eaa60c526cf4d2af7162c5f96f6fa1c945192d526feb88a314683b199b24aa6d8ca6a4b71489494ec3aae4b756851a3c4eafc51a6e8e2a24eafc5fd6c90d3eab311699d8a72b6a214f73a48c5a8f6750e4a2774940caba16ba28f671473110f439693b40c5c93b5fa16ab2b292aa82b676a3d9d552df432868f928b7143c6aba4ea26d529ecfa6a3450d465394224a59d4395a8c95a9daa087959434893ea313e8b5c84fcb4ef4f52b19743a9896a86a3c94ef4f51ebd28e11f47baa5e2bf53a19532765694e4fae6a24843e8e731ae8276b91fd57429614a9ab651434ece613a855cdc5599688aa5b2b2be2778b57ec2bacc6aa4b5314ac8f1229d15a3a831abe9da8c9d42ae67ac9)))
(br 94
(br 85
(k 8 13 0x475292469791d4b5df492ba908a39274f4795b5393b49d96474ad35c915f8b72954b2c73b08d499474777c94a3a829f843a065a24c5db5c9fb2ca797c64a3b2e948b4d8e7e224a93042c992811decba7e5da44cba525fe7e1cdde12e4a93e735397f8b3e840897604bba3b4ca0d8d2328a51692b0aaf536b851e4aa290451aa65716e9194152a8f1d24651945a9d25d214ebb2473f2942b8db2950cac9594e5f8a72fc488c96597e6bbc91d4952f1965fcadd2244d31cd5314fa3a4dae28e93a7f2110ec10ce5497e914792529ccb17647a52d71854b6d23fcad433d)
(br 73
(k 7 16 0x85254475463bd9491a5b1527696c9490a82474358ee659ae53c84a09432d09e5bc94a1c8ce624277e1c4f2dd0345242a0829e8689a7f2127aa49432d2872339921287234b503530c19e97334cbf908812865a44c8cd0e4628ea293e4a8f14b5844fd5d4d899714844b945af97eefa1850d14a59e860d764b2912224626d5)
(br 69
(k 8 16 0x1d48529495a27151432505fcad219ea2aa6971928d325c7713ed72461b52139a9c24ba7319154cafc9fc4ec214a9fa9cbf27f13cc827dae3bcad1309931afedeb91ae9589f2dc978985f29cd74085f1dc4fb5c95ad2ab8daa739d4c448c2226a246513a084d14e634fca51532dc8d9589923491b8c4d7215abf1771308795a9c95a4ad7408b727c7716e1ad3e5dc4c4f976d725681891a94e7ab92b9fa9ce7451ae538892a49928681146919584ca0451a4626d50ba76a465288e3d919648a53246249d2514e34d3f2127a89a87412892544d5d29c2ba8f434093d50c4fc4ca3c954224f134644094b2548a3ca289f2ecd7a98bbae8b4d9cd728b4305d2b499a294aa195881256a19296150452a867b29)
(br 93
(k 7 13 0x484910faa1942a32e650eba56869caed2285465ccef2b52244ca0a8f2b52443d0d0353091a9e5689b546491213e56b044a91ac915a52a2456a44b2a824891246a84e610e46a42a71d23ea86a50aaa10fa96a86a3408a728dab4514227c46a86d2908a72949f10246a868a51ca489a8620547698a121ccfb99439188ea445694e50d16968f)
(br 81
(k 8 16 0x12551473355295c477c74ad28a898859eb24649d423cfa5289f474c9399714a49721c91a3a9915ae92a49ea86c930d445152923db24b4a2d0ca1a9592324751292b6568e8a1a15929727c8713e10a3d725c4d523d2954c841acfe318ee4ad1d4b8a1cad324751e25c591d42c8eb1d3e82d92d4ba472b06b959de65c74ad3982ca52a1cad4a2872b474a191e74ab50e8112d50c414850a3a48f50d02214950b28e93e479449598a47cb4b0a534339896952c550c8f43854c99476ce62cac94d0d4b4103dcad3d39843895494e72b2c894cad473a95aa10971dcbf9592b475de49d214962628a6b284a98cb3be8b432a64768a7d3985f9526b164474ee7d10f434091947527495234791d169b6aa7450795f91f25125a2c4daa91)
(k 7 14 0x29256a64a507d0d6a121e56b727a9297e1cc6312c6a9475c941949ac31afc5494277958b3a9f2b89a5c95913142329de8a4ae529f13e27e428c947226a59e84f8bb4748ca592a3c1cd0350d4e5f89696753e569714e43a06a61cc64902a10489cc8195a3aa5042a94e65a47754d02a716940afe8a0b616334ed2a0caca1d4e8a296424acfe972fe5229449522a927a44a851ecb))))))
(br 84
(br 72
(k 7 13 0x8d10a324cf19285aaa4a52a046791d3bd2164a3c409924685dcf4a6a3b651de409314ad3d6491b55429414754d0c99ed94ca32464c752a4c465cad4a4745f996a592aac8e955a4a2619351314a4d3662315030a5629767724e4ad5)
(br 81
(k 6 12 0x4c48eadc9f1a66aaaca1a7a928c998a067793d44c94d0ca0cc67e11241a147732e56a5153408ef4accb5591e949f44c5aa20d6e5d8d523d8a87172479134ac41a57316aa529b)
(k 8 16 0xa554c52941b78e733ea68f2ba4fd4996aaa4fc56a875d5545b9834d8995d53555988a196e60de4c55464ad529a4ad3d8e8a5a0ae42e492c9ccf2355324ea229b5130850cad4f465da3b48d2951214a64994e72a74f9eaac6aaaa4b4cb52ca48e93d969293548326ccb2aaab958932aaab7791d3569225555314d59f86ad24830b7a4a7e9324a7797e6b844a150328656ab23acbbd867a3cb914e419264db54aaca49e88d4a9aa4f6aa92aae426d24a7789b196ab958cb256ab9f8d52dc4dae4c532e92354266c27127ea48b7324cbb0a04928b5cac4a9ab3f8e8d594b0421652a1252255558ed04da19e33ec2316a68f2e48995192b5450eab291366b8d3a7aae435714e4f8bf2dd1633d36658cb49847692bf32c3250649bbc928c6aa9579492d52cad567f)))
(br 79
(k 8 13 0xc11462d9294192f4ba96b725250a5a9d8ad4988313d94d0d472528eced16c918264976ab1ae51eb6a1c0c25b5749cabd4c64cee262adae24d134d92f4ed4e39c5ca52b7171288c614aad4f6524f676c9a1c8449881aa6a7ad8b0a9b2d16f650c92dec2a6cec24e460a551926c996d5e2630460976e719aa51064a53653adc62d1358d064794ec9a1cfc364831b28b26d7226d8221d7620496942b9274529448e94b3b0b9518834588344d369910a34e7650ca56e1729906b37850c4d2741913918ad2952e8b2762e49dab4e64894aa32761dcde91aed9222c9b0b941936a51464dab4bb6784ed2d8e955a08a194ae4505d24a6624fd2950b04a993d5bd2f14f3f398d92ab03286c620ca7938ef29e76c913f53aed572b)
(br 74
(k 8 13 0x558bf91cc48ecf455c645296e8a9658ca5e45519968a7cee3aef0634ec656496e528c9295454085d9ce176751773b649cc569826496e81a983aa76c92951e2629ea94a10939eb25561b4852aaa6a44c1123136ac845f932648d328d6e26465204b7a285d94632902c917656a94b7a99710df3b2dd3a3344e8a7b5c7d648d75f98c5f8a11f5933f17ea0a3a53d2708a476c656d84b4a7b5764d544ed2d64942bb2a617f454b53db2899a08976487d8ea955625b712ac55cec2148ed25764ec41a06ab5fa4438902488bf2dea28908b5f99299305ab2b)
(br 69
(br 149
(k 8 13 0x2e42fcd75ca645da944293a568992b44eafd2e264812a66f17e912954612da713a948fc7b538a529ca15db2410e915395a20c9b25c4290ea75c88d2642649d1f98c4ca526f1ed7e224915db544b94a2849d1229b5db3c35e9fae4a526546264d21a69224e2049ab92245caa6a2a665a1464a487a2a32b91468914626e8aaba650a25255d134c9cc2e55341d3c55e2625c6f399473b0e64093a94a6db2b720651839d3d2741881d3d275f94f49c7d24f3119aa1538abb4c365726499aabd4daeab)
(k 7 12 0xbb2dca519ea1176246628c867d15292ae7ac925a1bcee4299e4ed2d11a855b88d558814a54152894a7b2d2629ececa164ae423d4623536539422774552b1453847a8ca726d72558c956849b54c92ad7f0309d5f98a5d8258f62b526a709350e8a48aed92146b9173450939d955a1a97290a3408e298a756e21d5b51d4b0bf49ced56ef))
(br 119
(k 8 14 0x9d942bb1369908d5d8812757ea517e9307b29c9d0de3da85762eca749b244e902264288ea4c9cc40a0d362e4732746d20546192731328117e9d49adc9089795a52969536b96e4f53148446d344091b41264a9ca5822849d2929db057610763282a4d3cb193747155bf963b092da6cfc92a5a94d2cb19273b5f8a9d5d2f5053f35caaae6a9ceca9a3aa0d8c5050aa2c644aec6a9cc43d9693f92eb9969418b4cad1db1926a9d3caba5a9d92149cf592ab)
(br 64
(k 8 14 0x9b12b4c5929129c95922a509729d0606b20e56d52628cb254621d36b90c953b047399e4754a4adaa24d92ad1924d91e6595f52d3f26d4f4ed7e28c3994626f2e371313e9d26316155e8a4c6cb3f1065fa945d48733e9ea3aaf5595aac51525558ed2acb74d9454954e28c46a9cab64844c43cadaa20d6e4749da53454b592a325a20cbb739925ba9c2ab2b8ea820ea8564a52ab2a24b4eaa6855d56828ea529b5c864a3ac2a144a5566796e324ca3b52942d146494d47522d515664a535511b25569290ab4116e5c8895d8b92ad144a6aa4a68a96a1525509452c3671f4a115694d545b8b7aa922123455d95556c4c355765bd0c5da9a6ac946a891a6cc54b21)
(k 7 13 0x284439322348e922995fa8c73992a70a324d926aab42c2abafe2854f3f32e53d565627ecb2aa4c67ea719a9b23e9e19b3f52d3b5faac20c974c9362c6a5a7e9dafc17f3fb1a7625d372b1964193647d3d56192bf07d5f99647aad4624493234e72ac4fe56a1b254e54448b0a59262324e35d08f6297e325415cc854a631465385290e5391ea326d72126a7126a312651a957e3b4a5256d53255a77)))))))))
(br 140
(br 92
(br 93
(k 6 10 0xe2c92c45050246aae2ac9d64a14b496a56642a28b1324ee3250b491561cd1364925515632d17e18b5918b4527ea3cc65616951531b19473f51e9e485514c4b7aaea8a7f4f51686e7)
(br 81
(k 8 17 0x2dcab1024b496a056e58b44d331499a7a2462a40ea24564229c8698b2b96b2425f6b22a23c7d92a04ed15192a5e99d1d7a23c87265ce1339fb9462cac45d1d6e1f48f55848c95153156245447d449ec85934f0813e91e2cf2b29c8f6498a0bd99d95251925eb95224fc92a52a0ccdb22ac95af45ed9d0d23c7d315525a93f27f331634796c742de7e2f4c95354117b3f2669f91ece12d2f6e290a7c8b17a395212f4e6b7d9c6c97b3fa18a7ccc5ecfcfa3652d6283190ebd1235ea7cb1242c947c4c34ce717e69add024c899dac8148c5fd1c4087d3154391a8f8723a7293eb7099505236d5e8488c27d23d433156227ea3cac4cd474ac99a9c72a425ec4cd76725653b1499c3455a528f12b48d32af8b75e85ed44b194d0d934515627cab2c5b22a2992c4ab8194573868a6462ac44ad0a4eb265b31)
(br 69
(k 8 15 0x564589574719e12c9b21d6255a04515576b8aba7a4251e5a9f8633453f98b240dab8d9d57958ab819cc96a3653e7e958d146c909a3474aee633cab81a0c40c9099285ac8bf5ad4717a6cadccf2c4c9a78b11932d36485988bd252c935c55e52a696f55ecaaccace5a2d0c2f87d3144fa3d313985154ec514f3143c8c5e8835b8a3b5ca723d563153158b4c478b14b9362c418a399ac8f9192ebd4f8d9214bd13fa18fa9895c6c8994289f5e9cd6f13)
(br 105
(k 6 8 0x40a5c86aaea4a5ab71524c92128a914baf455d4910f2d53896af492c0d2eb120648447c0d022457a24552ab)
(br 85
(k 8 14 0x95a928539c9fa56d925e95af44394b4bdae434e54852bb98ac8fa86952850a2ca5319f93195b9c9fa56d9b1a0c2836707d92d5e5665c63978e52049f418c2adeac8853ecad2f2925ecfec6732825067e3431d25698d050259d3121ab3a7a96a633f52eb221a98d8c5065629e7e730a8a649798d3d9253e8f0310607649507675fa0e2fc2a67f2bb1885283453945e8bd4a54156553494844968e1beaf2b6b8912a46cb5c4c4c62f6527f25c9f8ae67903a391d564ed3241e2cf476ba3e9e14e5f9ac9fa530d23c8193e54cc5362b2a0aae9f93627d072b141358fa9894f4ae1aa713ed713f0739ccc7797e2fd590d242aa5ae2f44ca14fa1deadd8c18cef42b5c5ea368747a6323)
(k 7 13 0x42a644391aa70c14ca829f12e47b3c4e839a644c98d4e2652e5453ec90ac9225d25a812fd3220440a9d1a2571d23448a6456687294f89f2fdda50d31103a192d98a9ca298a4792d98a7d624c436c340e6853a906d10ea569068123a266854c93394b94234e63ca7d6e2a49108339a7e97949a5a669f12910d06a189999cac54c759e9b))))))
(br 152
(br 77
(k 8 15 0x29cbf13265ab4bb25a3aabe43a9a314994744858b614793526a9126aad26abb8d8308ee51d344cf2a3b94741a28e79489aafca332d7310ea6947034b53ab108f275624993e4cbb428a997382b652d122c94a7db2254812529f4984eac486a665ab72b6a58bb3652d32e864aee64fc8b4ad4699b3c5fdb236506364e61072b486e6205213bc5fa54a949858d3c51e9e53d2b9fb2c27c834cb04b7a9e4767ea5afe06595455fc9f93258a837546e66ab)
(k 8 17 0x4eaec6499e5bab46292ab1146b199224d3e5d9f45d88b17c7723d5a4fa1c25255aa4409524ab0494ad4fa0e7609b33f2ca4a90d5ad452d52d0f1d0c155a520eaab8e8a2b9ccf2069699653e5627c9553aad3227496a5485454bd855a549d2b5b3355159246caed1465a7427c8b53aad62cd027d16ad27aa712645aa59211ecb22a4868a932ed621064797ed932c90a4ca5a672d55b5c1525ddc46c92165d7c2750d29d4654a659257c872649309353976a92b45495a5da8c5da7dce126b09358db24a8c744595299132594952d63aa688eb666a2a31d53475595352d43f7f0bf4c9843a9354c9da254b58eda4819973d0995f8bf23d925da8d5617eab13262a2ca32e6930ee5691e40e421d52a4d552cb23647956654775a4a3a2b9c9a92aa2b656223ce715ad91354a9a254b2d9e91))
(br 102
(br 85
(k 8 14 0xa0b646ca44c118254ca413ec1428e220c539364f488a927a549b291348d915ac1244eb1d25629f354fc4acadb229f2b0e6a7a9e0635c4aa9d265465ac927eada0e6597e4fd4b56ccb2fc65caec646c41cfd5b20625e7ecb41c4a90d53895419972b39881afc8691b8192aa741ccba78ad2530d4d52b6b93f4ac8539d2d0de9ac0c8192a54a4d36990c2264a9a08e22a4bf4889b1f436c0c3e90ea927d828d0b226cfa5487d4f916b1)
(k 8 13 0x1322357e2648da4d82a711aa910e4f89d4cab44ca5a25299099aba1446b6410a734ccb536234d12a439a645151ad9132851332d458d15042766a7547444cae26d133bc8b3993a990e6a2a364ea3526b716e5a89b56b3c1d54e2dca7153411c48dd4491458992b4a927c4894f8d8ca27c952dcad39a9d26c922a5a89aa7ce613e77e155d0934f92b459ce8a40c43b2c9322c65136689ce362b49b13e4db5c3448b4d8e3431264d891459f53ab1))
(br 142
(br 72
(k 8 14 0x394b4b0499d446497a2d66a146bd99c346095a0e6afa9ca32659228c56a045195a735e99e53462a1c62af47793e4a9946292a7358d14998bd32428d7a4fac68a28ea5cd45fc8ede4ce1a8f1678390d539de4fd2352d7e32c6590653caca89765ebbca5a56bf2462fe7ea587f27ebf9588ec63643312495d9cb0aae95a7b511826c9d43e91f2513d9f8bf29e662fe960f27e2fe969588e9e2de338c9ac8833ecac4194f231964194f33398bd2ec47a1ac1438369024fb04235025492abf33d36ab)
(br 77
(k 6 10 0xc52fcbb11eed14d60a5a20473a2a522a49f47ac46297e21c49a6582b708f4a552cf27e5b8a95f99e4344493551d3224d1ae51261b4734195a810ce41aa495a7d82ab)
(k 8 15 0x13548d1e252c1a892913345a08479a645a7c992b4e224c9716a992b449a9d02bd1165489322d3e4b54ec91514a545408bb47ac4a594b419262d5353952b27e665454b55e46ab0b718aa32b4b1a28a32b4b14782f68aad0936093276992a72c491aadae73132549b23656a10b451332d1ca968c238aa6c225c9f2d42f502a914e10a892555654b24428f254a66a212624d92252935ea9c86a52b717e11b2bb19334d53f4ae9e20d0729ce6ab608a697ab0a04a296b2913e2d576459468f135608935aa5aab589f49f885a2851a042dd02206a2a0ad4ad315b216a5bca45daac2ecb5388c28f1774a4a75e98a5ba05521c481314ad252b50e240add320a72b57618d034fd26bd20e20f3f5388f51c9acfe9e32c8329e56ab0a744e7eb76081847728d0239d15291ae304faab1459aa5296a3d6287)))
(br 107
(br 85
(k 7 13 0x8690213ca798d52204a995b2c4b91618c8f4282466649a3c896c83512369235622cf3311f230692669147969389121a4fb6306322d1e448fb4f54af452e6a8aaa296a8a21a6d3568122c4852d9aaa4c22156513a54a4296cd6fe504915467ac91265888524c49d3c96d6552bb01aa7a9323449a457a2569d2f430ad3214088d4f44cc83a4a4295c94a7a925ea5b3554916bf)
(k 8 14 0x4953554aecbf27c54a3429d8a5fa645494f5b44cd154e4789f135b090258d4f86a52a92525468a99698a7a26872b491a9d76167546caa5d144d4aa48aa41f6524d56386a8a9f099a2945c3945486daa7498a71298990334c93a7aa49945af45391e2a446a9d062b4b38ada8a7c12f675f66a42aa486a8a2052e54922a74984baa44bab45495a9f25696926a745b2444e6a53d1392a2a4d4913e9210ef15ac8969de9094f54a6cbb8d87d3bc5666aa927e524d5334a52d2e637b2c54a4a8aa4c77aed1e134969e48f3bcac9599aaa49f4e85d99427a3c730d4612deafa9e0dba1236a5e1c4f277822451b1cc8fca9dc7793e34c932ed7b6917a77a368ab1))
(k 8 14 0x9aacac09f42c735396864954d3ea445b9635913e51877589435694b50d0e0d14fa8c64a2c5194b4faecfa2c4cf2564593eb74dca456d4d2fa92916b3d3d4b9a9595354b968bd5352359c8b1229fa1860ab4acac49b2da2ecd2aca1c2c5766493e7d0cb1b33f4566a197354966691b08ad2c49b1ca7793e871924f9f6528f282a1aae9f8b1306662973519258cb6de4fca18d9b3cd4e5b08b72c45ba1ca59f45899e5ba6e529d0bb678a32b4b5364c113e27cb59595a991b23952b4ca457a304b195ad90a322c9b95a656e26a9112d53d3f55cfab38651cd8b2b28647ab42458f5e92bb992bab92b96aed6222c5ba4c58aec569762f92b4853fa896ea3116275767d0bf2ed4658a459345))))))
(br 142
(br 152
(br 166
(k 7 13 0x1a11a462dc4812bea7e24356a262d6462d252919ae913e546ca486762be9da8f211df532b2a3cae5aa4ae432c65d64b908bbdadf49908629e4a4ad4aca92a99692125481996a9a88a966ac4958ef1dc5c98a8b1569f9095348494cad522dd2317359b891b4852da48a39265bdcd5f16f4b86b645655658903485021fc6a98b215493d54d2a252a9ac53ec1)
(br 146
(k 7 10 0x304d93bc91a9ea90b110eab33e9e2cf3b53ec70328e0b92a5574f81854d3d4777ccc2d2acb661a136ab33c2a556bf35c2a562304a95599f67818bf3b4b13042a54e6b97f69a4d2c56903525725890327d8214aab33cd51b265a0613cb7a4ac55351)
(br 176
(k 8 15 0x56c849ab344295a48b1a294919e89d99e912158a1e4d8ac6498a3102a75f8ef2e673997215da46a22044c9b4799692b434a8cd59ac927a3153db4a5a1f477a4477ddca7a893b2764ee9e4351b12eac4ed4f4890e3e8fc5b8c9a897339e7a62ddc2edaa5ba9e42265d214a6ad4652a925a4f92d548a91533b102b89532d77833676815c4a9818a3a9ee71476a94a62cee42b90bf51d4f1e454d7655946c91aa5298ab99092114fa8a42775499a19a13529522c91e4a990ced2651c3168f15544a926acd81890a549aa42a930247c0d964ed51282b7cad0396ac44ed3e4a89db55153146a98aa90cba9a549da7e42132952a2a927e6a39c5c9354c952ab13254ab2b12764cb26065961ac1)
(br 186
(br 134
(k 6 11 0x16933d5f17d9fa66afd4462d364cd63b9d1ccaae267b0e40cd939c999a7955c4cfb4abe57ee74f192325ce09b58d56bf53db2566e74b)
(k 8 14 0xc11836918232d63590cb4ed627490a60aa453d524593e77b643992bb18bf3bd2b5ce766b89f90a60aa535a7b2459d77aa82fed25199f3fac8efa38d93252b4849089b9593b9faa4efa7e2c779714d461ca95153caae9d9529771bf99e2fd46146bf35cef20690d3d1f6f13b959de59ca8cac59e073f3bf5a566422accf2b46510234a147490aa5548a7b6569566e259c5c4cf9fd64bb971b3d54909de2accf2dca554d3c2acb72955347c59592fccf2c45fe7eaaabea3a972d29e53e562fd4f9fa42e71592967e57e8e2a69ed9cc851c0c328e733cb74294aa91599fa977128ea7c86deb9064d9e962c4c9a795f54499ac74f779512d2afae74f90a6b1b29e9a94f9f88b958934aee62a2bcae4c919295a2c4856260a542c69ea8a6a53e7e95aa499ac6ef9d877d1d4b19254cfe5ad5))
(br 141
(k 7 13 0x15132ee7535554b055d4d4b6b84eee75352d7f6f2aa998bf32c5f8a72acb7d3dcea626cd70a9b4a9e9767049ced632669b5f891afd675cd4e4850d65d7c21d625dc60a1d56678b533551365de5c42d73ac4aeeb88e91aa5ae76a76957c57d925bd5642304d986864b4a16e95354da2acd520493294b75ada4254b5295793153db4aab210932789eb25065bd45534f)
(k 8 18 0x4845c8a355a533f52c5b9521b266a659221d8251d2353c60d2c649830db788f29c9f34c4b5324b6e2afa8c5899e52885bea1a21c995c4cfb7a2c5c6b25de5a549592fca9be9474cf160c1a4a657133ede9b5c8524955888b25aa332c96bb4b72c74e324b72c72a9932a4c8ef5ba1c4f87323cb95885ca64875bdc428ccb648a93bd635f196cfa98a93042a50d49dcc4ad164ad626492b4fd532d32aaf8c1b88b1304a94c99f496a94f35c65a1c9b48ca7cad631b229ed329f63b48cd29ed9aa953a0cfc1b36326d7e3669e525af4b14f26e0649860aa596434a927db3331032ab49256e75c959265b22c639a9e9136453cd7bbaa4cd64871354992b56227ca960d445f95a2b4e62b5ae2b50e2e5372d55817d54d8e9ea9d44a08b29ab63b4cfc27d71156a9b28a965ccc4fd2e537f))))))
(br 148
(br 88
(k 7 13 0x28b5340926bd146a7cfcb093354eaa20497549164ed3e2a6810fa4393e1f642935e87726d6153dcb13226b693bb0856a9b452f53b55e9e51499af5574eeaaef1165e9524f8e57495377d245499a53cbd09b49d5dca28b3b52e932517a2c93317b456b88a96a813e8b19a651ceccb526fa2f4593a4a2a66d7a0851956d9524cb03ee3d02bd226b1a6669d5eab2b)
(br 96
(k 7 12 0x1334dadc9294f24d539e96950656ab0b73249355849a9c992aea49b2ab36c342249b4ac83a57211b2d09270d559211270d5b8a72b5928114e49913398b5a4cb743849a5c9912664aacfabd27a44eae44d2b9992b4f4fe4348f1f50a35cb4a966b23daa354bd2de4aa908329e56839a617ad741c5ec4d265d9332dd369f)
(br 84
(k 8 14 0x389132b5244397a559ae4792b21c9b1644d90e8f0939da96d738dc4a594b38b026059a1b4cd11b99a969e9c41aee59d8a54966681b48ef54d075265b610d7a4ac292889236aa164aaa4a890c92b4ab2de676117ab92ae5ad24c241d0d4955510a53c99cadcaaaa4b6129eb0aaa92ae45296aaaa4a890adaaa4b49408b53955f4b477d5495a9e55d073beab3b52d3f38d443d99225c8f35c5ba1c9b6a89b2669e8f664a14439ae4db56aa555491af3d5a877a57331573f4ed3d52c8453d3d4adca52472cf56a3bcbb21d3d2d49eb954a14aab2f469ade4a2f6abadf210a53897f5cd46ab41)
(br 108
(k 7 11 0x17b452d4a6ab2a517b55e9255e8b550ab5c97a5a94a31677aaf67145b4cad49c0a0424d7a4f8a2d564216a4caac215725a932b72f5037113e5564222c64a7c5591649af4e20994dadc4d95595aac929ae3e913a788b2ae56bd40d445c96a52851adcab7785596eb94585f91eab0a55c91ea324d7a26d3f41)
(k 8 14 0x5041265bd56420fb212168abd0ab2f4b77299a14b5e99a72d0521a2a945564210b4533502ad15f556929d96935ccf34eae9689594e89adcaaad281146a55e8e54b45a4615592d5b8e54b57a81051dad7a516af21b88aaa1428d7ae54549da9683a932d102cdb084cd0b5713e72cec5bd252d1ca4fb9c8a88b34cf252c45daca52aaa5a5a30a4a81428ab22dcabda885ed1515336b7a5a226852d57f212fa5299e5baae7397a96da4738aaa14e55ed4682b919aa2a2a12bb4a04b4d84b4d04668bd728aca050a5ad45729928aaab3a6a822d564bae44b93e7d1de8d92ea542845ae4499123cb5ca55690728b2b524a2aaa2e50a56c85022944acfa5a5724f54b52b9441e76a5a932d336c229ee554d072aaa4a9eef0d7be961b483e94a85336ab2ba887292d157215450ab935c5392655b34184729c50a66a9682c9)))))
(br 108
(br 164
(k 8 13 0x4fa2c5694558a4c56a464990639aac315de6b8b733cc5a790d65a1c5e8b716eb5485021444ca06a2609255546093345589f42dc90885a0af4b15193b112d7141428ca92afc92d3caa9af2b559212aa9298b4124b512c516b909fd0ada163254ae062ac8126445a35061565ccac4fcece60b758d15462fcb749a6c2fccb205566785faacb9588935e86497a65aa25508d5f972678935e99285aa895d446097b250cb5599265b292724ac4cecaacae8a628324cba52d26d21a77a566594ba8954abd166a91)
(br 172
(k 7 15 0x1350b8ade54cacef0cf99c85034d8b72c5465052d19eb7cad16b90ef29735928b1a4ea7d54d727ea3e2c5d6aa6bdbe56ab055a9a90a6b9d2e39115741b4222d6f8595877a064a615215c6ab450a98988b2aa55daeab9597f41d6ba7d4c9092764522596a2a5921a385b956b4aab2b49527a29715466b0d)
(br 160
(k 7 11 0xb9277532ce59d722f454d9d6da9c4cc8ae65370a2cec2d1572b789111c5c99a52ba4d71925bb16a72b2d62d7455c8d758d6bb7aa62f5895ad57116b954e2611241d4c5ed148f83d545e9722a57f5aea62aca9957351564dcedde33d274ee0e16baad156f16ba2d4e574f06bd2ece23d5535e9e17b4523c5b97eab778bd2c6a2ae4a2aa36f9582457e4daae6b25)
(br 168
(k 8 15 0x13319eafad226e969394b9fa6a8395352d3f89d9c49d3f8693f89db4a293f5c93f6c493e261a4fe0f552ce2f6e615ab1d9cd75587d116d7a99755343eace6bae4596ce6baac5cd69b388b6bd4f222c699a8f73065b28609168a9a96b69868ab162b9b685e9ccc4c34ab856d5ecab906bec46bab563abaaeab2b1455e9522ab751577f55d27297352aaa5cfe1a8397555d3f4ed35778326ea2aeaf55156a2adf6995d3c4094dcc8ab22c935e8b7163033bc9f04f2dd2655af44196ea99990da58a30ad5597b2b11e55bbe8e10e4dad4912a51b0e2bcdbe6b25)
(k 7 11 0x5297b45081c8a4417a89a2a6a2f4c55154d4d5025353548dc44fa4a52925a693f2e32b2f68a4ae6ab117a4fb04a98abc4d075cc5ceaea9cad4fa2a6a5cc5cdad535b44b441aa77395a0f6753e9a4fc173719fa6aa2c4c9fc1cb396ebdaae9398f3267e9ad3ca285b962a326d722e48b32ea66c4a6aaead55caeab21)))))
(br 160
(br 96
(k 8 12 0xcd10641d4e8728a8d9569b10ab9113a9a8a54d4539a3654d1b13e735e89364b5c5f9362f53b584a9d3e0e2c264b5c4fba67a2c4a9292bd0d7a7c0c9f928abd4d3f89a3c3b6d28a85eda68a336a653d270b33b27acd133359d29b5591519ab0adeab2deacd4c5ea2692a0f45398c944c89a4427d569b478ab92581a7645692ab0dea39da5ba6cbb5cd9c7693b5896ec52e224ebe43854bb4a29da61544a8a2556649575256e1565da257b0d)
(br 100
(k 8 13 0x5ea8c4cadcb0ac48a8778aa348e6ab4288b24caba66ab54b5c9685ec4d3d8a8a7a568125a997282776f4b4c23892b40aac908c24ad02a342ae453d2b11f3d728891573d0ee479844ae5a729c50a2de594349ec6c77a1a95a7aab2768d54a945be56292ab2e5068994944c4ad3b1cd5644d7367358519527121499628854548d973512765e9de2e62745aa93b26477a27911de7329d1e28b612661a910cf16e9929e9eced1614e9927aa7ced261632b4f556cd)
(k 8 13 0x4ad132d289073a291e55d654916ad4b72ac889a1a71ce95559c89a3cd70bd898d45dba8a48a5292815faac1d53b62adccf15651af50a276a4e14b3a932d5bca496a48afe9ab927aa48d74297232e2f926d89c4aa8f64aa14544b75ad361a2567115938ec4479596bdd4aa98a3d92a852aa5cad2a4d36a653d49434bacaede277492d6b9aa74f8daa42ad7a5c8da1ae43af45ea942aede5fae50a2f4b91b45f98a5c8895ea168a06724d0ebd0bd5596eb92f232db53a8bd2dcab2e67aa52ae9da922f526b17292512a6d13d52a4a4add4628939292b8d1565e8bd2dd0e2adb31967b2548d528855c9ab29d3721123126ae4fd4646cfe4ae66e5548bf2e4cf087498939dadcc68c23a8992e48b2a49f9eaad9ae9)))
(br 164
(br 100
(k 8 13 0x12d2a45b93b4f9522a48955c849695281156548bd264a977854aacd5206575117a23d4e54a1a2add23544c92eab95b046aac29695225582b112e47906296bd264479ab3b4984f9532127b51458bd24d2d45496a5c24d169dac240957a8a1490923abaa556d70fa2e9aa4ec8b25c83a8d0a4f55a0612050b454b6c2083cb47d3092b40a144c92142b96a24552d39562b9246515479382facea8c1d4f3be6a2fd4f17a54c1c5f976458b4ae63d2fc8b55bbe7613249a9c5453b779164a97aab27c2fd2aa31aa354559967f19e9da54a74798aa99e820d53be8d5b48abc59f45188b55962e927626516c51d22e50a6ad565691)
(k 8 14 0x2ecb72f44ab1424d7a5545daaa9555b5c5a98a4a9f44f56aaa98a174694aa4465906519269b25a9f94d35496a46b9b1429d023994d55d56d70ad558bd6ad56564eddeb11ca4ba9a3eaaa5158a29eab535576b8a3aaf2b2aea3cb4589565ecfe0e21cb11ae5faacb77785194d69cfe1a17a6ae844b8f2569525f9a67ab920e26c55a46b4969c59f45eb5cc5958d53b4bd1446a9da5ee242a49f2f51e6b9a67ac11ca8aa8a0f2bd2b434ae4aa98a2dcc54aaa6423142f50b4518aa91725698a31b453157b214094f4accb2fc2a57e65aac65b3d222549f13e4a8ef27c9548d14458cf4891a4ab946292a72aa56227ce70932765d4291a4092b4f87d54aac24d36b708f4f92ab111e5599621c7d49af582e9))
(br 144
(br 84
(k 8 13 0x13f26aa3d842d2a3aa2a6d86665367f0d14d9d93f54ece4d453553bbb5660ceec3130d3a395351e6a54e7e15129dae4dccd3f8684acfca9cd627552ae09b2aeaf512af53998d726c305ab4d25a871aa1291a60af68e554d50d2b8982b92ae7e2e7512a74d1725b957a9d86772b0bdb490354cd3aa8bd938ad19e5f157aad9c55e1a899df512de6657d5119d586d2b9d36762df5121b4d1925bd567e0e789d566b4f08726cd6294872c29b6289329c45a5c9b6b853de4591c4a68bd39d57bb8875398361206be8cb40eaab9d4d1e21c6797aa51965ea4467a6e364ed2724c74864ced2747a943bd1e87083658cb324bd49b5c40dab6599e5f9829b55852af451936395c43591e26c8b4294a5a9a5733d)
(br 96
(k 7 12 0x14d09f64ad25cd84a9cd4b393e479aa5ccccb3cfca2a8e9fc1ca2aa654cac993453989b6a8b75c93f06b5c937670d244ad25c897649f4a6ba5572b28e51d3fa893fa6a8b0d08f55842aac9f2f5d213e9135d9216b1b16aabb49733d)
(br 88
(k 7 10 0x4d45cd143266b472a6b3cfc9f90355cb9abf3b77d3c4ed33b09122a74d27761b495324c96a675732eb2116ad28a1227d35e77616489fa672d146bd2c33b5cc4c12e7911281b08812c2aab56a65f55612dab8cb28ec33b33c3eaad92534d52e2a69ccabac8ab156d70a7459464db14acada1b47918a91b09f42049f968ab5ed55732b)
(br 92
(k 8 13 0x7713655a049f28e26cab99852b54bf9ec0c439566790339e8e324cf10256992679dce79f8e72dd4d33cab99845b567b570c94f439a4727a2a8e9f897295a62450728e999ce81971abcac39d031b4915fcf5564ac8a8ea369033c922bf20e95dbc4b915409f546bd1464d8fa54451ea28726eaa67c7319e9bb38ab6b89fa9ca314e9b629454fd4783957147532ae28ea7451464dccc2decf3f89cb43256d35ea254e9aab8629d2815c4c9b0957534699bb54cb75193761898c909b2ec8b34ae264b5464afe7a5d5572af5116952869dcd6ea3d34afd869f3b)
(k 8 13 0x27cb71124892a408238f685245766297e5ba943f90a23cb74592e4f54e21a47a2d3e1e43ea054618422a15560f2a514b331023ccd489ced26bd2ae5cd5f2dcbf9d83690a89204795eab412a40af5465b89d91aa322d5a276932aa4793d4987320c9345849d4d2eab15a27a8555a7c24d164ed2b4ba9dae2f53b049a5e76b713b5da7c4290d5e92aab3e8bd27aab1aa4f6367909328c975e844d157622d5a2253d5598414539d86a2165611867a27aab44a154a2f46113b5f83cd84935ea8cafa76a717a24d3b5da7c95a7a41d3d8a84edde458d73d41d0d49aad22c9)))))
(k 8 16 0x66d35551cb4527aaaa8a32c8acec93c8a44668bd5489aaa455b3515408e732c9348dc46597aab915aa8932de55aa69a24c65926914568ab1162234812a556254b7a7ccb9d9ce28b254f49ecd52624ca29f4a9926875eb0417b69a9969a38badf5230c195da6ae44c9d93b89b94304b72f66693c34998afc4e76ef2c63049116f3992760ebd072e315b994717a60d5e4632ce72f6d32ba29812ea2059b6945466922869df45aa8afb95272774b276669224ad8345a6872ec45ea4ca9093728a554a444f95221d7ac19ed84b08c927ca960855cac2ae56306cea7cfc55cd5ce52c72ccd2613f95aac66c3493a7ea965933256779ca86a4451523711354f53348d8495a9e6496e156a6cad3f4d53e26aab54b04a292665ac6af59)))))))
(br 138
(br 92
(br 160
(k 7 12 0x24f07099868a35ec4c28cab5ecf4a488d2c4bd3885ba34b7a8ab128ebd928ab2dc9eb242269dd0d4655af50b2124e3256555cbd898b749d214be9e2c428e7ac9286aaade76d129eaa8bda18d12f4e55264a2acbd226c942ac2156c92a29f3953329149436c623576a39da5bb04b3881d68d755547cc9039f8a14b5de0c950d3cbf26e1a2dcaa992a3c0c9f3be9214948ad2c925aa4ac4a4adda331)
(br 148
(k 8 14 0xe52dccf324395935f28b235544fd214f9a2728d1484e5af92528c9f06995b4521396d2394d1aacec518d127ce5b4aaa394d134851ced453b8cf32464d7d235550b570b140ab2b58856488b1ae77216463243bac48daad24b08e24294920e266564da0477868c9434559329892f2b458bb7788b2629b4fa845459259d6e669ae396769fa932d12e149bd9b56955d2129e6ba927f15a6b93f454596915fa7a76531fd2f2ca569924fd15464b43b1ac83a932b2dcc948d56bd)
(br 152
(k 8 14 0xa3bbc40cac4db445bab25a68f2d10245a84c796e2be872ae8eacd24a884d94775ac851a872b458b751da33b0a15596e3053eed19e13e688acdd642a4ced5f33d16274a12769f5d8969435f29257c3796f4368a424fa5f3b51881dd51b4bd56c912b4096925b49a383bafcc17689729c9f1034893aaf8852765aa312d8193eab0959b6063b90a50a2d9225a81e6433e064f9de8125aa78ee5f9370d2be96d26b29915151cb79da92509da2933b51d5f0979dabea32ecab6484cc0c5d4ad90cec4fa072d0f257e4248d26b2b1)
(k 8 13 0x25ec9b2d55454f42870327ca7a4693a5ee5648c958d456115691a4a2ae5e24697b2481ac4b4a4e97a4699509032650a5cd6948d2f496ae27e9f24a97c0c58b9677590851de9e9d9625f44fd94d32fab2a2d7a53d132fb3d64b4491923b28ed2aa93a4a91ac6b210b895644c90a6aa84939815a5559588b918d550a442ecab95ac41e5da5153bc491b48d27b2d45924ecc913b5ed95a3492d26b97651742276a2d1cd228b475894564881aaf454eca1aaa2873b9e96b4bc9d99f43a2b24a88a8a8e869e9ae51e4e9d851a14a3c968abdbe8a3c0c9fa8f572474928622e273b27ea2ae61deae55523a49434be061472552451d0ca1aaf139dac49da924eeea276a32ad0a56b26b321))))
(br 77
(k 8 15 0x2fc5fa74ad17e49d314beb29918abe8b5316d33519e13ee724d555b9572909f9485dda66a355411aa55cd45dca642a109dcad2fb889d2ac4ed3a55a8b2549d2fac8a1a2650a93699a88b1428123cafa0e5848f2aed269147505ae4ae774915689909033bc62cd4af9e44fee21b57513ec59aba4478ef6a9034e9575919e4ea3622cef6aa8a55d242fcda3b9164a9de4fa66622fcef19e57c9966b9466a62899468b0996699e9f94ac498a429484beb2b11aa58c844a93e4ccc6e6126b1484589333113f29af855a24589565b8ab2dc9244d242dd3f2926213f315596e99a0b045885d9629a8bb4d642a0da4d22c5414d49ac9c9a9356acee922c541448b125b3511e86d05320aa568fab6d0c4f89f928b69b549266573b227270995b962cd1623f8a12649db48b72c56a2ecad51cc652d1)
(br 102
(k 7 12 0x5153d2e3350ab4093361116499569e92ba29699a8abb02b0d1533591562ac992366a46c286569eaad92264b168d44688c1344ea15660d653226496d656227c9d94296aaca792a5cd4f8693e93169368fe48943a2a2d933106089968adc7293eb1325262644eafc73992ad10239abe83932b14590d22c2853b95a7d572916e5584cadda24c4af9332958858a2c4f58229d32932629eaad9341)
(br 72
(k 8 14 0x13549ac4608ab3554222559525632126a2ae424ae92c916264d0434576558bb0c132642ab1a28b17655d8ce632c64aac68a2c30556630fa6a8abac9cea617f3d91852592ab10246b3c994186a94321242b117e56962e90995f8fad151c9c649321cb3b50d3f589699a84fb24a9a1a3251e6aa842cac244ac64217a2b53264d45a2145435765fb24b117649b044cb4683131566783cab2c176a825645a57368d25aa4349f067d0d2f46d76a12562873b57d7ea30da46d2fb88a1d4c45b551b9d8a1a2ca324ebea727a28c93ba90d40e362548127e5eab64843606afa825392b55b2440cef57d415195ad114e5593ec14c847a5439aa626606ab09f9d9ce50e92bb062da5418193ea32a651a262552127e7628e922764cafccf316068b0bf459de2fe064fa4d6331)
(br 107
(k 7 12 0x4eaac225415245393f295eb049081a51f211264ae43295e849c84a76a822d7b2155a845391e4189f12ea74984a52624d2ead15a9f29d1627cbd4ac9d126971268b55b242634527490ca52e275294f94e23d962549d1214c52a46a1c91a3d76262d32564f9cd2355949504a4c8477cc47793f2926a5a4c9908e527c5ebbe524a68253e63b5242486da16c6d484d28929d26b1)
(k 8 15 0xb52b4b711e53a0e659d2a114e5693e4ae8a27d6a3fb044954e14321839550eee914f3195ac454d0d9aa826a898d3e52d112a2553e3a4d14e8e9262a2a14713b542344991a24ca7c68a4251652a15e8d10bd1544f9027112a8d5183ba8c9f49916c95684191256b243bcda485025e93ea11d29906d0ea835095a1a5314cb456e09fab89527e8abb09f908b63fa4d8227ccb0953d93e47aec6893b7293e5ea8c54c634fcbe17a9f3b91e2f512930935d88f4f96e8b588ad2dc20d6e2ddd2a115a5d8952b4995bb446597649b0454ce64e9024788f224a1da6421164fcec4fd144593f43949a22ee82554ad12abb11e9f98ac50e16a2dcbb90a845db04459292d32112b315d929aa88123c9d485314a53eb109998aa23955153cb19ca4fd0c275767293f3b2a33194b44fb13))))))
(br 148
(br 114
(br 146
(k 7 10 0x24c8b58a1c7d14e4f98254899aa55624d62d708b5b8c12a55622cab58b342dd3a5a89dadda24ec266819dadd8254873aae6d1ceabd7c2ae77331339dd25629b13e0ea9b5b873a76811d55628cab2ed3b2763bd5d4958899a8aa322d7ab9)
(k 8 13 0xabd2d5f2976115758d54a995525d4b16b5368a9dd7e274f14641a4632d4d10699d955da089d997512df57aacac2bf4528a5cd957a555962e3614d545556ae62d4157d559dd0cb09272dcc9172ab608abe055da0cf458a4e1633b49d36504b12caaad44c15cd249aa8aa69334d54db093354d57aa9452af553be9e2c47d2769b276a51769daaaa6a8ab91825c962d7a194d5546b936efa48d72de5f6cf450bd5c9af559598118264d140ad51af686b92766897264a967b2116a608a7adcc1256a7aad9a3256305bd0d4d738b71dc5b992e7aba934f1a2908cda8d65722e499aa5ae0c142d952d32c60d264f0d))
(br 134
(br 107
(k 7 12 0x2953554a4c8b29230526d50a9a5d965d85529cb68fa9f242a5498d94b516bd0bda795107fbf1726f57ece2d46d32666aa2a92f6a64c53e32cbd55e5613f579794f0bdb393f632c2a6d4e4e2f45ccb42fea649b6696ab)
(k 8 15 0x509324eadc4eaecc125650d4bc38d24ac9f3f9827d1069593e30576870d227cfea51579593e5da6c22c9b2ee8654d5f192aad5e8255e9a22cbba58a51b2a8ad239cd941d545f6665ad7d5067e1b369ab8a322cbecccbecfc73d06a32b0ab39d02b594abb14a6ab269e5245ada4959574fd4b4fb652d13e5f68696a9751acae42a5562ac5b95683aa85361cab4bcc15d8732e4a564860c4ca74fc9c658cb5a92b3249f6c92b2ec9f3258221c32d52a513e959769bae8ab0b5b4afb2b1465a982bb13252a7ea3310bf1534f5584db3c458994dadca50a922ea22967ea98a9a0aae562d45b9572b09d5b8b9559d4a5aa89293245ae4c115789a4e5552b4dadc95aad3e4b43a8999aaaa52a2c3a8bf1dd4f9aaaa52a4d92cd))
(br 79
(k 7 14 0x50c55ceca1a5e9dd449dd2c9d8b1a1d5c97981304d9b78832869bb38b5164aadc4aad7549a8945544a12c4a4b044db9d23556af2b10a5a92760af449cabd2eba2d44ed56cda88b72ac98aa2b536493b068b3515f5060e2d4cd106a526e5628c98a6e873f172286bd28757898c92adae29cd79393d1ec42a6a52b267721)
(k 8 13 0xa52744e89da2a4c26d8226ca34eac4999065d94627526b70976c8a521c9b4293aab0a55b8a355860972146b96488556a9b454d45bd432fd735516e2dcf22ecab42a95032112e29c8f5d8a2d4cd914f214995625cbb10e3ea8ca28fa48c97398bb43a4e2614247aeca3939211659592164d145150a90aad7224ca0856a5745196abd56428515649b6457541484e250ad54abd0b76690a16e58d155d4e8a1dbc50965be9ceaad9c36932a4d3c5c8993650a156d95147f66d44a293628745668a14ed4b3f15d4e9ce516465bca2d0eab5795852cacad052a0471a2a157a1ae4dcd45c92b2ecd75e82ad0ab935d934510e2adae4d95724f495cd545b92735d3b3c895af4c942a96428b))))
(br 146
(br 114
(k 8 15 0x33cb7292536a2bd0cd26d57351225c54da297226d272e6923169d5bcb90a140d36448ee3076635cf6a5d16b22e6a2b10c12e2a11335583aa0546b95e855a866a24c514ab9da6c5668b1328a55c9c116a3af4c5b88b7a688b35eb2b958c8411f5909dd0d73491595cd45625266ad112155849b05215886898219e5b956e92a5022dcab46a6e7626c912ceb9a0c609a363938d1156c11568d2c59a27c5447560aac4d94eb724250da2b12465b95651af57341)
(br 116
(br 94
(k 6 9 0x5bd0d1a4479567d266278774f70f4549c3e91e1274116f51a2c4c2ac216faa6d164251493a26a2e25a1a888dad4a8a428517557d6a42d1682a512b1d50a2427527d4650c7528b2b27d16b9)
(br 88
(k 7 11 0xb95142694a47a742968a5ccac6c8b5b4949172204775fdc68aa8a445d946245028d8bb4789155849982bb2dc52922bf4ebbc1334dcec4cd37315596f2ad3a2ec98a924d6a2918daa42baaba4e9d9592b2a5763bc5268b2b48a2c24502398d75584f4787723d3a1224ec0d729f)
(k 8 14 0x17e989314d8812a48b5caac54916b7102509034e9529317640d2b09d60d257223d8a5ba7c4494240c9f4e959548a12a572314930bb4f926e70a9485724ad9aab17655952cf1722e4cdaba969397d1754da2add03410cf47a3617f312629b33557350911965fd55562b29128499a8ea1d44b4aa251db757e8b41868bf13b5faacb77793b4bc9ed1c558b55c891a2d3450d725b98a5a8bb5fc7b4287b54d06422faaaae74d19a36485a290d10da2e452250d646c99ab2a9a9095948899d9543692caa697348eb35115186ade08e3da0d753168b41958b7a1aab13b5599f1b9aa945f9ce6796e13e9b35c9591b9ab355613ec1142a925681a9351156a6c85728d)))
(br 118
(k 8 13 0x2b254c4d2729281ae44ed3627e4e1764f8f369116a291e55d642449f4d94a93a24939af4958879083488d23cd641e5ae4dd244d94a93a254224d7f0939d893a7984a091e1f491408916ac4c5f8611ee76356269b2ae2f62650569157b31ee76a51aa55c9d532128e57e9e9a927a68afab547a28a52445b88f5ed140a14597b4595ae6822e447973131062de27630b7529035cd14af94a6b95558d0d4ad734f146658c1285212f4a927d5727a8845ac6a7a8abf4ec35c87c08faa2c9c5194f1132b5593645ae69216249afcb7304a88a32acaba2e565560630541a4ae6b2d90bb2dcd950848a2c48bbd0327d6213703136ef0f2a4a04568ab4da7d82304912744895a4fc0d7331)
(k 8 15 0x49aecb729a51d43aca948d0a393a26bd504a097a5a462d654aa11ae52d755a6b2284b5a8959544ea091516668f22c931472744d7ad90a5a88892a68256451eb3519399a354ac952a598b4431551a1abe2934f97a9a50ca3a38acd45a25a52d28f51988c51d551534d14694d5154716e22e8f5113e6cd257a5342ee86a3d64a8b4435c9f2ec9e6994f315285db3cab2dc2ecd72fd0a5a952a516e55a3442a26a2af45b97ad119e5b94b31a0ae49a96e2634928489a4daa2dcab4691349d7ac1))))
(br 144
(br 114
(br 92
(k 7 10 0x13b27745146a78632ae8a4f67771161968abaaa8b590c92aca1add0341099b5eb24ecd1a08ab4ed92a50adac913aa855ac2c9a287f0ea8b35c51916c5a6ac48989ec4d3b08fb8a9b45a194d29b454ee5a3e9494f4a6a832b55856d149d85bd0e7b710e24b50b4104fc1d5f5268696d3516bd)
(k 8 14 0xbd2c5036126a536868682959274cd54d566c28f13f196b0a9e56cd50219ebb2b4608a350af41425317d465dac4e615b354b53d47d4c142731f450a257a535623045e9769f28cb16483991eb1ac8bcaa2bd4f446d472054d09256a857a89163591625e89e9cd4f55b254b45116498bb24d822ec8b102935093511240af45d89322c915ea855623c9b2ac8997a60a4d62d705199673a9858a244f946c90e759a28812c45892699aadae4d446835cc558a25034546cab4d864d143267b1b1d281256284c99eaad4b3b14a2951e2b37329aacc4d0d2e76110e529353eab3535d85099258d150d2b353458b9a27454d8aca8495ac4a4a5e52b255727))
(br 134
(br 82
(k 7 14 0x2fcbd13f898891a68a93ad45e94544e82850bb2fe9a9125ea7ab232e2f9274112b3f29aa0cce262f4cb938a898b4d18b5998aa49394798b44b4889d04ed448bb214b5246b2a12aaa897a1e4b51c426aa2448ea85ac8a916ae9256a39766ba16820fe55a8ae72f69ab9161a2989355593c86131552584e951522c9)
(k 8 14 0x17a9f0755d97aa10ea4f83a97aa15b976a32a6afab25569a7d12e518bdaa9762048d2f53e871aaaa93e5da6c2f67e5554d998c9a0a441f5922d2c128450952d54d8a4b543a956c948cc44f85ea8ce627c8d35495aaa3b53ea3af50e3b46a8bf5edf473996a4d3464d65222ec8d142d54dc9c21d524993e17645926a9126a71269f5e849a66bd0a9a4d7ad91aa53d275ea82a95588b24c554955492e54d2745aaca9a664bd26a727d92d72aa24f5524f51be9575269a29b4f44c51dce50cc6e227ea3de44396ec5156a3a064b4c5ab9427529a96aea4ff0b51ac947555495441d4aa2ad0aa2d351a2b2a2b3caca8aab2dc5256e515568da08245025b927a3a2c2052251d1349cea4fa8ca3a9e5554d93a8aab5e8c6913551165095624489519d445946c551592b9))
(br 118
(br 77
(k 6 11 0x44d31122524f21e5825092b4ed1349d52d513e398a340ab2a49b21cc8144d149e93da79693a4d998c6c5493e2449f3693ba48912b49f99a3c49e622049527dd249d1249d52ab)
(br 82
(k 7 11 0x12b0c5aea045dc6c47a36b50cb39871479562ecbf515028518a5a96f50c935da449d91b3cab24ad12b1085245d23551b3c848924ad215122aeb2a112a5b92b5eb645da9ea195312ed52ae5635ca3a3d1b2ae7aa9)
(k 8 13 0x1455e8b195a8c4aa6aa296251aec22c96378a32ed265bab4a2877a98bd47a7c2a4a3958a32a57623d3e7d2a6a289712a40a9d96284a92c5762b45e8691f502a90a9318f6a727d16276a29df491ad28a5ae04bba9cac4a95a5894331142605533d558caa553520454d2a5bd539aa3ca4a622a67aab3545e96250d1526d71462c4a95d8d523d5a2ae8f4f8ad3645ea846292b5daa450e261dc9f988ab95ac5ae27c45ab451b54224a995aae4e870a6d4e56324a11269da9ea99e85358a9a9035312651b5428cbe3c95a8f0a32c59223d12acd162624c9f236792c2b6a7b692da5c4ab9a8589475f2ae8ac95666254c64912acd1456aae4e91)))
(br 166
(k 7 10 0xab28a5c89dae5455b8b95148f678d9097cae76a917e5aa4556a513b24ed924d6e276a51534167a04a2840d4cab515ae5164e304812deb0a3c23d6b458989f51462aaaa2a2cab5caf410247c4ea6558a524e89d55728d)
(k 8 15 0x1511733117313112a8b5c98a4f7d09355842aaad7295164ed3f3d2264f5ae2253d28491528489745ce56e21732b4bf428bf48983512246b9723bc9f2454b3dbed14514a2cf551b8afa13b49ea2c4a154b5d173a2a7a5dd2716a2d54b3b08b2ad735527693a275d1494ac5fcf49ed0dae1122890285142b55295727f535ad3b57e2625683aac64902a35cd16fa2db552ab3d089304a19ed1421cd7a2c4c22e2616e519574f4ee7a286a3a2ae6e2bd0a52e6a6324326a7136b8b92866bdbc2ef429f93f5c9af53a7a4e2777d0b5554a5325af539e84d8c96bced270a54091f13ae85cadc1ed0a5aa94ba98a24e26294b983af4a789389b268b412f26c8aecc58a39ccf226bd276a7a636f479312873b8d8c3a637f51c2048f89d5424d2e5f992d7a98c92ea628c583a86bda28a7a7ad70a93654b3126d5735)))))
(br 150
(k 8 14 0xe6cd073acae444ac25867e14aa324ebeabc4c264ab4e952d75243e8ab2a5ae2ca955159a1465f976790fe99946a92c24ad329d528a50ef7314a6a88b4c947ba852a0ca7a1cac22d3255afc9593e5da6d733104c88a49a7cc92ee262e6b249d131326ad66a210ed50ca6aa64ac9924f943a3a9662d12e2a48d728b6528b35a89312844c6ea628ab3168a4ad6a99065d4c936690e4d9af35acb644e9ae5c92b28aaca4eb9a48b916728657452aa64a0ea18a6ac3452acb0ae657510b949e8b4915293a9227452aacb995d65b23245d936b916f5c9921454c8f24eae44eac45cb6516132b14acac314c95cc0c5c84ecad3f588b96ca7e62ed)
(br 147
(k 8 12 0x64e25355343666aa6d84c0ac29aa9a16b8153427d4248ac3456cd64aca6a32e9a564990b55e9974d689655644d89151866dfc4cd8557351334d8d75589faad974d6cd44608c91365d946b97385cb5c4aafc4897243a3c535329b13243a8db215699344c127ea3a8ac9658b9a9eab28e872655f0a9649aaacd845dc6d2f50cc4438cf9aa9aac97a10a50b544da646a8bf4cae66213f655155517ebea96aacd4b4aab4d14298923590bf55af5b2152ab22c03b7d15541d9c2e9826aa85562f576514e5458d951546912e59349)
(br 149
(k 8 14 0x594b2a94bd2c6a2cd4489834d2c6324bd2968aa6d8444aca0fa66922c0a96d2aaa6a2469a2e29932464da5552ab3511a6bd35b3592a62f6ca2f6e22e699ac9452df6353d599a860d1448d669a564aacd45cd35b24d5a3512a232cbd9f8d7156cdb185ca045d942a517e9916abda293f2d2c0d1467d46b22fca8e846d27e50ea299a78cd5742e5ca5852f4899b45648a8ae49f96ecd6882e542b73245caacbd60d04a294f51ea2544a89a35914aa9326fa60464973455768216e595ce6a8c9344b9caa646c97f5d52f5cb3c998a1b268b7113a565356c9353558216a52dfd2f5caaed2534a6d7533099295721336f51d2f64d1419f4d1ab53566ce21cd7a3d46e731)
(k 8 13 0x584b2a9b5128f411565cd24b0a82296aad9d6da4963304c0b66a22acc92968a5459b35169a286597ad71652f6c6b9d3e8228ab9a4cbc6a8d92e5563b4a53545fd5360972ab182688ab5cdc5222adae2ac49b34509521341f29f6928b5329e8f55a44b915266a8aa5648c9344a4942b95dcc4a6ac2535351559ab649ab46a2304b932464b4424d925ed7ca6ac33f16e64d5e821365fd0c48adaa1d444f9166c9733652634543585434b2cabb8d5326bf330cb6493e5dcfe6313)))))))))))
(br 106
(br 132
(br 151
(k 8 14 0xa3286988ab27e6ea709f928a9486629b14390a925cd5b50ea71f11f488e60c6af47d49418b761c8f9bc834dd46242a2931cbb149ba976d29751a98bd13bceb068733ac1adca486f5eda42f4de41d04c1d2e8627cbd254a91069b1125e92a54adc4a9535155cac4f8bd1a25ed4d3f23a92d252227ca1b443148d95a6ea1af68a28aaf0a7579af374c64226ebb2435b0ea67848a83631cc23522af5e943234a94ccad464ad3729c9ba7c46a5492a9aa955c8c08d2a4d63bcad462a42e4c71f558304ad2a53e5c4cf579512a5572b4194f4dc6b50c9ba86c11374fb15370312e58d46438519273b2a6bb051caec6399ae3e2428108595a54216569f10ea95391f524a0a142a6a6bb29f4b14fa9d6d062772109542cac21d7303286216569ba7d36d3)
(br 148
(br 149
(k 7 15 0x2dca926c90a8a5594664943449325ec5d947435449b6885b9ac7d4c5434f89b2ad2128d533b1a234cab484a354c7c62531576f648c54d05463455d5054ba284f9a33bb4d942dc9f719694dd23518b727c8b08971a4690946a95586096ea917e5ba2c9f69d5c4852e4f8a72a5762e4992a546234c122444aa556bd)
(k 8 15 0x152529329328298a8c264a9a098298a6cb5abe152b72ecc1a9a8ee318228d52d3157a384dad66647b55e96b7093a5b3c0f74555e969ba7c515762ed1655e9753898ad27cb4946a2aec4db12324adaf85bd9d53a1c4e760db7b16f4555ca317651d4e46d10d1146a927dc627ca991cfc52889a2c9f4684d976ad6889d9764db4457923aba768b1c6919439da7d722148d6094d5042adc669d4c569c669d0ca1aba50e9a55eab2323e50e5a8eced532123ea1a964dd1f50cd39d8a2aec5c9524ca8c549824493293899412da9bac2c128260d4c51cfc516869bc8646bd))
(br 142
(br 149
(k 8 14 0x9535b4d272a49b0bda28af2f682a4adc518ea28d7a4c8ab265a62f4991c44cb4ea2146bd264ab548a0af56f2318a31462d16c22c2c5a4862a1cab2de9e30ec52a51faaaae5cd4f5255523eaae4455c1c53d913e8a98f8955c451aa6ab752c6b7a9f612c25c4a9aad5ea33b1164d97651b061f457d564628e76cf0c552555548992e4b72a4aab4d275b6c234d6d49ca2ab2aaa93211a7914889527d030d3aba14a493e4a952af1ae5faf42fc89264c94a97b91a892d152af524bda08ab2933b2f5834716e4b8a720d3e0fa8fa45695149093b52523615ad7613eaf5253b718a0db4b5ac32711f69a47515190d1531f2a2d75555753)
(k 7 11 0x40a83471564dcfc81d8c9f84595647ca75dcdda649d3f4ddc75327e26f53525a64fc9f71d2caa94b1533f1415ed4e3e17a54c7e92565575546288b3157a2ecab15e8b54d242ae422ad7b530ab54cfe6e2c2a8d14183455e953491533f92c8c629364f97a1769154862d15411c74f55c3157a34cab28d534917b539b8d315324cab34d221773f51aa63e26c62af49f2a64b3b))
(br 145
(br 144
(k 8 13 0x2875915e64982ed1ae67d6b17268e1476b1361a1a62752b2389415c9434c5924acd76d59b54d442de76af8c9505722549f29d49608851dcbd54b142e5a631b3b2f6860b9bc9856e12abb2fca1af4d0871acb445f502a0ae4a1b26a213e5dab3490b79db242374264a82b9276c162d14a18fe5b9a25c98d292acde4ed13b52b15532d2a22a4c1244b98e7722a35f2a2ab6487533d022a3b90ea67a06fa2be679577919ec51d6b215f510832df0675152cf2ae83550d7b0ab6aa941839852deafd855541ca8b8e862b448982ed2865b9d464a8e6bd46634d)
(br 159
(k 7 12 0x2153ee30a6d245497bb123ea497b8d4884ae7696a929f2f68abb2964594513e5e952915da4c54855d1b512dca9958a95464a49ca99baac4dd2a2f68a495134591347e7649537558912764a9165ed049d9af5118b35ea28d50cb713b44cc6cdaa656a3)
(br 164
(k 8 15 0xb6a345cb4c205722457f5112260b145195651d43091206a2a09828d34cb74f8aba8e9120531458d3234c52dcc14acac469124c943454a1c9492a9b610ad5f68ab2a4b5148851977611764ada751408a1a9a91a0850cb7a2aec44aad82bd18240a623f931176d751973205312a3254886ba8caad5f024c47f55c4c6ca44a469aa924e49ca92352259559234b7a28acd0d5528abeacaacd7ca2945b2afa516b33b535c68188324fb90832b4d65c93e2ec9f20ca256c43a111a5ba4e8115d55e865496e93d6546d1)
(br 149
(k 8 14 0xe334cab1615464a2866bd74b1d5682576637b0e3584c14c58a2f48517a8b2bea22ecab47d475b82dc9f9d97abba19512e4c1265a74512a5e8bd3151a27c8d2043baa662a542ad1abda893b2f44fb8e8611f9ca63553372554839aac9d956a72765ea7da69113b265c629cb76982a6a36b294ced555757152b1aa6a193bc793b50cae1a28d2a4f62a55634ca9133433796e2645e99e23440a26d34cd14a8ced432a69dcc6ae2bc8317abf35e8e24453d449dd042f48125489a89a28d2aed32a66ea3)
(k 7 10 0x6d0bb5b8bba1d1449d5c27c8b29854cc52aad845ade8aa316545546346a2545022a481a08d311a3ba4cab60af44ee8a15355a08d12af514b4a5d063e52cab4b53b1a2b08d1a8d164a15e8b09f9d91693185576b69da8c5f93b2bd1eab9bc0c2ae6e41c83d0c244d7a0c7c576822f339a6cdd7a0835191548a8abb2aa536862de628b2a24696e7b2628fd2da353)))))
(k 7 10 0x48aaf314fc499372140c90b4c10b574b490d2656485cf472a69ba7e26c4da4e4248606123216991f2dc96a92cf20696a934723ea4d4e564dc90a3e24c5fa2c9bb5ab626e971373d0424e89a2ca0a3e89a56562acc1116a6a46422562b6264dd4396a9b211a65587751c9d1f5485f936a1c942f54954e6e243755263ebb046d0c9cadc3baa546345214dc4dcf3b)))))
(br 134
(br 148
(k 8 14 0x12f0af295762de86b1887a5c9c52d831d1695765f31097a1c5dae6a613f274c6864c4c116eb9a5b4c0a95dd4d2609b9ba876b182969574b56b4b39ca5977534f828546498d76b14649a2c20ea6bb2869b0abda582969575a6725ad2d6e2ed6b15e5b9769b67c4c93a3a9885a48d49d2c5ca6c2fed6a58b928536b7136cf89850a6c9cae5a7332425094354576698b7544a926ca9ad6d323ebb09b5d8832fc9b55abe9e15ea90abd8541549836915334cab54d463a2aa73ad6cf16e9ad4e2608954aadae2d44f95697a8ec114b4cd5e73942ae8e7a8aa6632b)
(br 151
(k 8 14 0x5554d13655976698e354e3b593265b9822ad9226caf9deab286bb5c8a346c8da6cafaaca1aed5f4f236d71a7270ab2a4b5959a6304b529a284bdb4aaf214552d22a236a1ded5790a5aafa791b4cdaf4109b81976245a623699a56ab136d32ec51936558a9cad7671abe9e5844de42a92e426e9e8fa6ec18e85caedae25ae334e4f3923a26c5dd3d725094f50582071a9b538ea4ec11a6b99c8e3093a7c6cbb64d242a52654d7626d5650c54a73531392a5769b28c54942ab95959264a912650dcc5a58365173506b6a5aa75718b49719492a4a12e5a731)
(br 154
(k 6 12 0x2642ad22476d224eab23a9f99aaf392be256aba9a8f31055975c0de51548982508c14e4579af154b68247527a48c12d2a998b24b2a2a2a7799c8afa7939938b52a4c154662d1)
(br 142
(k 8 14 0x852bc2fb41525da20ca730aa2b525624e3689aec3b9774794ebd2dc8d953959513154149e8e9f9551a7419b85eaac9f99a922f2a95d457aaea4c8499d46620ee6129427c61a89e434a824cc79a8a62a9089559475e91ba4a4672b912a528c548933525311465d957215482adde3fa4e912c27926653e36a99cb2454aa2505395444e5215071a50512a8d7c93952a8d4d562274b2ac559135dd4d3e29f1b52c4fa7f33272a4dac5cc938d89b99a275f262a49139cd4d6e1270338ca49524f97aab2568daee8ec1)
(k 7 12 0xa1226c122654d5f57b2416f4f6094f9cae46495360cc44ae26a7a4e123395c854923214e59257c93a6289d4d834d29e959764e637470c9988a9909392a42949154c8448454ce53651ae449946c90ab9592b2e495c84c989d64a189b22d5b52e2617655ae4c498925f1ea9abe574f2968da5731a094f46c17268d4541ac9515069e98cae8ee7)))))
(br 138
(br 104
(br 77
(k 6 10 0x11b1135bced47236959134ae764accf27c9bceed626e9dc4c9dc6d2646e8f290e39d929277398993925abb9593149c48cee3735286ad898a72bb9da5620c938da072f)
(k 8 14 0x94a5e4a4e34309f71947352568fadc94a5e9ad3c2666a4ad3927e52979352dce3519438185a65297d0d355dd148d9773128216e1f687395064627c20c935087d4f8a128a7d51adc7f236459762d3451fd47439483ea7cbb2423f8b55790e2ecfa9313a509322655e13e770fead20d0e2ed2b0fe91ad3393ea8e6b13051d0cb7a289c8e343146b79d89727cbb33a2de8a3fa8e522ec83063a193b48d6e3fa8e5eb916e27498a7c8f5d8e34582ee6b134ed2b11e23d5e398fb2351c9c283130bb57a7689d0ca89c4293435d9514854151c9e46116af27ca4a42a2a9e4e62698a4ebb079264a0ce626959134ed2791a8e6a49ca727c98a4c830c69aa4ea3071a1a6a93aee5e91))
(br 100
(k 8 12 0x62a45490fe46c84a1d044983a9332b26f3b519566303198b351fd46771461728ea8e9220c899374ae46a311a5b8d64ecf69309153aee42811c639cb715a50a4e264dd4327655cf6465046bcdc49d0e0651c509572314335cc65892f492a6286bb9da8f3126a91ce4b4a469bca6568b13d9193128aa1ca5398989ec8c9da629cc4e7e38c2be6e9ec8c2bd5727a56ced4671927139089cc4c6bcdc97a7743818579ac832929cace29e62a1aec488874ee424ee7294a62a312348b8c93aae569f)
(br 88
(br 148
(k 7 11 0x8ea269322695a8ca1a262f5574de568d8ab91bbc698bd48450d3735898792d49d39d37958b92be469f0493893123cea448a31fcfa1644d95f430e79587724b333109389a36919f4da10ed344c95a8cc228695aec5b88949c4c5c95f2346cf226d3a8b)
(k 8 15 0x30a9290344d64992b2489038ed249589ec3a3e0c41891fc0964919c4a13c8a3b9c57cbe4a4ad2350c9792b919e6c226a9785a92889d863a16489d85224ac8eb4cbb3e9e492895c76c269b48b0cad3b1564d9772f1515066e22c91958bba1c8d724754123b3b0fa6b972579de2869195c8e932119915e9d9438509f5187f34d56bd165a2a77499194944d1f4de3a47d852f65e44d7f1367754c7f227572a745608c534d434949da4ab924aa122628e7d28472474d73c91d5cd84c4a3b4990ce4525a60d3592e5495d9352571d4bdde44cef1492666a2e559524998ecad16277132265dcad3f31))
(br 96
(k 8 14 0x9c895d155e4ae6251e4eab28e97a6c26cab318ee2925c956631dd8d136509572155e7216a26aa4abd226312f579de83032f292893284973c88eab323a48a123a891764291a44d2499a0855abd1347652242abcec4693248d14d747450933139caf45e9492e4972769b9084b9372198a044dd5669a0640e762ec892e499899794944fd3bac9e42c8bb3cd245dae642145a1aec9da462f6829bc4e5235d1d1364ca4b3b1355d9369bc4e7213649c4c26539be899b9cae629f)
(br 92
(br 148
(k 6 9 0xd328c91a56ab26c91931286561774715723226b790a2c4ada638d1654541484a15592b247515052128546bd131188e32eea29c8ab26ca3909310fa46c84da4ac50c856a17721284f29f)
(k 8 17 0xb7b58c5a3cac89a565d92b55d4c2ded62deaf3b11e20d3e2d6abd148ed245d95639d088f284d226f5113b519774525650ef35d23b494092b276bcac34325677d26b256cd495bbccdd3d1af491ae5dd0e83230abe569e28f4f0bb9da4f7dae9a11766ba8e8ea06a251cbb4749f9777da29695852553c51ee69dd0d1fac8bb51e832f157a88b09b44ad53597424c8358eaa32aeb2bd276b2d25221a53b26565123595090354cabcfe822afa12c359287419083e9a5595844cd055108fc8d568d9215258a2acfe4da463a76855abeef15f77c842dd51559a626546bd27a9ba7e5f3925e54d4728e9da2e564ec4eda626d7677cbe4247495cbc97ced3f31))
(k 6 10 0x772723c94ec50ac9e49ace451ca6265252993af4565493486b92320d64692447d3ca52b509cc4d3eb7))))))
(br 142
(br 137
(br 156
(k 7 12 0x13b0cf2f69f791de5bd8490ca490a7f3114a368c518b21584f20c469af522b915e4f84fc84956289dac66a2556ec909b2dd2a16f3f4d53ec127e262b0894b0a637764979585311614c6d2a0f14591ce5edde42584911a677d05315ca522ecd326d82a9)
(br 148
(k 6 9 0x8b26e9da7c4593635a364ed5aa91524f8b14b45c963452a56eef13bbdadeab93b39cb5d5ed22aeb7a2cac22c9f5b8bb28d5353)
(br 152
(k 7 11 0x91192acac44789f23c9b3689b42922b904d9324f9b4855c86d58cb45649958ad44d89b4f92ac113db489faa779136c513baba7e5e6a73d9093f6844db14b4cf57215e26d27212765789b49da562136b11264dcf582a9)
(k 8 14 0xa508b1be467388b5ba8c5ba7c102391c4d66291e9b15e4f8a362857a44c54f66a27c955bb2426f5754ec261c7f35eaa5355519e5b8e29ad84a68b733ec269b48389e46d28a915c8b0cd4b7648b754c4d9b455e4667aa69109b1c4f234ad6b2b11264a9592e53e13eb74db0428c9b6284fd4d3b6b93b359234cd3f4d448ef2b0ad33d27f5509b629ae4ecd7ab128d319e5ba4c3bd4a5c90e48a8cb229b3b29ea9cd4738d75ecf449937330bd24d164dcfeee24c9b60aa423c589b4518cf4da14308ea9ead4915c93b0bb28d8a48d3b35eac498ef1ad465913dd3a3648ea7775489aa442158a9a8855bc842bcda42cb42ee765b8bb28e5a05b4d4ec8790aa592136893244fae44da6424d5e24cd3439724daa58341))))
(br 129
(k 8 15 0x13551420cc9aa9559ad1c57e761f5562d7474d60f4f161ac89b5a5825542aeaa38d44d3146c518a9b5c87d2a355276c564860d45592d2c39074d246ace1426d8a6bd844ccc1a8d55532b0c6b0242b14be8be4aece35e76b52f44db12b4b05522941ce84b593b52dc4af9524d9a5733d13d5a848cad8a16a5fcec3e9af2b5892f28f3b18b2b1564fcf5721532b13654cf5824b4852a44f95e9089f2bea254a445466a9da7f0710a1f555489519a8a2a42916295154cac152aba8c7d9349083a56244719ead4bd5485aeab2b2d691a8e23d4b3d27a58d257255483d3d492aab3caca8c7d9234ca4933351066b88f47d0e47cd320d72a90d7556764ae8e9b60d042ad722bcab648a903eaac9f276af48b2421c9f3c847aac8727d2254ae692122b9136c19e84f9e4a9133afa469db064a4bc34d225499260aae3f39)
(k 7 10 0xa49124caf43faa45da7c2a5564ad3f5d854d451b2a32b38c24552bba4b2424d56679595545e8d749d7c27d7627d57471a655d5e461a655c8c2ac9b419a74733e56524b92a4549ed2b28e56a366985ea932734e56ab1723d8af52556e3a9c8427ea654e3627ca99da5654da729)))
(br 131
(k 5 9 0x149246a3c9449936256ab26ca8a56a4a7ebb54916256ab2ed3f29)
(k 8 18 0x47e72b9273251564d9494dc9151d392b4a3a56568a99ca6c54942a59d8b123e9bb268b211221365dd7d3e14273a5b5f5baa6244a16782dd766b95a5098369049a6ca5245766b8d34dd5a95aa42fcb7499762454551b24778bb324d74ac9bab552324a115a95aa517599d857a444996916a48d6752b0ac4ac991586d2c129e4d8d3b0953b98489659112361b486be0cd324557afaa69a1455188d49b2433ec215a49a469aa9918c894291323450bb57936324d72a89b4f54d0cfa697ca6a4d226455d09a2ed0b3d52aa4a2842a6ea9aa6bb5909b35cbb29559548afa77592e5932d057b3d52564b92a58325a0858cac28c48a4d924d54dacc845cc966224c15b5d4f4569374d908d32eca326e6a48656a91425c85bc85528b14296953ab8a19a8c93044da864295a7e5313))))))
(br 103
(br 145
(br 137
(br 73
(k 7 10 0x9f41d63075286433713f5f2de2a454cdea627481598a94644ea34ee11a9d205062f69bd4d3f50d1ebb04093b3723ef606b23e43374f82a66f7b11b5f3b89d23e7f3b119b7a0e2626cdbe5254c244ef5f41c3bcfd024eca296a48aed3a4fd1f4b)
(br 81
(k 7 12 0x49d5f2429a9cb370fb7b63c488fa7395e96a7c5f551494814f91e28a7313e8116f49d3e59a3cb75b1192628127a9cac628551a9ca41da76de0fad905735abc3ea866e25a40d15372767f2b1021ac5f3991d4788d474a8a4e4696e54d950a5443ac9ca92de5a1f542bb15f438469632927435cde5622b2157c2a4d647cdd3e5ecb9a3e7f3b)
(k 8 14 0x9aa429fa3c0ec3996cee47a7cb7ac615a4fc84e54d66eaf84fca49fae44f8ee810729debe2e48f9f92c23e6a9388f9f96e96424aea6a2c48d908b935dbc35d7eb6172949025b102469ac9aa326291a830813b89adfc7735a7c2a47dbd84696c509aede476c6a985ea84d93f8569dc7f2044b2c66b4fcdc5c93a408a14186b4fcfe56b31424f9ca2862a0923cc555d23b3907d8aabb7b3688712a732944ab3ac7abc5ca842bf534fd525bcb49593e5be6e9f877afcee423442b6734f94a4aaf4528833e9215ca848ca869aa0e26b5b52ebe938b35ed2b9babc275a65bcb44ac47a7ede1dc35a7ebe23c9f9b89a9a69f2dc8f9fcee8a2c4a52327d276b95a94554c8123a8f109456ca852865c86b9b93aaf13a4d51ea12569a83bd7e421ac8f9fced22bb)))
(br 138
(k 8 15 0x334e62f64e57c645c95e66c942e57aa0cf421da62bd762bd4658cd7cecaf5585c9fc3f93d51d1622c978b06b4f94655cff6312945abd662528e84c97d635cacc4ed72bb2525d916af3b8ac8fa8d4d4b72eca312c8e99a2dd736321c4e956af41cac5d9462bd561330933439ac64ac8b46d5f6f24e3b212949a27d19a57a4d662bd3b163848938e95eb334cee4241a291848d31457266e1439ac69ddbca8962689f466a4d1f37106142b310a50a8d2222c45a374549c47b4ca2a76bb5c893acd9a20c252b9ac85eae68a93acd5f43)
(br 132
(br 155
(k 7 12 0x2a6bd11e9f24c4ac8f488aaabd3b908af9a73b11aafa2aec4faa60d7634ec35abe56177530915ea7d3f47a8c90895a7c2be56a93592147aac54d223587722ca3958bd5249656c4ca2cab1b2ab8d645957b33984b13a7f0969f28c3f9464f93f526d6ad9aca4aeca9a7ea4aaec6515192a45dab695d443293a5c952c55794d47468d564eb3)
(k 8 13 0x2bd573917a57d1454926519573b142aad04504e2409425ed745157628ab8a7d46d10d328d1655d4c496c2a98bda2d24a2a9215f5ba0c84275465d8af4ed5634c4faec94a8c142a927ec62a676112a957aacd61224ee425befe9fa5ebb3b8872bcb190327d5eab25240848abd16bb12957a8d072b045b15458c8ab2ee622ee4a55d472aea3d149d2a353165a29451dc83a58a31ae5e20ca322e8e5ad3f0bf4725e2c5c9024e9562445dd16de3167e2b3454a5532aeaf6314146932234b9a293a94abe564bc4c8b9a293aaf24a4bf16579cc28b6f55e5692a936349eb6b3))
(k 8 13 0x9095e5cd14524af8ca52524af2864327346b9a56418d63e89f22d1e28b21aac74475164751e49b4c579214b44faec8b93847a2cbb8e91d9da8c2ab1d57921398a94d450c864e4d454cae76ab0ab20cc92a2d98e857aac66db45c95f4517257d66322ad455664210e83172274b941abc4093aa3092d8d3b2bcd658c8cabd06ab95931157250ab3995f1927e51d6f14bb7e2cbe2e4a8a7268c96c62e49d57cac2336f28b57398afa8f194855eb1d6d6703))))
(br 148
(br 132
(k 8 14 0x273671366597757d774f2a2a089f4550a486aa52cdc27d662a254ab596544b716f61535395d93769d4c28e6e2a49b545210934696ebd899272429b146a965937485a73b04ea4ccc8f69b688935e9690bd89d15760d2979274df323daaed14fcaba8abd659a74b13b5ad3632cbb2aec62ec65906aba986f20c4dcdc9714a2355357aad4654c8d26c284af55d6d4d95254ea33716597a8e55d521ed2f51d535b8aab6569a8d2c54ea251d535ba0c2848d544a9b18992848d117512a69e27c3fab536ab598852ba9ea952511a4fa5e9b8a5516d2a0a96bd28a929695154a42852a857b6509f3b9314dcec928a159e8ab2a6e596d231f4fa58a93376faad5da72b)
(br 131
(k 7 13 0x16b4ec90a568da6c4d9539589f9da8c54c475528c9366fcd88ed4ebe54d3b9b906cb15f3b89f9389f9ba3624d6313ea39d8a320e564dc83a1aec49a6626a9dcaea6ab1571376b51e565ecaaa72a3a2d2ba189b99aa6d3)
(br 138
(br 141
(k 5 9 0x1265dd4ca3aa6cb18d496922c5ca26da224d194957b4f04daad66a9cacc38b3af92f43)
(k 8 14 0x2836b2d64956ba28d1a096b9cd3c2c5362f69b2aaa7a82c4ac2bbaf85cd5541b5cdc2cc93b5935545962dd8926aa896f614e5764dda7531264dd5f598af4b53625ab2d4d761625caec8b6987d21c9b2a659916af65d0c097b4686499469b9b89b6984db94569369f0a12c4b956af428ce25b892aed3927d36d18994315f35235271169b65cec44d362cd435799a2bcbd5c8b79f51d23a27c835093222d3a9b14628566274abb1897a1abc419362f53b69976142b355ae469841a856655b36fa4748ea6c4d69e9da3aaf19226ca2b78ab3eae455966cd9b8a1a629b11d4f9f4899366689b58a644597a26d3e90a843e8992755e2649d4db445baa2a18bb4399ac92ca2ecababa764e5255097ab9b48438fa5c8cd3f91346d4455adc4399ad3142589a24ed495ca6c66d0eab2b))
(br 134
(k 8 13 0x151534536be536d73713658d775dd3ca8ad64759625a832738729b375d9a75316627d3630e41a6f535d89cb44bbabf6126ca8cc44da6e2d5072765897926b5aa6bb4e5a7431464dd6669ad623a7d262a5077d98a93daa6af658b0a32cb050a0ce5a7acd561724c8cb54c742ad52e526e6996b89a7d3733272a894a438e527cbb2dd361524c992a521c529329b8e98f54cab8a9998a9266a31d0e520d665d89b55d3d5e136458ce4dd3e4bd472875341accabacad30af31ad6a9aec41936ab5c8a7a8f692a73314b3f099296d2bed466234c20d02b316641881294994daad9b2b)
(br 140
(k 7 10 0x27c4695a4e89f274a3648812bebbad751549610e35120532e52b25153dbd853f1ebb11ae5ae83ddad4b13e9b31ebbb3965496e2d11325fd5a52d3e1635f5d84fa4ca2a8cbb6484395e66d2ee33529e136b314d5fe8b6728b6fc7857a8c9b32ed72b)
(k 8 12 0xb92b4a50ad26f2b519211e4855d8bb2b526bd1711fd459a846ab6422b483a98a2d3d6f39d6b54e56b32a63366a136cd4e49d95832d15351e48590a7c568a32b52b142bb5e895b648126490a8495ae56626a1f4a5a9aec51aaa42b24aaa832b5489d12b4d6a2a9143211764dcb53eed276b08ad09f4daed0225a1dd2b27e769b58858abd3b9895552d7730296d7d53266a2ceea228aad29413d2b5291ad115ec907b4ad36b190846b445789b9dac4578a39daa64ae516a32d334deaa11ea52d49ea669bd55525dcc0d7d664f8a959d6f39d3b95826d635f26258aa44ed5258d45ca2da8d093585399d99aa917a59adcbf8ada6a7261cedb0d46a71d))))))
(br 151
(br 132
(k 8 14 0x23ab316b2ad4ba78c52a4a4a629ee2d4f65c0ca9855d4d4ba7ab69b936d3127345212a59627d373b0a52b53e579462a641abc9b15a5e952a36585f53caf26ccfac65784096d377318b258b7b19595a5195069e57a0c58cd915ebdce89bb9840d644da96aea4cdc2e63a294bd92d2d662c6a7acc43953a7a0c5950aa4a769b698a314959aa651cdc5cd5e65a92831064ed36d32d2a2d2d765ad3f2b2a396f1d0b74c90341324598812dd062cca94da95572b)
(br 138
(k 7 13 0xa0a7b1b2a65ce76cb156a985b57c49dccab8d855c6d3b659374f07f464c54d4589931d4884cc351b08d41a74cba9eab57855a0c58acd9a5ccd32ecab0ab6493276a0d723b5ab15958a3a9ae444c9da9ad744fa1a9ca428ca35372b0e6498b1344b9598476de3eaccd328e56334d3a989b9dcdc34cbb4192b2ed664ed2b4d827662912e6235064ba6eaf26d9743)
(k 8 19 0x49aa6cb0cd19b47554ea7285ccc63a4dd76b30b3a38b31deaa2ce3a1219bacd769b1762ed365584c8fa5284cabcf6475311dcaf4db9c4d559578d1528992ba46a6c7f27d7266cdc27d5e23b915748d4ddcc13c9f1fd36a7aad6615ecb2aca795eb3a996353c46abc2355e529214e536bb0a52be8a8eb2ca7aad062949b1424dd9655abd472b09b2a6835d8af26c9fcc54565d0c3a50a5e8b9a182574f5ca0ea6d31562bf1b2ae9e336b6a191d658cd20c90c749f4dccc2cd2d1393455e272832ad732b8684f5b22e4b198d3c54962649512aca36ccac4f5b2324a92c662cb8e951435313464a2aca7b2c489722cc83528832ad5f2b10665d0e4303)))
(br 142
(br 132
(k 8 15 0x53d562ad973f0bd9773769d4c96a7e4dda64dd974b28214152accbb5c97d595411930d0a0a9566b9a29410a0a95665dae4172a5598355b5473708d62859976b9a8d14658a7a2c9f418a559936abc18585673709b995665dc34698b9a964197ca59076753d3759976b914f419361377f4dd4f59aae8e0caa28a551d725161ab3152a2a1acb28ab0aec4349f4199653d66aba9cac549761a65da3c9ba78bb9b8d32ae5624ebd0aba9aa5973b)
(br 138
(k 7 12 0x9924446d665bb14126918d9212452a4fab45b90e2b55e26aad2666223687156a2abccda88c52545d96e57a3499a089f2ecaf08395aad22c92a626aa3cdcab9589aa548b2ce3639539526761dc8f64865937134ec9b9572b9084d9671b2ac8f2773798ac44ad562632b207214593129339485662432b4ed3e2cd7ab9)
(br 131
(k 8 13 0x4e5592e4d9464559522f4c9a48b99c94b8c93b2e4a5c64e3610af9aa9246cab9593919a54d2592207395257254d2b525b2206659a74b8ca4454e569a89aaa5454b6c2366b254ca98ab64cd672297358c9032073b4acd3a4ac4aba324d51911ebcaceaad2592153494ad0d6cd449690a1569b54a324ec51887b4aa4b3a773911f2d2a7516493b4ad1b1a7475c8b917b535252b6cd0453e2651d4f26e938d96755c5190669d1e562ac89b2c32d2655c6c55caca3b4ea721)
(br 134
(k 8 13 0x4e49cab2d9272b9464525928c91938d8421495a3679529b22bc872349524ea56493f4dd334ac99a56308e2af21c958af5dc9f99a6d521574f2b2a6a8b2b15795a669b5cc849f89b9993326633656998c8bd2d44ad7a5a85d2f55213654994baa6a752d53271485b227e999c51929e89ce44dae2acc85735114a6691b15e4dccc438611c55e4dc8519548a9267194c852c8452aa4cd64826e9e9bc6d3315659a065797b2b5cd044f84dc851916a429338ca4269196479366296aa55484d4e27d0fa4399a9511e628fe9aa9592214750ea2dd0b752d495cd4c90b599c65321dd192674f2669b09bc782fa9eb32ee8ea9cad7331)
(br 129
(k 8 14 0x46c519a73b0a0a7caf5c91e23d2669d2c9da968d8a0a2692b642ac8b5c93558cc45c8b0ced1b898b92c66321296c7a8f1947d3c2bcad36457ac54523ea62a2bbabea9d3e36a395554caad146ca32495628f9994f2bf8b16345263539fb2c4784b5c94ba786cd14b92ce1b8e623d254f531a7aae6626a8c9254c562ab5144653d5594f60caba5ae67e5dd5f2eeaf9625cd2d478dacc649b251d4f8d848566a3d3c327076328e35906af4ed562349911a9f1fcd3166ab05f53caf59a2c98a829094153d3f55dce2bc87a3a0d732b)
(br 169
(k 7 10 0x952a45e9529717a5896a1fc7b54a3cd587bbb8a9a893911ea99a91a5baec123219b87d0ee3b8d85f1dce619ab6aa5355451e9329a394951ca4fcec58aece65853f4b5399b94f4f489262bb2724a93f5493f3b47a8c9a91b4696e485524b56252ca0aa37514faf88fa5c6d396c8afc6d72b3)
(k 8 17 0x9bbdcecbf84db64e559d2c3b8c94a97a5989b2cd3b909cb5f0272b36c96ab4cd6976f2f63b96652e564e5cb4f1464873609b2ece75908d1ec7f958af24cb3659362b5735dd3c698d939d5464d37065045746c15d9624cb38d96464921589b273282606428daf858cb45e4c5a7c854b9dcdc48ac28c919545922cdb227cbd2ce82364b118ac99093528265146c1a763f1628d9b8729675f53e362c499a369dcd4a7a77210b1658b15d9679dcfce7452728ca6208334d774f3073717a49a36244d9325ce5bf1f4b2ce3b93f3b9a8930b15de969b25a49aec98aa33b1624d977371412c4d241d167e2df371373f09b32cbbc1b1e586ef4f2ce3ba7e4fd7a1dd3f4a93f3b90a3c4d9764cd451b34f27aa2dbca8a6ea7b9d835993b2f44d976a91b29697ab39f8bb14a4fa6c6c97a96afa4c6b25bace42b9)))))))
(br 154
(k 8 14 0x2cec2a78af4d858942791633972a072115e9895f19627d376b2eeb3ccca1a675b09b4ecac5bd3a27495a06c256d5f2f6b7dae8b4f12627ef227edeb2a7a53567d389edad7bafcde27190b324ed64dd4f273536589c954a3565274dd36818cb2c649cde3626d672a73726ea9d3e76234a11668c87d56662b1176c9136d195c5454d7b29f6b26ca9d6e264de36137134dd1ba189bd8d6755cab8ab26c8da7acf8f2876b167470af2956655d4e570d0b72b49d648ad6c93246c4095947d849d434275926cd150e15256b6446d6123656a75b32519253e331514227cad2ed522eca964c852215361256b1d45193e8992744fa1c7d2322862a919887d21a34e8a872464e23693cb4245d3154953109d48a82a7a63192a6a28bb9b8a981a2b215792d41d0d11e308f24895b150a99288327e1ad925653d5e98c645d93e8ac8536ed)
(br 157
(k 7 13 0x16252b953651a072124a2a49b90a4f09256628a3939094851a2431328d59505371527a988a9939552ed2b2a71b49e5a2dcd32a64789334c9b9ba5456a048d90226e6ea91374ad85428a3cdd2b5295362a8b0915a47a570390854c4d07928bd09b2448b749925ccac6489b50c862aed)
(br 118
(br 166
(k 7 11 0x4248ca135121a92a122d632435254650920d04326661730da9a922e4b3c4e5681cc444d2b8ca4a9124e2a327969278490d46e622571353c366a2a0c9d318c893b6489ba51992a042949b938af818792445195a5b90e57922c91924789b126918d90340aa62654d3f49e1321)
(br 160
(k 8 16 0x53c4cd0a5095e5cd1531090a6cc9d3c5d9560aba7ace8e8313aa2a8c9b8bd40956d3165c1ad693d8ca7ac75395c244cd31869375149f28ac926e56e8abb908b921ab090d4e8b32ed73670cbc6aca1374b3db3639cd3b581fc1d3c152b326ed62ccbbc1cde561532b2570d4c46296a1778fa2c84519924f8a95dcb6a6296585755d9979b1615da9665d7ccd996a5ddca5a4c92a5a2ce56ad9978312d5da964b597539fc4ca9a921730d28b2d496570710d95a36968a1a72b9929092bc95d164298c0c2f4af2de268d9312be8624e9bc2521509532273f4852250ca9c6d7315)
(k 7 13 0x257150b333e5f08d1ec9f59a6c8795c248da668181153fcdcab598b341cae1213641cad734f2c2a8a36554b94e5378aa5a9293790d1432e4250d4fa8a1220c9b53ccb243438ac9c9582e6fe2e499b0aaf2b2569bd0e2a2e6becac59cce1a454a1c860731)))
(k 7 13 0x5d84cd644c91b4d2f5672b19aa2c6c166af11f4f8c94553e4303098a449b336568dc550908110aa549626156b92bca1cc4326d626c54a8cde30b45574a940ab249c4e324dca2a631b0b32d7672d75fa1aa6a789b46d319bc4c50ec6286a526536152b354e6e58e7e5144dd6531a389b262bb2ae9f2b868484bd9b89b32e9ea9ab71352e120cba78939baa71346e2b41))))))))
(br 115
(br 132
(br 145
(k 8 13 0x5fd6c27657d6d4e2049913a8d5fa2c52c52d75531172189a4c4669227319a195789a3e2bc71235279b8bf47c6897f3708d2a5279bdacf62bb1347caea7ea4d0e96234a895246c0c2e48d49d7b5d24e5491b4954eb64a4990e624f4d1d54a94b443ba4e5b87546af516b32264fe868f8be8ea50af66e47c5fcdc8f8d19bdacf626f4717b5324f3f28e9f91349c93abe6f7b2268f927232af9bdad16262928af9bc0c2e5454dd7a5448d81d7429ad12f517530915ed26b64dc689c427e6f2723eb70a59baa44fd0e76a328a26f1d20e7e23f434c42bd7b37a99452fca2aa65166ebda4857555938bf29d5e51677370af4ed4e5fd0e42bb)
(br 157
(k 7 15 0x242bf08f2369eadd4492d0c2ae42a917e9b013e48a72bd2fcc7431395e97e8d09590aaa9c93eb727256aa546272d1485371314954e4e50c9b14b2768891476424849126e94956a354b2c514a38f854d47371471f9391a54d49a1891548a4cdd3e23f272eebdace4fd0c3b87727f425ba3ea3075254a5538ee25596a2d4e42bb)
(k 8 14 0x559464d8bd30567470ab26d21bd98526315add04152ab52ca8952b3152a719a9b8ea8e5ad4b56e833f09ba392da0d0c2ac9b9b94b57d512a49ba7a872f12a599552ab3749e5229f531373749e822f52914a5ee34ad2a69fb24494cd547164d94554e9f7105ec355dbda7e29c9759d8e5e50d512865a49159aa7271498ecdc5dac6a1927598a954527a9cbe96cb192659215f98251459d5d1675356b2ca99964f545bda2c27d6655d531523daaed149d2c4f846ab4a5a7da290a6e5247c51cdc9b122aa93e8b1395e926598b33d8c9334bf459376b2a6aa8a8d4e72484599535348b2c2f53e48a734b21a5997aa9d6e8313)))
(br 138
(br 157
(k 8 15 0x4ac8f0912bd62bf18a46a9c5391e9f18aa88b19392131422d6256a34122b12b5164792f35898a723c939cec62b2c51169899b512724c52266cd40e927656b12b51727a9b2c9b91d2be8a24e912be4613e912e6ada1cafb18bacac485164f89f98a44afa9aec1c6a293873b189bcd60611eaf26acd49ea6ab09f74a4268895ac4d109f589a273b18bf17e272bf98ac45fc8458932d1818cd32c6589f94937988bf32e42b12849a92b4e4ad27e52d189a6c4de6a4d890c9d9613e9aa448726d764de46344589cc68abc911965e97e8d1313a6ea2f4ad2fe733526ca2ade26a3)
(br 145
(k 7 13 0x9f474af04c899369234557a3a8b05ba2e2693099b59161d4bd282994884aeaf294d48ca53374e4fa0f645a464e1f4e98e8d11458ca4e992855eb312a64942588bf17e57cde4e2568fd15378eaec11ebd438d13e85ecd52222d5b2d6add155e34448afc57acc2652257cde4e3a63aa3)
(br 141
(k 7 13 0x123514a4afa6e2bd234114128294decda4bd470bfb1d05224a56acd11e16256d4d162d439906a9a45764a5364a55727153b48afd2455d4d225256a55455d4e5e57d7356c81b1f632d2a493353a08e512f49936d194cc44d8afa54d12f6c657d5b818bd57ea65ad630bb9b9275fd7c2fe075b17f53a0893a44cd16268a6caf978d12f65217eaf206a9b368f4512a2f495608932ed931d)
(br 149
(k 8 14 0x3149b0b1ac992cd0abacabc748cb26cbb1365de550e122acd3d67137310814db349ba8aafb893949c86abd7a2d432ccd98ac4a115ec155cd4254992b68a9b956176812ad822ed3764c74578d14d9832644c982ab4184c93593a3a9117e68a6c4ca8a9b93aaf59898a44cda9d1c4c93755c9ca6a8c91a7d5984c9f4878e8992344348127ec6544b7a9aad9a2329aacc41aad5e17763099669a25fc4c5887d68acd3729)
(k 8 14 0x1313344d8afadcd4bdab7410b551d4166a3b3f09b9b89ba7cbc28e6e938c9a7843a8d164dc4e57a519267b1395e94fafa2ed64dc5d4c5b8d3c4e57b5365937272acd3d364f51f1d29cd3c2f546598a8b24e54e51753ad9370a995f424dd45c59394cb2c28e6e54e8a4dd45bd94f25aaad4c9965a2c4e5a266996938b1264a19ba6e5228aaacdc748cb60d3e3a28c8733428cb348a2c68a6e93a6c5cd839baae25e9e5553918a91a9b2ca2ac26c49c9938524e6e1929aaa262b2ea76b16651561a7848a8cb3a9d6e8313)))))
(br 134
(br 137
(k 8 13 0x55d4f95d14486aa2f5815c6b3370c92ae59ae6973115252d6e2e6a3392a290a624e45ccc63b4d1522ae8d27cb759854b2c98a2c669313455e43d2d2632c43a2d46234872f6a58b795b444f8812656ecd131a589995afc2656acb4dca45e99a11624546bd6c89f32c5796e9327298a8d9232542565514e5312969caa32954959296a2cc4ba90626ca357ce4b88af4ac83b18b8ab29128e722a53f5168cd44c9265a95e6597a29e9bcac9ace4a2aca9ad8c129a5d7d574dd669f6884da6a5bb4462c8542132d129a4397b212caaaca5521424e952cb15255d454856e93152a36482059a6895e2149d5b895adc995fa6ca318a5eacd7341)
(br 141
(k 8 13 0xb5244a54d45ec9ca44b5a085aa4c9b2ae6b6311e45836da4b514d9ca928ca45762c6a1d35354d9532e51955c9c909a2649193259a2acbb5c95e15e5cd069a6a457936a1192cd2de5e56c324d157d8c649b268d4c5794b439a89b32cbb24d03135b3ab76354e8f451564d89bdcce6136364b955976631926c9cec659d6328ebf29c48552cb418cb192a3afc54cdd271d0c94995fa4aa232d3756e5e2e42e54a32d332f1931da685f9965db244ad36d19a85397e295965db24bcb445dae68331)
(br 149
(br 85
(k 7 14 0x4dd3f4c54d1374d9965fd052f021d731d2bd7a4d59a2e4bd5388e94a9ab3536465214c54d153412a3355fc0c2f54e26a7f5f8cb098b65455f9729b0995ca9cc62844d94d5057eb914e4a57ed939d8c4a50a2a31d4a5021225cc74a549d7a659274c57eb3094c75274c5522077d114a0d8d724c8b1ae5b22a33f4c4bed1d2f233414d4b1ca59a19c7f21d96830735f996598b93a4d9252cd32d0753)
(k 8 15 0x2e45a9729f132af26a469414cafca69320cc4398c7b538b94f88717e62d355e8317a2f53e27498aa57e51d5e8b0835653194a3a0eb1d4a53e10294a7caca5e514af4c68294a6494a4e8d04eaa539a68ea51d2f4ca95a20ea234a5a6ae45c89b28e918ca64a962874a948d12751531a3a82949298ea657e2448510a48d3c4952242d145ca943a92224448d3eb22449fa2abc489d22453251521245731d2421427b22e8e9ac9d7ab310e4e51a529421068754927474c28faaca5b450c61dcace0d6539dcca28e65a43dd5c9126b4541d8ca7a4e535299894da2d4c514a2a9f06b5957514a747ea74364839a441ed53a6a944a5728d5f9272bd1d5eaec50d9228294a648766853936324e76316326d5283152b38e868cd4b1a86a9d3459aa747938a51428716a49c9b54a6662cb))
(k 7 11 0x5eaac9b2cc92d34496f6add053505fdcc53d9ca8d3e3a5054d2b73592a5b3f0b3ada9651d4d4d537430ab26e6e2cc835ad4b2ac6898a9ba7a872f1374bd9a26ca2cbe620b34c97b4728f4d4a64e4751f23a4dcdc9f973c78a534529598b3a9929a1c9e96cb))))
(br 137
(br 142
(br 154
(k 6 9 0x59c546975f17e2d69dd3c74d2d1f6f2a2334a932476aa2c1408b3ccd3b17a9dd3d1f6112232c9da8d9228cb36c89314f52ebe5eacd834511e2949f598565837157d264d92d5154737)
(k 8 14 0xc1b0a04b7a3260a3c52d664ed4655d3b4dae428db228d92505395cd145ca9e9e93353e8a2c2b328c9b9b8468ff5f26c4b94b56502a92e2b3d46525845993e54b045cd46724ed5717260dc45c9836798b944f8a2abc9f458245528b25d961b23669eab9cc6ca83374a45b919a7aaeb0a6e94a04a896e549315058a6c8b75ea6e495592f69e2467324683abae566236a2b144fb34cb28a9496b4ed7357252a28b35cd3d374dcac4582458a46a944692e459293e922a9658a2972a52569ea7c5cd449c9d25ca340854bae54f55e5645adca9598bd3247b16727d6e4a5533b17a649528b32d4623424596a92dd26294d92a44094a4391a4ad3b4dd8a5fae53721))
(br 140
(br 160
(k 7 10 0x14745344a6c0c99a8b3526a41d8c65887264b74d89d2bc9b1364eab254ae5672b14590a6a54521b885ecd6c61329b1612e5624cace5691166345364585c5667b22c9bb5933ad84eab25666e93acc6899a9b95a7c535925749aa4b7121c2cd8ab2d356217ea1a44a95e8aed14753153339)
(k 8 13 0x13d2a365182a8d14a2e14a7aa2495a3711362a31b22c9b8f6aba6da36715a4f9592ae937297b5d0a7d14a2d5d6629eabd15374dcac32cb39595717b5d1365155759cae534d0bf2dd26245362ef7b2cd9616ea32cccb13e9bb58cb5153d5dc28e8b679985ed149b9588b15e5f96e9b13ab0a8ab328a4ea66a3ad89b57c5edacb28a35ed15590a364ae34d4f66e2b37121d29139b5aee22c9b32ec294a3c4cc912a93992ab232d469d0c9c86d7370ad2ceb12a97a57d6b51d169f351374f8ee28a5655d9baaf6b3d96311a399065653f57958aedbca6d5eb614d566d7370fa57d6c5151a72d5d1627c64cdd5713e5987d3b95d395352dd6c5993e7b11e4e4fa438bd48a2d464dd5726eab9ecaba2d2723))
(br 146
(k 7 13 0x136b32444dae6a7d544d891d149d29eabca5672b13666881a0c936088b28d7a9f060d5682a694d5049f908ad27c4ed566a0b9535354a56626d3e65d9c5352959d3ca8d5e56ed2722c51e4e6c24e94d4d5599d8a324e4627c8d126c12e44dac652e5)
(k 8 14 0x207534d441d54659314d9414c5672b102126c9a0a629f09dce4ad51a5626d3e4ac95ae49aabc9b5982b56628c9b5493f350ad519524f88b59d4c55c54ae4549f5662fd372b76ca4658b74987b1625bcecaf28a875184bb2cac952b326e56284af28aa32a6b0a6aa285eac4c12a69b714ad222d67b22c9b4ad3e126af2dc5295e5c96ea3097658a548d29535664a5372b28a29e53ea3719a94523cb9a6a44a29414a6ba2e529a6ce432d4a6494f26e6a28e46514b926e53551161dcc95187b28294cad66499454da7dd21669727c9328c9b116519272313d508912c4a15991b32d26244b10f29ca854628537351420b131d0c50cd48d518b12e4a14dcedcb21))))
(br 142
(br 167
(k 7 12 0x17a4ccac439328328c4851a18d3243a6c9f8b31f6565ad3bb7840afc98b3441b06fa4953d5654913654cc4546569ec844d9839598399c6716ab099d64c951d724849dcc525122ab8ab99c65036116f62d31496768f13f0fa4d57f2b6c9191b290cad720af45cad9345)
(k 8 13 0xa59364c556a2cfcaba969f8afae4c1929574fe7b7327e28ab0c649fa5eab52c8b26ee6b313617ab9599552cd4956531485564647358cb1a0cac94a9b1b25c993450d9306a2548b35f481113598caae7e2ac832cc9ba382f6a2d918321149b5ab31917e90df498aaa1329f262aaaad0623273599314853b4dae44d9665584fa0cb326d7361171aca92525922e64218a59d45618cd16af2b0519064dae5459f8b5a62928e657aad4b9984dcf67649492a7b3b11955a8b3f05ace719558ab41ccd4e27ab95149e8f612e7355a97335984dd4440d84469194c8994d89941ae4324b9a8840a64b98cd144d8b1a6290ae4c1a88b195e3fa0d520e657dacb2d6439ac64da05478caae5767))
(k 8 14 0x14548c5153122ca6a0d8a2f6add1472d66a24d5415342fd3655ceca0a9b458dc949a88b54849cd458d054e4d89d1628f4f847cd43053258d0556575694cc4e91e558a39aa834f0c9488cd588c9256992c6461a2bd324b1a38991844a92258e54b59474ceb6a3a0d155e13e9912b56eb2b32b2a30c9a795d4b53dac8b2accb132559a2d1ca796750ca18c1aea7a85496b20bd95ab614eabb591eabd9c589b25eace8b415c94d29ab12b695a64266b655d1c26ccdb88c14386099ab13269a2fcc155cd4575725de3617257c8c7bad93f46d2b55d06631926a26ee243845d4e9a558a52ce9ba8cab26e7615731ac9352a741534c90ab5792b98bb69e2fc8113ebd18a246a2c91425e84dcad7e24592eda286489158d1531145a3945a0ae63321))))))
(br 100
(br 148
(br 138
(k 8 15 0xd14357b11a5b8b7691ca68d5c4d57a28698abc8768d149a8af468af21d6f2103f90a99172a1256975b9092e43f916875391333491a6e97a7625e5645ae45c97a874fb8c4f88b4ad6e3944fd0c7293e8d0f6438ad4fcd44b97eb79d8516771325e1dd2d4fae42be4bd4c7727e7625e5645a1dc60872bd16aa89f346db130f62e51345c643d91627e77371422850e849432857216f5550ca1579af2b91a8c43921424d71eca191a4ba1e760de4192e87a38e5344bd97b2c5ba4650d5f2dd2620ea14f92f5a5458483891d9cda495a4627e875713e5ed141d582143393a4da234f242c855e2c45194e4fa249ca349ca7447a150e08d4f9427109d43a1446ce572bb097a1ccda98e332e7622cbd0bd285724399a7f25e8e92f47553aa8bd5ad574e6d2b72d62be5f1919a20d5f35958bd4ae36155aba732b24224eae9ccde46ab)
(br 132
(br 162
(k 7 11 0x15344c4eea64e626bb23e55e56e31c6af9fca69135196d57dc64bd5f2576d5da3471a9e988e32eca39589327d4189883147231471329e9e92f95aec55d4d6893ee342adc71a269d96b918552d644ccb38eae97a17621c665d5c95a9f6b4bd5a44e9b5113ba9aca4ec45a7655d3f95c8d463448b27e95a7dc64ed2f659531025ea3496a7695a7cafa5aa5cbd7743)
(k 8 12 0x2e4719b448d6e48c7d0ee9ea1d5321286438fad90a15b8e228552a312f65a56919fc4f92b55860a735d4f67632c51aee5e536462ec89c34869172b2a2a098240942bd344ea2aca127c6d156659fc5eb64719975725a9197a9f92395a8d0b6515624e265d893142e332e1a4ecd955ccb9589f24c91a8c91aaccb90987197711fda20faab2ec55c348688d2b5172b0bb5b92655a4721196d13a82d9b23faaee32ec32ea64b55791c84c38a8a8d57b88fed10fe23b51b08bb2ae0e4ed2351eae2eccba1cad0b551465d8a161c7a272caacb5d071a19532d090a15523893b51c4f55b889f48cfe52d3b1062b6a72b2f44acfe93a2c4ad463fa42a955854b2c95aee5ea5))
(br 134
(k 7 15 0x29297aac55d8d431574b2c6a5c7531438aa89cd4e6aab25e55a7d9a24e99aac55cbd4ae323a98887a3898a7f3324e71d4c9b96b2c35393d2d5623b650ab93a3b5511a93a86a597b2c6694a4c5476585493e52c74b94c5762aab71ca52aa44e6a64fcd5572b0bb968e5aba42a5871d2c459375d94671d4d3e484c3ce52d282469d4334eb6514b4997651cd56f13)
(br 137
(br 79
(k 7 12 0x4845eaae52cb796c649196e4cc6694a3edecf60afa2a6735346961b45b0a591a6f214594548472a431d9da4c68a6a90a864864e34535a594b5b88cb95354ad21918712dd2117247a8a60c743e972eda98712dd2111ea29831d9daec49cf6459761ecbb4aea65b8bb25657d77511069b91e8b2de4616e46ba676a3)
(k 8 15 0x2365dbbcaf931a8b94a8a8a2bcbb77851a25cae90409ca559a8e93951a54c84a89de4d48d90952ed11a9a9527185093a7d242469424793aaf242a55d85fa35352a5462b4546a6bba82bd28b212a44097a54a431d0c15e94529642e90a98e839abe42e5498cb1ca49abc3b552bb2869a952cd8e5af92ea343cec24222e32af498509f473294989028723290a4d764ad2114590952ed11a90b942cae54d68b1951c8c4ca322336555442d14a28749db45a9af4469d28ccd4d126aa293b749455563b214983e906931129d1daa15d92112e5faa62fe7691cac509da8ccd546b7))
(k 6 8 0x9f28cbb09f49c5493eaf9a89f13eaf09f43c9eaaed0ab27eca9ac649685e93e85b29534b55124296aa285aa854c6d3b4ad4b1d)))))
(br 142
(br 138
(br 91
(k 6 8 0x93a5f531274bdc73b060a82bd8fc8c4c895438a2c8d465157622ca4af49555cac4d66295c6c4ad164a8994f8a2a37414e57b13)
(br 154
(k 7 14 0xcb2ed1b14e578d75185de1c9730e4bda55f4b50e2c44092256954989c4a8a428d49cec29cb15d88f29295d153751c8c2ed0e49d1caf97a4ccbc27693899232473b4ad4615f375d88771a7c4a902254834889510628d3d4aa44c69393926e9ed042452b313892b15a40a1c32a44feab)
(k 8 14 0x48d1b1399d95919d0e4c850626a30aacee82e32eebe8d12a6b8e65391b23d5e5882bd2240af52b4850ea38a715e53c8453d04b19184ccc4b1978a32d67b246bda2c96a064de464585190abd71cec71caca4902216424e68298aed3ec50a31172b2569f408b113f3f1d52b4bf2ee132b4a95f2af39505ca54ca9c7d3d27b395e9415244393ea395746e4697e249595746e4697ec4abce58a17e7b51c7197651c8d2f14671a7a8988b33ab29f1ca909212278331abe243135ea4d1a4bc4fa5e51d532ab2f55cac558ab95a7b2317b1b3fd447194628e46144674b52351d0e978953944fe82a4af46b95348eaa47c85564dc5dcec55cad3f27)))
(br 132
(br 93
(k 7 12 0x1531974b0914a90239945b1926254a926ebda994f2c25ccde4217a54c7d5553e7f3b1559ba7ea9c8c4bc39c8d7a514a2d2d3f2dd5329f474bd0e5543eaf4af4b497c7d5651551554255564fb8ca8ad22f68b631525bc8cb0a5f5317e2de5a54a8e772b)
(k 8 14 0x2bd0f2b10e4fd2c2bca791a762469dcad3e8b21aa98afa2a4c5293b5392b434810fa10b2b43a556e4ac40a433b4fb8c978aad3e764b53925b534be3e4ec53e770326e81d4d0d09548982a0895a8cfd2171890aa7075542a67ea9c7d379184ba3e6b965184b2d44fa8532e2a27d434d7b58b75467f452a25468a0ad90953511164f9533d42d54a9aca47ce32d26b29ea22fca99ea543eaa22564e54a9656ab0ab9fa5e718b3ac3039d8874ed2f06296e9527e76e30732bcd6719ae2bd7d2b68ea9a762953f97aae564642aea71f17254443ade8a1fca92dd56a9cac4faa65654795a7f3791a8c959529393fa8abe17b272a48fd46a654d264acbed2c95a9751979215442565690b1455aa676cb))
(br 134
(br 91
(k 6 9 0x21c43d2d3306cd4cbed1d2f558af5dcac438bf29d2b558935dc6c5ad46554a9933b5d15352552713)
(k 8 14 0x8b0a945c4ce314a0ca72a4490a9552cb0898997e539971b10ea5a36bb27229f359f9c640ce3a586b5ce3628ce36fc572ca449b26f1c6879585cd1490aa436aaf3549e6624e5ce9f1b52c40d1bb399b3324e12d6349d4f99b8ebe1318da6695aa429561306724ce4327139336f2b29316ccd6a6ab0f6458e3a5857d3571ccd2b558a5c4c45956e31c6bb0af5d9c72ba9a7c9aa7e99a3626e37b188dd24bd3669e52d2b46dae1caa2c64ef18298cd55e5852115e66b064e2ad3f14f559771b23629696cb14a51b8c658cd1e55f2b4396b52c55cacbb10ee34f855a7f034dc29597330d99a8cb54c6d274711f9ca3238eb238e924e426aa771d25822e6cb53c55c6c54cad331464f956e39094b4aca4ea465b4e28d32558c5ae6cbafdf45e99666553b9a3290891a4b8ccdb08a357c4a94a9919671d34b2af26caae632f))
(br 129
(br 85
(br 140
(k 7 13 0x2de4b63e62d4f1ca5cd5d1f3e86fb3cacab92d4292a9a8b3d468b3f0fa668b929cbfb3a3eab91f38ccb17e65ddf162a33f55c5fd9ce657ccc5e55799d7c56b2612b1f4c59a2fc8329d162dee5594a4d1495a8c8c71a56a787dbc94f2bece394954d66347)
(k 8 14 0xa51f452a1ca2a42af25a6ca429712a525312a9214c4c625449c49552caaa92b31b0949514959c939394a54ca4428aaad4561a48a4a9e529f4a89b35590841d551fa0825523514b521366628512da0a622567210a8123ebd12266a56a27110a24285488375550e484fa4c54aaf94f41c51d234beaa133493ecac42aaa5292372cc4a790f1fa89fc8f88538872a44d61ad962155514b211ca52ce42fea258cc4fa3bd0717e47cca2972f9592c8fa576328e97d3c30926af14a874193158d4f0d73b256874aaa43be924854f4ac3065677af3493e8ef4aeaa54ca8d8ca9a5f4f2829ca1caf8f8bcda4e528c28cbf2b6deb0c8cb095a71a9f532fe77a9f471c655e56a7cee6335))
(k 8 14 0x652e506af12b6baaa98a8c19a871ed4e0e6875784ad0ea723e958f643abd161731928b2b22ca2916871ed472307b5384b92b539ec4ad4e4ad5e874590728a295c67b1352a6628751cec528831c6419ed4e20d5e26b553151f29a4ca773151cbc15f1311b8b9d91615abf08b91a5ea7262a308b5391351d4d0207d5894b3b13523676a327697a9dc614abf23e8ca9c8ca8c8c8e6afa28b1262a52268386b20d07a4a62af20e4bd352a662a78da4c9d83d9169da564ae96bd29c25cf695916b12aa98ab5c629cad10e304a72b532554c5a687131677610f645a7753408a5c655513b779c749146a3a5e25e772ba28a592e6b28cafa56832d6a584cc8e569da2d729f))
(br 137
(br 91
(k 6 11 0x10e40a5c992549f12154d02485c65353b2f49dcfc9dcd4b39d2aac868a4e5312f44a97b35262aac8636932d2aba422549fa2aec4293e4095e224834392b08b42c8572a3)
(br 79
(k 8 13 0x2d69b9ec2437b9ba2c53490af66ebb27e9ad2ca59214590a968854b41ce6e9695e6b1c61f6a27725a5ea3d76177513344495a8b4992b1ecbb26a9fa575122d472308b5ea5a4b4bd1ed2b518bd52c71a2d260aa4e55f77af447ac6548552051a77d3447a1d775317a258b92b4bd12ce62b4d62f4f65e4b112b512a2a08c19c914af91a629379adf4349824a9e576505312a73915b2124238d44546428d27290a633511e40aa5263148d15190a73352a5473b)
(k 8 15 0x2bca312a710e5af90e5e9542f66b511394c4bf8d976ef11baf8a8abca35e8a8c869a8d131328cb479028daa41cc814592e4d51e718912bc48aa43994538c7e4857aa55d8a54dce32045f9122f52a7351845a94ad25caf15e28b3552952bb0bd22d8a3948b468ad23e6a54a8d0e14abf0ca3991eaf08f57aec579762f4e538d449c9515e9ca23ce990a343357e0fa6b922bf116cb588bf529392957617e569cc4897e569948f57846c84e5255473506f52d37478ad40aa5273b045a76b1294908e647a6eaf49848916af2a4a2a94205525154a7b14a54a4d764ac57e8a9bac33b0bf5c91e8b13fa888f17c5ed45760ad5e9cb459d9168709539873409ec2eea228b354fe764dc8145a4d4723)))
(k 8 16 0x932aa1ee4e46a6b3b1474dcf6a5848ce5419da7c2a6879d8a911bb3a7f47157245219a91ba8d4d26cb2a62725453590d4dc654c4d692a0b8e7628e8314927666aa3b148951bd8e50959caa2a9b48a9546435314954521b39352a551a9a4e36484272919dbbc9aa92a895190dec4de924ece34de6a38d5190a7c485c66689347ea35391846d4b546d2aba4353152a8c8c21cafa9a468395aacaf9212af350be71957a8d24a8cae461271b52d2b29295c8e8e127692569fd0477a6a9fce49c8b64e55148d2676bb093aaea626ebb2a6a8aae460a99caad371caa4a7e9ab8c4e66a21cb9a4aed239d82e6a32326a54aae56a3))))))
(br 145
(br 138
(br 85
(k 7 12 0x6128c8f35c49b342f63e47ae44f916af09f84a722f63e28e6e4fe7a1aebd1472b8c9c45f95f466b24ad9a155a8cae127f11f5ea4225eb9334af95adc9ba3e4ad3d50937478a346c4fcddae4dd5f350d79e9b12fe6f27)
(br 81
(k 8 14 0x2a268d945dd04b125645a1c95adc89a569f13b58a5e2c52f5be2c56d3227ab99d89da7c9ca749aa3e276f1321a35126b210aab993556ce445ab741898a3cae1250ce993d4c2b6a735e3216e9ab44952f63e26ad12f4578d62deb65dc64e9a18b8b44234b7abc842f5769dcfc56efeb596f9c85ece559a1cd62613fa89a2509cc5e97e911024a93ed717a314b7ab97f9fc4c3f8c62f53e594bd5bae4b28ad9a9655c9214e55717b2f3993aaf958994ec5455e6bdc45ed667b450bd2be56459435948d2c6765da8e24e9135ca2a4e328e64eabcf664c2f6562f5775122c3b8d66b91f3b4f84fcec3992313123092bd2737)
(k 8 14 0xf6a72569f2bc539452aa50c84915789da9c834fa2c3d83fa84438fe992756e2bf435548f10623516872dc7b53843d15093349bc4c398cd4250e2b423ed6adaf6268b1ec5c89920522668a189850ae4bd1dca743cac5b86292c2b398b93349d358f73b4fb8c29e8628abd57d3b13a7b13ab728aa9962273454ea1e26515534dca9a6e3da844fa74b12764f93a589432748893cdc42a724ad161dd3e5ed155e2445794e8712d43913af89cd15379da7d7226ea9a449f8a12be562048f5ed1612bb08dabe6e7189f16f4dd3e5bcec5b9ec57935485535b9374fa2e261074510257cbda28af2466f134257693)))
(br 132
(br 81
(k 8 14 0x20622d948196f414bc9f1169d92b5be2c4396e4f84f9164acad3f3453a25a328eb655d44c54d428eb550f66b922954093f1169da7d1f6113b2fd1f819319091f9f8aec647f2a4b795aac3d95625abb0ee4093a47a2e265063e2ab2112a52aaad198898a735d554aba8f2d95d4cc288d1ec45a769f6283aa761f2b6bca8f87ba939485315293f2e2acc85314e6aa1569dc0cd14fe9b372322966e2853b544a511a4ecf65596e950a5aba8e9ba2c5c6a25ba76a38b79793b9ba7e561474bd8a8f8b750a872b1435d28647ca150e57535e8a514b2f51c27c8d2deaf13464536a2459425bcc40f86ab689fc3cde422868d087a89c445aa3190e6b76884fb169d8b75dc4c3448da898aa18b921d6f2b11a4f8c5a0c644fcde7f45)
(k 8 13 0x10e3da9caf20e8c89995a7c21c7b5391f4dc7b21d5e234a720d3e8b0f621c7b538a92caa68d243a556e10e4c8779dcac43a9a9dc84a5916266560ef2b9dcfd3ee320e8f88b1533b9b8a2aa6d113f3f0f69d917218984fcfc45a772171a4ca0a620bd5650a255835d1525bcb44a94b4d31a62aa3559089f91fa98a590d344c65690d5522276a8a9b43143b2d7453687530af4b50eb895150cb79dcac28493b9a5a2de772109f4ed8aafcfc5788d5394a142a1cac46cdce64091ebda2aec5363226e7f466a2554bf47d37548838b98fa6f5d26f535e85cd7445d144593e8c8612e5533fd44556ae488fea908ba2aaab795897b0a8525545294a8d5642534951734517a54c7ca2aa22c7414bd6e54caca99454fcde7eab))
(br 144
(k 8 13 0x1dc9f5d850b9557271728cd6411a5c9628b0d63e91eabc653e0f2af2c4a51521fa62359027b1191226b23d8a5488f0d647c64ed46a7cb75d8579b25ed153d4d49d90e5448b4ed3e1cc813db9428adea1aae9d9422dd3596ba44884b6a29f206a64787b27e8aed5189ba7caba6e2dca3b59ec519d21474572cec4095fb5b16258ce1ac73204e34dd3e8b03ea051a5baed27130c514b375268a9d8c5545359889b93598abdda062a2d51a2abca2ae63303)
(k 8 13 0x49d3b13157c0ca2854cad3f4d546545271307b93ab24f9275d86bd644295e2557b27559460f693151a2a8c5b563566baa68ab2b4b1a2b3428b7f3959a14572aac9aa8d233113328e6224c525224ee04a8862cad5bb7abf6b0be45aa2d1a2abcac84fa0cab28eba2bc53a7c831164f90ea30fa8fa62aba2ae6061ecb70915e8358f677216ae9f0a927c23d3e85ab9453452b4d55e06b1de8a1ae6e47a7c48aa57abb13d17b45728a2d5c3d93f37958d94e66a282bd3667ea32a2ab93fa58ef344e53d8b72bca3458e54d4274faa191f3f5da4e2719))))
(br 93
(k 7 11 0x12f2334b121a69379a8a6a6b455b896af43a97a5b93f3513e27b315bd36a7130a6a7caba99274c4b9a3851af4874c4b997cac45531b492f24d194552254d4f4c64225eaf24d132565ec568b1b26e4dd535164283a364acb4aaea28a951cb45fa6e439265bc862626e5e95345cac48c862b3b)
(br 85
(k 7 13 0x21b4b24f3b2a68aa5a27654a6aaf90c0c5fca34f612939724cd279a90749cb9a68989730d2ab09456a62a5534cc41d4641a1c54e134f2a68696b8ac9e8e162a9c54b2927a083ee0555a9c26772b13b969452e5218194549d31262b28f64c521a9d345ca634117293d1e1a435534eca9d1c48cd62b1b)
(k 8 14 0x43cec3b8af2b52e1825793a972a6a73d8819cc95a074343cbc2bc1ed4e57cbc90a269f81a0c4d6264550951d0e28e872269f81a2c9da5e4c48aa3e0e73b90abe0652c9aa2c65a9622ab5a2ccb52e6a4d4ef2a69b5308b52e824853329745a6adc9092e11aad2c57e4854311f35234a9578a99cc9d5bcee26083438fab7121a98bd484a99d94510aa2c8606af097a32909f4835794e918da4c2b4af84840a8f2b4ed0e4cd262429121d3110d9a91f46abc43ae6060e648cd48b1eca0a6a45895d3495cd6a69f0f645a564ae9a21e6ab716238a6a4851a5488d4396e28a732049d3dcee26a3))))))
(br 142
(br 94
(br 138
(k 8 15 0xb0aab2b564b0ce491a762b657492369d93b27e26147aad44d395ca45b955ac92326f534ee922dc587129915348cb78f9539ed6491a369dd2682485454d49ba7b5f2af512de720b795a2755227414de52c126e899232dcb5a7d1621d2f292b71229f95891cf469cdc81aaea4cad56514baaaf3d526761a6ab27d5922669a366f1462a2afdccad45a36524a8cf5569dc8c91a369dd1ca8a8290ade7213b8989dd5656b715595a6f2f0d3a9a768d957276abd553795aac95a7e52b90b795a464492b48d320ce49a648911223d3251a8891a6491ae6824ad2311f4ad0b5124741176892924a8b342a65022dc5bd1557246959fd8228f3d17665cec49d569b86f2055951ed32b1534fe6e95c8d2309)
(br 132
(br 145
(k 8 14 0x2a4c5485530b3489825ce825167f19172a285dd14b90c15b952a8aae7e305512feb6d06a71f1126152a2e58a316b928f6154eca544e946507a2d245448111e52a468a9d96111e5cd7745a48b9122a8aacb8983459fc94a8830a82991512dd662454624576699cc2eea26996e81a28a3ac247cb7a2a8cb7ac25b93eb35c82dc5bd15413989f5c8b754502b3161a88a3ae6daa32eea6564a3a7f511415b975494ada8d148c9a65496d464d32a6fe1b359505515b51a2831f3a4b35cdbc308ea2a512a8d846b95159d4d572b28aa08c5ac96317ec2a55450bb45a76c5a494528b590c5a4ab363157579591f30a8530a9513e69abe47d52a51665db16a611a93952ab2ec908c5a0a8e7f37)
(br 157
(k 7 13 0x3ed4493952a323f6314b5311e1ac7d23d564689ea15252955262c0c4a97e9b8bf3e93762937478bab16b9d4d2b8fb4c504c1b48a712652cde420a89cec649aa642a24c1a28a95183eaac3ea04779cc51a3d22bb07d23d224c8872ad6b156a593965494a5548a51bd8acb)
(br 165
(k 7 10 0x2dc5c96f4716f2f127a38d72cea6ab145a9aec97843d1e562a32fa492b26f7b0db69156438c1c5aef572569ed16a6d325a9fabe4fea64fd2ba394f4ae5f032be29493a9881126c124a3aa44b4d465ecb)
(k 8 13 0x1514b5394f49ed7d573f0f62cca5565564953d65cbc4588f53cb355d1c53d3d9794f41e4e28b694b44996f418f852aac5292a9317645a7e6e24d4714e4f5972f18b559973f81d4c3a916baa8ab288b2ae752c256d44de1fc3392e3fe9c3a92a6f11294a1d0232cbf2cd4a58c3e92aa32ec5fb4ca8a42608abdcd63a28a2dce7a2e69251682b35b8a31a61447d2a5476b0f652551b5a048f951b6d64559a6518d99cd6353d66b716e9ea7e2c28148455912b0a46d22cd215c66ea59792f2b4bb1570309f6b98b35cfa2e58ad30974dd3e204a7a4eb95b89795aa4d3d2755ace8e32cbb28c7b21c5d9455cd2d25aacd0566b7091305a64dd769f28a516b2a38cb15b5912a56d1cde34c4ac9d5140842a8a4aacd6e41ccb29cb352aaea72b))))
(br 129
(br 144
(k 7 10 0x1553149e98a46d7c95a269ed4535161a3a2656656b11a65549546a6ac124655561a389f899334be1a2ae565856f1271b2ae7aa927a43452aab2b24652a8f3d5584ba145053d42d5469d14a5438c5555452953eb9)
(br 156
(k 7 15 0x1567188d28e8a910792468e91a644d556a90928b50d09daac3ea8c9f2aa4a52d152238c92c6d530c23e8ca92d156238c4f50e52aad1b54ea246d532bf45a0b64a290e4f53e2aeb228c5464a516325467aab1562ad3b51a1c92a7a9f9188727d23a38548e230d4454d054ab90ab99aae665613a93b9296d53c48ad2abd866a26b332452ac1)
(br 160
(k 7 12 0xb95147294d4952254d44ba94542a9aaf93e2cc3091a51d151b0855d6a2a2ae6462aa47aacaaa348daa6762e4b9d345195229ae689a1499a98b923cb3a3b64479125550e23d5eaf89eaac9fa993da3889254a72c2b3918d32a676c1)
(k 8 12 0x4d439cccb8b133d2664cd3f5f27b532569ea9eaf96b4d6aa47e972f2daa78a2d56561bc93295359ececa7d1c157798f8ab5ce564ad1faa8b96e448983712667b231232476b3d9479585cc8d474588b2cca7a4e9617e7123c892bebb885496c6a7ae447a94389125c94a730e34494e47a1d57591359589ab04b192656a445490d60a1cb99f88f86e91081bbae4a886fb39cca2abe6638cb32c649ab29acfc22cab9f94b2ae669faf8a5aa210ed9546deab5844cd3da8ae4488914c88b234a358951584915cd16461b2c0a444c95ab12669ad8457a9e584992b66696a7f511612ace3566665a4d99a8e39eb068f19))))
(br 134
(br 151
(k 6 9 0x2668da56d92e46c9723650218a44b64b948dc427329549d36128ab0a3252d53a4969948959cb04718e916ec12e451aa6562dca98d9735a465d566721)
(br 163
(k 6 10 0x156c129727296cb13e3d8d927cb7a58b9558c17183e94a48a4d9733182182ab2ec4c94a5cacd6e12e55a6eb338d3e28ce343caca4ac69996654ce3438b35b8af21c912a4e910e48b65271b)
(k 8 15 0x26b3911a9aba42bd1671a668db6452d9669852b2e668daa41824528ad38de43e5ca8d8e5634ce3a58732cc938d8364b39385cacd7b8faae9fd4495a37671226cb8e661a55c557b58d99acccb5a6b1b23659e674baf8999358da56d925645933b3929486a2a90de40951499519ab044e6369995195ae6a6ab07b99a2645913a58594e3958e399dac999bc3065699cd5564ac44e421267194aa4e92e4379269ab06a69f27e28260c4e962e6a0aaca0d2e662834f4cd4b8d887264b92a45cdc561226a296a54a0454d04749335c93354c848d8b355cbb9592b43a26c1b593f26a93d2c1ccb91eed6558af294b9a5ccca4a829ca431baf85997254d45612b2a48a9949d2815044feaa7497254c848f85d9f54e598b389b06a6b7)))
(br 137
(br 91
(k 8 17 0x129173594b46ca53451533909dd1553519165991b4989fae67254cb92a6524fe33510998c97361252272b9a8939272a2ba6c261146499662cd194c92d74952146d92a47110a96952615cd04599262cc7a24cea24e82ac81e6c32d515d21535151416b51516772b15596aa2214b5a2d4e521732d5445cd16328107d519661f52616753103611274574855d5348e561f676a312e4facd722a6814a51b54c84485265d869a5c993e87d5992ac1)
(br 79
(k 7 11 0x13726e7b2429aa7e8b26ebb12e9fa6b4b08b399c61ec5167ebb22c56d2d1e3a53916254c84c19b939272a3256b35cc8ca08b92a6422d68b52cbb9c93725d4b948b326abb60d4c2a4e92e642146b90e6c19c96b15293296533b)
(br 157
(k 7 10 0xa308a3c8a3b59bc245525a8911cd46811b22a64335146909b274a941bd5e5d9213653914d586429c98c6c9ed47230f2399352b4d6659a6205292c4e93057648490a738709c40a469a94c54a52748ad5c9214fd356cdc4629a69ad15468713f6c8af3a494ac5de242d93a49caa290ac42467294a42ad1d2a3468306c290ba490aa2d99a94b5bd6120423d5f1b2433710e23cad5792152ca55293)
(k 8 14 0xb527244c844a6bea88994e66ac126abd859d4535459514d696122b38db649c93746860d05614866ae91214a5763d88f2051bb39162051ba8aa45c8a35796631e1fa8c399021fd72b3958b3a589f95fb5a56a3458398d6af0a50fa52a048c9ccb995a8c4895e54d3f4aca52bc9151a2c5888f74aecde484a93a454b04465215d8bb45abc2b4364ada2994814593928b195da8d0e2bc22d2b398a52549940840ddd1eb333e358a940aec58a6e264d93987740a8cf62bcb30e6518a3bd9ec399028b17e23d5f4b0ad4791940aed2723))))
(k 8 15 0x296a9b4ca329634d4ba9b8c23eb92651622cde1ac8b4388b1ed4e0f721698549457488f46c8160a1c589527b5d8358911ec87c5a2c5ccacbb51c8c306466588f03b1f52d43abc23535438f6a77184d68a872732351cec91a526c4ad273499095348c4d6472112191a15d21fd274652d25a850759ca446991a93c857228c1c48f4f52b46e42949359cd4c90a7245a4a9dc8d522346995391a3c9727e959931d4e34eea68711e44949909238ca7291135a9a46af60aac0e39aa7f47a58a94d4ab8d95f4d49ca5290b4c9ca422a652cb07d65c6ea626e58abcab2ec4889177abe8d1763a58335236a99d8bb0ab9ca8b19146d9077a4a6aa9b049a88b1d6bf2191a4ca39374fea6364b9a59414a4b9182bb9d94b4b53913762a6b212722a64221d82ab2929a94790aec5591e4ed72a39189ad4cbb0b991a8e569f))))))
(br 138
(k 7 13 0x811965ba2491212992d44a9662cc57cdc4f9667346c5fa04da309225644ee6f499093735c5b956bf0aba9a8e97b2e62b111e3b90952444a5226e932140897a469312b3e9224daac8dadd6648c4d97713077aba06a4cad3ec11664f9232dd7e27c40923a4acd82b9)
(br 129
(k 8 14 0x5455f54c43d1d2f132bf15a4c92f658a52657e22497a469927d8b0912355a425a9216282553590aad7ea925e26d7e16b4923655cae42132c532cbf98ac423cacabe7f0e3510ea8d2a49da6d56262a7a3eab439070eb2b4f8a327298a7d8a22cafa77094b4a9106364a955c8d7eb90b127691a64f61c5352349b13b2ab5f4d89b699399a9b44948546a6a51c95ced366326a215368126a9290aa9558b12644d9252155226d02ab4391f2375f15622761478a78dcec23e0e8fc8c8da3f2f091c58af29ca641a275349855937070672a56b51d572b44d3ec1)
(br 137
(k 8 14 0x14b2c446a6a2c6a2cb2ec9aaa2206422be1a54b041c4c158642958c12a51a242a94ad4a4ad320ad58642b10a990a7e2e656a525699438589832116295182a949cec478de31abe9d90e2af211735146921528358d73dacc5ca8d3226454aec54b0527231364597615eb2c3535a58c52e4bb306462ec499295db06a69f1722e50e4c921948bd97ba7a6cbb0bf49a7e9ad2c60c6ebe4acc525290afc4989f4db04d3b594517e95952b99d8b913242a3e96acc46d82932eea6b7)
(br 131
(k 6 8 0x4d4126a95dcec27d764ec83276a31835355cac2c7474395654d271b0a95f9824ac54983495d9491b32b4d54723)
(br 132
(k 8 17 0x1cc3999cab9fc22d125d8ce22cb30fcfe4be9c2554647d665721c9f099314c12e5665252d69976b709f5997665cbc5d896afcbb519494b5a6172d90ca409b3575252d59d1c2eccb9794993842aac9f24e6e2644a5665dadc6092d4dd665da7c35d725b9762ab1f60996ab95d4c1832f4f896acd53559455d95712da3cac95d4caba8b49698a524ca9aad974b0915d848982bb2929eb2e4232c21d4a5baec2b52aab9588f2ecab54cec608c1242bf55848caca4a77375d91f17e5c9772b5182faa26307b5293e499d43aaa2ab1519f937a9951a4a656723)
(k 7 12 0x156a913747d8226e93aad4710e49cbd974b04dcbd262a2c112e47a3eb9558c14f8a526d6e30455aa5a626cb5294994bc4cad6a9a5e9365cccab9965cd556ca3e5b9754854597859d5c27d66d910ecba389927cb7196aba9cac4c947439514c4c128ea9932cb17685152af558852bd6e245670b5a6c8f3656555d3c97cdc4ca5e296a6cb2ed271b)))))))
(br 138
(br 157
(k 7 10 0x1494db045aa84a4ac40ce9b13681558b56984daad7f030f6a99394c56281823d96b190a2c5243896e93a86425045babd27608a350c24557272de12272a35caf46596e15395ac6624ac9baf612272a4ac4a4a864295)
(br 145
(k 8 12 0x4fae45d97e525736d0e9a4a829ca5213ea313e55acd73631422cd725d8995f8a1acc95a7d821b4a31024ad231917651d0c28e563d916559fd7b09242ae8bba98b322c5caa6bb9f894d8490d7469926458bd5dd45559b8bb4fd51183539a8c117ab9a0c4c50962166c12fcbb292af937a88bb28e86bd848b513e49b0494af4bf252bb8984997627d56c15789f2baa4b04819debf2869ca52bd5cd1427ca7ad89f5d88caf54646457cdd5727)
(k 8 13 0x5cc6c57a4f354a49a894af63617b374a49fa6f3515b2ed7a69d0c9ac0d3f5f24e95a362d74523f434ad1b9a89f2ed4346e82b716e4f9214e55e15e9327d2213e7d12b5e893348fb0913ea18bd8dabcb994884a445ca0640d8269a7c2e636ab0bb89a36b7a0d4c32e861f493a44b926ca19062c48d69a1c26cb52eda649d825ea7c2f4fa4393617ab35cade56304bd1365c93757aac3066257972878188340c5ca4eab2de374716b3d996132c132d3617a96aed5b26c5c95e4dc0c4a97a40d3f438849aeb349b2e862d2a2aec49b2ea62e69bb04bb132508a1b0899a8af45e97698a444693ed730643a524c5329b0d72dd665d8b35eae656126cb1365c95e93b045caf6372f)))
(br 132
(br 145
(br 89
(k 7 12 0x8f12295083958afa5a944dd47a988328e5e2d72f358afa5a64488d6a590a578b95c499a4a34286a28c8bf529495443991ec52a5194c8bf4651a7b1322658a46a322648d10b19316fa50c328eec54648d3a85ea44812e45cb646c90a99a89291dc949fc4c9c48d50a7c29337b095a0ff539587d468b92fc9fd245c97f374c6a25488559632ab1825457e4845ea7e90a457693)
(k 8 12 0x1cd8a9f17aaf11abf03db154e578995fa0c0733b91ebd3053e1829f21d4ed309dcdda66097e931b24c94a27e9f54c8f1162bd3f45628a51ec935f87b25ead25e3d9d49f143a28ea408e647a457aa308ccadb2235212de9f2a5825048d153494fc3da8240cd92151b2b4857e285532caa291910d0426e95dd545a0acaa99ec2860e2a656255459ba7d7aab12a4f8b2aab2b17b3f4889fa7cbda289faa49f12250af546315752834912a4c52b508c560d7454cb44a94b4d17a245164fd1642bb))
(br 157
(k 7 12 0x8d5d9462eca34389d5bcac5d95a95cc45187b17a932dda617a5b9532b256a6a72d355c7c294b7a2aa65048d54d5629b71488ab54d3d53497aa7455692f4dca9a8a979534b5459be6ca99539bdc4a29562aea72b5d89ea8a8d5de8f2127a5d95a4e595256b1e152d4f54a4ac69a86bda292b2a6ab290a33d90e5b9a6658bb26ea4a56d326f6312bc5a52a319695d4d5727)
(br 163
(k 7 11 0x62983210525828312d5f96e49d7aa31825ed4d5617aa31af532e65fd0d76264bd1369f129464be4d8bd64d31a7adc6b8b92dcbf4d8b954e9eab59cac12a52aae569789f2ae6e4ad378c945556525f54b4a447d4e4ed3)
(br 151
(k 8 12 0x25a35e92bb13e59a6d5b176b1a734b2b6a5973595494b5775316b26e72b1c0c518f6438a98de43d8d392b53252cad25293d8ca5ce54a5253f2423faa35314a3a8711fc9b50aa34349b2c5694a699764d8c515abd2e4bb518cb0a565a9c9b28c6291a529195eacc4694abb3d852b4ca71729b0ad5ea8c5eaed0e17ad328c318d758d7a46532949294dacc5ea92bb4f8c1314b1a9ebd28a29652d317aa4aed6f2b)
(k 8 16 0x60d7334c208db655144aacaa28a32ccd32b8a136edcbeac77541d4927f0352c5d9825e92769a0655d7c958bb9693d4ae429392d28b212ab1f4992d4852714a2fb1fba951a2aab2b55d4c2f53e5d9a614a4daaca4a7489956b91735e9b296d14b8889434b95157a53d2755d4e56b7127a58609769faf85ca8b135b865c7d2d1772112790a7c69a5a908ad996d393aac89adea74d28aaaa962ab131a627ca2d06576b5b89f16f4328b4baf8d92bc7d25634c9ecaf0a32f2aa513e5b976544ab659a616f4b95d14659a62dcab95d56a729)))))
(br 134
(br 163
(k 7 12 0x2ac55d3c4d96e2855731514a2a4e97893aac87a5822e4e87a1b2c98a8b03153aca9e2a290a968a2a3592a2a0d14a8d3d7215665d4559938c113ed998cac5d8de32c9b2c6a1aed0e2ceadd8c4e489364b92295bb1d145e976505734f49d565156f1b)
(k 8 14 0x116a8cd44e95341152a589f99ca490d14286569493346e9ab9242949399ac9caaa524cd3f49e6a4d6ca4a51a52c2f69e98c6c5ca8a98cce820949dc89586962f51626294d8d554dc4c2431359ab634c8cace965585cd35351825cca537334fd7c5c494aeca0d5626555414d6364e66627cb9133a0a6b452a294a6b27b597149c4dccd3924e99a3755afadca492b9c94f5152790a62242d72bcb94c68246d2b273274c4af9a8d317298cae520a994a42d7236af26a2ee531314224583314989ca632b26695c8490a5741257350d74c65630627294f87d142a517699a36af0a0accab95ae56f532325f672aca4224c9f23699b089d236a9a09210a190d154a4cc8189b8d9774f27252aaa5dd155e4ac95adc832068da6ca32ed72284bb46ca18f6cb9384f926c12324ad8299256a1050a7cb795ae6632f))
(br 129
(k 7 13 0x6cd45392a2b92bc6295e529733114d516364fa475f2ea0b9a0d55b2554adb4a8a2e45cc8c55c6e733b23f2f1264f84395634d263153f314882ae8f31047aad826297f3b4d85a8c532d226c8c5508a3b2cc52fd634524697a8f3117a6297f3b5285eced2313b608ab28a91589533910ead17a9f1964ed825ed1d5f2113e5793614b4728a9f908a3ac66227c5fcc49dce5732d)
(br 131
(k 7 11 0x9aa92bb28c9f246ab2929aa9eacd1c26a9faf91336451656a4ae646314d72b35514655cacd9173399d923a3cb489a8a52460973399d93b4fd494d6be364b9172c1a3c945c8ab60976246a318250aec3da4632ea6930f6a9aad7a1b242af52b4587b0a52357687176932369191b99a56ab548a32ac60aed3f29)
(br 79
(k 8 14 0x465314840bd93c868ab085daaf219bd049bcd426e66494a551696176a5af6ba302c1284bd1772d9a849af48b26cbb90ca4a289d2d745a0a6a52cd316b57aaec194adc4a57a4a5422632b4fd21ab9214a65a5bd571292dd2c9095f55d3fa5957ad9acab9574dcb655cd72b03e258ee9e9ed6617262cb4af252bd51894a6eb323c509295e929609dd7623cbb040c852257b0527231415e9976289eb1662166519ec8b4ac9b8ee5991ebb908a08a9908a92d542bd1262bcb95db065353)
(br 145
(k 7 11 0x22cb792d9f8d6122aa9dc7fa5895ac494a329923290a34f6b31624694129490ac48d438a92948cac48ca34f6bb2563a9222b4bb2822ba949915ab1234de2945725656976b12350e28a731772917648a049d3da8c5692252d3b1ecb12657e1c51923490a525eaa57627f2508d5dc858293)
(k 8 13 0x14d1558dcd44d4bdaa9772926a9f9355691b514a091b295d9354b529aad7c77a5a4d55a4b54d4d4aba832995dac4d596aa941535315d8d71760ad6c922cb6bcd454d36422eccb056c8596296d7296ad5eb645d97aa12425eb045daa6522cd552ec56c8420eaa22d5a53d57958c15dca56f53146be8f2928d328dae2f6aa4852914254a948d0a990ac5762c49725254aec9b1024ea52a3958bb1771b06958d8458d142c50277952584c1365455ea57252aa958a9256b12e5772d0bbbb895a968246ca50e252274b94a54622c954dcacad242988a994aed6e304e912149454ca57a163215fb5ca98bd56489588a9c69ae1a477953532365292ab435e429126a5e8acc85624c5292be9bc8542609211af2954aed273b))))))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x40080c000000000000000000000000000, 0x1ff210000200000000000000000000000) ∧
    ClosedState 0 238 (0x80c000000000000000000000000000, 0x25ff210000000000000000000000000000) ∧
    ClosedState 0 238 (0x100000050004004000010000000000000000000, 0x100a1119140111100000000000000000000) :=
  ⟨(br 85
(br 133
(br 159
(k 8 14 0xc928ac131c9ea82c4aaea1af43ea2b2f14f29e9e9cd921cc8756ca49d8a1b24c7306aea4c84bfaea4ecbd8c8bd5262a22a58d26422f44394e5ba0c75153c59064cb261331192324e625499212bd2a244aa4b13e8a393b83849ced4e2253d4bb2453afca3a0e4baf439ac624e76c7488a3a46bd10a50d1654afcc743c7422d1e5fc45a0cde2aab1a4448a0c9eab49ab9476ab29ad9c569ca8ee1d0e2b264ca5354860e1327d2858ec311597884a8ac92b65230e423a5294843a6922dd553a69f3b8e88ed94484e64769f3b284649074998a6c619a255d4364885192912a4a8cec68cf5318e8d15264615a2159309146e5274a9948d110ac92a442a8642a5)
(br 138
(k 6 8 0x17a6327ad14a44a57a63b5c53e5e2aaa1a1b0c3a4b13467a2f6531d14f5949f14681ac775a3849943651224faf65e0b768d9494af468d268731)
(br 144
(k 8 14 0x244a91524898f09192638b12fcc74894f54d44399224db0434449a961216291294a94585d1228560852c245296254a2c4893661b043f6910a68962548a5344b12a464a5244952a110a4b952430a14292e31a884bcec42ca4b728e3983a9747349b1c48afc52b0e12253092771d12642a94b12dc49a46c7212bf2768494258b0d1661048d0c56982699d8a4b24c14282152348b1cb14993b50b9412241b04bf126c7848bf52889244b1618a92c63a8d1314758e5f986a3)
(br 132
(k 8 15 0x28ab1d1ca2aa343151a9a96c4839b448f0e661a9461d56ae1834554e863069b1f063d8d47555225454b5683592653b2448afc54922bd30ca3b1c5070abdaa7578ecec5396ea3947638b4d85552c2aaebcc2aa77f17b4fab9532af3b52d4753e7a53cb72fcc31594eeaea38bd3069f8b14b556ae2dd3b536d36f2d251d7a60d4e8725276a5a9e5fd755363e54c27e76a9a8769287458b8a9dbc51aa2a5d1ca8a974f92cc48194624463ab463a7440a8ec1318a3262930a998a8650c949d90f1f12717688c913d6495aa3c94b195a64c5d4b2f2b65454ba186b96f43b786097a6b97735cc3b88bd306a74317a499c6bdabaa9cec6b9864dd2eae55c325c651d2c5b6a2a5a8ac28bdb8aa743a794b28b4324ca330e5f29)
(k 6 13 0x5052351282a90a92764a9794a123512a63b3b1165a54b26d82182304bf538bf4392e2758e910a927592a526ea3311572b8c143b0ca4a824ed358c9434be523244d9871917e5293661cc60745)))))
(br 145
(br 82
(k 6 11 0x13d10329152768874e8852754f03192889d2a290a728c94e92954cfc538a994c9c429da1a4539ec8d30e5321)
(br 87
(k 8 14 0x2235d4ec9c60cfd1513a8ace460d4793a7e4fd3d3b52938e7230454cfd272ddeca8abaa391f51d0e23b3723ea3a1cd79f898ac49d9396f286b7cf49f97dc6d1c54adea3bb476a7a9d13a76a4ce39c9391af198aa442751522a9fac63247d193469228ec93067228eb12749347ce3988a12c59f1ca64a726bdac6b8d7a1a0f5194d144c942688d158a8c5095221d371925f982a78d12fcc1ae949aad1c3e912244c18ca9254d456224c892c464a84a9152c1768b1284aca72c116e60dae2a27c4348f44b04769c6a114f34a8a1b4fab12a65321)
(br 142
(k 6 11 0x8513b90a7e9134499152244a9a8c7c519455443268e24e7aa8ce5224dd0749c87272a89f5522ab470d749d4642b11272a2718e99dd15222fcc7256721169fd1d51122d11223fac642a71496896315)
(br 107
(k 7 11 0x232b129d224293b271ca3251909321d8e9d396a250d5913da4b251913b29a2cfc24c69aa224e7eb113f6498ea7488a1252934ece44e85ec4522225114a542464a327563151514a59229d29508a8d249328d6321)
(k 8 16 0xb12c65f9ca2c4a7a289d47ca717eb1a8c0c7685ec64bf589474dd3b21dc6277474bd4f39276508e35454e7694958c849891529321a79154f4e39788365cb7b2e6b9f851cfe3e47cb5cbccbb0294d3d3fc3894a736f1f453e2a751114a6deada3e9d11547ed6aaa527f6386b192b1c7cb193f6f1732ccc73f8ae3253171adf7b28a9f863af67290daca28a19ca435b4ee6e13a9ece51522a58c862e564bdaff3b10a949632183b0c27d7a4ea2a3249ca32bd28e35ced625448527b3b2854e5448522aa125250dda8a8bd2853b58d6c60932509626b2527691545aa2428b15e9fd860fab1274a720e51f262c6fa2f8baac6a253af48a962304a918e9d9489d3054ea113a53a140d6b1ad93d50e8e5f4ad53ced0f27)))))
(br 129
(br 157
(k 7 13 0x4951d5e492d9592972322be3a4652123290dbc84a3292d96ee871924890a4653aa724a425458ca433723212257a1ca78e8c92fe424652110e53aaf1d58d442a454ce64a29ebcce4449929ca92ad90bb415eb11354c536a78c83d91aed15eb12624d94aa7908b32f4578ae43ac46497a63a9e3b4704fcc5358c9492b49f928a72c63b3d)
(br 151
(k 7 14 0x5047d2fc930c668cdca3d0ca3a9cb58b388a4b3d2c65250e5dd6321ed631c7c53a3e9e868b42344c141933154948ac849ec7d224854738c5fc553d4dcc44868e2b489193454c63e9ea944549d6390ec30bd30d124c8bf112bd6889114348d1c50cc72468ea72a31f64893225522a2c94e44b9464893f54cc4a8c85631d)
(k 8 15 0x316bbac73130d4b0a729a872bc63b5763988c721caf9ea6b470c5b466215f7338c60a0e7a9ad4c8f91f55c8729e6217a64a5c47d628729e3a22a9ee0cb5a1d865dcc3115c58c9719369722a9e9778fa1c1068726e623263aa7a98bd4e54514e438549b56928d4557aa628a87b1a97311664c5395e93964c768f3f13e4f4ae63890ac51547eee29e84c942f5257196218e938acc46099261a631fa99210fa58539488c131d37311212b931455211babca5a3cdc8f88ecff0e486ce5bd154751f23b871154f63b6743847d931d538af4e535068d46624f6132526e55e8b1f1a25f96210e58d451f64c76a610990abc5e9a2304d190cc45997a14e55d633964c768f43)))
(br 97
(br 157
(k 7 11 0x4f43b4b19ba7a430a1769294f53a50d626b1194491950dda9e93d50d635b10a4e9459ec5c359292c6b660d5b38e7e56e7307035ab7294e843a7a6093a6b27f5b58891275c72f057a45459b9174398e22458d4422522c118e48a75459386aa454535c275532f53548889a2a1cc79f89390e8909121512d7122244e32e8e624e9144ab6431f)
(k 8 14 0xadc9d172b72f0d74feae8ba4f1f26292a6e8f9394fe5e10f1f13a8aa8a2748584c5c8b90f2fa98aba6a9ba431710f2fadb8c4f52935ab68b92755d5345e3e47e5e4dc874bdc74b13a589210b172a3b833595721258af4fe55c58af6b628b290c971963212b7274760e5955b26b152b73d8b91538c58af471a854997890dc48325290b5c9fb251d2529fa4e8a994544ca475124fdd2a088990dcc7685721c7f18275274e650529b291715c9b84747483939bc2ba2e20e4e7f1094a52193a2e8f1824ea1d12ad29611657aba2e43b8c324e93076a588d749ed6a5cf63f43))
(br 105
(k 7 11 0x93a3e8923a4453b93a1c9b22a7d29288a764448528f3b8b94b2144a53a53cee4e2a452a7e93a42918facc93a2a9488a9f6621125467e4c5279ca462247d2723b156889324e1fc938fa44282ad24a918f852c7d299788523e9193a2612131589f49492984a2552bd15350d22444854391f23f4b1934957a1d48b4950b438492f4e48ba5e8fa46622874710aa745c568a74253148c7c9ccbe76c1)
(k 8 13 0x514648c9a1c7449529474bd9c88eb24bd9fcec276723462a39642485391ca4ecc536245152772119258d163a5295b12642d0c2353a21d533b049cc539aba224c5375091d54c9f9db249e96ed184c5c1d4ad2c5a252d43137a9a3b631424dcd2529374892ca5a86870daa29233b0d23da63212a634a3a4753112f3b488914ed4b3f648852a5155ec7cb194572852d925fc85154e6a22fd3a29e7e324d127f3b4d87f0a7a8a7e9128e3a4fd4b2f))))))
(br 77
(br 133
(br 80
(k 7 14 0x13ec9129648d563aa44f9da6ab043586d449314e85d27c6a93b4f5683cc854a43d46c3071ca49d619121fc94a2d3eb128a87931c5839c854543c9d21ec725ca3a48c7344c136860cc53226292a528525ca3419134ec94d1460cc666b7)
(br 157
(k 8 15 0xed2fc479d26bab43d9da6aa9c3b926a48c142adca515a548539525b24c849df3a2b4a7294d21925faa491a4e44425335ccb65f87b21cb74b93187e9c4ccf64997e769aa3a4d7569194a5254bced3554e4a54543d3f13a60ccd6f6525217e9d7492516261ca45b986e354cd53e95319ab1304a9a66bf2dcc39889d355536bd3c21e931ecad3054e25c68c3d6e73162548bf30dd22c442adcc33e91e485ae890cd345626098619a68ac4c12dcc328a81a420ba58a91cc8b1a26698660d7c99dccde4a5731539491f4b2d88f515534a61e9f)
(k 8 13 0x54b24d51a24a53247494a63336490d1f4d744adc58d5b9893529e4fcc696183314d68e4d67e435552434f29f312637f15398c954d99898c8484a632597c0c528c9304609ed4e4b87b30d8e27a9f0f6334d14fac4ad1523db1c418e671a2627666b70ba3569e4fb0cee1ec64a7cc310d28a2e6a8d13eadd0b57098aa4ad648ad2a58e2c4a56192f5f856b244c95a54b1c41c895894ac324284afcd223a6b8b12a662c91625194ac313ab73b8c31524855ac905d4348952afc4c592b742d2498a4274a120cc5b43d4e16d0f0fe669a29f2256226286b249294a4299a68a7c6a8ba86b1d5209d64b5ce923d5a4848eccc4298e5b09942a0c2769ea3a670f5b85b94a851fc58a4486a757e93)))
(br 153
(br 97
(k 7 13 0x1e4852756e4a5314854a56b244e91e11317a4895514e323c49a069d8ca42192a4d947193b3953e6214f3bd5d494ee52b108aa3ea68689121515a2a52e91153b485ab9293b48910a9d9d89d81b044a53a4491713b3913b294c5922251574894a629d58894a7cad10ac92ea60ce642a1)
(k 8 14 0xa72ae5fc4ce324ed318e93acc538a79d887a9e8e69a2659a4c28562528e344d922765099c971dcde0835494ac71dc81a9d272f09d26345589aa52849abc868e6bf898b1718d513b24ca19cac4a559c5c4293a4ee5e27441a97572961ab6755ed68ba76af1294c5928513a3698e87a4c4c53a8a8c93567260a862624c6a982a159adc5686d2a4668d2915895e25e855b94b10a49942b755c55e629cc5c6889cac68a305aa55e533b2772f8983ea62b1305a651ca74dc54d479bb344c66e53b060611749e76b102dced0358a6490a85669f))
(br 137
(k 8 15 0x294a129661894d5d0721ea69f0bbce6969fadc16eb5ce6af17139b5cbcb0af259529544fa294a9988b12a51e28a9cca52f50cec978979d9294d52f28a9fcedc78315f66e7e2c4e3a590f0dea5cfd6e4a4e35dd274f8a5cf62e65c4bead9b1c663dae5e43c9491e6aac494a7a9d3b425d6e5789f54b8c2dd2f839d9ac9aa5e4bc2a6633d4e89ccc49ccd49fcbc4f966aa8c347cf498a5f515892f4d4a9c9dda55c9aa5ea18a8276caa1273110995ba5f5727255e1f3b94d6ca5a9ea98b13b62e1dacdc0c85444a1978a9ac4b330d3e7f29e31ea62635f9f8a8ac4ed10e63c548aa73299790726b4f4fd2fcd841e5298a6b532729ad3c4a6728acbed64d4b2a2243e9f292728a9579fcbeb641c9fdcd5f1224f9666f2fc63a3a98c3e7693)
(br 157
(k 8 13 0x26f1928a6a91f1d14ea793e44c844793aa29aa1114fc866e43d4f4712f344bf58cf431cbf9098324ca792bb445d4528b514085f5459ca9f474e95b29c5fa4d271272f948b3769292c4ad2cd4a51d3d4a5aad314e24aa929c63accf64388ca4252b345495ac94f824d8f39838abc845b96669d145bce62e1532547456a3b2118e252b166ce43796f3f97b8c8ca8a9b91e53c8913a47ac67a27435e0c4653a9324293d6dda43d0713f2f06b97a0f832428388523cc716250a761e9320e97d6e524e42d9219bc5ca5cbdc6c3)
(br 129
(k 7 14 0x4fd2c2949318264a7e623263b471317687f26b5b8aa7a2435f54c58d1d2645419ab18c866ac64292d7c484a56691164d1c45663534fcdc56d474991d26b154f5873f22a588a54e81be5c9c9928e93e79344d665c79294d1498c724337a389327d4e1ab1d4851113e58d553592653bb441abee326f15c590910d438669a6b12ccc14fcc4719631dcd844563511314fb8c1073190d1e972f)
(k 8 12 0x5254728f070a766d5b4fc9c989da9e898a74d5a3c5c5ad5bb2aae595574289ccc622a4cbc445534f9868393d8b8851871197d2c29586142c32a69f9ba8e2844a6b64a525476a6932964c498a535b52e8e515154951da9a7c2f7539b925484accc696c38785bcc5350b5da4e598a6b47212878c3bdad7372425954755e629ad6c588b16193159d4e2e55ca1445154fc8ea2a9fd4c988c33362a4c5639c9319fd6c5458652662514cd292abcc6729fd2e5ee3))))))
(br 165
(br 97
(br 61
(k 8 13 0xa528c6fd174596e244c957946244772f48b5084e532af212a50f242916a128e52891462a6574ed339b8b32247d28c448faa5286525bc7d45c465227299b6511f4cd223c8fe45a2443ea29498545e7b3947ac460a7230465a28496eeaf0cb3b4ce6e58477224a528e5263bb4afa5e93a6623d0d25e8bcdc799c8894dc44a3e1266850b5d554e423d5e245424a54ac990b149c9394c9424e49ecc4a7a73295889398c9e93c9c9b44e51e3eac43e91e41a9450a8a9ca66b7649274cd1122250ce42de7b31608c9192e51db398c96f1fd5b1259da07651164aa24adce6129d)
(br 69
(k 8 13 0x8540c245671126a2249d9294991a630b1829c90da2815eef034ee6e2958e244892853aed2422733d14a772251e8682254f92ddd430cdc1cee6e273114253ac51774ee7257e1219260c84abc2456cfe162dc8731e461429d3142b5ca89938a49945093c85d5e1f2911e63a8a5ccad252772233d466ca16e774661a43d4521cb745e4632511284af0a248e86ad6fd8f0af2968b1727e90a1eb744c7c5dd3b81a862b4890cd52942579490347c4ac44a14e917223652329ece4485295299291a228947ac43b8bbc8c9ca1eb1212ad43888a94a16390b43d1f23e7731eae60d6b044acb832bc7e6ee3)
(br 133
(k 7 12 0xa5264c7334424c12f54251455d0b2952832d14d52af295693a83242868609950da28d759c60b3e74d5e5240d3a9f063ab582425324850950929122e358a1c545294c521122e9113095285e9dc895096548c9f0c91fca63189125a255a1223fa25628f11e23cd5ab86a9dd6e638bba3d0ea3)
(br 45
(k 7 12 0x26e575dd1712a4cadc53d3533542434d50ce5794256b8d22424b115e893153287162254a2a1a71a45667f08917ae35090d354e31c6a11c6955786aa2494bb4e356a0c919922be222154528697aa7370893f95e50d0b29769213344ee6e9162a7c1958a195624346535512a3)
(br 37
(k 8 13 0x10d48b141261a8938c8988921666b71333b8c6334af35835a2442c34449944890a57768909aa60d5b4ce6e916289ba4433a15c69f13e638c7318bea3119445094894215c568a148c5ce32be4fca51249d5735c0f2863e95ca1ddc91a6689a1f5f588791d25261290a458a8f057509222458a47c47c92328af2925345122d54483547d42adcc71ddc6831c64a4d538d5a48c31a2450caebbac449d372baee8bab51e2132938c71a9471ab53e23d467f)
(k 8 15 0x774cadc93a2e224951c631909304ea91264ee32464a644a8774498a91438911829508943a7506af1da628953facc4a9325b9191f490b8c4893b454a50e274fe161a8a52adb5ca1c9d1719288d9490aee6ba2e9a99288ce49191788a251eb108f17a87718831b4bd448911628f272b713533522873ba841929133521a8ab643c5bc8d2f718af2dcc5192e39e92115e50b266619a3c92357a2432aae9d1fe521294491ac11fc791774be6ea2a449d76a7c3284c942c53b4b13b90913e87c4512264b18c9855bd433567aa3))))))
(br 89
(k 8 15 0x6694aa749c49ccd5897a52d1c329022b9c62449718c3052266a3d621227d204836284191e8553881a6747267534bcb61c699d1c2f5ae93c8c6bcbcd6123474cc40e8e9bb8cc50fa3191ea71223e90a51d273392e478ec4cd225398a5b081669aa1e48d1f57a6b9da7c47d3b294cd91a6647d3b22e26b71322928f982d7335622bdaa2234f5853d529272c29ed1d7a49c53d7c5851915f3d919a699d1cb9ac244e7b534f913122d7294a3b346099a6a8c752a742bccd2964681a9c4f68e4f6aa9cb14bb9194f68eed9d91f294cd4cd135b91f28ed30a7a7a77034ce5e7b24e909474f6728992728f39486464e42c59b194866717)
(br 105
(k 8 12 0xbd14aa70d6af0a714f2791841c9ea64ce8e40c854465e51c91a5e9394c3b92e51d454a4d53192e7648c629633b45a7c418528ec831ac8b18d2e13b3b22d3f1710a4b95e418c520eaf28dc63f8e314c8328c41abe8e48c42c9d075384c97a8b8ed28abd3568eaf35853b043bb15168704aac49d9da5e14ac529281a220bd333bac4c1ab6a3a66435293faf53e24e84af54614594a249c90d4a64284b14d125252b355e7b)
(br 81
(k 7 11 0x11f41c5ec0c35c71939adddc87a669cdae26b70bd87a6e4c5352eeb72de3fd4e2644e6628ec52f6069f0cd21c5ea7e072f2669f85157a91988c5252bd8491f344c7262a292984af54a21d572851f2ae8fa94b29478fadd9b0b1522be42274a94e48894254c858a2958e2948ca455d514e510e628919895f395e88728aa52ca28485a4a3ed728a9ca42af5b903252af2331f10a4663eb72959b23)
(br 113
(k 8 14 0x43ab425a9e9d97753d3b9183c95acd43a9ca394e122bd314ee246a396c6292d0eaf12290a8a978c553d1328f3b858335624c57a91214569fcaf25a7c258b6b70bd43889a5c84a1d6e0c9205239db344e8c548c4c439099d9032862640d3144d6244c76c258aa92dc999ca2447f89af53e0ee5bc8c9099a5e892cee0e20eabcee264e533486469f17a89a3e839394864687579ac2f69e29caf918a59785e95ac719aa7438bd3145390e569315e98a5792c5e9ad3e21c6898a43c2491abca55ba0c638a714eaf91864a9cc743848d62cd12950a06429135888556b2428616a393991b153e8b)
(k 7 12 0x161514928f72f19b23a78a50f7236b8a3952c92b4bd43a9c9790ec70a735c35cf643d1e46af13351d9251ca56690b3b57a29d7755cd751d8a9f0630a5a79ae8348d4e27f130ee4a50a8348d6e10691a26a11135b992854ed3e44d8e10e51e46af0a52b8a2cecf62be46276c943a9c51d0b64856c2cb16693b277214c52362a7e068b))))))
(br 157
(br 89
(br 69
(k 7 10 0x50435cf68d11a4e4f69924e49a2e24d171ed9a14e7b45cfab10f6d518e31d2627490b14cd31cf63362ea514a4e54543e26b7088a4488a331f13560943294e9375145156e9ba4f2923d62304b12849ea45da2458ac3)
(br 61
(k 8 13 0x40a7452874a33514253a27672295ca9908995e99769391aed52dced4e93340d4ec106bc65114e91162888b14935e8e33a47193b115290935c46d1c90c3d3913b1976a44bea5e33986668a3a2ee329274a32812328f488d312647b3417dc64650247a44f24c5295153949c939268fccc6b8cd33c0d3ab10ce4693a4788123d221a6a896c6940cfa2bdda475aa1f56e1230921287cc487c848e9cb2952aa4305da5890f4865243d2312176962999069e335c6a1)
(br 53
(k 7 12 0xd74dc429525b0c52f5222c59a670cd5ba8e3366e4f1da6ab1c9ba2eaf17a5b9134ce5e4ce2e971554750f9b98e93a2e2656e73246a714349549949aa9b96508162d4481d1c4864729b0921445097189d29c3ca26b14a6322c446b045ea467a9f)
(k 8 13 0x1223e89d318de5b9cc5ba9c2f8de5390f2183c95c6f638851e49e4dd5e930be298de0fa571bc938b96e972728ea8e45c58d848ea8f19298489525894ca3c667a274b124d5a8f24e14f274889329e1e29cb1a2848ac6423048ba8eb1286669f0735393358d1e23cde9784b91eed3162e25ca75b85fabe8793731e477b58c354bd6289125d6217b3731ddb032be4ba1f3349848b144091e3e8811f522b1122932669389ec9e4687a9d3e4b0a114248bb4c539860a1257c5d2e2c46f1da58c5d1e5f54908f6688ca0522b14f8e91ca9912e66a846695ea90579b93725d17718ed2f50291498bd0cd5897a6aa4cb727d4e5b))))
(br 105
(br 69
(k 6 9 0xa8ac4ed0875889f6192152ca42a52130ccd52a3c2547d5890f30cb152a74295861a28114b2958d142447d5895a548304a943c9d4ed5)
(br 61
(k 7 11 0x122548bd2154abf09d52a3c204d5488f2335520cf4745cd75293a930bf528669dc71255624ea5c9c9ae4cd7f28f1f53c99a3fbb298e535c51e3e938ef164e5834cd1f89890c7c8fa66a3c9ee6af2664c51d90a8a0f2899487d2553a35c911f50231494a24930ee4e6628eb8d7a2f448b05aa24e99a42c52bc44af54a9f)
(k 8 16 0x1ce2eaf02bc91589aa5298c5894a6f8ba5c5693a528ad294a791a3c49c38d225493a429bc4e9aa7725e8ba5c5393a8f298b3cccb3b8ca751cc629ce69f2aa4fa1e19b2f47ca7b39254651d48456cae53cbd0fab84fb34af294bd354278c6a7a39210b1ddc3d456b8e32049d1a3458ba4c1c6a3a457e4a5521aa911e48b9aead2a5264788b98c7323c919458ba4c45e8e8757891891a1c3ca4e5248e8ab112f43b554e2a42be528924ca712624e5224e8a11c531dd02b14f96c2c526a38c55385495e8722e4fe8eaba4c51d575894a9f29dc60a99fa722c64299a1e931262954e871026b95e439275e90f4cd4a9f9487303b39e2c76a5240d0cbba2eabb8ea615e5497ea51c642526bd0af25c911f4814f9474398b38d4349ac68a1223ea7c44522930bf24e8e53a1daa4b)))
(br 69
(br 129
(k 6 12 0x13a4794242ced26f3d5689e9da58cdc9d5154ac31024c5134e93d42d5a54afc9ea8e515da28f2162abc5494a304c50ce19a60a45572b90f47588c59e88f2754585a7c589da4793a48e8aa7)
(k 8 15 0x16e63c24628d558ce431e3e62cfc4f8d5314d75b8b15f98f0f21e4e887e0d6f24250a235b478d759493a435b6295f2fcad9829c9392b67ea2c8cada7f070a515ab1adc9c448d26ba8a2c48960c3e523062c6b7271ae60c3c58d167a41c2b6729fc8cc1885284b1296b72715a589295092952c3dda15a910a5284ad4893a9498f2718f3f1ca6b8912c4931228956c8414a589424e9ec47a45124a448c855b0f0ad46489ba88946490ab69a29290ab53da1d163ec30b64885fa453a30d1e475254c58e5455d16e61d5e521ca2552254c7531187298789f09f47957949ab43143948a52858e35c916aa4c55e524643bab51e6ab0e4225d354752943c60a3a94c2449949619732b4bfa1c868a0bf3091a89a4d630de2b6be5fb0e7f0b))
(br 97
(br 61
(k 7 12 0xa2a4243b8c20631a88f28f3344cc611e51ec1126818c61b4fa4e5194aa744e97a3051e43a84399c66399a4293a212910c94466a9d47a9418a2556293112854e83692a9d21e85508a152adc2de6684a4e49e42514a4a6a9121275aa83ea3e897284897b232fe722931940c58d163aaf)
(br 133
(k 7 14 0x1428515a1d25696250d14d5489295159a2858e13258995572453a93048c24e93055a515622c4914e89143d42872423044854a589421f24247af89108960ab44855a60a8444ac4de192a52b4a12c61e8f15741c3eb98b635d6728b5741c8389d568a160d7d7337a1e9f)
(br 53
(k 7 14 0x485c6914392151537335263345143b50cde4cd0391a6e2261e9147ac44c911264c1438255228721eb2a46246728f58a74949aa28a651caaaa3b6d2f46aa8a43a0e93a2e91918911229d5f9131924396f23af95509390b24e52431d9babc4446095e776485ea3c872bd2217b2324a90d7e722261ea11423057a57c94a7b370ca4cd225ec8d5e9f)
(k 8 17 0x264489629d10a39a843b53f424c74cd454854a4dc94a6ecd17e9d58909334852129d5685295a913349d50a4c4c942284ee0caaba748549adc4c9225084eccd1f3990e20ebf57c90cdd26af0b1315294f48619b4531d2143d2624e2466a9e87394ab49ea52a52c6b610948d8d554750f8f82715d1722f2316383a4e31ee6919bcabd7d0f99a3c48aae84a8a90871ab6892ae9d24e5214a912bc9d6292743d459e919304a199a7c71854523214a460d15624a55b47ce350891334464e3a2a6e66ac44899aa149842a8487084a650a935b84aa244c92a508e3355227712371890e6d238fa1c8fa2e83a469ba4d5e13394a2499a4d3e5b))))
(br 73
(br 133
(k 8 13 0x15b21242123092857a294cd244879756554b1c84a7e9992128a90a7e516661faf95d54545326316f7214cee64c484c746ac84a8ca61e27f294c45096254c8466c645299a265252b5922b50f1f4a55e98b094ba9c31e129fa66b984e9e5554a61e225130f65ea268e9f48715acd4badc2457a4cd21589732d84e99aad13ab13782d923092330313b3316f214b86299a5eeec6b87a7cb18cd28e838c9464e92aa46a22dc31d4548a94ad848cd15a8514a56962919f96553d3abf)
(br 137
(k 7 13 0x27448cd63d95f0da9748e8a252a2a5e6641cd720e6bdcca2c8c4ce5271a8a972d945274d548abc3d8b61eefe25a1e3b8b157c4ecbd2e4e5338b8912760ebf097ab903a29510a96497b2913ac59c8c52f6122b44e922b1252a9284949aad199894a635787a7c5f839a5cbf8489d9f90923284cfe8a2744e8cda2a5cbf9983993d358f69d23e98c261eb7109508bf23a3b52887244a55491d12b0f48d6ec7)
(k 8 13 0xb72bc5b93f170a3dec9131e461229f8ba5f3929264a32948af9c91f84d1416e978f8a715eb731e464752597cfc668b74dd5e23ab727e2e2be3e97c844858a17aa512223d4aa9638b124690a3a1629125c96a526ead5f9114642c52242afc8ca420d71d4671e23b574fcae2965e9715190c3c51ea29fc8d4e2be49499c65214bd9c9eb5c908539ec4e9aa6b91d1c48a8a51e43375783da944b9ae242c538e6e13ad7a38a953b24529214c447c6562cd1aea39099baf53f03)))
(br 61
(k 7 12 0x10e21c914e52ea911e43a945494a2c499a952ebf13913a3454309474fa143094394552adc486a254523588871ca7d8e825e06c92de124cd4552a9c48d21a88a1216529e847cc53a21ca520699a449c89d54666a2a42cd3456254484aa4a562951394a92157a0c5849f4a2a956e9f)
(k 8 12 0x6bcbd29c13e2b90a73ab16e5e9224bd4e5b1ab21a16425454e4b76f0af2d82da46a72bcb7d5cfc53a5e59cc7096af29d0e4dd3f0314e5b86297a578ed3f3308f21d5a5e96e2f53e27f5f25d4e21c2950ebf12eb72464396ea72bc5b98a579395ea7c7648c872dc428bd48a7c21d4abf17e91a9c50abc9628484adc5e90e9196ea72bcb6731134752e25ce64250e284bd2a58e2624c9524ea1c54a5d7e2264747391adc226bd48a8a84923908b3afcbd81a1d5e10e971e49d12f4c5136499a912dc348ba5b8c92debe919099baa4688d16a9235babc9997554672267234dd5e48d3754af53e6b)))))))
(br 173
(br 69
(br 145
(k 8 13 0x3b4b190ea7ac49cb543968a2de2a30e83d94589665bc44a19cc4c52543bd9465258e3968a5945b9599ba0f1120f4920e638a39ba8672272b9a84a7c4498a9f499084c9425895a5f84f91d473728a8781b0c11e4eb0d62538c351966428b1122a32cd432714247d824e4932630328aa7d251f58881a93212933949d9247c855bb34524e5988d1292e5a28a120eb0a8698d251190898a8f11939354f468a7b311a264d1606a5)
(k 8 17 0x4de428cc0d13232316421da58c8519456ee486be15b3515b418f93523f6b57e7e34d732fd8310aab943774fc2fd5f94d3cb991256c7e2641dc655d490e535d1226e6f0de4726e5721d5b1fa1b0c53c90a329f15a60a1e0662d6314a81a0f4f21e81a1dc74713f1dc854451f89adca4a3e49e2651d571873717e59987214d5c71728630d4f9f8a7c0ca1a9e9fd94b49468aa2f49989031866bd5d499a8a289784aca35e9343186a79093255b3f9494526b414c4a2a1287ca461cfe3f0b))
(br 133
(k 8 15 0x2da064b44ca4a068713e5f96f4f0bd4f8ad2f54e5b9cc58890b255a425155e85ea944389189aa58e1632128aa50c9314b14892152cc4529295e88ca64ad6492962c244c921568c52b54a58b354e2122959aad262899615348cab59a68ac490a12c52464a52e87af53e43c8544c908b12a68a87b356e58c8708d8499b4f44d7e930a16089d23d6247e0658d5527a8fc0c9e8e9505499aa52e5a282fd3b2f4a6121635511fa88f2849dc2c54b6915aaaa344f94a58b9642294ad2c45f926b715f2fd5a87121afa3e7ec31223968a9f85e96291988bf23e5865e2b49f94af61213b0325e94d5c4ec7c42aca8fadd9a2632347c9fcbc47e1f29262a7c854a21c9903cab642a111e4eac443c2586a3)
(br 61
(br 129
(k 7 11 0x47d4723e872424869e99aa62957735c98c3e8e9f29e2f449946b1325ae48490b5c6899345528872334f324a566c8c27b5f1934f918a51455894252a3c9c9ca9eacc1be2a58a7aa39b89ba83731dc894663e29a56672afaa7372bf6755e66c3)
(br 153
(k 7 10 0x45d5f0bf2ce5e2a48518a9d5ba2e7d0a339a9e45e2628e4e9122693923a79922cd6ecd17e55d4971893c8d464856669a94608e9182749d6aa2a2bd55d4909d60a86723a498a42b1305ca5251f23ea528450add92c3)
(br 113
(k 7 16 0x18a5998e16c9639a9e18a9f4397f2322b2f162629665fc5c2590ea785090a51693234bd92cd151989494a517a2a942329f28cbf2de2aa284f97f234bcb79cc4ca295944d374be72122b190b0c21e8e898b330e2f09)
(k 8 14 0x26e98a93610c12d8e74f1633d17a6ba4e910a158b349394549ef639a944854252849a8a94ac4a12dcb6274c6a8a90a84b7294e65f5512dc93594bd28a9ca8490a5e83d26f6c31d25488aa4ed755498c3c4899b39a8887244a530cf21231519b0f223394e9311634572a8c274a1439934796e4249ca2a849b45f9fd0f2122fcb78aa1e48e737b11e5f96c5f96e73499454f5314d48a8a1446732326a9cd3c9c89d9193f270e594a1a4ecbc449a31f5193953ca0a72ceaf44f6122de73112ea4ea1272d951f59c4c8fa9e4f9395850d2765e51d3922aa2a7287939446a2bd272a2d944bd31908cd8aa7235e8b4947e461319c9655268b230b15e90b2724f2f0ee68c7ea6d3))))
(br 53
(k 8 14 0x48c2f4a94f98e28a63a5d2309d2851f91c3d6f1309f9790f1ccd73356e8189f13f2718a5bc4c49888a3eb15bb5c5bb3646a317e35d2643853a1c4250e6ba4e8e21c9397b4c30499a656e1fc438fe9bd144cca42547d438fe9d0f24e8afccd034888bc8cfe8f5886293a2e925093a484a244e63288a129926e126524e93726e83a4f2347ac54622628c8781891919dc589261d54643c1c648a4b52839646d2f67289508890924cea29122a48d33949fc58494a2444c5582a1266b704991889849d242491c4532a34fb0c89889a6fa9209294272230d27425d2a4857d873304e9e5296199b23273138c8af92661c0cd326e208934892763521515862859b2317a5055158865465da5065313b08c35f816eb130646d72464a4d55e885b284ee3622a4b0e7ab3)
(br 97
(k 8 12 0x11a489328712264a3245e1293155768915e8ed38d5a2b526a123e28a90a45c6948911c679499293fac4214cd9b98e15e2e14275314e630446ac41966e39a1a71a44feb30a4c8539516461dc9399a86b70e9425220ea772b50750872a4c754c83b8da72a1d1207732ca562a32924c8a13a8d51951228526455211cd0d24284cdd8a2430d514a1cddda3b521464c999899292891123fa8628d5789ddc89a0e2864e9ba67534be529f)
(k 8 14 0x2dc0919794eb12a50e222b124e6baf428a8791d1ccda472f19a4464f534fb4c8499a53e8e918cd28e8bc25c621c58b5da6152c7162bf20e2c65e91a2e9f89a4c544e594a3e2466266a1228671a0687a3913334d71652357a0ee3ea3c72ca49399a68a05628717a6a8811f4cd245626f918d725c589bc3356248d7a87978bd314a38d791a5eb14f81dd6266c8d6ea322635e5e19b4f246d724631e5f1349913226669af230cd91d1c89a672f4f8cd5b933266a2c4e2eb3))))))
(br 69
(br 133
(br 159
(k 7 11 0x226b1adc5b90ea30e648d0ea718e20d6e43b0c6194e21d470320e6394e51a0631ca329e3ea10c3748c38fa3a2de62286b0b265365226b18a2a0d8631d3d8e8a530e6a5dc5bd3c8eb0e4230c61b24669436191d52ab653570b143922848c72dd4a21d6353e623249197ee31195696e830b7ebd83a2d0d8749)
(k 8 14 0x4c61e293354c68a8a9452ca81cf531afc8c90a6a2de46929354954229c9759d7735e065151543c84a2a4c61e85252a140eca1ae43b0ca314a58a9c162ada2ade3e544a542468cc43f8b1a2b0c6498a5bb5e93430c32de825cc9743d039e859d4955706bdca423ca5b9ac73516260cf68a4f53526a9f27ab78b884c9438e3e92cf46199a6bcd4529866b8c38a9153968a35ca730c4badca584ca687571299e838ed729a2861dad63988c32966a16252c953514a58cc4b9931496ca16e97aba4c496ca81861ca525aba14929154256594a86864f53526b4525309898a2aca9310e53c0c4f94653a8461a634991d3c2dc96244cd24b0912584a96c61625156f1d3350918aa54388724448cc45b92164b35091926296ea5a78649aaa7294ad2ddaf47))
(br 181
(br 145
(k 8 15 0x13144c639495bb0c34ce330e9231ca728d4288a068722e4a56eaf206a2851563513b5159a9155167a5848f16ed5514c79cd8c5cc6647c8a9268fabca1242b73597e45498a3b3927b4549d661acbf17f77272a2abdc623a66a8b1527a94ce52751cdc618c350861a8494a16ca67d7721c5bb0e9238c519cb4514f3949c609a31557a3f431aa43d212ca57d165209558c84469cb457190325321628b8a9281d167a3a51930511049949024eac4d58a9492bd6f4f2b2938b75794a66848a4d1f14ae340d920c761d64525874516f4fb88a349d772dcc7516c658d27292cd9c890ac45bb44c93a63b3f)
(k 7 11 0x47c47d0f471375fc5c1ac7fab89e929a0d5e3e4f450a233915e88cd69e0e39cd5d278b8a0c7c4f48cce53549d3d6f1311f439a62fca4b4d138b8af47d6e24e83dcc988af2163a94d948a92983d246b96e304ca226e623c9d4a55a2ca4721dc69ec7d874310fa79314751f9f8d70c93054e57a1e8f03))
(br 189
(k 8 13 0x14713e5f95761c5ca796f38c93e0e7e5b838e4a98b0d4faf871ce51f49e2f1324e87aee5b8d330caa94ae38b824f36c1b8e8f430a495f1d9c8718e3d7b4739486623951525339a2864b34a519a528cd296ee4b272a28ed295a65157351a1ca29299cabc4454727a388ea8a93acc4c692596e6515c6516dec30afa2a4ea39b94725268a8494a146894242dccc7a4e4a68a244a79cabd1f23aac9874dd1fa2a6349a1931514a88939ea8e76ce52713a6aa8b15b18b12948ea26b195e930ed2954687146b71295094921a4eeacd62dcc74997325365446de4dcc771b0e7f23)
(br 161
(k 7 12 0x34d0344c87a0e4a46f4fc569ca23cdc56b1e2b4de9fb5c5ccad6b90f778fb0c5392649c8524eca2736563d5e4de928fc8c768938a8b2aae9321498a85c614a4790ec335c89abe3f1710f195732b63e47e26524af47e46b71a24a9da305664754f4c50f425397191f20e8fa4da747)
(k 8 16 0x2af1713187a0e8fd1c90a523967231cafa2945af945a78cd294af9f898d1490a2a4568b3728b6321e8a929a2d3c4dc8748a4263a8b3f6193128b6547c58d4f879474fd4f9094fa2d25a614e8395ab13445894e596528fe1c58dc44a51547d631908f2049d355634524ea2a62ed0d54895e52a55462948514e6546a469ca8890b4915aa128a8e99a3b5224854a9328e8ba4e53abd6723139b1a3e0b2b8e7317aba4e23f7757cafaeeb7222445598fc8e7f130de2baee3b515af97760e7e2cac54569e2b2a6cdd3f1599faaf778f8af96276cdd3e334569665f95e9148458d14a31da9f1451bcef7727ebba1ca7a9e4703)))))
(br 133
(br 81
(k 8 14 0x264539125eaa490ac45b94513f94aa57a6392162a1c127195e9629113258acaab94228473246664668a3a4d19fc4c2a64228b21a089d8c8a147e524cd132ae93214516331f5bb345157a23b455f9034cca0a933f6884eccc54d14126a95163a56cfe522c4a2aa642a50e248838a3a4f923194c843ccb2910e8f275624a4448a1ab67e53cf32150b0c54915b1874a44cd14a66aa4589422c552749545490ea20915e98a61c5468943211214394aa93c8e92c4a899a90858d44cd485531d1427517a6a94a2956e839f8b14ecc46297e2049d28a4fd439487b4e9f46698e689cc50e3ea4a1d6e4945b9215058b1f19a6392162d5c4c52f6292f5fd254a4bd4715b3f25e2449f98a4b6127aa0a3a9893192d4c5491d47d314894345102205524c943295e844adc2fe7e7727ea1a1d8709)
(br 97
(br 80
(k 7 11 0x1494ce4284a148aa122b59a484e9425224ea4c2265220e6f1dd2266898b8cd5434a2ca50a4ea0c2ba82bf890d3ce341c89309214251a3ba1c14139964309b55a56448d160e244ee24299a449d215128f11e86889948731e59a4348f488e31d44787794a250a9f)
(k 8 16 0x31c84a14c1094a64489828d28a9541860a3438e12912650e32484a642933da2a527492944a14cd0e384a452654541085308ee44c844250a4fd458fa06c11258487f74a451ead131265261824cc649294997c2460ca55a9d2325152960a1240c84a2438a42c93a438a655a13a4498252532855ba7c48a06aba3e2435794a62085a287f23cc35112fa885d2fe8a9110a3fc84a2cc69224438ac2a090a54523457484a682a4a8a8bd5c4a6ae5bd0c63a524ecbc4186f20d1e5bcfe12a512121d2224c5252287126529fc48b8e8a0ca7f949314a498a52872527f4e89d24437a1e47091af8a2d8eee83c8c1dd3340d223fa251eb1))
(br 73
(br 79
(k 7 10 0x16314b4f28a99c4c25f5740e12484a566ab45394f44d52c5097214fa39498aa54a1cc8f143298490d48af44a48123c9d6b89158cd7258a89cb2918a6899a8112ee32769e4cd1589ac45148693b571a365668973e842b24a1344e6b7)
(k 8 14 0x77225a9504a7912b12944565212f39c25216499aad04ca4a2e9de1207348c2417612bd5289114a4892343ec64b23a48d231321e48a1d52c71314894a3259a16e12264a1334a1a5c56a148c9625690962a45ae294204d52a522c93449fa12c50ad64962cda7899494ed35487a46a5212c5212287094b90942af4648c966ab4e62a4b1314cd43a9c2126aa469e438a2a14344e9a8a7e914849298e244e92268a94c254a113a8a7e91589514fc40a530956894a12a54eafc1561e428258be2663a89a5c84a74449a2853e84253256a144261e9d063a1f6318a64d0e121b4c789a5ce60c754c74a7897399130928a63c4d0e435451295493164d949f8a0aa4b1a2c7ca293328b432d88143545418812c4a1c852e87d5d9ab7))
(k 8 15 0x63a1c8f25c258b1524bda790343a9c5898a2457a9f0912a49d5f8429429721d6e12fb192d1317a874f9ac5494a14b495f82d92c52d3c3fa1d4e28e872956e44c62a1c21af681d3d3e7b09fa3c9756812d3d64ab491af53e10b09474a55b84c94b3f2b4bd2dd4e7317a29692142971254a6128e8e652a156e5ec5b53c978912d92c871cd4e2b4b731487af53e4247d21ced1125cd3f48e9e399ae53cd73194f35cf6c918a56a942945298c529ae7b53a5c25d9221d7a5693a11d424636497b4f21d4e2430d20484a434503790e7754d3d98a754abf18a30452aa4ad648a55ea7e0683))))
(br 61
(br 181
(br 153
(k 8 13 0x244cd1a6a512634c69a463a1a745528b7668a52ce5bc74cdcf97c8c8e93263a2fcc759d5709d8fa1eb79889096ec93a44e96ec11c683a86b218287cdcc714228692b741e8ac3077aba0e17e4bd5e5e2fe2e21e9d085a88c91d50f4e9f44990acd2956f1313a47d4a1128f509a614ebd47ca159850b0d2f51c9c0509ad8393cdcae515372747eaf90710683d1d53498354bab2a72b38b83b87eaf96651cdcb9aff2741e461472312651c4d6eaf)
(br 129
(k 6 9 0x14628e3e8711f49d4c43e9e8fb0c418a2cf6be5447698b310d5a8a8b3da7c8c2752e6385290ebd28a4093ab1518a521d4e19ab10fabd18ea5598c7275872f)
(k 8 15 0x5164e49d398b94145d6f570e32762a93849ca49d08751b8e720d146abb651a6c185b28d2671d5c9edce8b2f1579c8e397851a4ce35bd3cbdb765f85b149516c28c9275167a5fded66121516f6c3718a2c552149c94ce5464a4516530f0c394c849aa6e9ec5447756bd93d2fd815cd115194969ce6be2932126e4e98f3949c3b53da48a3b98c9346cb45979455d56f28a544e3989519ac3cc2c9c50a928895f21a7c8c499665bc7f2ae6ba2e932cef624c49cbd4610e5165ea31479328e61a2f7b7182f5425289bce51549d455894557b0cc9af6e333e49d452d927bdacc74848ce62218a66966b12a652515a2a39190713945458d16631748d2716671cbda753)))
(br 169
(k 8 13 0x60c17dbc7f0fe8fa8c578ee4e59761d2e8b93943dae9324eb3111345139784ed3caf10fdd8ec4b9af134990f263374bd8610ea7cbd070315e2bd1349894ce545455275189b98e8ba4cb9a267f11d9ca62a2dbd861d37310fa8a2b6117aa495e29e1e8aa8b3d24ebf59c8c5790625268c8d4662c836194f2fd3d59ccc2625f13e5fc4c94a628730dca2629113e8ea6287162cd142c33c9453345f8cd4fc4c3ca1c58b0ea244453a2258cc53a314a72ccc384b8c2b8fe998af8f91735f2e83a9e127174bd3351d1f4193351c68c7f162f45f21d4f7191f1af2fb9966d3)
(br 153
(k 7 12 0x20f6753c1a3454766e8f9599385795c6195eb715e9fb7c8c599c62ccd325887acce334e9e48c53a0c284d191a8cb314591b4d5e13ea393d1c5f89f2bda644d262c4c1242a161c5c2f6628ea8a2cab9add17898b3a6e9f146b726e5396f231a7175790334cb71298793781a7e9e28b735944654f89a1e5bd9ca2a0737182c728aa6c5d875f20627546334a55994f699452932924e9d31d872f)
(k 8 15 0x38e728fd5d270d1a285ce8a93af8d330c9493a27a94b968a5149d8aa7293abcbc273776193daf857151276729397d3c4866e53c4866eaf09ca9b192ea9cc866e9f0c798a3e87a387698a8addc84a8b5f137bbabf4f618c72745e99279344689971e4d148cc44fc4c649631d09d58b343349f28e6e4e8c92f68a63a9419cfe49b0e5f0313e5789cabd26272a6a4b192fc515ae5295f3d599454844e98e94ce527519395145299b7723a66a1dc65157721c3468aaf35da6242b6a622959a8e9552968a93acca2a4227e3a5299ae32e6515c65148ea8a6b2fedec328e47f16315154a53d47c6695f4715f6f3593d2fd6651527b9a8e6e54503454538c529c3990e66986e398981ac9ad6063b3911d9ba6294c845456253a2a4e515719495965345af8a330ca2dcc438792956627479294d15194569d1c515ab49b0653d7e5f23))))
(br 145
(k 8 15 0x11d20d6e43abc4dd07578af89a4c24ca713a94abd622bdaa10eaf2a57ad314e418af21ca749c0c498fe11147ec699a06912867f4787d254931228f1fd3a162889826d08960af48893260a5438c609d4719a471a1d224cd324a9dd5e11283a3c872c4bd0913babd4210b6513b4926687c7c4a8eeaf5bb0c5b8916ba2e5794518ab745c5ec9d0630cfe53acc40c772bd622457a1dd37378d74dd2627e97b5c5e92a238491d4a13b9af3712f3b8fe99c9d8623ec311f58b5ccd099329aa4eabd6ea3)
(k 8 16 0x5ba8f1f1579ca6a2de6f170de4393f619514e63b2f0ab9469d5167e2f4c947d631455e9928fabc5785ea0d4e87a389321d0912249869ac4a743c744e98ec397c0c2f8b3b1a4e4bc5f96717489172dd9a40c59c5cb75789d18ae912741d0f9b89ccdd1e4e6524e92741e8ab111e4a93223d5e4eb0423d6247d5ec911f49cee2431f449274860ea161cccafa0e6395fab9578f84798f6755e4e24cb38b8a131c9709154a4c51551b0a3231d459eacc57d860dec725d26a3978a29659ccbc2bccd4b8af2f6be87ccc999454e4af71866a5d0f4995f43d87575bc4c5785eb4c5fb8d0e28c89a4c71a1e5e2bc5e95ed3162b38b8e32668796651c4d6e21249f1ebd13797a4e87a0f650b183a5f4924e5b941329c69ec7d8743)))))))))),
    (br 132
(br 139
(br 94
(br 89
(k 7 12 0x1e44a8fe629774b176a59562835b52d87432324bc96a835350d7615a6f25cbfad96318a5dce69713093618ad4e6261228f0e64fcdc44ec2568c12467b5310fdbaba898d7455dcec4aa2252cbf2b5025287f1ad5b2ecde176b7ab76114c5792a52cf4bf3d89127aed455295589e9ad6e091b2ced271b)
(br 97
(k 7 13 0x9ea5ebb12aab0792963e94945245774b09f6ba625081ad3e57cdd456284d1e4a58f89927ca5286521127f5141e6fa3aa450f12aa5a5ea15dcac4ae8a28abbada7a204a524e522734b8fc4c28f292d91f4a5561e4a54a65647d29a5881122751026092367122b492ba2a850f5dd0c9ba8a2451e1233d28b5b12287a8b475d8aea3a9128250d163f3b)
(br 85
(k 8 13 0x4bd3d2545652a47d2997993282759ed0c50e7a4e5da4f5439486b2563f4b04aa963e4dd411235952ca9a873d0d65b93d4fcbd773b2524c67a1fc6b979153b50e47d2a21c8fa629510e4ab4ea64f52f22a8fdccb79da5d8bf8aa3f6327a2d3594f52f4a9d247d0f533988fa54873a48aa3f731da8aa3f63418a51415294b94c7c366c2a9a5347141ac9419e95f5065ea5aee872b095b7ab65d848a633d6985262b731d3531da8ad8ce623d2914b9eaec7f0e93a9435ba1848aec9ea976f0ea7f4188725e749d4a1adca11b276ced271b)
(k 8 15 0x13252a1c5295a7f12239876a44f64a4ed4550eaf28a5167a1ed831adda55d459486d5162a2b237cac358f74b8f92b52d1b23a7b3fa5c9b8f6a598a08744cac3fa564e5471fcf74b9492b8aa7c9ea5e4a87f28a488fe7b27e96514912a4ad294418af506a73d1453daa64f5074b0a53d96e958d96b20c4fd8c1ce5e27aac9cd272bcf215cb71ed2b539589f2969ec6c94a8ab58afa9cae8627d8b4ac27ce76329697931d1b164bd3d959594f52fadd4c4f91f439d87b1bc9f14ad906f509525293e7f0fe3e95e0fe47d2d4325943c192f4ac9cd2cf61432d596a634d4b9dd148684d479029189aeca1937514819d8951423aa1f4309f2b4a51bdb234d2f4f68a2052287ced763b456c55292762967a1cd2abb8d84f8d75b1ca5ae727b12f50d06122a1378979b345246bebb073a290247cee2693))))
(br 91
(br 141
(k 7 11 0x57c954f4b1cdc398c64b94159527430a2e2565c19393d8a9a0cec45489276de358689833b718cd2bc9d49a6c4f4d9b493d8796354d4b4f495a289db8c9350e42bb2de27b435d93b27b5327b4349aaca5a766acd671926b3)
(br 137
(k 7 11 0x9d35ca53d09da5c7c9b0d68facc4e6ae57d6b54ca2a7357958b5d5d532aec98e72b3d8b5d5d362fd9f0e65fd5e76e31363d943458bf9d8bf2766da288b4edb21ce42930932b494902a56c8a9a8683165a9a76a19bca9a875f25225ad34ba294352e42bb)
(br 157
(k 7 13 0x5ec27cd64de0c18d0e18cee5653d3993f2b1ab218b626e431cc5bb785b5cd372fef67b18ab1955609534112a908b61cca0a4c7b5fd5c3d9434f6aea093d1d29edbcb7ac71f2874795aac2ae5bd5ac639acc42898a767a2e4a2a758a2bab7ac6a2cdd4b8fb0c769499eaca43ca2aaa9ecdd4bc186f4dc9eaac44942c324c71d4cf612b5926e55cf455cbe5666cb7a7b3727aab52e82bb)
(k 8 13 0x17e4acdc5fd1c98d5c4f4f21ed0e4e53d2d3374ad4c10ab9628c547ca3a3f294489e8a12bd57949ad4747d3a5ad47292a2e0c4c95252dd4ab8a5a297e9512d5268a6c945526af5910e61cf5c60738fd8c52d638fa8f5312aaca7ae35590f14543eb295306b4cf441ac661d2cb198328aa4da6a72f5dcaca2ac6a5aaea38af58c979699e9cd762921cc5b4b93f2b3165ec5b43959b1aacbb7192947c4995f7b2f6b19172b15e8f93db2a92bb08b21e3e4a53d5dd2d8743))))
(br 97
(br 157
(k 8 12 0xbf4dcb99569bb0439aca2fcab278d2a9a1427caaa1d565f89f2fe6e910935f891305312aa52c467a9d08fb7ac611ea511ead2844766e47a8aaf11eab44844cdcd3499454ec7c274a5a7d725088f504c94755e24d47133595989f23c774aca29ec87a8a8b52b144f8a3d15a65145791f672bb211223ca43592b72f15bc995dbd89db7cf66e4bd3d11250abc90a7a8f55855088abc8f8fa7aa3a2559a58b09368cd1c4ecf49ea3e1ebb)
(br 161
(k 7 14 0x29456d29648c94a68e52d5c1cc40a8e894e55a4e85696c85559662428b20c485167f11655a3d4b1f29a2ed4a2950a51d59242a58fd248aa9a38d1f4c9579494153529a385dd04a2ca5022aaa2d5d1f64841b151f4a54aa112bc192b8fab64a51d5d93d2af5b47d9256c94a7abb1171f52895b148f95794a249d242bba3abc5fb022b5caa68a5bd8bf23f37ad88b242a143d7693)
(br 149
(k 8 15 0x14745845a15564d93743d3eb915ec111a42976559134bd3e57a74a9a8e97a84629322b6bb47ce3889695168e2ed1f40d042bd3a73d4238cc5a089d38c4ec7cc54cd649e8a11ae98cf53a4f57627cada8ea12bd8a69d9128b398fb242ee5a2ed0a25e64aacad8f95f1d13a4f9566054257959b29695163e27cad17eab182af2aaa2a86af2927a50a6255d31285c6524b94dcbaac345628c54c43ca865217f110af94d5cc527a97cc53a14bcfad27f2969eb675712b450ee57a463ea5)
(k 8 14 0x15751d7b2ae93a6e9b2b2bb0855fab2ab2925ec9126296a53695145594db997f21a38a3cf5274b53127b29ab8254bfaaa9a9ec4494ab2a6cb462dce6f5b1425c9636ac9ea629bded364f5565249ba3e9527a795d81fe5b8d24f7b2b369516b6098a0d2a9ea5ebb2521dd769b1763faada75313994a7a13147d29a68bf9c9293151fa28c513b3d0d3aa8bfa0893afca6f757459534f4cdca53657c516caafcbc5a47f41abf535d9572af4d2e6af85cd557f3d2be5fd16b7130898f852cf49cc7d3a14b3d2fd8a252b8d053d28b395d93d4dc2b8ee2ad5e3fc7c51d424f87b22d4ac512f5ed693f947909414a68a48aeda74b))))
(br 100
(br 85
(k 7 11 0x4dcbf2aea0d6421eb213695131328fe879ed4c27d4190941ac893d567b5b2b25f86947421ef74127e4210f1f14abd93ed99ed0c9caeea9890a463a56454cf6824f53e27a97a966513e4f65e5563a912de9ed05773b17e274a0b64bf25287ac943a58aaa3e6bd4d731a298a82504be47d5b439e841c7d5b2873d97cac5d93d4bd3a58c9ed4c3f976add0db225ed94a4b9aa61cd39a1cf5271b)
(k 8 14 0x2a4a1aae96a76ad106a517229496aa4ad458a525aa92b6560de9b9526b0de9b95a739da7c9d94a22d3b4f835a7645abc50d169dafc2d8ad50d169da7e26504ad8da4c5095a4ed5224cbf1269f898af8da6c2355e12b414bcac8aa8d12a979a4a0a05424e889a2c7f22296a0d4a2a69b23626c7395a76a528a879229d3187d24448a749794124642a10ee3f91f41a944ae5a25e75296222a641476769b3789eb65112a72d1459689188c4c52d2f4f5b28891352d3d96cac4759b37862cf563121719b2a3d0c9ed4e6e50e1ea5ced3e16d21364911211227327e6e2757e27a7787cec5794256ca9a6d4339a1a9cc6d26bb))
(br 98
(k 7 9 0x3fa945fa5c1952251d4aaf0a5949499ba1a242a971a7c1bd4228488a454a254a5c4d3ebb0914a891469134f89155d32b30bba98e32ccbba1850d16262ed4538c8f9d891294af12250aec485224cace3693)
(k 8 16 0x264911224ecd2579314292aa51564f9c627d3656a845288555aa4a5a367193db293da9842a449caaa7520c43cacf615952d0e2a5499ea42ab24289accaf4691321d2f4c843d2d4314b5987f4dc4c21d5689cad3ec12ca4be2aa294352d3d46cb36c89ecacb36bae49da92549661e49544d5e12b595093a24481242c12e49d3189dcbd3d28b130d9a2c84de0ee83a56a1274f61e4952a428b2d89b04a1b653e07b89b644887d20db2791376ca554a52c3592b3d1b12b549a1c855627a69c6d4329a366a6a1c4c122ad285b33b49aec498adad899a589314955d0a49b8e864dd4538c579364e94a58d5649aee7620cad8986993626c9d5da3450cb66c88742aac50cfe2aeaea28979fd4598a9656bf))))))
(br 142
(br 97
(br 157
(k 8 13 0xab15ec912bb7881a389149ab44ad0fb7895524b7a3926a50a54aa7a2cc26d2aad294af0854895eab9395595b8c265c64996724e97d0c8f44ca42ad32488ad122a576843d455295b8534aa8dbca0d0d122bca5122ad49c7c44992488499223b1227b0c9909228b528915992f294b32dd3226e8790fd086c95d4c97add394fb14b2927a38918f94747c47d22569475e94364dd5674a8c75150f15aa497a919e94334327286a4c3e422b4ab26c9f31d2713f672de5ebb)
(br 161
(k 8 12 0x2f4af1471f27ea388587947838852bd83bd94914583abc2fa7e59c7ed68b13e2bc9fb58bdaf92128e8e24d494b448af61e4b448af448abe4e29b471d22b6b29edae3e2e44dd129ea949f2be9ba5aad97aec2b4b93250a224bb5e94955d2d2f4af9386b9bc8737e35cde43d4c378c743dacabd1e3e5252d2a31f97aacb8aaaa08529324d968bda8b651715293e558e34cd2490a8b2d129a3aa757428489d4a3a83514957a13264ca4ab5155f2b)
(k 8 14 0x1374fc889695ec915150a49d1c4b51524cc51571fa384cad2af8a52ccf76b26cab9789b1176b10eab9fc0c5591f41e8e9f8cd20e959b89b2ae4e28f6b122bb23e93a5eab25e9b69851e3eab26e07531475194997a422ed92668a3264bb4a57a1fc1dc55a154aed27aa38854b5722bd5a51d7abb7485e95b1515a5eaed296b8b90873297294a245da444492a48abc9b8b9af93738cb9b892d3a8915ea52a50e34a5126497234d5f4dd229f14751871a5296a94fe28ca527d2299629a7625254dc9bd8c7698a2bd7671d7c9696527d0a818e357d1ca4aae5b60657820d4b1140c71abc8e19d855bc832dd6d4f949b2dacb2a929694557d4eaa2ac224c95595e950ab44a8c20c63a4eab4497264a94698a52b50627aa4dad5351d2f55a64cd957c2856906c751d57ac855b1d57b7a463f2b)))
(br 94
(br 149
(k 7 13 0x9f141205d25f92f2fc4b6866ba1c35d4344a562a1f4a39419ed0d4e2fe5212e97911aca1c3fba4214914494e958faac27d8a27cfed31524f89127e7a13f3d13f593c84090aa527dd215d3b57d2f1ac48a0ca194541adc4191f29ca5a99eca29229f4aaec1ad470eb150eb1f2868a8878f9fd5610f2f27e06204409a27329451cbe37a5e4fa4576a3)
(k 8 14 0x47d6b11f3f926ab12abb09f5d93d49ca3c7c52a8f2f55d0c9793e15f3c9a25a54b2f14f21e5f6b3d93f29e9ea872f08124d474fe9e4fc8f2ce7a64c9e9d551a1c544f65e2168ea70a5564a0cf50e27b514a89721d471f55c0c7492a124755444a9d35357d5615649166244d15dd9c9eabe9b9d4b19a6a4a7aafd465e2953d254a1aac9792a3c92eb35bc6c52537b791ea18a79ea5231448a4c4467aa7598a1aacb327aa3a9c49b16064bc936996f59488943a0c7c88d1c8f91fbaace9522224469464f22ccd63445593e914acf49e8c7ad681b8a2257ea2688b32ac9f48cbd773b))
(br 100
(k 8 15 0x1434ac9328695a7c5ac9ed7e56b713627e575314e1ee4e12a4cadc3da9c9f958b3ade3f3b0a726caf24e8e294a722c9b1ec18abf25d4e57a4e7624c9b9793b4bd3f030a740cf612f3b132855ba5e2b43c90ab714ea9a5f03498a721caa8fa47aa69312658ebe1f676a9adc4353749cbd371b0912153d9d93b938438914acf63e2435112fa3a9c9f94f9dbb497b645465f1f8184ac0d1f2a6308d68514ad91324f92729e93a1d1649d434893d4bb8ca1a3ea3aa6979fc20d0350e8e4853d9d93da989797a9e5624c429264ee7a90bb49da7a214a590a5ed910a579214bd27298daaca1895a984aadc9092aab1272f8d89314354cf4287513b58521e93ded53ba91fb386889f48e345b957739ea54a1a1e93c84b99263151fa989f29e872f9d84854a485225547d50d1f4aaac9e93b4aadc62a3ea1cbcb1aa62bd2da1a7e56bb)
(br 91
(k 7 12 0x5dcec2b4992953b4b51f1ae85558e92a5772b0e21533da08a5224a990c6c293594f44cd1c9ed4c3452a31d7152aec51d534bd4a2953228d474bd535caae5627abdac638d572b12a43d2f52aee761a295156b917e25eb3629729917671906b1aa659a963711)
(k 8 14 0x12b40cd3136314c78d976930bb8d8a32e4aa94f2bafcbb21e5624e9b95d7718e87a1881d0c2a57e3657214ad95dcac485771baf8818a95197228d7e5dcac5f98e4ad7743a38b323628e56c709595aeea6ab1523a47925471afd4a2fd3217f0326c62b4d0e10354b1c5994e5790354b1456afc53e6e0df37878a983aed262e421d4a0ec43d0d5a4f552c72424a8a99eaec38e562b4a981a4e9cafd573b1523d8a3438b32456110e3dd45324ed1b26ea38fe9b2361768f94e639da524ecea34d327b136875289b54d431a62a5773b1665d854d3d3762c6d272f12b5c881a2c819c72b62871d4d4314a5492d62cad769f)))))
(br 136
(br 91
(br 141
(k 8 13 0x2553d12a90a7a5d93d5993989d3c4857659cfc4857659d2c4191f29e9ea9d6658d562eca74d89ed3c26d8e90d74b1d454949cbca0aa2a4941a7a6ea592f52d215d89fa629cd9498d052f4d97358d564e5414fc89a932f17e90cdd275f085ba8e35452a7294a39459ddc719b28d17664a72b1d069a2ceaf937c494bbb9ec9ca52a494e8d17f41aa8c958cbb91aa0d54b1926bb9ecec5cd1320cf243d2a5bc3e9aebb29d3621c955591f12aa75983ccbcaa98e6cc4c4d912870da87a552753)
(br 137
(k 7 12 0x55c13abb9f829506bba78b94a6977709f5967a61d63584b9a08b097341a7a7e0c6cdb8c94aee975f2564a49d5d8bb4dcbc3d91aa08abb8e565044eb0c255c69b0a14b97e936486f2d290d7d4b5d8c755e7212729544a5cf53f3b2724f851b8d3ba5834546a784ca0eaee3958c3aae51b8c9da4cf610a46926d907325ad257c83a7a8c41b1d7624a98b8cd3aec41a4d3753)
(br 157
(k 7 13 0x4f65b531424da4caba7aa4a62c315611887254f62554ba08931d24ad4cb9aa649d057610f44a727b3a49cd05871f11aa093e2fd2517f5d4f6de6248d27d53ab93d256c638d632c671a349f5049bd4d7647ca089b9ed41236deabb8ca0d8d5355973155aca7aabc3ca3afc4f6deb1aaf3761cac58c9ea5b532e64da4d7652d1f23e499775d4b44fcf5872f)
(br 149
(br 97
(k 7 10 0x17150444d657330e2266f4b2e24deb2a0d8c564e65c559bd8a331eca4957f2ec5747d133f063b88899493243831dc4acb2244ca4873d9652525ca267f4713a55d4b94863b889d4389d4ccbc87863b88a3948e32753251d0f53)
(k 8 12 0x58ca0dcc318f6a30c7b186330a4dc9d3ee0d472f2521f52d51d1c5ea5258c87b5cafc18a3adf7122abd22aa8d7c51ca6d22eaa3564aea72b1cbc9babee9a7d4c9e94b4f6ca21cbaab34f3d9494f51a3363da8c954f8a369cc74ddaf10e7b10e57a5e8214ca7dc4ed083b1a9e579e4aba545c5463da1ea61465f12a5f9474f13e51abcc98be3da1e8ee317338c9ed94d21655da8ce33d8b9a0c5da8ce346841dcd6328c51b8e8229e4397d4908522d1aa09c6b9a0c35f36576ca10f591f4bf4694b1ed3fa0a8e8e28e3074f5da3ea30aed453d5d94e8fd8e5e14f5d94f2bcd7a3a3ea32de5d844a8c83a3a3ee9112638d1294af35d46aba54a394e8fa1ea6ab))
(k 5 7 0x2ac4aaec55d8c5668e51f0654cacd1edaaba834b)))))
(br 100
(br 97
(k 8 12 0x26c9f10a4aa84488479749f4293745aac429161346148a94295222e49f12aa54585094b2923c9dcdd5ec529627ea9d362630631dc44bea29eaac4291b2995892c851326f4b4bcc1cf676bb0a52ae3e1565c94a512d652ea6a3dbcbf28f2d95a067f2265f939a5a5e07f5fa5e45b88bf2ca4fd2c95a773d4beba1e47f17e9ea5e4727c732c8a5d9555284ab2bcda5bd2d2fd2a9d03993f3b528a3a0f3b5d95e93)
(k 8 14 0x2b695a9d0317e4f4bf539162fd214f44853db99cd1318e9ba4f535d857a74a74d839a9d0317e53a6d0f3b09d11320d4a5393a7b5d86f21d372f12a4b5211559ea432b5c852b8c9d89845b14d929c89a5e9d8194b257472573b2969ea5f6324ea5a7a4ee5f5313b83a4f135da7c494a3c852f818bf13b26ea6af898af29a9ea9d2f15f538d9534bc838a16393a47cec4d92f9bc6d769312d49dc62aa22e5b2b46db22a2b2cad271231b5d96b51cb29a449dc6419ec364e351eab415f840e8e9d9ecaaabea3a77412069f908505c6b1a074716395a068dd7c58d3ea0cec41ede1fcfa969554b52b53a58a989f2c76b51d53aaa3e091a9a9daf2b2c649843dbc4aa4ea71b083a56a65551fa093f3b9e89e9cc9ea3e832a28f8e5b28939ec6d0323e92a5a9ecee5eab))
(br 97
(br 157
(k 8 14 0x85294acc3c62a4263a1ebb176a38a59492b71a7c5d9c638f0a544509837517687e152a274e351c51e42bb149b98bb58e82a5a449f12b18f858fa9298c3d4a2ec71a948f93248a75cb5d12211a914e94a6085651291126acaee3e17e9d294c1256a1948b0dcd4ba3c9412abb38c9e545294eaa613c57a755318a4e8bf718955de9c51d7687e448e0a12e5c64f2fb1f18b532e874d6449a54bf39894d4d3e284b9157b7264b39cd5487a7249c92c1c98c3d7641c9cc9dc62422258ebb4e4295130f8fd344a98a28e9109152c3cab92287a7cca31d472ec1ccc6daace9109552c3f0655d4718a9143c4ea7d3251c60c3c87a7d673d)
(br 165
(k 8 14 0x4a5272b31f34c50b2e38d322e50e169b7d56520f28b38cb4d46e2285255ecac2f58b031d72bb1e2df87438b4a1f91242b4a1e8927a92dee8e10f2ba24b8dec5c5124f56d40d0fbdd1e6e43eaf83112b7ab29393187a064e6276b1c62e36f3b84fdbd0e9fa6e17eacb8e4e49c5fab25721e1f7713ea3aae9b92b2ab271dc92aab370fe87d89672563bd5c95d1ede2baaacac5ec94b2aab29ac8a32575796d4c6c4ce4a4ab276b25fa5b2f)
(br 149
(br 169
(k 7 14 0x3028acf45450f9edd565495552261ae7f518779b2aa60d3d3a52fa48c5285559c955a08a3254d712a92a85559b8e9132a12ca6067ac521e9bd54a256cbb38c7785181438f243c9ca82a3dd52a2ecc574a276f3064c8a3d89835ad8eb489cc9c519a737cf9735a537ab85daacd3b795550537b19395261f592ae264a19ca8238c50e0d5b9b851e1d6f55e8f2d)
(k 8 15 0xac95cacdcc9b9599e9375be8363171aaa829e91fa4d6c55ade5c98e47cbb31682156c724e63a7537ac8c723e43a8d21b889bd655b94cfcac8952b315b69414e45fab33f526ca17631cb98f9c74121e8faaf491cb39112454ed545292eeca9ccfeba1566397231c9d239592feca4fd2428d595963f411a7c3ada4e89d4fcdc94ce6aa4dc839ae5666e6317ea0ae6c28a55e8c14aed4a0a6e26e894e6e7819edac576424a49d518a31d93d3385eaecc52ea952bb2137e4c4c545a4a71cf6de274b92ca44b1d3738e5a17a8325a1c6a12beaaab34c559155a58e4edccb7cdeb2314bd13248a7498ae57f472e6b1a8e5449bd6cad99f62112ab21ca4ac62ee7ec755c6b97d6292550cdf0a2748fa523f9764eaad37ac9372a292d1d7f2f))
(k 7 11 0x494d7394adddc16996a435b9bd1c526d6275362249d55cbc92a5f3f15b2ee4e43d079b95b8f8bb17344aac525135b10e9b9784eaad5b51d3f1572f81d4c2ae6e4f68e27a791568709bd664e96a56a624347139bbaa6a3c9eb6e32829c871ad73947eb64e4555875ced6adc7eae2ed839f9292736b1ca394f75b08f2057a4e65220d73a6aec1dc87379069ba989ca7b6b2524ed6c9b2ee5f13))))
(br 94
(br 79
(k 7 11 0x1270f6559772f25f4b051956a5cb5259b8449b253aae5f0313727aa5ca5a65182bd5f4bce7374a5764f4539068525e9ec544492250a5453aa6a3a5f2555cac51966499764a4932eebe2be96ca4b997c4c9492906b9b9cc48a3d762a76153d3d5988f177374a5261275dd4cd14e5573b)
(br 85
(k 8 16 0x256e920629e568708fcf51595a544ad464add215f399072b4a8d34ad0e3320640e8e46ebe34cb39d8a7cf49ba375f18e17cc7419a681d1d3bc482854631c9ea3e5f4552a4388974cac83a4f3b40c255ae93c6ea67b17e818ba9cb5d4f656a593d40cd32ba9e95d4f6ea72caea646c546ba9ecaebe1424f72a72cac47ceaa8b4e8e25a9ecac4aa969eaed39396774126e2d73958e9e6c9251b34fa8a8e14f399e9292b3391634499d50972b0d44439ae4c4d73a69eb1d74364bba88a194a8f250891831f3a70aac97f3d95836abea4d4c43cad4b6994f4fd294e45fd049ba9eb0d44ada3ea8a535d0a525451c29265fcf6362ec8fc952d1773d9dcbca692b47d2f9e9ca17f494f49ec6c51b4d038a89497653cad034ee4a8d)
(k 7 14 0xa129c294a19ba4f5344c1e55e4b97ed321ea3a72b3176254975986b16cbb5182852ed30fe539a689a8c54d136b92972a8e51ca79cacc24e7316c7f236915094e518c714795c953d4b54abb3dcbc276972bda6206566572f51a1c4e4f65da0647da64c5294e63656c7b2ec3dc0ca9b4c21c915094b1b978b5ab703a3857a451315e4bd42d30fa488c743c915295ebb067bd90f51e9e9cace7693)))
(k 8 16 0x3149521e9c9237754c628c5256aa8d172628951e58e4ad7ea52b23e89b5f89e9d53b4a4f626ca31aea3a727b4c96351c9eacabb13b4a5767b52cbc2fe96ad8a395a064ada6294bba3452d0676234a3a965e8714bcaa9a4ad5b52e8e18f2b46ebe4ad1f49d4b0fc4dcd6a597e57272b2a1c2ecc131e57472569c9225dcecf62ecc71492ecf4a30ea4189b4e88fcad4a46d7695a98890ea45a768517e48912b91315d853966912258e5fa945c96660a86822552127a49d29aaec46b92160903639776f121819664558241d275dd647d106519c65ad21818bb9dafd1aab15f4690f18a914e448942bb9d8ab14e57b1462acc89aeea6167634e489a76bb97a4c959136b889a84b95994b0a35ca532b4dca5a57531c681a57472572f62897b4cce8fea7cad135d897c0c9ea5e908ab43cac2eea697c4d829f)))))
(br 148
(br 100
(br 97
(k 8 13 0x871e4aba7ea395793d6cad82feb7775ae4e55d6b15e3dd6c276ca5aeae96a6c3caeea62b757136ad95f5dd952d97c4cb2a72879659385fab3572ae96ddc38d6faba5ab2d7cb7a5aacd4e274b15e4e63e21a295454fe0ca2db5419691f2d263c1c5fc9c9e97f2fb289097eab17bbba8f5b52eaf4307327c2de62aa98aa1d950a2944ce4452d9497ce63e2b2a1d5c9cc7c9294baed9542284bb0a1aba8a9d57cac38a62516a2a0855c94e5409255ec2dd5cb2b1d0f15f45b89671833d2f35952ca0a62bf0bfc6b072fae90759c8392fb3a6e650daa298e87e0c83a3e878a152e5e7b1a75b98e9bcac5fa9620b229ed070a18a52d753d15a60d16433b)
(br 85
(k 7 10 0x8343c7ca0aa72725e49aa61532771cec43acaa093e2f4af47c43b8d0615a9f27b410d752e8a5a64a9ecbe862143990627cbca5a1ea72b05497f41b5abe97843cf52fa996554c4ee7b41a18872fd21326a9cbd271b)
(k 8 13 0x12b29cbf10e21d7e4ad1b49c236a91e4f639a1d4f3b0f652c5094e7bb28831eea62568d8f687a08a120c7b2e4418f67d236266767346adc54e1e2dd4f54e269b95741e762845ba14aba8e9bcee569f21e8f84fa5f5b25e53d2f4f90f5ad6e7b10f5b97e59553235415792143c4b96d3f3b07b2ca8d5056e4ed3e8b898af2fca7a7a5155a6892f5fadc2354e5056ee38da4ca993b83a4e25cbf21c930e324ea64694521682b72765b9da49a7c1b293af9064ccbe2611aa0aa6b72822dca721ea69316549cbe369b09d838a171aa62267b18e3ca34afa969ed942349d26e2626cf3531134dd056e14a8326c418a1276a67b0735093a20d36b79790714b5baa697c4c879594f60e9394326e93d4e5f3b22644c79a994741e872b4f8a1d7c3b98f5318f2f0deafa1e27d533c93797a425fceca9a5e5bc6d26bb)))
(br 170
(k 7 12 0x12716e24cab8d851aae56d912b52cb328d6e498a34f556256a161c7c56d4b6c58250ee252ec32d2b630e86272c3a589f30e57571264f54b1a6879769c9eeee2a41cd4f60dc4306bab895361204a590ea1468297612b54252d837b1cd39619834ad3d1e6a65455721d3d2fe833b)
(br 162
(k 7 11 0x2ac5192713286d31a651caca98ab8da0eaf0d789a5646d2bdcb6450d7761a5e5054ba98d3a3c7c52d3e5694b6b91f43dc6a194b9591f43d2b2972f69d5c5d94730eb647d2fa5cb4a092bd890f2f64f4e6bb6097730d2f20eada56a1e44a1de53d56a733b)
(k 8 13 0x1575442dd76a0d3ca8a9e71d6c282bb899a7530a32fd869385baee2697d0c176bd97c6c1475f4dd7aab861a8d7d4dd432b0fe509526c8b71873b87861aec50d565bab483a4e9fbf96d13f2db891f4f430e3f5d959712b450aed471375ecae2a850e3a58a1e051fc298147c8f9b5ab8f4551414498211ac321d4285b69414fd4709950af48dabca3a7230e571f29630e57572e2878bb30e56a3a733bae8c0abcaca971f12e5ad37cad5ca3cee7a137a9aeca3a5e28cb9285875b2bea9a3e93a5f4b28f3b96b14969b2226c222487a8e4f8369a5753d1a72d3885fa24a93650a2dd474ad320d95d93e87d34388619e5435d21e1c53f2d2833dc28284f2aca435d0d33c8a1acd3490a633d1432dca961171548934b512509c4a393d95a658aa5))))
(br 151
(br 157
(k 7 12 0x24c9b2ccc32264d8a161b252b282a48c958e9a3252b9e89347ca7a2ab4c58bfbaabe628a524f2d2f6a7d749b8b329e86a4d148ca4f65c68a534f753221ec932dce646e9f5d2972dcd927466c626eb729e56bb29e93a3e96896b1495ba8bd176c5a54c5b2a8b39)
(k 8 14 0x11f484325393c94a2ccc34e4c9b59ec90d2c18d971e62a90a6ca8a7a3268a5ac49b24f613ac318ab193e56a8c56aceb62a635cb7a2af46bace5bd7c968d72dee658ecb4d5d8ad2eca6932c94dc4c4d853d4d545036151626ad9395853751696177152622ee9327a9b4c8f99234e8e5355f1614f53ed32e6b095a28dae49ec65368ec35d8d330c69986bbad88fd8e974317e5393e455134d88727cadc4d465153754da648519292285433ae0ccbb06add7c285722853a63a1c245465293e50af5860eb831378aaf42756e4fd7d772b1423f92e294995983eb64a14d84ca6c4c91a9cacca68a528a3fac2958eea15eaecf629c5494ed326d0e1ccb2a0c8f94eb32ca50a6d6e2f54d66c4dd764649b5b94ec917a29ad92f57664ab425d4e20d6e2a2c72dd7763165af932a687321c915ece5271b))
(br 157
(br 97
(k 8 13 0x2cac92ec2e6c2608bf40895565430f123312ae2949b28aa4a861f2b15a55d1e408c927aa4d1e0650c8f26cb3294a4a6ea1878a52849badcc72b69fd1cced5e572130a324b9ba89d25485b2c649e96f61559a2aaa2244a98a52cf565556d6614935645668a9ef3da5466ea5150f2de8791caaa1e732b2a3a1e895969a1c6de8ad44cdc6df1e43b1c9badd47a19675654b9cc7cab8a150521da9af2422ddccaca7a90aacbfd3895594a5554e36393908552cf44294b4d2965fd9555be8af2aca52b69ea92a0aa35d4b48795a64d35559b84dba56727296a935952ea727)
(br 169
(k 7 9 0x29ce32364de565264ebb176d311f4aa26b317689a6225c9ea9c4aa7ac718e5392f678d8bd324c78fa4c539074aa969e8a731d378f9554b4acce64eab0bb4c626255138f8952ab3d16777137678d91f44e56b7)
(br 160
(k 8 13 0x2ecb32264d8a92844aa9dc681b2425485b28a72cd8a4ad61a291faaa348da2693922aa8e395a942fca7234a5719a6295368717618f754aa7a4b531898c9236bb909658c8bd31cc98fa4c31ca795a3227a4398e53d4e4f6ecba94ab2a8ba18d94362ca16145d9936509f55938a5c6cac97f279c94d25664e156517fc2d142be7b558faac50e425567aa5893554ad1c6a2aee262ad55166ad4e63e514c726ca1ac6ab28abb4de56b7)
(br 178
(k 7 11 0x314950bf71a06c9166bd2929ca328d12b7497e4aa94294bf2bca771936245a6870a5214429ec8d4893d1ed9246c257424ea73275daac89a7a9c90f969139889d2145da5632244c98fa4c2545dcf6360f65ea5a98b24bb898ab2cd138f9132ee56b7)
(k 8 14 0x13924e952d2b8a14c50855da94908b4a4f754299549d2a29ebb51d4b4d236b491b25972292e334e4f5d26295a3634e4e8fd541a6bb5bca5a7aa78d8e393a3e44d6e13d8da26bb24289a328fab48fce496a2669c3d2640ce3272d3438aea7a9511b5da94c523f451c669a1c5d8e389adcd222693a3f55063c6d6669c3c9eaaa4851fa2a44818aa9747353dc6c90b728aa516669cb61e1749e9cca6a7b4f8d8772de2634e4ebb18a43d2747eaaa2ce4f77718a528c518aa5171326c375cd8732245858abad3eee31575a4a7219590922a5122c50ea4a8936289152dde7a23f7723f390c595d26aa1533d21f2147e8a8d)))))
(br 166
(k 8 14 0x1c71f49c59539a59655067a90c6c286a7c84a1cf4719674b8d8a0a87214f52d4c62614b4f6eeb293da0c6c9ec4ed6b72b61773f55c5d63f5b899374fe06176adc4d27a190310655eeb2743e96157a5a264f606a1c7ca5a869fc8434e96a1c9ed65ad4b4f4285418fcdcada972d2965053da1a7f211c6594d3a58e34de8727c1b0ca28c351aae56e1e8ca6211ec343d039097759490d0490aae375f23e30e4e47ec615661c9eb652da60c1439871f4860649d1f40cd323e93b0e87472deafaae56ca58d7adc4e5a2dc9ea4c2dd2b398d8e346cadb0cada3693146a5a7aab8f8d32ac4fd2d8994b69871aecaba1b0e4f53)
(br 163
(br 149
(k 8 15 0x3a55952d3d29e571363f9725d9036397e8d12753c9b4190717a63c9d4f35d46719ec9ea0e47d19b2a8aaad0455d4f26e2a17aa393d4c8f8ab8197b5945d2250a0a1a8c954849b378a3484beab1064d9467550895294a1142a35eb0c539462f51f4845097a8317aa350d562a4ad294ab2fca728dc6146e32ad45699651c6318a12b4a324a325d1465091c50a25868703db5c8753d4623541a1aa6132d9a1d4f7194f26d7628c871ed3f61adc285865b9764a9462ec9dac89d146438bd4aa7aab9395b4b53d51642256329f)
(k 7 12 0x15b54e5b0f4dcc18a12eaaba155614257981baa735b52d0f2716e5598652cabb1aa71f05faae4e2dcab8f82ee5b0f05edccbf86851aaea72718b458ad38d3d55ab71f61d0c58c5e992af2b2c3175595459ca622ae7a878f94b56c5198e4dab71596864aac27cabbaac3371574390c0c908a9cb61e2ac28d57539394b182598a55eaae3ed3))
(br 169
(k 7 13 0x2571f0b6c9c63c7eea8a91f3a559aaa545563f3d24e47e56a326296863c7e5628c5d5153a957832ba9698a2c76dbaa2abd93b0c1af1396a561d4a8a2abd146ab93a7c44e5a8d95b46c64aae3e931369894b8fa564f463a5636b7)
(k 8 13 0x9faae325c71f49c9baea4c539a586be15559e94b53d75516431b1464393e47d07b69635467a21493d746bab6accf70a4f48f9429510e8524e8fa96ca47eaaa2cac9f857c9cc78e350d0f1f5594b50c63a6ea2cad7a4acc2aea8aaab1fb8835e3f4352d0314352d3f55a1c47e86a5af489a86a5dc6ee4f435d13a1a7f210c78fade21e7f2b1c647e8695cdca594b50d7252d5750dc650d8e50e6f270a1959275d9274f9932dc1b0c4f54f96a6248531a1a6e9592d41c2957590cac9b9374c5d25d54590965516971b5591340c9fd2c89d0d372432b61d7c71a8a96a6252c61d0e3e2ff3f4dc9ba7e5ed3f8fdac8ca435f958a8c853d52c90a7aa5dac4aa963154390d7e36b7))))))))))
(br 131
(br 97
(br 139
(k 8 14 0x32499434e94742b65b5da529eda462a7ab5276b1ab27495b4ee328ed5c4a56d58cb7aae9aa7aa4d66562ace32c6accaea6504abca68715162a0a5b4528eab8bf5ed738988b2ae461598aa236f2ee560b1a2aac69a269b0c5b7caea64a50d4768618b6523ab1aaf479dce49e87b2ae4644cbdc8eb651d7b1c658aac57a92bb2935ba1c8458d4518258973598a8add6642137635161a15e4f9273b13e6497258aecbfb369bae65fd6c5fa6e41a6e3333)
(br 145
(br 153
(k 5 8 0x4cc65294844a68a486d67b1264e4913249f3588ca4457b248cce4f75b0bcdfcacd1d4f8c9d33b)
(k 8 16 0x5755143cadc9d4517209fadba6c2a8827d7a50ba4b9324c1a0864d6e932d1430df02479253caab391414664e968bcc6413295aac46720d6458f687534a08f6233492b522ab90b8c90a5a9c8cd5661a8c94514a4f9472d28b3976885242a53552515b51dd28cd15120ad514c7ada772d0a13cce450c85272909949d0f2d52d8892da09459491d1554896b119c851d5f3ddec2bd163ddac3261a536235b2dea3cae42c521a27b6327b5114724e770f49c4a959a3a9a9ecb45aa922ad2b39888b1c9cbcce6329d12513aa3a88a8a8f19a284aa6a5aa8a2ad4719182584ab2d4a3516332509512b55489462ad6b11223299c84f6a29cc461e1c67b16a2baac2eee39da86b19ac266aa94a335b938af524a6a4c556521e4b5a69392d49555c4457926a4c6642b1))
(br 148
(br 142
(k 6 11 0xc5272a2af45152d1272140ab4908813368aa50a3cad43ab8896694396a72c91213692d3c9155149dcb50ab913b96a7299093908af24e2a23c9d9dd9ab1)
(k 8 14 0x314ad294a4a7245427ea2799693ab9136a1a569d8a1d9d0e26c96a7c9d8989695f13136287494b53e7925aa4a1eb22acaf2869f9eb04578c23c9151e65a429454cd2b4ec9a88f3a91a23d3f131251d6b27909fa2a1e8760836cb443b045365a609e4a2a7572a11854d65a2ecb19389c8a14ecd4c50a4b052d2764f5576a4a31452a2493908a7ccca799b438695b13596cec6099a4ecce32c907912baca1d3d609720af3cd649a97eacae62a868a2cec5fcce320a3d5d4950c5642d502ed07835ae9e1593c9633751c2b3559ca9f13ad8b134c9cc4ea61699fab6274c1b5a8ea9d6656284af2acaa94a791764fa14a893596a744fa1e93a7ec117e6285fdb559aace67711))
(br 142
(k 8 13 0x4ac95a276b51c9cd4c5aa733b2a617abb13e206c2a9a8ac595856c54c54f45da5655d1e865953d51e76e90814d549336a21435dd44a1cf42be8747908ed09b4a94abb3165a13e56cec9daae72c912db792da388b256a327d8a1564de0c4ddbc95a87478a93f10a6288d3ecac2ad0b4328e89a7b3b5d82cd9cc514a7d50dc6b90b588a829c89dce5c64acb90ea44926e98aa649fa1e648958c89dc668a50d5f0e355937532ca5168ea8ceca9a76799c879524994e449e76b09569b93ba2c656a15647abc930a3aaaab958beaa32ba9c45398a89b91f196682e4aba3c0c555572b0bb49d0e42b1)
(br 136
(k 8 14 0x4fcbd919486d74f1364594f4dc96d1dc76315958eee9f959116b9d3e8e5dc9092155706b5cdd4771d6c26b5ba6a7256c9b9f95b107835ae9f132b2544316caa6c9c10e9d20ede5a6f7599f94d44d6d2d250afa674e9a8d66b60eea320d8f1366f10687b1965544a6a7f5b44d6d22a555824f53b5909bc1887a1d8fb797763b58c5decb4cfcbdad2316436f2d2b9d5e8f2b055ab6e39389b29eab9295b306ad8b4dbd57acac7152df0f062d6563b7959adce657532c6ae863a7519a885756a60aecaeb8c5a95d60d6c649d22d562576b25fd464e2d5352a3270bba8a7b2b8795d56c5a9834713aa9d467e2745ad1c62a7ac927b0f13a71a7c8989acdcab74879274c1ac90f2ae7abb96876de45597f510ab71aa75b51e733b)
(k 7 14 0x11528a93a9aa3cb495a6e86a5a4b5934922a2b29e90e5654558b064a49cc91365c889aca8ac196d0451e2a03eac5599db064a2e4c196ce4899134ce8229eaccce8e27499ad4649732d0bd488b15ace6771910e55945586e2b4a6e53ebea094f9c8b930499c9e1a2844fa8e9cae4c92b2a4a72a0b065a123391599ca82c192933048d86733b8c860d04286e2a3c84769264ec65ab35))))))
(br 106
(br 85
(k 8 18 0x14750d2b25b2313f5485a9533f1a294c6ea2149a1ae4b52a226e8e9e94345c95d1ca3c8d5e48e2224692b112358a4c42926a79091b4a4e345d4748e5a21c4297eb922290a44992869f9a61f54395a36b18ac748daa626b0350cd3a3921919211a6a1a7e8da1c4f54d90ac572192548a720c84a9951a193d546462f5498dac49eaa69f8a8a5ae334e868da1c96a563b4f2524ad472be2a2469f2b63229c57ab2a4ac4a922aa8a8ed117258953294663b45296a18916357f1929f2b4526235527aa8c764646d232b44ac7494d552ba9c9c4f65251c9f2b632274b513b5149d3f1929593f2d88894d146890a5ad445fcb494aa63b3b)
(k 8 13 0x24448d54ad28e870f2a994b358631ce762943c92148952b94ecf69f091a5a762450e4f8e62c4f6a707b5791e52d2b538a2abc978b8a2a3a8715e7ba3b4c8b9039194b0f695c0d3e8314e0a12b6a5cb4f2b94f83dabc28e91c85195c91360a7e0645c4754f4769a2c2d4fa4ed1b34d2246c8ed1488ced4a22d1b2a691a371d15ba3aa7452328891171ced5e2469dafc2d97ea9a46af05bad916446769f89a4c44e2226b4b4dc89cac89d4d3e4745151d81a7c40e3a93a394b48533514aba5b1d8b84f91e3ec64589c64b53f89c44324d6478fa94c76769b))
(br 94
(br 139
(k 7 10 0x832728ab5621a667b10643858a2a7b57835a1c6f2267b4bb4c69847abc9f89a4c20d37499133d8a2a53131631d3e89cc4c4ee728ac75224454abb1191da8cca42fe2a8ca1ab92968a237534aca28e39cd0e3a1728ece52d46e76ab)
(br 142
(k 8 14 0x8f57a0669c6c579a64196512257cf526049abca7a2dacd65ac51decf6516572327aa9a461263db4ed65d851a1e574710314571a077b3d94714aa3d0d135da569f0b12564626f395149ccfea64e6862e4a2a5a8725448ca7c0d439ca7eb12ec96a9e8e2a4b55142368f3a64629ea6a1ce67a28f3917f49139589224ad131122257d479cae62a0b169d0c968b154c6c8acae52ab0875787b538358f7394b53e595474f42bd624aa7ae32526389fa1d5e4fc4d2644cb1a8689a7c51d293e922194c752a4d7615e87254a28bb9cd1ca2cf454ca5573b)
(k 8 11 0xa7ae6beab22a92d4c2e69e4952ba2d1c46d27a094152457ce64a2ec9327e96926ab8cceca094152539969399282ae7739576320f6a727c8324c9d93d93aad932315e5393e44d265d82bd7b919ecbb4ad46282af2955604fcb53989a4c52aec9d93d93aad932915671a4609cd6d47231392b72b252d3a98ed56d2991aae4e12951ce491a4c9c91e94a7e264e40f6a3a7d1c244f6226919ed4b4ad469f22aab5c82826b43abca727296a7c52a269313e49aec96a7e56d474a6722bc71d4d23939724b4b552aae7711)))
(br 100
(br 85
(k 8 13 0x2442c44890a57d1e064b45396303a193915329153a4cf42a6a7518d89ea8f2118b3e921aa953a1d44a1aa453cb6564848d8b190d443f98e57953391c72d91c74486460e32c643235c9394fd531624b5c743151afaa71b25a254b1a8c8e3b4f24a4b52b889538ba52272a3a7b2527f295792d5c9255293f1cb5127ea9129b4aae63cb4729354949548953398ecec95a862551b4aea60a92450e4752ae3129475c653d4c2ece329e3b439d83b696aca1d21286aacf4429da9ea5450ac64727)
(br 73
(k 7 12 0x1231362a703252a8a2e9b8d9771d2229195331e3a4e452cb53f718a723a74a94af10f152918ea2e2fe529b8d92d4951744499ca48da529babc43d3f88a94968c74a6729fa1f1d5dcec2fe5a92847abc47aec54b1e3a21eafaecbf12eaf9493f88843e533b4f8a8a731d4448d9119cca6a6485391624fcce2e15e5f98f5b4ee4713)
(k 8 13 0x12329249d4fa592711f4b4ce7646c2dcec9d9cd0e53c99a9ea9c9d1d51c76a228ececf6a709b876739d94b27299ceca9359591734f47491aa71323217253ce52d8ececf69f08710e66d2c7b51d4e4f8af51ca5a569f81a0c2be5a2464a44e2213a52c4e5244e3a4744b6531323b470e689a5243d2d253398eced3e4ac4793f132429ca5b1d4ee2ebb14196a4a888a78e853c6e52236a7207474382ee764ed5389a571d13b81a5689c445d896ced5389ca53e4cd214b45f9334fc4c998c6bb46e2e9b)))
(br 88
(k 8 15 0x1365197e26ea2a4c9f45d76d90a36297e4ed77392768b97e0ab57ce427d5f4160c94608935fc5445c7b9d97244d7f1929a9e85098b2b8a8d1156b9315634dc55cfc55d4c16a7d555564fcac43ea257cab9088b2ae73238e8abce460a7ca082e69a94d6e732309326e729fd4e261a634d161f55951c8c34c50caea6304aaafe46ab9389f24ca3982ab16356e8e49ea6e344c344c145a9655c8e9e27c89a6c5f9a289a4c1ad0e49868ce53e53b8c9c96a2457e4fc9ca5691c9d82ab2c68990f49aee7711)
(k 8 15 0x9b03fa67234fa8c25a92dcd4b528a58b9334f81848d58545b9abe1431b23e1e5666f3b49aec4c94a22c52a8e460b526ea94dcec4aa952624e9126ca555b1c265161bd4626e2e264a53d88326d0e4eca195e43ab49d0bb9da46e920489a24994985c9532b24f2355afc4b56549cae4f6a6564af15f3b10f27a089b48c57a7693aac20c8b5788b55a1d1a45c419164da1ca5a7aab4c849e4649e56ab266bb17654d174dc4d3ec113e25a8ba8e9f5d89f1134faec4fc0d162728888594a7c4e64687518276a52bd532913948c4526c5))))))
(br 134
(br 106
(br 84
(k 7 13 0x226b754c44d6ea9d0481a67471330c25658aa8d34ab9094f24ca738e622bcb98cc8c5051b44e724c57248d338c891aacc54cca790c742e5274764244cb9a089b2e6322431d1c699c9d132e672272e398cbca0a6249d31324b99ca33170a526e4e98843ab297d4d4b6992f38c97ace660ab49d5e6b9732114a5ca8e4612624cd75b14f99a829c9ec59d2c52e5a8b11249a6e2729)
(br 80
(k 8 15 0x11112359282306522dc48c4448b26722dd2390c4c12339888916492315652d0f474be432710f44d4b43939979398899290cc44a5212533989939325114866248511122c99395908b96eb64e4f63b697132524c9929ccc4a58a362a2b2720d8448c5192a3cd6c91d2cf624d1640d2f55a364e448b24948ab91a5f212baa894190879969279cc45c610ee331494a2244d23b5891c8448d64a0a7313ad949316967b1271b1223f92176926ab20d3c44d866990f51897c4c90c8c91c0c21ea324e4648e075b358e3186831a638ced619466b0e3619465ba586126a91a2e91252853d8938d92712241a1f2345d16771929488728e2222f3911f56e731113e88993298993913e38e7311122c993a2493a2e9a9414e5319792f9091b49d2176926272b94862a2829ccbd174d6664bd272aa454799cc4c27cc94e6269893993cce529b)
(br 76
(k 7 10 0x2db351231724f2f1234129e89913b692344cfb292262734955e5e4acc44bc5ea45415467221652156bf2474f2669b98ae4988a4a44799c8c11e65ac9252ba84a97f23a894725e9f8a89f26375267695456a18298ad4609e67246e5b19)
(br 72
(k 8 13 0x21d8a34d647918b4928e5263eb517a28c9f38ca747d123cd448b9464f94e186af29d2a28c5793e51b8d1f5e8a747d6b390c54953588a423c941448a7a4e98aac9f29e721fcc510ea709f4e64e89a4b0446d4e12f49dc6ad903a39278faac9f2068da26af9c891abca528e49d3f71a3eab90b24769214e62a5f88aa7c919da8aa3ea329cee28ced1571529e9e27ea3d448f94e64d2460d045593e47d4653ce51246d132731529d36b9)
(k 8 13 0x16d0954bd876309f25e9b25586242ed3151b48d5f4f1394d842ca53912d4d97a894fc4c48d33a38a7256720ab812529cdb53f272928ca52137473e919525024acc4a3a1e5a89f8a88d9e48d9c91b52c519dc25cf68d8531dd174f6283cce421c8b27e9ec508b519474e55622cab4f9474dc54ea3053907b46c8ba7b144587b22d464b9564dc54518ef1f3f897c6c485561ed472325e699464dccd4e5c55125b111564b53ea3a3b4114743c9f96ca4978c11e4b58892d2d559a0929a8ce512b912f35c4fc9d13449024a92912a49d13469026d093529864229c9520521093a9d1240b065a0a549c845793f391264dcb4f2c9)))))
(br 94
(br 139
(k 8 14 0x2a699b4cc316e5f9262eb3348d6669899acc9ca8a8ab4cf76b09f969c624ee9163b0a3271d652f282b0c4d6616b2d5151561d6c5b9a6498889d2bf1ae93cbd671b28a28a7b2de462fe263163615e4bc7d296989cc7d874b286283330915793e50aaaa0ce49ca832d898498fa48aa434cc11e5229f1224e586a128a96a965e50489941719dcb4a5a60a2264d8488a25194a84e626c29dc44cf64f9868924ea28a589987611a719a5aec8ea2a968954be4e58c5165ec14b6a64bc95ad84392b5369a961c661ce46998727a194b2fc9517f1512a5fa972d918a49da5dd94489da5dd6c5fc5636ab)
(br 142
(k 8 16 0x1230e3b1aea698b9a8ccc30e3e89ce481945546473f0a3314a791c9c54666a29511e67228caf4e54524751488a334d520cf7524e5c90e638fe4bd447924ea2a144cd27a89512a3351d4959ca8a9122669aa6d67b1399792f34ea6254b0ae32f9982a67eb72ab2f1419c92f30cb79fd4e263a4c92a686bb0f67492a254e92cf5349933978a4aa25aa72992ec4c952932cd6f1b02aa1db254aaea291f50ea24bc0aa876c94f030912b2aac45b214f51b66a3239f853cfc519c6a1c7c8f9c669cbe723246c99269d4c3aaa27194f230b9a8d0e4e4c42fd0e5dd4636ab)
(br 136
(k 8 13 0x262b910e8995591c9c9aa6e5be631b0872e6a61465595485468b997cfc939358d855cbc8d9f82ac3daeee3a3c9d1b0bb61cfea29114b56c91aac54cc34be26bb9f91326f4f4c6361768fb0c55a8f5328e6ccbc6c94e9f93ad44494e4c6362549193e48e8f4b0d3b4aeb2f938ca9f494e04914c67ec104fc8ca738c91ca556156d913ee30e3aaca4819c661d1e962acc54a46ca5271a7c71d5455b245096e818c371d1eb630c5bd4c4fc9c4a4b9d6e2669cbd1b5dcb42ae36818b30bb519672f12eb78987d0fb551c69aaaa956089515e5ccd42e45ca84aa3a92b553c8adcbd1b47c519664f86130a550492746d1f30a5fcbeea63471a277525f85acb1444d7653cbf62cd4616b29a8578f6aa46cd32ee39b8eea7511f25e4fc4d1bba91b9a91b47eaa954890346c5dc4d6b39)
(k 8 14 0x2d6ab13e55d7ca4a629cd4c60b0c8fa4e5b89faf8b930586564b0ba45ccc54924f39a9cd450919324b9988c93a461c66c20faa1cc5832f05d93f4542913548a2a45928c89ca45722bd311531360d048fa4e4bd15818c3a1897ad67b2ec93d2e67470f64f8a3a8a7b27db222652ba6c22ac55b66922a44cd53513068253d61304b998915127b2d463221449ccd1f25a52d8341173312a2a2c658621c9f24e52b8ca2a5a931272bdb224f455498296aad932317214655c8d136c93336493d45522bd8249e7213e50b042a296d2d8323619132949314abb2ad9329))))
(br 91
(br 139
(k 7 13 0x11d1926cd155b04ed16962629d4d945ad9c617250a6d4b28b5b59841cbc5068b4b5dccc5d9c628a8b2ed4b61d0c1372f254cd2fe62324b98e9391934919341a2c6c51516516b6a59c62673114b455993151557232b64d9575d86caee9626d610bb608bb26d43290bb608bb57d045d93731998bb12652d77292ae2743daecb3a5c7c26eaee32964d94b5dcce7313)
(br 136
(k 8 12 0x272c354d5b47c3249b2eea62ee9e2ed5357e9614bbbabf41908c952cbb8c5a4d5bafa2c25f6556d929b25e2e6a5ddd53a6aee7e53ca7d6d4b2b72f2a21eeb7539cc4c9b91653d591466b1ec8bada9629d562f6a5a2c29e3a15ed9a7aae7e28cc32cca7a968b16651d4628d175b16a5797298aae5b2316654eda5055b52d2f0e3aad7c5d8b549d4e26554adce4a9b5ca9abc53ae69e325393b4c51326b8b59cb64bb9894f5344cd5449d4ca7b8c5cbb45ddbca9a9aaa9cb651325cd463b1b)
(k 8 14 0xa547c47d874312fa7a8a98ccc0c399a869fc8531a68c13655127f319a8a132444b04b92a683132d244cee5c889ddd65b5977596bea99212cb31979451766bcc66a2845794aa92e6831b26643c27cd95095eabccca1c86264bcbb50ce3050a74af998c150426d3aa19c83ad5642142b29d5353165b1364ca4b29594d54d5069243ca38f899284c538c9311251ec28c9aeb6252a6a6a224c5a09ae9613ac113ab921ea13d8e92644e98a44ae51624296ca43589d3dccd1f1824eb8c719263d89fa4d1713172ab64c8c90889a32992e6621531b236b92ecc5388b5a468b46c8db8c2be369b1122069abb2ad923248f9164cd36992e5871d)))
(br 100
(br 145
(br 85
(k 7 14 0x14512b5d17f49f06ad8ea4ac84256424845c921a797f2d53d1c4a8ea9284be369198887122752864e2452522e3a4dd2751d5952d2157b6443945a3a6222250a44478710dd5523f3e2749a28502879392109348cfe3a25a7f52b8c6cab25f87f364c79697b282c710ed99f8a0952a590ca4ae8e92554b9f97338e5b1f)
(k 8 13 0x1fd4b35a3635ca5d3cf643a9c1d4f643abc51e969f07b28e875383b94e7b21d5e29d37297474fa2c5092914a50dacf615eed24296ca452ad71f458ed0d64b4fe4b6df2925276d1c41ccc10f8751d5f1fa584ca2ca111f45a949492122ac6a4abeb6c30a0a2d0e3d87b6389510e54b1d42116c32fd4a46c3669296a228b02da0e96152838d896e5d491e5168712d1124cd24a1668cd8e94a7b53844cd63d916a94fb8c51494c8444d536b3d84faa471a9c66abeb6152a71215295ec314eb58afadc0d1345862a66bf10e475312a5c6a72be3693))
(br 148
(k 8 11 0x11f2632f0a561c9c2aac193a726056d19a61d644d9774f96a7f53262296cd97a2e2aaa510e90aae4f5b1264f8a153d1d97852cbc9f7196519a90d24a7cb5873304fb342ae4e87295c6524930bf93abd1f0bf93cb5874308d2946f5d9574cd3627422e5aa50c52965a26d3aa125ab390e93abd86274af09b99a5b17141968aaabe7353498a13644dc9c274935d9372d0a12e6aa62ce65e15e4ed2c8b38c52e2e4b479a9a5ebb08b5488b57976931da2bd762bd1249a6d3f13)
(br 136
(k 7 14 0xab2629f9b3471214f9269fa5ec52622974f1369ccc49ca431d9791d8f855cbc4bd574b0a51743eace8713248afc955587721c954d851f96ab536975314e4bc95485575b93b8c3d88326d0e4c5262caadabe97b651f55849d6e2e3142555649b651fa9c6c5d936594a5c7c5d93b5b6188baee5e28462a3eaf29a8baed260afadb14a6aed3f13)
(br 142
(k 7 11 0x14e9330c4c90e44ce330ed67b057b0e8630e0689a2c29438e5ea72bd271b11b538a925f1b44db2295c61314ca9b0355cd9236af99a6c4f9262b28ca9291584abcc5418b8a3c85614c541a6aec262d99f8958f8a2a4e4be7e91485c651d1f0954890e52b8cc3a18952a45792b212922666290b6636ab)
(k 8 12 0x13152498d153954c9f2362563e93aac7195627432b058652539a9d349094d6089faf91f46d56a9d0460d0e2269b52d1baf8d744c5dea545565312e69a26d332f12750a3e283454bd314860638c8f95ec3a18af4bc9f99d1c96957a28ab9392712252aeca4a5a9ba98a0cb545ad852db3594c42a57741157b7849abc6169637926bb8fce6261572744c526b6a3871ae7398fb0e8624c6293a2934badb0c27e26275869b15e4bd4247d57e594dd7a322fc93d2e9254e6225b1314d57a5b454c682bb99899a6c9892fa4a82bb048de5b2adaae3717)))))
(br 97
(br 139
(k 7 12 0x25289052af7334dab69316a2665a286731126a4a5474b54b2a6a5ce6221774144529409291fce32269d28288a251a284b52ac7f0fa8927532c12b691a962b69999c644da9652cbf918d8a5f2d51539898892fc9b99a86b9)
(br 142
(k 6 10 0x1213891f214cd44a944396a2e255a254a23ea574a445950a5462248d43a48529dc52956898fae44989cc458a232b528cb32a27b27266a2cab8fa5299)
(br 136
(k 8 13 0x51d3f4bcc1a8e9fa5ec5176ada3e4e65e31607532629fa5e2654d6285357662a53272532f25f1f69d2c9f81ec8b43a44a109c99489ada658a4e4a7aa74d5d8651763f926772a6a0a5e2976b4be72898f854e972d142275333994c4c1f4bf559211573f438c14869a21d4d25a996294b2b2ab8f8a89429d0c1a3c84a3cfc9fa972d94c8c2ed364a9322549d508aa977490c643933474c52224ea7b044292aa1908a19689113a9929e54e4e8f89597a8672e3)
(k 8 16 0x2549b1c497a8e8928e910712050a48a9427cab8190f49d2fa4848aae3e13e89234a08694e66a9157b0498931978a6ccd43a49414a4774663eb90873b93624e8fad69aa3959585499785365ec1a08b8a1f4d4bc4bdd244a92a2a4e50eb347908c12e66213f2726b0f14393a5f4947e52a1099519294f9494d429b518fa656a24c49d3c77225424a53328f1f528a494a2ae821d347a68aad252d94a864227c3e93b492828910ea69568124252489a0a349913251ca5c3c9f509215597b4cd2157ca5821ec8f8629da6bada963d9164a70a22ee6770ab3f898a85497694b1ec8b629294ed3c4eafc10b4947e52895c8c123e23e755193e2353ab913a8f9512693347ed65654d4d67e47c9347866d251f94a663323))))
(br 85
(k 7 13 0xa5b05532a6d31c7170c171c7c5155e8ea622fd730316a4c490abd8211aa0cfd214c443c9ca515154c758e2bca51d51d5f86ca8ca7d2cbf5cc8c9aa72a0a8a8e941a78b923aafa2f67438bb4a94f514469173da826b1769516a6097287a5898dac8ed7e431b)
(k 8 14 0x1729b13a284ea38d13949ec458de18c6c9d5293dc8c2848caa49d5d91d44d6644c9d0f6a12e537171a681946314b997860b8d03a3a2e87296458de254bf40ce322a54a8cf626c51c8c598b98d8f24e939609ee5e17eb326e2e14e57b8c8b28c46e5e9b43a648d91651454c84f61dca146c9b48c28642a29ee5e1474b17e7b22d472362fcb93d8b94dcbd0e2d4a4a635d5162ea51524c4a559854c74d35a91162889a6d7e142754a489d357614a98b1c4a552c50f6bf918bf2ee2e2fc4cdae9b8d755d373ba2ebba9a4c14254a6c8ca22445374b5a9392644a642a110e21caf94aa58a53d191233d81ee4ea3c8d03ad891a66d931696a322c97a669b5c894a227189599a27530d999d1c4a5426c98b2f5d94513625e90ccd772709b9794d90cc4a590652cabd854f599165d9534bd174dc4d829f)))))))
(br 129
(br 142
(br 97
(k 8 14 0x272b52cea3b1427b515e96b150ad26d0e55d5626cab13e4d957214e4ea44446c85125443ccb4a8a5b3127a98947a4ce5da1dca508bab93ba3a7d8a2ac518ab44c6421d57398fae4a8a821c491628ab8f851ceb15256c59888924c4890ab0aa647b162231c2ad1249c7e3299091215565784c54a5695e939989f122a52bd8a2bc97aae3ec93224ee1e4851a4eea626d495044d523511223c89b26663150a33d97157d164da773910e6289b3a89b4ee6a1dc6152c85725245ac6490a328113b9ca42b9a2851e335f48d0f0891dd19488d721cf23f8af1e47fbd9ec51c8787a6c2b8ce3ba2cab949a3ced1e4fd1f1163f95e2cd1e22c459bc7f2328f2bd1c35a3e4fd1fb383723d3f23e2522a909648da3a1d56b1)
(br 100
(br 85
(k 8 16 0x4848b242910a572a56a18a1d4498b9522459214c53b4ac546434342a1cac92a90a5c4fd222544492a4bd3b124359754e15eae2552e9113548c844392ea9a8ac48d91ba8aae4d54e5888929e5e555314d84dcc498c854a54444553a8c8c556c6a8ced4326291a76a190c4b90b3f167a4a9eaaa62a1c6c56a2d0ed9122ab84aa4291539212552e48d3b2869596f5ae76184b9918dc6cd54a094353e7298ab33f43bb49f8d9a1ab229ced4a89110e8528698bb450cfe36922a713152b6642286910a57298e48a9c98aaaa1b665e12b46579489527d28a9c93ba78e5a4d9c7292a9acc4a7a763650e4e52157d0d634728ea98a1d4eb2245674a82567292a44a95880c52258c8742953514b65f1f)
(k 8 16 0xa5394790911e56252d9c5687352b1ca71b23b54e8b1b2769c653a6c0a73190e9743c6f4d8a7459ec0b938d454ad3b45906a71069b2bd0f4706b4398e2e6c39ed4e15ac70f6a7418539ec5f88353a1d372f0f606b5fb64ed43843abc578e6a69479d83294ab92051b4385892a66cec873da9d1723079438ab92f3b21d2221c9746d4a5687b46c4aaa58e102a9a5dae2fc99b5d361c61f58e399470fc97a64ad1d88131cd73b28e516468b0e69d9ec5fa1ea9a8e97a6c5f92ea994f9194d18b4f132a6cc65f1b538247514e52251e42d50e66a93b26ef62fc43b56d745053a452162891485db1b57a4c5c97a95a764bd7b4ad3b3d8d52d67b0ee539ae356aea3ced262f67b25ea3cad0627298c3cafd0d232caa7a478b1514b8f621e8e91cac53921629b33b45853499bdccc98af72f25f2b0de87ced369f))
(br 94
(br 157
(k 7 13 0x6395e53a1c7b043d1ebe9f09755c4fd1d62d31222a4972fc48d0ea727db24e4d91477191e87a46a0cc56214e992ce9eaa46a91e7188d4f68ab18c89721d4729da293122588b1378b116c51ebe919ad3e1af6755d4721ea73dacca3843cf443afc52cbdb215e54d456725d5710e4995b47588b1a369fb65514f4638a55ad1d4eab)
(br 85
(k 8 15 0x1510d135927151554c6564e686e325ea1a7e8db6450ca8cfed697c7c50dc68a86b46db2464a92bd2d8fddc988a8c4452cf5254c65e126d94567e4e5313668625b2f263538fd9ca89514fdb21ca3f90b518a8958fd5c4a86b5c8fa2447da78449ac950d6b15792f254a1a7a4aabd4f2b9314ad4327a95a62a1ac44e5a298c54a8a728ca631f1ab11e55b194310ea29fb650f47232729524ad2f9e8a1d44359273f6c895911449ac88a6abbaae57236a1a567f24e2a3545667eb1939a8e2c98cbc98d4e3e972c64c63621ea22a28da46228cb1c95846a78e64b90a3e931444bf2554a1248f0a53092b51e222b5027f1514fc408c2552a31b6ca150ea7)
(k 8 15 0xd128687113498a743cbc9f27e24d0e28b511d54f2323e4cd3e4e51f4ce8e272baaa2a6acaaad1cb9d4c63a4a8cd7e462beb334d6114f531a34531e5e4e53147ca9a4c227394c61e99a7ca9abe18f5123345a7c8cbb852dd4d35469e2f851b8cc75150f2fb59ec20d4e28c719065398e5551f50c5c98f3151a1e8e12e5188753c44a8b44aa961b4cc65e54541173111473ec65314fcac29d065989731c4450ea708753c8d26169aad3d3d27b39153b493d596ab311265992e294a9638a51528753d465f1b)))
(br 106
(br 140
(k 5 9 0x5ad1ca393d1679c93ba2d1d6a1395ad1d52b10b94f87b26d273312ba38a8dac43d1d571f)
(br 104
(k 7 11 0x21d4748aac0af4755ad497a8e245572569fa5e87222970c7a1d1d57151235792b4bd23518972b2888de872929ea561f487a1d1d56b112b519454b5492469794da3ce4489535155c7c47d335a83390e4babca3589154cd7e93)
(br 136
(k 7 10 0x224485023e9126d10e3d9393b43ac553e791562adc662a1428eb93693d10f472ccbf3c836ad2acd3c3cd262a2be9d9574f13b3cd267223d154f4a7a57475aac4316922af475c8a4ae62a2fcc71e4a492a8922ad2949c690ab9a88a4c5447aab475a95f2ad130fa4ed8b4f13b276bf2d5625c53b62d267291)
(k 8 13 0x2c228eb59e8bf4f543a88b0a9b4f4f52bb49e4a7a8695d6427679276916289dd3d235f89d9e56b4909f97a7626c752ad3ba387f13e559d62a21c0dc43dae8e999b42a2754ed3e3d947439e4558ab965431f48f4fa46915889d9ec9f62ae463830a1d6a31d334995f5344993f3b628d0b0ec52d562a90a3a6779a78abde6862ae7a122bf2d43913b5a98a79b093b2b47d18a5aa46924f4c54cd5228e38d5151e768724628f499d9ec4fe92a1a7a8f9434f51f4baae29e5716ba1a3e47a7e8757d3ba3aac5ecf648d8b4593628f43559479da7d7339))))
(k 8 14 0x1474f44089155a36b3087236af3584fd5687294afb3887a6ca5988ab3e826d6aab9473f4ed1ed12ce4996191893122e32a3619789ba987f123571228755afc4ed221ec26522938d890a2a5ad24894093b47b142952e518a327c7d234a54584c5351d516d922b39156454ea9ac84da0ca3e91a8727a959b29c89f8a9d44fcd427c874ee42a53c8652429cb15351b25fc5522b9272528d35a8ab98a6397eb516aa54c93b2cc9090eab15643ab48d935a8a641568756932bf6c843d0443d4426d56bf0bf4689b21cc534d264f8a8a5ac70febf55c8552295114c44890e4a936b515f0fa5295f3b9089ccec9998b144868a2c2a2a1d0209a9fa1d56bf5887b28e8da7e45aac9f2835915b4913e15b35194a51d55751282aaa2a5a879246a296c44468a34f5565253e10e996398a2ad7f3913e4f5566298e5fcc572ed)))))
(br 145
(br 100
(k 7 12 0xa3aac3c93ab92bca094557a623151f18a27563514cdd223e874ddcb2512548a8a514b5a735d28b4d8f8cd123316c857d4f9da6e6394e9399862565566fe9cd155d27f4da3c6453453eba92a9b51589391aea7a775162848cc42ae629da95b311156489475253728b31578ab245474cc28a9152b15d2544a6abb474ce320c32ae9e53677471275b2761b355a7d462321)
(br 97
(br 140
(k 7 12 0x156c1204912b2b9264a097a565328914f51d7251d4f4c9fc08751ae4aca64fe265131f23e488a3ccd1f4ca4c4cd825c8d54dcc72b3152621d6b31f4cd329d1724cec24ee8a514b93b9514f55b24d1f4382ac6f971634e5226b95a8f11695a76791573f9b941565652549dac2b50aed7d332bd1e9fd168eb1)
(br 144
(k 6 11 0x28aad28ea514a88a449888da7b044c68e2266ea12b21d6e23b535af856656b5879add3d0e28f4f565571515f4ee6e6b94da3b145291148843c54c54cd4293102534511d4874797251d56b1)
(k 8 13 0x1554d4b129e264ab9a8a2a2d634926a4c94558d44439561d4872ad6231d474cd643a90e514c7af959558acd7ca2af443a8eab5c96327b5960ce45594f08b449635960d0427e8e2662a4e44fa7251e62ed5c84ece54109f43953a3bb5832d256459569d9ae4dcd721eee639530912c91b3726f7726f3158858d449dab33929f311124dd634160c94ae95b51ec651e7651d5ba78b9244aca9e990875c94f48bb4fe1d29792b631564cd6455916b588badd3c439399d8a1a7bb5120a14cc552627ad72c622e7e3944bd3291a8899536733717a4ad324f676a6d1d8a4f47925455a9a4c91c3ca5e6709f9e92a1e49528c8e0d73d4bcbf33cdcad926bb93da3a1c2ad3b5367ac74e895cdca3d34a3a6f3b09f95cb99b9314dd1e4dd3a9912b4ee6eab16f4fd0f35ab6498b9bb9ae2e495dbd53a3a1d6311)))
(br 106
(k 7 14 0x9f419262654719146498a358c448c8c52c448a4e225dcee1624e927191225a947111553d93b4f95649c866e28a8ac844e5499d949a7c4427eb1a2c668eaf1194f853d3e464f6a36b9390b14591e5093e5593951c448f9631916262c866e2428cacc6b8be3fa8ca5ab69d911465465153b45a7c88a3290aae8eb91499d95f2ac31ea2ad8aba3cee22a5)
(k 8 13 0xa73642ae6f214b4a08bd9ca5ab9242af0d329ac590a5a5454950455a832d5c854c855f4f28e31cbf3154a96a4b3b0ab28cbf5c8a12c46c94258a94af9094f2bc58a964b3113e598bf558c55793957455ae4af2baa5988932942454b7714a8d273419d8a71269526ea9d644fcf43b49331662910ba90662b649998853d049f9da940f29f599514fd2d22b594c5461b29ca2b3755ae48a98a28d4eaf5e8a707f27e6eb326e9328c4995d49523311b2a3a7a28c4596655d3c9ea93598a95fb2890a2a9162ae42ac935a86b1eca3aac5fa2c4ea4d2235d5953e4256429e574f4c546af14f5789d5c86cd36621226c96b379da956311))))
(br 136
(br 97
(br 78
(k 7 11 0xac9bd2f5bd5b13d98a3296a5e554c528657472324ee4a9a93b959314b5191632ba397751d534c4bba8ea9d643067a395633b9b95c9da5e4f4b153c87d641e67a5f9633b0fe49cbe6e1fc9b8de910f258c3e8e6724a2449f7686b56c9327e97dde2a56c9359e7a172a9cc52d4bcaaa6250cae8e87131495222e491256999e93125697d662ac7)
(br 88
(k 7 11 0x14d2f435926991825acec498c1a68c6465314c89096a93242609ca8b9d95c5e99143d0e9da9a26cbd534a3cee6e4ec87a9a040f248a1c998a89aaf53b9c88790ae427657a38372a69d95d3f9b92f4fc97a7f4743aac52e1e58d592634754e6e465319f8914e498c3e768f)
(k 8 14 0x2772d25a4c52f484cf470ab609471373750cac257375e947a69564bc97d1d0e9f112554b55cce40dada9cab63f92621c7f24c561729c907422732b4942ce7643957212b9214e4da4949cc855e9125e4bd3fac887b196f15c95d1d5ba7822d464d9394ad56b91cab1a444297a5aa64fe25e9fd6492a5f6318b5e4fa748bd6b8875ac794fd434f448bd21c50a6527152b644d2f3d92da592f51e562944dd22af28cb59371174795947a5dc4c60e545523592e44f95e50a244bd2250ce57a16f9b9aeabd444de6a35d7759e5aaad6c5a9aeabacf3d13d90a57479d8b5484c916a42a869a22a91215531594ed4795885172acad65a2b2a5d3cbf9894724e5f3722a96a0496a3d32c5)))
(br 85
(k 8 15 0x46c499c7375ac9fa6f530e955657472369f937af8969833721c25c875ec54d92a28dac464a9e5e4fc96cdea65ec6cad6bdcbc4beab2ba395757caad1ca3aa73725a8ccfc8a89129f155e91558cbeb2b92de71a8e4f495bb58e51d0e1da6b38d2e51ca39d23eac4ed538e32ab3d1da555c64fcdc2d65a1634995a4347578aab8c64a5cb3a9c538e34bd5c589b276cdcb1a93475c8b794f2b12548b8c9595564b6496a43474f54b3b083a793d29cc714b5753e5659c970a543a9d579f94f4dd57364ed12b27db271dbc4fcf67626c4f6ce63aaf3b1b22c4a3719273709b6ca7b3fa98b91724dac4326f2326cad91225284ed959259562e3172529633d978b914ac71a25c87d60ac45292d4e5724555ebd091539b258b268f31)
(br 79
(k 8 14 0x44cbbaae87d2c44d2e2c445ae4816b8e3abcac3d915364b1b792627b6d566b656d2b126d7a796f56c1467bad9c74f27b595ccdc5e9924e52d4c5724c46b94a29e6ba8d72326509ec8b57d6cdda6c2bc9b98d2e6e5d53d09b5cd64137375c851cdc8357d3c5ccc657470ab9ec9b8984c6b67b52c98a6e6f530933d9364ac719ec96a6ca596652d2b518d5305375944d7218262a641f532b1172bd326632f1662425acdc8f6295330247cdc9d608256719376f19db3351b290cf5721722c66eb32ae4b68e2bca59bb8c47a6e935e8abade486b6e313ad913755d2171d444857252e6f476485cc84852449eaa260a5aa9a72c5256979394652b9aa4a305212d67ab1275ab3b)
(br 151
(k 8 12 0x28c9b12e638b14d946870c52c546599ec5f9662fcb31aed63d936930a3acd7a5899229695af49cac6b228e262fca726c9693aa3147131aa4ad7a295635943ae43727b18e5fa1c9cac6934c84996a5094691272488a343ae472a957a14e51a1c21d7231522bd17ab1a8e26e56995896551d93311c64e5264ac91539554e49caaa64b8c5e96264b66f25552b12d52936e3141aab670626c3dacc244c93954a9329ea22baa8a445a94a2457a6ad567b3b)
(k 8 13 0xd314732468b4d625ca6c5c94ac7091b7921ada8e28eb1172ed4d8d512eb1122ed45abc4694a28eed3157a2e4a16a86f26ea399c8f58acc236b14594b43d662c4365934b43d36a71421ed4a2957e354bd122631cc5e8c639ddd5e538b3abc3da5ca76984f5aeb13b4a74d85cbb49cac51620c958ada8c53a2c9b4ae9eb90a795b5c29ca34fd2b5893f4ad7a64cc44d8af4595b4ada73ba3a1c8785ab14c748a7244c579227b123412357a23690a45aa29cc5365922ba9aa7a914643669a2d66aaea7b3113a6c96b2527254593215889ba6c2be269b9ec4e5da9e8d99286c9c69eaf4c91ca9cac6633b18e9d8538d12fd2e63d9d3f9896729cc7122afa7c6ea64dc35e6eaf2b64dd6264cc43d91a589376489ec852d6acee8e93)))))
(br 151
(k 7 12 0x13ec10c148cc45193e132b328cf6b908727d7221ca3ad29baaa9998a6caa9a6af9594e531958f62ab8b4ad36c327621c974da3e26e2b2515920eaa4fa8ea09924ee732d2766b5314d8a3d85452569d9cc56946c76189bcaca2d1d4b2124a256a126ca3a964227cc310e4f93555ae4558a3ae4c360d041564dd1d72d11822ac9b515595cc862ad5)
(br 118
(br 150
(k 7 11 0xa4b24ada97772929b98e56eef3518ebbd0461921242c3242ab9a93361d7728aab2428ab0e835f2629c9399a8c958d39a0d4c4c5411425595253c859218e53c865614e9b14b21878b943e733b145579394c545438e94acc96195b4ee1e064d6545ba8c1a6b0c9dabc6296a54a96422b2c12b298ae62b47)
(br 144
(k 8 13 0x2bca52e231e56515922575953d45b5aee18e75296872ae6a31c1deae63daca7a9777a6b0c559374ad33618ab29e99b0e9a2969bb0cab9ad7c29d362a4ad3255e2b54a234d516ad331cc94885994e9b12295a9448a72af3d852afc64abc578a55fd9ca731d0e0afdd51bc093725ca73191e9b272af256a55594528a871022b53943d9c9e9393bd5cba95ea886f5df061430f2b4c949ab7370ab60aa2c761cec4dd565acab56d2b6189cd754d2beb219375544a0a7a9ba942ae6eafa2887272ab256a4a7ac31376190e2933955abc629493a4b16196aa59d93d061ad69a9ea8b7d2c29ea6aa2d2ca2cde6347)
(k 7 13 0x2e6726caa69f12b2bf395c95eab1714893eb19379585eae4c19ca62c3139172af2ab31559314cd3e4c58741156439595153547d374cd4126739619335789b645671375998d1c4d54dbb9350c14553e61d06be29cc71ec9b262ab27c60b0c55cd46c8d9a2d36a62c49896729e72af0a79ca6ca50f64988725ecebbc4e7725)))
(k 6 11 0x2c559af97a9f2acc11622c58341186a395955c844993a172a2ac49d24c4eb0d3e2e4c35582753f7755cabccc58cf67613b5aabc52f023ea643eb04c9139485623fae68f19))))))
(br 97
(br 136
(br 157
(k 8 14 0x1438d29653ef2bb13a509229312daca3210f599587b21c93a7e0c5666e5657b5b69ea4dbcc194f526de498bf4854b6285566e8c87ba7e0ca4a9e9bdbc8ca4d62475190b995a922e69f2109d23cfa49ac44a96a9ba32a7d654b5dd44475219ba9226e9e2fd3152445d3d8a23253d3a47d84b923aaacdd62112d1937372338b2928cdcc90ab258d3d77471128c9815748ca57752aaaee0d62226425cd19a584596e2c69552ee654f0b5d16b4d556b31f12d4d5424f9354d9494b496db5355284b4f2a5556b22eca7d54a7d769632496a657e13a9a9315254b5d1835558ca45ca928c8479aad731d571724c962b52464aa329da8971255511494893258ad6ba2a2a527cb9149529669117247ac642314c1a9ec92665a254893b4bb11e94ac5833d)
(br 165
(k 7 12 0x2937754c8cae6b6ac2aad1c27e6a9b95d9ed8c2d79124b7b60aba9ccc421cc7bb8bd5556548531b5d3c4193294a6e576629cd648f98a5096e2b31f5549aa9aa1638991734595c3d946b79b9294f62e58c50a3eaa95dd7955b4d66a72b06096b555868e2c56e63a4e2baa8cf6c6584bf22493a8ee328f1f22e5ea9ab1ac845ddcc72de9f23)
(k 8 14 0x4c53d62d6b053e62c1245624a937aca7a9b23a3049da7ad64f4950be47ac5764dd2727a5892b17162874d84951258a7abb22e4f50e9b69d4c92a7ac5ae6099aca3b3d2b349a9973161224bface2c9ed8c56652a4a634f45ad7230b1162a6cf49894359ab85c9c759b18a6cf4b113a58d6498a934f91955534a8a7a5b5554f6df592b29aaaa555599e8accf69b6308b2b96e1ae87176b79a8c5a6d3f062c6a7a1d2725357131b788731e3e5d89bd34991c687588a7ce4a8cd5314add49be0c98afc5569f2118e4a4d56baaa988c7a489cd554d9bd66d61835197e10e7d45cbf58c9c60d46323494dd623144db5d559ed8c4d82de6ea6e0d465557e21d634f1426baaa2ece360e6e55cd75567a16a60dd4e5a4d66a72b)))
(br 140
(k 7 12 0x16ab1266a5d1c588bd5c92b52dab3505da74ad2e490a725aac5db3b09bb182dcf76b1265c992bb12696a6e66132932ec2af454899a5156ab19dc748e951205310895b9729b2a2ad27d9213a4f95ac9608934d442926c94753224d1d58ca44d84fa8eafaec2ee9249a6e66293334a65624ca2a7a99ac462e8ebb9d84cd625dcec5daf69717)
(br 144
(k 8 14 0x27c24d6323277170fe47cf25150a4d8934b53e22c8f24496a7c23e769b608a5a5729286a5cd4a7a8649ca395a974d286a7a56b9a5a53693232564d929524c205f4f26aad2249bb48c1468894ac9b93ced425349dcdc516765150e810d2509268f58bb4a497245c5d9373529e9ba565ae92abca5424a44ad4249c8d63151362ec9b4ee5a294ad26d0a27d2d14a569134da145293b26d5a93648952445acbba1a464a48f9da4d631d)
(k 8 13 0x514e51db2d16b918bba18cd9dc7413ebd608b913ec1968b5917230bdb59da6acd4acc5c5ea8e2f66a1425ed662eb98a93b2d69dc7c4c9469daf427d22968998f95124526c98ece48b8b917695a86b12c66acd62a1ec8b4ec71a6c96a3ea4a76bb13e47c935292d5db241368f38c9dcdd265ecbb4ed7ab18ecc449a2e60992161409513ccb49d085a8b242e53a3265aa12ae1b5355b95713e225426ba5a7a25a9b25a9f16e496b24954d21696a13c8ad26c9f17ab3ab22f696a143b05da4e4bd4b557306a32722b49940aa298d64bf25a256a12649f5eaae17a96a92872ae284bda48bb969e6b213246a859ac1256a98bd2565256545a849391ac62a0d3b8aa3534ccaba7a5fcec546a6999499db2451976177534cd268f88b4e4cd9dac63b29))))
(br 91
(br 93
(k 8 12 0x1194d42765a8ccec9a899c644f6a72d9da6c92a428ca6a1f5452a6a293b2d4667713058ced4790a944e952235421427312b509f626285363a4a92854a24c4fbb44fc647315f4ce2698a6d93290e92c56d566a68da764c4256a698c6c35ce914c73a984a93d273b4d91b4c414c73a9ced4b11266a1aa64d91152c5c57e9ea192d19351a98a98c79096a9ca8b752424a4ed89cb4b9a865d53d2c6a7519d8bd24d1f1924dc8131cf375192a6ac2a1cb4138a53dd466614aa92e649a872119254a5450d4a68992295533d126d78ca3dac6371d)
(br 81
(k 6 10 0x26c8ca42133b5aa6ed949193b66a1ec8b26e3b131728e845898d6ce652d0eb915f35a3e12d5ca533d4c539adb5e2323)
(br 77
(k 7 10 0x96a533b0856ba6f5313a5cd1c8c90a6697e60c5c8b9532e5452664994f3b769532a639d6c599ac9d839b5ea6a717e98a4e221ac4c593332a699a9c88992938ec6c485264cc938c957277ab157949579dd6c5fa4cb5a77337693b13164ccc1f53164a4e3b13)
(k 8 14 0x121464a29219683ea76333b236a9a8a6acd492a8a5ae321f4693127b2349f23753768a145458c65ab2908fdad165acf61b3751526c98a76a672d2a6768aaca5455ed4676264a92c6371d0d53591d355162c515474f7231158b8b095b51e9e1175b14e4fced4b9eae48f8a394e8fced3145a962222c6a97b3b8e9214642a6a72567b1104ed4f114667a44642b933413b9ea9d1f88a943592658466d3ca78bdd3e76a9cf54f1d8d852bb48aa33172523d91710a4baf6771d9991914baf8466b75fa6a6aa98ad4b521126398fa5cc6676ed049a3f3b76849cec7b5ec7626b3))))
(br 106
(k 8 15 0x1ed1d5144c93a52cc5230bd4b50f4711d294f6111ad90654cf687a3a9c11679246224447322a909ee9e4668a5295789817b3948c46620850f2a8a457a7b0b93165a8b8ea7c25448a64a53d8adceca1aa62949d9dd1d0e129ad92924294a7a8cc9c56d165f4b7479da1d4e277274747323a7d294276b14f62244642914fb4c0d68d917233782957311089a84995cc5454c74ada97170d65893a4cd1b53cecf61aca9a4644ca5ad9ed4b14b3b4facc2e4c54595b3d87b6992b25c95a1c9ca5234d2b88d4c69a9e9383db8d0e99d1d3e222b12b645a8e6386b22cee6f0b14e4d14862a0eaafae6225ae3a7b09111e4e3ba7e46a311d44ca531ca7111adb5e46237291af11a9869a1c8ea44a5a389928e871318893190a4490a22a523255d7e4fc4c2f5ae52ace7693)
(br 100
(br 93
(k 7 12 0x29d7252ca425aa5a9c44549135294f1d22644c1dd2789ba5199481dea7130d93c8bda8a5b3316f2267d2a4a2d0ea24865b3b8e91d53c4f676732562c53d52e775388a7c56545ad84dc6496c7666277112771da985895252c76871722223ca52a63a13654c76a6a3839ccc55ea7132b823d1f8ed4d332522449b8892d8e91d6392944447c76ae26c6f27e6f3b3b83bcee2e93)
(k 8 12 0x1527b1cc398f68f14a56a2c56cf63591e48d17470634b8734391d18d162627b1ac7f11d438f68b9187b091438f68ba3afc93a220f239a1c4c50e8b14f989ee3a111364a145a1c56d0e7ba3a9c76a221ce5655d1152d2b10e89a9695ac4a935911123312942168651ca791c75134592947453eb74713311f7b8ed4c5de923c8ee4754e21c8b56e8f233da7c528918d63ddac9198e53c6e3a2fc45a7ca79882771d48d52c72eeabaa691afc4a52e55cee9f89a4c8e91db68f653a2e49894a234b4cc768b988896cce5347131ada671754d3e15353a1c5fc5c21d4e938d89323a2ae7721d2794a7e269b))
(br 94
(br 139
(k 7 12 0x4c54a7b2624188710e9e963315151d3da7c46d3b438a9294f61ed3b4fb4cb5ab69d8bf8da4c8e91d514f64991b28a4f51b6ba4e7bad91d466761ee96b311e3d9262a679aca9624ca99e9114a8498fab12563a4648aa228cc9c88a33310b13c92b1d4889e92d4ac454abb)
(k 8 14 0x978987b6bca44ae529a83062729a9a7c6c8d9a4a722b6a594553d4bbb92735ea67b18250a7e532312225345528a32cd73470d9a88e9aca7224cb394889a4e333b051d6cf61eda6162bf24e98a9cd30de54d4f51ca72b6a5c9cf6b312d3d87f29cb1aca621155ca52b59ed4b93a8e46247314992b48c71a5623e469125691c9c29f533da56244732cc8aa8e46b94f95b49d4724c9f0a73d9264facc2cd4e509262c4a124c9f488892452d0e694a4c1ce6e94a7d4abb9dc4413771a2669d4d3e1c669cce8e266a3a7ca3acc93126d391853d374f9275334c54d3f1314e499a649ca751c8ed64e4e94a4d34cd470a5245c6244a5a18952c4912966689a7d7610ea734cb315116329bb8c729e46938d8a18c727e26930b144d3e214913dacc5394a295522af132543e922b1499454dd291cca50e6914faee771d))
(br 88
(br 136
(k 8 14 0x1c73125c43aa68d9c69b1c63195949ea6bb2a63191b3dacc59936b1a962e6a6182a72fca9b4d0f472aaa789aaba9cae4a5aecc5989538e892a6e8ed4da609d245c626d5f699473195a7c474e3a991d8da4c5389d4f8489ac7f1ec2650ea727da64753124ea727c488875393ed3458c52fd2653c52573291af3d4e4a5ac2a7a7a5fcc56627a9c939909224eae4adb45472308b087ad887a3a6c4c98221e46a70a5b98b54dab69313d9ba524ea7da614b7356d172524ea7c4acc618e2e18d3f530bf4dd573ba2e6ba4d760912fb5c6991c6729c9cc5c9309d69a7cb097e2967aa7c8d673b)
(k 7 10 0x28f5136421e4f3913b16162a468a52499d644ed77516c85da445db64b99cc745255191a8e565b29cc5446e86ada96afa8e14b49286461136297e9326c44cf62048f49aec8d9494091eb39dc8449cb98b933a385fa542e673350935dad67719))
(br 79
(k 6 9 0x47a6cb32e4294a98e8912a4a193a2649ca8a5b336caec968b54b622475279c885142a994852aa493a8642c504daee4e4a5574b626c1)
(k 8 14 0x3daa4a1274bf25c6b972b313a569425ca6c6993618d6629c9d26cd314253accf73b0899bc5c9ed6651c8c5f94e6993651a1c254bf44d661c747438b925c9b12a318f6b38b8bf1c6a7113379133dacc8e88d88a721727b23652a391a645d879254bf25cae0f24ab64c613b25a364598c22d664ad466f918952ccb92fc639724857f2308ea5353142d3253330eeabc4d764a429d7663c85662cd7f3b3d8a345d3b1a671d1d0ea50bb8ea8a36429cc74daa4445764a4d918e59a6e66d715b46dd3451b22fe5313a98c52cc489326c9531d1163da951391911484a54745396a244a527a4accc3e92252c8d66c708ec85295494a244a559a26c516689afc4e95a26e79528378bea56c92124294e0c4ec4c9b252a55493948519445221ec8d2432d4a51150aee7693)))))))))))),
    (br 90
(k 8 14 0x43d0b40c85a1e7910393b6c23669a492646dce33ce78fa06bf1298793e9523ea327681a3e34ce34652b39c4c1e6969390a214a24ed1f2084990b0f27c49a3e42904e652d27214328453caea4a944878228ba77254ce19e63a4cea4134c242fe1e2fd3e3dcef30d1349e56464674ac8220c6744c87a572730843e4f4f46489a4f2b40a1c44d8e8784f12b34c9c8521e9594485a1e8d9869231c42bde764e49f4ad1b0ca4a6570f7386391f0f4ac8327e069b)
(br 78
(br 156
(k 6 9 0x24a451346194a69186227454954a7d1ae61a144963e81a9a08a6552a7a17f03829848291fbe89da3e311a54a71)
(br 184
(k 7 12 0x21503226818fa42e04bea9a13c35f2a929cc92c0c8a26839a064516f4d2887d1944d389e4a4923818c344e3e2fa929154d08aa53c94921489c0c0e8caa6adabec7f5a1af032eb1f9e9840b75a24b1f24c0aa14a24ecb6c7ce309)
(k 8 13 0x79a1ea521c87b5c43d4a1e5ae216d74ad0f34d246b925c082ba592f3b2faa6a142049e4b8a342a4c53a926544bed6da1ab6d9e853b5e9a9286924ea53224fa9e91b0c53a1eeb1f28a92891a7d866b83112fbaa4aa2a7b4f48d4b0308abea0a1df2b2370f51e9a1e47d204128d2711854a14a614384509439a4e7929a8510a5111f5596e52a0442cee42e3e8190a611c5ae49c7327a0e89a611c6138d2263cd4a535ae29a7d1e48a44cd7268d71267914dc094dcc94d3c9150240c95d34bed2452949be8a7b0e9a7917ecda8263581a6eb49da3e536073d308d7256128d226dd481a3f7d14d81de4e3a9)))
(br 81
(k 8 14 0x46d0f21e6bdbc3bd4a6b986671ae61afc186450f4f23a85d0e83d3e8c421cba3292a4acf21e94435e264e47321fb93c8731ae3d14692930a74ae1e43cc721ed73b90f49cec49865174511c6a21f4511747118891a5f139c89314435eda9594e31093caca3493c8f71cc6aa1cc335c39986439ae3f16cc31f1866b8510c5493c861cce9f9177111629c633d14e3294c53c8cc3030f36b92b0f44d9c643e565110e6b98661a486f51c9348e7649d1319e79b0c49b5e3e35e0685)
(br 75
(k 5 8 0x1c43e9024914a6b90e611665396e7921442d262cca7428d781b4c428ab29e7621dce2ce3ef7)
(k 8 15 0x15535c9ece443acc81a8e19cd79c88b87a94399033fa9c47cceb721e40dae44d039c88b1cd6620c52ce489a16d75593e294d71cc7f538f45293639c9e2947a9c8d7272a5818aaa72ab29cb7294e65251f13e53c0cfe44cd52fd434592413c65879061063ac8e721264f19487a9693a074709b3a90387ce485a06d75284f19432a8e9c99c3e8ca835b9474e46dc24d712346d27496069b539e48988ca7b135594949c8fc4d6e3dcd753a145992353956619ae29457539539e44ac8327d4e558ab348ab3b9cc559668b9d8a72ac30a942dcec46d565387326d6677a483107325a7a792ba9c93933846d0b1e9048139a9cab4989b28ea518e46d37539667918e4f94e6b9cc6393e558774f54e7f22e06205393cd2b35c9e9ee4ed03209233088735d02a710f4dacd0ad3)))))⟩

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
  intro c hr hb h110 h127 h112 h125 hneg h
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x800c000000000000000000000000000, 0x1f7210000000000000000000000000000) := bundle0
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x40080c000000000000000000000000000, 0x1ff210000200000000000000000000000) := bundle1.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, false), (119, true), (130, true), (93, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x80c000000000000000000000000000, 0x25ff210000000000000000000000000000) := bundle1.2.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, false), (119, true), (130, false), (133, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x100000050004004000010000000000000000000, 0x100a1119140111100000000000000000000) := bundle1.2.2
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, true), (98, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2.result
