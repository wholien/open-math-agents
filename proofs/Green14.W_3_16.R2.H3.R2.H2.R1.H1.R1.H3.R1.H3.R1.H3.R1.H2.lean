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
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2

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
    ClosedState 0 238 (0x2000200c000000000000000000000000000, 0x101e1210000000000000000000000000000) ∧
    ClosedState 0 238 (0x400200c000000000000000000000000000, 0x301e1210000000000000000000000000000) :=
  ⟨(br 140
(br 104
(br 161
(k 8 16 0x12ead2544b9324e887a7c97569452752a6b16e832fc4597e4ec8b1165716a815995b52c8b09fadaed5133c4bb668a1cb4549d2d949aa1324f11783194aed5d3a7d10b2f53b4f88d2749941854932b727d1622e6b0bda5a76b30b6830bd234816c93a58a2d2eb91295156e275764ed3e2dca627ca58e6b74197e87090a7e162f59e6c9762fc5eaec5ea76cf3668a364cf17ebb9b89ca4cd94ea444eaca969056c89f5bc969b337c195b5f52966423a9e3b1b2731b29dcdc9e42c854ecd917240d146ccdc9d4892726f2113a6aa6f39a08499b37b0b75d9273b28294d6c96c2eae9b)
(br 89
(k 8 13 0x23441916a307946a7c42a646c962971321dc8546a74aba2e24765564b293b351624091b4d7b8a2b9ca2ced2d24d9e25cb12aea7a8b1d415b255cd90e52d6af5d08524eca6c8b543d27126e5aba77451332d948b526e4e9395cd9505162b2a3b45a89f42532d6a8d916f57242a2a733b5c84bced2d8d8c13652d408b1126751ee1fe9e810ee42837a4b4549a353a9b24e26493329022f4d926a5e9b29db3cbb5c899194b92a26ca068a4f4a0a6ad94ee3626a8126aa0a3449a653a91)
(br 62
(br 179
(k 7 11 0x17a9724c4892a2153a4ec854d89d26d26bb0ee6aa6e3de8a1eebd3544ea65722f4815a89aaf4935d9451268717d62a32629a873963452d6361d5454d4952d6722c48d9394d4d642b723a475725896e2c5ce2d4915e89d429219d8f716b39485269f)
(br 152
(k 6 11 0x9d2c449b3c5492d214934e89d9276d664911ab574daec2168b54858d15324ad1722d2e26536b70995c976244cf42cbb3657a4acd54144cd1562a32762153b4b4935d8a95b84e5269d588852457a9f)
(k 8 13 0x139b2d2c85aca7bd349dd449c939a692d28a4ea3739a597b2a371486776d2caabaa2a6a76366962af454e4aba5eafcecb2d2caba76a5abf4db68a89b34546cd5b9cacb290f49d1b4b6525ed71576a24a54d4d5ef4f1524e92d1ac8b42d3e12ea92749fd092f2433516b4fa2f37af8b728c5e96e9f4188114546d344d96e51552c9414d5ba92d4e49ba9e8bd163a2dcbf3045193ebd2c533792ea576ae24f5722f3722eb78cf9b929abcad5ba2895a4f451ee93cdc909468eab24852ba2cb69a4755723b450c15e95b4dd2696d36722ee5c66f5125a90a735725b592af4d2e290d6e765c52b45c9dc8c9da5a8117667b24968cf9dd644e6f64dd3e8ba4e978b)))
(br 179
(k 8 15 0x2a49da5c930993b8994b92f4ad274d8bd488e6a30974191649d464e52746d3639c90a369713251a0ce64e52743adc589825b9ce4997a486769f2962ddb24297a2de76bb12e276859b27bae4488d939af4b50eeb1518bd4ec6f17b35277595d945151a2a6f2113b5c965a2a6f390d31b5b90b39c852f53b4f91c5193e4e93228c9f3b890ced5a27ca3418cf162a327cb70da4c9c4a2ab483438d92b35111a4ca7522590b92c536498b92c4bd519452ae733dca2d9449ce576276b92c4429269daecbd4f8ad1328321c9aa8ab92429ca6d6f31)
(br 152
(k 8 14 0x852c460a6458a74499324b8499dd2b5193ead09d5d8bb518bb2c53e95042a656e5193e831624eafc5156e28ab12dc832b5464f8a927c3ca744e8d62fab44ea55762757e870bd0e53dcee8722c45a0d464e89d4c8cf28cbf4b8bb39cbd4ed3eb913550505ba9514f48d9ab792575baf8b1414d536a3a30532063651746792658932731624cbdd3924277afe4ee6e9f088a909739a36b716ea31ee9caec9f358d95aca8a4e97d8d3b1626c9767bd5c8e9b0cf2f446d36935d8c9204a2af4995184a936bb276b92f53e91)
(k 8 13 0x27267a5ca59169f12bbf9de484eea313e45aecab906499166789d45c8b5d8774fa1c214794c92645d2e678afcad4643d762772d485273bc919dd3e730bd3254628abd4f959325769109d2b89dafa3a4c8b1274ee2757e4189f474990ae4ca3a7720c4eafd0e1415351abb2d4a2af522176adc8d270a33b91643d3f3b04c9068ed15295b89d5d8b54fa1c2f53e5188ed151b27576911de45a2e0a89d3551baf92f8e8c14ca6cd779))))))
(br 144
(br 84
(k 8 13 0x2a33b50c91cdc9b896a5525589924957b7114b50e5a928b1a2b54255251ae67d156249592494b55157a5e44ad579dbb42d67692a8ab16ad6427d7667a162a25757caf589513b489428a1af42dd62af4ee4a122bd5a8b13248d4a8cf184caab2ed15eb16ad344a96a55c6b967b10c1a8914479666ba4ca8ab68a16345254409625ead6ba16267d144a96ae346cd5a68d55447ba2f5b1726ad9c6ad664b411aa4689bd2cb09aa9bd0d417689bd2d410af5e96a5f93446986f2296a1a349bd05b335)
(br 88
(br 87
(k 6 11 0x1671ae67ab65d9275f13d6a973572beb8ab3170c2489aa234610ba49a468a4f46aa8a612452a27cbd2556b4d2565d89f3d847e74e745c8c2fe8a38cd52e6ce45d1e6ba8741)
(k 8 14 0xb945a8cab85fd05ea73a443be7628a8138cb9aca828ba5c7b9ce38cd5aba4c9d85da0473a28499647d71a366aa549b8d53b559ab9715ad598b94b56d5991824557309a45be8b6d1ab39a69172a357a09572af4114695ab62cc9f5dc8cad9375dc5c2461e9b85bb052dabcef6e55c4a8bb22d2645d2e2cc8b51984506aed914d6aa2a7914d3e8e656839a54d5455262cd2e1cd3ec1d095cab94b22a9ed5d5b9d9718b8ed33d5b1730b28b17ac8acd14d51aa952d64655c55c597b8b93551660d9c495726ad0c8d92246d72b3a09b44b676a5a9aa194328761479875b4182a8ceefac91ce96d34a19ae50cd73991f592a2a5859b0676abd068a3dd953d464ab2a0d14a0ad66e22c929ea3668b512aef75c855f328b1264db0427ca3399ae2d5372d6a95153459d06375f))
(br 92
(k 8 14 0x4553d23c535253aa2a9ea6c85976a312e22d465693b4f8609af672cc9bd0d6e4ed9e33d0b738cf2edab4104d946d94085ba6e9b28c73a7ceb350852be9b1caa8916a32b67622a72916a326eae454bb33d5ec915e20c38e82af488449c62ddee85a2c1a93527a72914f89ab64cf13e5bc2c95a6e4dd1659bdd2e49c988fae3282f72af0b2de3eb6546bd0bd4f845a2e9b25ca8a2a9f1168b9174f95a4b9aece4dc6345cad25cbd1ee859769f1ee2dc9f859768ba189f3e89b25caf478a6bdc9aaed668d)
(k 8 15 0x16e9713546891d85391e4891179a9c52aaf27691a6a3c902a311e9b871a6e8da04bda087917a9512e51a066ab526e5157a2868d9a93746e82ad0b51d5153650212715364abbdcbb38c5dcdd1b0eb35a0849d3d5995e952162be829309539a6e9f091398b740a369ba5d7a27a8aa7c5a95e4fa4c5da168aa7a9b6a89d8b327e47452b620537a18d9a5cd4499364553ed5027cad35d9cb3a28b3b68bd24d23412ce1eeaf26cfaa19674d46b041cc83256ce4de861848d3e8733551b25c5da36911121264b96d1b1ed1a455228f578c12144691524c2bba89dd9d434c6bebb0ca6aa362351eaf4d89badcc326c619368b3042351e4dabc8d9359b88d26d1e97568c327693a6e26cc3358ad254b36715a26d2a48cc4aca622bd228f35d46c9))))
(br 149
(br 89
(k 8 14 0x2549d1354a494a053acf081a2a6ebd0814eadc468ed0a2b7a2e8d4e84896c9ca4e2da967b4f93749cd50d63da7c7badd46272e757c40a83af19e8d9dd4f2de679ef374d8468815ebdc46a752eb908d2dc4ea7dee564d58a88d1224da7d8a26c9727e52c10ed1364a9bc4d92281678ed33d1a4a4ed33d6ea9159609ae5457a17e6a9d62a5149bad44daa45eab29126ea36789499e4c5458ad64679bca34e8a2d64a2891b289faba145ba8a9ccec51cb448af58a2a31546cabcb5da9917aa8860af48eb668a3146cd16ae53c98ab22e6a33b1294ed59abd162a504bd3d6362ca3d6a341157a8d364e534534bb6b1aa4e8519dc9f5cc8c48d416ca76b79c94528a51d34a2c749ba8a51cee5ab1)
(br 107
(k 7 11 0xa5a7c9716e2655e11a4e572bd4b88516e5e90b572bd2d4f9cc3dc9d2655e4b89cae4770ff274f9ec5690b11aad264429651cc89c9a756e4553b4b4854f894dbc16eceaba96f757854b24c32f55f21c2da7d2e8b356b78fe27696ac496a653e4b5524dd3b57d16a3)
(br 179
(k 8 13 0x9ca4ea928a8aa72972f645a9660d5b8d8bd2d4b19ca4ec3172255622f532282f756ed6236bd2e4a917a99379392b71b17a4cbdca7c566a20ccf1064ddbc2a5064dd6d9251527acabc9ba9e2f48725e2a324cdaf45e992314b91fefc5eb3ca2e9dee5054d29b6b276a6b247bcd6725445e92a54d364ea303668b8322a93eac419452758a20d92f728a4ecc9d162b0b458631ee85a2c4b99260a0ca3548428c1ab96a9910645aa4398be41a5c5cac25448ba2a6ea35e96955c8dd14d5a968dad454a8d2ab7085629515e8bd1dc39a0c9b6093117a6a98a9928a9dac4244ee5c91ac18a94f534abaf76b132549bc5498335296b79c85ee0cf733e4e9f)
(br 98
(k 8 14 0x274b52c45e87f20d16073bfa6e918a68b4e8874aadc3d8e6254a2a36914588b718a927446a4506af17b1725b52cf62c4e6225161ec9ba2dc60b72c6aeaf9cc4c9832d152bd26f3b35840a64a90e65790a96b05069f14516d5f52eae938919b89ccdc10a6f27d22f7162afa6eb70d9a0c9cd6185412be97a4f3124e9141a8c518bd2a5121627328d2a3049910ea941afcb7aae5bd57d796f29b57b991755c94a37afad9172d72716fa2d5efe5bcabdfc409ca4a5535b5f95f5bcb7d5cafadeabdfc7badec98f667dce6e3549d394aeaa485ade3fa2c93a7e9e9b)
(k 8 15 0x569628b04dcf52e57b574c891a2d3a106b921d524aadc609456497a20d9e970d5324e612abd325222dd37619271ee939bc9badc5e992975ca8c609ee3dccf9c8ed3dccf93a7c4dc8125d7a27592324545925f9842dd9e5e92f5fa05525c44e8a3512a254a053215ec91ee4f9865797e990af679925faa52227d3752c4fcb455e8a9dc54a6c6c5b99339588459364c8bd4b952b71c67babc54afd8226eb122eb7a77615749d89f5cd5f9bd44a2d64718a327cbf7b98fb78acaa3150a371adf2d9d96f3de6e594b1324d59cd5c9ba4e1ee76cdee69d851cb6be25aaea72b11ef51abd34afae23deb2182f724e9bd469a4dd5794d2f167d27214d969cb45ad95b5ce5e1fccf52e4e4b541534ba9cb5152ebe1da9d2a2a6a972917a2f499419755fb8c4e6cabaa2ab91159cb5448eca2c4f7a6d16af31)))))
(br 139
(br 156
(k 7 13 0x1b271d5c49ec64f4aeb666e1b363a186f20c6c9c697ab86cd0c4fd5ef68b05b58d661eebd162c54f8735b8b2ac6b7abaa6cdc364f75ed0c5b8c54fd5d176b1c67b8a1cf6f62df371ee71d5ed69b26ea0a9a4bd37b3ade5ec378b78748c64afeae3653da1aec4e972628b928a9bac3652d22c51e4eac29bde423c9d2e55e599776f6c8c93042f69ab11165bdc67b4b)
(br 147
(k 7 12 0xacb0c9f0c53dd3d5986b3dc7f5b86d17a7f2453e3dc94b0c7ba7ef68b0bd3153e1cd6e3dc7bacc6098a9f1ee3fadd176b0bd364af4796616b4150ec628a366826f0ded5945cd96ece5ed4348eae3dd65534b2d0432716596f73dafaec578b1d373616c6f35f5f2cd76b5a6c6186b4f93d5985b91e4f9af561ecb727c48972b37b89f24640ab2b32dcfe594d93b4b0ca45bcf5774b)
(k 8 13 0x1431314a6bb412533d0c1578fa2f53db7ac2494aed044597659cf5734b1765fc5be1d6fad965af8d92bd651729aa7a92af68657458e3c2cd6ed911a9e972bd16365a594b314b350c609b25ff32306bb294f4536f6adcc6ae2644c99248c62cd722915840fa62a87579497950e462f67a9bb046497b3172d14b496a9e95d2d64d977450bdb59365dd366e2daacac439c97588bf5da16ad8c14c6d7450a92d4b7275626496b4c5732635b60d36ae32464903711b2e09cb6108f6c8d53c9524e8499947b28b572cab8db4c25b5459eac44f87d3288113a933d93d5e84e9f49eaccc5abb06972d)))
(br 154
(br 96
(k 7 13 0xbd4ec7f2525cb644e9729115e4997a9dad450ebeb3862b9c5dd9cb7a785dde5292ce9bb15ca364a7abc8a9b2bd7bd144f66e9d8b3315675053d2bb4dadc6c2d63613f8f16e4ab646caf5ef4b17a9d9c653db22b33b9485998b37172b79ec3c2e69e2e49d6c8a5d9dc653c365de73d9eb62976753def390f5564a7a6f4516a7dbc88b27c9baf6862ec27eb329598a922cb327d8a57daf2d)
(br 72
(k 7 11 0x25c47abc7ba72a331420566629869d08f46d7aad27aa2843d9cd725e2a33cbb8d8515045d1668d18a8aaf672b928a4e54628aaf0c5a2a96a3729de28a9ca8d2ac910b3b8d225c7922c5ac6c8a8c5a296a9cbdd7a2d4a2a6e8daf52612ecf24c8dbdd5e7aa64629ee3661e23c5eae6721915c6ca3651b4b5054d131b3d6e36a9)
(k 8 15 0x57a54ad2746a95a2fcc34ea648d8bf2f4d7a58e39caa4254ad6c946c923636672b916a569435157a1e4e51869d23ab54c86ba64d51b2bd549434551b1b34529f395c8d9394b39aea1aa59211a56b24ad8952ce8a990997294545566b9192324ca1b34353d4dc1945534f616eb335edaa930d84ae8a2a5a87ceeb25e50b66449a5a7a9b27b1b36d2de7baf696454aeab2bda18649b3151cb451932d3de9e274b516abd16ab91ca96b24a78bda1b64a196659cb350e1ea294d8daa6c225a4ea64b90a396a363152987aa44569ea5b66e28112f15f43275323954512f57a75722b49d0ce52d264dd45a1a55b22cb0f2ce9ba1f4554cc4146932bd325c88d254ad6c85cacc9f4e8b32368115e5ea6457ae56a25f1b29e97ce55341)))
(br 114
(br 76
(k 8 13 0x1379eaf45c8fac90de499392a59230d840fb595c91524d664a426e525d48d3e23ae3049d14fb2957b040fb2324d7a6488aa8cadc3c7f17264871a1759618c362d5cab959c2937b3d14a23157159cc22b2b94a545145ac92785137ac9276757583512baa293a5a929568ad2a59e30cc525aae8c1a2ca462c75054f85c9866b1645c9867d51a0429ea1cbc7bcdeb24ec87a4f2f4dea223c93ae4b8cdd1b9e93d2bb2320a4770aaecdc82c9e8a91)
(k 8 13 0x1234ec5da170528abd945b3c74b3a0a5157b5912e5ac5ad645aa05234f84696a7d26c3a94546abd272926233c934088727c931a449a063a2bc49b04bf828bf3051a15b5c5599884d224c5409f46793e2b3453dd46912bd7aa90519d451a05861d46193b62a053e08160a7ca2a72c38e8aba8b51244814c452def1d0c5adcbc8aced0b5eae421eae28b51245315c84e9b44ed5c44929469314ed144e91e9157849d143491a3ba4e9babf5721650d319dae49da52af4d85d8bb4393657d5c6797e439364a55f4517e57a45520c77b0915e57135897dee62479dc48931b8af68b22a9293ba2d9d46c9))
(br 174
(k 8 15 0x23ce32d6a5cdc98a834524e879515150f46d2258493a6292d151b8aa5a06b4d585255a94d50497a9aa0a4c6295f239cac448d31c08929693d4b5393c83d6727924685a2caf25f1b48941204914292f42c8dd056a9929aa08b79c939b7ac227cb735c7aaec315176b52e6e2728b2be8a26e9ca634d1da49cbd418daa497945919454e60a50d6b26eb5937bea4cb728b23a08832dc7b9c739a68e324e9ed16b2c113d8a97d5664e157589337d5c67250ca95142b7234895339a69574c5370a29c69128a852a5163d8b7a5c9c93a6f1b1b254ce6821db1b2728dd6e5eb917a43c57c9c6bc6c9196f39588a2a36bd11abf54847a36bd2528dafcc34c9310bd2a55993a37412a293a372f247395c8a7a4e96d641b2b32be4e9cc8d82ef)
(br 179
(k 7 12 0x1724cb3acad8d75544a2d3d0f2529894f534b2d16765465f1b0d9a0b561b345c18a32b2af719594c43793f412e72f5dc9ca6a96ab927b2ade504a2a96abd956f6ca2a1276b2dcc9a889321c972deb739)
(br 184
(k 6 9 0x13d1674f2770f22ab493b4bea31b0c9366aea8a7aa696f13357a5cb456e5e56ede1ab3b1766cd2eae5e69f39)
(k 8 16 0x4bc46ebe6758b3e91e4ed3123d0f7727646d3997a969715197a365be72d715153e2a5ac6bdf4989aec99cd5c36566c18c32f4fe52dc629b6353d4b5dc9c6496241887244c3296a6927a2ae4a5a0c91a9693a56c22ecc310248a543b4d9a5a0eda2ecc327238ae443922618e295ad848aa443927619229510254a6c2de96aba0ef268581276a5d44a8c946093b49ea3732eeab94538d6c27751b9e741b3395883b91a93d35821324ea36a928a81a8de4fa2a2a5dbd5f4bc93a5b576b92f27656e5e9713bafadc27e96536c7272969389b2ed3b56e5f57598afb5ca5ddcb1c9d1f852962b36353c9487b2f69aacd2e4e1f460a7cc31868749eee534afadf4b6b95b52d4f5b82c4b379297312967d35e4194d566972716196a72a792d4e696b72bec38b0cb539a5b5eaf8f))))))))))
(br 144
(br 134
(br 80
(k 8 15 0x50c30cb9418da4b557afcfc55eb2afd2c494ea4493f8a98b2bcc9528649729cdf49cdc45b953595e86131a75455aa4c54b2c2a8ab33f2e6959124dcdddb530b99fa722162d5533f768768c960cfd2b4e5121db3fa8d34a58d1a185dade7e9bc8c4fe4a38c898a8b68b7b997a96cfc33ca344c7c8aa3e28cb7b991f5e9cf6722a44aa3574196732aaad5d37c584091b2555446c54da2e4cd1955a8ed929ab9713693456be565233245b9524dbb444a2a8d57d045a9aaaa94a25b5529482454d52b860ad4da55c4d9a343075aa9aa5a94b3905ab06af4b4b5061cf6709b649775747d5f29)
(br 92
(k 7 12 0x4ac9ba6ca1ade506a2cf2bea993150686a5c2ca1943536a32911264a524688d5493f4dd4620d4b1f0752256e2ed4a11226ceb0b0eb1513e59936f719252aecee42d29738b72963f5708b26c4dc551f3a91f13f29235122be9fa6d9e59d575dabc28d524fd37a888ba185495e898f8a9678a50eaa327e1654d235645fd062abd)
(br 84
(k 8 14 0x12952934468d31f12e518a325d064497ebd19ee723eab871a2cbb26e7eaf10b45aa242e7e7b84ab24d58f87f738b535c44a957a26ca527e8d2543da24715785291a8fa143f912e716a4288b6b93152af4948a5d4ccfacabc23b11924a54a19e949fc89738b323aafa94951ab2d10e2d53e469aa52a14e7ab8aba878b15ca9ab26d5d63e1754296a929f44894a892fd7a3b5592b31d13f76aa244d346a89b92d0442ca55f971956a9da858d55e48926ea5a86ed1db51296a1c2eb256646214e714abd155a8abe3a0af9fa86ed0af2f67ea1a6351a691f2972d39c52abe52792b217357d4b76aa33f4e531a685ecfd314de3a3245b9465da1c3b8ca44b5c59a443288d449c6af27eaba6e9ba08e333cbb918b399a45d0cabd2c4dcde5293)
(k 8 13 0x22cbd0fa8d22a9522a94a044888f92673a2461a556e30c872451aa30a31294792eef44891a529328c8da3d1a48d431063b8fa8d48abc5d9464a477916892455e9b17ab5ab22ed432349ba98cfa6a464b5572be52a509522e3e4997a9692d24cbd2556a17e1e5293ba4d663b445a2495246911235052946a4d5e224770bb9fa6e2be5fcfd37aba4c468f664926af2532d4d8891dc22529aba4c9c9122575794abc9caf52d4fb044888da5618d2b4fcd645adc94acd2e2448d518bd2247197685a448d4f9290ef574b4aba7e8da6e934d83fd4ccf069ac973449930b12625e5b2947d4ad1))))
(br 138
(br 100
(k 8 16 0xa139d4c56ea650d39aca6ab91368f4a4364e755d274d45c912b72354624c8d5688950c8d28cb74b873aae49cc4abae460a25360aad4d239f855a0a6aa309b5c95a26d6e8516e97136bb50a04619762454642e862bcbb1aaaca8e4e28425ca12aa16ad9a850972af2eca3468aca8c359069715a35e52935b855457752de4acd655d775f20c55d76af4da2c20d7228a7323c932355a2dcbb5095323d452b621481a2ae446a4546514b923d5ebd141abab224f41aa8a117e5d9467313550e624494281a995535c5913651a242fd43a9a6b31a29272351e95)
(br 80
(k 8 13 0x11ac12b244a72bd3349d860a2682186759a91a5c48924e1a66b5926b395eb8c919593666a4d5417182f4cfac9a4a1935ac9e45e99a8914156466cd67e45b66a68119e5d8acd7caf5895938e821b2ad2be6a50c930fe3893534d64894e57a8f246495393a8fa276a1a05595e892b0c4d9c6cf1464badc92a72b10c133a34bda09611c44f96ec14e438a049caf460a728d9aae49e95350c9dd753d4d44098756cc1b5a469ad05721373b2be91cfc2993656d0c26d7292d06b20d2c30d2b52829aae6d250cb0937359cb5450d02598974f8b35053909745d0f163dc2b6869c9e45c9394d543619768b3683053e59917431ab4112b5993e45ce50650c4d8f659e765da7c6aacc505394d6d695a765da2d5f29)
(br 92
(br 154
(k 6 10 0x1c536519d451a048d1672debe2dd679fced1f0cf2dcea2dcd22dd1aaf08f5688b2453e56d4633d2ebd)
(k 8 15 0x1a1145d0a3425c9b27d6e6913e4ed455ba04a2b62b096956a72b12a69193b48f4248d6228aa3276974096b2045192eb78eaf413e391a6a62a66fb591d28b53143aea8b3b408a1d755b55e46d52ae2be9b50e76102d913e1d56f572be3a47caf0691de7657a3e26db26d0b79d93f6aac29c9d49fa8a1d676ad0b3518af489f56250d2712eb75ed64a88a9d54aaa1f6715f5ba285891ab79c9270b14b93e2c5695553757a1ca46a97a61456d0c4f99cbf354b3ab659ef294957b4df50225d5f17a6a9bcc28c12b686338bd6aa06d616a4f94567a04abaf292b54929aa9c95ab1071a1a4ebdac893ddd3f0ada1d5e462b2811b257aaf55117432be379ac46acc3591aad15e2bcbd45a7c42ef6204bd3991f5ad3b0abd9e86acc2d169710691ab25fa8d6f41))
(br 88
(k 8 13 0x13f2b3431664a89522ce6475614088f9af414489f19e93a548b15aaaa4a49512b0a06b2136739cd143b52a3e8952f87d3b9311f536137592dd7e365391968a5456117f69286d08da42f168ed6422ce2b0b650353276a088d49ea62b29ccfe3a5049fb64b0adf595a6be24ebb1ec9b17676a468b57a3c85a8692a622c3434fcf226cd226d3d50543b489b9cb54564814b92625c932b6a1edcae4ec4e5364bb6425cbfa1a4cda15924d2e5fd5e3a127672aa26e875749d5f29)
(k 8 15 0xa32bc25c9340ad457a820f2815aa5424eaf24ca2a5c57a8ce61469524c3c91697408a311aa1a4eaf47af45b93f16e5da2d260a3a9a8a7323d7a2ec57af51aad0e35e8cad4e6a24c9f26daa5056109b2b51a2549b40d144a8734dd4db2514d913eb0bb415f711a4e640af4adaaa1365a95f79126d9a29432fea7414488b475352f4b724ca1a8a39cd99a8893d441b1779554e31eaaad4e8225d7a810348d44b6547749e8a17b7d1eb41556a6731264f93b4db56b204d93e7346d145ba6b531264f936d59c820eae9d95e9b15e73a769f1ce21f3b4e54150eae9710f48eae15e5697f57a1a4e52c1)))))
(br 114
(br 80
(k 7 12 0x1390f29cb3c2be4a9e9554953db891754c93cf525beb24554bca24c92e539be9234ec449730bb8af4929829c8835d55f103692e434ae339bc8a514b69324b99e8af2e6a3351c62f51e8d856b35022c4891e6d2136bb28caf648bb246b15c857ac6734d0fe67935718bccd464a6eb654ce323cb98585ea249aa4ac92e6a359)
(br 92
(k 8 12 0x9da6cc92f44ee6a4daa29f2e294a8627e4e4dbdc544d6aa8fa49c9b7b87d23c9b2ceaad452715e27ca5abd0e52324bd146a58fa244d94a2f459e76abd645e9f54650c891d49e8ef571024f6529a94b3b13d544759a94abd4fc2c077aba6caba6ea3619574ecaf27657ca5354f84e4ef570f73b47d4abb1464889112338d444fc9c1cc8b48d0cae25242eb3452e33d554da58485a873b216a8a87572f63a151a2aaa9edc4b0c7492d654daf8892f448b243a9235914648c8d5eb1)
(br 100
(k 7 10 0x2443b9269511a571164e52e489266d0734b92647d7c25a8f1dd9e5d4abd7d769b2362c4bd2ece647a941f5264d89b11a5295344963453983ea4c1ece69726e521ec631763dc9c2a3455d94b56cf68d26d1eaf11e5e97623d8611ebf11e4aa4d1a2466a57c832bd36a3)
(k 8 17 0x9317695166910933a92256cd43a95b2916656a3447c8fad4ad398b52b4b38da94439261cd3e16a751e5594e66a0eb3523a891e48fce51a5e5594e57a0af61a5c9b276b5875aca6a919029f0f65449baba4e52c127a3063a2863f964d1a689328b791264ed3db595352943919432a68ba4657246af11f5fbc93d556d3711535a6c31d14a49a4624cae59d43af9235789fd9c8f15f1f50d55b4d351213dafdc51d29abca24af9613063a15d1d57e9b693c891a8caba943daae9312e20523519574f9434995caa8592248da29b44ed57b59574094d5295749c74b5a462fc8f52926af948ef49d4313b77955a1a4e26ca325dac4a93e51c8c3bd1a5148fa19369312757a967242cabd0ca195777a4e5710b26249a6d27399614c5026d25a206ae4997b1d14328673a295147a6f5f2864d92993abeb2b1))))
(br 142
(br 84
(br 168
(k 7 10 0x554a1ad5353d45a8d99a9eb5316d9fa8650ec2114791eaada9a3c5bdb2554a52d5ee5d8a567ae4bbabe9590fa9967a586797658adc6096aed9fc6cb9acea19b124ef243cc117343b0867914932b6ab4516a7a94b50eab29)
(k 8 16 0x214a50955d9726b97e5e8bb2fcbd26de45e8a32bcd72f6f2610b72357e5dc8d5e9828927e9dada46ebe5bac49baa6ac93746d53d88abcdc9ad4f2e46d264d4ba90b552a75914a5e914a9e5cad0c24694693b78b97bb64b3967c1953c695554cacaaaa9b66f21266b0fe49acc4495a8f1663594347a6edecf0fa6b9222e6568d6bb126b506b4db05aa5854b2f3538d8569b2bb136cf2fd1e11e6caecc11455291abf40bb4568d7498a54d5450fb53408a36a826de43dd16d91ee610bd359ae3ea2572277752eea1cb4b3cfc8b47c2ca6ab2a294d15f59c29597a95913e933d4a532aa6ad6c254d4316f37bc88525a8dad4a1a72a6926a5b68abd15375045b8a566d0eab29))
(br 92
(br 77
(k 7 11 0x45c8d92e8b27c4ee167ba04958f59fa763bd51ab88bd5d372aeaccfef26b0af458d939d0239d3e2bc57d4d3755c8e4ac9fa56f539c8b9ab5735d54365162057627d9e27c8b1b28135d0c489436c89f7389f578f7abcc45d8695159e55deeb315e3d4d92bf063dd0b278b8a8b7d2b68242ccf1e4ad4893b4dcf68f)
(k 8 15 0x59c8f0f540ad44097a58d14be89f2b50291d54a519e2c49db3c52aece3430e27184792e71679175dcd4518852b54a27d4b50dce17e3ea8c970f6a534452a2c9a94a9f9d8814d4204f22050aa55e8369222048e38a7c2d4a54f986970bd4187d3ba8eaf0b28614659976a56c96f5dd679d8b127d5e25c912a257a7c25cf225d169fa96aeef0ad116853d535349623dc9a90b0b408f71030b5e8f712e2f48545c2d4a3dc7397b0b4f89fa6ee31161f57a5fbdc2f4b0d5cfb0b51adc3998607335c2cf745962579664792222c349e4aaa6acd0a6a2a449ab053e22e6b10b551b294d0c42a3d5a08b298d2792154a8d))
(br 104
(k 7 12 0x5055152ce32af370ad588a326d1a2c4fa2b54b45136518ad52d4c54ea250d572c35331258d46f2792cea19b25d4a18fb61bca24abaa6718a6dbd9e625b917ab19ece426acfb7a16a88c11e44b95a58b64a896ebd2969371d641c56135449d1562224499d44b9374993e7d5a8b55155a28b671f4a8917432cd4b29)
(br 88
(k 8 13 0x287612c25acf45856b512c250dab5519a2f56a8928a1ea5ad54a888f28681aa8652d68b9d3889726d8224652a83550e34556b64778937aaaa0f52d5296a554caaab61534ad4489b24cf5049b54da950cf3c99aa512ab534da4ab8b319a5a976d617e9b25ca327d6e18232d145193eb53d5022dc57b05453d4d52d52655c6696b610c2ad286d55354b290a53c9821a56a544a19e438982b0ad5ea3554516b2d16a94aa2f5ab85acb4f512a5a90b4a5ab574995111e98a6d43579435e87a96a5576271262c12b5b35911a55cef5b536294b55156e14b5797b3d33e8739)
(k 8 15 0x9b2bca309359849a8c28d869740ad42ed16234b72ed0233c47b0c8d8e640aeeea176731668f13647a050a16e5da2c47ace72a512612647dd447a153952849215394b88323cbb9dc9fa6ee310a3896641cad3d51af45d85287122526cd26247aed160651cc8f52926cd262bb3b85b94b451271b1268f59839cd45c559504e657d54146711a461504e657d14a28e68d91ea55eab43b91a0e357a4c22c77398b340a5c598bb2cd029b6c898966ed1673d1cd2d67a16a81a89da79151b39aeaaa26d20a8adf456c8d576a1671dfc769eea89dc3de6f691ee85889a88b726db353ac84db645acf67215a57a4c2deaa5aa5c2150259a6c24caf39d2daa8ad20485a29aa5aa7e52c1)))))
(br 118
(br 84
(br 141
(k 7 11 0x52c46963510916a94b3d9af5b47b2451b352972916a3d93b4feee136b56a8b5225634d1698fa1e2dc97af8bd244afdb5519d9611ee5acd53ba6a962dcd7a285aadc979fd4cad8d7246a6bb89b12e5babebe35c6babe7e5766f41)
(br 155
(k 6 13 0x2d4b72fc9f09f45926d72ea0ba7bd4c5f9667b27e6a48c8927e8a27d0a174f748d2a7d0b3cb95a52cbb49a446a82bc585da04d5baabea51ee5a912102c133d3e9b)
(br 148
(k 6 9 0x294f5354528c1a28b53d45da94578b0bb2fd0e6b8f5214fa57282ae8a59ee6aa29b45f98226d92831164db06b6945ab92352cf630659d1682af)
(k 8 13 0x1765fa1c4fd9e912765d916af26c468872dd9227c41adca32bd7a48c895f9f43d9464d857acc22d3e59a6d821ac3bacc598d69b2b5762cc3d93693abd9e284832cc50a7696a6d6ad504b2cc4dcd6be8783d66b790f7b9326461f445a7ea8d7c3d9b45ea0c459363d49b224f6af228911225757c832bd5a324cf13e4f1eab79c6bd26a7b3c85d9924f5b4a29c7411ecbd49a3ca68919f81ee76a5d743d923351234109162f2250d35aa17e5da1c9126c7d7188ba173f22e85d0c96aba92adb3b15b9faa22f6873514a5ad36c2544a89c48926a41de4c91573d51fd88ac8f9aec49926c906451366ba4c60ab68a1669b2449fa94d712e5a8a52357e5d98267e2411cf7c4b2467976d926a15935cb8f3791aa429226b92d52da6a681))))
(br 88
(k 8 15 0x3dd271de93e9c49dc649daaa9ddc2ed02871671708b1e6ae54d252b345a88932449527e862ecb328d1a28c9f939691e4895644b946245121dd92acd1454c9f3c8bd48c94d50c248a576e365692255913e489926cab3452b649ea725286d51b295d095c566ba50d3d2b26cd752a5a889365599294154c4b946c92c359a29b41368111673a284da044d9cea61264dd14b59b84dd4d418d87d2fac324a5aaf51e1ea5a9376ad746acf4d93c8911b4c12d4ccb063d522ab9e6d2236c32f44dafd791866097f694484494359ec298d144091648c9495648a6a82d5141399ab370795a9228facd7c4588971a8a2ed1e8d863a191b5b847aec44ad28b1ee4e48d1722c954687728244a2c9527d36af)
(br 96
(k 8 13 0x5145648957a44438853d535458469ec7f5d836a0c8b9dc1cd1b41af56e1b493a2e7711a8b5785b9b31b4a566a10ee5d8b7508949f4915988d57a4c46d4518cbd11241a2d6e5f8d9565295991b0895b91a8b1ed5e97142534fa9887d45cee1ad311f4ad40843aec1cd1ab72bc57a2516205593652959a6c2849b2b66e244bcd4d373c8b32b43cb543b9455689b2b5450ef53349533c9ceb24dc81448a2d5ca2cb6529f)
(br 80
(k 8 16 0x2cc8b1769514a5699e5da441757b27d86679b4718e6409aab513b54d418d8236a6c31533b936bb408bb12a45b0d1e11aa0aecc32de6ed92164d91b4dd7627c952056a5b8911ed9e2f49513548ea2aea7b891759a8979eaba6916a5ea04528fb71bc937176816c9e4214af2cc4f966b56a8592762f66a79718af12ab52ec1fcf2bd4795150d2724ea19b4174b5244d21f4f26cdd4a1e2c4a9ea2f4e649c9b479ab5f9bd648da2e5e902428af6a88b2f4d92c2249b4919a8d92149192842aea9aaecbd10ab74ab245296a176a5208d91e4852b83dcd4b5368c32ccb7102b5419272dc379468d26d5f2908591ac3569272349b5796e5a90b1fd7a89)
(k 8 13 0x5ba5c46c8f50d274a912af07d4091ea326e2a6a0a5636254e62eca324c974089507b4ab3cbd24d1eb52f67b8e6919122a2a2a047323eea124249043991e21236948e6479843f9665a97a5da0424a26c21042f49347a375f0bd39a0d0a45d592c2accec8d8cf478af2ece75392a942559e4d439d15372a6a0c6c8f5e86b2cc9bd0ca9cc43f91a8f5dab44491a4a8a28932b215ba8c3af906851313990e97568478f6892365d8f68d0fa1ed1e91117235227711ebd15a23d1220c7d4694546c8f48a2d5e2bc910d59391a8111247a2c39922955183e91e256877513b24ece98a875f20c11abb45abd36c9)))))
(br 148
(k 8 15 0xa12a4ad3542e5168da34284e256a04adac22a68a2feaa256ccd54f21774313e589aa52aa65a15a5ca8ca1b0c515623f926b326ebb45a365b4930d956ac2aaa8b7d30e4b97f6b14556d66a38b17615ab0d452d46eda28ca9a2a7a2a496aa28ddb5454f4821422ed532d152792b65d95b2a56126eadb688da2a6b512b71b2b854cb47946cdbb70bb45a3626aada8846ab4a56c871355a2204a51554694b392b4d554e8410aa52d5a22dc3facc9aa82ad2d54222d1b2af515c84091acd126d1354bf54a0c2b51a5285d9128d0a6ad9d57214b7114c779664fd6d425146322e77157a1a82a2a2c9f5885d91249a34b129552af)
(br 172
(k 8 11 0x2a6a54d4abada54d4a54e6a54e83792be9f935b7b3c5ea6a3545baf45a9b3414d7064ed4b14b4195ebacfef2e30af17a68decabdad1616f532ef431ab575d8a922c2dd7ab6b0452b0ab4dd53f9dc7ca997259daa2e4955e4a9972759a8812e54a153791d454a257a2a45495c5cd7ca2972af58d6c3daaeaf8b8cdd4a2a57a3647199eb90ada29b22256ab12f6823646c87f67976a5195d087f2a71657ac44fd1f2c4bb54af6a629473e95455ec67a7e6b51)
(br 160
(k 7 13 0x23424cb5254a14095312ba12a69be2d5f2bd6254d4562575214ad46b646094254c5689f609225757ca9a8aaf588d126ea124ab146849b048b2bca9a8b795ea2456db53a97d65ef22367aa88bd38d1212e50d3650a044da869ab0ca19868d6c89e8cf7508d338bda1d44ba96e9aa473f2bd9e48caea8b355d93f0ada8917a10815aea245e2d5f2d65ba46af58ae4abb0638cd9bc8d51836755ca9cfeb739)
(k 8 13 0x24ca1e2c9eab75f2bcb0abaadaae5755b15b57d097d5ac931ceb38af165453d56ebf3b15ddbb1656ebe2e55f230c1494add08a55af16684a55f6be2dca557d4ca1a7eb48bb2c572548cf2725ccf55b918cf47cabd6cb49435ccf6765855d554adda42ecb1af8b1a1a4eb94e4a9a9b544ed522c2aade4a9ca92728aa88c1496f28915148ae6fa17658aa53904493f5154a733b27aadc8ee2bd15f2bd42608bb0d2a11aac1b48c1106578e33aa86722b48d284a8a0448b424f551b88a8a4502cf12236abaa2aed7224cbcb8cbcaec718bd5d93f51548ad2543daa6810cd1b54554d6e2b4af4997b4e5868d1a54b5252b6be30d0657a95b335)))))))))
(br 156
(br 122
(br 96
(k 6 11 0x2ed1f282991666c977050fe4e852d5f6725c3faddc613a6d28a48abd7620a4eadc9314254d6e26d5e996ccd45c8b726dc638ea250e7a6cc745ba864da3a266825157b15)
(br 92
(k 8 14 0x14130ab8952ef2a2e50d5297164c90635499a29539ea9ad12ae5154db3aaa599432b0a9918bd5b8bdac9615c5512854b252d6aca463bd36365521b37158541a1872aa69fa94a5a8359a88b32a56f1d0ee4392e5ba4e5a49713ecd16749d661d5655453e91678a133cc32baa56c85bd6c679864fcbc366b6a2a5e8d1426924e1a55bcbac697a64a54e83390e8e95f6715f275dcd41bed626d43546b250e462cca0cfd2b2f56f15)
(k 8 14 0x50b3425ec2a8afc2d5465b94559826b5d4eaccb52dd9e2767a25e9d1fdb56251b25c1fc996687f1329354adc4eafc52ad6524a48fa7aa9a528da6f1d16e354bdace2cc796eacdd576d104b8fe99252a1295a214347d3252b452b458a52529ab35522829924ccf57854a651d152a55a81dd274e91ecf093c6c9d5288b2751b51532d15985089aa3552b726a9fa6e9327e9aa957628459c979aa54a8a8250acd86d9)))
(br 130
(br 96
(k 7 13 0x7f1579fb5448c6c9aaa74526a9d0c09ce6d17745578a7e04e7508a7ac36f2ee76564aab94578a5a4c9d6697dc0c36af292de4997621c9b878a7ae6a139cbd3f8c52c4b9a76bb4889d1770dabd444ea36a2951588e74ed8a39d3b2baa2d5e5259cb728b575dd6c578af285ca598a155e7e2f2aeaed7b3d1452749a93258d4c4ea6f3f5991b1944d55e5b9cd7ad9)
(br 108
(k 7 11 0xdf7d16250a956b24e6299e5dd6454959a8a869384894aacd44af22ebabd0b7296369b85dc9d1e294b72ca57a964aa745dcdc93a3d665bc5296f1b16ee32de46d4bc2aab3754cfca09325289d4891b27542264a55e971052af6c261504912b252a852a4bc9117a3892351504a79c61ec934da855335)
(k 8 13 0x13b18a5d97e9348c48d2650adca9acc26cbf4994ae5332b88934a953599535e8abace93295ca2fd372dca59fcc4a68932deca395534feb654d37a88bf19e5d97e24cb777966b115973a76556af512d621caf5bd04668fa2ecb7aca8652a90ab916e22ecb72bca136849a5e93aeca14a95715b4a53aa1868a11de9b2ae9bd0cabd4450aaf277293b1164aa866a2c4ada52a8aec9b93fb2aae930b194957a8abc5d89fd5d6248957a8cec28cb771833aa29baec9bb3d293b8af28d362de9ea1548a32dc48952c51c73d2963db3c3c95249d22bb1425bc557ac9)))
(br 138
(br 92
(k 8 13 0x16c832ae9743c8792e5fa865050fa8883628a13653b4dd644693255daa4ed7a2aeef50f1e4753b506d6142d51427795743ea2a1af44d8a162a66b26f1164da8650c519555ceaf517289b11751958a312f5198a46d45435eb243b89f4393b2ee7e15962a87577295795c8c47d614c541284da958a9a7e959b5661b53e564abd061a28c30a5ca15eadc77a56728cf12b50a769f324459ca2853e8728a36545b98b327cbda0ad2879dece264c917acf1929d3652e3149d6b93f43c87d3d6f35)
(br 88
(k 7 14 0x8dd148f4c4a0b045c5b25799925f7150aaf292d6366b25b96b263595e8abdac62aa359116b759d4c5c6ae246af1573decea7adca345899132571954546c91a74d55986aa525d48cb74f91b11a4d9cc9d4a8c55ecac51926ac96e2446aaa7572d5826c9933f1928d91e4e8934ec7f19a8eab3690ef4ba8cc8ac2aad5e52e5)
(br 108
(k 6 10 0x2345aa4cb88da9a9462e29ab055e991322641fd32b7284a395a2c10e3bd9cd725e6a32656950ea26b2946c8f4cacc5b845d1451d4ce62663639cb32d44ba8d1ebd)
(k 8 14 0x9f2d443cb59aa843166a9d13f1d07f43c912d66a751368689d599163bc9b4f4acad69ad4d3ed504aad50f55dc1308ef1fcb721e9b3b96b2e24ad64aca3ab710f50cd6a65c4959e95772a64868a997d48e577110f50c34abb96522ecb99fcbda4491ae7450aab99430f9a8738e84f967710d248a8b0d254499455787f50cd6828d2d654d41516b2919534351ba88a9a457b2d50f08d5788d4f933459a8399fc9ead50f133455b90d51686bd1322649da081c66aa1abd2298895abcbb256b75089d28450a3457a6c4690f28d42b73b850da450977572a29888f2ed42a3728c5abca3197a9a9eb708d50aec57946e5122509455b9472b4592b4d44daec4889b98848cd682a31355d92b5ba852a25c489aea108fa888f9a9594c54539a8c26aa1a44a3868918d91e4d543a2abd7ac9))))
(br 142
(br 96
(k 7 17 0xe74ed3ec55b49ed0c72d44869aa2449b5d91752c8325ce7579ae4f85ec343e93654aa2e5d082d6530d27ed51ce73c789493f9eb14aba6c94a7b431cb51bea4cabb4a26ca9bd93da18b5a8ada2cc9730c9b258d11525a93f0d45d276b2da394a5cfd8a2fb29a18e5a888b43d5154d645c98a1c73d4a91f4f68a5453d5aadc5edca2e67f2314f7b8e33dcea3dd8a5b5b24fc5cd3c71b222d61b67586a335)
(br 108
(k 8 14 0x1455654316f4f28b5729ea297653d4652c1ce5252e3671972a51575b923bd9de58e8745b88679465d87b8711bd2aeab2dc52f1dea1d16ced112fac8bba18b9ab8d127b451233727a8f2e6971729eacaa23456f5c891aec5ed454f1a34b718a7aaea1aec5b95262d2e6e2a55116e52d3e373f122345af2f5410ea5296b57166c5cb89b27e57a36b94ec9fdbef62d6acac4992ddde1314f6b2b596ebd2e64daa498aced1a896b1a38b4ec9b28296a1e2de6ebba1d4c4c952146564eaa5172a9a345e9669968868a3468a6468972a9a08c33447346ca79368f1ef532e2a0ae5221af3f49471aa692d9c5cd3c5d4b59fde6a335)
(br 92
(k 8 13 0x7b286b58a3bda2c51898b54a554aeca894b9a85bca486b3d127b89f2a58ae72d61eef65d91f136396a2b13dc77aa2bb3b8a8a96f773d5c344b14c49893f5e61d7523ee51af513d8d11bd6b48c5dcd522344b32a6825bca8aecf7abceca8a965d8e59d9314d91b26ed61ec67a6cbbac898b14a0aa4acd445da8343378e312ecf9a9353bd3f918ab9e4a95babc4b88323c974bd461634555c62a6aa37285158a6f48d3548941314f733d52bd)
(k 8 12 0x13b3c8b52965ab70b72cd169dc7c4f84bcd5435a9661e49dad56ecf16628acd5b93b126b726caba7696acb775356b2914610e9f1269b5a87d21c9b4a9574ed1f1369348aec498fe5457659d372d4b32dd9e314cf2fc5d96e38d843f99e2dd2626d76d11ce2961e1ee97511765ab42316d6514b55bd0652a916b24cca3d951ab87b55caba7753599591612a9864ba944dcaa3592e930ee5993e54ade2e55cab9e45b926cd12e5fa1ea0aa5de17645c7cb6aa225e872d2daa0aaf3b2a2b99de52cd68d8e31cc872952e932f5a224abd25a6d2f6b4946abb944a8c5595255ea4455dca369a2cd19e8f9eea8aa662b1))))
(br 134
(br 96
(k 8 13 0x13ec516eb51864fcd427ed62a462a849f9a8692453112c611dd26d5061544c52766a314f70eeb49731fa091f12757126af94a64b594543d354a4a2d056e5ac22cbb8fadeae18b350dab7578b59746293b3526a6292ab7508e5254c513aa898b353542be3e5d98b410d5396ae57ca5268d16e7b8a13dc96d6d764bd3515ba2aab412da2dcafa2d363e3349ae049aaab6d94b2412c3f922a29dc499128d8f89155d457b9456843998648a8b752bd76bd)
(br 92
(k 8 14 0x8d5496ea1bdca6ae298a827b94162d6c46d44265a2266a2a0ca44d4f653cd1b887ba88a91455b86d5c4bb9aa768228c753548d265231f12f64ab29a899a889d2d44e96a71186823dca8aec6a9331f48a62af0771dea8d3c1b59e9b3d8753547ba352217629dcca8a522ddee9b25273951b98778fd3e8253d3712251bdc5ab3c6489146a7656a10ee5793a50d517b8b713e5ba8497a6294abd8a2957b5ad5b8f8a1131649aaaf5dd5c5195b47c44aa2a1bdd2213e51b14f733d52bd)
(br 104
(k 7 12 0xbf13ebd2cc9aa8ab70916a94a142a94696e29492af48da8953506878b04d922a96a891469b44e9422a5aa2e351274d5122a2d351a1525ba852d64839ad4a8a457b7516e2fcb37b86a96b5714b2d948bd67a0c5b852ca448c7d664a51f5f97a99)
(k 8 14 0xfab694a6113e4d53246d4466ad65bd04628af6a91aa115e518da1f559294f2668ada7452adb295c57d0a9948b77b8bd2bd9e2e6a5abd7671b0825d5f3538c9a8bbac851b148d2a69b1f08f8ea66e45719aab2a6d6d2215e51b3473aae579764d5462eca330a74b68c5c8ac25b446d14c23152938aa438c9aaef7a35a46825342a4b750ea6aca9af705ee26a6a6d6e620f7534ac619465d8bb2df06e316e16c6d43ca3678a928cc32ddc613a54add575dd6c28ca950c4eadea62a4d5556822766af7075274ee3bc8d2dd127194d24aaad069f1f19a4d47722d3a3152554ca542c9))))
(k 6 9 0x2a427e6a5157ab913b2bd7d2baa8ab771918c18f729498939ecbd4aeb2b112e66a6256eb228650ae531566d254cc32b37b624c197b4349e8a28a871527725d46c9))))))
(br 160
(br 122
(k 8 16 0xbb2a6b31355c9764a89b0934d9dd7725d571255c923b0959a9925a2add660bb9aa3ab72362e476573f22e4a8a1a04992c4b759c9c1673f45d35b0895ac499a28cf30cbba9cb45e84fae44ea3e999a9274bcbca3e4beb6a8cd42e553a8c767e2b753514206c2a9a8ad923e9ea648b876bbea69fa56891695166a35553aed665a27c4fa04b11363d8aeae56154f1299172a28b9566a6b31762dd274f9452e5673f28a2a745ac932bd8ab04b596e2de4a47ccf274bb9a959056d02b724cb16cc94a8c742856e59a3e67977359f8adda5570bbada7b610b3ada3ea8d14102b75ad356c8b3acd4e5ad111754d665a545545a20b759d4ca9ac436569546e22dcabdaea6d1968b92a25797eb10b159d4e2b29)
(br 130
(k 8 13 0x4a4b32b24caf44ccd454d7a4d55359b649497aa9ac440ad6ac857b0552205621b2366b353598a9b641b25dd66a60e2509dd614f6bac15e892d4d610e64e89b2b68ab0a6ec19a9675745189b59daca2abab726eb0951366a62cebba2d64a9a6f3568c9cbd91659854cd49ea4ea7daea69489bc34aeaf459ad2285325156954cd5820cd5bad7712d254d744c9533554da31b1522dced30a5f9269a8ed44da4ab90ba28b7499455a66a9912e9b9da23687236af5b9699aaa46aa6eb0961a2aaf5960849ab2bd1853b991285362f71556d65b08a1a7acc2c959c891246c4dcdd42a96c86c9dc5fd5c974dc8719a6088523ec1449b246d3721d52b72a21757b53db3350b32168a22552545826cd65a33f)
(br 138
(br 100
(k 8 12 0x5d982a1172c513220c998598a9b1452b6a39fa9e2b2969c4c0ad3892d2990ee4a916c1abadc55e8ab2965928e755e5e28d5796d7cb2a3e5788b96ac659d53abd0cd8b1228c9b285aa284af25ab74c891608bb11f39e8ab70e2ba932a31da35ab52b350c260943488c116e489ae57a4c9d976add652d236bf9f891146e346c245465795b4528a25d46b99a85fab4a127e56e5aa312e56d4551ae433d421cf592fd46910764d6b23065a5f957a1abea6bd)
(br 96
(k 8 15 0x2648f88fa5bada9ace8123e9689922e14919b255e5248d337117294ad647d6e919854c4d52c498a66b35d2b2565314ca545b9579489b5c88fe9d322e545ac96b2dc992866aae4d926296a4f59a9acc4c6fa4b56e9199961495576b2083a99a44e9aa891239d942b916e91a653e46cb0aa64e9ab592b69da36990d666ae5673f12a51566244a9ad4578d345366b2284b516a50a541b8d6b327d322d45095eb316a244b550a7d733528a469224b9262454509149a5a6acfc5bd4d122dcaf1036116e409c7531261ed3b50912d51353bb2a93979556a745ac8894f4e328b511664a943352468d4caf4978af91a5a4bd2d48f1255cabb342de3e48eaf452af312453230250cd2988932659b57948912e6a129e4497f1f15f76ad65b94391d5d730d)
(br 88
(k 7 10 0x4792257aec56ae4c392e4f6be5fcc448db25c55db2aaf292c645a362fe6224ca1949590bf5bca4acb66a6b32ba164b9586a624c6cd64a9ae449a6662bd1da5b93213291ac8bb2e493a1646af424d3622d6e93acdb33f)
(k 8 13 0xbb2341ec5757d5e990a9a52991028d668992858a57c6f5dadc2bcad0afd85024cad4bb9aa543baae5b85b9273f8d8479035915e51a46c2122af27eaee6c4895e9324a56ac359a2822d2eb728cc308b51a441dce68d8e747abea6bd0cd265224feb24793f8d848e146714f26d0247a4d59a2a522459b4b494d0cb091f59a9acc1dc9b508995795dab935b29592dcef09150cd53e594af55c29dcc5957350899578d55ceae9b2fe1a584356caaba769b4f5660326d15e50d164b9845fa7a56a14a98bf9a8bfbc91b4fcaf22f7222eb2915e89a902b709123d5e26b5911657d0d2e116912b2852b28151af4c28ce24440a86b2a1acdb22046ce14abd7453d4228ecaabc34c2aba868d5a9ace52b9))))
(br 142
(br 150
(k 6 12 0x45c409125d55246c98d4d294c867964a7e44894c55ad91b294ac471a9e24d598b8949b254add6b3b45ed66a62b2549c5915866a54cd538e7ec11295a89728db226529668abc7d3150d0e2cd36d1)
(k 8 16 0x1722ccbdac8b394b0445d5924d7a26d66d90e74ecbd608a994859c5d536cd2c71a6a2cea6256a954e52434ac9535313254cd58351131609294c4d98b9294c4d9a9d5c54d8d60ca9de4204b15b9cebb98268d46be22d2b068d8d556cace6e16e958a9a99a2d91a373a7c6c5895215a57962cd31446962b92ec5bab2565172b135c292652cbbacaf4ab8ee2de9e9595a4dacc5ba16a5977170b22deee1645ca368a204b93b535566a62ed2b9b9790b15bd4636a96c9571b254e35830a9c68a9c1bb45ba762dc3550e5caa5771f2ae71a8a47d31a99575cc2c2661a24d3e564d90ceacae566132935657a5a55721a2eeab4554d45821752d5b37904aa8cb34ed162a5771f12a2e56b0b1254d52224cbf669454d5824d5522e45ed64a95ad45a33f))
(br 134
(br 150
(k 7 12 0x85204993545d952c68bb2a68a2a546ab8cd2a77a1b54555c61a8cbd2ec5199a43936a935899146cd18a3349bd5aeea1aa712c90a14293a4a56a28a9a97e99668bf2d50e355293242fd0a994db444b9ae252b52525aa14949329ab14d24d49a9fd57668c5988a90b72a63e62a648f976c9112a8af68ac1)
(k 8 13 0x2242bd2266b2464a62b923e4ad5e5eb045164a57cb9d9e6259d4f958e7596534b0cd5488d2644ca44cd2beb52a5a226b1f60d446aaaa2dcaf2656a9b9452f6bb28b4b56e635719a1b4aba74929aabbe3449aae578b92bd2224d572f495abd5345116ad851add265095e42d5babb359256cbb25660c95d6d51b9a847692f5dabc17773a2aa2bd2b656e629ba475716e5989730cbf8594fad8c5126af5dc7d82355352d4c1132cd23e56eae5e95fb2d14b2d7492a6a41abe4cd45a33f0bb2e6a125e4d702af0d5235125c8935496b26eb726e4ba4d331f2f58227448ad2c106dc6922cd19a24caf4e9cb58d2f24d534564893284bd38c599775b1531f1454cd45a31b))
(k 8 11 0x2565eb2415ebd4893b51122ac959a88bd15b9fc7d3ba2aa49391b5866a584a7c6d459595f53c5e89d2bd5327a992b0a3c2926bd16eb3012ae553d585dd14b21731b58553bbaa67ed90a92f6a62f46b95ea99f8a39a893a7ea7a8e56256c9588409124ed14a289523c9da9d65b2314a9e04bc8af2fe3e629674528b312562a6a635575ae8a12a49d9ad65832d29e2aec136421c9f57aaea9939459694f157549b3274b4a79ee96acea63665729))))))
(br 152
(br 138
(br 92
(br 170
(k 6 9 0x2055d33240abaef1da8eab22bca1959de9f27a27d651f55995accacacae515e4593f4ed45cd8995cd611324fcacfa23c995f90f366b2bd)
(k 8 17 0x5953b2f51f2b6cca524eeb26642596759c69b454d7a9a8a8af50d576f212ebd4349dd7772166a1aa36517b3b47eb29127e2564da7baf37895cfd3d4192e5fa8c9a8a325d7ad92ca8f9b24f4bf5ed149e8e519e71ab6bd214dcab264a84ae93b50d3d2fd7bb1276626a6576869ee7d2254d3f4f438d2b4f57aa12bc8e9274ad2fa892fa9d9471ab65d9ef3b519651c6b097e9eaf68a2c44792ebd6c8a9a76e33dc2c5ca59aeeaf5f276a8a8a23f514f54533850a77535153d55daa13e599cb3b2af512ba72cf6b22af0d4d4e52b5614f68630ca1ac4ef4357f691ee564a8d94c32c5ca6ac9ad744be44264971c66aa8a17655e93f4ad5706aa45699aa84d3aa73b09128d459aaf53e5454555e1b730bd93aae9795722c9b2ed5b9e8bda1a8a576770f))
(br 88
(k 7 11 0x994a4d905bc39ce4b97f5928a574bfa18d99ebbc2a2a1d4d9250e5224a6095b53586b2e51572a66aaceb22cdb20a34d922b327d333f157a993a6a8ac99281574acb96a2274d59e89d3567e59d57364afa2cac47891304bdaae6cd4ca1d86b20be6aa8a7317e4bc6c2b5b248a3d32bd)
(k 8 14 0x2dc9f1d5051c6bd17a4fbb473afa87aab2909f48a1e50eae2f5c628669b08f71fc73a4482ae757a989f12e879a53a21f5794d648687d25a9b2b291598930e6b75e90f5094513691578a12546a93b3d27677194cc957aca532b0d63fa6d3e99050a8d579f899a2a86136852444958a4da7457982a17294514650b94578abd652d5b97320d468b9584dd4ca2a870d0c126d76515465091b1335356cd43056e2655b2b4a8ad2849fa5a7289927f53434f259c55ddaada5f53516a2a335c66d592fea686a8a435429128a8691eaf5eb244d4a32bd320af4ccad1624c994a494933450cf4ca3d66276a314657a64489322649728ce75308b39d141447d4b53249c6c5993550d275789151a3d7a08b57af49fa761f6a71b2362b6a68f286499924cd152ad9)))
(br 130
(br 159
(k 7 11 0x56d3d0e32fd7a4ddcb51334459362457659553add14264c9396a24f4a9d45692668a66b44544e53c855ebe57b94d1649454cac45152654d0d3c93b55c9bb9441a550d2f59216c57a3f6915e8fa4557217454c86acecbd55eb2c126e26ebb1c9576286555d3a4bcada5f533122ca87454dea25942ddc751688c5274a2d45822dc5296e471265bd944994a5ba7d62a9)
(k 8 12 0xcd54417691a899ad1136afa862aeef3459a39567a8ac4aba962c63c93b5752d9a4d53b50ed238c2eda30d25f674d6a2a914b4deae5363e3549d9e872dec4edc567436b62744ecd567436a2c119a304cdbd97b728948919b93aacb04d126ea99a8585596095335252e51aa94b46ce12f6893a4bd535109155ea2c116668b34566caa8b96a72721a182d1b88bb9a96b56cbbb38ef26ab3b444d9a35393957182932f49eabd690ad58983292ca2eea24e8ad689823127115f4d30562594e717f5715aaf94aa5cb45))
(br 134
(k 8 15 0x5fd5cb09365fc3c87a3655ca119eaf9f87bd5c94ab74b2b22ed53b2cfdca15f4b15f3f668b6a576955c566b6af9572f6a6a34dd4b17a5f93743969573b4f742d8d038abc31d889dc08ed1ed2bb489fe450f50d5224c49aed23652a62766aa68669cb653171276d6e8ac91265184caa496a7f0b2ae87ca57e13554a9499136cf21f2959849a652d5145293f8599e71926a95b89b2849d2457642d43133515157ad1091a895d33551ab85dd461e52d4d0bb48d463614b2b24426d734892f95a8467976af2f45cd77579f8e7177571924cabc48952bda2ae4b69521aaa94f9764a4d53246493373508649dca124c7194dadaa30f514649aa5463b3fab8a6d5d5113345302b9951afa5f1b049de5da3b6b6a8cfd5e514a2d457a2f65ac1)
(br 142
(br 159
(k 8 14 0x26d2550c458b75eb8c2dd6624d7a54d515e5531b0ad5997a26d53370da42917b4b1a2ccef2f535566ea17a91a88b7294bbda5515488133c9927d9a295cab91253697aa88999688166959495ca23ca8c6d3735552b10992e4a917254ab26dbd847d5f9913254db52bb48b32f5b21e55913662a64b9365222e4d54deaec12f612e4d967a72377b172a9a6f656c89294ad9489794f55952c97d4d3751aae2bea5ae6e346c2f70e60d4ea2d1)
(k 8 11 0x5ce576754c6c8d995854b66a65a5cb4b2c26a859a6c6a94aa95ca2e26ec12c462936b97286cb15510b952ab2a92dea75717221c9755ef65c5a258c24cbb9da87577796b5a54b5466a287512d65dd5d4bb3c3c6ca7a959ca688cd304a9aa8a9334c1a68bd2a4ef4ac2a657672ced1a885b977672d32f2f25a6ca2447fa8d7ea71b095936990bd2a6caaaab6a645c4c951b48bd6cab3532be356af2b58854ab26cd4d82276a55e46aaa55913b52a65a32d))
(k 8 12 0x4f986b917254ca443d3a518a9274ca43ca31524ed14f6236a2d6d5148b243c95232493d794d0ba39b252324ca8d64f61d42edc4579274d56522b12b6516a25c95958af452aaa09359c6c4c9574fc9d8249c95c6d3a2aec13668a2c75349d4b3325ecfc589b23657b451225157b519295745cab946bd08b51cac4ab3a928a11865da545552abdb08af2cc54e8a5292abd4cb64264ca3daae55cabd4d6654d5d5e859995572f67e12ac91ab5926656b113e3faae204d5aa9592658a1b24cdc4bda2b065aed)))))
(br 168
(br 104
(br 134
(k 7 11 0x2ae92d0c4c9713069b3717ac0aca2463f351ce5097aa19574d66f0f0a9264b99a8e716b4d9bc6c5eaca3128d5488d122bd5c9374c8bb394528b92257a4cbdeb3450a554972224b94088e94a91a245eae4a9c48b2d153229a9ae758756cb2d16b33f26a4a4a2a4b595297a594b294b2905ed4e8b590b3c1a565ecd5332d)
(k 8 16 0x11b4d14549ca53512b58d642463eb9a5ac92765764e8d91b2e62ceb72ecb36ce0ca98bb8da44608916caf66a49d2f50c548b16ccfe4a27ee327f370b348c6e7a54d7356d4f62ca7acd4315f5dab68dd9c4ed6659581b3db491a5e4ee3654e4f79132649b36127ea9cf68b0526e2248dad649aa559a2852cbd531262e4a95bb434d28697a8b599287d2846c8b32be849e976595b2acd7c6ca0e6a2b22a559a6ac4aca965a6252553452e3654e5a9392746ca9cb4838b050a065a8da4e5724e8394bd41625ddc497d9d7259cc3acfa15dea67193b948934ece759c24d625dd5ca98bbb3c3e8a38d4517b350fa59caca6b168f88159a87539687d12eb32a77916e5dd9e3649523295592cf6f28659a3f7d23ebc8b7b3b8ca1943438a1e1d6e276bbab99b4aecf45059b644cde6fa9aab353166bc935b3c6e7f1d))
(br 108
(br 122
(k 6 8 0x8ea52b125260e6ab724c2dd27a99250b740c767e24f8324e4ba466ab312759830eae5bcb49dcfd172b1025291a4a5356695323b3f4d576a9)
(br 142
(k 8 13 0x1728da5a14a9eae51b9fdc44b56e51a05351621c4912c6e22a69da8aa1adcab96ebb408932645ba04919abbc52e7e9589ed4c295728d91f3f2365ccaee227f4f27ea9a6c9fa5b2b4089154cbcd1487ae48f9aacc2969eae45bc6ca2cb6565649de8496ddea624c8d204c124440982489044888f54cf2aca7a715e4b99a91b38ca50e260926a1adc409c628d73232de49cd495a97599faf49693b50ea62971b4b6566aca9c3c409228d9a8932b42caeea1846e1c8347edeb9162a18912c51b452b29ad4cbb9ae204b15bc6e7ea9)
(k 8 11 0x54c1ed53352a68dcac515599a959ae8a91aea1af4b09369eacea61167d28461a0c9b2bea7aaeb395cb452d3d959a55d49d9a8b746d4512e5b9af2d08f5e94354c9ea61632328a95ab72f33a5eee6b2d4e7f250855767e1633f928aa88d4caea60943b0cfe8a20c8f9a89787b4be365664f352b29aa365164f531369a93723e7a26b6153e8b3f59838eca57d62978eda98996268b3f24e624995d70a42c93d4d2f92899aacd55305)))
(br 96
(k 7 11 0x1451164fcac40abab310f2ab579da86e50a1a7ab6b38b9c2850c3cb5b0cd4a2981564b3d15ca566a65545ef03619ac149daae4ec9daaeb3a98b3953b0e048acee6a55e56ed143bdaceb08b0acea609f9d9ce81394a995c748795e8f937ab87d2da3ea665b0d)
(k 8 15 0x10f1eb450e787a3693873d17067b142214a1b29ea132e52ce77151463dd1b5a9653d4e7a2cac959deb88a1c54a19eab0c75ca86d5c8e8b3a9a6a8688726cb92bcf6436da46e562948d26482a3a7aa1a511ea868b78ea0482a859a55cabcec23a815296e3b5332d08d266ae5b9cf45102929da8ebdd1b5f889194579ce32e0c939ed2b24f570fa24d0e57927529c447d3b2690a499ce8114f26d2b76a0aa1629574351d6baa47a8bb56d0b1ea65c1923564f64ed438a9454bd435c4acd9eae24b59145b5915acacea64bcaba4f430d74ba1e55d7e91d15de1ce57d145993f3b13b8ab944b97e25cbf9d8e52a55f1d0b76699ef595ac455dda5849da87150e7a2c95ca0ed3db06a99a8ab9354ed17153b656c9))))
(br 148
(br 104
(k 8 14 0x14328b1f2973b0a926d357286ce8499b189daa51626d822aee519a336d22eebb631528b1764f936c19394f52e3658c54a2cc11654b9ce50ece26d43abb94b396f1b2ca6caaf27a2c141dea1e2d6240871468892048da68b34c96725cbf145b3945a7adcbb8d8a985dd4c9f77adcbc9535993b4dd436d157b89de55ea7431aa5293a509062fd333596859c6c51d2c599464fa2c9b16e91a6abb93bd45b42eed34326f0fab84babb652875743e9616eabcdc4d96e182819ad3cad8a55ba6b4b0b2adf3e5b50222d2f4396c34b18d9aba9652d4d8d8a93bc73aaf4343d1ba2885adcef1539da9f6d14516f57b89de334b7a9d0e5b1d)
(br 96
(br 134
(k 6 9 0x155a1d5c26f815084daaaa6cdeaf0f2ae9a891d8555a1c5412f539a84d9775353c26ed65dd5e6e31a7f1372dedb692d4b6d5e860ca3d9fcb555e972d)
(br 142
(k 6 11 0xa6a972d11555ed650d695154d4081ef0b455344dcf56149943acb945ad5972840ac36d50c9d936b759d4cab8acdf56907f38d6e54d568a2a6972b)
(k 8 14 0x14d4b55d11252c823e95d6aa14a6aba5665ac523693a5b551524e8af20d364b93f450a92dc26e7ac5968b72bc96a7e4f1716e4b8af27e4e09f5b98b2d49e2e25c4bc6cf713f2d59d4c93ace5b92e49e2e16f0f16f1b16db895b4528aaccb56614bb4a5aa2e9ca9d64555487b2bcc0a8a586b32d4fcd42a499aba372b16672862b949f18a5bace762bb5753c57aaa91a7c576ae5c55d57bbca989b2dcc52e656b3a2896a04a9accabac2acb96862848b1435095e9da5a30caf73acce50a139d3bbea5a2a6a14ee1e9f9ac544f61ea593d938afa28acacea65744deaaaeb349eaba6960493d6473a7624d5e53d3d2feaf457288d2b49d0c59d89d7394557de4568af4f9527124f6109f2a64e8d89f8aa866b05)))
(br 80
(k 7 12 0x12754d1723693cd49aad44d61e43e964d52b8da4ed925649db229ab94e89b296f71af1b49d535d1b26041ee6b591f5532d2565995245cb119aa996859a05351aa9aaa64ef52a65488da4f35669353bc26e4e8daa6bb0505ca06860d92c6a7434ed66136629664fcee56286b332450ec26a932b99ac5450e2a354995865a08b2ecb2aae9ba1a6b155c9373dc6a90ab0cb5530d)
(br 88
(k 8 18 0x9f14349e8a9ea9aae88e9eb452a73d1eb4dc892d4f46249985a866295345576e224ca1e0ec2651368598a939ec26d43a2a4e49dea315438ed5c26cc0b167625d6749d57a1c5413b579d89759c3b92f572af0fa28c595e4cbd51d8d8af176f5938bf13a25d2357d14619165dd0e2aef11d8d8c5932f5938abd1422db2abd0e2a0ba918c5499949dc544eece7ba6e939ec8a86947e3b57728c54743de3a62a94b6aae8adacb6aae49dea8aadc7a9434ee2b59a9acc3da962fc4d8af2656f2d0ae57933277a95752cabd163b171ea8e8a58bfabc75ee166f58d959324578c328caf458c5598af4fd140fab731516598b74fcee2b2b)
(br 64
(k 8 15 0x55c4d9ed2b20b6d3d495ab23d68a3d69a3d6da33559256abd147ad3456a9b6d08e445f98a314f6536da314d7abde46299e6b9c462a8a929ea890f61ca4f967153b676738a1a8b153b6ae515eab933a569726699d2af8756cd7acada3b505a2a9ac91ea2a66a8b8a7d15de1328b3dd1b95b64628ef4d61e3d4ed969ee2fcd78d90b2ecc50e5a2bdc66c3ca2a6b1b5c8a93149d17446d453d57262a14599da7a8c338a65b21527122a992144551b9dc94ad64dc486a3a7a8ed6788e9ce4c96f2d296abbdd1b5f9ae46c9dd5c8abd4e75c826567430cf235725a98645d76ed414296b3a99de8bbd5b255cd926a76cb59361)
(k 8 13 0x1cb5d10a2fcc572d140a3a2c95ca294ed9682b4a395a2ce58ab246299222a8da2e5610aed45505598f78bb646299255dee2dcaea6aed16e4ed7ef5968ef24ae513e82a4b358794f52ca9acce54d52b8daa42870d969ca1de8b91559cd48adc5b222b3513252b957243c5ac6cc1aaf2d0b77794f2d6a69aa3693bd445e5b1d14352e5b0d07f3daae95b955217ee52d4a1c5450d05456a622e568b9ded92ae2ecbf968cf364bf87a4e1ed6d4ae36a91b2548ed96b24e361))))))
(br 130
(k 6 8 0x1254f49d97654e4a91cd4a98af28c5b946bd2ce6b151615166a688b09a335516a7271539a8bb56e7a4d52349e8a23e3b3f)
(br 142
(k 7 12 0xa92f4b926a629524fd7a3dd739d0bd399c65cab44298d5a4a5bdd2dce8b9ba87ba1f3726a95d4d45c0a044c89325e2e136b9598b72ccaf24c975eb045eaae4d69622d6738c409c7816445eb067e12ebd8a87795259d4e1e910da50d7a0f5ce9c4c1495022048f54ac450ec6aba9654d45968a2ae45ca8aa9a043ea3eb3b8e7ed1)
(k 8 13 0x35c8b8a12c49ab06a6a29cc1ec751f489b08e2589829d1422f5628f21e4d52b5094b515222a4bd58c9428a8123d624c897a775d2773f24e4ed6e62a87535e81de9f5351454d3f58ae42c6a68f5984cb8c9ed4c5e93d58ae42655f45958c12c248983450a1586a65868a8116e4b95fb3b8cb8891206c238cef50a3c3a9025eae66b151234bd662c65616e4d99e619a2990813456e346be2ed52b11021cda2a59688aa5ab10d196a964a53c5bc95234bca9a46a7cb5451a261aa697cfe6af5)))))))))),
    (br 107
(br 96
(br 148
(k 7 15 0xf756c7f13e4dccc64cbc90c8c56e724ad5b9fa431f242a0a46187334fd21a5a3e2964dccd213bd2429e66135549dd3f242a5a7d370b3ada972f1524f9170b2b6a5c8eae55c5496e53ccc8ac86924fd218fa4c3bd4f17e4be2e664583d91689314a795845b14a724293a592f52d21adabc4e9126493242d7e42d5b97a422d56353e972d)
(br 152
(k 7 13 0x12e439164daa497a7c5493e7f09b5b91d414814f8998fe9b25ab720696a7d32c518a3fc545499226a9b2e4af26ab34c86f205354fbdca8a8e8594b7b84fc2d5b13f4b13e578775ba6e668aa4c2650a267695e95e22c9992c99a5e9bda44598526968b3ccc99a47474bec20b919507672dc82d448ba791b243334dd2f4d84f932852bca5af52d95a9c126b729d92828a0a6a82dac4d4fd329d)
(br 144
(k 6 12 0x136a724ca9a46a08cd8297b791925ea2448a82828915ed44a097a64c548290b4cd51454c623e8954515aa8939fdb4a490b2af3344826eaf33a8c747ba2a1931f3dd15aa8f724e7f45)
(br 156
(k 7 10 0x545192a31d29a21e9ea2cac4dea245d2da392dadb14d496e458f7a891d66c7c9ba5662a3e4bc96cdd1fa3a9c4897a6487f2445ed1497d5d1b1523e59c9f8e8bd1aaa9987498d95726aa6d25034d8afd054d53d45958b7544cdad91d45cd30978ea2e9330e9733)
(br 160
(k 8 14 0x11b6355d5452d2aea8a5b4f105336a31d58c6695d97a5a919234b69e4b523b1899da482d463a48d2d25a91d8d1dd69348ab224cd377b915b38af2f7655252d97a0a26769574b1a9f15247514b72e2a296d3c99a4696d8ca8c775a6312a5f95745cb3c76963259a296a7dfd8955e6a62d1b56e6e234bd32656266cd52e462fd4b96e04ad91db38f74769647d1d6691d47d7e4751b29f1f9a94759cbf3365660cabd9d059ba463246aafd4b96dac8a89f136b7628a5c74be992a3cadee4cc45a571f40d574b53a2fc9b22d5b52d273f28a24e7e5392f4adee19b81575514756351666325492e62b55)
(k 7 11 0xaba674f2c6a7ad34718a59ed74b5743dd7a4ad3729733c089aae693296bd55ed745296475651aabf2cb4b999819bd444bd354ddee516374d25ea5cb45966a2fab3cd5ee439654d69617b334b65e2dcaf2965165ea74559349))))))
(br 84
(br 144
(k 8 17 0x570c92f4d70b23e7f29c5997a9323a5e947564ae17a6b8594e3f8bd498204aef729c489664d9fc4d8ee931cde4a08332836722f4217aa0a3a6b8585ebdd1f3f8b30eebd4988724cbd53984534f247a7e5048faaf332a691cff0255c3ccbd3f4df2a2ccb52f5225854d254853e8611fc93528a48fe49a943b92695216da24caf8e91f0a52d70acaa4b2f4dc47eae5ecaeb20911c57a578ad2f1163bac25f9374913693a2bb45e881294b6ab2bd7b8bd55cf747cfe565455242fd0a5ed5caf7689f2dc45af54e27e91d85191dcb333476a3ab749d4409faad0a1dd2ab72fdda1347d0e22ad064994545a14655e93317e5e9732f27cacc2d4a0e2b5194a683f38a9502890f742cc24b5124b4fe499aa4743f92d44926a5172d5aa91f4b56b29)
(br 152
(k 7 14 0x10b29c0ee93274a75b97b331494b61626d4e1371a51ca72bc9322cac95742d4797a6c97a8d8a4b5333dc97a570b13695a9eca1fd332165353999904512053ac91eea38b2a1545356662ae99093935f4a3abaa2a736728e8b23b5162c64256a55188121c9f295ee33551516162374f4ad4e4eae4a8849d5ca797f4917eaf9994152497a2e99a4c4eabe7f29)
(br 168
(k 7 12 0x475890412755d46d055910b29d7a5150a29d5e4d4a6a6b3f26a52ce5338f8852731f146a5cce3a918b32dcbd2fe5af9099296f746e562d45c96ea323aa0afc5e95e818c549a934b998631ab812b2792368f9b8a5b567296c649fa1699a4614fb5ab6b1ce495ab73f8f849499999de922dcb349933578aca6491a6685a965b29)
(k 8 13 0x4d57d0c529e4b490bd99be4968c5a296b192962d6669f87b9665fabe7296ca455e663e6724d4d52d6321275725e7babc4596f2d949c48fa467c8b5575458c8a4ccc316aea4cfe52314f918a5aa8aaec649f92627e7bd769329b0a0462aca57545c8b024d54d13599e05f246cacc952b26a76ab36125781112f926a3b59128ab2b99c9592d55d514a6ce49aa738108dcd52b4bece45d863291266a29474cd5e234d58fa06476ae4ad4725b0b0a39692d5767e276731f25a2deeeb1ccdf224b8d302b6ab29d24abb925c6b02cd296acac645d2549a5f451234ae7e2be375d0abbb4c5c888ba4a91bc957b08f73b4c538ce44e89d308e32d64893053955452766a6a8772e4a36296b390995f94655dee316369cd76322aea48cd57ccc6296a2d59a58ebb3f2b657955abce45acb65341))))
(br 76
(k 8 13 0x19a96ca438ce424d6e5595e2dc8b2053b412d29c8da14628d2a3a94b2d3c899a4d032bd2d0a5aea5a7916f394ecc42bcbda28c5336920cb45a091717b2b116b8a831f9ca449a9364fc8fce52d5f8931fc89294389024ce629d5b82165a8fa75864b4852457af92724086296b394889d3e45aca44e96b39a0895ccc2d63e26b5995ce43b95f29a8835b35514e4769ee85dcc274ef4f16ebf10b488af40d3a9ccae62b92825d4c59891b2ea62ccc95a6e9894b4dd317b9318d8851d4c599a46a218a91133a8a6224ca8c0d3a40cbd585312b35148dac579228fa28712eaaea8b6111e126bb411338f95e5ed44ac951a09459aa456a414c523e26899c0d1fb591e9d18a790e24d522b59c9590c3612b3510d5514c5a3cc65b19)
(br 92
(br 144
(k 7 11 0x25c5ea7c2aca527e1613ebd296a28cbdc958ee69a325653122c8f2449f8a8bd47c42916a527e167503eaf55747e165b89ba62acb5442923412f632a71598a8ea14e854568a4e54d649028e939536522b2850ef428f34d4e54a89)
(k 8 15 0x85d149d4a51924a5a99a2953b390b551632948b3c6529b8a04a288ab269233b3528aa6e45718c8d08a764cd4d09934d17d4d54d64977d0e446a88f9dcbf4af2359133c0b3a8192bab88b8fa923157b719ca4492838a4a918a99a4948b4e945275f2247574cc2b285627022bea3acf0355ed62bd1f450912050a454b5274e2a6d7632274b59485a99a890a78f88d57859c7eae3dcbf5ea444696e5993e2ce3eaba069d9cd044899a47e6e47c9d9f89d9985368e18a912d696a2cac4091a234a29c5754896a4eccca296a4ecde320d5ab9dc454793dce2af94852522d506f48af448a3451a665a93aa59cd44858a313e7917a4ad5e9128e5e94f2fe82858a96928d573343ba9e5d54d356568c90b5fa46a22f481214a5a28c54945e9aa912967216e4fabc5790b5726a52c0d3b31))
(br 124
(k 7 12 0x4ab349ca8253539146629d05ba75613889ca944fc71ae8b72fe5a9ca76622b32d25a4ce72a523499a76a27910a55c9fa671f4ea04564cd2674513b39584e2276824087ba5a85294cd0a596a669da8a2415f2b4968a15f2b47ea2494a709d9aaa31f9c89a8afa8c7e7e2bc9ca8abd30e6691)
(br 144
(k 6 10 0x971f4a286d1e6eab095551672a6a243c8793a8a3334794489b8aa54b489b3089ba994e519155149b23e99bbd5e911120c29722c91858c33f936a5)
(k 8 17 0xda3b926aba063cce44a4f24ecb4cd22a294f266879b08a54b5159488d8c9c4aca8a5353a267713369223e9d94a04257735792522e3e47eae2957a4951f56c29ca5629deafddd4522e95db48ba5759c88b9abd0355c8ba565594abdb08af45457c5d2b47f022b3150ee29d1a51ce4b58c3595055670247d163256ca73dcbea4b331ee97c7c4bd33b093f2cf33ba88b9ca4b453348c95e5194f15a4a440a336c54cd14e4b546794a8bd11693126a328e9a899bb4f724e7215c93a2abc22d5ea748824ca7a2a72910a742e5a312c59c9e54a4553327373147032063bd5c4ccee36922af0a32095328ca32d4ecc45146911655449451a4519551a262a34a8a327e47abca712a4595e2bd4653c540ee45bdd5e2548b5194f394893328cb7146912259a1ec9b28c98adc5b9568b18110a7eaaa6248a548f8c329e06aba053b41)))))))
(br 142
(br 96
(br 148
(k 8 18 0x2d6a9a1f512f6316d25acfc5ace413666ccd2129f3fb498d5f6822573f13e549cb3343ea210f05316da2de9a5c56d54569aa8ab10eed27e9cade3e23426d4e59a6426e6ea7a569f0fab73b90f4bc53d9d4313e9796f370b74c91213681264897284d912e5428b326ea5add8aaab3443d2f5397ea1a3e87099b0aa26aaaa5a9f5275706f4f96e1876b2de3e14e59933559864fdac28952448974c5324f844cfd3316653a64c32589f37df482a967b8f752d05256698d2cd99a1eb74285ba6489112851379f89bc144ccc66687a6ca5879224692650a7d14b9fa1e8749d94a5aa24bccd30266aa34b8797b55c72aa2b59f8b724cd510a4dd26b51264b9875590d242734f27f4397a3e2fce31c65f9565d8974dd0c49a9e66099be9bc62ade56af)
(br 156
(k 8 13 0x49a644cd3305132a99734503e95e9399a3e1267d1266a97a95237426122e9f94f4d92f5384d99a939b85fa4cbb17d17d0f4996ea799949718930b5d0dacb78fa2454e86244892863ea653626c3c916af23e8754855a345b916a92443e88d2366d1aa666a0ee46aa655181449168a136538f246c6b4c9b4b327d6aed29e5266e14f0316765d833bd5ce2a6aa2d24a1abdda525c62cea79dca79c6a1abca1c0e662dc7b19a8b8fb14a189aa447f2d636126bf2925ed2e1e29eaf2f557998b555d3f2e6f7156bf3363f51)
(br 144
(k 7 11 0x16921672a8b490f250545548539664fa04a92d545a4bb45a853977572bd7233449a1c3b90a49a6c99a82af549312473fa4d44468a7818a72d333392f711b513b6ae1746926671a34ed578a95e840cfd3716aaad069289)
(br 152
(k 8 13 0x93143abcccbaa1499a170520a4a8958598452d3fa4a06ab8aba671a2936913e91858b8b2ab6a9b572be66c526a859a5c6a66c0bb42a4b9525321a5ca1a934aa70255c55f133fba94913f63c4cdf5264cd6e38ed676d3c99d4c5ae9f57b4d948c97227cc3152931eed485fccd3f43ed3572f44d58a6ad250210a3e9aa5eaa476ae549c48b3afccd3dc53a167bdd43dd0a3deead51267b84d95f3353c14228fa5ecd4878cdab8a781957354b3d950a2dca749b153351)
(br 160
(k 8 12 0x9b40aa4d530a6aa150513254d1439732416d2a2849b2aa2b3505c69844deae2be3647cc0967b4d5e666358123e42eaea4da67e1771f2bc9ba7f57a2b144fece5558d214b57b9234ae961b4b5266d531462e1505b48c5415852aa62e046290a82da59a15e5e88fe348ab724d23a2a242ab3fa49572bc9b5489be145acd6d247caf55e8aed26a578bf3363e246bf336ae2beabccd238c90308d8c8cd5cccc55cb55bafb3f48d1223f3f23e81aaf3316a5ecd4a599b234c87bc7c42ae4a2a66af26c24cb7389124cb355351)
(k 7 16 0x14b53ca59b92644ca56eab4d94c515fc0ac264d230958290b0851a5ee84c0977b911b89126586d668a66ca31240a4c993085eaaf6b31240e045ac8199a46bb448a5a4d8b452d243e8b4d28aa5a462f48d264489368125c264af5394f4dc1410521606815589b2bd32bf099b297a57d2e6651453d3647c935fa9666ccd35189548e34ccfda3511659a94b978a5bde6f49))))))
(br 104
(k 8 12 0xb32d450e42a59672a34353c43a9e2d5372b9fc2c52e422a28933e7e52e732916350d4b94943286566573f8592333ca5a5e8bca44dccc53c2cef5726a5c897a7ca325ca55a8892e4a590851aec8da7e5aa430b48af42aca7a194f55e822a34f989319f83e94ab32d59e55ccf0ab4893652a9e670329aa08acdd56a1599fca4aba6741668a950ca0c0c5a95616aabbb8ab0b555ddd0e61d0316aaba7cfc2a5461cd6353d7e2ad9b33a88a92d49131a44d04564994895221d6a66d468a5cc971465994f6b1372dd462dd4ebb10e5199a8b14628cb934d2214697aec7f5499aab9cc7c9c85d1a552137948778fadd3222e28c9f5b92eb5264fa21659b35212a43da3685ad54a232bf2d48b9175e96ae31514857e5ac2c5984bd45395e96b1f22ebb48894afc85a52b52aebb16ab74d894a3eb5152b715248aed0e93)
(br 92
(br 144
(k 7 14 0x524bd9fafcaf97aabcac5f8614dd0c529367528295a24a7141516562ae5ecae7e978d315f5f9a69b9bbdc50e1659c55cc54115f43a8aec4dd122a3434d9572af0b5bcb8a8b5195b3ca890357842dd5552957a26c890bb5fde4cea064ac5dafc9b409673bcbf50ee2a0d46af33256a59674dd2fa18bf067b34d54d8f75fa145f9deae1aa9b2fe921574bcad5f29)
(br 160
(k 6 10 0x2675118aaca9a4cea3452665493366cc46691f16a6ad5ed239d57a8ca4548b5335124693551462aa44cad41c56ecdce8cd11aa926a62a449a2d48fb34d22a57b39)
(br 152
(k 7 13 0xd53142509962a4b8d0af5d9ef750ea6294e204b35d86aa05ee850975b94a28c9f62894a66ab0e71deaeb727ca5539335db949989fa970b0d24feb3654cc216ae7395f29b4840ece87266a3133629774b11b4ce9e35656f714e5dafea2a90d699810a6b4d8eaab1334dadc9f05bd94ea62a65ee2d248946e71565953285858852647567b34ac96e529da46d0fa88bb2f5030e552d5e6739)
(k 8 15 0x335294645a9ca668623497b392ea728566aee52aecd94a042d6e22d5718c8768a3a114e76a655911262935cea922257b719ca445d9562ac6696b4552d1f29ccf95a4616abb33e6a53ca3152a1b354b99862dad4b50c16a81246915f9671e48f2ed465ad23594bd2be97338c949152394cdab8ab2a495956cd5188fa57872aced5acfd0f0f73345f9deae57cce520f58d1477514a46aa4b5394cd21eab9ee4ce962d494aa5466114a549ca5a99a7127ea686f4d4edd09352d47d234bdb8975334b54c8bec7d0faca467351))))
(br 76
(k 8 13 0x123495042cc4da56a710abd48d4498aa27283a91ab329ca318a9aaf5233912228c85082aca458b45040a6c876289cb168253d4b4e6622f439d0abf16e5fa1caf19e7d2565f99e9ba8aa415e611c6c211f454e6822bea219c8f27cbd2a23aafcc348ad45456a1026a99e2958a4cd9b5116e4d8c56695f410bf4d94a5799a4acab95f3343ea33154ca4b88c32f4669c481b08cf4e6622d4a915e3e922bd23ec333c99a526792b8fb36a2f9)
(br 84
(br 144
(k 7 11 0xbd2fc4e57e59a945d93342d7a7d3349f9ee0febf258a72064b34c4dd4ebd3e8bb2f4a8afd224cd9b772565d96e54442bb442ca57e872a26999a26e7719e8526e935d8cf5988521cab5fa6c4fe369194397943998a7226562cc9b1ee94cacc24a4f72ece23b4f74cd22af)
(k 8 15 0x149a8a72bd24c8d17e48c935eddc629512357e545395ed8c409de4e682103334e6a22f6634f1513b4bdac8d258471535027d14e479454e58a2ad7e505515a8815ba1c388b0a453134871ac899ce54525751a0abc4bd3e4990e59899a05765a8ab5f931267512674167a6c269123363e999024e438b3c1c55f33b095733d334e6624ac8da46bb29c53caf9fa731f091294af5e97666ccc4395e4c4713e8af4db3ea2f9136535ca6694b093ab95f331cf39b09334fc267574d842927575293357da457b122be4ab0b36621cb3f4e499a729b2669cabc9fa669cb36821ce57cad1f15626cbf85840a634f1569b2be573f16dbea833929ea9a970f0fa4d99a21493b28ab1847157ccea329))
(k 7 10 0x614ab3414c7f139a4a3261a8ad4668cd388a50a2b5336a289145584619a7515a8a52559a81266b886f56444a4e721c5391d43decabaa1499d16a2635b1362852664cdb1a8d14a8a4a30ce54a3dc9cc7c6997661ccc1a6f721d0a4fd33a686154e73515a8b526ab34cca1939a8c7d9a91))))))
(br 162
(br 92
(br 144
(k 7 11 0x29492a242a691d4485a250a48af4cea7292a2a1eed8a1452512a8c9539528a1a3285244a95ed64608c122a44f148a13461224ba0a740d571deaf2ea2592152890ce5f9671515e81aaf514685fab254a14549c4095151848942ec43092254ae32512254ce57b4114a5e84694b1f0a94294abd2bd12282b8a348fa9440a82ac92b2fd73b8af6a34d)
(br 156
(k 8 14 0xcf314bf14d5670247aab1f16eaf17eb5976aad5c3e91298d244d4d226b91309a29888a99b41345126045d18b4d1810a39d4ecd52226b81524fac9282ac8ba315da40d6b23cd19aa644bf12b88e2488c0932b8a44b5976c13466a3445ad81526e22fe6a9164862a44c1a695b4bcf72fcb98bf8fabc5fa2a2751548953030f72fe3f57a0a345196a729471dd031331f68a62a512b3dd2545497946c5489414c552bd)
(br 152
(k 8 17 0x1ce81a6ca1a8f1919ea394f2b3444df363452b3e952a30bb3b4ba2f4a51290b1cf472ef2227e769435393b0b15e73d1cbbb3afc5955117d492756ea394153502245da18b4114142975326259d2654d6484ce9a8552bdc7b99359eca2ee2a2ec54a96162a457afe8f2f1da3b4f723687dcc7b9dabf4643058b2b2e8bd6c59d494c11293553476afd7328f2bc8d2c25f4d42a4a3144ebe66a4d53224457a75924bc912a57b7502dd0af742c95b3df2136850c5b28bb414d53227592cd)
(br 140
(k 8 15 0x64d1c399366257fa795f411f234532648915ed6468d34b59922a341ac881564c9a68e740cbda3cdcb297f2065edae833314e204c15058a5d94f4cd377bd2c17b6747e823dca6a8ea72ee6e2654d3044b95e235334e947538c18597cacec4a6a8f574565651d152ee46454a72ec9d9aafc4694b2fc68d65322d51b7c91564947132649f35952e4659448a75152b2a5b166a8726e87a6629b414d5025ace714ed14c891454266ca9aa9a9d648455229ba66f722aa73157aa3)
(k 8 14 0x4bd334d4a699ea397a45ecb692d248d6495a6e5d99e999023dd0b4cd23810c2b48d8832b48c285389374bd474cd0b48dc448891af6ca4ad1f25691d94bdac9591224391f5fa34b8902ac922bda693329ccf2ee6a4dd351554fc77ab8cd33ca7738912a57a14ee74fd5557cac5dc8df35119e0cf17e5691a16ca3dca72eccf57aae216912a57a2654d4944d4c553722611654cb945653292c5426a611c53240912cd062a654db285d4954dce97a916491f0e38926a72a64266ca2cab74692b33ca7594895ea14468a7224915ec943dd67a88c9c8d35a22dc216b751e569ba5e91a64978a7912b77b88aadcab2657e17e55a659b1f29e5fa8e76a5e9ba6a91d5c2fd2f3dd1a4cabd834117148923a883153292a459349)))))
(br 87
(br 96
(k 8 13 0x324499c653a64a90c5469864fc64c697ab9a5b411532125e8dd24a089aa9b391199c95244d051a4ac955e844a32a4a731f293334559247d3382e04549392734d273352429c9522725544d051a06633a54a1cbcb8a83215e8309f48911248a9c9b648bd324a94e4a0a728982aec9592b645675f8893259a2ed1b829674ae5e264c998a921415b926a3af4ed5e54920aa68934be82a922ac990cfc4da4212f64e25059c8b72a4ef544cd1334ae738113f4e63e9794791a577325e91d5e8355)
(br 100
(br 144
(k 6 9 0x1471532b2b654c649b28eade34136614693f415255494326d22ed23eada8e3b47797d254688f2ee324accd5b9368905d494c22dc9b449394952315)
(k 8 15 0x2a4cd12f54d243bd438ba4a95ce45fa0a265ee51c642662ab09f28c9c42328326d3a24c76aaa9f976bf3149b469322751533512146c526ca6c644da247c8f74bdca8aa342fd0e66a5ea92324da64c23348aa344da64a938d0410649604bb4fd3a274c5548c5529324fc8f2944eaa499188a9264e33114e29cef4ae668f8493e5ee0cc5f4962a256a729281ccc95c7c4794e8fa56f74577a176c98cc519ee5f27298925253e45d8a73be363dca79580f464cca4ab31f2b3151f2f70a6ce4f95fab2979462bf355648b3e5efa32929884588339275159a9f2acef43a1471f4ac95a6639c8f2ef224d505c0c64f926697a2f49116a5936ad9766053f95d06de23cbb24b412864dcc5da91))
(k 7 12 0x19e6125ec4a24c4d4467a0b59112a8d3446d042249b6792f5fbb44bdc653a3e51d2f7692f4e69a1dc3ba4471ac8a71c69314f2fa0af433cd22fca0c857a1a467d051a39c8f4cc64a88b53349198682274cd388cd1c46792f99d0491a5699d445d99e9994f31548a72344eae271123b7aaa42889208e34124629e56336675114e33ca72693a4cea3314c895bdd511ee9988f5daf4d330d22f9)))
(br 82
(br 144
(k 6 10 0x5fbb4a8d6469d349f842e924b65ebf25ddc47ced2ed7e8719e24d2d525769b0b74494747ca94e69a1ee67a3e895e44f8b254d46b2d1082afa9257d49c688b082a4aeca3272e533485a4512c9)
(br 100
(k 7 13 0x19a38d84d124415272986c2315792bea1a249d0f71b8a27754c92a56a30c33b94e8d489332ace52865e66a912a5a3391ca66842e5e99d8462a648fce52548d24688f7489ca6692f161488725115389b295740c5f9467ba972d4e9a32a6519445f90e51a964fe5ea90f781aae96a758b31)
(k 8 13 0x85334990992a4c3611526688533442c9d5f98666a645e99aa930d44998e34cf529c89d21533311ee42a4a51d57526c23dca72ee621eecd566a2812469590a929339c892bdd4717b33b88d190a612babc93565276620bf2b48db119aeca4695a66a291041c592b4bd06af9322ccb713597946b57195f4d4b738ca7a38a1af66626e53d1ce32c3331464394d5fa0a66a24c4aa40ee4495325c5817d0aa6cad2541abf59087394cd2a56e3dd3347d7e2fd0559a66a224ab32dc42922e314f474cd6919e99aa44e99a82a66625c449a3e266f3352e2c4d348f8fa4896a5f94747d12c6d6672d1)))
(br 102
(k 8 14 0x8932aa90a98fc144b6d625aabadc5baaca99f854c7d57aaa668209fadd3254d0482ce66ac10898282a31f5bd0447d6f594c847d33514e66ad113a28290a6c4c52149a928f678c4aab414841ad55a0a7290a4c8ad244ecb4aaa42a4a731f55811535a0a729d12627467dbe82a4d94505324ec545063e415263ba256e524a4a426127f150454d50298a729d16e8951b2410b2b5b8bf55895e55355a8915985a9671b4bc1fa872b6785bd3f51e5626cefad951a1cb450e5a9355e161a2b72ac5b956931b1605695456e5489b23d565acb4b0d2666f9)
(br 97
(k 7 12 0x914c4c590f412b298aa2a0dac0f90e8f18a4eb9c26a812665a39d495a8992165da457af91154b91f4e8908ee96a6d764fc99a2a81d24449324ecb44be8290c7d5651d3739cada9e9bd249c89d4fe8290c7c4493b2d51b24a0897d053129697ce5215e8b785b96a95b3a5f414e4326aa9fc863e28298d2d21968ab22ab72f4ed29697cd692c1)
(k 8 13 0x2f5210e723d7e28d7a9904d50549a757e28ca3c2c932ed7af907b6293a1da8adac8f13b3f5593f2ac49a75762d7030ee5f9c74918ab2a2ae7121b5b0273a4d4e10bd894462afca911942d7e53a4d46c91335f88110a99598935d89caed7ad1099428b327c4c9935707d64d95264d692132b327d7ac126a76a0a183054d552205a20bf5952696a7434d765faa5f24543154e518935da448292f4ac39b28a4afc8728d2f62aa449a5ac111525f7355d26604d14fe0696a75924d45faa449a92968871dabf416d64b5354167ec120a3e90ad104aa6a2eb155260b25329b))))))
(br 152
(br 92
(br 149
(br 87
(k 7 12 0x611aa6697e7508b20cb319a9b136bf3ac542669fd9d4fa389121c48d6cf74ccee598c94db1455cf6459293e48b1290faa69727d065985b22b574cd214db3c4e5924f9329d0f6678a1245921f32f51d8d14248d64a34397a26d32a7)
(br 94
(k 5 11 0x17e186a7d448b34d3f51c548a89f6788a9cd4f210a38a845b14f2146c548ce4539694e69ea9)
(br 171
(k 8 13 0x4647134ca591559ca74296957d4b3ba067391934c3b9ceb72fe2c4f96e59c5f39d03418f72dc51a7cee314d32dc7caa54e5fa1c5b8774f92f5397e22a6ac647113e51b14d3cf82dd06379a6c510a81c64e748d0e264a1a72a8da4e757f16730f72f9294d6ce4fd39544ee2650a8188540e323dd5b51c8aa7ecfb989931454b3c9ca9dce4555151d33afa6c8aa7299a061f2b7264d54289cc65ce564c931b8f5ac69cbed2918f756ced4ce974f)
(k 8 14 0x28cbd947b48f73152253d473f46c48946948392dc246b29b4cc542957e13699669712aca551ccc2ceaed0d4b97855cbd4109927d229989951a9c28d4e505ee8728367a792f2d2a5d65419f96752c99d3c53a1c4c8a955a6c4db0e8f0328ecf824da491484a34389ac54908be531394fcbf434d921619170a95199b5f296669ef4f4ff022834f15d59c9a3c94b2f2833f10e6193747818266d24895151d471528226c6dbdad23e52253d473f2d31b19a394a951ccecaa12ba9c8bab3452aa539b494715252d46422acb327c9b13ec527f0b1328598aa3a9d22e7))))
(br 95
(k 8 15 0xcd484c127f511654d59a296427523650d2f9095353523506665252f4dd2343ca497a57ccc97ce68e077ab94ba495f3394a9c51a965584cd9551292abca4d6136ab264a5308a4a964d9573346c55cdd4e244a314655d0a8195e9b3abdc81899a48995e8aba0426d0a997b899a0642a44af216a32ae8195e9b13f48aae2460646d5e993a8772bc55932a396e852f54f1514a26dce28c9b39c94a82ab266a54289b23c8da1d5ebb0fa3c9321e67260bb42e333529322ec5293285ab8c329451a66062655e9d)
(br 77
(k 8 16 0x14a4fc0d0b0995ecda27c99124a396ed22ac9fa6e9f2728aa652214fb2a854929eaf40e664dc94ccc68966adc5eaef724a496529a9294d4ea4d5f21ac752759246c62a6b2918a368af3ac5532cd0915755231535575756090b27487a7e8db3d9a2654713ea7866e5c794fcbbb9a84af02da1e4d18d3f4cc0c56ee6a7d5e2a31515106d5296732f2924c88ac2c509cf2f21676c0cb61dc8da2a8539c4c9db033695b14ea7cbd03ab94708ba1b3ca3ab297a9cbb87a1c29cbb3de5e998cd4e51527266a2bb12884cc553942d374fc5dc3eb20af97a67154e5aa29552a31025650a8a891a88912bd5710a48a84ea2a34d3554a266859d4adc559321)
(br 167
(k 7 11 0x10f48d0b26a94a174b2729f8bb87ace4551948eea29cbb42d33a5a8c46e326890b51ca3ba93f40d231770fac8c52eced42e96870a5a9ca8a3e162f66d28369192918d869a3c55a9e6657d479bbdcaba06304a98d8b2aaeef2ca5797aaba9ca3aaeb38a9159ccbc688b72669f7789f3be6e3dc9d454cf47966cd)
(br 104
(k 6 10 0x11b16f8b25e999ac46d2fbb8e643a0c9caca48eae8197b5b17633d1e34d352dca953cdc5966ead9525ba6ab313f8590b52c99d955742899295418197b43)
(br 140
(k 7 11 0x3ac2c48bb4bb2069d19e486fe2f5032bece2f8bd40caf47d0c2745da7c999ee5d93aa33b90347cdc4ceae5797a4bc5eccc40d7fa3e8ca3a5e2be6683b3897244aba1ea3a1c2f696a3dfca5a8e8fad89cb9c9aa83032bc90af6862b655881d6d1bcf9cc8197b63243779ba9c4ddee287154e65e1ab572bcbda5a422f546b3)
(k 8 13 0x8ba5f5b4cc978eb152b26695290c2c97ab2ed10e51a74bb0f2439469084b1cc87979332666bb38a5a431b0a3a58a34ba1e73cbc94ccd23ada9c4596539d575d96312c5d9ccc33588b1db4b2ca73aaebb2985399e699777717625d8cab97a8d8b65d9cc51b0eb73729612eee4a5514d4b72f929b19862a4712dc66a43772a29ad8c8babcc3adacc859562acbe2ec90c2d1e2bcc31877f1165f0f266a428f598bb037b18be61a3e6e22aa8a6a5b97c118bf6326aaf30c5d8cf2ecbe3dccf2eec661cdcef73)))))))
(br 87
(br 96
(k 7 15 0x97a9a62571506fa6f25e93122525424fd5154cd45da7f4748c26d761eca3a2a8753926c909b5a4d2484f221c7950879136c922a62ce522ed25e26cbf466664ce470513f3684d9ca9327e6625e95cfd33549154fc3dd3f3350ca4598fa4a94ebd00866a9b308bf20a978c29b76826e6648a15154d5c62663396e1ce2e9b4989ac6c399663dcac8da6695a6c99ca54e99)
(br 76
(k 6 12 0xcf4e52d272969347525691d4467a7410b154b4a92568da757e2758612aa92759e2457b1914e6784da4ccf29c9d998a723c9b8a84dc548ace5dac90c98a9193253a4ad2f25e95cfc4fccd5329)
(k 8 13 0x254a516e52852a8cc238a749c89da8a44394969e477c854a52d1b20cabbbc41cac999469b051d769a9289292436946799c8c53a4cc7ba7e5854d49666e511950deea387728e673914e4d89b9589b23c45a9f464ac9b46438cd77b151aa26e4aae89b8abb411e75456327788b4dc8522c91de0e29ad3c7747877a6b4f24677538e519e8b10e9a96e7710e9aa9e562567722d3613b3926651cb5f21aa7134c95adc6a9da64a6e42a104eaa32b48eae54522254cd9989cc14aca827c9749ca66d527296af632624abb3c81a5e3692bab93948bdc7bb7a1b557c4d6c8ba464b53f95d1c4e8f7d1ccd920cf26eaea8cac1375b59d4397864b149d95cfc4b9262fda62fd0a1c4a14fcce5214a5e9848297aacde42f712acd4642a9)))
(br 82
(br 144
(k 6 10 0x1e43b4f3590ee4dd2539069aca72d11b5494eac92f2a885d99e26de4611767b99f51bb859bdc64b3c9325a5469299aed362ed0ea9)
(br 104
(k 7 13 0x2449d11e55946a91174da962a49b8d89fd9551958912a49d4b61614e85a39579489340c4d9a7574b666bf2864d87d5489ca6c94aa494d0c3dd5294e848225af919e45deea92f243ea339af8a78be7f4d4a941885274914cacc9c99a334266cb2d428a790e7f54adcbd)
(k 8 15 0x1330f248e04b29574ed7455d3a46d2b48d44334bd3c94217e5e9e4850935f9869d4ccb4a899a34d514892d4ece4246a255eba594b293ba917e5ee365a5449d9c84cd0f4fd7e8513e9f9ee999260f697afd0b5725e334e5998e59fd2652a912548d2d136f229ae51e4cd3a854ce52d629492865226626d27574b53a274cd19a7bcb45497b3915261976e511eb992f4d9c629e5610332aae95a6cef2088f38d2b488e55080c39eba4e8ab30d9a535ca9c8774624c4ca9aacb9c18c8b81a7438ac22464ac6b02cd0e26355db08549df6527529a6b94bc8ea4ece451dee52ee22a55f3bd0baccb4a2274b4b34508bb38b94a389598a4eaa492932389e6b242d9a146abd4d5951def2d12bad8adcadeea3ce712c9)))
(br 97
(k 7 11 0x5d93a91136558e718a85cb54622b032ec45a8d2216e5d9472d4eb249699a22d2228d3a1472d7c848af4738d359166b99362ddc7494e43bd22c990a84429224e896a149120696a763212f36c545a61636cb5392449d64a64a18b721e562dd362f52d29690accb722a42a6aa17192138c4f96f0b4a4fe4154b1424fcbdda20aa129250a5a9b5d8455929ca52a14b53ac1)
(br 77
(br 76
(k 8 16 0x12d25a9f15724d034b5524292f41522a720696a8c28d0f4cd532910a459051d4854894694895a5ea96789310acf4a5a2b310a10a9ad44754a5a224481a5a42aa473a0696a8e324b4937cafc8c92d4e5a2b708b5b95633c931d48b25aa325aa73c88da9d2225aa733c9a934aea7296b1451a1e99ca552c91375396e4bd664a56b51cb73b44be2a27c4b1aa8151cb73b66687d5d0a4a4872fc76cbc76a528512f5396e599de920b794a2f33454a8c6ca1a9ea8c3c5590f5996f731299b929456664bd29878b38bd5c8da1e46c81559525b92f59d252626a9f3dc8713f2f415421da49aac9a98a8a9dab31529f0914ccbe24aa287a9e06282bf3365ac1)
(br 80
(k 7 12 0xf6a0a564a546c915272aac26af74993e9499a6a8f94a52167acc4a52659899ca5563b424cef294fb042e8e23e91540905484ea39c3e9bc7ca66756792f39c73c2c96be5263dd054bd214faec7b90b4ad0f46d0e13ac93e4ed51a42b7)
(br 84
(k 8 13 0x46413f034e449cce32184a4d46423464b054d4a1a56a8897a7c608e5adad693878739cac5524a39f89f2ac609ee66a4e672925a335665fbe49493f46d334b4a8c84a7a6fa9126914e57655ca8a4c90d252d26696aa3a94e5824ada94e566d522e40e3692a5a35481a5b254d429d4192e349a46449c952b1ce819271b4b6ca25f1b4ac3db948da7f5d29a51d3320923392b32d6293324d0324b2d4e9334fe52c9)
(k 8 14 0x95081245261665db3c92a065a9d090a9d261c693598935d84bd76932ad3ad118a2b2b72ecbf968759095b51d33728bb2429c8e2a331235a42e526a24a72389e62a24c5ba8cab6688aa670304ab9c938a90355892c543a9273962a9ca314f0ef5b4e5217392149aed221f51710b5d9335ba4c51957031574cd6e559762669340d7e1dd0351cb53ac91923b494a6e95b55174f87d45d6e1e45bca4829aa2dc9f3546ac665216e4fca4d227cf357428834cc2447d275929ca32ab139a1a7e060d2d53b440ca48a9224ab269226705355391aa4093b2913e948852548ca52818284fa05da7918a3ca9252652355052829ba0a87ca50a43d224e9a43e93a29d2ac94989512a4eb245fd065ac1))))
(br 72
(br 96
(k 7 13 0x4d4d22fd4343a9c3b90a29d42d52d29c834a728ca0c8acce0642915a4aac718e350d17419424d5054e9055987926b4932462ce51953a4c7688192719525026aa7c19d17418fa508bb38d15598b34ad3ebd08512642a0c7d558b2a149322a62a6b032368ad254e4f89aa82c5282854156699)
(br 144
(k 6 8 0x2ccd51265daf4525395e8bd5da846a838d7f775eaa482ab224c73a9ca128cea126ab29ca3768ab29e2ac9)
(k 8 16 0x2f43dc9620499a790e831ec9d0ca2f8fa508832691b48d1517b2bc0933456d638c8aafd2b9f88aaf51eab15d18a26ce5520ef395083b9de932853abb21e54a1628e92c2ca922b355f9234792548e6e1dca1272bd95a8c2375d54897c6dca46d259c92f1ce499947738c3b9ce49afe2a4e4a92067711541916e710e55952a195a9c5eb1a2f4ea4e8bf2cd9a13abb2ceba1aa9ac6c5ecaea2f91391769d049175ca9ca9c24dca1c62a9ca8d92156bf31449aba9cb24bd548274ea8290abf1462147390a8328ca8a3693538752748559b149c8b327e2a5451542af53319035a9d52132a928c5490346d3fa8c2d4708534eca276af335f88b46c9927c4cb8c4c93ea75984cc2ce34e57a1654ed742f63291a37514e576d1)))
(k 8 13 0x22aa4b0454d041529360cd424ce73452154890acd4213e852744fa84a91e53960c147519e23d422a49525a22cee9d5b8874d4969f449afca794fa1a0c21d432b23d562843aa549a96e9d51b241e471b2a6a2eeb1a9e82d9449cd5520f3654d52af908aa7249b8d4f4ad562541b53385aac4ea5aa35f8e75854f1dd2b20a9a92af92a4b2a0a1dcea9ab456e10649a5aa99334a5153badc9aa2aab0ee95a7d8299)))))))
(br 167
(br 102
(br 104
(k 7 12 0x8fa672d13226e1e43e96575695842ded3712d2aed9666594e79f99d264c1287b1102aed865b2914a4dc499423b905576cb331465a983596673f9484cca4f99688f9dc95dfcb99ad441d4999496954df254e6b391265b92b46e1655d654b6524b51b16fb762c55a663e13eb32d5c741)
(br 124
(k 6 10 0x852457130251ed239d029c9579a933206936111f606362c38d5a67e33d292d31f9c9692d4a1d5e5b412d242cb926acf5a56a4ad1f4fd390cf3ecb6ae19f2d4e4fe1731f48847dfc54b3d692e66751)
(br 96
(k 8 16 0x4155d26687a148aac2a88b6c14c9c0a8426c83559524f96627cb3508f74fd0f4292f1927b1364d4f695a7cef57246979a15c551594b0ae2a8d5d8199abc9fa1f1f2a62669b5acbcd6d4bd389b22d4b44a7f2d15613f35408b2a15154d49fb153225f29255654553564d2455e5a8a8a4aaeb730c9f292ab4095109369236a587be35699f9b4969fc97a3e91a5b572453246c9fc7e0a2ca8aa6a3716e57dbccab0a9ae249faaf5564d049a8c50b98fd04a9973354c87f55d331ca775a457a93536492f46e0b39)
(k 8 13 0xa4935969ce39c6909292a949930d842059d267254e7024d45aa06c2a124a9c94a4d45d495022163ed85494cd44168bab29394fe0a5452d24b3f4097952533410af39c77cb47393596a06c226454d852550844d840ff53558ef5792954a8451a4672266a52ca94aa454a849aa2a92a045598691a493515e46d6e265394545bc9535de8dc5496928d575796152492a044d9c56f6f31abe91b4b72ac29799a9394fe4b8911f5cc95e06729f8b5a0d8b2beaf55a0b244c88dc7ccf3891bc4a4aa48a4c948529371125217024cd0fb8a8447e4a42855a14ea2d5153dc85acb334cd4455cb5a8a2a495893be7f4194941284a0a64244ea33c9d4ccd455d1fa0b2672b9))))
(br 97
(k 8 14 0x1571f46d2b23f5952c8fa2a95a8c13b1fa0afc2ee832f27e87951aca9647d4939d465448fd057e4e65f2913a23e992832d24496a757e47d3909d50cb52a1518f95195cfc5bc6d0f282a89432d43be44e8ab27c9d2450e5c65e28f5150546274917c85a93a712da3eab3611723e92dacd449cd045190e3a8fe2bce74ea4533192521374bd234914b5667f41728c0cccbb3b4e31ce4d5193bc7c8f91fc0ac247caf40e8250a74b6ac223f81a0b96725248ca929112f25672a4a845f93faca5f418a84e8a3c0a84bb9ce5bd8428ede28d2fc4d065ac928e8ca921decea5894a5638c831de3f672574b4383f88c974cf474dc9ca928c89e4552a77176aaa52879791f3028fca60ac1)
(br 92
(br 151
(k 7 10 0x4a47b8a927d0e51ce4b4aba4a5ca314629c49a9236718a4ea52a19cdc45763252d33949571a69ac7cbd9cb444cd4b456525f48f9a24d6e367286724e529a4b04819472a4b58d91b7286b5292ed936917ab2d8c64a5221cf72fd83578a8ac9159a8e72f68fa92e6ac9353b7aa4573a5edf4624ef5399e1db735da8f670ef2f592aca6a46cbba3a867341)
(br 81
(k 7 13 0x4d48ad24a49ee28427cd5629a751132d19f83550b57524af28666293512a2a18aca4958f79b9159a9653549f99c645e8e713e73cd473d1ea240d1f2f5a24ac27caab99df3509f576574d51d22354e71925ec951514b87a6e99ca41ef12aecad43392569baae0a72249d68d460654494992e59f89aa46c94a62a0f65ad8b558ab5d959adc7c94a333717a3b60669cb78fcae7341)
(br 67
(k 8 15 0x136813be533f2d6182bb2aee620e7e4d62b1f13f8fa4b030b5d2652929a74966b0f2a6a6a7f1b07eaea0651e2a29aa0a055d9fa372b0f655a7e8a957177498789aaae069193f45616102aecfc8f9daaece49cc56564aca3d0636bf2aeae9293262a524f916a7cd45413467e1165d9562deb71f11f3b712aecae724e45dcd61f5925292852aec41aac8b8f836923398d9412dc46d4741abc41aac30aba8da8e9b95bdc5261e4d63242d0f9285acfe468d8812535d46e574b)
(br 95
(k 7 12 0x2a6bb2929a9a95794a8f3923239515949a2b8a048ca922668acd45e9a3479ca440f63bd5d1f132af949352bb29a488d2ac9aa64b79cb04a39334fe6a26e95a872310f6ad1e323132b02daae3e8dd1e72525357c8b543ca4cccc48e7409df5794d4472a2a456722647291f9ca2a6dbd8c127492ce4e5456d211b68a335112b48d0a9ab04e526b3926a91c55222656a47d3748eaf41)
(k 8 15 0x2ac505474fda32509b9fa968fca42ad291234d8f854d71616836928ea6aa6918dce4a8869ca559ababa252a6abb695567e11a6a9ceaed5d4d31f539c8aeca6962d6ac99240b9cbdad2b733e822bc8b15d739569ba3cac558cf51d3629b5f293478d848aae5ad054d157478c8afd054d51e4a19f572d6533715752455a964dd748194949a994912339a68ab2caa4a6e8f3329aa3aa28c85b97b39326922737130447d37aba665ad46520f74550f56d032912319312b99de48ce41431f2bb2b9cdc487a8e55cb543e528cd44a8b46b223268cd450aa22dc9f60ca69679)))))
(br 96
(k 8 12 0x4d52f16151d35536da2668d3945ad4cfa4cd2b41535537021dc536368fa568d15f8da575348ce495af64fd6a4ad2f31a6d2d4ada5e91d5caa2fc5fa0a4d20b811ee4397e8298c82cfcd24153522b2f26b1f48d2b48d049984cd266311a5e992a0aeeda31264cd49aadb41c0846e249ab24993e84697b41092234060eadec9265231928e26ca9aadee20cbf09f4197e7b136729524faae0a5ecbbd9cef1dc9fa58bf4164627e54916ab56e3e51c9f9ee8728ebf2bb4b95933454a19a48aa7296db464926769f65f29)
(br 100
(k 8 14 0x9ae04a53e5254e96d29553392532d2aee525a266a94b515a491525f2d94969257574ccac94b2f08baba1d0511fac93347f02a39ca843e8b7ce62a72831672aeaa494cb495a5ee5b08f90ba4394739509c40756f38af22bf1b4aec247ca9a372bc090522a8b2a40e9dd4224a8fce4e54569230339575f2574beace45c54e526a4d67381146ae9cb618ca444fe4a2573f7291f3132b0bf28e3e8d8a395e04b79da9123e9798995d66722afbd122ed2b76f5562a5bd891897b97e97da42dd35509895bd3aa327e77d5e5b41)
(k 7 12 0xef51c439ee979c44ccc35123e3de56978f799a8497aaf411695a9334ae72264892ae99aa6a22d49d0b619e6136aaea90d220a668211a4cd365b92d9ab3c4ad9e9492f99b4d422ae50cb469ce4b0d74aba67513894d23e5d97a69ce49aad55d0899588d8fd4522f925238aa248848aae5bce551a095150471245f25b5511715459e2d5aa710d2acd045a8935ea453319))))))
(br 172
(br 97
(br 124
(k 6 9 0x7b4ad0232495a268213a9521c95a8d42206a32d12223ea12453a33ca1c7d1223e91a8ce47196b2ad7e8b8a0afe5a123812d69cd05612eab2d46573f)
(br 140
(k 5 6 0x1231526b032825ec842562a4e857c8522c93621c6d24dd2da891543d2299)
(k 8 14 0x4fd2f4dcee16eed95951256b771964928b510a191f49176891174cd5297a4fd4116f3782a241b435a5e9176925448913a8bd3562a691122f62b392564e54d8f94d3569273a5b2910fc090fa89470a147ceb0b0b52f4a58f94d94a249591252536cf0ee4daee4225252cac97a2f732a2ada8f03116244ee2ce972dd179597f1f39c22f1548af672b925a388b0cb5023344aa743b92b151c48aa06738ef50c9fcd63e4acb48ee51c7d5e919c885a2457b943b52a08d2b449b45b97251d3f50d1251d434fd2b15216819ce4fe3e57a464222a66a044a9ca66a2b212428aa469247ca1cd52f2bb0316b56e3e9ba5e95cfc8182eed2519229d4fe3e1dab7a455e38c4ec7c97c5543390e53349db48bb3f92b51cb42731555512508ed225154a851a2ce54fcaf48c8682c9)))
(br 102
(br 124
(k 6 9 0x26f2d4bc55cb5969414295f2b1a24d5494892d4e6824fc4d57551ce49aacb2da8c7ca8a5a979391032d4fe56cf27e9a92b26c832a2a92acb52fe5b0b)
(k 8 15 0x23ea8895d05513892250a64b089aa748917257c554248935454a91154956e8909b5ba545493f3dd155b9565a57281172275155588957a8423e6b2e5564554691a09152047ba3e8aa4692c916e558554e5c6a5b61548855c873a044c902a9a892516a4b5036113e4c9364e49995ae4929724ad5626d5ec950ca45a686a39478796543e9616e99968548b72a4da51a65619f95752c5de3e95cfc4ccb6824a53710a50cacadc7ca0c0c48e6a94cfcaf925409354ccb6a226a99256979c6a3a528fa9672d11431d4890ea9290acf5c852512a8aa4a182842a72b9284a9948694a51f096c2d1222cfe2bd26a9252a1528494955b95e89272b09d428672b0ca450b1215e892849192c559321))
(br 144
(br 94
(k 6 9 0x18d244a90af95a5e851255d6a215e91214ea62c52dc4bad5d131f0ea528af5490acf143464f25dcaf54a9c1c4fa409254e4479c4f250c714288c9c52315)
(br 82
(k 6 10 0xe717350a06738859d4cf10a8920e2c2d4857b885d1c69cbd39538b52564da159e14654b9c9cc0c92c7d128321655d9f5f1766791349)
(k 8 16 0xa754c7ba7e33cf74ff2ac3d1c97a7f0b23e2332ba3a9656d1f17ef7a18ef9c91f9f8a3abc48c7f4242ccf284af1231fc69d450aae47d732be5ea9a4626cef1372b2e622d23abd0e8ea49479c9239fc54a4a963bd5f9b8bf26e7f7929a92abaa59575756b0bbb9a972548e8647cbad4d239b9572be7f51206aba3e5094342922214cf1eeaf47f421168528447d22509d71a51ccf47d3f0ab2ee86adcbca1c8e2a1d4afa16f22d42856a549c4c6abac2a2a8531abe9238a94e5da46a23dc4da9c8caec29cbb6a96ed308fa9c9b6a95192afc6a9519289b42b3d0341142285365592b26cf610aa95444d9c50e4f87b94ea90f6793942869a9cad5151365f8e5a6a14d22154d34ca6afd021ab5717eaf3aca41e485a3e916848fe34ea29ae509b9ca9b554951229ae527355948a71b426d196aa72929d62ac9)))
(br 156
(k 8 13 0x1371354e89d9492f8a9dc94a2a9297197a6c5189b2a6d3c88e727d53c08c52d49db8cac4d89d3b843b149d958c54953527469ad6e2712b694a8e1deae818b74d63e5eb441ce5ec3e4a07b54d42a315b5c542b514db9a6eafd5e562565f9ecd51524e96ae78fd449a91f929aa5e86d26436a862a17f7b0bf9ada49ad5c6493276a8d3a2849972889285353b45fa656b410d50b32eee644b14b5176ad9a25fcd63e315358b850b5476cd4b50af29d924c8af5eb165618aed142c92f64a142d518a5066ac9264314af9597e44af62a91)
(k 8 15 0xa6a8f29506d2b529a94a92a0d7495a52e51194a4b5b4949505ca15f2b4debb4b16717a464ab52dceb2d1d579592b2ae72aeab2c64b2aaf299b9418fd4425691a3f5123f5d32682a48aed054b48ca094ba3cdd358cc0c4a6d25245a93b29ae8aba93297288ccdca3ca494cd6a30f23e9a9374bca8cad357c8aec7c42ccf4dcac5a923a8abaf932682a48b516aaea842d6d2aeb44729462744cb96ae20cc52656a57d46533f135c089d2ed35496d22652548935a493548d492444bf621c48548d0450e47518c84da84264d5abd465315)))))
(br 102
(br 177
(br 148
(k 8 14 0x4d913410bf44d445857e59a049286b31ab4d1c5992d4d90e81b092516634d85395084ccb53915f33a891742d3350d3738c49956b3105315324b556bfa0aa471ab6a18c0aa502584b8ac325153395090b2a4b7aab43a0b24505515f842942a8cdc9996b432ca73a9242f2f5b4d8a197f4154512b925aaba665488fa64935192d559391b5335a93947d6555d7225a50eaf8b1b566d113f52ed22176952c526ca72aae5057d48ef64bd174dd1fb4cfcaba3f393689931462a8f6918b57132a4aa2a5bdc97a47152ae8fce4fe5fc51c974dd0c4bd6c30c9f4dcdc2149755b8e660939bace9b1c6bd9ed5b52e1ec1)
(k 8 15 0x47ed2d158468ae32d125b295f4ce6a28cb555d330591cd32b0cd5f3510c1c4943b8a6a5c4c1b296126751245f3491525c91555535a4a0a4fd1b267154b5234c855d4b8ba373522a8dccc73a7e59cefaacbc3fa662feae51cb523149488fe51c959225e99c6d2326667cb5f225abf3dce32ae96ccda3412c228d224d489455424553555525a081dd6954e6a55e8299415820bf4ccd449682c95c84c94b3568838923a123e9d2248fd45f339))
(br 148
(k 8 14 0x17289282b298aa918182a8468942a512114a5996f9d6897285142688abacad12e50b89095ae5424fd2da08a909d3deaf695744296f2d6887ba2ab92a4b2b4462933b2a2b9da8a64508a127449689654d462a6a8129552294968a1b4cd592544aea5ab4b245bb44a94cd84aa8b92a64225b554d5a24d49926ac9295433912643d238a92d25a85302c524715b284f986a12a499a766a136932a44dac2a113e498d2898297d12399a1e4cea296d94be88b1525a5c56122cd455e7e2a3652a35799a1f0509f2e90ac54c905555151814e4fa36cd59221499a428aa1e934b48a98a9ad249ac7d02c1)
(k 8 17 0x16116968871b8cb4b09895859321099a258d5e491d94a184ab066b15649f349292b28710ea5aa6496a47497cd4441552215722a4892e462d2454913050bcc7d4999a9647d2f4ad239fad2276ba2f31f48ea25a65a99609352a296a65a22ca8291b4b7627127ea5ad2276ba48ea2254b596a65617c98d122752c29d5e42acea1832d5bc91e2521caa55853025be5b6513328d655e65ac0cd425691b06669fa435564d04978cfa38a1161beae32f2c3476489109d508a348b24b8ae41dcb93157927532c113abcb466a0a15c98299151aabe45e66a2743a92a89aab268339)))
(k 8 15 0x77142a0cbd4b28cbf1123b9415fca451a5a47c8fe746923e73e448fe05224b6c247d2d275155092511f48ce5152972da489d4e51514397a972d94933574a1c54819cf3926651cb682c926a4ced250443ad6ba52d71146a11465fd065a26f1b4cc2657ea5cb6a213250ad48f93350a74998a38fa4672f90914cd564bd33579154e52d27291518917c8972748752ca0cbc8a94799a72a35c871147b68fb61273412d61694b5c8fb51266979059c9415866a914cc649493f8f89fa062e6ca96d04aa9375da7f3923f29979492da48acf4123e9989db389197ce52a25b414e529a59414e42ceca8fca60ac1))))))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x200c000000000000000000000000000, 0x341e1210000000000000000000000000000) ∧
    ClosedState 0 238 (0x100010040c000000000000000000000000000, 0xe7210001000000000000000000000000) :=
  ⟨(br 135
(br 77
(br 155
(br 173
(k 8 13 0x55e5290a7305132b1ab24a69ef91f24859b4515351d1781aaeb925e4b62e4bd1764932949297290359d218292967cbf41567564679a2568d1265665b9729f09d29f56679473953df33127a768819ca7ce14536b23167b718c84f96af9978ef3944fbe476d4e521b4509cc50a06a9a247c8d92ee0a9f1ca7cad6433b0bb52a0a465da1a2a5232ed1a3052628c856ea2dc4f96f052728cbb4da0b198a331754e6625b3922f3146532f5)
(br 141
(k 8 13 0xd93d45b92e651215b93c9116e3165ea707e378ce4b83ea631d27b4d177355bbbc6784f1f26529d6e37a5e17699926b777835dac6f4bf6e77186d3aee2ecbf2cb451f2c33368e2a4f9176d197d9ca491d9ca6251df31728e3e6aa3e6a24eca11b29d91f4e292d926a61a63191b2f9b294729a6695198a8b739c88ea4c8ea948ca656a69c7cd1c31926b7a7acc90a0a305212629524260c14ca1af11c779daec9d93b3bb3c9e1dd2233c5b99f3b1dd4e8b)
(br 181
(k 8 14 0x953d51d1b29989f4cd177a8f524c779275889166b64b6b8cb69a653aaf298e92976844a9e8b16eef45c3b75ebb99e5892a9f8cd6422f317a94d26317131b2cd6324cc465a29ab6499cc5398edd47c87ac5cb2d34bccd4a2d1e32314ed1cabade4305ea499b3338e86cccd274e48e9db5794d9c9c8d94ce3a1956d152689cb5729e5305096c7575525b214296d4c8ea9379769350ca2deae53b649da6acf0fa47942edb78ed28a894e4b5a39a11b296aaf8b2aa1f44fd56af1d182699726187f3059a9dd265321)
(br 157
(k 8 14 0x1496152117e5196d5b8c54fd8cbb9215bdfc2dc9f9a85aca6435708e459de27cb71223d8d9abac49d1662253f29122aba3ac535dbc3b6b2304d36254d9e96d34e5a224b59096d34e53470a9328ed31475408c53987c952792943b9ccacca43698a9db2896a5290d4d122a4a996c7b0f6398dc9a94a774fb3c3188f2756623d3e18ab318262a7cce314d318a9f13ecf3b935232b3484207569f5ba4c23d471bdde3443799ea9a989155d6659467cc53e0b3459bc9ea4282a7c8e1bccf4bc64aee67a5f651cd4f2323591997a7cee554a14c44acd439b44399125ac8490a7d6ebb146486060965f25d162c4c518b532ca77679210f5729a290a2c46a6a68a4277243535b8771263dc0c90aaaa198b53978bb1f24c9b2689cc1eea2255b28124298ae43e98a98ca53ea7)
(br 93
(k 7 12 0x142ef15268d9c8eacc8293197a7c475263799e4159b4f854a4268ce4a2a625ca7e5e771934fa9c485024eadca78951432193850879305b227eaf27828608c1ab9dc850f24593560b6494acb2d8e8d10a14fa7aa3aa321243397ad4c54d4759a2e2cecf54d1751c8e5396f430b716e77a9a2e2ced13bd1722fc70b768aee8b9df163bcd145f3733)
(br 197
(k 8 16 0x2cd6e5655d5c53f971294f9fca70fa54ab2cf2ae3fade539295659f9b18a76c5c3e4fe678f953cbc77a2e45cef1f866972b31b36745cef1188cbd4cd4c757471575663a8b957978acc75174bf56b78c545c6c98b2f3f822e5a7a942b1242ed364c5a392f2cf47326b75385cc755951d2f67dcc53e3a19a9f59e5228ccf27d6f53c34ece2de9fa766c13c671dcb74facf77ac8b3d25554e47aa3b758b8698c33396eef45e8f332da4864e18b1d49cf5d596d2fcd32ee9f45c1ed3e471a6314b94f9dc972de661825c98a9f1f2b7538e553d732e4b6b345396ef5a389399b2947468c94cdab234d532167d4c6ce3a13ecf2ffb3ac8c53b62e13fab29cddb3ea618a7f0e64bb3c98a9e5e30cb9334b2cc68f43)
(k 8 15 0x1da3b6c2c4d645b53572abb675d48ec1476d14a498b512a24d4d120ae594d5c1254fb8e0acfd3cb394214731b2949bcaa223b6f23a82d9453de5b245d6714ab30f2529f45fa3ca1769193b50514553557b3a0a97c758a464464ee5bacce5119b7aa2f920a8ea5ed167dcc49a5a5091d6c9af5b4a755c67de5da27cd923a82b148bbb4acacecfb294d4bea3431868e9ea9389fd58b1c7437a2ec328c45a7dc624b6524379243510a193ada62ca59e27c7d50cc553d4c4a53e8b8a6c157529b0329a94a7d17bb84153f77a78a79dd0345efe11e5098b935fea65e48f252a1316df33)))))))
(br 161
(br 113
(k 8 14 0x16d668f17b2ed665f2f6cf1864646197731132c17a9215095b11eb31025997c6e262cd132c11eaab9a48522aa123c5c2cc6e2328ba5e478fe37accc5885bdb3c8f270b9729af56c24f5eadc5d3e4bc37ded5b0c326716add1c524a1c5ab717133275999c9082e913214092a25b213449a97d5b5d868dec8b6794f1a233e6b670a1d7ab71712d56c8ea7d5d3e8726a908a18b8a954c17a2d9e47505131464ba40ac48d59a5c93a3a989192a5214d5b242890c75319691d4c526a7)
(br 71
(k 7 12 0x8be5d6f51d0b24c13185d9d27438c373898c2d3324c43aee2faf047a390e7396322d338b9a621d765f167438b954e8e4945dcc62e465cf5b0ed19a5cc54bb08b6192667a382dd1c9356dce2c4c5464bb1fe4e56cbb8bacc8b95345c2c62a8b618a3a2eb12356697)
(br 92
(k 8 18 0xbb2945c559a89b2ada92afac4acc54769155459e2ce58c9d7699c744be8e99cd49a899d64bf8ece426aa9c75516c8cd395357c88b8bb689671d9c86f2dc59a942963ab115bb090a56be459d3481ae260cd4c990cf439e16a385fb57354bced10b29e6a97c545154e39e165dcf48e9493d5459091d9cdbd33d7890a068ba0490a2e8b192e52f8a69929aa044893af927c9aa8ad12a59e4ed4526759ad8aba2a53a2d2e2c52f19e5debc5dd9c1e68e679765f53d67190e564a6a3249ecd4e5908795256b2ec9917d51516c90d93a932266c2366faa2cd62a394a528e14f219ecd5457c90339c588ea52b6462897539762dd9e85a678b2429c8c5a8a2a99df42c60673d863b3121653cbfa38546428b9ca812165d94e8b2f935344a9678bea8aa994b59534c93b6b622b1716253c0c8b4b85d99458a6a8e9da9127276c556725)
(br 78
(k 7 11 0xa9cb43964f054549aa5a689b2455279cbd49cc94a28915649ad1676183352c5ea1634593c647ca328a85fbe4625452d45431b28c912e33a4e5bac4e6414f99c915a78f92ca934ec4cd6303364998a50c6ca39bd6fa59d2f0c5910b17c992731034396f4f4e68b31)
(k 8 14 0x10322c24d2d988b17adac62992e716222d924851717c8bd6cb360aec7c992a52b22fd4d4b6765364e4cced5463a5455b4cc182b133c8eb38cf53a7c4cf5e2f9674f988cf2428cb65153b5330ed4cccf23ace9f7a8a755cb739c5faa299c7499b0d2708e324b11f3bd2e873d9c8aa9d3e4569f311674f8b744bd45899268c968a33d1547535162509f2689746cace9f16e892b25095249d5953d9253db2245a325a9a04688f9589924c51d1b3278c8b12dcbf7a85abe44f5f239cbb8c92124ef939662b112d4a9027290321516c92664cd51588b16793333d5b5db468a39d451b31d16ecd22e738cf5bbd449d62649b234ca768c96a673)))))
(br 167
(br 146
(k 7 12 0xd91b264c0c94acc34e529c9512a53998a4e61c1426aa4ae5b29c8d994bb42451e3e9424d5a22c4e79485899273ca49489129d934d4d662e51315c9394c5523947740ce768887334619eca7126916cc743d8e7474c394a8a324bf30d028d8fa564baab38b1ca30e6a81d9d1e17e58aa535628bda37472ec9356d6719)
(br 140
(k 8 14 0x4b53b4a5674913a47c0cd116af911b499356292739d1e5bc76cb49359cf449a5a4798a4d5665250b1f34d11f1d5891d5142cd62769f24c66a9d16f1b4a93b4754d25b3551dd43baae6c9ce9ca6642d3d28e6a2af29127471f34d1266ccd66242cbb4cd864d56f26abb1b26093562a9c4d58a934ce3a5acbb4ce4f670ef18c47c0d0e4ec6188f5cd252d24e8e26b3118cb35bafc9aa5240893a744fa3a93987293e92d0e5b0a7472a6b2926ab99889d2e55b599152d448902e54d51f59)
(br 152
(k 8 13 0x13ab28a4ae6b2b128a72b246c9723655713349589612b4b915924d62c10c360b25ca59ca41269f408e34c9b2564bf5c89564cd4a2992609712cea92f6b3b94b3b4473cd439456d4553499497b93c144e9729693b2ceaf90e2fd6f4d8d8b10b1275cabfa4e5cb353d2fe52f914e43aae9da5a7391e5244998229d52e52a2f92a2d19497159c8710ea70f94994eb78d8bf2a44f9ce2c68739c9fd78be304f6a7135439cebb4cd7227c68a1c60a9dc71d)
(k 7 13 0x2772922a5663ad92529aa5af91f339159416523328aca52d439293b9593e4455626898329c983089646a4e67182773d92d27666ca6b67d1469693516266ca5398a927829277ca8425b4749cce455470cf5b24d6eb3058c752d415b2648c90d122cc18ea5ad9ac82ce3ad11358ea5ad9a8868c76721b2b1304a117158862b95822cda31d1664fbb6522e48f28b2709d4e5a256d6250ca458aa250cb5f33d))))
(br 173
(br 157
(k 7 14 0x17751d292b28aa5eaabd43e65a2848f90872c14ed3e6533d29a4ce8a4cd3a948909ca7c9dd033bc94a7c324f9a28f94e8ef27e527dc58a2a049d272b91f277932a4ca566252b3395036288725c43e1c81d1ce747c647c8bb3bcb755ce72ae73274b923ec223cb9276fa5244fb9439ebaa8be65331)
(br 152
(k 8 12 0x252b10c9a28f99492171e44479c7650bf5c9257194d5a55794dec40d1e2748fa29c65cce4529325b88f5f9761734d5c4992948ab249ea2b29abc5c589ea495ca292cf2bea4aec67b65f22caf985852932f5176f98b873c645fbe6531b24a82ab2526521f32917e67b389f25367538ef40d2e3e47ce5c5fcbf27ddc5cb2e4a597bba7d6e2e4c53044a962bb232bf232b78bccc829ea38cb99097d2a2e33d6924f5498b95f20d495455514740d85292e49ca75f32f)
(k 8 13 0x1f23e6c73d0e545653251f23664a54ca99c7471537cd365a2ef53534549a25993a5c9c7479c9254f4a8d5459aaa38eee5945fc14f9182edc5d265e1f4a98cf6729c9745e66f527a324e54164a11797a669d09d54e5e54e66811214e4bba3b8dea0e794a73471ea3b51592a332f24a8cccd735911994a729e94d92929464f51ca68c968e14d7acb45bd579eca5258b953594f924a3392f77233171175de9296ade6745)))
(br 95
(k 8 14 0x5253351c46676b5d5caba8e4ccbba8f3ba4e2c4093a8da5262cc3476da2049dca4a9c6e92929f49c8f99ea4a2af3b3593910349494fb552c65de764a58ba393babcc42dc979d929a9acc61d0e3bc97bb94d314bc98b4918b3d55453cc4b7acd6e2ccf51eb5522f3d496a6129bc98a9eaaa1672998ceeae2ee97119a4ad6a9c5c4f525a4a3298ade677f2429c91523659bbe922729d2e51b28e8ba3e7a51d2f92859d14b92f659cec9da8f2f28b5798dcc56531a49264d5394c5ea10b4910b29e629ec0c46d0e53a4cb9ac64f636f5978928c3242859ed250312f5397621ca7a3bd6a62c73146517ab86199a98892ae53134d2430c8d22e998ca7229662f524c3383f30d2e293198bc0e6767)
(br 89
(br 119
(k 6 9 0x92d4d634ecaba3626357b1aa71726292a524b563c583db17472f76393896dcd8b49e766713b359265ed532daabcee8eb70b7ced535b91a97)
(br 179
(k 7 12 0x5653114592a2f8b28a37aec98c0c9293d4c4a49b325c5d8c40ca3c594539d762b298ae498a74b7c0ef6495190d17199ea3e2d7bb1cbc5cd637392e8bd5c33f1627cc78dd76b1c9caa897a2f8b9e94728a4564ebb92d4c48af69ca7a5b59ab193d5968a09971919a38d64999d170b129437a65c65d97b58d267725e5e24b472eea71b)
(k 8 14 0x90a2ab91b276a2a810fe499768f46cacaa24bdf24564223e73550f922b394e83599e5dc75154857225b472ed1e4be373d13922a9cdf53a475155c98b2ee8a4be37312768d85664e8bae4469da9d12e25ef62ea051b2f8b951493a751b3b85367a90ab34747c64b192745ea63b5051737b2ec25ce713ef65da3e8e25ca99de5f250e53ba6a8ba5e31717ab84991e4149e6724a970d94b4be47e2cbba398b22f2f0d91ca76cb4becb92d4a51e4a44bc96f7471194a68e53492d1d35bdc9ec63354522e3bcbe3655423e8e8bcf4a3a2e4bc96a6e3)))
(br 113
(k 8 15 0x4cc93a8461a3cc59214e6ce47bd490a7225e3066b2118290ce5eb5511d689b23244ce3a82b66b2346a23467254e5255ca3d4e433d28e1a4d9214bebf9573b8c355d4713f33266b1c9ece49c99c76f22ae77157d78ef790ee49d65428c37a9b249eaf67238c3474a3a66b1c9cfa49d8a1774709f589473347c64a3a664cc2450a96d1f161465dd1c61a2e5ce8f530a3a393f33478c9364fa22e914558a36461877365727b23aa7456ab25119b18519355ddcd1b0a7b9a375f22e68d8e5e29c6794653e2cbb42c464f5c5af76307a92767486336ba3862a7d4718ba3a5e27e2f6324e9796727e2f73ab8a751c96b947aa5a509764fc5c475b250a5ad11ea8a8a982d266731)
(br 83
(k 8 14 0xee42a06d11765cb64a993e58b0458ab290894ced1b9e9454a51ba4a4a4ed2751d25c593349d471833baa9ac5d93a8da521cc814a51ba4aaa929f413f6b58e6627e4e304b92fedbadc94d5e764a4c9e8c2dc87c98f78ba3cc44148dc865e49e722ee6a4d5159992724e7d7791d49c97a663066a30672f5aa94526697bd499c744cd724ea8a214d994c9e324bc7accd271734514a9a992732a7291eb1b176609213e4734a51b23d54858bb97a8e192b9276668d9ac93b167a0d1978bb99bd47a94b450a2b465e33cc599c745c8813b9ea428b92c753275b32792885d14b927433d0a6cca4bd84ea8b73c58d13e4a2cd6c72f0bb12681a293a2a57294d1ca29724e893366533346e6367)
(k 8 16 0x1451cc9d4a51b28abcaea9093b51eb38b09799a4ea3d9c398b12ed024cd3b49d3a8da527d24e59e8e8f13b409154857294a3624eb91cc9da04aba8f2946f164cd27b38a5182bb1cca2a04a98cd9992751e77291a65dc6cfa1a2b12d4b934c17e8e9390e8bb0ca31273ba2ebb47894c54b9082d6652c30b790a533b1724ee532750d24399295c93a99ac68dace49d17132afd1c99aa7af266859768dd9d1f3d1864b96ea9850b0ccd5168e5155393c94a8a4249e7211e39d4c7cd14a394549e66346a69dca44cd3b94a6a9cae45b9771ba489d46c4a6768d9ac93a8e85a768d9768f9e8d13664b5509d618d319c9f23d6717c7b8b92e2c6975b8bb4cd63939654e49cd84b5acec5d15292f62ea72b9a38bb21c970bbd7adab751e7628e51d72a2dad6309794ceeaf31)))))))))
(br 102
(br 141
(k 8 14 0x56d4f47d370f61ec835286b1ec1dd0e834c8f9294b549afc1de3e9b91f4dd2ecf17e4d4bf8f92e2551e3e506c317e1ce3e0d65f9cd2e29ead9bb56c762249535bbcbf4991f4dc22490a0b5b529374c9314e53a7329ead97e2c5213063e45e6e933b832adaef18298c7c77d3d06b716317d4f498934b8934789314aef276a93148d05f0ef4f4992a16d1e4be642f8b74de9e25e7661ebcca4dc3599c8f20c4e91e0ac6b499dc9e4dd1f3d4bba7661c842863e9bc16da12661c5c59e6b4726b370cf9a89d469dcf62729abe50513b49963211314f5271d11d9ca6290c9522b3)
(br 157
(k 8 12 0x39adc999860ec6b398b926eb13da7c4f8b13da5c0cbaf5b5575b93714caba6e6b4fa4c245864b92625c67a4c31a8cd71f15bab92e498935b9292747325c94a4ca993a94939a2a8e3e0f61ecd667a7c39a5cada3ea325230642939b9dc398733b8734b8f642cc510b1acee9d5192930494a6ec949afc24d7e284b11ac7b6194353c3d8d62c527374f91f13f3716c939ac4b51a3c6894aa2849996521e494b048acb5021dc975c89345433e1d2d47837d6ccf28c58a3c4a56e931d8a52dc47d1c1dd621dd4b1f33c408b59b91e932593728a9ba049caaa68a74909f28a8d15563ab90655b60a525f28ea2b29358a788f471dc77c9c49d6267cdcf6b3)
(br 165
(k 8 14 0x16264cc4aca6a64d242c542499594a6932129ea48b1a9f299e9632766e394a2dd494d8c4d5b212c7baba7662f926a9ca92a189d50c59e92abb8ca3a52b313e8f98871d6471aa63251f75253632629d9286cdd4c124292a4e6b146499654e5664b2aea4a66a399e7b9bc1430cf20b7589b3314e6ea608cf0ef50c8dcf97d630831dd6651c9c8730cd6564589832120a9ad244154d32aae48cc44ece4964dd4f1475892667accbf3dbd42ccbf292e32ea72ac68f9e9751b3492c7292eb39928e327a99ae4a4aaf299895707bb19ca60d2427c8f25d661aec64d6ead9182526c6a7a4e6f1d)
(br 173
(k 8 14 0x24c8311e278f5329224b6daabacc4189723c554b54612f534dc8f5992c2fc8f499432fce3418e304723e46a3bbd46871495b98a5247accd5d1f3752a8b724cbf23da62fc41adcc5968b0be505454f51a67796f593c9cc51d37514a4cc539828468b194992e51a705928932fc9f0935b93ea3acdf225258bbc5ba8eb38ad3c47d374990616d03598bf3bc8316267acc48d1f4dd4699ddc9611f3b9deb733c2dc8f9b8c577a7c2de3e4166f772469488fbe4f5a6e7ce6172ef4dc8f1464dc8f4992c32692948ef47cbf7c9cec627c8f2fc5bc7c47d6e5fa4c48d475f91ed313e83439ac24298c7e8a173314968e4c68617ef99e93d1f331a7c2c77a6e3d50559847accbf10b5f99f8b258f92350b26e46a1623b18ef23cbf398304b99192e51bbcbf438d1524b348c5f96725162f513e5f94757d66f90a32fdde59c569e7b)
(k 8 14 0x5154d51c7ad5499aae4a68f4913351e62e3147a493351e62bf09d618ef4c545274b941893a7cc3479871ccb3a1cc333dc63157f43146478a35c9314e53a14677acf570cab69deb3d1e531f0972dd464988f25ece12c3989777129477476303fac49951c9cee2de2e4742dcee479ccc349d3f3727aabaa628e8e51d3d28f31718a359c4b69a3e67a1cb21a2d5c9093d5156e28d2f530b97cd1e3e1259a9253be8a9eca4f90b94f9468f843a7dc731a789ac551d13e5b9872123e41be45b986514b94189f71cc6864bd2d4f44553aa29733123e49a5b29286a9c857f0b13e14252b0c9f779631c61fccf1b92323c9c3be8e2752938e4e671dd664548924d7e12624d1e71a7c4190347b0c253473385898298d1e4e3baccbfa789f4f5313bc2e4e34f9474f2fe167b)))))
(br 82
(br 144
(br 142
(k 7 12 0x17e4eddf490bba893b26b0b2eddf432aa59d4e1a28f13b77ae56623cabd54abd9d7e2c4d905ea9ccf45a7685976b9a1cf4236a733c93589761734385834d4e5dae67b3114e67859a86b12a5da59c8f5549dace52172b3296a9a3ca9d567b37)
(br 164
(k 7 12 0x61d5b254adbbc27e86779525bcdd3125226e892153954847d45296493911f5fa44a958d145fa364de523652947b0c9b8d9b798b5dd3ba3ab65e85cd1d5bacbd461a769393b5144091ec358843887a2a7693a044ed7a8f549270739ba5247ced42ed044ac6525648f91fada86b1324a1398449865fac493b24a1479292c494a2572e5)
(br 65
(k 6 10 0x14e6cc6c7b22c47eb2b91b250d2547eb2c317247d53451523aa3e679262367321d4e6ccc439696284a92e51629cf727)
(br 175
(k 6 10 0x9eab7311673bd470969dd6e6251d5b3b64a23c5dae67ab326224697d6ce62b73d9d898a7b6793a9c317454c4988d52e67b3b53845ced6642c9da2d1f43)
(br 186
(k 8 13 0x2243aaa244be44de76d9102689926c9949e8fe4993d489514094268992d52b247c2b50b3d7c83da9c8972ae49c90a324d1285226c92d2769cc7c6aa72429226ccc4a28d92448547891285aa215733d7c8f9224b94e4acb643da72b52a29ead29c912917a84e6c244ac46a91ea1768a113158942812622c8d2449928f0752154e21512b972854768b75645bcc545177275986ca0473354b977897bd45c9aa9bcc45a9234527a9b8fa4f5424de633b1427a97a9dc9d4e6345dd44894f498a764c68ab113d98b24d12e57e2b)
(k 8 13 0x29cbf2cd454c4449279ba7b29276938b33d5318da523268a6515a2255229c95225b281056a4a9cd65357a8a7225cab90fe49927538cf2ec9329dea76b5424e771fc3b90e431aa2a491329026325aa35d8a8a5a6334c5fb0ca38587f34cc328c3bacc9630c5f0bf1f26e4f9467717b225398fafc8da5a769b23facc8591a93a9cf614e59ca453966810bd538ee34566651cab9458bb12e5197628cbe3bbbc25ab298a8a2a2bb19e8b1ee4eb31725991b22c27e4e794b5761fd273bce64b5036988d3bc6ac9cf6a726e42ca3a9cbb989454c53b9eafc578b))))))
(br 148
(k 8 15 0x9d82255b494cd626493b514a2b250a9c93a24e4de76b36c817485a49064cc7c9bc9c3d96229f45a48bfabcc4216926293253dde53cd198949314999bced530513b54a5aa492717f3b12ec38f85cd3d2720aa5a5f3b9b81e4b1ae9b29d15d5faa4524a35f986e52cb4598815e2c3666250a0c28506214a3598b9ada6458943499ebe41063d162409552d3f8250e3439552d4588b4b52e2043d2929895447df3394b4f228ab93e50a3449923e9891e71966b10a7aba76b97285dc7c5bcdd6a0bb8f8bb9b9dcbf23c9b8931edde2e57e34d1e2311e5f94c8fa0c5d8bb24d254c6968da76b354c742cd176c93b2776124a9ba9351276a4a3e4166e92a0552ed)
(br 156
(k 8 16 0x2a4b516a9d2b24be6ad90a9ac95d25e9d9aae4538a4afd769982ed665f94f1b35454d1499a76622769ac6c5448948952d510699a763e09722d1ed908b34e8a91296459769d9e8b5a2d1b262a2d6d4b9bbe48f88dad4a96885d96f755451b26f2f11e876c854b444952223d53311c627cc347b656225ca491b1eaea792d42fe3ea95cc742f517274a99292d495b2ed0bea5f53598915e94f4ee929a84793b3d4ddf220651692b19883caf5034d447aa59305)
(br 152
(k 8 17 0x9ac6d3705da4c97a6b1b4dea29111b5892646d4ee525e126839a92f2c55f0b99e8bf8fa648fa0d33ae9b24cdca9d049a8cb14bcbfae951574d9aa8d99aaa45f89d2a5aa276add666f2d1224993d4cd3a4bd3d5389d2a49158849a5aa4afd774525a488bf2dcbb4e89d688a4cdd1b2b23ccb491082afa669d588bb3440ad494cd7eb1548cf2dca4a6a4f6369baec50cfe5bb0db2f50b121d2f6c8aea5a4eac553250b1718f92c66e324b158537728b1324e54e8d12c49d13ea79cb37548bb274539c6d112254a7a48d3ac9116324f94893a54ac68b0516226e8dac45894eb9728b2a669ea9c3b8bb5392e43b8c8f0efba90ab925e58cddb236438cf26cac65a23c5fc6c2ee67373548fa1699ae5531d)
(br 100
(k 5 8 0x13728650cf49ea6ea1cd49da4e274c349e7a1a35111e47d2223d0a2c55349a2c1525)
(br 124
(k 8 12 0x4dc8f1769d09d4bd279e92f9bd145d9436c859ddf4f50e664ce6e277532e5378f848d44162c347b649d977459ec74a3a66564efa78efa48bb3be862862fd0228cbf47d4d1b274a1a66d58f853afc6cad69dab7591626ccbe6e13ad12165d8aa91e893089d68d444793ab12867b2d28e99976167a88d9acd3cb29b349778a12ce5189d9868ea457f5111e8d9734909da99725449d6ad663e29c61b666e2cc8f394d912268a767b35)
(k 8 13 0xb7428e34c927ac89954d14549592a5eb352b32d26a5aab251d2f4495282c9422c975cab24c8aca256a11f5fa24994892547d531d08d889489514f45ba250a2149954d160a11ea1bd64a58438c93892648f8b59ed142e446e4a895a88948953514b63b4914d28e97d95ea768bd34476c967a53c9bcecb3a964ce7a97bd66a968b8cd4999eaa1d2d054bc8192568ac477a6a38c8f489715889daee91dbd4368cf63a11e59e9a9a88f76c952d0d15996e5d96353d8648c58cf6770525e9e8bb5392f5eaae10f4b4152f409054f52f6891b6947191e5511e40a15224bc2a96b251734d25aad58c76920f22dd2c53a2c7b2ec4793aed2a2d293b3516b45a765d9db2d172478874bda25c5514bc8740859b8c8123d2211e23cea3eb45492a4a689ba5f7592a05631d24e4de3a50d272de7a4ed2548d279ac16b2d9)))))))
(br 72
(br 152
(br 138
(k 7 11 0x25e2b6b2d9324a123a4cb045093919c8b58822e42a72849f60b5445d921ab35608ef355629d17a264bdac96b8e858d64c91b3352c651ea245af6fa564a4c75c624e38c84ef45c29a5e60cd5aab908ea0a81354b8a6a99609b2364c333c81354992071d5c89ca9f472046546959606739b35913a9358d84648b5cd57258c324ab512168ba2c9d5889aa16a1a66bb286b1a168b17673d6c90dad8345)
(br 142
(k 8 15 0xa92428bac4c10b19c932548c10aaba9cb5118272ccd022a42aaea72ac51f6106b36435ac42158a6ca9ccf2ea42aeea22a34352c549b260d3e164ec306d6b1ad29cd3cacaeb578f8d5214e53167a59d03365392a4e530666b9097267675f899a5f675393d11f655996721c6a93249a9e9f1b1664f946126b327c25ac6399dece484992b4a327d0e15a59d0d338b9331a34b4b8933654ee31b25254d5663e2b33955c6cdd4acda6ca5354f52e6737)
(br 122
(k 8 13 0xf91ec539a2549ce8726ecf1aa829514f66a9f24c3bca295290a328f5d91f20d2671af42b49d5d8931de81a6a99538a74fb042059e2ecbd4984966a9d4f8c133cbd4caccb4a725e8ad274c149849c7c54a32a72969da369d4cafc45a863fa3228a8dacc3da7645a7c3e91ea35e88f17454c8c26e79a8937355164ed1c935d93d2b7655348146c9d30273d1490a2ea4aec45a9c9f608792ec51cff510ff4325ea3c641ed1e5daa57eb1)
(br 130
(k 8 14 0x23e53a9e5fd449c8b1a8982ef0bf3bd67a8982d109cafcad58851942c9a8c84344c1b288b5ad5b2e65697ebba88650ee32d3c85ad65d91ebf2924cab56252d5b2ee7b451ca0feada5ea2d4692167510b3a8aa459d15a208754943511d6420551e48b9c83d56d2fa8a8b493944f9dea8a8622d532158b8c779ca8193b24d03539422fd46125589e453946c9b4ab2255219c8d14d53361139304ea14f4b4ec97d6c399492a53e9caeea252571306ca13f4349c19ea272916a9588a4ac5393058b3715a5d9662ed7e28cbf64849be4a2a73033956240c4ccd5829d)
(br 144
(k 6 9 0x75151a2af49eaa2c912a2bf4da2ac415b516a8b93569a47d4717e24cc356d466a2b4b99e9732a2bf4f68af929a8f9262cd9e27cc93e54e2b7592c34d2b6a8d1449cf562e5)
(k 8 15 0x53552c527424d826c9d41732f2553e5155a548a951af49799e5f93545cb94e8c49a449c2ce74bd4e5c453c0c2768b3551b244298a3167a2f68a47c5197f452a4c19aa641274d40c9cc5d8a4a8a6c0cef147a699317a2ac4154d322e723bd5b21d4b4f456a46bf17f2fa886ccd45d91f5f85da4ea29cb553a535351aa9ad74e55c89c9324294b6a8bfafeca72d74a7967539662a5515fd346caa3358d8564bfb28acab5cb5d25ea4a674d2a26ccd66e29cb328cb114e49d462eca72752a2657353d636711b22d764e9634b4bc47847ac6a2a3859946935dafc478932f5773da2be45e8a36487523650eb7712f6a58a934e374d11651e96add656325))))))
(br 97
(br 144
(k 7 15 0x8f3bd1f15a58942e3296b34dc5f8929c6a116b2ed4b71af4e7a196138e321db4b142bb5ae6e4e49ba86a9aed0b2736b8f872a2ab132505a4d6422b73479665ad7e4288f2168b46cbb8fa0617b5941481946c9a49cf452922167a2166f1d1161da58cdca98ad45c7d1e47d66166b15f8a110347ac5df3b)
(k 8 15 0x11651a0b2511e5fc545189f25e3a7691b605615c66a2751a23c47d245f91f4dd1f03125a39459dbbc23ce7a8a2a23ce7a2acc4ea8b175894540d1727447a8d9238c4392f1f20c4b8feb3608bf28d2f13d45545a38bab114540c744e89bc0d1f5a92f8a87f428813ad64c913ab08bfa289d33e6e8dcd5331911e4e88f4f90345c8dcd56640c8ca3ab324a8ecd6a226ab34149e963151624cc76921673524b0527a8fc544c9631dacb6459a5e8d90339d1f3044c962d98e8b55155d292b314d4797f03276ef45c3068aa7cd6323b4c91da8eb643bcb3a3a2e9ac664a2ae73d3c8baa62a74fbda2c47aec8ca9e8fdad3b8ace45da4ea2933274a8cdd1b0bfa8d16324dc5a8acad4d9c09424ed635654fa8c7d1926f1b9a8b52a68dd445dd14d98e9494dc93a3b3d26e4ed3a8dc7e72f9))
(br 147
(br 89
(k 8 15 0x11928e4dcba40939484f9a988fa1a467928eac858d251f4dc8ed66a627c8fa1a47510fe3b8b92053ec12329d07f608816789d2049f1fc8f1dc545b35348d767b23a4d5598289aa7a8ed448ed25a253d3d4ddf219e58d46420992c5c6a3aa3598cd2c46539315621dc8c9ec3fa32689f28f2e490a32815e9471ad1f4c8e71ce5f29c5c93a4099c7f67a2c53a8e5667a51d598c919778a71de9f23e8627468d14acd4e3e5dccf26a40a7e6f3b)
(br 81
(k 7 12 0x1394644e67a3469ea72a61dc634cca292b535d844c86164d5334e6d618ca29aa4e9dc4ea2c68a43539dc7c45847902552a6792757648696ef2329c95352e42e32422ed6b2433bc39053e68a5654d4ee322f4c53252b37)
(br 79
(k 8 13 0x182484b11e5721ad024eaeca9a76732663f8d67b2929d9428b176629219289aaed33a493b8c868c946ccf519a788b0d9be8f28a86b1cece2c4d93b515c3aec3588cd64813b5760b0d62f6cba9f3d5dc8e868f1762ed3b42ce63d44f646a145a9c1ac0b243775d9534ece65dd164ccf60f2a4a424d59b2435352d3b05aeebb1767b3b88b1ac366fa1b51d3ca9252521e5921bb8f6bb11d415763dccd1e3b4cf64d4f37)
(k 8 12 0x5093a7717a274a1378ee8b12156942549fc4e952871624587d0fa771fca12a49d3dbbc5a9424e8de2a4a1274ee2c44739c6f19277458ad2d49d2a50e10239d4c3bb54e33fc7c2c4be378449bcee1b2ad116a90d246a843bac4fe4645a95250c84f73724247df20dead2a438e42a15e8a123e9d648485153b9e43e5213b87b77d447ca326a9928b275628f23e9b883a5877a6e47d373beb2449ce763e441c7d25859213e4438e63b8874bf5e484d10f2f92fa46c92468d5d8cf19e58bd46498a6086498321589a458abe3b523439dc6791a3e47943a8516a7))))
(br 142
(br 144
(k 6 10 0x151123a8bbce317a9c912608895a539588cb91e395c4b15c9f33d2a2117c5d0dc64edde24e7b490e66793b2c4c17693534e7b37)
(br 124
(k 6 10 0x10e8baecd32fca7c6c77a7b4523ea788f9ed4c4bd6267a665d4854d4e55167a3946722e3eb92ca4e63e9ea662f5b337)
(br 108
(k 7 12 0x13eb2cde9652e5f351c647cf481d3417a55ba8874145cac5162e58254d4f8dce49a937829674156222d3b182bb14e67c6e7a11a8b46cc10da60e94a989f9ea1655216962cca738e5f49062a9e365caa6718e33045891ea99c625d28a7a9ca9a044f94ee31534fa3caa3bc9ed4c9ecd6ea524ef2375342d44454752157227aef45d497191f525434f45994f4fa989a9e4c11768b5ac9ad2e6f59)
(k 8 14 0x2cc62ae423da64588117e8f2e5caa9132baad440ac25c8c3aea459a7812965197f614c8d35ac5fa3c69aed6345047afe7640e663bd499ea5e08f5fcec5f9ca77cccabaeb3d4bed2564a2afb493bf7aa6d4427d7231497d449ba8ab14094971b04514e323d622f447afcd34c85a93bc3aea792ae1348f4b9ce2ccbd3c93b1eccf511326a99e5ea2c51b4ca49ce5ec6d724dc9bc6ce31664fae583391665a9822b3654f68a23499112c105da2d1b6789971d169227ad5234b5af48dae237a6a91ee4679c78919e8f9c6991122ee7a2f6cb599c8e30df7d27699dac28e3e23d67351c6810e7b18e743873d0ce6354e3a7d644bd02b59394cd3d4beb3772e251732237121bd1247d5217ebda494326b4f4f6b3a11ce39d4eabc8ea2d1))))
(br 92
(k 8 14 0xd9524a7ce4919378da5ef925e1632fa4a722cd374e69a1cc8fa1d639a8bd3b4599465fcd54d23e4798aa184693f3550d673d9d9331627caf458a165f68e8bb245198b352734da289ececaea8a2fd439ed1ca597e27e7a27d4735135c89822bb35b8ac34da7833cf67c93d4f9633713a58aba769439eccc3a93d4296b2f11f4e9da9ecd6b31926a6ca9229f359c9497282a8eb592b24d69f39768bd2c4a6d143b4c9a3881345715866aa6d3c45a06a49cf598cc94a89239e9f210ecf9a8e32257a4648d588815c4bd2c45d99f3516319162e527af9a293d27aa742c9bb3c3e5aa5e9931f2327a9cab19d8750eaa2ac49ba3ef91c658b96b32119251d3b4bd7a514a2e45613066a1324697b35326925242f66b596c8779668b9b4ada7645af54929f359c8c14ecbd28ac923ea2cd49a9925e91958d664315)
(k 8 14 0x344cf5988dd75455dcd492a6a4f5357c93d167356cd449a92517667cd5a226abb305b3490bf99a4a177378b85eafd4b5145897b499d87c9cf5117b49978a4cdd3b163aecbe9a2ec27532bf1024cb066b1914e9189eaecb32d44eafe3e9785a97a998c91f4bd234945f9673568868acdb214f4ecd583392722c67a54e6e97847a84a4ac45694e23d424645758e7cbe2cca925ca333cd517e5997a8d26e9eabe4f537a9a4697ac49ca7a54e6e97ddc9627c1ad4e8f91ebb2fcb527a97ac50e16ad108d24d765aa843f91ab1398b52a244ab44fb0447ccf5ea6ad1137a8ab6539da5f4ad24e3ea92362ee6e2d51ea11458c8bb27aa4afdde2f51a54ac67721))))))
(br 67
(br 147
(br 113
(k 6 9 0x1428b14258c2d4b33c568f546552345354eaec4181b8fec13da1614264b0446ae43b942b14587ac85350a925692c923576a707754d76858a92a32127696a3)
(br 83
(k 8 15 0x689f254cec2e4c512c6b9d89d54e167320c18c77bd8b9324c1a99ec486a61dc63243536a9574ed5364aec10a50ca5452e88e152b927672344c539a2c418649ce76a58bdc8c5898a64cec4f47639d8cb98764c7174b45894d2c94ced532e49d951a5b24f6ef0b9d653d9a93d7c8f94c6163d485172a125aa49ea2c48ab25427718a609621a4a164c7c3249d514d5b98a75745877b04549dec93d8325de7b2ec508a13b8e5aba2e974f262418e658cf6494ac9db3d20a7ccc61647c853d48d153218f69f15736549b9b25763242e9da40b16a9dcc54942648ec98935b9ac60ec73859ad1626a76b04c92d6174d6354b9314c91db16a9a2c64aecb9a8c5087b6ca0e97670778d6259ce76a5842a3f211da64d243193ef95d87791f909a27c9a45c952689f2852851743)
(k 7 12 0xcad13046313a314e6770a12e5165aecec313a254a9274d62ae3daa4409aa95274eebb232459f2232d1117210f296916a93ba8c45af61436d1ec1ecd7ab0f7479d8a154e961ec455163d8ffab1163de0d3e62c7b52d46ef0f685a964f9435b946830d653e163d86b42d3e292a9232d123252662f9149b3aa68b84090d234fd0c5492b1f5d854aed0b3bc1dd7685c7d468f)))
(br 97
(br 71
(k 6 10 0x853648ba848fa8e10b6d29ea1c544f8585fa9f6d8d8ec40d0ba389f9d885a59ac4f8959084fd3d437ca2ebb1314e9474d4c94c9427b)
(k 8 14 0x2d4a112a40c845469e53e365dd479da16e51473190bb3943a983b50d16f92eeaba8e0ed163dc0c8590ba3856a64a1458a1a8e993196b27b0b21747b39ac143674f894a649f2b4b17288ca54ad1675ca7ca19089d2ec2568e256b240ac4a4a62ad2862ee3262428f94c69250931a1921233312daf9a38b3dacb3a42264a185d1cd64c4b71431759cb5a16bd892d9539bb96b42c87471924088e51ce31dd3d1642cb6c7c32899286dab7159b69a7479d8a4ca5312165b4d7671431724a6656db38989af1747a589da96992c44aa84a33dbbc324f94a91b42c7b4b88d8ec4e5625c9f26b4e8358f6ef45c35c0c4ebe532bf0efa1a8e3052d0e71f29ed91dea7a62a18590b1ae9647d4f8d8f683))
(br 92
(br 71
(k 6 10 0x2068306b9da36859cc549ec398f6bf0d5548b17ca2ebb2161a30b4183c93ad9354f60a4d9d17a19e49d5da7c728712a4c5d99de2b641b44c5859a6a3)
(br 95
(k 5 9 0x791cc5ba148d2a4398f6970f95d91f5acbb1a298ced1b399069d08516da61dd0625c852d4f699)
(br 65
(k 6 10 0x9d25c50a8c51c50cc61640cd60fa98c648d3d8e53e636a707740c73858f98d9464b96f1f0798581b582204ed3c93b0b1521db0b2a4f25b4f8cf4b96f43)
(br 143
(k 7 13 0x11c4293a3cc2c8d0f2ef25246e7298ab290aa413b3b1ed1b8ca16629cc464c55891a64a2c459c6971432864b539a7286a3aaf3916323358ac953573b8a7aa7a72435739adc7c95a4e91d3e436a932123a7cd6552bb10b465624c96e1e5aa1c4b7648ef2a58aa3)
(br 113
(k 6 10 0x216472a491a345483e46c8653d23459ec7313a23552bb25c4d4c54644c66b156c931365493b8bb2a6a7a468b1edea1ed429f12f216927a942a3)
(k 8 14 0x654544342c732164567239a5c76a164d52353e2a3286898b0b3988bd6d0b1acf69f216a3a8c54d768589a9da64cbe3626b25514f50a98ea3331a59195149c8a192bd42ea7331a391915352d4794a6a51e734916352cd6a3ace51eaa62cf45ba46a5a8f31778f518b190c59d9673168aaccf44f539ac947a2c949eabaa29ca3949d2a5f251e2b31ad89cc74f9454f513b4d460ab7393e93562c643b4f9454b2628f950cf41433954a07251cab98e5ad8a64f472e2c519763ddcc538e8e5928e54d62a2a5f331a786b0d5429426c88e9f3314969e1b250cd4ed4f8a49a458b64a19c8d9215153b4f991a2c2746b12e761f33110b19495161e49d859cca49ce6c8d542aee86a7))))))
(br 142
(k 8 16 0x24a7d24b55314394d13e6524d5aa8dcc46096a22d8a5d8a9aee5e1ca909a32926ad5a59351f2bb2d49ab1637671024ed4f54d6e4ed6a4c4a93658aef13d4968a59d25a98d16a8b7779453546299e5396f0b52d0743060b94d1a787caa4e52d6bdaced1ab8c142c68cec5c56768a6abba282a2b3aaea71dda2732b2589328116e2eeeeb38d1abca6a61a2a7276a31524a8a99aaedab1f089235a27c8631ec73588f922a85873a29216a9173be5245e36b14991b1cca7236b54a88d2c4f95687cad4ad10b46d26b14b8b12051b5491b2968da0c409aa948f98da4c94a367b4cafc24d824f95a51829e5ad10c159e872118aa8b942ee871758b8c1ecb128c9f13e51b54d35a84990ab52a57e26252e32a92c453b658a276a1aa78729e71a3f772a2a997526b51a587c952791a351a1a3767079a1c5d768f)
(k 8 15 0x27a828d123335485aa12fada366b26a8c9ec3ea0d3234ca946526a714e41a7c539515194367825662a91fd1927d82b1123498f62747f398d13e43fac446cd6498f641a654e304f92655a1ec8d2626990646c8f3da6552bf2329c8c133c9f768c11cca32327b588a1a3e47c6532b51a2b58b111753398830e6bf34e363e4a1a8a8dac49da3645d4d024c44d162635553ab716722cd6254651cd1b274ee2747ca4c8d5f88bac48d27dc627d2136427d396a93115e6aa4aa490a62f907f235356a93ed15388ca627c9b2689b453d437c9a250e2e571525889f68d251ebb)))))
(br 97
(br 65
(k 8 15 0x950b755f5e67a7c8f9b29d28e3396e988c1949f26ca644f9de76a0a7ca8416d33a197e4cc9d318e34fa5c3189d285de4f97b12e5693a633bc4ba7e176b0f94868e2de9e25c3fc5ca78d5acd1e861f33d2550528e8fc86a6262acd1d2753c9393519f59abb1e8b84e97ccf25e8f430a3cf525a19c6a7d4ef62dce749c50a543e55a47d3149d43210c150c16d61438b8adab82e55a4e97e8e570a12f91c671324aadca19478fa5e168b2b298aae978e33be4e49d5f39e9e3bc4ed3cbf998ef53ea67b145a39478f91f5997e1f34712ab7a7c6c4f93a10b194c894a62852f4719da94d2582286cf25289275f249d3159ce316725d724793b4353db22430527298bd4a7be5434b)
(br 95
(k 7 10 0x4a93a7f1ec4a93a8f22a3d91b22e7b8c87b22b0b98a529713a4a8f62b51e45cb74b9034d49dc8546c915340d174b94713b1747ae48d8f68fa16286b142d1e47d0b4a90b23ca32551225c7f28c96a3f75262409b53af91478591d3e6968d9371f34745d1e3e47f1ad4642d1b4b85745c6725cf699)
(br 71
(br 80
(k 7 12 0x93927b68e31a6b3214a49aa7235446aa625e76ed2a27784ad1da7590d94f4daafcd64236662f51359b88942d3549e3e0e44adb4bd34e86296792c496a569ef90a1d653b49d31908bd9cc14a19de2ec8b60ca3238ce1c721939ce09545a17438b92f15)
(br 88
(k 8 14 0x818d74b2ed0b46ca38f539ef65d88b1acbba586985a3639ca1c5f5e4f143a3af65d94f50e9685a3612a6ca5abb46c96c2c4092a6b1c822b941fcd6952cc47831461fc8ca5ca390a5a13d4b947214c5ca4644acf5b22865dd2d0b17685ced1b5aaf4599c6a184b8d9175d9272869728717858e53bd0328e64c5cd66517a8ba4e2d68b2ed3b8f93b5989da165dd1d27a78bd18b4f51685976272cca3c9ca3a5c64a165dc5e87150579b8e593a2e073171f52d117bda969dd653211d37103171b234c9d2a4648cc7c90b8d2e7b)
(k 8 13 0x4c494a6247c8bd0d3790ab4a58714c67a226429f25c238579b8bd2164e7392ea30ad93a2e858ad3f8711a63dcc53a1aca35c87f22ebb408ad24240a7c4e9de8fa8d12f9096a047123696c84458f6b34a882acc514c53a2872726a52c9540c5c287735d86ba59169dcdd3ed9117989724c48fa5b215693753d46c90f28292a3e519584e21e5051ce611193ca0a71a88ac9e4954087ca32b32e481a2a96ab66299)))
(br 89
(k 8 16 0x4c88f472e6a3947a7b9ca79471fee6a9c9cb1aa62cb635cc3fd4e6e54c8be443caab650f2aace68618a77acf9128b654e4d39254a722b2d8c9e8c0cc559c8a72b2d0c9bd4e8e51c7fa7890a4b7354c5b921268b73c925aad0c678473be8e3fc9c19cb7a38ff4fbda2c0da816c9422d9472dea39517196d2e36420529a4b043c93e46881304b13e53a6b3f8d9554e71ce39e526512e338febd1294e9294c93c39cbe1ad475b8e34b8ff574584e9334708ecf13a6713a7f3dd2c37a4e1bc8e2536f47cb6aae53e2b475b96f51ccf274a133823d1ccf13a6f1374e942673d89b9ad3e51c9cc7ca39398fa2d2f3b06f9ba2e33837d1cb745c5099d1616e8ba543da74fe26a8cd9c58cdc464bab296a9cc7d2f1b)
(br 143
(k 8 14 0x9504f3bd534aaec4a8f94e9ec399c68d8f91c68d8e7214c451cbe5b9ce8d568c522477adcb905897cef96ab5321f255d151bddeb70b1778954d4e53e45f1bcd65739d3a51ce706b42eaea39ce38c6b6795c1acae20ae32ae8a9ac8e739bd428b08b5b81193b1dd1c5cd6b45a76ab93ba395cbe0be378ff470fee72169ba66238de2e5161f49531adc8590b40cc628e93dad3b2770b4595cd6a306385a365cc5893b434589522dc697)
(k 8 16 0x16c0f26f448798590b9d8ec5c9f25311222a950d289609f24c889509ac4f8699178aa8495264204ed174769f06b455426f2b8b93044150a96a749511227a64aa895264d6a18bc4f9054c8ed6e2642b97640f5e21a7c4568e8b8814f957454dea12389d264a11325096f1d95c4e97cce8b11a319163786f9b890d2c4c5295ca152d0dea15b89f93a8c1cc814a90b1ac993e53e297275183397d431ad167f0811bd424dc6f4e8992e61d88e11cde33a851629647519ec254fe15c46ab41756256a648b8ce9d05724e473791533a85162429cbd445d244d4818b917ab9bb5ad4b9bb648ca6498a52293594c642a14f8b512d4492ab113185a852ee3))))))
(br 92
(br 81
(br 157
(k 7 14 0x2469ca0731147456324867a2ed479884f96a9cc66b6b303ec84a948c7ca428924254ce4ee4a45ba8aadae321a98a911ca29dba716f232428915290ce5162dd2759c7c5b844a73a32738755cee8191f2af3da9afc8191f45aa64f8d32a5335bd47116a9c7f164f454c7d3351f464751526b19b98a9c7cbf23eb64c49ac65674f1472ed662cd032e8e62ddb754c8b40d12a796a274c52ed3f37)
(k 8 15 0x204bf2dc831de5f9ec2ba6e5b9ce6f21642ea272931474f2972a23c8ea5897a64a3ca396e9ba2c22d6e39d1e089a8954e5112794bddc4297e5b92e42d532fc973d8de1ac6f4784748c89458449dc9f16e4fd6c1d46f27d1f0b52c4e90a27d127b11d8c4e97e4191f106b745864a0438ac475478a397e4f9ec3d8f55b93e8b07d3c22cf642c8b5e83d8ae8b23e7aa2453866464ae8f25d62207194d43d93737d144b91e1ed17310f74f648465ca4ed2c2ba2c42a2a4ec2d325f2462de3e9b88a9543a98ae52ae9b96e79246978b78fa6e6bad95709d98d6c4a67a9aa634f24a989dea7ccc53cbe161c51915340d4e778978fc2cf62049f5d9cc3e68eb194761d453b6a6918a3a664dea691d444f992792757647d3729e8fa6ebb119a7a6e464ed8fa2ed6292e353d1f85845ac6466a2a92d43caa3212769727))
(br 95
(k 7 13 0x4b4c9ac1acae9796e7711a276b74e9cc3b8ae11a2dd6c4dd57ada3e358b73b46ce69721646876a35524c8b51da5dd63a486b56eae7a9538f92cbba6e3b6ae9c9393baa73b22e734b9ec2f4b74493a096a7aa49d468332dc4e92c4e90b4f11a5f4ca0c9d88b9cc661cc4ba0c962248d16297264f68f)
(br 151
(k 7 13 0x35b4c56d379da362649d859cc5cd8b24e39c2c4c6c639c6ece58c734eeb640e6e7b09e3987b93a0c53aec1eec639885a327b10b3d977272b6734ed4e0e6a720e861ecbb14f3b9ba7c4f8e626f634ec859cd4e41a5c64eb65d95b50d37a584c9dc97bb88c9c65166ea1d2c50c6cbb2f867a8f672e69ba874b2635b46ec659c71a874b08d276e654ecea1aee4e4c476cf4d99765a93f372c65dd6c4bd0e76b3)
(br 88
(k 8 17 0x5d3da7c27cf64551d59a3c8d16ed3121454a14783ca2a8f2253ebb2321f31d13f2923b317285f216730d28cc9ca29ea72cec3a91e46ab4a10e62de769f9092511af56c898af4309ca773644c6d60b1da5b85917c893d9e476d542a98a8f4a42b9023a91e4a51aad0d52f47dac9da94a844a5665ba647791e9f8aa2c8e87b0f64b1665f1195396e4f9cc5b93e2f55745966232a727cf73b9083891b1d5548cc95b2476721de8fa2c2354e4f9ec2fab69dace2a9717d2354da29459c919989394664a24b1994a2a9d)
(br 144
(br 79
(k 7 10 0x1ecbb26a2ed675995752dde19e8b1f2bba188b2ee6f27127b391e2165dd0d5b5385dd0d2349dde10246d0d237195b2ee6e73216449764c49e97698d0d5b5394356d1e16a5da3c8d25d663649ea9ccf2ee6f3b)
(k 8 16 0x23a7c929348eab729a42a4a24f7b11c6c9cc9e2327a9cd2335a04359f493893ade3a4ed27859e48c9ea1a51f3d4e73a8f649d0b22c795e9928f10b5e92723f3b5b992890be3641e53948d166951519938b32ecd3143bda7291a2e768d27649c5f1ab3b4093b3a8459074347d1223ea1adc9da9d1a23ebb47ab429cb3469164788b23eee29cb323c8919e5ea2e4e102d52f45b9234e54e59a345d8f64697a8f28a5aa2676a90ef3d9161acbe1e4bd236811ece62368111a8b0ce4697a1e5927b9d9772869ba367323e9bced9e1c68d598419cc59ced6e9714e5e9f21ce6a4e47a8ee5f5dc699765b9ceb25dc5f1c69e9ce621925e834a2d9e3da9c4697ab32dc46b064e1dc9aa869bbd4b8982ad88fa188d598b59bcf676a1))
(br 158
(k 8 15 0x13a50aec3d8471cd3948d326491aa709d873193bc71252c54c88ace51ab32c69d8832768b9191249e7209d9dbbd4347d3739adc1824e96b4b2ed0b938bb42ce655cada9d432cc4666aac96f379da7c4c44fa3b2913f196088d284976c898a5c8c8d194a62992850a27c995a974464ed10a751a56e648c94791246864a3c8d569294e8cf11f39906b72cd2e4a542495153445aa4a8ace44ed513889dcd4b76893560c642cd8250ca48a88b25e3a94cc53e79)
(k 8 14 0x5b99e304cf2de6a4e57a6a93154593151399abd49aa7228551928c154652ed0895b97a22d5256839a2c938e6bb2630b4f87b42d2f1d1125688b33cb75395d395152d444b053e395153052e4ec6425d665b83b92eb333cb7129a2925466b29885b91e9929c978ee2c9611ab32ec2ea72c5a9cbe2dc3f38c7b0ee5b92e4747b5391e4b0f62319e5fb1846932a70a74c91a3dacc45b3ca1966778a19ba7cb7938b727cbb232b9acc599125a9353e51d4fcde76524a7a922864aed09b9673b13f632e29c89f356eb4f9a9353b6ba4ee9b19272f505ea04ed24e46912b75395a2cd2e58c07d3c9bc9d3b4fc74f34b)))))))
(br 62
(br 142
(br 88
(k 8 13 0x455211e4458f6890f28d29e948578d93b49d0214e7b2ed1229f1b4a45b8ba9199492a051aa90a922c7f5d9194c4f94854e205665ba541ec73538a95983b9948b9cd6e991c61f31f38d12102a9485154688aa5a792a532a32861d8d60a35d8f69dcdcee22c7b539661cdc69f23e3bd033e521538ef3e4a4c849db2ea724367253573b8f94866e3bcf927639c856e58c731665f8ba4cac9266a98a1fc8c9a2a9598a95f832abe3b55f3d8ae7725b2745c54a548ba4d761768589c3ba4f5f5184ed273c927a8a5abb1527b24f0b22d3e8f)
(k 8 15 0x1212d49d91690a5a42d65544754a56a9f11f5aa5c8c8bb2d4bf2dcf272840adcc238eca3aa541e4895e87922449a056af90794b48b4ee6e49898a6f215392e26f214bc90a9c9325d6a27ca762b643c86d2a279216327c8c52dcb36ca642ec68a2c5d9ec265a2909966e1a4bb2fc8f96653b3c7794e9f0d9545614e5a290a345f96638a6299948a72fd631de9bced4f8d87148490a34389052d5a29f0e2994794d18a993e4d917f2917e5ec8502a91021aa8d902b34a89da36b34c8812d44ed02b74b88154cbd0952f6633526224e52e540ca1a92989299bc854e29e9bc6c5fa424687b4cca48ca5290a0552c1))
(br 96
(k 7 11 0xa9a6a90a9c5092a14249d13212554e29d2ebd12e4a92176a6ab71372057a6a93b53e6a931590e3ace94a94d662a48e326a7725a9ad4d279c8d527697d643a93b358ca64baaa245cacd268a8a949968952749916f1740c9ba8b49989272a41ed4e892a693a549da4e42b1)
(k 8 14 0x15148495093a8ad49d1515a96117f514ea045a96e8909bd64f24de722dd126a8b72d4bb6983cce4b32d4b77ca845f89d204718ca64998bd8f8a334c5b9312053246afe322344ed1abf0a9c95391c7772588b11351939391c676bd90aa43c93a33ca8af56a5143dafd525444ed141c5492657f2d7c89d28a27ea22548f5faa66207fba9743c8539464b49d532513e710f2d5095c5aeaa4afe42b10b7448b72cd9e2ccbf4e854cc48f85a95359a8c84accb5622b2ada8e35559a8c84429524ecc52d266a4cd576d10a949d325b88b4f845a75534dd9e2363d8e29526e93095a3ab21dd268f0959b91e23d524dd42ed24a9ca93052328aa3576d9)))
(br 57
(k 8 11 0xad17e9d2a2b508f906cf5aa042056a13b51485765ba245a89311e8e9f2b55db641464faecbf4a84fc744a912bd2056a0953a91abb2fd3ad110528d6e4656a990a3908d33456a0e321121a99c6414d14866e9f26e931f2216428d5d89dc6c6b2a65d0d62ecf44ec14a35ba845d8b76785d9ac5196e778f89d97a5ac64b70d5458d72753893c85c6464bb276a3123938bb2d6329f478f91fc90a345da77432428a8479856a4ec644eadd7eb1)
(br 47
(k 8 16 0x20ae3204a11029513254d069d2a6215aa304b54e9c6a71c62d53a93132bf14e69a3c5892611d826888d2f4b1678a9e7c54e8e73d3ca399f27539a68b1825895751ca1a8f9f58d7e12753946bd19e51ac5176b08ca654512681275821629d68881274936791923498a33630d63d8cf45c9c2b9cf4f53850932bd0b14793ad15196353c5b11a23481cfac66b0a7409ed7f4b12ea396a688a3acc9a93553632c12d54e698599263dd8d4f5fc6c3048ca4eb12d422c935e9625acdc5896b4f538ef15477a86a798cb508e2751acf10247af44688d8fa9ed1598b31824653258a4c539ed7e2645aa848cac5473b1f26889d3d868a759e0b329d822d5a29514e89121a989523e6ea15e88b1ec7728ca11169682715e6e116a995d335268e8f1f29d5883be8e570b3b383b14e6e7739d26bb)
(br 52
(br 167
(k 6 13 0x8d9e4bf08b27d5227d825b97e5dac43ca0a2757f391761c6e22ed4212a5faeec2f909554898afd322f4bf58c649a8b15db645a847b66b225a54a9c45ac496a8abb366622c447aee92d1)
(br 147
(k 7 14 0x20c4788f59cec1ac7f1dc8f599074b1424e93e478b5292c126e47cec60d2d4e7b1aa718a15acb74d66e08d27cb1357324e515ba9e45154747e427c91268942d34b51e26b314eaec508bb2a450a62a727d7a5b8d15984ccc5494e582123b2a0aa6cc42e9124fc845ec65628b)
(br 157
(k 7 12 0x1029f47c2866e2ecb78f9dc1ddaa51cb78d8bb4e8630ee7939cd140acc9e8a998a321e4bb0b39e9aca14c5de35498a7498a06b64e4aec6c9d5142c643538f8a9c7c4fcc4a19ba9c3b8992c52625c9924cf6bf13e1ecd127d623456628623d1c4fa9cb29124fcdd7625d3751d7e8f)
(k 8 13 0x33cb71a66796f6b14b59d6c2cce3ada965b11a698ef5bc6c4f9260cc9327d1ebb11e6793e3bd76699ec5b88120eb617e5ba0cd38d88d1475891a8f5d88d2048f10247a0c47b8c47aee961665d97ea917f190b1539665fbbcd33d84f1746096705166792325bac516304d13bd19234234ee354bd24c8d47aeccf34c8d93a9badc479324994b4eafeee4b1a6ada961a247acc938d82f54e4f97ea90bfbda97353d87cafc5b94f4b0d534c93cb9a35b05bcc519598bf49c6c5e96a262a94d5195993e679a67b1b8bf1275b46c5391e718c149d2c678b15397e699ec465622ce0a33cd33ca2c9763))))
(br 167
(k 7 12 0x11554c8ecf52709554a72a483cd644e92a256b2a912b4958cc45484d51aa92249b93b59a885ed65359c845ac447aee92d10b3a4ea3a3d762de3e2a562176bf4ebe428c952fd522558216a8aaf4bf206a4b0563191265b93e14947ac44991a4f9e44f91a955d88f2cca72dc8d07b47a7da2d9)
(br 157
(k 8 15 0xa9224c1112b1054d035391f4e5a91229c774f8b514e8927ccb3716e0eeb78fa6e69c4aa7a829631f117375385bb0ea73bc36c7d66234935fc6c2a52e4590a2a51a4483ca4ca72c542d50ef47cee15d9085ac64d1366b31f1822dd53312854e24c539eca35f82e96a6307b22c635392e3b9e422d62e7554d159a044d5f23bd034d6324bd159c91548d3927e6227ca76ca743d93e519662727914e76aa48ca6250c557a16259a3e27e8727167471124fcdc50a9d762c49327a9f5a93725c59d1d7e8f)
(br 147
(k 7 14 0x1424491e4e8a19e84b4a1274961993e8f589493e5314654611e4ea7c8d0feb14aaec6094748d6213e813546aa3c9dbd9ec2849d5987f23d761d5890f68108f3dac54e5b985354a951d2c68853af5525087cd25192a4cf354a3b45628b)
(k 8 14 0xd54dc9d19f4b1a667dac35481194e3ada965b126469a63bd6f1b0fe4f92624c9f47aec4189d598d9479ec6796e46ab62fcb734e362243f9468d26e6a8795e91a8f5d8a714e8d17e53a3ca31629d11e3ba2e77a5cf62847b204478a34b912b10a73b52e508bb38d1ebd13acf17e5d97a8d13ab7a5850af4b32dc2eaf691912b14585ba345997e8f22c598bf2dd62931ce5ba8c589525a982972064ddf28ba745992d779c62f4bb2de6ea1bb92c6097ead8cfa580d856b314e5b97e938d8b3aa6a72fc3554e4f97f7b15246d6c5989d5391e5fd2cf64d46552d5b08f235663e5271b0cf3048caf4b55388d598d13651e7b1b8a32fd5b1271b0ee479c62d489498f9465474b23e8d91917e51aa48dad8b3a9c8f2fe967b17a5ba2c9763)))))))))))))))
(br 138
(br 122
(br 92
(br 148
(k 8 13 0xd9234b51428522e9f88bafd2fa09426d13e59964a9a7e5562e589411643c9466d50eb41a499a0927a893328cc32fd62e52aaa193e505255562e50d19495665556d59e5636456aaaac9e45ad470a1de95d5491d675a30341565552af5172a042048d428bd93e8d2c6c2584ad13f3349ed216a44a14ad4e682282ab0d93a9029f2b68d2c6462ac9f2dca38e21e48b395514295a812c256a728d0e24cd5ab1aa8d8a143a91b3908daaab65721102a892b2cd622fc40d8415a8db0c8459a86b19188d2c551aa93328e5bc5d85133555968349)
(br 156
(k 7 13 0xb39952428d2fb2af49fb3217eef2cc5fcfc979145f9649196f214692f1669f9b45919a51a5ee54c84889f21122bf28d7b413322a2890f251a857a0bd38d042c9cac1285335914157cedb594347cde47d4f26743ac8a755e4648d6f1d)
(br 140
(k 8 15 0x5687946d26cab1292a189148499afe8e525519d8b2d465ebd14977ab65257e2d65dcec5fccc29ed6b1a5ea38bb9d869e156f2fe666bb385f91a58c84b3a9eadc0c61932e52a248af63e2ad671628b1069f132e50bf40a8f0325e5897ebda18a197a46c84a31de2457a50e42b1167559769dafd1e1166b2f48d4bca324a4cac567410ad90982a887925e891464ba057a768c0d056104d18e5ec14c9510ea5855a792756359)
(br 144
(k 8 14 0x91246b10e3a1143b0a4a38a045596e214428e5511c6aa17e9b2de4a38c8933c5b9c667ee4719252b51267de460b66860b445a4848cb7d8a14369b2488471cd2342dd45bc9442922ad468a396f25332b499e5f9c422cea46ab5622d75510345a77435245b95ba3c9451d232de86ad2aa2dce32ff522b6d2715ed04a1a2e234bd1a4de234bd2c55f55c3496361918a1d456128645d23a089b9f867342a0d0db258455a16f3550bf56982b0d25022ce59953aacaca1c5caaac3235bc74224ea26c714f87134d5650d9e47d175b9432867513650d495593e5ba063a495612aa26cb792891d0ec27511222cea8eab5621423a912d310244adc458da3c9c57b59)
(k 7 10 0x3290248d1a1e445a36cab108d245631d0ae925409d5622c63b59146978a38e856d75495881ad8445d6f2521502246b14f52f27ca1c0c56c5d1a2fd4909e4383aaac9f668b75fa0450cd39194326cd39792f3364e2b266a04e52b35d1ca64b3a7a5fc758341)))))
(br 88
(br 148
(k 8 17 0x8d09748d66518d7558ab28cae25ca320e2c26dca90ccc4b936a1ac250e4aaf12351d25c4822cba16a04919e55ab0d24a19de958e528f494da64a495e4c88e7392b292b39192b46d2e524473165788923693236badcac8e725d6e136e52cc8b09b7294f59916272de8e52497a363be67610b673956ad2832540b0c2d9569194361aec598b3a792f25c59c8e862042bd36e713653a5c51c8e56cf25e99a465153f2ae4b93b2f28f3348dde247430b7aaa8291bbc770c25a92e4e8f2818b9474fca2d9d1709b474ff2f48d665a54148cb095b5552642bf)
(br 140
(k 8 14 0xb72ecbf25771125aea925f92bb3d94304e795a6693949515254cd278d848aca76ccd274795d585713b502bd1459589d99d64aca924ce8e3045fd9559a295d52467d6687232925e97e1665ed26364ad3a5944e98359a2cec4d94f51c5e967518d8e75592b4ecbc31ad6738cf2fc99a4f614793a2fcb311a518bd93dac90a92e70e22c8d25a92728d226197e8f266bb559274cc47ad7031275ed74ad8c1c5abe57c868b41)
(br 152
(k 7 12 0x9dc6c76d4c9d1daa39265b9a41f459b888f2ae422aeba2877d3b4479574724d2ad92663c8ef1de22e8669364a1aa26cdf5563bcb72d2bd93e1de572bd1d3cd44a0ae626e0697a5743a98ad8814dcbc204f26cc5c5ed7dafa8733b0d6426cefa1941938cabb493a0699d9ccd28759a996b2de3624353a2d24328faae855bbcacabb4349cb22ac5bc6d45a4861236c14a848a3d7a99)
(br 144
(k 8 13 0x394cfa1d648ed244d89b9d93b458d928759b0a3c9e88d2868251c22c96519c47f10251b66b25a4a1d64d24f42ee835116b691434cdca51d6512474a1a2e81a6691d0495a676f23b61a4aac8f9365397e2aad930e73ae65fd645547d4d94e49d665fd25022cc2068b4ef0eafd0cbf478a0955b4a24a887f2245d9a68759116d920629cb393a6695d2557532be578569c561b8a822a38b57c92abd12a4844d454368433e86204b597689a8e2d5f27f4907d254b254ca344abeb345)
(k 8 12 0x48cb0d1d3b2ea49d3bb3d4caf8ab918256bf1b2ae8e9d8c1586a76515395953968b791dc4409222dd533e9322ad5b1d256a9875255561323ed249547897a67612acbed14c3ae655d4d035927a1571fa9a8a275450755593aa2e253232a2267aab27455cb58fa67532fea9d16b24cd2732a490b31036193aac2d64e99d4e9249caa9243549499a2e49ec28f166c0ad630d1eaa976ab17357d0249d8757d1e49d3355d4c23722b0d15b341)))))
(br 80
(k 8 13 0x12f05795acd30d335911e4c8cf30c51add022ed3f40c6196e5dc5d1b41131506b21c759113412b2b2a82b0ce57a2ac38eb25e895d2cc41fc9b719565ece43a895718cd55d0532c111e544f2448a99a6d238cab2a68fac83f96ea1d644087f1c6b2790b7aca24b08b7acce57a4eca896b23cbba1aaa9eb8c103593488d1a66b21ca34488d6c88d9caac9c9437684295ad94e51a113593650353a0c84978c33a86d33cc34c8cd28d2f468cf2d4c32dd022cc20e8e99a044cd5a9ca345b9762b502215610d64d9569dab5394f8af459274bd67430c34285ba36725552356cae4329)
(br 76
(k 8 15 0x1612045b95b311491c92f40d175271246d046966240ca459a56cf0acadc5ba6c4ceb297d0e6250cb7a08b71fc9b40b0c1143c90f49112b09613c90e811363fa56b228a395565cd5f27f23718594ed644f4958daf48d8bf55c76724bcb88719d49dae9024ad644092b1d2f48e8954f57a2567f2bf57ace242047d1d63a0fa4edc4aba0549256b3a5988b7927becbccd2fc91a5e254cd93b8c91a4e559c7610d38fa4f531029d51455975564cd4084dc5cef2cee22c281514e34a893853a9584accc6ba0feb72cc41aadca39a0b0411ab32dd9e4bd8640d7e30cbf56894a04911de59d056a2fc9db8d61275452c22fd56818ab72a93416082d6ce9528c8dafc585028dcbd7b19)
(br 96
(br 94
(k 7 12 0x489261cea6112489ce8a2442268795256e508329c4f44d4c1ad132755849c64488d28cd245389e35a24499e50321112566622268212e4f926351665794e4fc9cb09de32224611dd539ccbc8ca7249d43a4824cee30a4f4554ce62a75922493c6430a4ea9d250259e369503bca755a268211341a49711455ad66733d)
(k 8 14 0x189a1d156125f312a2792868924227663591232a75f909452b48198d24308ee27ea7392725fc7754eb221d122269224eab2c24bd3348d56e50874bcbf55bbd031264f84b39553558ef40c71ac2e58c838add3153c71ac2a9d0cd359156a2aa626e5e0caa7438c324d2ad928a1ac8722f2755893a5b4347ea6891265b96738c71e54b399b2755899e54edb0866c9d33a9d25034112e4d8955b917499398d89b2dc9fa98a0aa2892c227cb7a9d64b0ab2b397f494093107f2c8e554d3d34d645553d90aa221d3da0a2448d2790a7a5fd2448ce5571d))
(k 6 10 0x2ac9f916911175ba34b0a732912138ac2a089f9489fc85418e8aa867b1a7e96d049396f2947502b5153505768e859524a0aab2194822e42bb2dd1aad))))))
(br 130
(br 108
(k 8 13 0x247474bcc328a479864d5373b28aa791653d2a4f92359abca2ac22cebb2728a5749f98257d15559082df16ab514e31452f34f9a98b5318a5bdbe82245890c3a7a762adae66dd48526a99a487351455dcc5b98a892a6baaaf4f26ae3acc7c589492a8fa23ca7a4eab489632bac12be8a316526deab29f4517bb994144a9f538f8a14fc2853e4acd457af497a3eb371d0ca0ab24e67e28cab505612c69257d43a98b12ae060abaca5448af66a38c8f0de918c19aaad3e141c2ade49c6cb3b8c2652258a3c939ae49d224daad673d)
(br 100
(k 8 16 0xca3b8ab4495b272dc9ad2428e769c89da048b9097a1ca9aa433b4d89b2763d9566d13677394a29560e2909a51ebd23ea7a2d5e40c8b23e6291e95618b3c8448af64f191915eee65f95a24eab23d122fcada486912755a44949ab590bb23d164aa6a818af5ed163230ccd71d0cb8a6a1368122ca1e2d566c44dd644d956bf0ab538a7a048b4dd0ea615a4ccd4a1d268a2ac4b946558c1a290e668b128cab488793043c982471743c9cd3681093a9ece15b538f927a19c68b908910a19993349f16ab4a4538a21476226d7e49eb226d274be8753728a34d4beaac53a86a79b15f853c9d0e6187310a9d2ad3753136a1a924fcc19088357d492666b454a855d14a9a8a2548f27ebf559429111e55abd7b31272a4a62292959a8ab131559469111b2ad89349893da5ea9abd7b3d)
(br 80
(k 7 12 0x692263e2267b590d266a6430cbd0d2ab3549dac89b354ab4ccc44cee24cd57aea6aa193598ca44ce9e4bd33988d730e7b3904dcce7225e99a474f49ca7ac24d93e59cc652b10b9d65125655a4edc618666bbe920ee4eccd718d51a4aa9e55a49c7f2dd13591ae66a77498f88123ce31c6569532ead52ac48b8cd223ce33cd6442dc6558916ad2499ce66321)
(br 88
(k 8 19 0x2ae4cd5f2924255caf94d0c91a6648e53490a4c6e7229ebd979635b42ad7b4f246a1a674557840a6c50d7a4aabca2c84a78b34d8bd57d2676619512ce28aafa18e74ed672117aef93c644c8ef50477d15498c9455a4a2a245155a6ad26431f29e8c8b36a93340e86122bd484b340cfa116d51f4bf1577b64451553b4a9365166f71ca2ae934f25e99ce42cdaa2ccbd3e8af2f68647d7e2716553dde2fcd5b48954ca9240c5fcce7239a38bf292264e7450c33e8c3a197e8f332b892a9d272a4932ab7686750c5eb54a19e44d84db54ab51642122bd77c649dca4ba9336ad25022524ccfce51694e5aa55c84a293a50d57030e65269e4a53f0b0ab4cc7c2ad225793666ccd26242a4d156f3112328aef17a389335d0c356d2632293451ca30932c19c8d550ca792f9cd1c53d321572f4ce72932de633d)
(br 76
(k 7 12 0x4d4bd31462a629b49c23c7b08947a2c38c9348c6d7a0b3a2c6c9b2ad7eaf07d51461a889a9a545a093598825d645d12f3548b0c4ea8a2bc55a365e9df274882cea466de48913548c64ef0af348af58522395538ecf6821ca9aa8b1994857cf6721de4f9668108cab29d48929aba8b352f4a2a5662c1)
(k 8 15 0xa7a86a9cc421c9b4091a1fd574cc41c0826d036113656902ab2669d988dc8e58913681b6897cc5271871b0815f561988395048150e4eab1de4c66a9d48848af4812d65da547394757caf5d923b5c842bd7a90d744ef02b59224d98657cd68b190ed2dd795e8a9af67a778a2c7e425b449d564ea445ae43458ca240cda9de430ea76d5563e1ae6187753cad3494517abcaab5344c7c6a93a30d272bd573da084d8ee93c84891368124f610af5dad677895206ba2066b450b0a449b9394357aac30e6a9d8c86197a2769f2f5035313e9faa621c9b408bd16522d50a0afd22568b3166ad26cd22fab0a4632ab17148aae99a766359091a6743578ef2cc6195f358c8934ec4cdca40a1440a6aad2766329266a793311a91516322549d98848a8b2f28b1b15f2314357cce7b39))))))
(br 129
(br 100
(br 146
(k 8 16 0x4d943559aaa9d64a9cc4a9d8c2fcab48d4e214af4c4cdb39af4f282ac8ee35d31156cd4097a2f4618ab9899a81d69344585ca8ad71ae224ad2bcb9909465fa5ebe26e2e29cbf1aea32cecd21e9e6315b9da62958814ac4c5035b4d9454c52f5396728531a7b9c0a362aa2a1d4c48953999469d1510cec550e9eb99893b2362b4a340d4c48ab2d52a298ae6922a64ecc4b92a7599c857cec1ce629dd4c9dab2b9909e49085c69f41668bda6c97b15519894320498a8226e42b92669d13633686abac8bdabf414c521167a0d468b552929c9494e51a4c53962931a18a0d16a33f)
(br 140
(k 8 14 0x2361cc7b5151b5893a9711aa725a45951a293aa313a1634527472946ab98a444ed595185f962918d9332453a4ed1b10653b9c184e66a93b812ce90ab36ba2889262a2a0d56af0acd5d4f958a2d663e2775f55c9dd3d7ec30ee09d5190e811dc9a0adb398b3b2bd317385f95995a66a1d7c99d3c4ed1cc69b11a10a4b9b45192e81146bd1dc4e4714883a9dc812f54621d2f811b83bd0481544f712e42c84368ee40a1c505334d6b24d539a786b3167656662a32689597e26e875f1624393b48d7357d474f167b7899aca8747318ab14e3bac453c84558be6b8ee5390687276102d731531959598f89753a8ed6b9)
(br 152
(k 8 16 0x13515ec5091b4d44a7a7e2565e9b1464b94253871a888322e865ccb9d3d8a9a885575214d53650c5f9074f09b5f92f4189b4bda44bdcc53e166292f4dd5453e8741c597b5a4b4a82918dae4272911065fa72a31065f92f33be84ca46369d12fa894fa199760555394954d94f2565fd0c5ed44a7cd497a8ea7aaa9f92a9bbe84aa6e36ab14f6283bdccada88b9156912163fd4457b149d957355f862ae4a797e915384fd56bf1162e556a7a197311b4cd474bd4f6722e9fa8f5b2f64bd8a9ad3c2555653d0d3753362a18e72cf3f5f8bf2d6ab39e9e604e74fd364bc97ec4672a697afca9a6a97d0ee62ce7b95f812a2e75aed229c56cd4bda6a9ba08b92f69b2fac5546ab45)
(k 7 11 0x4e54929e53e729085c9dcbf53eb251455d3d59a4cd42e6722e692c52b629c90a8aaf458b92bd574317b5a69e55d69ac93f5568a4d692146abae4c39ca435115156426eb2b92aca895f459086b9355cd645c95e2e66b4f17d4e989594d514e67df5733b236458b92c53a53d5f459c95953cc5adf3b46c9a99a9da9e3549924248a16b2b92ac2bd8ab9ad2aad16932b))))
(br 108
(br 169
(k 6 8 0xab11f4f14623c8355c7cad88726ae751e9e9b18a4693b9a9224d4c58e8c54da9cada7629d1629d36475313355743)
(br 85
(k 7 12 0x4db048c91b9e84667a9126d8331044d649f93e5e475599086746d3f22c45a7e975888d8ce4c5599f9b4a7a7c8ca0447cbe53a2d0e51ae49f9354663e232b326e5628e43a3c43a6e9ec31314969e2363e4d65611e4da1cb188745d1e86cd)
(k 8 17 0x1412f495a4ac316295a4acd23aa08819a89aa84a725d9e09b29e9fb5cb7d5d179a9d44ae5e51bb4525191472b9a9218e919a0a053e12f2f1234fcf44d53f211475d4f245a7ea35e89b16b4892e6709b155224bd8c25eb213625d6565a3892d654976a462b325409e41c40bb593b4f5433c8c68b12e85a864dcfd620e6459069f13e9726c22e4640a9d1ab901fd629128499599262cd364bce725f2320d4f1b2be566d673993aa8b5aaab326ca78d89eab36b556c62c492d045ccc45cd667f4511d4d69261d634fc9da2e8247c9dc96b28c87b22c9f96c3d93651cb78726ab393da3a2f5f0f258946971174f91a835c856eeb3308b6b99a59d4f98d0c496b685cfec251d1f13bb1a2caccfe8a26cb329e368f)))
(br 144
(br 80
(k 6 12 0x5056d23e958268f2d523dae28675286cf1034110226cda3a8fab12f5355c823e4ab166d642e6b0a5630d37593b5622b2b95e9592e66b312929c89b92a7a478b59625ecad3d26a9b5caa73b)
(br 92
(k 8 16 0x2d6a389eac6fb3b2d6a3a4623d2351c95a876bbed145ae8a2d658539a3cc491a8e40d144f68e40ceefabd1622a7312f34352502526471d276a289dc66fa4eed691a8f411494951f7b892ced391365593f433a99e21491183286b38c98118c8f5564a81a09491df43103318e9230ee91136810d2710d34b9225789b24471224c633cc3b588b11222536489464b24a8148cf26d2c2cd1811a536489614e68e24bb940a4675102a3831606fa4aebe51d3b8c949919f5624ec38d4455b4c4895627cab1c9025568f435ed64a18a326c8ca7a98a7cbd2acea50d9e50c97a7cab2c250d5a9caf54f35)
(k 8 13 0x98d1d5119b4327251d23506b22733d5263a2fcb31025989f5aa6e76d52768e933ac8579373b475aa147ba95f3319b43b0a3c4f5435ac8f8e99a2f4abb0cbf33662ab0e64b91d4c49b7b9165655e293592be559ab392bea0a27023bc7729cb3b588b2b244d449dabd1e2bd5173d1429eb62b3314f57e2fc9b4953da18cd8fd4c50d47aca922931d32abf8ee8e9875904dd66324ae925fc8da1834923795267b3b6a9311cf952633d19a8d5593b1595250255aab3147ea6c1)))
(br 140
(br 76
(k 8 13 0x564691f54546c5fa3c91a829a8bf4f44f7026314e59dac58a3e8a51c21e8f2b28aa4a829ec8c4eccd35ac8872c4a3146bf1625fa3e76b92829a91fb18bf9da8a18a59cacaba8f3328f1facb0c35523273414d69e53d47283679d8ab4ec99b0c2ce469aae6b25847391eb12cf4117aa4d468aaf06d2568e9d9475e8ab102ae97ab9586b2172612149d1595f91b5ea444a97a55ebac1a08b0a8b4f51ca2d5e6b31)
(br 88
(k 8 14 0x17d24c96a6698daca289d306664cd3d4c4b9a1d64a7ac6a28b0d9e622674f4c6e25f496a2d513dca29615166367b284bddc579734f515aa2746339d3d4c52d18333acd1cafaae9592b3da3628b7d29ea2d949ea67595c8b2d143d91655d655f2314546cc6566d62fd1e564ac98c99dac48a668f5c84896a51d3d5909547d155e4cd86274b08e22e95a612ce2e95a91266c198d04b589bac95b5dc47966a1a5c47941b5aea9e97d5158b4ad43acb5c4d95e4e9595ca8a8dd9ebe0b3a44b5b8a82b2c6c579594db544cca32d6e24aa745e959a4ae69e172a2d94b8acb7d08f4d972d513a5ca62a4a8b671ab3d2b6bfa86c498359a384d9725653a79172619456bdaeaf3b)
(k 7 10 0x26d7e4388b51a0491a764f4a2a629da8e8e4c5332672317e51ceeb2bd0bf28d025652217e752f663351465f86d525356a84fa44bf3dc7b94ea35e93d3dcbf468f7156bf1ca7b916a8a8d03411725585267ab513f3326aa4d5daa3dcbf56426d7e43b54b39ee157312e57e4ad05022c62469e2fe77350b9aba6653d3b48d051a157591222bdaa55cf57ac1)))
(br 96
(k 8 14 0x97a44b555c96a6a99d24aba5e96a674329e9da3a48d474494729f355c93ba4943266a1a76d509b21e865798666aac99a746a9498ea6ab9accf452446ae63a26ab95269e4f4892fc3ddeca8a6a77daca1d6c8bacc7c4ca92b085fa64a7a5e9f5c89f26ea65255626426d578b1724cab3612baa8d4c55aa6e70409e6b22b31d575355c8a3bbd352b2b8aba9ab14acae2aea6a9b4cdf44e953a48813b57226c39137354cd05221554daac566e627eb9a0aab6109bb98efa0d4eae18a4d90353274a1936ab282aaae66731166509aaa98bf5c931558c32ac526c2beae5531355c84fa6d56a98deae31462b0a594d49eaf49512b8d306a3ab6499534f54e8fdec46a7a5caa757488e09849aa92b92b35313235cc35897a26e3b3d5a8bd27c6ad4c9e97eb912a26d629d2ae6739)
(br 92
(br 156
(k 7 13 0x16957d3b45d535044be569ea4a0f756d366dd685a9673218ab1265ca25cab264a3284a88c6629de915ed644d92bafa8623732545435e84aebeb158551a4bb43b9125f8c59289fabeabd64abced459586b94e8bd667a544913b5654769323286a48a2a2472a934f8f8bd156add667a594ed2644bca3a79599eaf6634729e21eb24ad7e29e5fc7d492a250cad4735)
(k 8 14 0x1534eca995754ed22a78faa9992a2a9da6fb1d2aea2a66518a3337023bd2226c5a4daa2b4c3397eef2d22b769574b65752299d0efb412866192f28d7a132ef25e9dd45430e24ca6d7eed23aa0851c74a1d050276dac3a9492ba496d2a092d624f52b2fc1c5254890a395e877d75491ee53aae3bcacaea920eb6955496bf2baa4a6d3230c9f091b08915464ab110a48d04216565faf4958855f86d244854da6502292bf2f5db592c239549b28b9aaa14e8152537594c9da53d65163592b33d21655cbca35e842d5bb4d6517266664bdbeac255ea743a0d1c23691bdaae27d46a284cb12ccdeca3516fa14353cbca1ab71722f47143a9d5ed250cabcf5590814f95626cad4cb342753255afc5fa8e8335))
(k 8 14 0xed6197a629b453d5b8daa6a29564798456a4485a7624e7a204bda8ac21dabf45d43a99e49daa255a8a2fd43a993b54ed62fcbd7689d2ad45a38bd25e27676bf49ce417b7d5cd2d3c8999e539478508b29ca677d4e86917f39558c34b5651c4999222e25edf5734b4f3611469989b2cacdb48bd48aa32513650cef26d1e5592d4ece6a75928249ad634cbf3351b558a3d9d59a9a8b49136123690b32edaced12266a4e362543092266d4c2e9da49c6d1e5cc76a5ea3df541a284db0c27d3647b34bf558591b53a99)))))))
(br 133
(br 108
(br 161
(k 8 17 0x142793053f0b95b956928ab95c5c24c8325d6e27eb955976ef2aa8e9da4ca6a0795c99e62977354fca7aae9fd650e17279262c14fe424845866ab928290a62b7132ad1319aaad9a1725b26aab25e5e2a65c96c972ac8f58a7c619722e65e2e45592e8f58af4778abafa8e57d47b7a7e172cb8f2aaa52d7ab89fcacef1dea3a7e38eaf21ac855b8c558ad5bbbc27d7256943211ae7185b956b977d650e2644d5254f89f25d6eb916e2653ead1ae41aad9a0e64fa429b156ef12e8f58a2caca8a9d92b6b9535142eed2a9aae622ad9a95)
(k 8 14 0x28ed7514949599aae4157972ed5597a924cd2fac89fe1c832ae534f04fa46c227d36525452932728aaacbd3b28b476b96114551ec2ef0e64a9634ed2f4fa6eb61dc8b146bd27e21e5e9da7dc61aeb14bc4d89bc3906af95955bbc77a544cdde4bd3b9a8ab23ce39fa7e9f31262a4a8a4d5499d8ef56e8e262ef25f35a7c64a2a92a39417192919ab1779751927922e424bc479deb128d7b25172aaa8e5869ea99675553b25f4f51c4fa8e9a961a79e70e5cc98d542f498a7d7253dc6a99e467ba84ac6455d7c5c957736084c59a4dd4ce32aaab9685c9575f4b4b09c6559595cd567e2e4a12b42adae285864dc844c97227d5a0e68355b341367d2850213e9b3989f1dd17142975c956b1156950ee20cab5ba8d172b))
(br 140
(br 92
(k 8 11 0x10e81504b148451936478d22c4a3073224d321458a09a5ca26ad726a5ba6c8f26a694fcec99845a5f2129ee529e9f9d9452b26ba9f2f1ca90cec6bcceae77091649574087d50d322642650e51a2e56505de20439a2c45957acb244091b4190a14a1a7a4d49ab0ec63bd2b2574914735a78552149128e6314658a669aa436b14390a6a8fa28bf0fa62a8ca4eb497a9ea398ca4aa27926a8f9d969514a29475106aac37da3c844892eef0712b4f248cd662bd)
(k 8 14 0x28246a14bd242484a3458bb23d2ac90959a84aa1477959317792f28d7a9924228a77959deb110225d7a485165fd3d2353e156bd08f5e88f45c859224cef055cc5454b96b1e526468b547af496a929da7d62d713b729164c52a2772105b9da5a4a4ee2753173cad622ae48692c34c417656b949522c9f2dcec6ba7698cb49093e93608ad09f60cd494a8b2b1167793e51e6a95b0c514ab95cc5329b12a4593e1164fcac58c84ef0ee2fdcea38ab4baf66228c870ee43d5c4285591667304995ed1c976182048b5594ec9077908ab23d7a4fac5ae91))
(br 148
(k 8 15 0x55421455a85495c94958d3c525725894928502459497784ca84a0b048b9deb14fcc42dcab2fd9a3253630e4bac45ca145c9936510a27d82315921368b27cc53127758cec4399a6489b58b9c4faa230cb926651cc67e27e76a1be9652c3572faac96e12f3bab898a8a9b73ac40ee8b9d89b7390ac929e27e76a1b495752453ea33b18725eae12f579d8aba6dceb1145aba9273a76c9262a4a76a1aacac35e5a5c8ad53d42524a7a8562121609936d5944b93e3250b3b29e306b29da842dd925890a19a6bd5d6513f3b50da49d9594ed4355959411695550ab9116c91866689f22d72a17189dacb69506634309b6684d9172b2569f9d91750941a49174ad92149514a395a2c56562a0a92e509b4ae7650a7d7325)
(br 144
(br 80
(k 7 11 0x149494a3969abcac13eb1326565cd4992ae464b2a324d5ac92b538a0cf5c72713d55972204b93c8a0ae6aa4944d64eb6cf51ed7102469532ac58525aca82b958b3454cb9958b99e8b4cad3d525c73b17a2e29a9a6d219a5ddcce7ac84d99b5317aab38d92173cab5471d6692494c91923272ad516264d6441cd57331)
(br 92
(k 8 16 0x17335d450a9e3d02306d65bc7422d1d116b132477216be3bd1d2c4c960ee7592b3412b2a0869204a0a3445b5450cd745b250a4f4354d63e9af2b3bd5cb49928ea6a38cf7ac8c94746496359958732ee860b1aca82f72b27992943729254c4566632b35c505ee44d0d165045bac5354fceca392719db0aaaa8951ccaf21cd7bb493f3127aa8cec5e6621c68622cd392d16fa50d6b16baaade3a5153b4f543a08ad891b48a727ee7310e64fd0e6abd)
(k 8 13 0x2a647a4455893479a4a1a7a23ed2892ae4ad434c6764c5cf590bd24dda28e49a44d76a8cf30c7739c93ac8d51aab0c76d226cc315b1d2622eaf65ab545158759b9959aa953a0d245153d276bcd0d1239c9dd0c73cc6b22f65e9df954744d986ed156989de71d6451c936a9da3beb35f50692c11564798123d55a28ad15a51a147727aa1d5d3b618a29574912b91149989ae254e522e767312b495022152a45a25360ee4c6a6a294939d1eb1095a484592b31738ee49a9c38c932f49522e62a304acc57a564acd069249aad222a73b24d9ac9)))
(br 152
(br 92
(k 8 12 0x9a902a11423dd593bd245a54524692245421029a9aaa9cec515634906d16ed248946a195a2c5954229f675d559a4bbc7b96225cee205494d5424ad494d6769f1322b499488318f66b28ea74b82da8a8b05b5148e3993e971561cd2e4f916915884b935c0a767327c792c44bafe7a2aca12649f28e5f8f251d6297978611549114e77e6c5a68e9ab5461a764bd3b4fc8e1e6ca29e9ebf0e64f92fdcaf223a813b547af9915d52faa9f546bd)
(k 8 12 0xbb2dc248f2ad284772862b4b72ac4da8e568b1aea18e75253652438df54519a4dd4e6a19a48d4ca4d14ab95a5455a8a126a32a69792a5189aaa3756267aab48af47697a25ebd22c4ea8aa9a55921ce7f2ca9d9ce9113e77cceb222c50a54a9a8a9f2f5325ecaf953a0a453351692c10915e961275533c8932842452a45cad92055b9ca1459534fcac73c5cefac88b3bc4e91e55a8a9f11660a5423d22bd4c8b4d6cd72d6bd3bc2d2915e8bdd7dded52565e9de6a8c98daacb38efacd4caf9ee65571b3d1692b1))
(k 7 11 0x6bc5cbd151b4cd455a8a4895530d3b4d8a1156a2d5572514b9116ab6bcac5192218771565ca10245a462e5ec945153b95a4b432b6a78959a84c95b598b89117eb95e829e76a4d3cb99cea4c5c28d72bd928e52f48b45d53a18acd242e54e4d52a2451629d3e778c35ecf45c88e99aab2e67a2d55771d0d8341))))))
(br 100
(br 74
(k 6 8 0x2ac4b55691a9c4e54995941257395266a51642d715a20d6e49d56cd26aa0a42a49535151b2ae626688caaca329e4e91)
(br 69
(k 8 17 0x184491e45b0b78d5a55728c9ea8628b518faf51713b8fc844c4963994945d47938a728aa39d8a3a0caba7cac28b5355c90a363291f3b8f8bd4d69e5144d68aa720c90a8a8fa186aa8a23519949dc90a8a2ad453548d51a0c4a545c794573a9e56af0972ae568b88d9092b047959dd5e14677242a793a1c36aae3fa2e2aea2abcbda8a972ae56cd11b579765591fa7893aaca371893c854e2ec47906af29e860c244a0cb9a4641a8cab26257a4e9d8d549caf2ae6a91a9e569123e5067a49e422bca328646a5c579564bd1c25ed631cd4578ee50ca656d7)
(k 8 13 0x2867a95aac47c8323ca793a1c4a49d5f8ab419295392747abcba88350cc5466721428f389514c8509b49593b38a8c41d5c4792f2142ae42e88d429323889f91eab126a7278a728cc6911274e8af9494112938d44a7c6453c9d722b61ce56af8b9dc49d0e1b4a310b575c91914e5195731488ab24e872aea2ae4918b89da9ca10aa318fed71aa5688f284972350ab9041c9c8d51893cacbb538551fd569190a044ae8a8d9565151e21455a5c546ca486a64653da091997a8d724aca291e7b24cab6b8a1a3c4654655ae447926509351c556d70d723d5651c9d22bd)))
(br 92
(br 144
(k 8 13 0x2a6a3cc491a8f3b2bf4515748d3e47d57d0962545795a4a155ca8c7d037d1479da8a12ba3c9c40cec42a4a2148d247425890345beaf447da6388a728e4e4ed360e34349c9da6d3e49d234592f45c98a56a122e91d255715e92a633b06d1e4914091659c7d6224e5b97f69cac93aa25bc7c4be56516d65e5499dab74328e97c657b5928a9d955a48abb723916e699e8b798c74ac94356c4beb25bcee4a156bea0444a776b0d35e963592de3e57cd7163590bd93a3f458c91d35d3b9ed046456d10b5711a4d96eaf524b49ae9da865729)
(br 156
(k 7 12 0x28458a62509b47696448a3e5089b3bc5c5944cd652995a7ea9acc12f9196eaf2849196f3b958772862e9f1624c94628e992c6aee513e2dd47356ca48cb78e89f2cddb49282508b1504a1b484c98541143aa8aa30ac68a2e6a3a2eae2bcb327c38d448ba3e1c6574311791a8e37a3519489234bc9da8aa7cad46bd)
(k 8 14 0x1328b93e29299235673d28e6b94223566214a3a76a1be9575944fcec60d26aa162a8ceca3d5ca1b48b3204e52aeaad24459663553ee3a187293f3b59458aaaa0d245993ea192ca423e81a0a3a5588151d59588b12a63b68e5d599204a9d76fa2dc6b9575915e4a54347b48b1aaa2e562843ce344d96e8f94251e93692934518a1428122d37571ca40a92918b850ac440a92cf24e4daaca48c6939365258a5259e99599530b357957245431709b50cbca49491bcb75792f54d2950cac9f84da04b394eb795ced3f3109155cc54c84a5328513258abc4be9ea2929a1a8f57958b127ce5159a38c1948d75654fa0ace922cb450b1acd0d3d29e14727ae842deca355c91a4d045264635d43156b3939652c48d95d1c95cbd7b19)))
(br 88
(k 8 14 0x52459d6455c2f51aa9d16573924e24e81a991d5644da87494e5aa2e6aad24b9aab594e68a28f275594335d4513647a8b3b92891276d7145a1aa25ba4eaf8fc845993b8e87d1dc40a843bc74a191650c7d285024fced36142b327dae544b750d5e35c5089f9d8b551692cd08b27e86af92ca43168e5b85ba8e76d4c9d3c92b11d5056f1b1aa8daac6ab1e76a8e2fd6f531265b8b7a9d169222cb8a43612ac315235325a47848a048fa99534e9e44e95654543a9964306a749ac89fcbc26d7e59a871709d2aeb25bcae721368ba2c95a542e9da4d94e47a7c48acd32067a6e568b12b4da86e50812de569f050cac49d0d366bace53311435155e48c4da5a5e88b57d1d299585993ed714159947123415ec9e922ac8f2b2a0d164319)
(br 80
(k 6 10 0x244af35ccd50c2f6b24ec4896b27a4cf4aca9227c954ccc42d88d488d73fce45993b4c53f2912b4d9492575948893af4c16b894b5c47a52af26e76354accd66321)
(k 8 14 0x2f46692748d2429d7a334d72bd4959d6448855c9d3b579af210a75e92a59ce4a297d5cd55ac96b54c4fb54ed566922aae51366ba04b32aa599ae9f9482f68a90922af26cd79ccac2f64e505398f9594a44f97b3995d0c156bd4484fb5692166244895ed642ac9f489126a8915e8692251b49a08148c31d15e6baf6733d15f5045592654d3e591e6b213eab2be8e91b54e82813b44fb56922549d9c8812aae512626d56b32564295a4ea7e53311ae9484d9af354a50253cd728b4113f2946847d2ba2abc578ab27d23275ec646695e3949527cbd15eb39ea8627c7f55c9ed16720e527d137d48d439481029ab15274895e10291515574dacc4da5e9389d95f7395a7c40a8a8da566213a55cac9a8cf30657450c5305662931b11ba4a457a95c9ca3a52244af9acc63299)))))))))
(br 133
(br 142
(br 104
(br 150
(k 7 14 0x1651535513254cd4225464788fadce74992b4fad471aca309629516a4a9574999322d5138eb228d432fd2b38ed62d4bb2fe6a12a44aace34a44492a692c44994e5192a812656e870a9d05518fa622a69f2acbfa1b348ca8625662354a99aa812aa4096e9aaae569b0b755ce3a18d91b35550e5617f491625fca45fab3518f8a91cd6527e62a5)
(br 144
(k 7 12 0x2ef3f4ec29cb7398d924d0e9d93f71d0c4a96a57d2243855a07b915681de5722dca52c37911e2955789448a1d5e5217f67a4cf455ed637ab257d3f30eafae757a1855ec2a9ab37d5ccb5afaacd7ece1cf7d5cc9fd7cfa1562dd1a588ad52b64bdaacac9fabe3bd174fd5fd38bea0aaad9caacfca1a575f398ef29d2bbd8ef57d174fcafa7f3b27e871727191e55a6d3f31)
(br 159
(k 8 12 0x297434ad4d4f4183577294330e5d4adbeaab1f4adb3592562d702c68a324557635817294b60d2457d55b397d57d55aca961728d9c775105a78d9a1aa6a5e34a9e059a604bda677536583310b52faa99c7752a7812d6ace363e554aab34bab066212b752ceb53946cd5657410faaa9912f76753cbede4336f7558f8efa48acc7cafd9c6c95266d5656156afde4afd9d559e96721ce72f699b0451a66cd146488e799aa4acb666214f4f9565f8b54db9c5aa66b731a6c85baacc15aa1c9e89edf5726aa52a9d5e8751)
(k 8 14 0x1414f4a7aa7314ec2b2a997341183499ea7757055d5e7aa08a75841befa52ab2ab35656161a7e3455b649ed5e862c2479ab4f9dd44b38ab2fca7a1a7617f6750d559e86c925554a55cac34f98d2c565724ee52246824a5415a8672622e553ac9e5636c8c6ca5412c669cc59a05cd067b671f4ac9b22e68294d0c0d55cdd565b39753669f31608bbac6bf2c3433bc566cf5f0a71dece2ad6e23d432aaa1e84beaf331739255fcb3d0d61bbd3cb397d1f567556561f49ed569e2ae8757a8ccc4c6be27b51524634d948a66bdcc6ce1763bd9ca8a9c556829e8cd3055198a92b7a7c6c47aaa538a4d9d55a785eb8c5a98266aa34f9e8a9d449ed6416eabb3866495b99c759a9d05498f973555590bdb39598f8d9aad04aad265727))))
(br 96
(br 152
(k 7 13 0x1354cae4265724d5566d0ab429535860a9a89b62885314d54d62e2cea726c3edd5054d6428127e1ab3f959693649181842dd535416428b18a26ab96b88735cafa7f432674f418c54d5362674f59d4e9f069266ca26e0a2e51b5ec94a365cccd8a25c41a1cb926daa5466aa915a538fabd0a919a96a663629c9b2a5aa2c5653352116eaccb6a695)
(br 143
(k 7 11 0x4f5351815397745286abcb4538e54089fcad162d33f49d2d54ca422eb258b64a9972a884c94ee52f4952a64e1865d94ee5a282eeb25f9626b99b5396853d9a5cadc5a97256b0c95af6a9aacbb29e9dafe7f41)
(br 158
(k 7 14 0x57ce32fc2fce3b49035c8a72fe93672925cb5c2f5565cd0c2565397eab29e4d4b4aa3595397eb938ece0b54f916b96b95910ac4ab2b9a184f916b938d8b410e522c73a769f5c85397f670a7aba96a889f2f66743559c6394bda2c644ac49a9ece6293f5168650cd74594548435cac9b35c95a9d3f29)
(k 8 16 0xa2a9a9dd5ca6a775f1494495214d53d5d5fc59f42f67e9da8b671496aa8a2b2d5a9972d72be2e42dd3555ac2a2b9cb7cecbdb38a99ccb96b94516e539cc9da92b938d8b412d22e553a0a921ae9f1c6a99e6b22144b936b511626cd74fd164258b643146b98a71224a2e156d586d25b454d954918a29cfae70a72a4fa62ceefa59cd727ec5a0ca42e559ab89f254bd14e5eb968a2aea7d1472d2e5214e6bd5ca2d3c71d2e6a354b916753d167652c9da975f2ea6bd5e5a0fa62cac57d57b0adad716e4193652dae1535145ca2cad355f86d354bb156a5d5d4f6709b729592de565d5459ad3e67190ab2e6be2e5971e455b9eae2e67e1ceab266b9a09532ad45564b16c829c99aadce9ddf5419493b4d5451561f49173855b95034284db951715735498b16c8b15eccc52cb1abcb63212e5bcfdc743))))
(br 108
(br 152
(k 7 16 0x1534f0f7a88f7a58a6aaa7958d5199943908ad0e7a7dd67e1ef4b1de8bccc2b3755ad43a7cfc4dc86fa29f3317aa4d4521c589b8dae419a58a7cb8a8e7e55642e3236a8a963167f2914a42935488bd30d061465b9215c9768b2f49f568bd30cbb478ef27ca94daac4ae422ee92534852655246d339295959d71524bdb29212a52d1f4a7a7f59aa8a91775950e6a25b5952d8b53)
(br 149
(k 8 15 0x54a0c3d877399069f145546ceb7a7e97167554c55ca6c59cd755572ab0aaa9ea9adc2e70ac8aab6ba082cf455d56e5aa042dd0250d4b25054d6f996b5039110355a8b342e6822a6892e502544e2488314b940dc45cd445cd04917b85ca04913cd645c9525685ca16ea0815c8fa9f1495c9493ea5c9b5a82b6cf414b4b7dce8a57cafd9c5e9867d2a2c2adaa4d0d4a2045e943a0a9aa9adc5b9876b0ad3ad642ad2954e9a2e4732aeea56a96ab2108b5b85b5cd5f4f80d75550d725b5cd5f4d892ae471ab494aa69b4b95955ac451529ab9294859b2836f0b2a9282afd66ce49cacad33f4b63e33ccd30cc294fb795249eb2b917294a6eaa2948133c94b0c53eaab93e8acd058aa3)
(k 8 15 0x25296cfc90cec588c59f9595466a57e7699d3c9495948857d633de8b49565620ee4d95ad738c5c9366b9525e9de9ad3e8214b56b5ce326677a929ad3ea3250d7998d738e76097479576f4a54538e9652c499de9acce9f1914fa08a39a8a8aa64e20a116b730cab668568d6a951963410b9a08a348963491572b461a06e22e4c3a092258d64718bd2d69daa69e5bca95655b519f95919a51d055117a54ac65b1f2962e6a29d94b5666a173732242aeb92ed163caa2ad22ee390856572949e5635466629e56d64b1544a7bbc2e4c34b8972ad4b5bb8e7e38ca8b354b2c65b43)))
(br 84
(br 152
(k 7 12 0xb3967a98bf2f367a7c6c5f949a7d2c2c522529365654b5cccc59cf7a797e958bf2e4a9ab29b2768fa9652295633f0ad9f89b244815c851b149b58b34288d55274227ea3245334092529535356b22672b524699573f948ef8c9330b7a7c6d3f58d44254a53dc9f58cb45c95ad38b129d2b35dee14f2bbd8b92ad3f21)
(k 8 13 0x9d9ef57157a1a775126a1ab4f9dd2c16375544d39597d24e769a862a044ad855118b4172d14566d2a2aa228a811628f2acfa28751277415c88129e8f29eab2e5221730355c9317e82ced373311e55828e8a8123cab3e862a048f286ab4388f2ad372d2ca9d94f25b4945e321634f49c66cb4b8949a88bf588cd2e6833f8f8a8ccca4a9f1b19aaccb4a7cfdde55c58d1426c85ab9cf332e2526a258a833f95ca42245c95a5fad49fa185e99b5757d6f13b2f4d76710e938bf4dd5443a764dd0c55f6626cc24ab5c224b55f8b92ada6204a55e9f65721))
(br 88
(k 8 15 0xd52b6bf3b4fc204a52dece6baaa0d7671f44bb5c5ed557227f57ac8a8d5ca69aa7d2aed71579697b55a4cacaa8bf4487127f1b584e3224719aa55ac269b496b2dc818bf9da95721c65fe2c6a97f671de5397e8f16ad7a4cf4718e33c8ef2af2ba4903ac88b5244fcecbd5cd0c296777296a14628cab6696b3f49e3e3bc9f10e4b9de395214593eb71ca50d9a5aa045a96172a967614528aaab34e5959dc5a55595a869ecec9396a14b4549dcb1fab8486768fb344093eb54984bd4d573944fd0e5b290bd9296b1de8ba3cbba2933267695447ba67455a85dd1475254a496b95ad481a92959e65b1910324d1f40a92204935e8a59753cda4102d529676355555ad7ab95641b5aa1b55aa6d26420993aaaa2ecb730d2a6d075aa98a2054a79968b4ab29491f5ca0449a3e6d4859b31)
(br 76
(k 7 11 0x205611caa2ad7410d372d449a8409d48ba5677a153566cc4a8a96146b9998b92a2a0902bd2a2a0a168a4cc5ed449a9494d4816295a4d48124d7b45488a4a52a2a04ba8e5255352f68b4117b51172559c618c9f17e812f68a915a961143439362aee21e6c28117a5ad4455cc65b19)
(k 8 15 0x55cac9ef5152c4d947331514085ea045ed050b452aea589f9987297b33a888d2f42f6a262a068a91266394e220522a0aa2b50ef2d68a728e5256aba76cd40ac251418655a15ca5ada68213f66a7cef2b2a5943669a6e5a8ca438c1a541abb5f0a3bcd76a842922bd5f8acd5d6f57c9d8a78189f0ef574ec40ab3032f4d7672aeb7abe5cd5fb39f4b7abe5452757d3f739692decd39eae2dca55ed54296765e89f0f6a7abb5e5638cbf14a5bb5cab8faaa9576bcac59e7635d17ab8d52fe7eefa48afaaf3b2ae9fd24546ce396be2aa7919a8b396ae2f67f2b1678188b394e714b03ab9579d84fadca55ecf45eb8e872117a9a8bf2a27793b7bd9d171024f95352e762ae9250d7b3f06ba9676546925ad7b5f9089f0a35b9564fa044d89122d56518914f9d59b31)))))))
(br 140
(br 107
(br 150
(k 7 12 0xad13d5694544b24d91569dab2a2aa4a1aaeac943a58aca8aa9909c428a9d6489de05455655228a614cd844e89d6494b6c9811f545257595496d565451f533511926c8bd46d6151532515533113653844d6531548a72a6366049edae8a265354e88b112a927e52c1236a291e32559369f211e7f20697274ee2563ba5c9924c5aa3d7a112932560f8c23ba6cab5493b5a4774f53eb1)
(br 153
(k 8 13 0x354a4ab2b5149a8d9459e92ac84996eacaa6d225349595b25656a17b4940cd0ad240eef4f1df63566a325236b791bc096f2ad296c82c6fab7a760623685252b511e8da52c5a49412369130531b28ab4a6af5d28e566aea78f7a5831db54f5665e2d4c15f93b566433517a304b55c9212065ead5aa126ef1dc9f4e9573d13e24cab5e84e9a660d9c34ba7b3bde9645ca4a76a91522ad225aaf57e505594a45b57aa49416cdac4e97aa49414a5b29da3d624ed65565772775f53e7b45)
(br 144
(k 8 13 0xa3a87611aa5c85ca7b4351e8b5f2375d17359276988b9ac96d564acb54a3c6c9eae4c7ad14b8d935b08a3a0aafaeb61126d59895f5254b51d434f6ee116d5ace5c324893655a324895e8c94896a2d2ab46cd5548750c2505126cd153528ea1ad2abcf57381048ced318d89724ca96a858d654d4f57279041d9d97bd97756545b993dc596f0da34e93472ea4f6a35f9d91728e8b9b477a2e83524a8d7e961e4649728b5445cbde868f)
(k 8 14 0xa8ae54528a24cc9566965653ba7848a835f2a2a2d3e87250d55bd0504d12f6b5c91e87a59612af45ac860ae67a28b4f5fcd4515621825aa1ca2ac6b221c9726d7f2b2ba544a9274a8a3ec25c84ee04a7a8f6b143a7a8e8fa2cc449a8e2748fae85a66a97dbd614a69640cbd25e94d245ca5255caea225c9b2522f6d76710f4f13a5a9b2429265ed0c59e6b4b26a4d5255ed1e8a28a539365a48d55cac6098a5e96b35abbdc2056b3269e4f68e29aa2d9c5b8f6558b7418b7b7d2c4dcbc4d9495b9574f77855aa2911691fd4e5bb04a5a76a3d143052e489454cad57a4ed3109720caba5a5eef1315ed74a3a9aaea8b4913b5168e97cd5531b))))
(br 97
(br 167
(k 6 9 0x2ce772cebba1d5751cb5aeeaba8e256928c1949f54372d147689b21eee26c7721ece2fe8e5bc6c5593e4d945364ee1deee1deae1626715e8e4c4c12525c8ef575253b3656f33)
(br 162
(k 8 13 0x5fced4b26659d5ba5890d24bda1c5c25d175dc72ca4c4aeb81ad8872eeb3a5c94976b79da871f192ac8bf1dece2cebf50d2e50ca1cce2f5f27a9da864f63e5955995965364c59a8544fb212c4b29733ed6441a0672d9cc552ed647d435d84cd05513052d94d5c8f97e2caaca6b672b31f09d5c96e5e9465f2ce5ceb29edf4396b2adc08ef13b5f9c7670ef5e9b281a775b5cc4191b4c98b1f4794b0975ed9d3db58bd47d7747)
(k 8 14 0x13513da3a5eafc6c1572a304b12d4d955ca33eb022537918b2668ea4c7c949f48fb6cb426d7e22e8f2fe873312e22ca328697afa3e2d272a572f57f0e2e4d5584a6c6d0352d33b391f5b8bf169a6a6b2152d031aa2c5c72d4ce8e2529f26c96b8d2b24343abcec4d5721057557f26bda9656c5ecbd5f8d96745d478188b92f5f51e6645c4bd7c559c74796cc45ab0e2dd479d8ab2e4d5586ae3045aac692316d52569da8f7d5860655cabb54648ab6089d58b8cabd8416a7d6087d4c963299686a8c14b6c255e52ef151ab961a3cacab8c1a4d0e6759)))
(br 77
(br 152
(k 7 12 0x36551073c3a56a382e6be732be9f9d93b499454d5b321093364e7b3a764eebe594d997849a766cbbcaeb469f1b172648ab27d8225767157172a24d54d5de8b4f5f858d158b0313a27d82549174985f957675dd471574f8194753e76515b33305f93f2117ef93bc6a93a55caebe8b845a66a72eca312b5fd14a2aac62b8e8f2d)
(br 157
(k 8 15 0x39c34453b9ce60db5751c845fc0c4b96e6ed635fc6c07da325d4e1531b5bd7f330d13b8e725d6e4f99e4b5032cf1b28ca3ccd7f8b2ae40d324850346ebe29cbf99de45a9c6ad97ebc9570cf72d153314e5fc0c5b9762d57f1bb391c2d45d97f458d85dd1436a936f55e4228abf818a2d7c9728abf99867ac4b72ec549226a93abf1aab5099439622ee42c1ce868adcb5304bb12996a8abfc5896d7c5fa9f331525153560a66f27d1aa5353d2af355c8a727e061cf5f20672d5e8a57d2f55e5b432664cd2d728a3aaf454cd2d9a92d9582397ea728c9f81b143b90ebb95f4b8bb28e8e27dce8f)
(k 7 15 0xa1d5ca4a9a9ac84428ef3313392a7a9ac0c55e56a3a6662cb5dd46d2651726b1b51c2d6bfa49b33328e47b38bea932b6293351d1e14d4a6ceb7bdc81c5c1b3212c64a99d7c9aa5357a1d143666658d6b8d843c0c729334d60647a193340d8a4a5354cd1f4f)))
(br 92
(br 162
(br 71
(k 6 13 0x20d4b4ec645652d4d6b9907472764ecc54c68f5b2cebba2ea3bbc46e764eeb6bf24223669c86763968f1f17a549f2326924cd29728bf9ad3c40d4e29c9f3991658d5122ce55597743)
(br 93
(k 4 7 0x1733ea62a70fa98afd43143909cb1f)
(br 148
(k 5 6 0xa7bbca597ea9163331164f9f250e92f7192a88c5a0873a6582e5)
(br 181
(k 7 17 0xbe77d5d6f51d414f5330a314e4f89fc5b3e7317c739ca81a1e569e8ef2fcbba9e669a9414cd3523d9cb7a8ea785b93e73316cf97c8753ece9a8a31466990695a9cbf3be667d0b1bea929a8519a641a56a799b14b7a9e9e8b3abea720e669ad0c29e77d9d1751e063bd439997b27e4331)
(k 8 17 0x143afa9e8f959a3a9c77a8c98a3e20e86bf26a9f16e51965174f72b38b2f8f74f4a3399412873523f5915b47439474945ecf533bb95f505474d69e192a09aa53e6ba110a4688523447b38acd9cfa8fa86891ca608e53093344d9428e6a47d31a0b64accf49e90e5b93e51b1442243472fa51ecabd28e9da6698be4204c5be96e17d4fa3d044c9ab590a39d8e646ce543a9f3526808f674c54347d2e43afc7b943afa9ea394750e3ea70d6324bd95a8c9a8de9f31e0455d4f4f87753d57242835b843d9c589f5315591b2b26accd474ec4291ca7a56418f6c507b28e7699a8ead88755d4795a9e7d256a3cc54e0a39da8f213963e1024390aa713e4cd4e5ba0c9e962aba185f21ca8a7a4ea0c7b276a4a6a90a8d7ee7)))))
(k 8 14 0x1cc8b77adcb49225aa9c4d5825aafca088fb08badf45be925ad1c73ade9a28e64b54bf50e7a1d45fa873d11ed99ac8492a7a9ac0c5b81ecd368c763055f25d4b35d9d4e1525a983675fccca58e7216a24f535818751493c922b15442d5aa58d353590929584bbac69dafca38fa494ed4d6ce62cac9ebbc55a8e569da39d0392a6a5f4d59ed0e675915158e4a9e8a352c5fd8e6a1254f6875155c94a5f4b7b88329b1f29a7d2925d96ec52529da7a8f8d8830a72fe4a768c19a9f47b9af298d3394ed4f71628c729b36762d068f0b147a56c50b74193e394ed4f53547d0e674f2a22658252c6cc6c9e9b3219a9da15242a6a4d49d9ced5bac869b31))
(k 7 12 0x1514cc2878b8183990e8357c82e2e4259d2b50d4f14e5fa565969f7d99aac52d5d546060c9a8dd451aac64a3e4299d845e93bbab8ca690a575754a8851d495b2a6a40d3562c6c518c93045493e5195abd31702315735945193ebd366d628c64a9c51a3655afdce13e51af453946c90b1beac656afc5ea2e9ab151e2cf1b3dca1c857745)))))
(br 118
(br 144
(br 147
(k 7 11 0xacab45ba6c56937314f42f6ce2acd79e8c12f4a198a9ca4957afae655cbd504409ab73a2864953812953f558b727cc0aac54a44a515a549565a96e60a6ea72b2b2ab9aa106a72dea6153812cea9a3ca52b2b4aa73f55c7c23d56508b14a8a111254942ab29ca3488c14393d4c536e3)
(br 82
(k 7 9 0x4c4bd8e74913ba9a367912b4093eb51129128a9da62276bd5b91f1463bc95316184dd0d76d924a2567a4f6daac8912ecbd236b7988acd7c92a7b331a6a8a7f499da8492ab235cb527c5f97a5ba268a23eb4a048f46e76a9)
(k 8 13 0x25c9f2dc1cd2e5b84592f8123d56254892a67953b242247912ac91024aafd2e27c631e48f3f93d5aac45a8b52051b354f22f4b547a849286496e8b9d8a9aaeb21dd531028d98c8fa2aa4a1a7a23eda23c95292ad0955896e5aa5ca39d86ad24b6b244fb04b1366621121b4d92d692b114946a7ac115a55946c9a2822d42e323c4792c589dca1a4a98da42ae56a3acb0c509521348f15654a5c49a9d925a96d14344889bc9933b193450a192a562d63f59618a12a6719e55912b40d1f24d562acbb508a124d4e51b266291142c89492c4a72ace64496a0dc795b97e5b45591f59112a4d158615fa092253c94a2a4a71d246498250cf4524a96a8a952489408b739cae763dc7327c792b23ca92c10d2a10f215691307222935f4bce6c912a4fb66629b)))
(k 8 14 0x29214561b668298c7ca0a7a2f6632712726d522b35151682324589735198836e6422e8abd4d429f7558e6658cab54e4e50e961eeb14c561a2d248da962a4a9a569f938ef54d2ba2d046655393943a585da7c48962a99985daa549a2d642a692515dead93528a5cd269ea197357d5595d45b325162a889b938a2cad862744eb0c5493a9b15961936c1a0879274c30f24ea6c124d5a4992ac93254cf24eac4515864f55927d36c198858ac260d148fd042c6575109d18652aae562963f591ee54eb2a5cc5b32d))
(br 130
(br 147
(k 8 14 0x51a8e9fd4ca99539faac6895a575672d74f5b67f290b5d3cad9491e53d3a54456ca456df5562eca329cac952aba9cd42de7e30516bd856ade5253c8b4fcc5d9d56335b1122a90c13355759a9d042c5165497a728c93045eb66e65469e2b2c13255b4516328b6754ee654c3591eab688d52f7592a55a2eaa6aaca318677152830c3a28c3a8a3c509ce9ba78bd2a2a1156484d153cad4894b1f53921255651516051f90a84a2aa66aaf5af311516a8a0d9d562eca31fcba97547906aba98a915242942910892b52252c7d4e2aca31dc831522adb28f29c2a5a29aa6e9e30cb72048b1629f2a2bd6bc94608c14394a56522294870f950a4452c7d4e39455d446194e4db0455df26ad169e10b452babd4d5af3d)
(br 146
(k 8 13 0x46c8f54c71b649d1495892268a42a9048c6d3354851b247b91b44afca0a5ebb2de429b0ea51c9332562146a9aad4a5d5334d8c6b244894ab12429993352936a9b4894aa49d142549771cca9ac3034cd922a4c958a4481854aae669ba8cc45b99250864a5c7f2925e992915893a2c448b26a2314bd2ddb2d715d5453a8d85b92e9d0b7a7b66662bf312ce5bcecb3abf5990b0caca82ae9433dea254cab3de962a4d18d931236459a73b156a9d6642192bf236a9a6e66cd)
(br 148
(k 8 14 0x13b0ef3e6db41156b3ab622c51bbc56be6db3f0a95697e2a5134526ab18b79dab215a8b3be8ac314190a8ad70d94867620c99a2850a64c59fa949da82313915b4a51cac39f861ac4c126a52aa68a2ce62cfcb299b52eaf3377d3c22e424842fd534530d4a485ae28aa528ac335ddf491539dab26259d5b4c39f88b2a4e5a28932fc9f15ab0b5c5093e9fa66a2b0c9da8a9fa66a57784bb34acb0c66cfcb88cda88cd295634571d0c4e89fb0d8213ec1a2cf4304a9a8a8a0d3b2959b6b3460aa37b182588cd6893e26ca554da44c962649424e952a31de4f9491cecd29553459f8bf2cea7a6cc329250a966731)
(br 143
(k 8 13 0x9d2ad53187414f4a98ab0a6ddd63488bf2ad9a6bd4ea331292a8a7a276cd30e831b26a54e8215555aa76d6b953156619af41ac86aaa6d715dba84ad9d6fa491ea9a94479aac39d8a8951baa9a9130c51d22e30cd2948735e8eadaac5e4b1459a66096d534a5106cd35ea35398c84588e348552156adb5455b8d53a88d5608a7d445676e56507212b29d8e354e9f410e3558bf2aea731668a32ac7726a54521364c1aca1c23d569709771a36b76186cd649dc853d13a2accd2a5c6316a73152cfc2254a2a7492a45493331589512c456a2415b512c54a245874913a909899fcc5921126b9874127f31608a527671a24c8af6485137353db345)
(k 8 15 0x58d157355c479ab3b186515a162d9ae30a52b2c32a24fd6254d146196ed777d24689525a4a90cecd9265d555648d1306d239eb24dc68a928aa9b046895250984565824dbc848b244fa3cacd4cab38c1f4d14898250ed460de4ea276a52b42fd22bd344568c340d730ab515aac4d25225eb2454eb22f592c12b25ccbd6496da4a844d8e3bd9532adee26d3ea9a88d7095ab29cc117e539c66b8d738c6b9c7ab29cc123dec498d726c286be36d846bd4d02a28a9a8b494cd1e26d56f729256d4e15a68a9e866b9c6730cea19523e8e3499535154a5ba7d633102f68ac9a4a831b)))))
(br 114
(br 144
(br 172
(k 7 12 0x1733b276e33bc498a79dd6c718b16483ba76c34a461972c9295df492762c5512ad4519b539298b525c743112a88e7285622b6a150d6724b6957cb0dce9a334c39687d2e6ab9cf6750e8a14a8925a2e5ceb14a6ab2b)
(k 8 15 0x64b8c56e365caa71f282a6cac5cb7a1733d547224493f430a1c2ade525353e89a9cc58a2cbb2dc53a7e8634c9323e95a8ca1a7ca1a56b7668ef12a4b9471f12a4b9472b50d865a5731dc4fbbc8d9025ca52a7528a114eadc9451d57368b9baabf430daafcac2848d2969b494dcec59c8f285559e897d9c6092a71cf54e59c2e54e4d93d55a847d17250593559584ab0cbb0fe4aa3c3ea9e3f27112286bd488aacad3d14b431a655955ba866be4daafa242259a5298619a8936ca430e5349588ab24e9111f244a4a548f5895651b0c524e6c889344a6c95a6ac4ac2a56480a5b3cac52cf67673a93850912963f17256294a32dcbb8fdbc2f54e14b7338e3ea48bd3e529959f439d1f6499a2567352c41a92afa2c5593e915ed0d7229c4a586669734317294cac5f5925ecf44b54b94d258345))
(k 8 13 0x1432756c9399b1f50c4eea649d566047d55543a2cac30d672cb43554a19592f28e3e151accad1f9ecd4668a32c58647e864fca4d153b9585cd056128ab19eca45a9a6488b728a5ba8ebd5c9274d896d65472c27112b58a0428d034129e51d7a5653551e929da3e91618a95645a562b924e2b2792257246d24549125664e564aca86811d57351688a7a4e9b16956562516e24eec2b92b2b8ac248b0d5113d28d274d8a928c41adcab6691b49c5ed157247d2d4ed874128a1623ca6e4e5454111e55946916188da4e914cc23d223ed157349649430b1a2c7c56562549933b2a25a54b546b24ad4353e8a10aa79d86496f458f94554692b90b9a2a920b9739debbadf454ce769b15150692515339db0e5325))
(br 148
(k 8 15 0x51cd461d344fd336666a9eb344d52735e9a9ec84108cd56a9b5127e47d6555e9ea4d744094a5a8c3214ef50d3dab838a14a9546ca29b3150d256cd142666aa68a6c7e9e29f4d27745959631b2b2d3545a18a9ceca7ccd459284ec8552c84cd5167b692769893b4f6ae4ec9daa4d91b2b2a76cd8d8d7908ab9b34f19b314ee6629ed94ec7bd5e8b550ba4692758d4517492a8a81be86cd5d4f50b6510b55494abd1466a4eb55b91f2fcd716e5a9765fa6d260752159a9e8cdaed9455d9b5529e93ad4abd16d74129e0a927666d716345928d7284aeced49988cd5167a302c7b656552557a1d2c5052758d9a6b8efa48c32dacd15a5fbbc52b8e8626cc3162cd0cd4eda25094958a967b2d)
(br 154
(br 146
(k 6 10 0x266916842fd23794f44d8c35092230cbb09e95add4ad912748946b0ab2b4851b0c99addb29d169ba906998b72edb2576ca20d334eaa429299a94b4aaa9b9d93b2b251c7c95a864eb5)
(br 149
(k 7 11 0x6cd3ca9956f729eac8d77bd5c55d3b4e9574ed9a2a6b72b4a9aadb22b4b72e55228c7d59ca15ac9c36557526d6505695ccb5c08a4df453dcd4b4511f35d55a894335e8268861d64a350cb4b39425beb259e8a5569f33)
(k 8 14 0x14f28a9d9c74312e5b8a79789119549d14d9b386c9433f2762b5b250d9c9d9426cd1e422dce311e4d9324fd3c6cd24274a9aea42a193cc46c8872bb6d58d9a6185aafccd9d95b5546b9877319a6bdb4546f630d6b5914eb4cee422aea3b342e6b6a9cc45fd8c3b97f592aeae957a8d3e06565632b2c32a6d7968a0ab44850ebf05decd0e61cc42e50e2fc36575c1a86e361d64ba933631675faab3b2ce5baaf4f9f8abadc525761726f5b94f9b61c2e5862e56e5194e8312a5b8b93557d6184add57653dcca989d2a6ce5ccad908b54852a2b296ab59a5ed6351aae4f1f27e13b51172cd9388fdccab9432717235d436d1c6a585d5ec9fb9cee433d)))
(br 146
(br 162
(k 8 14 0x5f8a7a1ae44f97ed70cf589725a8935fa6c93a9e5ce8ec30b521e4e2dc98afd361564eafc58addae2f444ad44b5025ba8eb1618afa044ed642c502274b1aca8f3b0b1a3af440ab24296b495ce04969aa5a94f11264a8ebd0a364986d9be93d186892c48a2f4b12f86f1628132559a49268f2622a4bd25ab16b85ea76a918d5e4c244a14a0ad5722d4b161d541268f26e9e293675389b4c57e2629b30cb9a1aecac8bf28d225541135520e2cac973ad94724d2faadd4448bd498bd6ca0c6c8ef449899ed7e4240d2d267791a74912359276afa8e2a444a46b3810779d8b581a5a49ec454d592e75b556ea40d2d366bf21588b3d4c6c8b1ada675f17e5ecbd47988932f4a795f39abad91269da7446aa6c2a5)
(br 90
(k 7 11 0xa58a3a3cb53328ea1a8299d8cb4d3c4ba8e1f48928449a3c8d9c64b533486a6a75284394f7f2b36928d534dcec50434cea44c84a1d2ca1cceb252ca5da4a6a83219d94b1ef69a7ae4bc8fa2ad1e54d41b385ca85679593b51d418f8bad64bad049593620c9bb391e8fda69f27)
(br 84
(k 7 11 0x2a72d17a5bccc99d8cbdaca5f96f59266a5d3c6a88b2aea6163215752253ccf266bb2fd362434753d332bb4352cc4ae9ae24251a66c914ebb2fd362ecbd146649765ed7d8b4cd4b3b2f6244a12e93e30852ced1226765276d2b9159506f24496258d1b275b2276d723c9592fa7a851fb48b15354b14f334bcafd1c71ceeba35e5b27)
(br 78
(k 6 11 0x54d2f50c61dcd5f1ef4b14b488b3a46771b0d730eca59d6952e77330d729d429d9698fc9c30d2713f8d3f861d64a5b48a530e66262a530d472d0c933d6229439a9eb128d864b51b49d332956ed9)
(k 8 14 0x1434cc8fcf44996e172bda3973a1933a98a3af573a5cc417256e850214e519e4baa3cbb64926584b0abb5f52e8e4f4a9d74ad95b30d854b3b102a3992528a75e8bd4ed2b29d4254e3f2717534ef6244bb2fdee2ecb94f8b92ecbf216f230d271164890a23cbb9d88b8fae4a544822d72a99566d2a622c8f2ad538197522e3e49a4563590815693149cc335d62508449429b294c2143312a6d72d251c9c23ede71a36c31c649e3640a94f21866bab4478b755902a126224902a542cb49988dadd4a2dcbb4d8ad2ac53d1ebd133a9addae2c4bd2ee7627c58a445193e1475351d6ea529e8716228d6e5da6e4e53ca5b8c52e8e4ceea45ac7611424dc6cb4a4e51aad86d9)))))
(br 152
(br 162
(k 8 14 0x25c97a964b90f77136ad97ef70bf52e9e9fadc274a957d7e7b848a965ea71c62f57e29c97abea6f5cee2a45e9922fca75da445f9769b17ec3ca903524bd5c8549ab4f2fea767155b08912a454d94b12757e55449d94adcb448d253617a2e6cb7d17b5f5567b1714a1b4cd5895259d2f51e062b72d5cd262c2a56c9a71c6ae92f53dec731ae9f5ec849f98b5b55b29e8e5ad5b29b671ee9e96b50ece2876781d9442d24429334fca5488d754af6fa40c2650a54af549366aa17e9d4b413a6794e85b3d9426acabd16ed9a08a997253d1d2fb9cacbaa7a2a56b46ece59ebe19367a096b294bbb997338c2c6e6d79692b2e6d72c2a6d3db22e4c329471d3c6197252cac6c8fe58b5c5c94aa75e897dcd4b4b45d6ceaf8bd63cc925ea5b9a96913669327)
(br 170
(k 7 14 0xd726ca9956719fc8fa8c6bccc284ea9e8ae9d4955887d40cb12f495102a514dc6a7aa13089b15a7525440a94f269da13424d172294bdda9d4188ff3d1722e57a56d449f42c84bda429991bb091f162612433d28d562b48fac48faaea61467514647d564ca1572cd14a2f6a7e34c2b28d7254a55888ddec26cba7b93f214cea2a90a9cad1f5589b47d1e485c61876721c52ade36d9)
(br 174
(k 8 15 0x93d04909231b29ae35849924e49c93e2d568d8c371a14718e3d8b3a25ac5a664eebfb1674e22455a13a54c6d325cec21c7b1674366dacc94e38d22ad5848da4e99d289393b7d056ec52299a431b24ee3586eaa50ea34c859e85ce3e2ed265ec8527216a223ebf146c32768faed3a1765ed449d54b546357b5f99a2fccd2a7031225ea833f4b63e13b7d355ab17eace553d17a69d4e2e2fb4f27a5194166c7ca735e4f65)
(k 8 13 0x4dd4cad95621c9b71dd4a4959559b9372c4d454956457ea2ace56a60e64fa8dc6a51592fdc62fc5f9567b8abc8b34bfad759a9d945e854d464226e664ac872949b51b5452d8d3fa6624ea5518ab2beaddd4508c92850a5cd4b48b546a97254d5f55a96425f455a945cb16b0a5b656695f52d2d23fa52e6afdd45cd224eb56a33d2b25c8a7dae36718d915230ccdc5aacb91eebda9f1b2f64fa9ee3428d92ac366fa30ed65bc6cac9265be552a4f44ecb42f5223dd53516a8d92a6cd546cb4d))))
(br 150
(k 8 14 0x51c7195a5fa9aa0a8f591412b73f5595958ea6cd13a2ad53a6a82d70cdb9866d4e82a69791576d9fc9c6b95322e354e3a38e32acd5abb0ca9b5eb21ab69564a9d04a3ab34d4fe4e35ca11ae2853652b54438a152b8c6b942aad4e761376b24f812deb6981b98619376b24f812b2a5c59f4b5ade55ee6296b62970a5aedad70a526deec1ab25bd3f55cbf55a2cac5f9de2aee31638bac8a12b31f938efa282c68a6a9572b47daf491732fe8a7185593a5d4b12fea6d71561576da9b363e3549d15626caba9b34294d7b78c3abcec26dee9faaf4595d0c56586486769392713e6199a2c64f8b5584d8b12854b2714b3b7185f96ea4933b8aa37758c58d6452aeeabcec2dcb13995955b36a614a64c846697a4e8d5649335113a668ba2249f287b13889d4cac68b3d)
(k 8 14 0x365572d65b99a6bdb4b9cec2c6aeb4961afae75914d51c58a84d9acd54b3b0a35cc094ba11af5b3b9855b60628ec30e36d5e86cd9cd7a0959316b3e04c5acf6b296e60b5c9d9d6f51c52b645c94a61af4529aea398b2ea6ab0ed757aad14c8885255122b2cd4eca38b7a0ad3275a8439874135c173759f8d7a0d66aa504bd96ab4a833baec7c5b59a1b2c3334b9ac9599d855aa62ad536bdb48fa066b93f284d96195366d66aa5653bae85eae655eab2ba2d0ca3893286e654e3e57d4d54eae2be48a94cdb694747c3557a50dcc29cd76ad5e4e38c851c6951225c89164926d50c32edaa5c9432fd7352ea6a59d94740c62d67b58d7a9a8f5727635d435eaaf5f14a81866ae4c92c6af551a74b2f2b0b1274462214912ef6e55f0666dce8b3d)))))))))))
(br 139
(br 129
(br 140
(br 77
(k 6 9 0x2bcb92b7571595889d9baaf3d143558afadd1c24eca9e9594f66e4c53daba8e5643acc6b6c50c95793e30c9f9b89d13a5ec0f6717cac9d57e2c493275ae30247abc9f30eb733)
(br 173
(k 6 10 0x834cc9f2cc275222d3633d5664fcc452d064f9771374d6976359ae459862accf6af17e8f8b1a62274c5ac97e1fe3e6b09d9b9ed1e2046293b3527b5930247d1d66c3)
(k 8 13 0x4e8c54189d49afc2e686d309d489ae162971dd72b31666ba7c51d5e15e49d1dae7b18a9e8d9b18a2b64c548ebe364f74f68650cb3ab94317257accd7b5a2c24e424a8b94383e9345cb448e9736b3589d1923249a2e6d71f418b5d1c3555e61ccc5c9873710e57d0d1e1a260a441236358ae4a3b0d660b9ab935a196359e6f1f126474b93989d2f9865048fd154950d5f330ad60ab25ae8a5ad5750e633d5faaca4ada6a8d9b09334f6de127334f7163153db98c324ece4f45668e62dcc51e7224e4a5167b675993d18a24c41aae669ed9d7e2b29cae4b2af2d9125b2b1451526474b92bd573328b3da189327a9f23c6488f2ce8eacb0c6cbd43066a565623253a27cb362ae66f4b)))
(br 142
(k 7 13 0x7ccf4aba673127a7698b7327a4d9524c446cf6da62d9cb59161ac8d11e3b56d5f860a1d06a94d5571f157989353164a4d4c59e957bf8c518b4b2db57b38356af6b8facc5ae7e314d9a98c518b3da58aad2c9b99b5c4f9a608fa29aa5ccf69627eb2a7a4fc7f10e934187f24d1ed917e47ccc30662ed2b2a48acdce724e6831f558ed314a0a63334d85e97260b64c5272a0c7d1743)
(br 118
(k 6 8 0x4db0454af4bf0c190d245295e2a4d932692173259cd142f4bf908b1364c9a28244b19cc95735926a4b58a2d68b56caba18b113290a5ac12e496b253731)
(k 8 14 0x2b6a1d14d90b954a871f152485396c94b56e8e56d4399cdc9ca5a4b59a35c599aeb6a345fb4cbdab69b1725996343a28c335cd325ea9a6655af6ada6c92d0eb33d15b17d5067a99aac9ea2e8617277173611562ae3ebf2b5521734356d472b6588a52ad5b4ecf4a1ccd37311459e82767a8fb0e722a49b13a58d0e6228b4347c98ab35b139346b33d92b944695222cfe505b250c566664f545a3a6cb8a828d2daa2aa56208927ce23fd0c5ea345eaa49ea669b498ab2b2a9166548bcacaaba1b6413a9baf959a1cf64a28eb114aa3a664ea6ca3a66a99694728f7b1524993a9b1566c96928eadcdcaca8f41588d95ecaba836527d3b439889d1662869baac9f5c881265824dd5b61b666af5))))
(br 123
(br 142
(br 149
(k 8 14 0x19a3e9c641aac3f92e55afc98adc6ca5aa28b7abacc418d34b88d4d5661fcb314a835b97c418e320d561ac834f8c5334c12e4aca836729aaadac6c8b9a0d4d672717e20c256329aafd565556f59d5355ca2a9ab3aafb349d6e0fa7720c5b97a669ad3e730e320d6e38c83558609dd3e871163d862a2c5e92e733b9571cc3daad7e1314f96e5591ac1354bf1b2c541966af0bf145a4a9b194a6d60c557d152db78e70c5a2a66afb385c963452ceaa8fa59ca4559aa5ccc6ae9b)
(k 8 13 0x12f2b2a0cccb1a5e5ce7f25266b58ab57d2f4fee6a9cf42ee7ea9cc422d6e22d5e0fa4b21c9f8739986aa1ee6b59ac99aa68f1828355835d5cabdac47d4d771f0b18b13995eab2629b998af2ce9b09bb38bb8f8bb2ce9b98d8c358a2c653db3dac5593773ab866ec6b5854d8c98a6ee6ab0e3b1aee7e0b755977311773da99334d5294f441c949edce96bf057922515414e5734b14594d5ece4e541b995746c6c8bd5cd2c6296f53119bb8a59395e30537739e848ac249d62a0d2cbf98d49ecf6324e15341a5a7e4fe7373928abdcc9f89b2eeaf6316e459565dd4e6222cab2ee3eb3))
(br 140
(br 152
(k 7 11 0x12b2ae9992b4e91e12abf23d56264b1a2abc1573313e45d5d39b289f2658a25c60a649f56c4f91eab2ec55e56a1a2e8ab91657685faae7a48462ce69a9a9413e457b249aa6424cad5d91eb1a2a444d5665d8855b8b96984295e49a65821ce96a6496ac58a2bc4ca14adcb43991e55ec699a4d7e9b)
(k 8 19 0x16b5d5a4a0a7ae50ad2d4c19e857cac57a6ebb33182b4929aed2c3a962a68752c6bb211791f4b1a3c215724dd9d5620c315165257618a8b2ed5e8f182a49ce57a6e8621c9b1729f2bc51d4b3e8e320c9bb3aae56484b528eac845d0ca3cae9a182ab27c999ea4460a6c4cabd672728627cbb296459435dacd222654939d2d4d85f1dc4d8e75bd4755efe3bcaca49cebf56cad97e2d6b1b8c5ad5b99a96bf09f398be4da4f2b35d9c5d84b9564fdfc7712e4f95767958ab5f9f4595574289b2edce2ddb222d7b4308b4f9764db145945ad257e8f05f5dd27a595b50ec65d916b312e21d6e59ab645843a048b2cd562acb15dc7d7255cc59074b28e4d696b1acc244c13e98a265672b0469f4c55f9363149b4788d265675b2ae99ac629a8f2eeb71f1326497a2f4c9b0823d16c9488c99088f58d0d5f45))
(br 118
(k 6 9 0x12b09cc9573590b3609020c9beabf3d90a5a0919c9b2b992d144894a14aa2ac4a14d855536c1364b4aaa9d94848ae4a113a26d22b1928af26e5b31)
(br 144
(k 6 10 0x50c365673d2b6a1966244af5f849afd373111f5c8d5aacbb5ed5b98d642beb659d5b98a862fcb350c57d6e7b4527a26e8615f4317a50d5b47d4b3da2ab22fd430529f24e69aacac57e60a6e62e5)
(k 8 14 0x5051f4f44f556a9d64509669ec9c669363eaaa59852b467b45282b1a4e15eb7292d329257a6c71ae2c0963430b92aea568cf68b292aa8fa7ab18ab54eb25954d50c2cec22cd433d93859abca51672726c57adcd30b3688b3b0cf4364915299b43a2ce4294bb2e5562e4af27e56334b92ed6615b5f9febe2bccd2e448aec66acccf902bf5482e4d62e5072b1725794b1f28a52972b31265c94abf5b8bf2cc5b9668b17e59d6c2ce8abba188720ca2ae4b110743176bf698b30afb3cac999492be8b5b2aa24ce75268a2ee725165ad10915db54d31225165aa492b51d5e28b4349afd373115651e56b389f2de8614ad12f566584b9ac869d742ed2339988b3a449b4c4216925eae45f8b76ca5a2457aa52b6afa29271624a5414e57268d14a0a7294d6450d6227da26284d922b15fcc5cb25)))))
(br 93
(br 89
(k 7 10 0x489e48b26c2e93e91abcb18a95295e4dcb41724888ec656d5e262bf4dc6c46e8eabac64c6a652dde57d4bb39296bce7342baa932352e87271364f53147c98d0d4a50d1d0af9ea874528a8d91e4ecc52339)
(br 95
(k 7 13 0x792be7aa0c844d9532d136a1cfc90a7e48573591579e8afa3a36574afaab219f92155e5a14b3d14b479ccc4a4b06274b926ca52bd499494925ae3b289fc949facea5ca5214b4baacf31ad92555531a39430e7a1deca9a8eaba7e96dac396f6ab95550e7f5b2ceada874b9ed14b3a864b5c64e63e2af430a5a1d2e7b1d)
(br 77
(k 7 9 0x21c3f91e4f48f5f091a49426f131a996c5252d988662a7af09cde51c93a8f6b2625091f532dbbc2d8de4c4f55088528493b2939a49cf4328a5146fcd93f4b70e4852d25b3125b5925a57a9345af896b0dcf5b)
(br 71
(k 7 11 0x24e6924e7327a3fa32c34743c8952a8e23f9528ca44a38a9236a68728e18607d5f5f9994513d57cc6b62c496cf495a994727aa4c9c92aaaa4d14aaa92add6696ef0a946662aca3b1f0b12564e0cf770dc4ac9cd249ce609540aacac90264d2d862933915252d2138cfc938d951f1e8fa2c93aa66a9e49d4894b13c5d2c57214b6c9265727e9cd248caaaa5c750f43)
(k 8 14 0x2d6ab57caf8958ca7aa48afcf5492cde4a0957a2a8ea495f9ed9c49e7aa127b551495c88b2755a2dca91fd4331091588ba4a857d875b4954924a9ea937935890d1451d1256c9493a733d0b9a2a7349b384e64eacd254225ea128ab90d357e669ea8e30cafada566212ac32944aabcb9aabbc3f90e22c45a1c458bf5e27f231624391f2e27c9e9fc87bf86f2729f2429ca1ece0f27f27c8b0c3459a7212b63f927331873977d0c5295e54d868e9472af432a731566422bc6f282a4c64a92dd43998b72b2a90d7439f84ac74a1b0e731f)))))
(br 73
(br 142
(k 7 12 0x32d2c5ab4c484a53c96abf26e98b344e56ad114a568ab4dd4528b3f0ababc85633d2ae548b3a19a2234a950d7a52d5750c7a8e66b8fb375bb649ca5a9f94327ca1a7eab2dd7a4fc8ddacab5fb8cb588b286abdad7b9c8b722d7b0b55b952ab9fc7c50cd1588d35a91b23eab26f4b5e94b46cab26d6f33)
(br 107
(k 8 11 0x1ec8b14aab52c18569a38ab9eac456d571f0afada97291634d9375589ecdca2d1ed62bcc92f494b2eb726ea2db6b6275192a4d3a5cb450d1622ef658d4728e94a6c8bb5846c7c67d672c6873d4a556287451a654a87250bd6996e54a8737a5ce44f49b22ef65148fa8f312ca52ce529b593d50d37a585eaa48d2c6a2b024dd62484fab723e9ea5343adcfc276464193e2c5a62bc9badeb617ad328ab7a591934c66a424aadd562bcab3244e95641add3733)
(k 8 14 0x7f58902a0cb45787b3c90248c8458d6ea1cfc9988f92e3f90ab796b442ee4b17caf2865b9ce42bd27e50d639984a5df492b6459571f4f429299932b734da22dcd358cde5a15b55574388a1ca51f4f55aa6db4408e64795759908a3cdca1cf51f1559ba3f6315651d3d157339bd6672cd13a688a95e8adcdc5f91e59aac99c6d9a15645d0c5993ea934d4a2fc8f2cd5e2a49b93a55ce44f557214cd1b488a1a5a90a7f3d4a45595a579a25b8af64ccd373116e598912644eca44849158d1c48cf57e49458c857a2f45f8bf59a445f9929b9894950d31286a4a6329263471314da873313e3248f5597e4855550d315b9673d669370c94dcc57b24296a66ef1294cd564d9174325299b4d4a4a4b316ba3aae99bbc558c94d9661633d243295fd6d5f45)))
(br 78
(br 156
(k 7 14 0x1925996f3d0c958c9439d4a57d1424f61589223893d57899d64a573a5a5663e27b5927b2750b0c5987d27a94ace5639d2d9b8e7a1a3ecd2c2a092238899cad25578b1968b15063e27a9550b5c256cd344b76c973364af2af2d16ea19e89b1376ba38a9156b78f8af28466df5234de6731)
(br 150
(k 7 14 0x2dcb12ae3fb352f25694a3e71afc2fd024659215a5fcad5bac8d35289ee55ad2956fa70bfb58c32640c472b15768e24aa2ac45faea9ecc5412856e4c4d152925133a9a6f311a6a1504d1acd94324cd5595e2a57e698bc8e298943956b49894365262a55bc8c8f9196b91e2fc5935c8f47e82688d11651f1f50250a24508a57a850b0eb22ce8a93ad498a6e71a524c4989af2b9995948ca526258ade7a9f)
(k 8 12 0x2c68e6cc6c5baca719592c68e284b0ac4d19ec9c5891f56cbfbaa7a3669697cfc4f64e0b1aed6458d14aca8b3d99c64a0943588bf0b3a2cae36303432dc2959b6d15f632b74528ad79f92f28ab1286cd99866d95453bc58c64589a250cf64f290b5cf6ba4a59a1c6ab1ed2b6c94738c57b968a4a4adaa6a0965a6b663656ce319a3128aab922730d9ba97d9eab36527e7e324b716e2dcf33d0e6b293e8ca6e91ac43649f6196e950977a92b2575f5055e8f8abd7d4116f37398ab57c5bd04accdeca4ac7b4f89f91b366731)))
(br 108
(br 97
(k 7 10 0x1714c54146c9bce52110a4ad2e21c3eac495ab73d2569bd2d322d4994f8730d695a051b50adc98a7a4cd3d0ff4795c9c56d7533ac606b90d6d4b3c97b2ad4b129294fe3896f3945838aac5bd6cadd2e7f43)
(k 8 12 0x11e3991f4ad16af11f50d1eab07d958ee2b4b547a7c4b85f49d1e4ac7f49d4355890ab485123395292750d3eb3039a05621fd275a83fac496a72a19393fa4eb54f83f90a48c9c9cd0d66d10972c6969e94a5654b3e90e0e2448fa2349f3b9cc3ba2c4b93eb36684192951516652422150eab14521532469167311693a6622e7e816badca989fd966e5ad3fa289f478b32dcd73e89528a7346caca8e8f5792f184254799ea5f3108323d52184fe93c854a28f270a5a2ce4aea7a4f68b31145ac94b1d48af44b9334fd2d4e4cd13dba94a92cc49999a4f6621fd4b4527a99c9d564b53d1d447a4e98c949eab695d155ec9))
(br 88
(br 163
(k 7 16 0x27f29668cda289b9fc971ed57909294856ac32c69fb5cbaa8a4a63626e7ebf3449388faca621145f58e8a2da8cb0cd7123549555aafc59b45ea2fcb335d1b52c4d9666bcad5b2dcb445a3254931566429ca7f1f0d3908d79c8acb0d275aa8446cbf2cd1e23c51522b3458c3244b94baf45154b56cf6459361ec8b2669b5c87b56d2b22c5ca6e524ae36af)
(br 158
(k 7 13 0x4c5274fc57aae5ed14439360febf528a9cc471a94f3390a15b945648a12be461ec8fab6e51e54b2115e4b9161572b56cfe21c284fed726caf369312b74590871a6cb7465273ccb44b52ea5972a9a6e2368a224712deb25357555545648969c49bab447e6e94ce54a23eab14a9f11eaf2ce46cd1455e9a65f8e528a5dac8bf524a2a42bd47c5cabe462bd9223c7338d4a91)
(k 8 16 0x48491ab3454fc909219f959a2b0c23c479165dac92791af45993e4d8bd5492e459dc4d91e2a6afa6d194b855b24bd459532d1214b96aa12425a91996aaea494256d5e394b52a5210fea4aae7723256e6f2d2b6af16aa15b91d1b45ad24969436b2923ba5a50add0228b8b1ca5496a99524e71dd2d284526b6af918aba5b1d524af52ca43d8910ce3fa04c9959ae1724acd1718b92ed646ba049b9c7232953e5244c92b4fcb4a15b8ef156399872b4b81ecee6bcad5e1934b46c7b25c8d9ce50a5a206b291992ab2bc93a7d1e172619a281294908c3346628cd6498a329cd24909319ca845c8b9ac96e64abc3266e98a56534994c52b6996e8ccb5373316a4ad5b22d6e548ad95645d0cc5aea57d36422b6b72bcab998d74ac7b1665ba2c46aae7222d5b0af54aae7f1f)))
(br 143
(k 7 12 0xb18e6bf2669ccac7b2669ca5a9faac559668b102688b72a6ae2ad192a4b75a88b56cab9f8b72d4e5336660b7aaaf4cd17baa955adb5c2bd7b4593311657ae45bd4d56336d61dd532e6b75990824556d79ca24558b32ae322ad5256c8b19aab5b8599875b2b67b22c338cd45aae422dc9099aab998cd35d2b1ec8b1864f48d66aae727f)
(br 68
(k 7 14 0x15a50c849521c8ea4e1ac816194549d9217a649fe5e25d2a43aac4aab2136adb0cbd90adc204a51dd865b9215ca7c4e52d2e6b22968a5252d8eafc908792434708790a05864b5390a5619a7215b92f484871e56a4b56335d455f93d4dc9195756d7959d5535d435b955a3d044b8b74d94a4fb442e89fa68a52d53256a059b29)
(k 8 16 0x26c47ab498a4ea12424855a87272b3a42951421e49552cf4509334d8852848b1eef625e564cc5acb53f516b75928a9ca7e9689ea524517c3fab44fc7aa3d224d93c4898664848af4c3baa5a9f9ae4258c9b644b54e65e17b392d52a22d2d595234e50eab28a9c84bb0cbd9085e985654a83cd96b228a2865a851567f9eadc245865e845c85394b67a122bd97897a7b2d0bd346b297ce45ec84f212148af428672c34aacc4c5459096a4e52d6884ad8c235223fa563d916735e88b0fead9334da5626d2b22cbb592dc50a6eaba669f95996a043a8799e92aa561a7c3c947536362c6a92468a2dd1b56e7e0a94892b2111a8da434514a8ece53f5e931564b1d15394feae51448ce692102972a65abf))))))))))
(br 129
(br 140
(br 77
(br 153
(k 8 14 0x7aafcc331461cdc152bf8e986414c930e62ab0b55898ad5131564d6b786f2fc979da743054e305b22e58a2ac60a04d526262ae451a0a9d26860986811056099261aacd52e46f81159c793eaf89da386b9ef5f5bf365649f3bcacd3f1659d4753e761495895a30e6e8116262b5435a76b7a775a18660a04b9354be95a499aa61a7702630a3ac5aa304c5162c3408c34e88ed6427e3a8151d355c9e4a3a861f67629e3a13ab13249923aaca82a3aae62d12b64b956c787725caccdc2fe76cdb5ebe3793e53d3b2ae8e8f)
(br 161
(k 7 12 0x2724fcdc53d3c68d5c608b12ccc19895e283595cbdc2acf5242a8d347ad752d589372acb953d1c2ad3a2e4a3aad4e55cafaae9317347565633d0ca276b114e5896a739b931474d72626bcdd45408d74ddaa2353a4f4b15c8992e44896ab147b142ad822368e304a0a3ab9408c52e66a4c592d9)
(br 149
(k 7 13 0x13113b3c9ce68a04c909d3c9a273d64a68de2de54d050231e7390eb116669982ab282991829fac8c19abdc2e532305562bc2bebb670f231b5cb34c562099358fb6717255cc4d753d1c5051d4085269ab15068e9a94f2cf3b4c592d92620d76f2eaacacf5b13764a9e765f481172a2d663a5658315973d6c6a93f6f9a8aed9c96a8aaed668ec5)
(br 157
(k 8 12 0x1936f0f2479a2931a24795959a635b04fcdd57498c1accf45a8c148879345a6abd1c1b4afa38adadf594d496d1c5aa4e7a9d1ae98858a5c2e533372ce989a2e7a3835d9d3135e7aa71355c840ac49f6095b51d8607d4c54ee726b8164b64534d94f5519b89bd5c59d22ab9aede55c829b2a88b19ecdca8a7a774996708f69c892d52269cdc69d3e8e5452d122ab8d6a3b9c8299381126a3a3eb627aab93934e8f671a65f9cf4f1724e981a2d6c4987b39d051a532365514692d2d5624f5054fcdd4ec5)
(k 8 13 0x4c69b675bc7ad7c2ce59bd6b659daf471314f69aa08b958d5b4b68f4f28e6a9924c9ea16747325355c8b11626c9fd8650662564c913b3d192d92b2989454c69ac509facbdc7b8d9a089ed64c9a69fcaca821e58123f067a8d998a4f1611ef507bd6547b396647ae4305eea39b331558689fca70c198972f7131a6a6ac509332682a69739ab673623c9d162c529ed9192ac8b33168e9aae4aca6a29a9ab14d9cdaee25a60a668f313d6b737)))))
(br 97
(br 163
(k 7 13 0x2cc9b9776b97d297379d94b26ebecf6c61329cdf563604599af6b39e8b8519e544c14e98ad512e438a8d349bd7458d226c96b455894d151a2e0cb1518ada3cef35c679b262ace962baa6ac4d9909f4a5a7a16737515632d0b292a5acdd455892b56e3e2cd1f6796155e66262a32d447accb93245aac58b59)
(br 153
(k 7 12 0x15911eab11e3d88f558ecaf8ef2fd37a5a7652cfe2fe77d7d3b2ce9bd2d1e4ed7755d374f91f559aca7a8a3554b53d4513af9ac862d5e6a3166aae367a0cacafa7628b6b324abdf6829a9372d692d9eb35b)
(k 8 14 0x55cb3aaec5364ac8d9314cfb38c5364cfa78c533eaf5129e536ae566cf5b2be2b667d054da7c6c6ca7abb9ceb393d2a32b16647d3d9e28ae75dc739df6753c629a677d5eb73b1026498356eb22b75915bac8c19aa767a055a377d326825f4c9a6a6b830b1338fa7f2ea32535afd6db230765544489633d13b536fa648c953505ac9714c66b5b62cdc438d74b83799e9729aaca1ece59c58d67cd8a6b2559bba2c5670247aae6e5659b5dcc0981cdaac516b32b2829aab24e85725cb95f5564d4ab4adab6bab91b08f43aac15687d9b1ec1cac21d56b9dae9e2d647d349bcd4568992befaa4d044392e9bd66b71f)))
(br 87
(br 85
(k 6 10 0x9321e3e4ed1c12a9751e3e5f1cea1811a56f7398de3393d43afc10f1f448438cf1f498b50cec94ea0ca785a91249d1e3e2c6866a9a647c8350d7e8f)
(br 69
(k 7 12 0x608b1b49b4989af2119e4c59235d3b4c58a913545489923ea92c57a184b128eb2aa244e04678b1a8a8f6b39d9228ca92c58b451474d6d221cb1a289927c4693e79139538eeb121d221634747e4248d3b2774747d46b91ee4483cc848fa44a358899242b15c8d512251ac58a8f)
(br 61
(k 8 13 0xe71cc47d265898ad526299a7a678489e4a3628911e56228b4758c419a74f12f2b0f35b8fae420ca73691f26a378ec573b93e0cf95cc428e56c52466992e41a571f318b37388f98a5ca8d33272a8a44b53ca745e893368ee3d5311b4b31dca79ea989372e24448bdc48913211833d19260a1f024ac274c56497a83318989826d15249c84b51125ca44f2262a773c6c7b84b9747bc8d62448573dd262a29ececb96b893275aa69854ac58a8f)
(k 8 12 0x15f53d4708f4994733145af88f21e9f4308f49966518cf4cc599475bb393356e9e2ce8e23cb311ea32ceada875f3bca889328e6667d3c23c6f5995b51d1c773b1063994611a4fa0cb318aa31588328c76264b1315aa2d76f53cd72d6c0d9cb59726ad1c398832ce9ea3b9e8a59d4739c5990691162b5132588992c6b243a76a3099398f93546f419463b06d4ccb539887235063dcd721d464b4ecaca3891d3d473184c9dc8f1bd6627721256ad86f1d89d264966d06d58a5a0c5511626d4e89942d144cad4e62f48723451d1fa2891a7a62c94182cecead9de8fd1458bd4bdad22a68a20d223dd6b4f2cea7cc5271b))))
(br 92
(br 163
(k 8 16 0x9dd9d4b0ab7b8bd3258a2ae67591672ce96546b2b6bd48f9de598ef25a9e59cb39d8a718c53dac8f6b86a9b4991aa83438a71ee90acc43aac3d95629d325bd59649aaa32f8ab1aabfaaec4cac6ba676b10f5b1ca69ceefa35ca93555a12e9d18a58d2c873dec74519e4e98a3c90e19e7536642364c527547352dab18b17a99558d7da28589ee51d3cb2a6a7cd14fa51462af68dd3edea182c4874c8d7c49832b2ad4bacd74559451833bc285e962d7316de315aa5754555eb234ccf29c35ed6ada76b3262acaae873d)
(br 154
(k 7 13 0x165146909d4306ca304eb3316a1d43aa65833d2beaeaae27eb653d452af6f4dcab0f2bda587922d462f4a1a367ad928657c9dd5e961d6b22d67acf26e3c879ac898a7e7a26e27d163ca453151b145bd5b62a663c90e1e6b22cc8d27c7923e879e9335f8c911f4c49a31a65469d)
(br 172
(k 8 14 0x2aeb3d14a2a9298b3ca2ac46494f5593e275633713733eca4dea24deb74347ca2aea516a27293b332b68f89d99a873d29631495a2cab56e6e56c7b2ae665766218b6f47cbbabf251162c556316b7372b655cce8a17a58d75512a258d167b2318aa48429ca62d454b98a7a2ac60d2d3d296559aa4acabbed46665d46a957bed46860c5b7acf2b47d431024b9df33a2c7414573d9e5656e6ea1962182ba9ea5ad75458f94522450dce4f91f4c543bb8ab2f9aea72c44f99258a7666244a2a74a9242b567860e0492d444296b5d9ed045159e495456289f1eca79626293aa399858d14b53067b3b)
(br 100
(k 6 9 0x831064e916a723e9891642aac47cc5a28c5a79452fe62a32ba928a8a66d70d799d9d31151275a2277031fa2d044954e4b84eccc92b15473b)
(br 64
(k 8 14 0x5153347c245f2b10b1a2ae2bd28a92b54a486c96262dad7d4968a1463d8e511e8555d442aea34599951494a8ac333a1885316631d1578f8b1999712b4e5a893326751b69332d4a91eee53649196750e67518e8214b55397d632b4ad957bd95b95a432316f95a363de676b2667b99e24562215b37da295128691afad92c4a2b3e4a35d454c45fc8ca2df6bb4113e1e5465159e2447aa8ad9314cfa886c98b45496b61ec72a8e673b)
(br 145
(k 7 13 0x8f94eab27c4f4a34f89f2fc8f21d571a677a9d571d091a289d7c89f33e828d28a98a668f89d9e8b0d14abce4729823bd3139d0b518e9454c48fa248fa662d67a9d085a2a7260a9ccfa0a64a0a8a11e41a24a75f8d729d57a59459089f116a79e89c88fa2bdcc529e9da9d46bd1466798ad513b5188b6c88b28aa3908a8d7462a4b391464f96d4e6d6479cf4528b21488754f4a09f3453d45993347c953ab1)
(k 8 12 0x131a8a86a4a8b2b08d1c4a999a86ab0bd6c99e6289ca5ca328a9158cec2433b2ae7a27cbd235b2266ab56dee28a9158d042cca3ada6628b2b50c525314f6aea1c7c5592b51cce3a475450f58fa245190e46a745eb645153a48a42b11064788b59b3e8227a98aac55e92a2cac988ab9ed0c4f90627d461cc5f55ccc55d4e698b3aaf3d599511e4e551cec2c5ea3dd518e9850ab46d4ee5594d52d67a2668dbdcb1a2d04bb6b)))))))
(br 142
(br 85
(k 7 13 0x23e99a5c99a9c95a862a2b7dac1bd2e8f8f8bd2d5a22c53d14317c7353ea33315719ca7a8c7d7e2c5a60ea449b25894f2b27b430892c57e4194f330ce4b88db7c7d829107353e564aca1ac6a220c8f09149962bf06d48d82a7998468fe3791ef711a670c246a9c609a642a5e3e7d152968a1cf4d33556a0d71f24695a86a72868fa0d8208fb491b1f286a5cf57e87)
(k 8 14 0x25aabcac1233b50d2d58872a455762d442c57e25c41a9c9f608a727d8b330a9a8851aa462926990a3999494e52d2a6a2304b59eac5ae3044bad4fa1471f43b54a1a961ce6bd3cef59cb396c6b9d8c52c5164ecf62a443ad5aa4eca8d0c1ee9eb78912d6cf33b0a3ca08d92a44cad702545411b25aac6d62fcb52c51e365611b24c953510d9b591eb116ad13e8d92c2a096268ad49eafd0e162c516ad117a5f95a5896a73159b3a3c6c96b23d6252cbf254b162a052345))
(br 152
(br 107
(k 6 10 0x16b2673b1472b0b1a8a6627d8a4e862d1d1f611626c8a3628c528e796045fa3e973719231562505331b2f68d8c92f4c5c095751ed63151f45)
(k 8 19 0x4c94558b3c29ca2ac552bd2361624ca9c9f9b8d924c3eac556204992c53ac115b46d32589562c6a2282992c666bf05899e7ba0458a3ec2126b38d9514e51b4e8c92f49eafe8a3e4e727c9eac61ce7d49ac424d7e698abac47b9b29ea4d6624d525193e4e8d93dc506aea7c7d3d5595cb3aae2ae3e6794b6ca7a2bc59651d43abdc4e6ca8fa8ea71929d272aea8ab136455a36a2cf4da33c55926bf3046caf4365565394629ca34eb25065654b1925fd14b2a8b611829d14f479ca6897e1064b1cd4f649653953d60aae662722b46d215563053ab0c143a9ea42d74215568dcf427d83351922f4c9918cfa08bd3268e9ad15325355d2ce4d68e8f14dbb9772d8f627d1655d519d94da5cdc4d5322653e9d1625e8b1a3847ac69a9ad14a7a6a9d8a294baeac4a9a6c6d8a91))
(br 107
(br 71
(k 5 8 0x972d29e91aa70d9458f69f0b19ea66bf13b1ec7358932b5099408458f69f4887b0919da8d62c5)
(br 60
(k 7 12 0x30666932a2968a8e54aa348fa5453dacac44b4a951b14a6ab228f4f2d251d6656534a6aba7aac747096519ab59a595951caccf4a38b59ea9c5eb641954e51b167737062b6676998accad3b1255d6b2a6d2e6e2a2b1315aa81162469321225aa65665f85e967474bc6c5653b5357e5a98a9d)
(br 181
(k 7 13 0x55d474aca3a7ab1182a8a5b3313ec518a5455d40d84546aea0a5622d2b2673bbe92bb795f55c4f6af1f51c5192e53ccc25d2c698b559cec469472b1468b05a743253a4cd474092b4ec9ea67b1588c54cd47b08d91ef3351e82159abacea3caca3ccd2da8d144186b22c7310e8353846ac422cae37a656647c41d1d2f1b)
(k 8 14 0x8112e4f9cc7ba5aa325a51da651cec5393e4b9ec6098a8b276a392f1b0a3cdc7b22c4bc6eee14e6c98b3720453c6c3e9229d9d8246a33715148a744397f1ba7951152545233725aa8a76b229eaccaca8cec9d8f645b544b94628e7628d163da044890e469324ed474bc6cc7ad09927e564d55914e49d1e9629c4fb167652d1f315aa28b2b22ce65047b28e6c88328e6651d8b4b1b2628bd3168a566c32b1b227d8a99ced024ed2b324c1314b54e8bf91a234895e93d21d32a727a2768e978de04958305273331696096cccc56ad2ec258d67246a0d3c4c8fa54a5a2c52e2c567478d87b22d2b5f4aca6b6f46d3b97))))
(k 8 12 0xa2a9ca7a3ea1a3c4e92225b4f11e3cced6223532b30a0a0447ac423e8a9967ad42d5124cd224955d0f2b509351cae546be11f5199a45622451f0a34cd1eb10813ea9d521fc9329c892c532bd0a910e992c45896eb68d8992a55626ea1a5a23e76a0ac6a213a96a6439956b199afcac96ba68b14dc9d2ae8224ca0a6aab26ea1a7db23645ae76a6a82b1a88568fa41aac24db24e89758acc266ca24c993d86158a82a7a389ba4c4ea9c8f97e4194eab2f2a1a7e66c1))))))))
(br 144
(br 142
(br 158
(k 7 11 0x1374312650d232949358b5c59bdca1b9c12658d7dae50dce54def6f2562e553b69330ed5f96671a893b1ef334d8afcedde0cf24d2e6bd7c60b9e87670a75596b5c9aa17eab35477936b9998306d2d526a3dcd352ae6765f55f54cafaa6ab272d508b544d352ae68757)
(k 8 13 0x15f5bc5f54b9994bb7d5cb7abe546ae1b357ce9f4544a8cceaed713b97abe28b51abacc51452a8a8da893319e439ae57d45523b4f71daa74cd3767135505b267899a8351266a71515cb3c5c93352d565468ad995d5435ebe17e5454f2fb3aae4ec235ef6f19e76d7c1f46c99f5513661accd7a889b30cd7b7d5e56276b10b3cbd3b58d442b5395cb65df4912eb389735ebe4cc99a7751ab858ace295590a5beac4cfabd44586ce2fb51abcccabbb65617eb12f22e6ded92af330ab588b14cd735177d0c052ac687513b65e4cc67d44ed13654bdece4ccf73b4bca66b0aac5f9aea1d4c2c4cfa88a57b95599ae6af31))
(br 118
(br 162
(k 6 12 0xbd14a5ab0c57d5113ba4984b59b4aca458650d7a15e6d5f9672873b5aac45e8ab5f9362d4bd11e55afd4a50d4915645c7c67d1d5ea926eb7a3ea392b525434c7024c6d6c9)
(br 152
(k 6 10 0x4bd6709b64a3647d8450aa230caf29cbf9a9474d94755e87532ae2736128753a3aac4f97a5f8b32acad27d8609561ac43ca84c9488f74e4509169a96661a7d362854b37)
(br 172
(k 7 11 0x57a84a92c450d3e5f8735e96b371ab531522ff0250d2bb594aab14258a3c47d42648a3c7d2b55aa61cca3a9795147ada97691a626cbfa8a6b539b8adcdcd926eb147b0c30252d9e4aa494755e8626ca3b0ca59b937356a659d435242d5626ccdd1f3b)
(k 8 17 0x2354ac3272a49121ab4157d2354ca1ddd952ee50c9bcaeb49a59c7d50cc61ab414d54754ed613f3713f533cb046198254d6b2948f3493713edc8e469204f22ad6b23d2d2a63f93646cf512a12be4dea260ad2186bcd4450ea7693c81ccb59bb0c578f25aafc3c8fac1a48c12f512b112d5a83bcbccad1d3554d822ad7e2bd7aa90a918f5a29ca32fcf246d61b58b52fd1e2cd2b11e23eb62ce8f3761889364a914735a863e8d92a75a630bfaf9a63551b358d53d491a1942354fa792a68d9ab8116a5fa3d3652450d625488f50c945094758cf55e1433c9865996ab11126c937a4a84a9a369baa54b3b))))
(br 130
(br 152
(k 7 12 0x3254a4fbdc4da668fa4ca1a6a54936a72b6abac422c9b53943678a1ab4c14e52515a60db42fd0247d356353143c68c1bc8c9ad85d4af7c93764ac6a229ab129e8e50d9f612f22a6a23dd1f15ea4992535535115f4758d1454e3e29c60992f72a691ac6a23dc4da9c57ac68e50ca90c153a6e66ab)
(k 8 13 0xd933d332666bab24ccd956e77250a0d7d5751d6257cd74ed5992897adf3b51d3377d24998b3678a557d5751d62276d554cab9284493ea3ac53377d0ca184d6aeaba095729ea62be8e28eab54c43aceabdb59a54dae3545ad17531354cef64499a61aaeb2544a91ec52aacac953414d68b1f08f29d7a6097e0e351276a5d0d3526a2b52e51b24556fea9b0458afdae09f99b045fd536097ed71623054f3b4d853af45e97ed717a5f993450bf7b94e52562a3ced4a14a4facc55c7c3985995751919125453eb14cd9a2bf5b14656ea646d44468c93f9131f09b6cccc1cd3952ac58737))
(br 122
(br 88
(br 160
(k 6 11 0x33dd4c127aa3a2ca3abca38ff5f102a3ab26c9122e48938889364ff5117e578ef23cbf5589f2bd161fd6649d0c25b334085acceb2225260c668cad5ba3a6c4959a0d4ad186ea3668a8d)
(k 8 15 0x4dd5714b134631e5022fd2652cbd2317b1ccb563c50ebba1408b952ad7531516199e5cd1c51d5f3f947a18792451a51552bd15325e91a8fb70e292983a12b95714b2f25a9bd1d2328753ba8cf2a75126e91aa73d27ab0a8b47af85cd1d5f711479e8529e4bdd1d53b49432ba9e8e24da867928651d36915c9472a6a3a6d431fc4da865f99e9109351d3651e86c1a48a4a4aa2dec9f48d52d52768fa665a4b916b5d5168e51ca39febe52d3b51c4792e2bc972e87723cbf35ce649545bd8c14f87930512711026a91e669375cd4b57db27fa8961304d52a28fdb4a8c94a8cb457d15525244eebe57d444496b470cd305125a9372ad3f334d96751d572a2ada669f2a6a2a2457ad68759))
(k 8 15 0xb520491282acb445e96a59a845eaa45593e1361fc9b4f87f26d5681a0840a8495092ae4c330502ab09bae4ea2cc33b0cc140a7e6a13e22c9fa0ae4508679ab0d1a1864e573594d54ad915161861972a5ac881236821f28110e4b9f2ab234a515b9ba8a97aa6a08b915657d0d512a6b2bd8fa24a09665a98217e26d82d528e8f2973726eab999552b7352baaaab7410ce4392e3d916b5ab7593062aef6b5ab7478fa4ca89472ceaa95569d448d5c951a28a52a6a112e285a7512b7350a2339268d8f8aba8e8d5989aabe20e5e9759cbda722e6fab7ac2a9d1c21d064f96757a1b3c5f8bf0b9778fe4da96b223428ad72bd3ba395199aa57a1725f9a63f936812f4579665e97e49a36822a71f2a72f2629ed1c9ed5c26d3b5c9825fcde6aa7))
(br 162
(k 7 12 0x15b5bca3aa4ada8e9b0b1a3b4c57adab09677394a214a736453b3eab512766992faf99e6cc9462d5f529515c95f545b262c6d3645cd1d4e5446d2a2ada8f5f58cdc9b9b2679254acd933ede57d37ad8accdea3432f2ad8d92a6a6aea57ac4cfa896126e8f3126e364b1af9232af6b24c53a967617258d0ea634e8f3d)
(k 8 14 0x143136ada97370aeb666e54d414d54d8fa7a54c52a6a4e6ab376bdb434ece5e68626b5fad8b9958b92bea516a5ca6c9aabad925a294b5aeac49a9b2a8a8ea79b8af9a56d2da66d8457d4b3719ed50a752d4c5299e588d353ae67b3b27a1729b25485ba8a8d4c3890a9caeb5d1733d5292f53469d4e4a1b37b26cd325ea3d46aa56d2f2b73717357173479acc433cd9aa8b129c698d95cd534cd375d1a7551b3359b8b92f24d6b73b26b3333c9db664a2fcd55855314b3b334bca66ad979224a733eaa26eba9aae68626aaacdc5f937532a299aacadabaaaa6ab99889cadb554b54d1795fcd45cd0c9ad463f59))))))
(br 142
(br 104
(br 153
(k 6 9 0x13150d2b5dc5451e182ab2fcce26cef67146286ab28d26738ef5717e47d2b51835d4449d0d2b23d56102b14da5c9d8f62e5459588d558a524c8325c69e9e97aad36a7)
(br 143
(k 7 11 0x16660d445caa4d317255e8aa9a2c37a4617d26338b54b4bbaaf431222359a60d445f88d3591ea94388b24448b4c9696a489fc8d5398b5ec3fafa6f29443a043590e934baac5c9392ee4b94f4310e4bacea914fab957244baaab414397d54d2e53d455629c8f2a246952a1ae55345dac25ea221c97ab9494fc39a9e2a50f514b556545aa564566aea759e8b2b)
(k 8 13 0x2869da5e55e574928695d0497a57592b2989439c8a1d65310a7a1ce5724ed1e29ea64ae8b651ea53c9dbbe9253eaaa189b2a74398de4595314ad524ad1a1395ca8aa9d94a4a836fa1b3c52ccd958b9306862e5462f4c153849a6c7112e3b9467f59821d564bd4ed910e4b92f539fc4b90e53a8ca1a4a53acf45292a194359e5648e635758892a634f1732b2569dd0d9f510a199ece4392b4baae1c47f5994616a59d0d9e4ad3f4bc6ca726696b672b2529275758877d9c67a4621d5322c9ba1a774f126529725455948c5aa949355cbc52a86958e65056b564a55cd5d4f3d)))
(br 96
(k 8 14 0x2c42671a266a2f73b426d524cab3330b3d44f7b494fbd862d244da65231b1164d91f3dc4dccd022d248a9e37530d31a6b24d49ba4899899a049f4d54e9b4c8abd44b147c4dccd52ab136768ab9229f62895936992ac9f13f3d5389930e3e50ca918aaaa6e66b9171205355c8832349b4d55650ea62e44daad5398935256a1a629b2865be6a20536b928753ac8a1a6c8d13646ae424d3646a6b1b28753a4b64aa854cfcb492224563512ceed1565ccccd995933a18aa8a739e874f2669da875f11aa88b9a1d9c2acd52e687579e8ed14eb3aaf3d28733988d3234a911a54e2c2fca755d4c21d52d515546952b98fd04a7a8650db29995113629e37531524daac26c9f628eab9988bf1724cd7e4ccc553d9c99b5c8da7e99d3c6a86b4cca75c93329d57439e86aaac45ae63f39)
(br 108
(br 169
(k 6 10 0x282accf49fcc4b3a9c9eaaa989315e8a327d9a62bbc25c4bdad1610e8f29c8355c7cb8ad251563a4a724feb2315359891b4fd3ba0d3c29d164d95743)
(br 162
(k 8 13 0x23f3956414b6298781a4861936b9e06b28111f9cab2624ada48c530d3914b4ad169fd6722314aca939946caccff029112b4d9de4f6be56549a1ac4525352a58a264d71f57a2658611654a347d5c9793b48fa6477a3ea1e7424d7b251725eab4e216653b1495a3e21c9f152ab92ae428e56a7af495a3ec34092b47cb49de8fe7425d0a4ce254d0c32e502a48835496739c975ec946797225d7aad488712642e933755345eab45497b2558d44b3a9e15aab8f8aadbd4f0a9a8d9e5741)
(br 85
(k 7 14 0x2b2814c44495a4191e55ede8da445392e46ca1a2d0e085489035114344a9e95d0495cc5521da918f58d21448885a8963592fa8dce442cc4e21531f27a58d0d4912258ce4409634146895bdc4aeb29a9026b286a727f334dae49e931a79350b3a7a7a56d463e17cad2cca8a0c9aa6e5620c8f19c4da1e86cd11e23cfe2aeb323e6a46936c3)
(k 8 17 0xc5a79311deee17a671dece6baccc318a61a6c2947d5e84ad03512a29ca444c9273162a9c53cb3a5ad65254129e77d46768f941296459369dd46865649fd066652d3f0d7c78a76790eafd3e368f12226d43588851eace9c491136a1ac6b24f4c8a44a1ac6722b52515a92a2c44a8ca91ea5e88d9a95375146548f4235538d11acd1523b5234d6e21c8a94d6b2711da91925aca6a910623c9752e8cd388a926ca1e35753364a5bc672a55950d0a811715242e8e2817a8ea174ad4e54a26e4ab1a896315b3b2cea7dac9aa874b14e99a6c5d6562a4c5a59752b6d629d334de6477a86295524de2c59986539371b9885e93eef0b54f97aa90814f98658a6c4890258a3682b9))))
(br 92
(br 156
(k 7 15 0x2b2919d4a7a92a1a3e992668f9f4a18baaca468926258a9447cda23eb158531b489b14e3dd36d319e76a3e97ab84da5e6623e4191247b143d916ef2669b519e45ea92494d52875361491af4b5a47494d4174b25ea923dd29595271a50c3aa349b4d4da159b3a3c9edace7a2a444ce4aa188b8f93347d2252543b0899c95431571fa892550c55c7e825652329662a91436798a19e71b09494d4a948a82b5)
(k 8 12 0x4f51f33cb496b48d59b8a4499d8472922225555250a548852467a4cc48cf54e1c461a44cd2a63e10b2b52d355659f5117e69936a1945488b350d3d2871f66ac427d65628c514aa79e9538f8a0a6e66524bd3153534ac6c9462a4a851ee629623dcbaa4ab1317161ef8f5ad35b094ba9b96a22b227d029b13ec523e9991f338c5496b2a1ac491a6acf668ab27ca517a4fa9c3dd334f93352b14296d22f4a5a8b3d5331))
(k 8 16 0x9134c48af417b51a28b3aab512f42a6a2bf34d561c5511a681b0cac15691598ab0ea995fcc45993115a52a457e28aa991e915ecf45156654e8650d1ecf1254c57e5e951678919ea9c5799e2575150d7a5a987330a191a912a411a5e95b5148952bf12224c439fea2cd30d561ec618a95f87f66aaea71f2a2a495f34ccf4ce4a15920523558a552561a2d4533958abd4533a1854aa2a1aad538f8488e7450e53c89b4899a8f157aca4649aae7a272266a266b3e9129aa4a9ea0dec54a92a5aa369167499da32a26dca7aa4a25b6955cf255df35134ebb93f333b5022f6a8a874f47d84459362a2a9152a1ab2e54b44db35026ed7326e3653c7bcfd1f47d4c4b426cefa8a7291266a95f8e54e52d6183390e9b2868f66aae62b1)))))
(br 143
(br 146
(k 8 14 0x14d504a6a833f0c534e9a1a6a9546834f076e9ae63e4d941d4ca0898dcc83a9841aa4d3a796728a97d8cbb9af5330eb99a74fbd9ec619419fa9e31551a986f09761dcd6718635d477758c629a74f2ef430e5a88d9628afa19a753c5a2ca6951a9a829a897146870febd98aa8a87772ee295ef4f1f2d70973fb0cb6334d734cacd442e6627aab3352ef43358471fc5395f7b29f350d17a9cb51105a7912c534cf75b29e346b257986334a9988a907b29eb2d928a6cd046c8b154cc49ace5ea4e4b51734315e5caa5f20a7d0552b9325daab)
(br 150
(k 7 11 0x30cacd0461a84619356354653e66565351867fb4d44599566bd0c9b85ecc54a5a533578b54cc9ba8d9aa9099a09422fd52274a9a88b5a18a8afcb3689395058228b592d2999fca0d0c29ad1a8a62a958bd422ca1628af30d414c58230d92ed)
(br 124
(k 8 14 0x49933b5a8e1feb35150cac95ea90b5a2c57986aba8a873d266728cf08b55a4d22132910ee6ba8d334e9b225d3726eab46cad8bfbea6f533f8abb34aadecb1a7f6d2a6559ea2ace53d6ca4deaa3dd65a6d4553312c6a7ad236692276b253caed642e56d58ed236692356b38148855d9b8119a54dd461b645b557669225d4af2653a6cd766253cd916baba67812b3751eaacda435eda13a48afc93988b5acd768233cb930ca7ad54228cadaa77b186d955c54ef6ab9b27ae542b6f66c9eb812f66c8b930d325a55e4f693631726a843d5ca755d3c54cd548975355534dd3a5c8bf2bcb954d66a33529e6b87a9b2ab1cab2a742fdea6ba34528bf7a89d6b941619fea22a2d50c348aa230d429d08761aae6a2a2bf14b3113a9bb5c368d548a66af548ab35e8739)
(k 8 12 0x1324cd52a513244b34ba953c4859b469ad90c144a8a35ca6b0db33d0c36c8d9a2d64a8a8648d5356491aa6acb35a26c862b667b491515a5123d54f4c93f3355234c389a7512b7432a6b229c9321444932910a32cd622c556cd688a38ff5119b432a5b3410bd5154a669591cd4f618a7d4453d3256d25925642bcc3acd0582564992e466cab2a4bf13aa2d6453a8d7339172619829c92f4f6a233a9cae4c1acb65eb350d1a28835cea6b584c952555921de91335a3452e6569a337146618f753ad89128ca9d14a2d8ca9d5c546a76b4593518258b4ca49321fd3564d442c57e21da228d53a7aa5561591f556c10c16cad227532276b2b109d29c9360b4c565b33504e982b1aca726cd444c94a24d826c97d2a69b8c1a8d9438933452a34d58aa5eb31))))
(br 145
(br 124
(k 8 14 0x56c516bed71396995255e6b2b0a957e4a0b3a2abad72966a2bf5b296733704ed5d7e2e5a64ed2f4dd5754cc492a724c6f626eb3156c99a93919335afb64564d99aa5a35ca51b3354e66e28ab9ab7370d3adddca28a95cd5c48946bd92fa28bad16aeb1146d998d449ba5a9c8af324bd2e45195f5134e62172a934d4f4715f92a62a794e9bccc6b97e66949584b1ce49cdb51a2749fa8e9bac4a7698d90915f9735d9a8b329ee74dc2ae9e9ba9ca2ab24d66e5d5935ae9e9fb5ea33d)
(k 8 12 0xa714e99a72c116625ea72aa59d5d375c9395255960b64275824cd2f51c51cdd62305a62cc9baaec19a855d4558d1cbdccd5331053ccd82588c926657b05db2d068abe54ac5b2525414e5722b33710e4094146b443155158ae428cab9bb25ca16331292516a24de7298ae45cb25db2513d3368a1af251af3d6c8a28ab929659eb66b228acd2949ba4ac918a2a4c559b669214abd13f92a6ec91599e8d79bb0672157370bda8a73610a55aea34517e628ab698e51e4c91574917a99a88abd1447aac45a7655cdd52b1067d14ab54b44ab8abd6c8b9b8a74dd5655ca88969ea45334eb066305))
(br 146
(k 8 16 0x2a55f4d4cf364a0a9a9a99e1874d54d35ada7ae5061d35356cbd4192b9a08a9a6a9dae6722a6a0ac662ed1865f852a449e99e99a76724e5524e4a92a2274932967226e9329553315889da924dd434bea256535a0b3450f4250c3da8248d45494994a2959eb1071a895b1fd334d8910e24da8450a966ac314a2867f1c5aebd097a876326b4fa888f54c81a485494e9b56d4b187332a74312250ac33bacb15b250c48a63511b224ca558a66cd0f54ed314994a2feb2a9689312c2a4ab2d9133a4b344eab2a4d7430cd7b18d72ce6bd24d1a7ab24dc56d3333d225397b530bd48d8663510a8b5ca7b0d3b4884d956a92766229f5f4ed4a306a8ab74f57c6b94737acce59305)
(k 8 14 0x51451d4d96d3c52936538cd292a5588c39c93b28a59986d929e6b370bfa6b2eb69529a935366f24d4cf26ad9b28a934d4154d35ad8aadec4896267d149aa9ad9a8cc49c868d449daa6a6cc56214da8cc4558a797965a5cd5b217aa6cc414b49545b3359ebd49a8c129e720c3a493ba8b646b962a38c36cd047a9af390bd529a2648619a264d4562344c953877234a8b36499537f6cd166e28f4f2d3411854d4bda885454ac533e92a0b64a49455254a29676d19ec149a8c14f430587374d42d5832d9c93d4b6820fa49b04b14b662ed)))))))
(br 140
(br 124
(br 150
(br 88
(k 7 15 0x25e5d534568ea26caf4a85d12a99a28d7929b4174993e9695d54d2b4992b240b0cbb0fabf7a88ea625d13298d1d59186813a8f511e40d647d929e44d9ea1757526290d3499a28994a9595164aa90ea3d55a14699d6545929454ca74318689f51f50e562053e4ac9f108499366312e4dcac4da7cba1f43e91f5917b459292b27d32b5)
(br 152
(k 6 10 0x19226da2952ca5589b9ba36ad302a8851b0c9b1889b6891b4dcf21ea8728a99946c31ee9b40a746a8b733c4daec9a2dcbb2fcc20fe99d64bf4eaa48ea8e99)
(k 8 13 0xa5bd4d72971d14699cec44a7a4ed646b8fa2f52a276755a823eb2754f55a2b59226cd71aebd29a42ad46bab5125145fde45155e6b9842fd366ba25532115a699aa5f95917ef5438acc9d3b4d8bf8e8bb1d529224d52da95ab4c9133a597eac9469d618b52b456a6c1d4895a95ac390a045d96e4a56a29ab529a952645aa1e3a28b431f48f2cc5d97e59ced1d4db443249d2d50a18643a04c910e57aa46493a7113a5499285ce8d1224564f24488740ad43c91226d029d10e4d9ae4bd5ea91454e952c96a921242893442fdea4398681112bd2747a9366b95e184818eaa4274a9a2b269a0e2296cf2fd02f52ca728b5394aa1447117e67a05eb590e2409a2479571d5696d16ac08b49ed14a2c74a29f53351)))
(br 144
(br 158
(k 6 9 0x47ca6ec458e1451d4d5cd0cd51565c82ed72856acc44d6e6abb5c2c5c6654c96aa6e51ca8c7c6aa6b3348c72ab5733b15eb99ce4de8e51cc948e7745)
(br 88
(k 8 12 0x4ed592776108d5655756e764c5591024a91b61a1dd43895a989755b461b2a5d6623e9e46db0c14a38912a418b7a552b6a1dd439cbb5c9566d1619dad6b32507125f612b6a248e962632f48d5fa192335c7ad6452dc65cc9e8e30c9bac3275ad749da4a4a96a4c473c94952d7164c473d0cb78b58dceeea277051ae93c949527693ad55e2bcbd55ebf4d1ee2f4c39a73ba395733cf7276579525d493d352249d6b510af95a4f47b5848af4cf15253523512f691d1dce3dd1b5d448ea239e8f5f1478d94793abd1e2cca3c6c59c8d7745)
(br 68
(k 8 14 0x56c548ba56d44388bb56d642b6a2acdd44296d5e9591a49156953052b616ae326693a3c4ccbba5aac7bace4ece7a1927478a73eae6b228eadceec3250c90fab3a86bdc095707d59e5747b591e047aac9f5c9aebd0bf3e9ae47abc6bad7577b8bf17aab95ef72f24aece479af475393b2762a4b559d79c08bd319ad432368f6795151c2fe8f1b287235dd1497a3e47d862d56123eab2aee3939b56345723e47abcb7a37759d82b6a3d5e569da4f6b23ca8a8e8daee8a47daf4d)
(br 168
(k 8 14 0x3890aa9d8ac24c5592455b7d0916485d3945da149123448ab440b2ab5276acaa5eb7505685d5aa04ba95a912a5eb6d046aa4796a838cbbbd8e64fb550a2446ba142ed0a49d1b4891ac91aa42aa4adba8c315e5ec9c51d5749f165ad59ba95f3b5ad3458417649af522ad7a875234adba856b0cbd4295917b275ad7448d3baba8e51d4e172bd256a3d5c5f992af7b91b679273dca7276cf4782e4bd4891a54b3c64952a77388d2f4b546c57c8d7745)
(k 8 14 0x2c3252837524eac9aea08e356d73a5d74ada8e5e8a3a9cbb33d53451aaa2854d1522354f22ecc31eec942d34277755b66a5d4addf56da0859efb475bcd8afa49d6e8a52d410d3afb6757d61a3ab7452dead8e74dc69842064a9aad2204b93259d6545aa0b8517335ac8b7d66ea204c9b6848af4ae881244399869ab92ba5d4612169ac90ae884813cab71a5655d25439cda4954d4894d5750ab9159488488e35942adaa6885aeaf44090a159ae944813cab4204278d291ac94749c47d724092359a6959aead76a7515a2668fb0c61c9d6a24e8727693a8aaf26cd709b5d9455e96a5f9355233cbf0ba24caf9290ab5085a29451264d19e5d9267592af49bab52379)))))
(br 162
(br 153
(k 8 15 0xe24097a35461205323557564d442bce329cbb5ccc43dd725e8932ed93410f7538a72ed462e5494ed36d11514c97228caf64b942793d418bc91375277411ce57cc41948dbad45925948914642841a8f3a38c93395054cd44ce9334110a4ccc57a2929dae47b926bd24ea3aeda206b8d6a298dd473976ddc949958a44245765c95930cd7588a88b74d8f75c9af654289b35d264c458592f709119331c0a5247a8c952cab15784fcdd4329c4a9632b7392717258bbc23ebe6992e9b29cd79da74488bad9d43a8a8226c9129e53abe624ec934169624cf507da8af4e71af3b518b72bd2a192af39c35d933b0af389322ea4abd58aa4b09a22f4af7b975584994a861204d1519255d4b597647d8447a6562b5)
(br 141
(k 8 14 0x64a6cc30a9276a2a0abc67976911314896552448af5720b323d7a64a449d2d55ef70c97b95138d4728ea7aeece872beb391e14eb3d3e52292b916aaf7b898a776753d760d13e91f7b4ac9d925488bb2d6c2a89a367176b3a3afc594f733cb3966bb48857ace8227467aa4b5b08916887babcbd98d2c344488e6f250454d841237567cc6ca44881245313453a950f62bcda6c46216e40afc93b4871534991fea23dd5b1274ee9a4cd445797a4989991cc52211e599445e9acd32cf3b5489dd9c489366b2763dcc6949a27d13bb38c677a3d6ab1)
(br 147
(br 90
(k 5 7 0x5d49d17a57bdc94a8e7ba1c2a682409a2a3122688d1718af7b8b3a3a54545ea133515e95eb1)
(br 84
(k 5 7 0x38c58ca4719592c68e59d5929a4cac6a22ccbb2c652450a6ac6a215f59719055668e59e537d)
(k 8 15 0x4c494d042649b21dee69b447bab29e87a8e97a64929166a738d335109b5b9665e95e4a5122ccaf719762f4995397c98a824092a4c9515057a2bcbb38d937d0c9a89514a5a3491514c843a2caf2ed7214eaf64b943dd4b5668e4f6a215ef751d59a095151d3d9895112ae3143b291250d4da8a82f714347966bb5e8bad948928e9ecc429cceacd047199e53977516489e959a8ec45c9565994e5d97ca8d25a239d79292ace3447976e34f42e96750c8f39cbba69335112b52d43a69333158a449d8bb7a9437389516225252a32455e2e4bb2c53b2ae9d9dc4ca145c9625d8b32ada264b9c7b8634a48f5192a49562af2f83bcec68a76ababe41932851662ee86e7228a3254b11292eeae77151506ca54541aba149598664b9c4d9564c5762aed69195995abefa9d)))
(k 8 14 0xb52c44293ad716658cc42457a15691275ce1a6ab234c92a2bd428a5d6692b9045a65721aebd143a8a7a44ae4a8a62b14889335c73ae464abd3a2e4af5a8f751c81504ce8b9c4aeb3133a4caeb5172c8c5c992588e7aba92494955e858a35354949557899132d713225c40a8ca726d6e26d66d10d10e6a244af44b8d74c54657b250a2e4d739c4d9ae8519e6b898cd48564abd3a2e453abd6a133652249d2cea1a04a38e738903610bad9529b389d4a5674117a648c59f4b350d7e3067d2cd4617b1d50547b3ab3511725489aabd3a5ecc5cb2b))))
(br 90
(k 8 12 0x25e9b92b4bea24bd354deaf1d17247d2f57d3c2665e2a3679b951698915e92b4dc9ba829ad8d862f451e3eb92561274d5765ea0abca396ec3a782c55f4d4d4b0a82e514953e3f7517aa6d46771b15e264a9a089bd6492d0522408a6de45659f653dca6a92acc7eea2dd4713643a4ad129a92a04b5a8e47537aca448fb0a54a86acac6d214371ac294c745859e5ebd49587aa071e52d5fa394151d434dd6e4ecd54deb34da88d1246a38f29790e911ea42a3e810afa6ac292932b1aec9c5454116959544ba1236915b510c25655148b96ca24450eb37527613a9120447ac6b3699296910258d84b4d6442aea4c95a2044cac6c3518e96356468d3d3b122e50d19dda66a18681079a5a5e910ace457192ac24cac6bb33)
(br 174
(br 84
(k 7 13 0x52c5c9356bd5c98947a79512c522b4c6ca89762f43e8f72c51e8fd3d5e28d7252c94936a32c6622c44993a58aac499634b26daf331ca92887bc826f6750cd712d041fdee4394731b28aca5ea6cc482d053a33c6b99e7f296559365dccc196ca829eaa3a8857b4cd79494d0cb653d457c956327)
(k 8 15 0xb92bd4b0348ee75415758f8a0d952573898d94a0c1458c955e5647d5a4a0a6268d5c689fd0a28f417ac9cc08f2bd8f53fad252ca7a634d1874148c6c3252258842a6b595c8912bc9b9389b2ecd37a8853d45652365988ab16f4b26dae2b298d947353d7b0e6a7af65923eef1468127d873314f5c8f54c4989234f8d848c6e9658d592b3412b37129f612967b8f2245574f54b51cc666103811e4cca62b0ccc409fc5cac2264c9a087940d5c5697264b0252d2f41487a092f98a464ee5336ac8af3d4fa3d4fe3d6365d45ca62acd9460d622c572f59987a8c955e2cb9a477d4dce315a52e9b8d23ebe9729b9c7b110542885ce965415325f4e3ba8f556ccc29ef510b654171a4bc97cc6f64bc56ac6671b488cfb625acb5e35b13fc9c40857a45325859228cbd324d35cccdcb51))
(br 168
(br 141
(k 6 11 0x34dea7f1eb332ea42ad226cfe3d666a909b9d8b359e4e325861e5374ed3115aceaf4d37a85ed7e6991f3d6ca82e347a8499d6629ddd4b2a74699862f4d1c6af6b4a169a91)
(br 153
(k 8 14 0x23a9918669aea52eca2667ab9324b2a7aad075214e58e8e59e8d37a8f52159d18668993751ca42a65c61af6727d2b20ab29ea13ef64fa577d10ace89356e642f4c942932e355856d953d9ba44428c33255a4c8af6a899c284d923592b28291a6abd6ea4c559244acb94ac893518ab24e962b562f5b293b1ab5915a911cab99ea7455a625793b4d93153c911769b1224db96ca0de49d9451ae4a3926bb7a96119eb92ae3aa9)
(k 8 15 0xaf2ec7f0ee21d0a739ea15e7ac152f1ea791a287248f54c471344b1128f5137acd5ed21ea7d29a9e9eb8514bb2a7a7ad9c579eb2b5188547ce73d4fe9d0c9439622ecb12d88110a5b1af57b48873f96529a7ae15671ea8ecad46a914d29a65b28a7429ca33dea5953d394f520a7a92f72df53a2c4a717a689931f10a50d1e4f54950e3e53aed563266e27ae517af517a649a28571a444f57223abd4c95a1366ba8c41485579af571ae7f548938bb97aad3713d2ac91a3f6fba9d48e975264ad9eb9456aea49c98a4f754169a38c8f4dc72ae67a2e4d38ea144c63a47c85a691f48d1e49dc6247315594d9bd9522f7)))
(k 8 12 0x5a549187632cb310b4d9e8ea0cec929631fca0a92915a6cb4f362cd8faac898af4c90af1c68bb096ef64c4813f93d524a3b235919e699925ed04aca8e9ecc523270afa7a6253d1d4f5724f4a0e6d851f49ed0c71d664f5725e262af95a6e66d591f4b0dec2f4c971a6e9117671d5e4e2e56919e918dd2c4757a23e9d618c3649595c85ccf44ee7a5e53d276b291b89b12b411f3dd895b8d2c69dab375a0823d9c7d2ca8ed0c8eab28fb082e73a56879b09612b74b651565c95b3d1925cdd6633315e5c844a46361129146e9633ca0d5c7f165a0a62aca464e0c240d84912c2d2a3abacc45d6ca9ad066635c95a6f4b14da789ad1d4f536771b14f50e4a2c6b22466b331224955958c9ed2a9)))))))
(br 144
(br 107
(k 6 11 0x23c3888f3ca144992e812243690a22c8f44847a2d225dc559ed2f5eb24a391bd6b2e3651f3cb045e8774093e24644a049d9ec9b1231b31848c6f2e49c52676a5cdcd512e48c6cf2122bd27d1eb1)
(br 97
(k 6 9 0x1454ec254c23c88dced224c52712ed6184795bac4364b1a8ab612f3735459aae3e1373799b04489ca1131f4591f394c146d2ac9)
(br 77
(k 7 11 0x1371832f08f2ecbf5896750d833326f45058a44bca9cd3a3aa25e4bca8659d445dd6e5e38c8f09f358fa47b56673b0c13253735454b8cab978af4ec9dab3755b667310ab58945354ab538c923ca8d1455e66d516eaba18c12dcab8edb9957b5d7d5917653cee6e276b126e55b656727)
(br 87
(k 8 13 0x246a185199a6a97ab2a9156c111f9788fa1933a0ac42f5522f56229aa8c7c5397e7d2ce361267d304a9325aa2f4bf176d92da489765fac48fa86c947ceca8a3e2c4589936147841c7c8f88ba1a3d572718264a86acaa2546eaa68a9718b69765f992b1478c12a447ac55731157bc94323cb3b78bb23ea22c68e50cb3a86a72a26cace4e51c224d92c56da6aa2acced438f8a3c7c53a3e7d1765f9928f2ce3745)
(k 8 13 0x1515e951184a75f85f984d93484697a4fced273eaa49299e2049522cc21a47d54856d4549585255742f89f39aeca3b3cf2b1276224961633b3ba4e22c58a54b48ee9726e932f82b5264d2b68f9d45389f4295b5114e893642048b25ad29395b3bac4e6c10bf2dd52246cf2dcbf589230852586b955a4776086a8a3dad571f11f4328655ac26aa9e4e8717a0d4a2ab525246cf08124ce691afd62296a09d489102a0d44a391f2baeaaf8ab99ac58220455d64d1324613b428d92609d41564fa0439d5759609521572f64d444dd472eb572a35f918bf4dc5fb8cab9794d8f8e32ae66b19885199ea93444f94ec132423e8e2f4c1326a3611475893b5acbba8d1423e869b94e2c56626e5f5f4ad8faae4e91)))))
(br 154
(k 7 10 0xd70c16bd2c60860af763618913044c96360acdae344a9394a6b06771b186578ababe4613ed723eaf7b89b35c60a82af122c38dd145149d2ac9f60855a8a91504a1b055e51427d82f513f3b4d8a2a444db05873304cd84e2264a9a0861a749daf461b244ea647aa76a94889d2ac5e54399d158339)
(br 164
(k 8 13 0x13755c29f4b97d44a7abca895159b5c1933ba89ca16668873ced5351396f62ccd10af2caa8a6e76a9396d212f5069eaf30c57986628c358acc2bc9b9daa4d16cc6c549b2544d9588a923cab488489622fc5fd9d43a8aa4d97a9512a26c9caaf151549b272a6e7636464b9587331a2488af91859abd1f0b36bcddee3453d1873723e5466eafcee362c49da6c73b022d76747d43a889935562af1b248962c399d142a43d51d54986a22fa35c8ed3ee2c4af4579dec92a26498a991765e992b291d6293ba8aa5224cd2f30c2376353d7a4f966d7069d485e9671b48cec38ebeaba5e27b5728c54b64b79bc7435e46779666c8af54d156339)
(br 104
(k 7 11 0x364a2aa4918ab9b3670d994aac60b54ae8c92c45391ebb33cd9b3d164e870bb2cec1999672ec7785f27a8bae959326cf450ab2464faeeba326cf3712fb3c6e4e5457138c59c9f99aac4cd27b3d1662912aeb8a5e2ae93182d916e354ab4997109360d9eaf3111e34ece515cb3b9994f53545396365ec948a74ce76216ae1f46f2ddb36727642bbc2adb273937abd764e9b)
(br 114
(k 8 14 0x2551f13e8924e99849a349523e89a288955abc20d564fa3e46d2624e85236931269f53a444bd1b53a1c267573b855c9c9492955d573346d0a578ab46d269b0e240893d5c5b07d9493a4788f55ccc9393150666277678fabb4557897c7527438d895a204235118449eb289488476ae57a773313e5599f2746d36a914e4cc4cef6b3d15274891f53d43117771564c68a690fa8f91e7b2532f5789ca74a36193b085aba773346d36c91512042cf45a8a82af1852b9c63f926915e92914f4515e8ea1c23a852bd4e3f885449269b1068f92649c47164b328a9bd0d1f53a45820f697abc9b64828cff1f23e8928248a758699)
(br 174
(k 8 13 0x91304306a24ce8b1b13260ce499a7211e7ba72ab1829cc6e9e47c2c54147a3ea1cce8aaf0b15458254860962a0d155e20c28d164f91ba7858a8f61506868f0aba8acca8c7d2327182545614de4e306364dca09632746e8a2369130672d70a1ce5224ccc1378c154460d049bd7ed6acb0c2ad37609472af374e8c92c68a5049d4a5454dd522d6152a3b1c9c6ba8b239c8b130427545489372712227582c3129514fa8f8c328ac947abe66ef)
(br 156
(k 7 10 0x56c5e93463147264a95e98279276bb13a2fd2224592122bd2553217e64a44a3abd522749ea9d83231569b8bd9e848af45daa6a24ec649765edec5897785a3c9c579864dd451868f48847abcc34e85ea449d4c84995e9d6487d11e910fa47abc5fa6d5229d3716253d143ba758333)
(k 8 11 0xbb2747f24494a8f5726ea6ab37529e35585a3a9aacda4abaea304bdb4aa4b489d585224ed63ab95727440a445d97aa9c289bac2911615dae6b5d5ecf513626aab26489127562304c92f4a5aed52355593244893ab117a5daa6f660cb5ab2598a95e992a710264ab2bbb3d14579224d87d1925fa6c71a52af19259e6e911225893226d529da88a88e65786b4da9c4c5364c55f29175b3cdca8ab2619314d9229d6094b1365da4ea72dc52eff4724e53d7f5ae8f7b16e5899260529608bb56d4bc98af34d5112257b06d618264e645057649c8db591ea9bad9e8b33)))))))))
(br 145
(br 144
(br 152
(k 8 14 0x555512a2abced6b1de6aca3598e533ca34fd6c22dea49ca9488a952aec56e5e277775ac66d6e6e19f5b56555a38544b154a44cd2e6a1abeaee32f255557a3845ded6b1494895ebba894926ea3af4dbb1e5def62c4ed4fd5eb74514bbeaea68975509822045e8f23699ab1285f263579ac8479c63ba4e5199eb1304a19c85dd1c77d6c9d89396e7722eaf5164d84193a13a8a915ec1bc8af157a3a66ada4456d234912257b244895ea95882c4a32852257b245e96257aa6a2d50e254897afce328e93a9ef63b4a4ac5de3bca3d0cb5cdd162a57f3952759899c9ce528d3eab)
(br 164
(k 7 12 0x5b9526ca3aaca76af28ecd05f86f7717e8728f3b147a1abd5256da257caba8f4328eb758bd458652768b1a8a6656e5e5855b2b6d72eeb0ab73b5668e2a2b13b6beef08b7a94a668ab474a2a3aa5133b5b36ee28ea52a2cd9d91b2adaf37)
(k 8 15 0x27ea38b75b6aee3173a3acc2ee8ebf0b1a3b5caf8c1ab869ca68f5b1562bcab419272dc6aa5255d1d6633ced0af459565dd1d1e28ebb5f8af28e931925fbb49d88b57a9c559265088b2ad5e5bd5f1a7479dac5de30f471169fd5d1d1454ed624ed52276bd6cabcaba8ecd71d0c5199e08d4fa84a95d8a95e8734ed6e5d53f5f93b266736095509ca9ca36c92a55d62549f63a2ee9daa4acac31d112af8a1b09da998a155ea3274884cce79f5dd8b0f614264a9d7655c9c499b2abd1467a662aaa72cdb31d2865091edb9de4f966327162fcc9baa3b3b528b124c29566d91664fa8557093598b138d3f3b6689f2cca346c2850a48946ab0b351d6daf37)))
(br 156
(br 96
(k 6 13 0x4cc9d4a5452ac5893aa29562bcbd9e96faa9475be877b15f712869e86b95f3d5ed74e51ae2aef5aa959a18d955e6f3f28735)
(br 100
(k 6 10 0xef17a77d8c4a97b590b76b93750d4b450d72964aa1cec1473f9b855cf6872724acd15f2dd43b893dbd9452ac7c92a54ded717797a14b711562fe8b7b7285599e6694ae326ea2dcc3b9ca51afe9331)
(k 8 14 0xcd224a913a274e36113a16e5fa75322bc5fe34c78abb8d945fa75533113a335123949d335322fd434dd53510ab6ba862adc620d26152e327698a743ea9d7e668e324c4eafccd598479675b33631d0d7691116519ca4cd225496e5da84146cd24e6baf4bf9b8adcecd7928bd2868624e912944893b459e8af2853b28a55af45fe3c50dc45f8a9274ee939462449d9ebe4ab89ba44ab9aa9ba8aa93b973518e367d24ab8bfa29562966ee598ac45284e99b614c94235d272873b515622c49ba85532926e156d75b93d157435e9435d9372dcbb2f6ba2acd718a9eaaae30b3b597655cdc2ecabacd0e7e5852550e6a156d756ce350c16ea1ac63a7a99a6bcde92d9)))
(br 148
(br 114
(k 6 10 0x15b131429276555c55eaa98cec58d2428e3e98a4e871454c69234c7b9d94920c99aba942af432867115b315499219a8917e712656247c832ccabd0d82af)
(k 8 14 0x2ab7b4ccb0be499dc44dee21847928d57b08a9accfc526ae8d97b28c54d5e7e2924c95aa927e67811375ed27518fe27d3f49eae3449f9982b49949942cd2ae9da94ababd524d53f46c9bccd3b511426487d2bd2729562324778b3a79c6b1362ccaa2d16682fe4a4cb345f93355e9eaf49d535d1f26485995ad13244fd5a4cac59a2fd5122481324599deb14e91b17b3e687270ab2ee3e53d662acbba1cfd534527e20d9a5d84c943775948d2c4bb688a7c6d4509950cc560eee2dd43316ca5454358cfca1a6f27598a7c94990b39fbd5271663b906a529ea1abd524dd270d7d7823c1aaf3f4cd3ed92ba9a96d53d434de7e49d0e0d95167eb327dae4cc8f8b39ea873f0995993d4fcd55ec1))
(br 152
(k 8 12 0x2443f946a9394b1cd4518d52aef7492765ee934b26aa49a26098f4d549a888b63c9f4ddcb572ae57971688af9a82fda264962913369222c93056ac692648b154a44549572f5922c692a509d649432fc9558982af72d149eaa229cbb29629d1629d56efc789baec76aae6a35d431daa394eefbdc9c53855d445dd14cd0afa2957a8e65f238c9d51429e8a66be4a3a8a55b96f62bd372ac5295f4530450b36e22b65295e5ec9f55aa49b89f55b946996e2dd534526ea2b369333)
(br 164
(k 7 11 0x6ba3a9a9cb51058afc54532bd2ed2217a52d448142d148fa6658b345154b55dca236a9396a213799d15ea276e528a85162a95291d4d416f65544898f8ad58d159ad128a3945463e9ed155e2a247d434890a544b154d154a091206a258d159ac923aa5aae4dd3da28a3bd43169f3d0a7458a53b8a5334d759cde362acc0aa31d18b3d28647d432cd6e2a31f54d167e46cab16f454de66d9)
(k 8 13 0x1354f4e527a152a19ad74a782cd4a43a15a226ea1aa44ca75634519a2764a3955d9e93d1b3892aa489a2855d68b7114f50e6a4dd43a28a1d167a0712866a9ed745b8e258a9e29527a1a6f454e8d951d1d4d59b6112247956a789155e862e29fcdc5897743a289d9455790ee528a9d0d75cd7a2cd5e2ccd79d93f4ce3e919e93d126abcde6a13232522324994291f50d53451124c9ca6091f50d2554c74a1a6f2726a50c54aab1fa291f2848992b35a22874517a649773d0879e8a1d153db8b4449e7b5d05dcdd1fa28ab35c55d3e4a49ca521caf17ad79ecfca28d79e8a513ed7166cd9ba4b356cd444d472cf6ba4759a58555177434f68a3352727f1d26a5151f1af3b9ebe6a24f4d1574a8a8b351352d6a2d767b273464faf64f6e24f6ba9accc585f22acaaa8657a9ee38e95550e8a2ec599aeab9ecfdb359))))))
(br 141
(br 158
(k 8 12 0x2454126a616a653d539ca82244b12a258e9485516922a74114f396084894aa2ce49da8b4964af4529496489b5053960b945ec53a3ab6da5451352451d4ca53412a65a476a467f396094b2ac4d96e62ce4a6a5f510d730e83351415bf625470b530c526522a096253d3b50d25b2b3142a2889214d9a8a9214942d145b97659b644c85fa9f3b9493ba0b0536524a28fed9252a4a154a2d2892e2c4b648ea4e993242cca59d9ea34e3b4950522d1)
(br 155
(br 159
(k 6 12 0x689822a2f9c6a442eecd30eda8e9af21186bb8895dcf530eda2e2a4d963a1db3915751938ab26dae5955b5469ed91418ea9f330f92daaab66821af5b9095bb08afd556d1b264d86a257e9345)
(br 89
(k 7 11 0x1b31d4d468ae2596c345145554ba7bc8461893be5214d5b2242cd549354cd04186f9a089db666a2e2f959d35a2833db254d142ecee43510d1a28b128b51909a75954f186cf136a7986776cd2493a424852630cd749d7a49d4209b67b669339)
(br 179
(k 7 11 0x4cca2dc4a2d845d66a1b355b68a2d6c9d99b47afc84628a916e61be48e986bd396be93ce416e64d15a216e64d15f216dc5aeb2f1b2a39da5b986a2d7e4235d271f3459ad445e56547c64d468a2dcbcdb55f28eafd464226cc52a46beac4d9ae2ecc3318a7254ab35d168d176c5ac66b9877f136b1986776ca6749)
(k 8 14 0x2dc5bc84a28f79a94530cd790d44909cb390c3a8a6a17642a6c975b98b4914a8e89b25d861cc4ea4c975f8a9136d130451692d95d850bd462c753b26b27538b74d52116e5ea4272ce47c8d99a9454ee435118a3448eacad9b18c5b9a9f49d19dca3a9e47cd7b787717653d9e8f2debba9cd71356bd1e29d425263e6b94f76151b8951ccbe4e528b5d0c5545b3492a321c58a1315c6324d11a2d94845da3cd728248a84c54d9454d5211f272ce4515a2515357c8c5d1d3b90d44a283e9528d2e6a79dccf6cd274618664951689829117a52592545a260d1454aa268a6a1ae8d14e7728acfa4b676e8b))))
(br 146
(br 104
(k 6 8 0x52452cec2154a294a14db649d91da8893acdb2912a23491d4893b475274d94f4753b49d4aa9094a944ba4d6656d6e2dcb129e9355894a4c54a257ecd)
(k 8 14 0x15f14253cd45da6c50a82b7142284f211eb1285221f48f14ea14ece458942294a12c5221f471204a1106369022c8e250a453b5d2a64091622dae34c4d96e811ae8b9dc845894227693a459238c38a3c930d7ba90aa52c4ab27693a9db2bd12213b9087933502a509a9ece240a745067e26e9251ea63d49b9aa45b22f5531365bd249cbe429d415b98aa8ca521589394a47aa9e4d5273b87b504914db642de772150acc6a9a65e96e4e5295f899ca46c9925066aa9d8d9a4e4b4a67292529caa2c90a3ce52250aa2a0b649c9b2f52666c992cda78999b2b1292325812c67291272a10af26d4e598895fc85419d8b32fcb8a82a8d3e3a5a45456653951a7b64a8b264ea9))
(br 122
(br 164
(k 6 11 0x20429ea2b2912912663095b38ca75eea24497b224811ab5194aa44cc5b9cc89908cd2a652b109dd9d4e5454759899e2d63ada9ed114ea39622bcab6693f51d7621d861af3f2cb4753d6ed9)
(k 8 13 0x54c366a6ad8bcad35356d5d7ccd54d1b2a98b1aeab7452d25f56959563a28cd5a545596a61a345adca4b38c135e764ed6b54e662db539f857cfe520e38953454ab4c19a8bd913212c4c13645ed526c8a72ad12d1a2d449aa8a3651d12f7c897d9d3f68d16a228a9aaa49aaa6b32d2a896756e8ad1949515ecd30d3a3d14b396669a9659cb354e8b2f182c092f57edb3517658ad2224b1548c1adb7b225b33f1c6ad95b304abb3cce422249928490aa49095259b645484cb64bb59b06735513f266d1a892f4cc99a7e68d468a544c0aa2cd163451675316e598bf54cfc2a6d22a6a22ccb7a2b4652584a11675314e60af454cfe734f))
(br 162
(k 8 12 0x24e5b932b13044d55e52aa42fcad6085b9b49958accb1979556ba226b65549952b4464ada225a651c61d6d6e21cba906a529aaa912234ce67abd53210a9b34af1472dd5f21549292245e9669aa642259a57aa5820b3aaaa64d6b6cd6885be6ca96cd046694a3251615ed94d4528d92155f21548a93049fadaaab64aab257a2a4536e655b6454932c159967133266aaa52ceadac6bcaaacd68d44294af5482dd5ea9908b32dc5bb35a2545352dd9219ad130ee353db349)
(br 160
(k 7 14 0x1555458d5ecd94bd3327e59d6c9ad4c1b5f2609226cd1c598c15b85997aed2dd5e61cec346ba5454d5567e2da91334afa38d934456aa45d956418ab59dac2b5526ad1c5ebb6a72716e4592a304d95e8d959b5c28eb3489ae27f51304a4b655e49ced2dd8614236deca3b6440926a3a459b4f)
(k 8 12 0x2cce534454d51bd9815b43445b54a96d26ccec5799a54d66688a572d1cbd9815b4a5b48a55b5516ccfcb695dbaa6618351179a3d74549a65bd355e545860afa6cfc54ccc69aa224ebb3b6689dd44a3a76b76bc845ed51334a55496e2ceaeac4a9698bf2b45f9a65babcc30ad5496ecd27ed7b6850db4a7ac61a690ced4a4ed4f57decc490a4cb665349252a4929525ae36547574769b2bcd4c2cea72915e61be4549b3491821b2bd6bd46762dc60abc5b5b299922cd2a2a4b0cd7b18509dcad344bcad2f92d23f99148d464f35)))))))
(br 142
(br 153
(br 96
(k 6 10 0x55cf455cc44a4949576798a7abf2b22ae7e549ca19b5968c7c29d561ca68cc5374f2520776727c98cfd564f68b430bb3b97e5387724c42927653d450da227c8190b653737)
(k 8 14 0xa9cc45793e71224990478deabb58448deabac926912622248f48a425b89147c8961976a50895e89161891a8ab42ae3ea1a6ecd29aa8a8a294b724e724dd9a3945e89372ce4a1b36620937793ecd1269c932e59484e5aaa9957310f5ab9265ecdc5797b4390ac452936262aade45ed664214ba8a42545215d9514857f594895112549ca4569565b97f791415bd659ad111e55922c094d5153958aa22ac11ea5a99aa55ac6621a6286b150531578bfa8bbc9b8bf26e62e50bf9d8cd314bf4d97615ebf55cfe524c46a9574324ebb9373790893294ad2fcac926bb0fa52adda2a90a524d62409715652247d4f15743a89415647925259eb2a0d8cb8855c96cf51688c32ecb593753eb2bd0f2a8b46a630c4f9529b4ec9baec50d062876b47936ab9f8558a94dcdc26e6e71d0e42d9))
(br 147
(k 8 15 0x23c8f976538df6b2dc48d64cd27a9ba528f97653a94a899aad27266a8a5296e40852902e5336522a3434de42b114fa886294a4096eb12d65bd06521ef3790aa42dca520562a884e54158cdc948b19baad459f8bccde42242c7a94a8df42ae86505219bdac9ba4b59a9b645d8595799bb653d1571f1762ad665d1b22ad766fb586cd45294093751456953295b8a2aa7510a75b95a59ca54a13d6ca3eb323eb70d948af44395148aeeb2d114353ea25acb716668ca435545b3aa75128a346ce364d1a9d663e514aba8a50d56e5252a29294e5573f9e84a5a367159504ace05396ca8b3f2fa366b3532765b6ae7bc866ec1)
(br 151
(k 8 14 0xd93449490e3153e4c92926556a90e65589994b042649f9d87f38cf74d97b558872b4c530468a457638c9b2ceab9eebbc79bc52642a28f74d8f74fd455d8e3a595713b58982549b321252719573f516fa36472bdd45d0a041a2e5a28e39f8689526cd25379094f9c92128b7b3d87d26e9121d762c72938c9fbdc5ee864de77211c63bec69dce5364fd3927f4327e3be7363272a1ac7a15594f50cd738d37a5a4ca89ca366a64a4f7a2949554ef2a655cc4baade678e5949ef37908e352c949c69b252bb2faab9f8bb3649bac455aa672a5)
(k 8 16 0x55cf4e552454af6728d7a4cecc7afaacd4c6c96928e5230d1e58ce31af530d76c99a5492960dad1654472ac4a8b4453d5128e52256a66aaa45ee52c10c547aa6d99d8b1344e5122519cab4aa4a996994b044091ed95d8bd10ea7b44b11a258b345ea8646852af56ed90872bd4fa899a23c832cdb2a908d34d2220d7a2dd662bd52c155cfcb3ada54d1658d4354cd55d853ea2a9162cd0bf20d52c111241b655658c9faacd514aacafb537bd5c4fd52265511334950466952334a9559499d8915dcfda216e1677b558b72a6762a5773f6c82dd569d8b75dcfce560d1430526528c14d88b0bf334c14ec8b2eed652a3458866acdb260a6ebe5f44852266dad59294489364854b6d0a730536a7a775f548a0aa6a4b64c1628d91b260a2c6caec6caac5491636556395767bd5c6cd163f37))))
(br 146
(br 147
(br 85
(k 7 13 0x11f4cc9d4e49c856937594e48f83fa2d7a8990a845094a5d96e40848a82c3274cd4f883106c32dd66214812257ad928e40ac4215de1125794321242854591f408912157ac911f648c9564aca264226763166b3aa7514fdb214ad92c46cd659ad10d1b3a7e22450b45de272c915e6553c58bd45e962891224399258b451e112bd2dca7b24d14187aac536484d523e58b4566a9)
(br 176
(k 6 12 0xef14e35d1753117631de9b9213547d56756c58b34dec614e599f559a9aec6a9794f6c6a9dec908c9669370d64f8bda8a427d2a7596cd2c7ba7ab28b335e8f3b)
(k 8 16 0x5a46cd6531162565a115381508cc952a198ce4afac6a18ed3147a8c56cd8c549a3431df332bea0a9b8b4d8a09a29a8d93267f5f19268d64acd7464959505b3631513bd5d346b3432b277aceae84dd65a3335d97553565054c84f93453e7787753cad3456759a59412f2ae99a27b816cd66773714764889326a2565313253a274a12c4c99c89cdf453e73471364395f591395455ec954b5444867976ad13689aca721771f08f29d774317656cdcb35486197b335945dd1df2266a50c32ee42ed2727cd1d6219b31564589da99a8f21173bd976595429d97b39242485395494b5ed45924fc39abc9ca42ace44bca4227672b1296286a911e53af4b35dd44614a99aa8e2beb3416c9332b365282acd1c564d95da962b2bb52cfe97d45a353)))
(br 153
(br 102
(k 7 11 0x9b52c98a72b10912773f40c845641ed57516c89fac469d44a1949499c93b9086794a55d4c478d32453655ac662a9242245b224542245a1136a526e932dd629f12628cd352a8e28c4da7cab569372ad7e27eab4dd6ed1)
(k 8 13 0x364a8aa4a117758c9b54b4450922286722ef2154af453c9b54afc5a6a2489b22944daecbd2fd524eac4ce9da3d936a58bd5589b0f72dd524faac6c9934ba7abc50937ac939b1850ce69e52ca5937372ddde484aca9ed95e848b645e922a14fb0c535622b49b508c9162344bd64a46a24e89d1225293ac915e13aaf7793e17e915eac4a79ea27d36a19c8bd2fcb12a65593f2b655d46ee26ebb2aec62a2aba7a44ada962fd7655a94a59472dca75d858d4556af0fead9562c6420ef673dc971aa4ea9ed224cf52bca19ca6d53312b2adade34c53a6daa26cd3a99294e8a72dcc526db214ebb2f4bf29298a4498891286ba6ca42af1317191e576524ea944889d698d52754e9b5489b25d472dca3adee309bb3a9cbf1221a4ed589434f2bea7d6e733b))
(br 155
(k 6 12 0x1a2cd1ae13ed166d2c284a9ba95ba88add459361f4e0b7b3d6d53398a9ab751276a52a2c3335122a44fcc4d7161bacee5e26cd71362fcbb52cedef2118655ab64c45498b4f7bcfc549426b99b39)
(k 8 13 0x16350d5b262ac99a5dc5ed565dd66865642beb261ebae3162b3ab2d59d84c6f6b38d730d66ab1226b986d5ad9312ea69cec698feb8aeca89a75b2a3931599a952a8dbc34e829a9ae668a934e623b4d79ddeea7210b335ea654c50992cd0afb496f54d9aa92d35d15262b667619a61d8ca89536c8a9b36f74f2a731559751b2af14a3655f3b2a33130d7635cc30c35dbd469cec6cd8c6c9529d8d955d3eb73f1b266aba2a4a7b64b1a62d1a88ab2c34b1b254a82334d934466aa69252ec38b2b638c73a98c9b096932458aa2a96a8d1284a895ec92a557312c25595b15ed5584a89ee57aae626bddc1cea63dca771857a4cc96acee4256c6ca6c12269a6d62326a21929b2ad9a07aa5fb69b156af54cc4b98d750d73a5ddcae8ab669416cd8cb99655bece314d3adcee7f2f))))
(br 144
(br 155
(br 153
(k 8 14 0x5d4671aa56d444dcfc1aa56a6d3eb10a9baa7ea8af4bf2ee39850a2450a7d394db0457eaaba95f09f3f9de54dd464db5222ecab528c13dd39157afaa69f4dcc4ba9822ec5da7ca728c53aad221da4aaec53aad4a302a11925b95f2b276a7cb760d5c27d82d94dc9cbaaa26089b2b4ad9cc294ad28dde5be9c4d96e14a77394a377a2428dde5bce6b22b47369d3954c2b5764dd7e622978515689286ad26e4e24e4696ea11775b252a9d2cab0bb21491509829b4fb0c566ae8fa92156851592a5eaaba92ada889b2ae7e0f64da24b124d82cd)
(br 147
(k 8 14 0x616b2892daaeac329364585224dbdcc2bb43dd4628ca79d8a919254a4427cee56b0d761df590a7b996753193431de59dad56182ab2b2b09ae4dbdc5597630cf5b5ca4acabaed36edc55cc1aef592ef415d9411a3595585595d5dd6535b995d173bfd65579d9a70ee68a7c89a58f530c618c17a8ed4d9b430652769ee41b5e84b58abd46765ccaadaceda08c95ac55ea29cdf4544f7306dabcd7555a9e2c306b25486895260d651250c2b5575314a4ddac64cedee14252936f7679790896885d9e48960d64aca6aa9a76a92aec9a88a8a6a9cd4c5ae3e5ad7a54e77592f35d0c95095944af35776dd4b5aa6b984ddcf0635c9b09b60b66f262c9896630d82a2aec35cc12cd4e166c15dcec325ae60d4ea211e53aec9b08f29d764dd4d3b306bcdaddb5f)
(br 151
(k 7 11 0x736acab2ec28d566ac27e62bb28d37731315b46ca8e53976c14d8a8982f54c557530d5a8982ba97555e62334c335eda5d56fbbd6c3d522293315154a5259a355866bd2c324d9ba94b55ea214aef234a914647d38a728c9b39852aeca711a54a8c3c9829b44851e8c2ed4b537b8408bb364a937df426cee469469319a5e9865da953f3b)
(k 8 14 0xa4dd542518e33d556304c956b0cc5a92cd294b995ad717a6096e62d9a2a2a93d4cd4894a1dc8d2eb512dd862ddae54d5b4ec46aa25bb0cd723e9c4fd565d9679d9574fc30d6f67b58a1344c111aa89decf8bbab9dc3891a7796f672eb3fad975234abd0cbea9351a99cc33d6e564a95e98207f45d0cac9935116250946ef176ada76b7618ad104a2d254a183590712a7168b17e5196f3b14628d275b6695b4ecaa984ada76a3071a8d4dae8931639858aa67657d4955c60a8e306b37356c152d55d854d9d7e2347733a32a6a9f60ced36116a8a6b3b0ff5b26dae136a1ae62b6b7450bba1ab73108528ca95f9921c4a95e8a95dced4af7))))
(br 153
(br 152
(k 7 12 0x5d4abdb461afa55eeaaad6425cbfbaaab4728e544ef27eaf4d1494e562bc95b306a25445d97b4e5374715ba8af3590af548ad6996928d373bba9512c6aa4e49da937b27e9ad527256ed652571bf8a7136bf56c4db8eda1a78d1829cac6aa152bf38e9b532aebdace544ed9f93e2877b1a6bd8d32dc9bbaaab674fe8e5452734c6897f6d556a6344a95ec5497f5327e9aab)
(k 8 14 0x5793b6199a30caf336b2e32a24bcc1bcacebf8d32fc93decf63d4cd30eb64ed59157bcacf275dd4c2a6a2aca4e57986d52a655c60ddc5f1ccafa898625cb7668bcd4ca0951359076793aac354ab93844b0ccdac829ea6ab1626aadeef18224e4da9d576716bab8bd2ae8ee32b226d529cafc38cbf26c771c697b389b538d36056dabd6deb5529623d7619c974d8a3dec25ad2278776727d562bc9b136d52f6b393eab9388f2ad5739c55a5caba526a9575949d8656cbf26cb7a3c8faaca8a8ee366d0c2a277a45aa2455a6889cddc9b1395fabd526c8b730ca517e4b94e5ba8eef28eb3bd67610a25cb7568d3a6db471aa73b668b750c2b552f51866abbeb349))
(br 147
(br 152
(k 7 12 0x2a258b24a3ce450ea2a90b16495228659e2c3054e76a0d5f408bb2ccb5a965da9c579363d4af5dd0cd747853d9c689374335ce753047ce4f7a3850a046ba3c5697af9326a36123e1ee9cac68e32429cad488ad4395e4daa6a2d5056c7c8fa3d7617326e734747d624e51f5454e15b537b8ad26d594e5daab)
(br 170
(k 7 10 0x1ab7328a6095f5308b4fcb3a1889344ada9aac558ab579591a353badec4195615aaba99ab6b2d65d6a62a71f598d095eb31675147ece365531634b6b8a13043f976a92ea27d5eb10734d976a5956d9a1bd4a19435ed6b8f854bd4bdd0e8e52c2cd4e5dd0ea2ef)
(br 161
(k 8 13 0xab3545d8a9151a9e45562ecaeced59a29aa2b2ab356f773197a9a8a544baafb592b3450c145af69fe15568911e2954e24566d11592765ddb579a993b2ee8a245456a8459cc5e6a61629145a7e8927e515837b55ab4b69414e4a0aa36d13f7d2da204f95a6f35da99516a8b68b1bad045e6a75d15317658a2d12364571ac7f2ed3f514e556252a8db4a8ed4549b2609f262c832beeed0de68a51c4fac4bb2724fb66c2f50afb0ab25b6ae2f64a54544d655d2b3578f85754dc5aac5655b4576856db5851774515a509eaab858c7cbb57aac58b545dd86a2584ac973509ea2c6ae106c157aae8eef)
(k 7 11 0x15d564aeab2536cf45354acb16bd9575748123d76514516829ad9d3f2b347559572a3596adccacb36418d09ac56a0cb31512a6cea3e2ca6df556157672b3736adac44975634ed3673a2ea7d1579b156a92a2d5c88af2acd8b2e546fa56aa4cb945449f42d7414ed125053b56d66da1dab5b1ecbe6ca39f455aea418ab57aa4419afba8a3a24ad57d66f214da2aecbaceca6a8220cb39aaaecf53))))
(br 151
(br 152
(k 8 12 0xb130426c4d9e5836919e5f95a59976f9136c9316438a72ce761edae19f7b17454a7d362ec35ea2ada6ce7530a529254992811cd3651d5350d76a5d14a1aa228d525d8519079b2fd73ad9a74e49fa5834677871bc61dcc834db8c64875d091f2965dd1c39a72557475b5894531ea3dd6f23e448b24488852853652d5ea9a8b54a38bd9fc938f9ee3bc529fcd326d4e1fca95d8f74e4b4a9254a0457b249ca4d62ab)
(k 8 12 0xd357aeca3a9aab14a7a9ae59cf55b5561a6a6abd77531ae618ab66d6ca696d2bc498af52a36a277951334baa94949aaaf54953344c12a5a73b0aba996dad8a396fbbadb5b0e34195f4b7ad54224732526aded361669739e965ed4b13e8d54d5652c55e2c26dceb3db455ddd9a52d8b13f55936a5db4caad3776b8cf38c47ef65ef16ab15e61aed4ba286ae3d7b14f532f6b31365993ef52f6ef187439ee53b8e774328a15e8751d9a35c5597745094902a5468c933440a9552344a969cee3e284c91af6d2ba7195bb09ab3b15164d3f9dae6a5d15de094deca9ab67327ec2245aa4fc7956ac44a856ef63993f6158b642b5395f99a5eaa5eb49))
(br 157
(k 8 14 0xb6a26b7891465794a54942712daaea14618892fd5ec11415b6b610a57db6a25b692acab42b54a618ad578c32b2569b461dd45f98666d24bb90eafb7a3c2a57e5e82c55331488bf15258af55e11a932c59a1428725cb761b8c30722a4af215264ab494b06da1b36da6949536ce1dc5254a669868d2ea609a77f14a61b943dcee5d67e59a8eb66542de8273dfc61a8eb2182a6a34a3aed14578c595e71a88f735ce74d471a1935294ed468295ee5ed139f14a66982810e7a2983515485eaa4c11dab169d4c1c48da8864abe8611c58a442d92eaf54857aa5a6d5)
(br 173
(k 8 14 0x2cf5926aa18c1364b1a2e7c61545576838b069244ada0ddcbdb222dcba19cc14d4acd15434fce6305128702169241e24ad4fd35a2a9455aa61c4ef0a93bc977708e7ba1c699de73488a4d4d4552cc42590e34cc139856db55923c3991345358c162c871067355b34b6aeeac8bf946b1a29516a82c51329354d6604a55552915a5f959515133f55894d4460b4d353db5c4c53f16ea4d074e5f549c882dd6250982ad162bf398a4d04609f272ca512c3)
(br 169
(k 7 13 0x55ccf2f4d130460b347a8c166d6476aa254cc466a62cf8949c7451cd5e1cdaf7b193a2aba3b4bdd668298e2c6989abd4d72a2548c169cc6f67b141bab165c4953055e2944fd52a1a6a69abe8a34c3fa1ce76182c55ea9162d398aec6095e51d8b1b2832bea2534c115e719a8875dc48cc4a508360b342f6aec33f89abd44bb351a0b198e2c98a1ca89ea669512c662af5487d2249723cd729da6ab)
(k 8 14 0xa8a9aab10e6195ebb2b235f165ed7d9aa629f9354fd3171857aeca0ab37b62e8a565ab5704c55e6bded56089a2abd7619a6bd071747055db59a5b6a22ae9a19a57986e34a4d5ac8c5d04949ab3f27e1573f4d6dacd27e355296194166d9b5929a4597662d566acc6ae354356ef2962c2c5165d8e72c55615ea96acc68f6b073669862aef535d5916d66ab2e309766a3c57ab29a959c5d15162bc4f19b7b1f258986566d246a2c6b986b315d556f65a48d459662cd9a6b97b38cd5acd04bd8abb34d7b6ab2a2cd46ba8a6ad7f5a6b33f55843dec73224c315e52986aca9a9ad157743))))))))
(br 162
(br 108
(k 7 11 0xc127ea9132d124e59822afaa928ebd9f9799a89fa66a53352768d442dc345565dab735cd85eadd35b7897abd53410af5e9663464e2864f5577b4ec57aed5b9f97553667590953446695ea9998a956471cee7f49)
(br 96
(k 7 10 0x12327132cd28e2f4d1448aeadd474d53213355a76cd1aaaf5493b49cf72767ba7f890bd346a69add4b9d5eb34117e498e54d4bd648d14d53221c45b34af54cc4166ab56c59ced9a6b9864ec8350cef29e56aa45dacd5f29)
(k 8 14 0x2cc5fa9f5b2833b1064ca9445a76af0ab668ab4ed5e52cfd270cda493217e4727e4996f6511655d3d5215e7116e9398652ab49919a4ebbc66acc389322be7e93aa652b1133428a90ad54a1e4e1ed3b0b12ccf75b12952676458f68507b22d3b58966a952899505315245254a5453d98afc9888993aec26549a8a7ab348858b4c69d442c5a749126ac8932b56f410e643a9e1ee44adcad1a651ac4b3359652c4893de775b0b15193b5b93b59a2c3990ea79c62054758a4e54666ab66b44a995362d563448b322bb94eabbd89130d8b58d532bd335d8ef2dd35ad8e515b98962a9346521de9faa44c95f3515e6b922bd15a6aca4529314f522d1a885b9de8515ea90a942932910ad54b3692c9)))
(br 147
(br 85
(k 8 15 0x6b19a56a145a551449322b6b254d3f54451ea76915e4dd5b595e8835489159b042254f5e966d91122247f4c9b22b38934d221aa556a6c12a50e54d9ad11531ac857c932648f92cd3a132d16086709d56a9f591f4d12cd9a4fcf51669fd3cd154cc4668892b4a8a75de10ec1688891ac58a3c60a0d522d36b14b7b59ca45e9a259a7e4e9294dcbd2cc4890ed160899976b5d6468d36a33d166bfaae152f966cc3b58f53446c9f2948d3a8e14569a3591f42f50659aa6a6334c9364a9be8a92d6a9e9cf71ce6f35)
(k 8 14 0x183411b260d6460cc4518c3c3b3666d0729262be8a31bc8394a74a8982d51a6618c523caf29d662a4b3519695eca34dd7d14659d4e6a394f9183595467a28caeca4d5167acd4e833b2f636aae518fe55c7f7285b0b77b55ca31fd525ed571fd82183291ce29ca3c5af7311a25898341a987f19e4ed6653a444ed9a54a8c2a4c135ae628f17579b83fb04a8be4619525893560d04619925898254cc53a8b0d92d26c9472950676129418a7cd931b9d4caeb56f67b13fa8a6e2a4e5306a62a4c14ea7a182689b3534de6a3646ca44c30c5b9b16a19662a66a2bc8730eb239cd3a3d4c44ab215a872bd52d5a08c3183a110e52e2cc50b61dcb3378b169abe52bb))
(br 153
(k 7 13 0x15751276c9304306a252b445b94f4ed7a68b6450ad230c55b36923e461b8cbad4eb217ee32b660d4c6897a54aaea335099609b2575755dcaf274d91b260b0eb2364c32be7659cacd6d3b15968952ab66d04344fe2f4d35593a1a75314b377283f95614667b8cabb49ca911c69b93a55a941635155abd524ec4ba6e4ed6c54aad9a2eaa8b549d2ac61cdd8331)
(br 159
(br 85
(k 7 10 0x48d445b97ad91354a4c9a8871235b250582c310e545ae1b260af494a82a9a7abc689665dc872bd4f548f94a5519a8549676d2b6a9d64b5ab6949c6a9d3e82cd26a779a62453a264c32bd821a6d12cd9a1626d28c53ea258a444ea94244ce16c91a8abd5331)
(k 8 13 0x364c130e60b34489873059b310a39bafa506de1cc8994b0c608b12b4b3364c1949350e644d453ad70d72446ba8d9a13b8735ea253c872bd52544acaa33d2a2b6aaf292b2a7d05b24dcb4aae6cca5821cc6694a2a4c157ca4a899ae32626ba76f68b0c3d445792225d46a97186ba44a3305aa6257fa99af1691daa3549b22cca960db4c4b4e52252c1344a9a44b4aeaa8dec649a254a8c2f6a2d99a8c315258982544c13471a911c6a9da471ae64a4d159dec54a8c5bb66833b0f5a78c1365866b86b9862fcd1152f5ab8d16cca46bdbca089724c2b652a3ab9b33735835ca5c4a64c5252a098aa4dbc68df5532838d146d99dd6c304d9ba85455260a46625254a505291669a8b7a0cec72aa260cc55e304e715e45946b721d86bb))
(k 7 13 0x4d5290d3548589833b1ab5b04131458d2552bb22c59aad23312d22ad2234e5234c55a466a2ae82cd040a457e505355e81c522ab59b5c4d57a54854cecf64c5765c4d7458bd55abc17b356b8ab22c2a6a955ab7355059a0bbbdacf631162a556564a55dd4cb3d6e6357)))))))))))))))),
    (br 72
(br 88
(k 8 14 0x15d9aa7a9541454913610ee298ce4ecf64ed6623c6510332cd481ad493a959619717196516771b5d881ad495276a521e93c1447cd58620ac4ab35d5b5350925488f9aab34562ce45d85493465628c34a8892a54a2a6c3194acb14922ec52b2cc304b5a5755763628e8a56d2ba9b16734d0cb44a6a32897b0cbb4a9355153d27b8926b9d4e56a5d0894d49aa54a691b9da944ac15864e4894d493a9596ad1262770346e721dc8122cf227649c6d3f22c45d641ca6a79237395d8479e56ad5)
(br 82
(br 66
(k 5 11 0x3996a57b3c6791b6baec979265d95656863a188f2ac733887346a4ecb0aa3489fcf5f254912c7)
(k 8 15 0x4deeb1d10234db5514c49dba233cbb3492f4ed0230df21a461944b695281be854c6c61c2d138ed149391a67903619773d07fac94f21b593c861c2c7f4490b1fe1244cd75480e647b0e1627ac33f98a512863f9a41d58655d3b5d8c3a18fe22d3f629528174d341ec73a7a5642cee23aa6873b914e318482792ac307e3daecd253d2b4f5f2475510774aeb284d353d3cb5484952449614f479224720ce9f8ab751e4136c2868b332e3b0918655a26b21e51b08b98d5659b2c9eb1c9fa36bb7c867424b0a7b1b2a431e7ab31319f8cb8daecd27120651d054ec8f9fcba8f2626369f9c68618d4ae9ac48e481a2f596284ed1747d5e3e63745468ab32e4e31c8daed533910959931276cf5d8830a195a6e8f9dc46acc9391f85a3d8628693c7d8e2277551463aa27123447d8e3b9030b2268fc9d96ad))
(br 86
(k 8 16 0xf93545d1378e9443b92a692b2174954d48fb55f21ccd5113450ee95414a231c77354acd142ecd4154717c91f28a544ac14de27a7718e6ad14a6a7618d3b2acd447eea15d855d6ba9e87934caf9aa550534b0c21505349039791b44e3a2d4bb6a88198c85a4e7722c7f0eeb520645d14638ee45cd4ac8a21c6af27b0946cd29541586871f22851f6a91f21285a2f592e91f4e485936f92251928aac288ba2d5371862896b1b2a8ca42a0a3e47722daa9308b4f5aa0b334ce4a95668a57454d166a82a34639d29a847c0c11e691dd873b24c49c7353d871f6a91b4fca90ba794656a226c333c1a6bb3b40caec7d2a828af8aecf2128cb2d0a81)
(br 84
(k 7 13 0x4d5052d42ed2a5abe421c9f28a937c9748e9424285d217727c8a3378e7438bb31d564d4428ba9cee4f94f8e482a3421442abd9e5d8952158e691356384d124268fb4d62a0a176cf31c37b150a0ce2ea156a81)
(br 90
(k 8 13 0x24e6a9e9d53922418ed59ea325f5459c93912a89c48e43d8ea2555647c4f438c7498e93c9a14492728bb96b49d8aba115f359c9442eaa29c8af49d392a76d5466a27c8710e5129e1de7647d1798b5426931cece498a16ba8e89f2ac87144ba97426caa2eb5469a3657ce4a8a168af90ce3c87a464150752a3a989664c48f91e519cedb42c8f31d514ba127875448ea8b3f2bd0a1dc2c8aa9aa8af908f3a9e5aa2776d27626d74b0cd46995f459cd644d5452e90a3ca3281)
(k 8 15 0x1ce9f09a9e63e5da8c5d91f63aac21c819d98ea713147c9c9a7434d49b49d9e47d434d52761abc4987746889a2ecb39c89a4d3e5151d4e43b9e4730f28f434bb518752048f8f63a90297b0c1c8ea40a5e9f137514e68da1a40a340cb8d91681145d29ca128ca4d664e4236a2ce519a689cc6c8f4df123916621d2a23b091e606512268f9399b8a6c0d1f8691f595790335440c729f0a293072871039b88b8da1a8d14f1dc9b98a3a9394d3ca328153b1412a8f39c82df44f52b4aa8d860ee8d26c8da3e939354151ac332d5e4d467a1433ce23fa55055987b33c8da2eab0d29f215055d94f1dd2b2b3091e58aa1))))))
(br 84
(br 82
(k 8 14 0x81a164a4872b85b0d22685a3c9d9365d96645e2621a9b20e06810a385a6647e560fc8181aac1571b5b896a771b14f9da0576d709b2ae8647d464994d26e33a1296aa34547606475279990347c3dcb6364a5494e5094752795b1c1673b4b6362ce0618ba2a3a20676b32369b9584dc6c971668189b3c1c87b2c939308e9237393e894d35393c8b8963455852d4a49dce4e21d3451794a4e9a2934a2d244fcb502c5)
(br 87
(k 7 13 0x9b957434ec55ccc559c72729e9da3a2c5ae2874f4759e53e0a324d74286badcc91925b914a695b05286649ae85a2897a3a932c58b1b07da6867d349ec7575072c542846d634d45ca8c752a23494a2e9f39c2773f4288556c74b1a29291268f38e6b1319e4dd75534ad6497e29e8eb3d2a2acc92fd0a324cf9a886cdc49c6c8f62c0c515354696244d2617e8d24d6653ca3d160628b1b40d571f)
(br 77
(k 8 15 0x4352655a9e24e8b0b45d1b13e499666497e324bb2fc8a1758a324bf3150a24cab4ac246499e115350ba53e9a74b1456c142eaf6a7a15022d44b50949aec58c6c8dc5d0317f0b478cf718c933cbf55cec215028691e2548555842a048f2ae2e27c44a0499c348f18eab8586496255ceca79125acb429cc7a78a79ba4e371d25699850a7d176994523cc74361642d5628a9ac5d0b71c9c12940a1a9f13e936289328a9aa7ca36488f4357e114a6b14479c7350aa5191e71a1471a559f13)
(br 62
(k 7 11 0x32463914a2a149513ec514659953228c95150a62855d3c774a90b9ab5c6498e62a126bc9c6388a31cc918e64dd50a2c4958ee9f1474f6297b4354f314a8dd52a5847753e6b1d192228a2b250a2dcb12ccd707b4fb266a1af4d10e2ed93751c7354a92b53d8b13)
(k 8 12 0x5d11a4191ead29e4f8a4a3cba3691444c5d1c74f4356e468c749a542048f5997620c8f6488d5fa146497e1b48d22847b24bf4290b6293d11c4beea62d3c894352a11e86a52d328c41aac4aa6ae39385a962d319ebb0ad9a88f4291b23d0d4ab248c92995b141ed1e86afe262074f15aa7a0cbf216818938da9c31e162d48581a372b16e86a521ad1b2b51e2fd03138ea1cc087747ca1b68778e822e169f22e8f95785a2693628810e2451b496a3e3b942b512624cb1389422269340b168a11640cec85a268ba4c459571f26ea7a7a4a4eea19a896a3e9dc6c51b24872c48f942ab21a87a2e8fa26934a886adc9f1765988189a4c8ba3e21cc78daad0ad7)))))
(br 90
(br 68
(k 8 16 0x18e31c8f430ee96b5c8c89a96a3d0d0310e443926511364a86222e06ba31e7a15686e0482206631dcc7b694a43d0d0c32bee3030877ca527731e8ae92da066b22be8a0cb49a6e3a0fd470f31b52a143a5591b60618681a8c973b8972ac4feb294a958e4a5194085521b594752a7112f49d3bb6895aca3a29281a28951ce262555e2bc55c9d1312b591034528647c750ead13b0c716ca6da1af6d1b5ced76b2605494353d529752bcd30ce6995f815268b39)
(br 88
(k 6 11 0x5d3544752b5910226cba0d6c2f911e35d1d08f46d379d2e89da7a52a3b4910e21e07596a89f0878193f59389e44a95d584e220471b68951c6b31910e8b89b21e064f90327ce21c54a4d52b39)
(br 64
(k 7 13 0x98a776d474b0d154909f2e9aa105312931d569e43894556ca4526db191194a52e5193e4a479465265089f5a52946626732323549f3c89f94b5ca292d2163a31cab938a4db6321044f9553115b1d3c94515444d0b1d94a1c18d0a544d5584857c8a1a4e85948d524e31a14f2a5)
(k 8 14 0x8726ca31046b92d4d90f312144d662951173b88f5993ea50c74a57109b23d864394f44d27952a95d3422122e6567a31e6b7198886dc44fca6da2527727d4a28c9f25442d1eac8939da4e57c9c90b5d4b535988ad2163a9b22e32e3e47636af0af9d96d938c723eb213ec746e62174ad2163a8723a96a95f2791662a2e93a84fca4f92e8b215b2926af93c89b35c3cdb4351512beba575353e4579ae773cb541889ac4c773cab4578af7c885354ad3c866b210b715255913f291365789b2bcda42be68a1ccd72bd4910e2b4854dbe4b6a6a3890a26a9f569e6621f2851d474a527111b3b9e54aa1))))
(br 66
(br 80
(k 7 13 0xaf10e9b29ab6a0ad716e5692743874913132a3274d8a6b245bbe4899c729578776b8b7226871d27c9129b35c3345136438ab2bc3fa1c5595e41a6d921c47f13e40a6d962ddae13f4f206774ac9b62c248487749cb75794f1667716f3d6b8b7438af2dc205922bdf345355054dcc433cd75b893abcad2cd963a50519e6b9e576a513e57966524af6494d5144fb24d75b8c935d767d)
(br 82
(k 7 13 0xbf2ec32d662cd7e4c51b5d9c45f9761973d7c9e4424793e68698a3e115492b55628c4ed13468e2cb598a2be469127539e5296388729c712352709a38a6c948f2a30f6b325284aad7e35ca715a26a6c8da1e1ee2e6325a7f0f959a1a2ca344c5d2475f294929969c576810af2ad965f91b1268189e5f947452168db5c65c9d8e89)
(k 8 15 0x1165192e4fadc4d86b414faab11b5ba3293abc57a7a15e5bc770a0d69b2fcb711e8fabe8a8d0498da3babe0626ca316449458bb16e5d87d08a5e494f8578bb4d9468b1dc579461dd4ee93c89f38896a8a8ed4c8ddb49f12946536b323a939ae43a9d02c51531a4c713653afc89a3ab3408c724ee313b4dc6c9ea3b13146bf10e21c9325a84a36691ce678c64153e499e4359d2814d946bb0e654d273e90e224814daad9227c4daeca30e2e909b988a72ce3a8162a54206da27f13136af49cd25253d2535d10244d36120f34d1136dac844da5714a485a9ea3aaf6121681d25598e847863db52b36b57a1b243c8d2e919e8495e8924e899518ea06ea2bc439448990e57924639a42889234ba4468712348ec4ce631ccb4d84da4f6d193512527143a0457a268a13140a6e0aad)))
(br 60
(br 82
(k 8 13 0x4742860aad292e94e452502205aa4e6369488963d343895a2534d6a89ec6c9cc3529748c74a51d2533d7c89cc6cd558874c3494db46a98e94d3505c68948ea7a4a4b13a69a828b6ce559195449d34d4f7023a4c5102d5416920cb3918ead16d4f5d39535505349548490593a3a89835e9a9c959a4a258e285aa44ce942481996a99aa50d44939ae2b54d639ab4940a6e23e99a7f6920665d453914265cf637752367492956a721aa94a2c1b929518c33fa0435d4944b1e9a2ea128fe51a2c6abe474a626b94277112c79e8e98e8812260a3d10231c64503690c32258f4901b29a68e32d)
(br 80
(k 6 10 0x10940b0c84a62c505a348fad505695e2dac8ad11475354d20eaad98845354fb350d7066b21b66230c6d1d4ad3486d3ec141a4d725a7d5b8d71cc89a126b9a47d5d87527d5e95)
(br 88
(k 7 10 0x46c6d2368b9dc18d373991e4c51d8da2ca6a049389b21d0226caf49d31459274fc143b905459024f8715d4ad4e5c624e9b11e40b0d13a987124f752b66f352929e949a694d5e4939af3924e6bd27022048b34881ced4710f3518a56d36b227c4ae268b13657a4f353e8c68db492be43d663ad5)
(k 8 14 0x39a2c8107d475d25766a077208b35d30acc87db8aa2aecd53d6ab2482a245392d5db0a9a86ba9ca3176e9ba846e26b707323d46c316e53afc89aee9a063234935da6c9f0d7aca128ea8c6b94f57a7a26caf9abe44f91d51a05aa26c2873baea6a8ea8d7511351d34538c75195ee914e8162a5461a3a89a3e5789da9b8156427c4693f673593b2aeafa191e5363ec911a34869a6a3a816a91360531217a15c48f91359212acb0a565ab4d4f42beeb1d4a8b6aa2f929ab8aa2c91c67c9d3a5159d28f4aba3e6595f7504ee9e9c9971f6188fb0c71c9d0e3a6264dd5f5d9a93b09eabb0c872bc812260aad))))
(br 54
(k 8 15 0x21d4611baeb549ba5247cd489a3644d1b6ad155ec9057ba45da2a0a890bb27c6b88f35ca2a323e81926ab6482eaad129529e939032bd2d8e8b08e31dc296958481d64c2d2449d4742eb242e623893140d75aa565314b58a1438e8fb615d48e8faf91715d5a93ec6440d0e1c47d9daa62ec81d3c9f9b85f24c4555d64a99c655ce66a5f55d2241c6b220692d51922369abe4e23e50244dd4af97e5d93d6199212559a495913d1234d8445889baa3628c8d2255f39a2844b0269272389f42bd1b9cd153182ac4828accd73a12ad3212c520a9bba93526a62917698bb2c4ff751a884d7535254acc148297492694a7136af1d4952ba15f4f1dc9ba28fb35748e91866b8b122cd494b146b8fa95414e2a1)
(br 48
(br 80
(k 7 15 0x38b0cab24d5a468ad2bdaa2ec4dab4af9a8ad1771321d4a1747d525292260a2129b4ad8a8b0bb2de6a6a8b7828ea2bcbb3e8b72bcbb52849a2d1756909629dc94a6a227750f52d3a87f2531352acc9894a84a1a82874a13a54353d4d44a44d272947d426ea1f262cc4a511b5ba169a9a65a95)
(k 8 14 0x3a8bacd52aad077ba975117352a8f91361d29b5782be868fd148ea8b355686ad15468b46b240e6a3166c54a88d12a693e4349f2072a8c254912a43be6ea3510b1fcae55ebe1363fda4d21645f9a69294d34baabe8e969349f2d5528416da1d4958e94b7526a8294a3d0fe399361fc9891e3294a9b236121264d91465749574ee522952947505a4d155a810b72bd61534ca2bc8a8287f1a4209ccaf08b618e65795457c1484a7a8ea0a955690b2dc8d13617f0b26c5597e7f0bf8fa86b706d34b6a7aa697d5368a624f9baa0b390a318e7f2be3e31cbf47ab44fd094b5463f9c54a89))
(k 8 15 0x1166ad141deba50d1a27d1d535021464593e2348a8115918a268aad112408ba3e91aa12baa28e20ee8d50b140fec92869a614e92844a2245195a8129aac88fa078b68481a0d5fca93bc2b24719926bb0aa10e638942c5ae94d29b85312a6a84c596a5430c9719e7f528599464ba94e21515656114653d372a166ea95069ae869a292a8d648951734ac770fe9b6189b5985190b4b934a7136599467f5fa95021dc9f31d714a4a191f592b2752543988326cfe1c4bf2dcad5190b2dc63996ad45a951255))))))))⟩

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro c hr hb h110 h127 h112 h125 hneg h
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · have closed : ClosedState 0 238 (0x200c000000000000000000000000000, 0x101e1210000000000000000000000000000) := (br 137 bundle0.1 (br 134 bundle0.2 bundle1.1))
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, true), (128, false), (136, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x100010040c000000000000000000000000000, 0xe7210001000000000000000000000000) := bundle1.2
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, false), (144, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H2.result
