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
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2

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
    ClosedState 0 238 (0x10040c001000000000000000000000000, 0x210e7210002000000000000000000000000) ∧
    ClosedState 0 238 (0x10000040004400000000000000000000000000, 0x4b1118000000000000000000000000000) ∧
    ClosedState 0 238 (0x10040004400000000000000000000000000, 0x100004b1118000000000000000000000000000) :=
  ⟨(br 72
(br 142
(k 7 12 0x435264391a5521a11b6128a1455966750908b256a14c51d4d21d4f3692a249eea2af3fa2885c28438d23cb54b38be851d4da2a6795d49fa67455466a10f0345c6a90a3a9a481a2e7990d642a96a42a8a15485156753683bad54590a1a892a25d54521d2f868851d4da2d4759a86d1519fa4f35c497514542e143a9b4baaa2a2cd6b299)
(k 8 14 0x13529c539b43d94e1b5214d62e770da4e4e9909179aacc8b13214e9921c44a724caad8e04793a56b2d2b5d937173b88ba42b113665a34872649c87544932ab4588f52d2b21618e5642d1769d4c41e1654d17959cd4305099735486b2486d232e73334fc9c4d64225f0d8da3e2cc59c451f18aa1c5c50d6d5353d819438ba3f2127226f0390a3f359d899c5c4be1a50e2e59c6c59c7e8a45c97a2f0d27e4eaf24222e81a1eba21e1a1174852645d3e69062aaa1dae95536a6ab1748d5414629364175a6d0d53169a82c849d887a6862d356288d7427cd30d9c89a8da45cee45ac445d6288a4c23e1623e2e9f3c90513dcc9b40eb7d82a9b210b23c8ea589aa45d1f62acb5d29e4d95a26f1faeaa335ac90510a4e5791aa3a98b590ed74aa955d690bae9b48fcd4a5893ce65e82c353331))
(br 87
(k 8 14 0x97a6c8d4342ae6aa68691f559a39359884da86d5314a1ad4a39439bcd67721136869aa2ad47999339f8e359c55d3e765b4a7a1c744de66a189b0a14d96f3350e622b6c1aaf4317e58cce8a5ec9bcd481a8a9cd0e77171458b93b4fd2d8ec1c55e869d89f0ee41d3ecb2ae6671c9c4c60624c8d59c7c50d6a4ec55d3e4223a98a6c26e2e26e5e13662d168f0d3686d0da2d8a1ac487a2c5c5162ea3c342c68a3163a98c851608d86cbc2649b86adc81976133334dc5cee2f6a7a768e9b49da3a8298b2113f9da3b3325e38d439089b8b94f38c42aae7f455489d9454ee5e8d2648ba4d671b)
(br 142
(br 77
(k 7 14 0x55d3b296b9a92ab8479dc8b2a6772108b65a765ccad428ef27292aba7611638ebeb4a96854ed11938a91454d6a29f998a922c9f96c2c24d1116ea9a572d6384cc5cc73b8e94a499598872dd160aa62a4c4c9568554c6c4fa3696c1c4c9aa62aaa4d5314bd334b5c626299c5c8b90f4710e4ccbcbe2642ac8f42aa6a2224a932431643499d95710e4fc8427daa429b51703)
(k 8 13 0x47aac9716e55a9c55a344855640d4e891662de5e2dcf2990f274846d1535908b32ee5ea911e4c847aa4aa24c8d22c8f62859a0693234aca648f9aac43b98e264ad458ab5488350d3e50c4590d49c2ca58cba1a7620e56ab2ae4ee8abb2d2a5a2ed39f8a92ae9da2c32e86699069f1cf2728671c5e4222c6998a34d0aa92169f9687715656b1c56a2c2a98a24d0aa98d9592ac8f55cc713ed55541c48d449d423d524f95a850933c8834c94344ad60687))
(br 77
(br 152
(k 7 12 0x8b2b2b1b8c178fe5dcac27d97432bb3b0acd4d5b7195da18bb95c9c57d43598d56387b28ab13b8a14fccc71ab655e8655ca1998c52cc8b9dc8414e5b9e4c90e6a5a5a2de6699638a149d2d133334f93b14288c9d2d45c2c0db3d52c96c84538da90cbd8e1330d06d58a4274c5cee57d372432f59874c5d274dd171b1624350a11749962792ba86a656a27c9da2e932658a4866a0f64fa5f1746eab03)
(k 8 14 0x25cb512bac8faab27a88a9c348fa486b26d0f64394e2ecb711ec5256d31965b9335dcd62e7714e22e8f2368bb4ca74991b23c9ca0a9aa75624c9354148ba1556a925647a06314ae92b9ca424168b35273438b93d4dd438dacc5d8bb3191740d1b4391b5b88dd946a974891ce168b12b4cd3e25699a7d7618f2f7189f838558a8a8b0d23c7d4cb1c3e91e9d9620fa85558854caa4318e61574b1cd0611e992ae669f063a98c73990671a2e161dc6293d4d7024d442cf72a6915d4872a4d447cf702550bf32e9238eaa2aee354d33ada5620a58d74ada1d145b956315162ac8f4f8e33bd642dd164acee7d8b8b754c284cba2c34516b6a1c5ca3cae3727))
(k 7 12 0xa7274990832b5761359da75c638e1a7716e4e95a55b1c9d88a4ee6a508ee18c7b4283b90ae320c73d0d764d53b4b49d9dca1215a607f4866a82a84e721556a913b46d0b18f633989594f0b2570f698a92b4ab42c428f294aab4771885284cba1a2c29c8f52c8b94e3bcada61a72b418d32ee869f))))),
    (br 84
(br 160
(br 162
(k 7 12 0x6baf23cf3a2bedb172f3151e653dae5d82ee3699dc45d9662a84cc4b394659d312cf952cf9d6d8db14a57c8d3315f17bc8ef1de4bc5eca22eb1123a9a7e8bb6d67b6c649793632dae5292f5784ee5eeb38e121b65296f652e22eecb911ceb29976d8b96728cdce75a11df658ccac9590e2c664567a9b5c50a7c5bd1c32f232b0c2b4a4ebb6d86da7d472ed2b58a5f07)
(br 132
(k 8 17 0x909c4c1a24b18892572a51d84c6912c8b3a33b07b88a1a0f8d6d6c32d10a2c66bb9b812578d664e263495105121969dcad671c73713b32e56590cb95a6e7120e9b93b32e5689ce87b93bb3c1d3715e2be76166db52ca365caec213671aec9f35c9d95e65cae635d2b6a7a862365b9c6cb95927988cb10e558934b4af6b982246bb32cbf931765ab8c3261aa1a628b2ddee4ad2748d1b5184ba639162499e7441d961c5315792345d0773ed438e5aaee56ce16353f1a19f5b53f3a58d5d4c74258f2b9359c8dade5f6d11220fb52878d6244ae56c2b68d71ae3d98d3448e1a36c97a2e8db5ce30cba595d38897b0bde5765)
(br 152
(k 7 13 0x25f5d12f4992b37a464bd2b2666f5ad23a68f471a562d32bb68a535c99abe9a593023be7aa6c646b96f5ed3f57a76658bb35f0225659b48b88db2dca1a9b5c97cac95aee7a6045d9ae799669a15e39d372b18a67bcc5296ed7136bbaec6c2c933b885da6697dc471966bb15)
(br 82
(k 8 12 0x41c83996579248db8c7ba0e8b0cb449394792b59adc3b8b722d0a4650746d963bc71c35191c70728659c6d5f4f266978eb9592d1dc6da5e908e2af8b857c5cbc93a4a8e3218391741cef8c9494b438abc0e2afc997c3b8f757a4230a2c65a5a57ade36d70cb214af8c8d7292bb8384596ed7292bb292c98dc9c1568b266b5265ee759de38cef8c855bdd2f2c45db25191495dc9c95abb238383b95ed7286a4aec8cb3aa4b26373b)
(k 8 13 0x11b41d3723286c8c38cef8da328391941d3646d1941d5f272c6ae9436355d15fb59ea9a4f6caeb1362cb4f3bdd62648ca0ea757cecc9a761bd425b93d525de1662dea6a1cf5378b91722f658c94922e3ad43379333d2935d5360e16f3386b5c9c9924dd3328cb1758872c52f5785d2d5ae32d4913aa125e9ea9eaf49c2ed0ed78b89b2bc874bcb145d231af2783979524a110e6b8a157964498b3314bb2d50e315322129e9d9af718d99d6853f1666bc6d818c9394fc50c6c53a664cca757cec83859c65074391941d5f271067989be4cb727a9ba862e46c6b8ca0e2ecb72c4a386bac836d)))))
(br 152
(br 184
(br 154
(k 7 11 0x1ef5d1e667ad6bc8cfaea9c6399e99199686bab529e5a94fb983ac97a79eed716a53aee96b4c2c276a72d4ba1068b264b53bac22ba8b2569da9c99578a7ad68b264a79a1aead54a14e5ad2d5919f3d142a35cc3c5396a3dca3a792b46dd629c8b2655e16a4ccac9fc6d3715)
(br 162
(k 6 10 0xa5cacf314e67b5c53aec2ee368fc2460ca76b9094cc8b29d7695c2c53d2b42d1646d2f42d4e19e9b2bd3252e67150cf8da162c59639c599465db5ccb9592b6394f29d337789ea9ed7294a3abdb70f)
(k 8 15 0x23f3f4cc4fd4e55d7b4fd6a61d5f99c6c4c94e66666332a52e56a4ccb59d933266a52e68f0f11ba196110acc99d214b9d2dcd8734b5f9fc24a793a45a364ac4aed68b2d4a59473327e95d3dae0be71a76a727e8dad48b10a36a65334d94f0db9fa2c60a646dccd5e28ea4a7ea71d64bd1b4dad47592b4da644f95e759365894733b6c540d7a7b6d3f8585396a29e9ed74ac5a94ebb8d8a72d46d8db8daff4f87cf4a9a769f8dba794f39f0e19ed72eed2af8b926c5bb5e9658d3d18e51ab33b163cf96b4f0cf65a3e53cb59d93e32d0b3f13d4ae9632cb59d99f2d69ed70a39fa56b927e4cca79d8dba7abe1e53c9fa762de9ed70b736e76a7abc4cd26379b69b8a853db66394f95b5ca7a7e97a6e1632d8713f0f57c6dd3c5b94697851c3db73b0a55acb79f8cb294b79593b6dd2e135d)))
(br 44
(br 90
(k 6 9 0x1eebb14e5bcad4727c4cb5c21461285263d93eb908b4fe1622cb6cfe1e1969dc3d0b47dee2dcc78da947b94697966639b636c651dc38caedb09)
(br 132
(k 6 9 0x666f2c0c34b3a1ac72cea995b54f0218471bcb6c1473f31c30b6ef3450dbb98f795db43ae5e10c6595e777b995b38a79c70d31f0227dad2543691a4a9844a9c6f35d)
(br 153
(k 6 9 0x21e85a1a36c71ac6f2acd341eca76d8db28c5ba54b1bcd14519624353fb99c62f6b795d74868db328db28d598ca576d)
(k 8 15 0x42c85d8c86a1e8aabc5899f3f2168f92b87a2af7176589955ec77a68bb9e8cfaea2b1b16e55d2b4557667a743f90f4ed264e88798ea510f59abd9e9904eaecb331dd623c9e9ee8d2bacaa15724f4979ef8725e9ee546ddac4ddee97a7b5d5785b9fc83066b5a6eeb19667abc9596e67a1c8213b9510d471965d96eeb2e42ee367b91a4a93a87308d73ac7ba7a21c8d2e90ab92bc17572b332c4fb1d4258a9c8590b43eb221eacb032721e8cd5c6dc6e9a43c6dc2e7a46c95c3c5d96f0ba29598a93215ecb21ebb26ab6a9a9eb3c36e1e85aded62cc7bae4eb126af18465a84b1538439ae671aecf2976b0f332ce3bd858a94ee2ddde1de7e95c3c518bb4aab2295630d1765bc2c7b9464295946c56ba8b))))
(br 30
(br 162
(k 6 11 0x5a56314e678a75cbccd714ebb11b14f2bb4af31925622dae22d770b065ccd4a1b47131cbb6b8ab8f695a2c9929d3357851cfd730f1995e6bb09)
(k 8 14 0x12b4bc7988b499bd6b1472332b591825c99e3cec636d6b95830a94a79bdae10f4931d2b5dc6c33ccb7983294e9b5d98329f9929dae35e570b13753c95ced3f5294f31cbb012acad5ae565372d23b99f3b19f3f5793f4ad730f25637a465292ba5ace5e65e3034f4edb7091ea1bd0b4386de044c8af228c4f52852b388f74bcb11965ca5661528312c4a11965098e6da56711b662656615a8a4a56bb0c2b52e43dd325593ec1328c725559303911763dc8726944348a2639de959c4679964114ea142d345a65610edb295ae4ad7618ed71b6bb4ae163bd2b1b645d3c6b95e99172a725635e7eb5879691df798ccf487867ad71b1770b14a53d5f0f4585d9743288210e615d98e6d2162ee3687a54a1538951b443d2a52b1c57962cf4c8269a432a64438836b936711ae4da856b35))
(k 8 16 0x84a3c8b21c4d14e848a7438b1478b145974305163051e6511643ad4b48410a2209a461ae834a2e7aa509a5a94a2bc53b04b532a646396e4ad3d2d2c0db58a5d99e2b2b690ec52eca733c8227ac5116bb33ca208a12d1453cf45dcd5620a28b29c57b3c0c5169994eb7304ca362c0d7443db5691265b895d75694f54a7a9458488b4399cb68cb605b1bc9b1606ba42d0fb4dac6b90ecf308308a28b302a728b3328b092ea547b8f72acb5b193d859ea249095b53d3289a575332baa718e992bb0920884db484d14979d65292f3de1243d744ccf4a2851354a90a10e479742ea54aea154e0c25d254854596aa1))))
(br 80
(br 90
(k 5 8 0x21c719e45d2764289f718e75989f6bae426cf610679bad261ee53b5c4dced273ad0e69)
(br 153
(k 7 13 0x137234c52acb7256eb16e4dd236598aaf18a9b20e1855d7595d579362acc11076badca5b14d38124e9d8f74bdd621e8bcdd2b6b91b4ddb4a789528d4b95a0e52dd6579074dd1409327cf23da5c9b23cba29ce352c4aebab2a72f74bd1a20e95e5483de50ab9192f5)
(br 139
(k 7 13 0x19510a46d7430abaeb1df2709e2354ed71b64e5d613ca76ba4e256eb26e83a5653e7ad749f2a6918a5391225eeb35d274e8792545d095ae85d30bac9ec9c8216ed749cd36d0226569c93e4d27b6b75829e7ba71b66f27b3f579072972b166a1cf5ae14ba9a86919673d4dd1423c9726cba3ac75e555d42897a9c6b3dd1ab92565596e4f54d28e798a222cb23cde50a2dd2a2cc59b1c7bb251af5)
(k 8 14 0x6bc3d1b1e68da74758ba5c595428f318aaf1372710f4deaed7c09046d95e3ad6e36d8e628af659a44bd3d47cef6b8eb196d7308efca91b42f022bc85a36d7b8d143dd1a42ae414690a34858d8b732616f5236314cb3491542d0f27b07a288d215727a90d46c5798a659a46599241f0242d07b8d14f50f74690ab9a7885d14850f75ca36ba8b2769385767b1b26f0b6b90b41dd61d693906da4ec8d88fa6f8185b5c43c9c418834af2aeb3484bcdb4ee3647d2b85b5ca59079ebac9e9b697abe8a12e4790e3ccf61dc7b23c959e68730974a5a7a359237b879dc65e4ed279086b27b792690b1eee33485b19cba8d1e64ad6e3ce8e919792688da8b792ea15720b731e3683a348d972639a489215eaa7))))
(br 88
(br 122
(k 7 10 0xef0593c90744a2c17ce22ccf210612add13171965997733117a3a5653c5786646d47b38af23d17171275791f335d88314e20e2f4722f2b5ba544f89f459474ac9f9984793e8b08bb1c5c4fccd7622c4fc5d6e9d)
(br 82
(k 8 14 0xd8ae3073ac46521abc9c3be1a8799d4d60e8dcec4ed2b8790f8390fa390b4b8af7793d5e519226374f21a8da16bc92712b9da4f0f42ec246d0b44d74679de3ac77d1527459bc4b51f25a8dd5e4e4644d9e47119ec6a72899dad4799b615e8b15eb77584fb2c772be4e2dc9f2bc8f8de859579f8f485b25390ef37a7f71a2c5c20e9f6592d20ecba288f27e4e5146588f7592ba2d4ccf107b0a332757887913814e5193bc326c2b8c1e7733)
(br 87
(k 8 14 0x9999a2e539b48ba669d1794cd17389742c8e28c95db094331438a33b10e32110dc6d872a2eccf32cc50f643eae7131a9cd870220cbb107817584a98b4f574992c28ca9c5b6a667cce7621e7121e5d87a43673614664e6904526722b08c550d0dca86f265915870214e4b10e3dd4d3d75836a9c3dcce760f73326443a9e4e41196919b607917669a797483a1e954593221e951d66d9b54e26f5333c41d1e62a872799d6462ace53c65d9e0e3bd07a1a3e25e590e332ece979c48ba9f91958a741c53c3ca194337a7f179e86f29ccac5c9912ac1133cc8f68a94e95ec63345)
(k 8 14 0x16a5d1b49d21a8ca368f92c2e91f3693a7313a5aa1c418b732e565d9392ef0269266b19ee8d93a2668b94e6d2545d276da4120eb293741dce41c83b9eae2cd6b574994cca72d67641d9638d3b8fd64779578392b16f3d738a79d91729e3e45d0765d1429cbe4585f38d2627c8f6588c9a483dad5d1468da6436912a71ee839df331374ad437ba0eb59da6c29e761fc9f65a3e26aa716e691925bdb44c94e5ad64a7a2e53d150e28e214e4c9132538c9b69046291979a725d9a485a2a83d6451c9f2ecc98ca862ee7a83d153727))))
(br 96
(br 132
(k 8 13 0xb2a8ab928a71224a293f514e244e146b9d68da464fdc77927f6d13bb0896d1cc71593dec33fb68afd1d3f2c33bae8a7b6d67a2c1c1772d0bbb8d160e54dc7430f75d8aea9b2128d4b758b0abaa6d1dc70d2b248d3b38c3dd766493e7b0daa71ae4fd5eba4fc21326da194b3959bcb0b8d084c9a6cdcb8a7691a6ea29722e6a5a8a2975dceadb71388ccd75654489dae6abe34aba775d1b657aaf6d1eea5d96c32b)
(br 162
(k 8 16 0x378d68fa244cd125c9e44f4c29d232449b960499a2f492e8453ca5450d1fb38eb9e9571de63a9d15ac92d67497e969226497a7aa745ed2225192bb4923e2d2ba4123e29d0f2726c3be928fbac36e324b692af1174ccba46ae7423bca5c649594f3d276578ee23d9ca495e6b2ca738e33be922555ec50954c8b949caf53a2f1fd894b4f44f62e43e9e1de8fa879d1e7494f447830c550db6b3a7b6d11f5191fb391fa58c745e7aa72ce5269653db651d0f9ed5f022112b3693a4697929238cacef47f621b48ba35790822e91b491c702c92da29d179e93d50d072971f3ac9e917a1a3eafbc94347ca7a6785133b3db48bcf4e207746907368c53cb5c8da0e8bbac4bd5f4b6368fa2eafa48711e426b14a7a668b9b442d0f45a668ba357371)
(br 92
(k 7 12 0x12b59cb72168da570f0d697879a1cba328c6975121046113e8323c41d0e4d8f326c8f3492b30dc4daa70bbb185d9e659d9d0f2de9e17cb7758210f64f1710f3c89a28c6b3287921c879ad1a8b1123c8519ecb71463ca7cca0e27f1ec499e42dd0f49a5a892e88f5c4da4ad171bc8b1ee8b8f3379178d5c51b33)
(br 172
(k 7 12 0x17d67246b743c8595e26c2550eaf9d88710eaf9388313f07465d6a71ae939d62355e216719e6973bed653aba1773717641c1c2ee0f1543cd28b2d641d15ae91511f85b5c83baef229ed724f074569229e652343c8b6329910f9b8b32ecf38ca0e41d274ed3641d197588ca6f5321e83c9c4aa355f33)
(k 8 13 0xc4abaa6c9d3b14d4f56353dae1773d75de40ee412e883d75653693bb88eb53c99cef1b6108b2e93a711e63de662647bccec617cb727a38e96a72322f9c6994cdd62170f59c99adc2f96e71bac7b9b61c67aafa791f4b44c89b539dc9eabe4e5247795da4a9c43cef6b93657cce7653d3b49c1374f35ef2636c257d37a4bdca18c526e6ea4b6c758e222f3750d0db0886b5e934b10649d3b5d8c1aae53d241eb1b79585ae2be1f3d34e04328ba4e8652c2a49b49d6484497444981a49b49d1092d21f612374910745a6671b897158438d3253a66eb1d64d86d26ceb53a673b2926494910c9c824f5610b78dd247129247ee2b08c0d2471585af4f2666b9334dcec10c9cd36d)))))
(br 144
(br 56
(k 8 13 0x41d1546c8d9249593e5f16767147c6835aecd70cac18f78dac8d727c6b93e51d77599684fcec95abf4720e7588fa7dc73752eba1238697cc6d9c4fb8e9b0918a5d8924ac9f2f8296c30d9d9c62c32d5361232cb311ebb308491765f26aaed9cdf3326e9e8bb7a8d73d49227cbe53d27176f53068ab5ecf1710e33d5e599761374adaebb348af13435c477b8f2650de4992b3cd0e855c8b5a8e2eeb30d07b55e0e86d3455e6f5d4ae1226a45e7abb7aa2c47e9e9389f9d89b0d72ed3641a1cd21654a07a2cc353747eb25652d03db0d3612b5)
(br 48
(k 8 14 0x274870da4eb5c5b89d5d8bb49d0e13d5b96b612d229cb59ede460ca755ec218e5b8743ba56f3816b9a42571a2ee5a179558731a5262ae9dadcb343a54b092b5b937599b42cac22ec83bca36ba2ecc916783d850da6c244583f90ebb23eb74a865126594793b47d2d116935992d20f574ac32de4411263c93a593ba945dac245d0722eb731e6a22c51d1b5dc5c2eef28ba0ea79ebd44796a0ee2da2c9706b459a54a33c452dc7b0a36b96e59a9451ad447974f216e8f11b53a2e84a1cdab9)
(br 32
(k 8 14 0x4909e8aa563d97c7b9ea77cece3172529ae59adc5d9074551bc98bb33d6e4ac5dc6d23b38c52ec491765f0836b9eb671aeb7999bc248d714c4391455e4cbe53cf51ae3729e939ea6fb395f48c5319e5d9bd6f171766492d12b8d868c2c36b22af3715f3b26ec2f6435e6f610da4692b42ae6ba2cf07614e09730da6c246c4b3a76c29167a9a85bbacd749e9a29f1f30e91cf53741eba4ecaea9b270d2d7ca91541eb212e96a6a5d13b5672aae91b59c6b47c8a850f64b535439b4959065d93b79a35724d48ba0f3d7a883d8483a5638c328db616166f5d53612a7)
(br 16
(k 8 14 0x11637a5437a6c379165ae0c2bcd74596b5709eb5ef2436c24dd0d5353da4a9c35ceb0a76bcf6f23ac2561aaf28e498830d4955bb5ec39505dd3cde31cbb2dd4e1aeb70af83aed1612a6f15d868e38a96738e9aa70c98355c59c543c93a46a2c4d967331683cb5c9b5ad647b8354389722e872e8871bc8b974b53c8166e35390745a4c6f05d348b287256b74283dc6b21cb2268baa70bba7a666f09a2bcb72761dd5e535c55b2ca2c75a4f1746ae42cb1a636c25e4c1aaf619682c9b4076c25e4b24ad7285059b4b792c9728dae8c194f612e69b0914f4cf06254721bd09ab84ec5c83a9e6a1575dc5c4691f42a9e7af5)
(k 8 13 0x12735c3da2f3319e658af3acd75ba2c53dae2ecc7939bc4dad435ef25cc4352b8d0f6c395091a6eafa783f8ee656b8ef938654ad17998b735d270772788f32aae95d3c6ba4f33379330fe4ed3c85e0c32ca4adcd241d5e42dc53b99453dae42e4f5713b2b458691e4a4a3e2168babc9d3b5aa943244ae361a09f9b89babd5747e8f790328f6bb3249f55e6e2be5761ae81ed16b39c686d869b0920e14f5dde422eb483e369229f719a835c6fb396ebb09f5dad68b17614b55d71525771b458bb37d3e7af5)))))
(br 56
(br 176
(br 100
(k 6 10 0xf51ea1af0f4350742cdf4f2da59d4a22d677ac5c2961e8ba1627e77e555349eb214a2595fa9a4ecb276837b8f5a5ccc63a7e8ba9e35ce786849976db10647bdc878396752e6e5946bbdd6752e5709)
(br 30
(k 7 12 0x26a8baeccb212c7296aca7ac52d485a122ed0e4253e2129f10962a1f064f0de3d516848f722e85a1245175561145d4f99499887184779be9e21c9f8b8c532cc7849594256b570b53488221d0f20c9f8484a8dabb31dea7b27a35d722cf8d2cea5d74358f74bd96132b)
(br 184
(k 6 10 0xa5b5e1e8bc64ef216f526a31cef4d6b25fc5a9845ad4db64b535b3c1c849d6a7a7621ed750dee59535b3965576972b22f3d)
(k 8 14 0x123174db4f42ed9e6f22e51e127aa1c849ea9f26645a125590945c8b2d50e4648bb5d3e1ea9f1ae3cd2e77abaa3a1c9f831727a8db1ac87a5cefb29172d66a9e85a882f765442ae509aed5c5aa7e8b883b14aeaecb513c8bd5db643d4728e59d4c5ab6c5ac36b29edb4275ae7596a2d45abdd3db693d52d7228ed759c65acaaeb6d4b84cac21cba1aef7b6851d174f4ccb5ac8b510e855cc54215727a8bb21e42ae6ba21eac947b39b66fa78eb35c6b904a79ae20e547ba7b6d2cea514aa3ae42f8bb458cbb3bd62e49d3b2bcb321e858efaca96b91ee3beb2a5b3caca964654f50d2b6daee664fd171770d20ea1b6c31f6335e869ba1aaea8f671436399e59d53434d643d2e31e8f591ae32cb36d89535ecf2b8484b947439a48b94b21e1a4ee1ea521a434d643d2e4fd0da3d646dae64ecd64ba8e95c256b8d))))
(k 8 16 0xb31768dd9c36d5e5c9af0f21e2ce3e3d4da3288dced0f236f742c2f9fca7a758e4d4c72cd9e35ceb62a647a9726b92f18adb0b3b599f932f8bb236a5b2c6799745296d729632e374fb383169eaf2e4d787c5ca58f79f89d9dd4f63a2e2caa2d3dea2e464dea5f59d3b38e861c6a1a772d2cf452f35d8396752c4bd2eafae61770f59ce3a5d94a5adb5d95c2453dde21e77d65658c8953de0e1d684a9edb3dc7793f4b95ccc26cd75d87b6582ecba21d8aaf20e3c9ee43b5ceb16862977074ae122564d08ea189f3c9944ad0e855c8839478baeccb7aa2c10ed79d9d6ac96b565472b29ecd57223ed73ac2ee1e5ccd74fe373b52836e57654b612b5))
(k 8 14 0xa720c86a54b1a774b3dc8b96b3d176419b6a592a9ebac5b96a75a4e870eb4398321a8ca7aa71ef576b83dcca3df064654eabb5c4ebac838112b41d6e7b9179e8f728d3d168a34f486905d6176798b4eb25b2743db4b6ac6a78655b47b939d629e99b5d262d5333ad27ab96d55ca793d8b96b279690f20f5d21a83a174f21e8688983ad49f9673de1a77a0f339da949da5a4eca3b392b7b896c6499cdd434ae961af0722f0b9eae427ef752d679b823e7ea1a8e4b676db2baa6d9e0e31cbb1eea31776752e1a2763dcdb52eae35d672cd975d2ae65db452ee6359173dd2f6595c2453a469989ba9d4f12f33858d731c31d2ea3d3d378485f1768b14b6badc79a8e51d77678b8bb106a39ae5dbdd3d1335dd9e0ef5))))))))
(br 80
(br 74
(br 136
(k 8 15 0x36ccb4ec95a72eb2732710621479878b2c310f6198e31ceb4592e22c97308f2196af30ceb4e9a4c286ba8e5648e3e8094f4049f705618685193b35d4825e564fa72eb35d270f2cb13a51b0c308923cb06da7d22e29d8e48d8622eb72d2a5b0e6a5c5994e67af515d4e5271cc1ccb23d0fe809e55e47cd73bceb4b82c8822b9843d2027963a94b68a73ac971aea3ae96d18e35dd75d248c308b6395e4ad475d18e5193b35b48b987595d743e8bb354f58331)
(br 88
(k 6 10 0x83b2c39a7609920a8a7f758eb98b4c188415167245c3e8c4aed44524c879a2d3324f1722eb710745a2ecb24abc116eb2e8751852f148d2971335b9969d)
(br 144
(k 8 14 0x2baeb35caf20e86b0c428ba469243088d1847124839b1c75a2caf2c849a02c316657a2c57ccc1edd66ba4f173ca947b8fe5192e1ee7328c971e8eb1c6c3429354e8390736b15eb7216a515e75c8c275864050b639834d181d294d1d75d5a72b0d0972bc9dc09074df53352490b1af0720f4d312b896123439d2c349bcd441ec245d0bae8af86e54522bc9ab0c2be1b951164b95ea53c9f4539175b9665e48b964291e5862dc8bb0e6a31c6badc5bc1c63c5e5af5073638c332d162dd2e25c3594ec70a75791629ce34bb0c57b2c9214f4e68e3792691a6ac3127a7a7291a7a96a6ab732a4ad39a69a99ab2d3a24e4e8eb4b9a6b724e38cfa3aabcf269)
(br 128
(k 8 13 0xb37123685a2f6916e29f1b63d34b8cd441c776b84916479578719641cd824e9466120e42cee719e58622eb70b23cb1c85a3e8bb0deb450af5b8f549d8e16e212344e95f6b0cd862bc97146c31ae578af49ed69bb1c721ae93a72c70ce288c335d2724b0532304719aeb70e228c724cb0cf27d0c24f4af30d825753db486dd14a7a575d186aecd453cf49215eb731c42cf3b5b0cb231c619846b83d184ea3eb053331097b0cc55792e1aca7638c712eb73088fe042cda42898487a3f394e8d70fa1d472af3c9a43c8591ee49e0e61186599e58e184639e52ea5)
(k 8 14 0x2345d236619d63cd4d9391a20f4915f3d3aa641bd33419e685a1a46ceb4ed5e1d479618f343e4f6d11750d1f353071d66bcacc218430924392e8610d4f2257a96753d1445d1e527051174796b8ce1bd3345d06eb2bc834510f86a9a71571086da3cc10db491d34879e70dd48539eed720e8fc3e8a21a7b85f19c4238cba871ee3fa34759ec921d74b0af959e64ad076b9cc919264f21f274c82487a993c9f42cde63dca2a9b4f2d73d6b8d730caf958a32cd332bcb5b0c9ac9e1e1b6a2a9a30e6b4f1d661853611ae61cf44cdaf2b858991044924e9a97475a4e611c61b31)))))
(br 154
(br 78
(k 8 14 0x13917126f612c34d6bc843c8c24e6f3012c48096235c808f2c3308af35ef3450ef124591a5861dc5922441186639a5ae2e235d3990962695a94514e8a92134a8ad72c61a69ea2b0ef38102ad9280b6cf7202a3139d48c9c0c85ae3ccd720e9b9386b9e72b2ce90c1c59c7ca38a39593683bbd8612e93b6c6d9e6772cd5e7d16628cb31f4a7167175b84bc5d011df1161bd48789e820e959d14dc45e4b5348413e8858221edb3be222d56331)
(br 90
(k 7 12 0xc09a4d4b027d1c67ba94719ceb91c620e930db83a3ee3a7b0c4ad4e7b91210f3d484a33deee27a28e56a7224f7a7b5c2bcb0b5c71b0c4455e619afa93e86926434a6c34b5cc3c089f4842cee2a4c051152873acc9f5ccec909690f2536429cea4fa27a58a42690d2449f7024445940539528e35cc9c2ccc21758242d1fc08f7a4ad23dec230581585699e824c44b93421a7333d13eb1ae810a7ac12c69b31)
(br 81
(k 7 13 0x937a9ae3250ea71ae8b1ea6bccc3bd2680b0c9593330e8a30dea790a74cdea8907ad3d160e486ae489538619997449d1553a66618f535cc330877d153160a341c9321ace32c4618e4891c63be56b92a8e31acb9082992258231cd73d485a02c32243910f35ebe41a66b93081db6cc72cc3917261cac5797261c54f27d)
(br 96
(k 8 14 0x1844115b49d6752d864d95e7927a90ae44f4d2448a1d2c61b6c44cf4c21b6a589429c433dbce0453cc45e5ae5784589244b5c29c892aa8a57de70214b4f4c2a74cd7215e8b0d730a9e625d1123f87f10f619ae961ae27e7693e044fcc67a49c6be05317ba428d1167785d53d666386195f4f1334bced270c3a798355e761764f8115e524822bd273cd144d9863bd274ccc5b635c7798e411de5d1123fa1e6b1864adae93b6c24cb730d7279a586d95679abc98a6c49db6d77b9615a5011af712e6427d)
(br 99
(k 7 13 0x1c48952885a4ea73eb6c85956f728abca9ab4a7255ca7c092bb8aa34b0f72247152cf44c5b629e961e67b111122ccc22ccf20f5390c4611ef911e4fa29cd749cba0c46d90e9e9ee614e46d9ee7952c042ccaf459278b852c0441d4a46a4d864050b3dc46d8693454fa20ea5202419a47aa4e8d0ee839f54f21)
(k 8 15 0xb70db5895132cab3cdee348721b6b115679bdc30e42392e4aa202db08b1dd92f716e61aa2b4c84924f569101278f653e0453dbc7ba7a46f02b490190a5c808f78fce490c56f236cc30b2515925c986710a76d8c92ddee154315885c8e49394f4dd1fc09241c97231909f49e893a9e427ba348889ea9e4258a96ba1ee589f461a953224f4f45c4fccc8ba66b72e4c31ee4bade47e728ade4a29724ed27514b93e8b152d74993cabc45d3e5b835a2c174ee2c46b2951661116795c9211ea61264a2a6645932795984b916611267929490a3586d3))))))
(br 164
(br 92
(k 8 13 0x22ef74f45a9ee1f5469e8048ba1a2e85d0250d469074ac979eea5eb4499de3b974fac10ba5286b174a52d4ee1eeb50d6a54595d5e451e9e9db4c1059d63469aeaf2c1468a3a56eb38cf33dd792d50a24cf7535a51261dcef7bc54838933deba0f74a24c6b1265bbde2a3106b3dd16693ec842bc512651a2d55d428b31213ba0eef4347ba1a510d75196a578c4fb5121a35d171ef2b435161ce9338c7f5994f1dd472ba3ecacf37785a916eb30cf33dc7f38d3e79)
(br 152
(k 6 10 0x15d514ae8c449d37756baa6a8b810dbaec445cc9b4acfa5cd373487d4c8959f4752343a91a3eeb43ccfa36c6da64ea46906ba5ac931a46b9045da284c9d46de969ac1)
(br 162
(k 7 11 0x18e59a164be0f7316d6155dcc8c32ccf2c0d7c2ccc33cb034b24e0b76bc6c6da570b25f07b9857c0475a7c4ba4e8ab5ebe31c9f2cc77dac95adc61a164ae2edba589f96b044b742c895d1b69e80702174551f58247ea2c9)
(br 82
(k 7 14 0x13d60485d445cd3797a967267a26f2fa892f52d3d43449964f31127a35c93b1c9babcf301127c4b0235ceb49c938d246e0579ae92d02487a6953a161e5275d5e449d071a4dc851e434e04a5a6f79282bc895a969bd749ede4d23ce378a302c8dcceb49ca6e342bcd3c6af35d2f32dd29115fc8d49c77a577352d3724e3aee74d0c734885b1cd33c86d9e669062795a9c5bccf70b21)
(br 192
(k 8 14 0x799f48d18e778d73cdb6691d6175ae8903ddae61de43bcdb3a98b5d3486d9d5320e6a5bad3b1b72744874468d70b48d1e66bb5a7d4c86db5c3a85a3ebad1231296249124ecc37993f0d0ba30d8d468afa969be14fa29b415741e6c335d153a8af46954b23ad3b49c3a8eb41d8cf31965a9863bd6ed734c8499a824c8ba4541d0ef1ed745d235825053a106da5dd6d23e57d3cb1a9e4690ac32822344b90a46c8425aec9c29cc3aececaa29a3d2748529a28c8460c34fac911a1d457a7a8d2c851034251759235d126149da4f6d1689714ec70dba7abd3b49c6d8dbafa96c33495d43490e94fb01)
(br 182
(k 7 13 0xf74f430a550627d808b9cbd3d88e644b6368f92d0e85d86877c6d2d2bea0a5a73b78751a418a1a7d22246d0db9a8273ae85052d8da16d729ec32229fa3699ced2e202b0d3d870fa3a8829ed743dd3db9abf99097b5e3685cb64e24ef759e2ac10fa868c349d870db4ed0b45dae6188badd4793dce021a47d2ba938822a9643ec362279085b6c64bdee615f3b3acd79ba5b51)
(k 8 15 0xc50db61a669d23446b9a0d57451d8e6dad46b712cc9616667ac2a9a5865a1d296a3a0279c34b9a6e96b4280a224916a80901869e4a68c396ac269515c6871d1d013cf0a6953d4b493a5ad2b3b6129ed2a2b8de686b8a7759dd3d49c9bb3bc5049ddf1b1514e3f8eb26cc349e1431d4e8b8e2a2a551e5867515e24d868dae9610d7afa6ea5d7461a4e6be156b2131251d8f1e4c18a9c91e480e643c9c1608c7e343aef7899088520ec11e6c3a5075e4cb330cf3093bb8cbc7e364315ae91136c1ae226d8a420842c918e779b6891923be235109f88924809e4a88923cc3461889265ae7985d18679808c6ca36d7115da8b246dc447b87b4991724f07538ef39d4b1ae4fcde2b212c6adad6ae9a15c58231c28db404c90c16da5e3ad2790b23a50b1a4f5f29e93e1e42c8e169a7d)))))))
(br 144
(br 122
(k 6 11 0x41c41d868b853b1c5217352d4ec73489f5cdc42d6a78d8b930e0e2e4c38bda4838c78bd8429e3627e0e2e4c331e2f790d7bcad21af4fa888b1076335c9f8383990aaf2749712e58db68db1e2f2d)
(br 92
(k 8 12 0xc92772b35c326724ee567992b6b98c3c8fe5794659046b4d4e5a98624ea79f49da4ea7146c3778d31066bc1c29dd6939af3d1a71f1a679cde2e771e69ca561cf2b22f39a78e33cce7b1857bcc57cac8aabb399d8931fdae4e4d793acc4adde38dee4ad171061bd5ef72570775907b1855bde764dd3d1ee88a3685cad076b939324f335e4e8b1074acfa3c8710718a9f42e9e55e1ee3fa358238d6a35cb330c38d6a1ac5d2a9f44cc8b45dd6799c6619e52e9f)
(br 82
(k 8 15 0x2cc8db6cd30f23248ba228fce453cac9f63853d7453a153957849093ad9646927279458c52bcb74bbac24ca74060e4acb534e16798c51395792ea723e937584fc1d1f3bc36d5e69a9cc527b01a7b0c3f91730cf252d39272eb4584e4f2349fc34a9d6a5790746d0b3ac8dddd2ed7171a88a5d4541c689593eeb3cc77c451b23f0bae937968d73dc27d4e5ac7e7b3b192636d241c4fc3483d86ba41d1fa6883b1c972bc2ca029cad67b27)
(br 62
(br 166
(k 7 12 0x3cccb47d57282c8a3e65aae5bd5d25d5f4f20e2bf1e7391765a3eeb1de83a3f27049d860e80b5c5190732d5747c8faae65d3d862c30729f0d0c7a3926b59931f758ef47d079391f4ad07133a7c05afa90af5b88d639915845798fa529e6be15922bcef1dc9cb1cd381)
(br 174
(k 8 14 0x1dce341d015847b505711576b9861edd779146618af9d8775fca35dd3b6b9af2969ba9c86cadd620f9d20eade264fa520e2fac6498e32c47bd7820d3ce328f07538af30c8da0eeb35e578531eb089f3bc75cad07ce873ddc4f9af8f5af0a35c791a6e2bcc547b8af49cc3b389f32491bbe9e15f0d1af179b8c3222b18efa7abc578af86a22eb216d7959630e357d3d27126d783875ea462e96c4aa3858f8c349cd71370db38d5f23d4d3e039508d6388d0b55e13753b1c9714eaf23eb5348a094ec709242abc7ba5d9381)
(k 7 13 0x5c488da5a9604c08c09d657d3ca7c9ed23034f49ec3950b9d3d81b49276a581b0e94444a7b9ca5e5581b09272c653ee264e5581b494f5c4999864ac9fa7ea6a38524e6192b4ddd64ddae15c6bc1c6ba0cbc93bb88619c6391a4eaafb486bde571a08b1052755c6a220f7112773a238d504b8d44c2ce77a25683d1d4b15e759af3728ea7e3427cd79bde5710af35cc3c2d47521863b98eb498d9c9a70315)))
(br 52
(br 192
(k 6 10 0xde91abc1549d57b6c34c9d25db677adc1bc8b578d749caf53b1c29d8e578968cec725caf3a8af4688b31c77d352d4553ac3276939860a5d3e1683a6edb2ddaeb5)
(k 8 14 0xc3459de63d3d7912b639179d24e1acdb444cb61c344ecf335d2eb7cb43cd8652dae5bd4bb8cf43b92b638af30c37a2249b5d1624ea730cb55c461c54454a720d2b3ccaa3ae361a3ad3b49e7b610af9ba961d657b0b2b406d2256ef0ee459df8db08a7e7483d8453cf6e216e35d8f171d66b95ea72962bed291b0cea2bc639de45b04611251a61483d84a795eb0ae33d5ad7420e8b3bcc7a38d7498eb2be46cc85a8b7dac36d23ad4f49cd7b0d346194b6b847daf4b2c69dcb6e29c891d1d4b1af3728e31e9e30d4b53e1b8d36a52f2b3d1ae79cb6c231c9722c75a76af26c5bb5c53c9c80897538db22cef49b0c31e2e2bcc753877d2d23247572737347d86750a7639de30d168d1865ddae9d8f393ad6ba38c3be9ec31de458771168d1d61aeb0c7a396e49b5c9c9e66bc9e9ba9))
(br 192
(k 8 13 0x31c6d9968d88a94d5b9d846b0ece94c6d9fd5b93abc57e0e8ba3e0eb0747d173be9e9d82d1d48d93b0c29adb21cf711e498c48a894ead71154b5ae29ac728caeabc6230cd710a1dd1aaf2c851d746bd34a2c909b24e8735cc33885d10f274ecc34289d98693a1c5d46924518ef4e8eacf54d2c2a6e54a6857b1cb39ed0446d8e57d74ea20c972e8c74688523446d344291b5d2498d4b5391aee6b2a35d1741e833d0a315e553a8af468833cd0b5d14641d0d57d34b241)
(k 8 15 0x959976f19645c5469916659176d92f95d744de2e26f5d4589f4ad4e5bc8bd2c95c54b0a1a9ed76c622a4babc64b14959930725733bb88d24c5b92eae8c73a89341d1c539169f21a8fa232b22e45a82a8a5aa6985586bac9a7bac97a3e1aca31e5114b51fbb8576e696aaf0745ca5c7ec622aaea5a658c9abc1c83cbca5c7c64a8e9ea3e80c5ca395795bbe9ec314e9992f2a31f21aef6187194e39a2247e035d15d80a5c45c555e22cc30733cad5373b0b0a9a4114439a2a4551e4b8a425d4b5867a41d01a690758483cf501ae86f30e2a392ba39a968a964ea41c4592e20f791c9792ccf4168b525c735d2569ba0f153091112459388b0cf54d12655d2b3a92b1cd75153cb5c97a2a4bd4e0f246b06ae6bca755f12a0907574b19930db48cb55d1fa689f35c4f9e63909fc1a2aab9e4a6b26c327)))))))
(br 134
(br 152
(k 7 11 0x183715a56113625d276d92726ca0b04b97b873a6e93ad5623ad2730cb8ae49596442a654632258b0eb5136c35ad4197db42bcc326e028897226cb48931125e7bae44a15ef34ad112081f5726154452925635d01c56a529246158973312b6d5c51a97816092f1cea32c5734d)
(br 147
(k 7 12 0x302c943c7ba7c5195bc8a0218e61162b5c0ce4a59724e4c927e220f73eb249f608e33de0252ca7a97330c7305924fcef035d16bc889728cc7c087d608e33de024bcc728c61b061e12f811e4c14fd94a393e38cf7808970aaa36487d60442d936d60973690c9c8857ac4a352f021c70f3249f60d343bcf71d50fa38793053e1e67225cc728c7bb059361)
(br 157
(k 8 12 0x41116691f51116ea389f6d94627e96c12c214e55106da32702264b5349011c653b04c09829cb25113eabc31c87a5864c1db6184b6b52a0b05399792f51b0c208c304f3c912b52a8c74fc5192e63cbc9f1ee83abcef3e98108248eca968f7b0b04a98b53ba22794e4d29b09f5a86d9cd39578b54b89cabc584c2c0a72c7648b14be2280a94a79365ad711e4c113f81b28539ee588f252d83714447ba96b3e06ba34ca31164fbdc8fa6f4ba88a7c3c53e352d25e99db4a59337bd447ba22a8d7672b9)
(k 8 13 0x7722c95a7c3cc8351cee1cd3ec11ce54cb97b9397787d2e53e22c9759ac4258c22d6a627d8288b6c5a92e5dc29d8f63888975c9474acf327d834b13942e6e91a561dcb38fa8ca583e94b7156d6a5b96627cf728c4fd2d8252e22256459de34eceb130231cfa4aecea319223c8ba6e0271869c5d3731d4edb16e809823cca364bdc6d9074dcbd5e3dd6752c5b9393bc8b698b1d2c69cbd67711a639d4634ce7b38ef39e967bd44759df115cd3c36e965188790f4b21edb107638db578db69cbc63a1ea3b18551a4a59f4348944118e31db63bd0f47e96871de63a3ea313634caf6d90e51cbe9ec3))))
(br 44
(br 174
(k 7 14 0xd320e8b27c578b16993751bbc2bd179eacc51b1c95a7a27b2b57895a7b175291f4f52b1de95c6c22c9f2ce7a95c5d075c8af256a328a52b02b4b1d937126eb69179e9374f563411664f8ef4ac59a571b0de23527155ccc428dae18f3d21c7928d8611b9e93dcab025506f3c90a46d146912395cc55f01098d7c83638a527ac3272b94c5a639c3aac453a3e29e632f2723ccf55e10ab325698bbd4711)
(br 184
(k 8 16 0x4d5ad6f14a3d6028513a3987a24d6331e964f43de2e77ae501428b345c9ea96c728a1e8aa4eb24038111730c711d4aa45d3a5a91b1870f14331e7b17c08750c78b93c45c9e9d2d48ba224458e5196a3db788ba174521e8bcf6963d487a94c925629e2eb94450b6914e4590b43d46186a72dd3a10f9e955311474513a4f5668b98ed71175b966f520e5aa960242d0745cf5295624fc51bbc779172b1a65ac5d725b48bb1b3d4b622611862e56a50d458b9079989eae4b2a7aa522e61a6745b78a522e3dddeb9173114289eae480a3e968c79ea949998745a59e4598b3958a55893d0db32e8aaf256a50b3698872cd5e5aae62e2dcaf35cc312f57946b93d429e2ea588ce41556d28ac914557ac6565a56d2c6622c60f15)
(br 194
(k 8 13 0x14d3ca7a27c9cc5d3d5a81687aa69e46ba9e93cf58ea50c3a6893cf4adce73227eb1a724914a61c48c32a71724f0b14fb7a4f1bb4db4b98c79390a53ca71a717021294f29eb0ed2174855bd4bbc8db27cc72cd1f1a661c5e734516f49d391744110e619174556264956da2bc4993b6db0c7591757ac436d8612569ca8854cb268a186c72bc8bb2a30ac4b790a31e96c95291b27ea9cf54310795a2c5990745c5c45d5e5aa7d73910872c6cea58d39e8d330c69907659868b29617e7ab31d65a9a69f8b91741c518c34e91b57c045793ac96d91754c9e91fa2d9c9b9ee516cea596d29c57b4e7b0163e047a897a94f2294c218a29185792a6a1d96724fd6f0c2bcce67a25ea512f21f67a78552158634e2f6d2da34c56d311)
(k 8 12 0xeb4c4f515e3b92b4593e599cc579464ec9c302a0abca58bce45990e4ac9f57c542668a10a995296d23e215eb451474d07a4e8a542cf7024f52b1434f7024f6d31713b0745682c913f4e4f2638d75a96f49d397a93f2de42a4f2f257310f5b790a93da4154a5878552962f39b68332cec1dad8118f27079578b77a94a8522e8fce68a2376f2153949c272c752d944291b43ede93da46d8b5274d365cc78be067b011ea4beda5be7a069946752a93a5e50b6d9c93949c410498b4b1b6954f52ca9ca7aa53c8a524e42db52d147cac56d311))))
(br 174
(br 24
(k 7 14 0x2376d41d1f22b3122a8390b41db636e2e0f33e8eb2b599049593e59a2f3d02a84a20bdc8fcbd3d5785527a75609374acb351b2427e564bca359a2e08b9588577a2ef74bca312877966852088dacc7bc5e7a16a2d3cae4308fa4acef518891d43ca95a626e8f9f4249e55e4f51f2772b5aac42bd0a308f22d45a3dc59a8c61cf4b12a8c32bc579e457ac4fa36c599b6254f66301)
(k 8 15 0x2c3172e449c44459b64450163cf480a222522e2bceb6d9deb11179ea0234c8b30622588eb35c521042d49cc32568fb2aa2bad923dcb15c9846089315ef709457ac592185411bc970c2a8a2c8f148db0fef71acb12488bbdcb48c2a8ac5727102d6b8a722dd68918eb4a7220a625a5391a64792e291063acf74b98ec9224aa3dc8734c58a02973081c932008aa2d06b639b60489bb6c4c986c79e9a42be569b8db332d0a222bf02c72ce7a45c93c1d15b090436cf7998779a5865ad5147d0b48d3331609d45a4459253958a220fed4924e212512a50aa988b115425c8f14933312e4c2163956a4492941eb52444db48ca514933312e4e224e5529512b5037bdc7b9c54a3dcc32c2eb2a8554c6021133d18eca9041c7399e882a507221c933188877cbc77bdd7285))
(k 8 15 0x22c456628d25e5ad47a59b67d1467b941515656da7a095654f6de294a2bd4a28b59eda461429a9615651b64f8a563cf69701077a74fab113d3a8ba45cef4692b4b4aa22f394543d8fe413029c8b6da30cef0e24bca3468eb42cac8bd0c8b9871f0833da28478fe75154519162aa34859ee51a15ea2bc8fa36c752b2457842b6d8e2571b43d1f5185b4824f515989d40c33da287bc56628d131979b6d69f58258a648f89996da7c6dde21e8facc9f9f96f52c8b2cd0732298ada9ec3d0b95869ac4a1a3ef71a6459664f89f2fcf42574bb4a732f8bae43e94b4e54a2cc8dbbc9f15e69c5d7251430eca2be8a7d18e57a960279))))))))
(br 76
(br 88
(br 122
(k 4 8 0x24e3089f18a6a9d25c4eb3cb9)
(br 92
(k 6 12 0x7f49a4648d3e23295bbd467d1234d448de70d13e79a1e9cbbc759e7172d2576a248e732b5795951c75cd46f4b8f343c45cada623f590e747dde95d1c4fa566f1df350e747dde4f96695c8d466d)
(k 8 18 0x3dcd31ceb51ee73a8c8d90f45d1b47c8d93eba45d0f47e724ad1b4ba2a3cd1b06d2561a47a3fa911b47eba3992f01465821a5595a9234fd174d59e1d4951374f5b61f51f95ea50146447ad491a7e9ab3e7643d3521f1722e4a9172b26a8b8da4ab042566a8bb3e8aaf16f5754ba393e5b545958731fc7922c9728d8a45c4e92e699471f5989f1a5595abac8d8e64ac5ac3c77c7c60aa30dae90d29c8f4b8ef27c53cae2a4ac8faccc52d5d61261cd5e3be76c12575146424e569ac6d0b1b649a1a3692b9ac55373110f3ccfa4a8ab21a9ab8d7e23d6a254a7678aca8e9ab8d0e16a9f51d3975896b04809e646d7e3cd9eaf26a98ad44e61a9aa8d3727)))
(br 152
(br 92
(k 7 12 0x26b3d27e95a932f0da5a9a657a1c4f4deac94a91a6aa310e5186bafc9d95ea4bde568b2da5767a9aa328a915a39ae24ca54d519456560c3c08c1b6dc4579475d4d61eef0eba387d49a6a4ed5153535c899526b69546b30d14628cda1b5821c4849656a9f)
(br 132
(k 8 13 0x9f12f4994ab312ec72de3d4e7a592edb14acc89f2ccdb12887abce74ada5511b64981d1f4711d45f8dbb9a5659cc89b23f6b6045993e8518e36a5ee239c91abd571b649eb45195e418696b26c39f4a850b21a4eb6f1b7810ee5f937274adb46d8a9b1cb6acea9b6d2a255ad2a36d86d3449a3e9d9ce236c730d5e2ccaf22dd6214615190f27caba3f2b6992b27c0c6e3d52579d1b781608f735ceb2cc51c343de4628cbf0ea3ebdd26c70a355d26738d743d5e43e76db20824d8e9f89338d276d8e324e56af0bf3baf662a8c41a56a51289da5659a4c579ce26eae4ad0f9db6f5b5d)
(k 8 15 0x1a651a54db18e698a26d166638a28527a9aa74b5135ac8c325c3a8fa42b1eba31d0db696d18e5ad74a24910f6d8b59a8db5b54d4d53d638b3136a7adaa294921e95a695d2567ac70b587cd4338106da8d8634d6621caba3ea56384d67ab35a984b69815a446c63c3f02b4cf48a8bf4ed73d28db31f036db88abad2a8db54d869a532b512d2a88c7c0db428cc7c0887ed6d33d10fc08c2a88dbe0d152b19276a4926254a38f91f23e73c9d0e146db565471a45a96686a322ce1e772b2a3a6b1f14e43566936b8d71ae95c6c4ac6424d2b0d758b52328d8f78a91546e92770da931ee6b9df3b4d91b0825bd3b13e368fd741eedb24e663ce5e9192b35e368ca3e7321a3cd018d8a787a3f2711fae8a0c6e9246e6a1f44186a5c1d48d18a1a128652375a5b55dac87d9ac555ec1)))
(br 160
(k 8 14 0x4f47dc691bb6e04636a2b695152c341b652d446d84b81b287dc695123781b696d2967b71166618c3698c349d8e27aa2e055157a5463907456ba8683bc5ca4ae2c74e86521a7d1e93d5b51b45d151179ed7428d4b0d30852a8aab1563d1b4e2c90e33d52bb2859f26b7c1ca58b359cd7a2adb2bb88a32da510afb2aa25bc97b69c61a5959d0da7116f83a567ab3a4aedb7125631d6d9bd744a674f50316d88bcad6663dc44ee569bd74598855788551c34824acc31867ba2e8d9cec720e8da2ed31ce8da8d2b0914a7aa8a2142884a6d29e214129b6ca2d48525edb712da20c34b28a71e90b5d063e7545368d342a56121f4f5514096ba34cc74ac2449d491b420c36ca0b3b3c2545aee649222ed8b1a36d9495d149514b0d146b6a8b5d3095d45cb6c36730115d9e88cd14bca32a49f52ac1)
(br 168
(br 56
(k 7 13 0x5a3e8a522dc4598fa6d14b0d0fa52a546991626a95ea4da3cd0f35c9f13f2b4347a2cd2b4d47b90f0d5aae46b93e9599d5156db882bdb62cd2691cac59d1459b5243ee36d368d32bc308e6c74a88b25c52836aacb3498b39db1c9ba56afae8972bcae92ec7296b586c244ad3512b55bdd2e12f5d1cc7794f6dbdc399fd155784d44aa52123e9b41cd263f9e58ec9)
(br 48
(k 7 12 0x9514b0d324b6891a5b6d515d66b8bf049b5c46c35561ae9553b1c4deba4aa1ab384904515ae04aa564853956c784a246150d2542d082eb35edaa29712e30d0c787a569552c6436ae253eba2fca39a8d72866bcad1647c9a9c685a8c5a946a5a1c54d2bb88da4debb2f5988516651d0bad09ddad09519355acb35ae461ab9)
(k 8 12 0x1390cab521a3e8f40f4dad689cdb52a21441868b31172b435724349544c243691b42d15a49121b5494d722c9087302a336ce64ed1f4b69630c4eabc86a950a4354f5ae2b1926a43d2a43d195a4a49e42504aabe7629e4f7598641b696d6a441dd6890da4ac66b23bc0a752434958ca92c30a32cd262cceed70eeb7b02279a922549ae89314e95c7e96eb21e9a92a8691525426c347b9c68a8a752434958c9654543992e8adb581a4abcfa53c8ca3eb7b027326a6195e9726b15a287d5c4c083b5d03b4929295ae21e9b53543572c1)))
(br 96
(br 74
(k 8 15 0x13515b53d1f8da2e83d7447d5e53967490c387d3414653985d6618f343e4f6d0655396641d5e42d0743c335907939879938b329cc215e7918482146405666133a969e433451719d8b328c249a16a5991c9b48dceb02ac8a9e069a342ccb0aace768a2cc41a8c2b9175399486a34752091f4b49f25686a9d130925619c6d5390b519233dc7b90191dbcaca8a56493aed2419c29d495da4a323108e5be9e7b96f91e049e4ac91acc47d49c48d69da9e9647ce723e738eea7256afad24ae324ae46af23eb33983797ea7246719ee80abd1f39e4e7d)
(br 154
(k 7 13 0x333015c56929244a022244a2267a6153d525010ee63a346ba74822249dd2459c042774950d4f47dde53d67ad3ee043693a1668d1b6639667d208519f4f34510b8f86db24d727e0e1139d4f579879078ad64328fa56457e846b93f812d4359c68d2b27d1088d33a255642cc9f53a1646cf6e2b9)
(br 134
(k 7 12 0x34ad41bcdb0efa9349948d1926d8694989749d1f55c93a6887a4ed26a4a3ae6927d0809ee77156690ab28cee59c24ca1496dd4c718fe771c7271de639231bc87a4cb6d24eea32ce49dc631cef9daac48dc649accfa15fb14048086234a125cd754d0b9aedc45cd251a411c69191a369495a8208d28089b35ee2650d26db68931fce33cceb126b30fe49a8cfa79)
(br 54
(k 7 14 0x5e5a1277810e63264f492367783ba767d424696d927425922cc8949d948f877c7d173e91747cd22967d08b95a261222f475cd742e6d2a4cb4269122bcd25ca5a332a4c9ccfae261b694b49c61a2894599b6779231666dc2eba47d0f24685a1e4fa5883a1eef10ec7202b336e4e1f49f36c7bbbc7a2cc89194809ae799f4b939d64359c6564ca349272cc93a8cfa79)
(br 164
(k 8 14 0x9f3bc9d8ee1de325169696dac3de2e49c4b77d1c9694d3e8a6a5a41c09734b51525b0b15707466da4550b41eb20f27da2b6c3b91630cd71f47959a4c23f590ea3ee06ba1e48903244e065a1d4651667d1e6da2b23c9f68ac913a6292b31475a744d4484156469302b6ab2d709aaf30cea60464d1426d6437a8eb9468c34ec3bb5c6dbcc6d98f471e75918e41db7ad3e8c429cb9629121df4736cc93285a93e53bac3b94eaf0d66db0cea1d)
(k 8 15 0x2022face411e45993b3e8b3324f3452ce2cea64067e77d65691a9654fa5ca121d4c70ea01184821467d147453c90b4241d4796396677c7eb20827d1842a2acaf1233bc5c9594e5796ac726e83a568b1ae79bbcd241d3b4cc8b90728e6bcdd8e5b5de41085a0f376391f599df59c0d74b4a5a31cefac91731cef18e455de4ba390123eb311659cad2657495a0fa928b015e42964dc4b48b3534821a6b24b6e208b328ef2acaf3a9a44f5593293b4f55936a9eada412249eab3793a96b81ae874a687d1a6b232559534823acc5115b68d72be7a751363ba34a2ada7d11a6b4fa2918a51d1a3eae6e24ac1f6568fdb45b5074ddb61f43ec7d375987d0fb6d779043be0e8fd642bc893a8890d2b946cf6ba31))))))
(br 128
(br 90
(k 6 8 0x18109e93d2431f024d4c25b5654f67224f35524f2a521e42d8e1c566605652ca211694b590855b6b24e49da96d6ab3855c6cb09)
(br 78
(k 7 13 0x2cc8fa4ce74ec598d21dcf2af14353d2ba28af9edc40694e6994d848b330893abc9212b57c5e7222f454f452c732168b090c7a2986e210a93d14a28a3390929ccf7325916646d5e7a9869387527cb31124f98e1d03a3ae643212c6f29e52e3685b6c9236c9f2ccf3490db5f98629caf6386f36c93599091b7911e463967590923cd246198f39b69b436c9f22d7e43d2322c9f618c349d8e1a71743d6735)
(br 81
(k 8 13 0x294f54e46dc249ca1295052afe130d2563d9a64e47349c57a1472288c33296d4ac4a9ec5f99462944848fa4d86893abcc39a9e46da6a2b30d0a2c0a543231d2b07d57c35353c93547d0d9c8f43e9591f4516043217e618f45989b5f98e61c9c973c861c7e7210a31e4e9c8c3bd8513b9576505a31cb31c8c32ccb226c7d28d74166778793350d3991db4638855ed470884d1f49528d16126d17e6388f9ea956194d5155d2550d5ec6b90e5290c269dd6661)
(k 8 15 0x4b4f443e46772ad1b27a3ba1a45bcc8688b25a7a3b879d749e116591ad1f4350a46e4e3cd3348ca2cae72bf22e8d9ae739e62121ae8a8549c21a8528a6d358eb395facc9ca4e1dd3d27a9cc3c9ccbdb6465e6c312f27e7e4ecf350c59d2b238691b8b9433cc1e6b29e9ef239ab3c45d1b6d9ce465e636d8646ce33cd7e678f326e6baaccf2fdee9722e2be9e43e8a54e1249c1492ea52aca7858a6cdd4351c57d3c59c9e4659451c975295f4553e5616653b5c9b0595250aa592e6ba12a52baaf137278d8a72363cc7caf0fa3a8da3cd241b61e3a9169361b1c4244f92e3fb0c256124db1484b1d4e0d6c35589c91f0f06b47cef1709e4291f9c84f1cc87ce58667a549f23ea191ec7578af2128726d66d3))))
(k 8 12 0xf35d1cc86c5475a2c434f21f4f536a5c23482a28793e90f3dc7f52b1c5bc9713ea2e145adb60e7a852b1c63a7ca5aba4bace3e5bc971a65ad2d6d06d4ba97452e6afa96b6d765631c59a5c33d2e4eebaaf12ea5ad61b090b36988b3287d1e8ae8e6af1ee3fa8e9aa5ca3b4cda2cd171c685cad352b30d5aae43ae2a9e873454b2a7a01c089d1ea52d942554b3d30836a4ccf17e9d456d20b44352e8adb4579667d294f319)))))))
(br 92
(br 79
(br 68
(k 6 10 0x127099cd562434e22c53d4be2226a8b91f95ac4a5a5f1136aec369ee758790eb45a2e1761255388e30f2eb88a5c848f21b48b4cd6238c95d75331c68b2570988a8c919175754b2ed27758a722de6c1)
(br 70
(k 6 11 0x13d22e2ca6228a2222a712e2978ff21444f238ccf1fcdaaf05998a2248531116711cf1136aec174f21d679888eb25f21434649b4e2970de919ce759174cdee1345d212619167111679498511e4fec1)
(br 60
(k 8 13 0x4e488c55271157188b4cd6224c7f256e3456221ed2b25e3fc5642a3099a2f390de45a668bc55d63bcb322aeb9192b13c5152fae9cc84a1f392ba3791145a6715718eb22d171bde6af1163792b2ccf31e6f70efa8ae236a6a2bcb386bace241cf738ccf22eb103fb5dd671966619c6422bc97a3e589c623f512dce33fbae229727239a2a1ce8fa5b4b1cc22aba9ad84a58e68ad44e20ff1506296884718fe719087f88ad426c7713437986551752648cfec1)
(k 8 15 0x22e5d05dcccde25e2e2568ba6b692ba9ad4521459544862e5a487a1b514853b4b511459b4888399884590655288972221fcb61fceeb538a9445c45cad5e5d84b946214c423d760bb38cef90cad47111c8a31d651976b106331116578e35dc44b22bc7f16e88a2ca23ac3de42972562ca1a9792b3bd0d7b90eaf38884a8c7ba5c256a390a131112123d4644576445213f8c4518fe1c6a33ad164d576b114645849a2d621de71a8e224bcf72c6625910639c771d6af2ecfe28d11459448a8fe418f33ad1652d2f3dd760bb2121a4ae42f74b9c4aa16428cbb3f9312c8c45ba223f8bb11699a8cb2b123e38e2247d62162979ee8321d5e23d7621cf744516511d65d8834bc35c84f727e87579c4da09a3913b645492c8c5311cf1123e8889ae445d989447ba224d5218f87f739c56a7d))))
(br 69
(br 144
(k 8 16 0x14e59a4c779eea31ee0c50aa52e22a96a22a9a9e61085a931eea5188e33ae227d0da42a222bc854994a8d1062c8d613c6b4446d3061a0b7539646b43423c6b5796a311d711428eb2ec7baac5a8da42abc7b9de4696e973e81eb4cb52ec5dbdc5d82235c454a691a65a88a9c6599e6935793921527518cf1d685a4ce388820f15759e659a4c32656419e62cdae970ef628d71e6ef499c6a310883609e41ad762a859cacf325641b142173b69a94f228c419e69736911222a31e6af2ecfab10654b8934b4f516e43995461465dcec5192e5da4cfa342570d35f2567accc9584f1f4695dc1d4a3cc41d26eb0f5959e641a8c7baed0a6116a599111bc8f578834acf30dab117e959f467a355623479976b10f75d9ae79abcb34987baec57bcc834ad3671)
(br 149
(k 7 11 0xd33cce31de87d2c57a1e304f216a714c4c143cf46b893224e334e1e2147ad2c8da1f3d77a8c9b91155d49699434c5de6bafcb2aae9d8f52bc214dab8965aea1a61a8835d0d49abc9b0fa86aace2127570b7b9aaeaf2ba9eced4998bdc59877abd3b6289b25cda26235abc559b457b14e23149d9b5123cc53bac7baec445de7ba8cfa4eca33ac9710f7baed4ab1)
(k 8 13 0x111455074e426e36c9236d724628e664ce2a10eaf1266b95ea38dbcc7992e6088929cae8e642a95a62bc91c452d51c3c1c67a464c14454b0d7889833d3c9271261852f0f1af0b4388a9e47d1de988c2855187d1c46d58accaba5a7a86d27a41eaf5d4d455937713893d2fc878889714af54b475c443ccc51b4e229cab3eabd6221d8317049eb4fa6b51228cf7428a33c83dd4a51936774b4a221c4291af729624dee136f742d0f513888917e8d17e3ce96796085fc2e2226c87a168710aa32fc1af733b95d5369e5f936f7989512765789a791d630a942323cbcd5e51883759f4518973c89726ce232539449b5630d)))
(br 89
(br 70
(k 7 13 0x2b28712bae9de8dc844854e8bcf4a895d46e42888931748798cbc2932f988af5450946d311d62cc447142898a42a726cdabb072428f21d6f30a775cac36aee42988d72ece29711f45e564193d4be1ed309b0e2975d90f20cfe4bc879e526c1)
(k 8 15 0x10f4bc5d330f524cc22d4e2a50a63ba321cea341890ad490aec35a42af498165466d17647ce75198486a423f8a238ad50e077a4cb790984439c652d219586d8c9c52e7d0fa5aa12529064ac871fd364e41f643150e743e2290ad4278c28ab052620d0f3cd1e242c521ee31ea7f0d38b8e799ac49590d879e61f4c327733425d61bd334255e934b9e4a592b51a7a0da22a1aa313b5a9a65dd2c228da4ad4faecbea208a36abb0f1a6739d72b22e84aec73a0c5192f28ea2848e46997634d4a4792627eaec25465919e21aaf25d26798893920cf323684cac959e6a312345e7241a5645de6af13b49de6b5093759c679aee42435492922111e1ad26528aec26225912f4f6ba5745dd153db892f8698662294499ac498de7917639e572109323d5e38cf333d7669a1ce285))
(br 119
(k 8 14 0x8d1e4a88a798a145388579d1c3c91a42ce4a790e4491a3c8ab2949b42cac1654a1cc7f53c3c8ba6619e7245d4f4ce562dcd74e4539af2b75864ce4d714e99a2f2b43dee972423ccf6439114c51a23c90a144d9e48d8b8798f349936479e4850fe7ba344dc5c46a9e6624c7b89390bac959ae8baac9883ca4d6290bccfaaf1124691e3cd2e3cd2b4db0450cc53c90a35d0f4e458bcca2a632b2366ba8e9c9e62bb1113788d954995d3cfa0e32c9546125c8f0c287059958878792179a144992b3cd0e3d86d58a254e13f499f4499e490a5679a1e856194b4dd4715e96c3cd74e426d5e7acae66a3)
(br 134
(br 59
(k 8 17 0x25cb51ee43a148d1e49696a519a620c75d3c51eba3ae9b2b0ab759e7371d7492f92b3cd2334ece2d4c311a10a9c699e6759cf5d31a9695baedc43aebb499d873a8cd35bc84859ce14f2175c441d709518799754e256f7242eb12ef33e8f228e3cd744dd3479d2430d564d8844ad564d92f7146b046b8e734e7652dd61854e41d8614aa308a9b0eb3dd821ee5d214a5484c2a731a9c90a3c8e2b510b7b9d6799f479b0e9e1f44397ec309d9d65d484c2a731a30471b6ad6d60d35da72798a78fbdc799d673cac9095f7b90f071ce79c8c698a238c3eba1045389dbdce743d46611464d944b8b1a7184d44438bb4992e5e4a8dad090c35d5350a2bc853057115e59468f3276f752cc428cfa3c8a326cdab1)
(k 7 11 0x890f2af11742430d83a94e5568d10a2e3314451a444b144a9c468f21062230c7d2128babce20faab3089ca24379e5629712b4650e4cd093c84108a2e9850a4444e54eb144a8c1c50a1bd093c84448221ce28506f7ba166794e8d22e849e6e21a51111134a3460a248b8f39098279d4890bcc90bae729b))
(k 6 14 0x1e6970a526ce21eea726e42588f74b8d73cd5e1cc8348cc35a8f7608a2a129726c8d69d9c5394a4d90b1f4c54b97c609a6b7137799a70f))))))
(br 88
(br 122
(br 81
(k 6 11 0x2247908da3ea29f463710f6958b327d2b3bcde0ef6169f27458315c682176e73dd27616665912ba794e99cd44e8752c8f321)
(br 78
(k 8 16 0x24e278f6406ae95cd480ae3451665f99e36d766f07796495b68f620d07aba564ac8d95c85b6c7b89283202a38be49ac707a7a2cb88694a9450dba2e144f6d23088f1f463711e65d93e5a56196c84419764fcd48d99679a1695278a39e680a5479a5b214d44f9e65f1e44d57693d8d2fab9214d4951766599e6925a9a92a491e4f652c27ec6bb13539a4659ade57172ca96a8a167454af0a908c0d85512c2a8cb43bc9e3da57454a90151cabaec2ed2783a228ba7d2b9accc4f5072cb1916e52a8e8cdc4b216e919b71741d2a33b07075de97983cf64341)
(br 75
(k 7 9 0x491a41489a790f224a241e8ea154d21767530dc414859a568b2868f967172488baecf316f2b30a549586fa7847a0d432ce2e538bf24ebb33e67350754aa0233cbf388969d41c49230a545225abb348f321)
(br 87
(k 8 14 0x1de4f9b67d1d499a9ea09c43e8e2551241065d1f425516711d62e1f4719a94f4cc7ba0e8b95875059a28599a9f4aa0bb1711741ccc4a86b4c455459c40d6a1a3f174aa427524aec175160b28b0b29aa7c16516553e88b165213a82922e41ed21896419e659ad1f8b94e0d707459252a7326a908ea13e479644f99335484fa06255d41b496429141a198d4fd169994e494ac9c6599e24e9e9984f91e4996454db735484e627c9b23e4e79)
(k 8 16 0x2dc73193271b69099e24295c1d3e614aba557128a7d1bcb313785a0ecc9513d89527eaf3528e8dc8422d2a4993f2ba7827883aba568b1d44f95421d2a20d3622d4a490d68d94a610491852a2ce6a586421068b36c234ac551163f9244394a61228ac2b69bd2d45c18f695ec40fc6b17f1b51d2a2ad1e4d95f41d3f638b8ab24ca8a3622e85a0e95459264dafc83a3c59b3c51e2e165352aa7e662cc51db158ee20fc6b077472252b1712b2b1a75ce0e9ec8682bb)))))
(br 82
(br 152
(k 7 11 0x10d3bc4aa7a32c29e1eafa2877a566907a5a966ba4447121e699ada45d865e7511868bb4466a2542557735434d210e49916bb28cb5274b26110d13b35ce99d1ed442bd1622cba30877a6ba93884acef437528b3493a49)
(br 147
(k 8 14 0x1b6b525c4ce6a9d1c68d9e66dabc9da3e57e0c3788dabcfa25e2e4f6ba232af99e642ce029c9172c96b0b3174cf3228caf25c4918480a72b5868614a8c94449c99361aedb47783b95e1f9bc3093a7da78af22c7dae86d93f0d1b64fcd479c856a13acb1df3b1deaf9984eb2d2d1e677abe2e7b16638d6b4d5215a8ef167354869e1b6733cc75ace2e15e90cf561ae96d4644eac63ccef57d86675713e27287a2c4f9b67d1b6895a88f1f42e892955792ea713aae8af4aa4341)
(br 157
(k 8 15 0x95c3d1b2ae95c1c238491861a33d1e629073be863bd674f069ec92b2570f46d0bd4895c3d0bb08bb44d744ac7a19ebb1cd394e8cf3090d13f46cef0c6e286d94758521eee643e8e77cd69e256a325630aec88a3638cdb3bcf2afae9f4719ee1e4891a52121f2b4590d20e7b9dcaf25db61367925e47936710a68ca5e7d4fad42ba8d9cda627c83b6d6a1cd395792ea705acbdee759de1c6428c9438d97112e9583d0467a5e87a0214f0f33e3224caf778ef27e0f33)
(br 162
(k 8 14 0x1736244f62f8119f46d478ba56bb4e445ca78f84f8ef174acb336d9641c648cfd4a029cc5d5e4ad4313f072569fa4d1f0db1ad478babcb38525617c8b43e2e26653c3c5da971b1391851647d4746cef4ec5cb23bd4743d0747c1f4e6a5c6c63712ae578a746d0b0711e55f179ea562cca5c5e3f5d139579768c8189647d1485d916cb21e50d3f8babc9c94f1f2485cd0b95aec9730a5445ca78f94727c99aee0e41e8654453a2f919592b45d1f42e0335)
(k 8 15 0x46cdb22e959b68692a5ce6a21e998ff02b78958d9cc1a51620d0d50d1f8b943998fabb23636e2e88911b08959b7174449ea3f1b2793d2be91cad1f3993d4ad1f5dd74719a66da5c8f8b4bccdb8b8f34cc8fcae1f3914f4fc8729c8f27e2e838ef0bba89c645c1d262dd5113d8b93d8dd744aaec4a8d23ca5c12a3ccf62f395789ca2c9f2cc458ba248bb30a565a12a59adc9ea568b28e95bbc4ad3e4acbe221395792e5da545a8958b8fa53a7c53ace3eeb)))))
(br 152
(br 77
(k 7 11 0xfa38c346d3729515e2a88b998de4ad0d4d56a4551122a6d16a5d95d5355f0d3a92726b1b4449dc2c444ba3aa9c53a369d9963ae23334a899a55354e92401d889d47dae86d9f49d9a8799771b42c24983114a8a47b86d22285d75356d895ad43dceb3cd827d3022bc9275868833cd2b7790d4450b15e69a9c42d1653ccc49d5e4b9a64d5766d11699a752a69)
(k 8 14 0x9f176b33bc65c344b93e21c3f94655a2c8f2569711653a7cea21c77a4c8f1e695a2c5d96a9f3e87791fb89646d29f354e8216bb274fb4f0779ef5d95a2ca7a3295ccc22c9795a9d2aeb09724c8f998e325c8f5a8972ac9323d161fc9726653a3c6dcfc25c874f95d2ed1545cac93a2a22e665751553bbcc0822a5e9724824d76a30d3a895a329f16eef05224e8b23cd2c10e34f9de126db3bcd38111e9592b4d53e5752777da5513e8166baacee59d27b8123243d11464b36915d514535112b44495c343ceae95c3d164ad4e492ba9a935c085fa568b29c92575454d6d2126a26d2765392b99a321747d14b052a534c0aa3351bc6dad54117e9fa5677ccd3aaf))
(br 147
(br 87
(k 8 15 0x1de50e2e6d1b64f93d77a3f5d0821b6a72d6b232cdb34c3441e7a23ca734961acc841ac45c353626ccb5153e484773bd1e711e63cc799a4c9558512425951890a1a64a2c799dcdb10d64bbd3628d0e434839e7211dcef479070ef4d8a4778da86c6490a6a1e8dac94f9f44546b22a77518809ad43434c510d8093e46d92799f43898a7f1ed363cc773bd1e36cf34b9e46d93e4cdde9d2663794347d4e2664f22e37d5ca7349690c5112c2b4c64291766da320fcb7349b414b0477a9a9aa74fa57445d3c6da9c9acceb23bd3536e8a95)
(k 8 16 0x28c44a5c4792e53bcc4aaec8894f5848986ce42549786a868fd1c29ccb8ca7a83a3e9f30243495b689534877225193e93516e95a284a9f54129c821471151d35324aca8e9a8b328e2246d93b72b82254645d74859c74f45c3bd0422546a73689ba3f531d6b316686a8c86b8ebe3cceb25c484faa3628a72d54183a1c5aa82ae8ef2d48ca2caa1e68b3484aa2e8a202e73dcf338cef3e8955395d11381071aea1a4adb44594e6911653d14388ef1dc95349127d2b8950ee7d29c82232b350cb0ab30d232a1855514694584fc445bb9c773e94f8b3687d2336722eb328e6493f0d1e64fd0db60b729d164bbaca36284f976772ce62a1acb838eb38c77a0f3b13e4ab2e669b))
(br 87
(br 162
(k 8 14 0x4e4410f2649f422e56779a74fe2e711b6c092b5d879322a0da62a2570f455179c964063a91a4c93e9171a779404f21172b0d64f8ef173bce24cca71df3f1172b36c628d6a1a3f173684e4bb45cacdb0cb4f94e47c5cb385087a2cdb9590f46d1f7794f4f43e8d662cad1f1b7438bdc48da025a4c1273a909f87c06568f82a96423c592a8a46a50195a3e7d3c843d3f2b23ea7a7aef38d74bca022c89f1965f8c5690bf2caf2809e447ef2809a43baa6c93e87d36cef4cc67c5d3a266ef0fa9f45ce3350a1a3f79104ba38822d764f4e60509ac5d7643d174646d274fb690e6310a78793d8bce4b24e48fc041cc974e62e99a7439a726d348a0a74490c5513045295)
(br 157
(k 8 15 0x11f46c43db68d9cc2aa8e8daed3913f1525626c67a5477868c94453e21f371264dcadb62224f4e5df5d23646d2e1b690d5d2b5da7232cf33ad1b8a8779ec9ba0f574ac95a0f15b5826e6eada9e9ec8c9ec3d1b1ee87caeba8b1211c4aa4344fe1b651b71518280a2a8dd74fb4120e9087d9583ec34ee5649b16e49a227d4f8cb25686acea19f5b6b50cb7ba1e5fd111c6a380a325fd5333d3f4d60e2737f54ddf33034a2c7786a427787ba2c8f6d8773bcdb3e8eb32c90a6acf3052aa7)
(br 117
(k 7 13 0x1ec348f6629966b065c55164b8ef43a9cac88b34a0c909de6da3c37a2e5a8970aa34c55167116aa7a665667211e551a499d662a45d2e7912e9d1b626b2b223477791f4f9374ad0d47c446569ba1a8f93eba1b67787520d172b146f31969f8a80f92ba991f88a7d7616195a2cef27e727d2668b94e2ba59c08a722c5d9b49d3493329eb20a4a9a224f2d2a9a22bb4e4fa95)
(k 8 14 0x52491464796436cef2c8529d052792564fe66117a75cd3f8b9c4a18db0b2ef5391f3b8db1651e3147723cf236c49b1447d3ecb1b68f3888f4e9543b8f6434a34190e1dd2e23f174e8db3bce2545390a69991f538db2ce052a4112e4991e21c1cd1586a6c4cd1729db63ba3c8691e8fa5cea25c86a3e47ea436c77478a48b9dec53c82869bc5d1edb3bd3a43480b151f1672c8cf86a8662a3e6d0de9d4a9a43dd176d996536365346dcd46da1a4a8dbb78a4648f23f1b71b398869c5012236114667ea464e048b87786a228f92f8d93c86a568f9ceba12ba68599a954a6a6b4710f9ba3e24c9b95d74959b71b5d887bcc87b2caea8ebb9c8e733c67aec33e464ae8e49bcccb46e2a7d20e8f8e39195356d4348e1a9f8e334c83a1e8fdcc975766a1a70f2baa3c8db641d372ba8ac8ca9ccddf59))))
(br 117
(br 162
(k 7 14 0x9f60465c548ba56bb22f3917647d924ace747f529c9b44ad1fd48e216e6d9934fc8af2274719edc417c8b545ce8fa766589fdccb5a9f8951cb239c4fd4f3b47cda5ccef51c638511746e568fd748fa866159195cd425e3685895b9c2fc7c4593acb8b8f312f2b2ee3295)
(br 172
(k 5 8 0x9f2ed3951c83915a7aba8b1154672a88907a9ccc83a3e304974a8a3adccb44a9c4de1ab5)
(br 62
(k 7 14 0x1fc9f14e519664a93e7516a4e97c8696641d3e4aadc8a92b3992baea728b1de27c4faee0e16a5f13eb722dce1de59c5459c6c5b9770db290d465373bd07aba4c2ec9f839de3bcb622cb325483a7dce29cbb34cec2de9e9f91e434fe4ad6641c7f4f83fa2c9d4ab2c4855f4fc9f95a3227d1914e4fcae2e2dc9f978518a3d3d3a45516b777c443bca75992a544f728c9d2d53f1f)
(k 8 17 0x5191e4f9643149264de4bc8a42c863190c5174925a89347d1136a241252e4f9c4196751b69e998978b9154e56a79059cc91f3bee20a4591c70a9d28e9da3e658e24e8f2bcac225d4b2ee5a2c321176908e23c93a59a6862d3d4129e53d4465aae88d862a4f44593e479648fa227123e89ae9510e3110e23c86371139b8911c296426cde1de971cd164462e539b429c9f23cb23892b3bd1f44d76da550a3739de39d2e22273a5c9d8b8973be66224955390d21b5da08971b677a246d96630547779c49d0c26a471ae89d2c8bb25d1295c0904b19655855da7a76584da11f1525d5d459de266bb1969d4a8892746d071224fe47a2cef073459764b93a95c0888a7a891e49d21a6d272ef0898693d628f347a2c4b9764ea575269))))
(k 6 12 0x776d96ef7274aea82bb1666da8c5b99e779ee8388aa36f741ed648d1b42cf73beba1546d992449f545a0a2c53dee8385b24ddf330f73bda651a9c11ef741d164fc83cbdb61f53eb5)))))))
(br 68
(br 132
(br 74
(k 8 16 0x28ca2aba47e2e576565761abb06929487b39178f9ae86adc39eba39c8d9a71fa68aec7d57a2b1ca18d64ac5bc1dae31c9d926bb868559849d0c55b657a91d4e22ecc721ab780d84575455d8a56d91f35d8e2ee1a18a5db6cc719611461275765fe34753884eaec86d74a68f56d6dac2abb390f27528d449d9962dd2e32da632c7739d8e2fc978d74358e6992eab1cea329cb39aeb730853b1cbf2dcda0ba28a6c73428610e4514ed0454d6763a2e0eb510ea2cda435ae64bce6561d6c745c28daf2baea5b110bb4f94624c7310dd4b1aeb1c88daec972d224d1fb6e0445d764b849c37532d444ba27c86a8d1a0e6a322e95a9ceac1)
(br 134
(k 7 11 0x26ca30ee6d9564dd4424d163bc046d91e4d8db1b7594b9c45945d5d8e21c46397e610c3650c2389768238cdb8083be3459576611c6a2a52a212e4d94641a0b1424e875585da4d3b4d8eb518c513b55ec2d495418455499659d9f48dd68ab9dc43f1aa097325ecb3b0c25cd475d8874ba4c9790ea59472d2e82775d5965641aac9b11f595265767696a8c82c1)
(k 8 13 0x1012029d2a2c52569fb0452901b0aa260d3452aa24ad1f13f3b60d148ba5636d1b4393e11b45cc94d18f456654a18f655a863a96220a2274836513a62ad345536825912b51956a08d720c9f388611c5011d66788231cbf308e3654b45bac238a03856653a5bd276044acd7654b41d4e693e648fadaa289f13e938094b5175385609b495a6ea8a22b0ab231c88adcf2294389074dc834118e31c9f294e228d458a27c9fa770127707146d4a963893f52d7e45cac9589b8385392e778b89ba8c1d1158e410eb53d3741d8e6dd65835d)))
(br 96
(k 8 14 0xb713b22d338794928299cedeea30ea4e946b513a4ec99a82ef14ec722c9551c6c3bd0d3e9154593e5a86d27c9522d4ef30975a82eb1c9522d4f0b14912b354ac4592b174e91b435414cd4622d4ebb10b4591543c771df111b71b519175d84592aa327ca7798b5444539a4a096ae7146799c67743c9c839066da1a1358fc5d0d468c94793d4592a0956ba8e52e56b72ac8b92abb4e81de1a779f486ad4aea4e8b518c721a7710d3ba1c77a8ca4a6b3d286aca8a955391724e9e92a4450ea722d3eeb0b7a591b42e2226b1b42cbb968bb4991112b5a523889275d12679992959cc968c927e234b2edd61773752c2ecd32d0951ec8d6b9764f8db64c464e1de7d1aea192728c9586a9c3bd6e4fa2c6dad6769b)
(br 128
(k 8 15 0x29ca31569713e25d6e26abb31d4e1166d55bd431e4e871469b1072ca6aa4a1a1845268a9da15b64f86b05fa78fe8793edb22e9aa1af7458a722d4f1ee858f22a885d7cdbc29650d29e8b94e29caa3ccd415732c08f349638b731c55a2c8dd053351a948fa7627cc7938db31c9f6b89f21c2794e95a3e9da94f50b729cbb6b883a1687d143ce8b5752846addeb992c84393ebb2fc6baac5f97745369855844593e1f58e5150b1af1b6de04c2ab2294d73d6da42e7b990db4cd175b9e6922952726cd71b6bb2fc378b72fd176b1ea2fe4e1edaf170ab6d93f3322e42d116d8d74f8d749d8ea79aa749394347c870ce7b9168da949b13329e6a8691b8bb5d7629c8db5d271b6838f2a5638184d36747c8f8f2a526c47cc24ea1c5193ad75ba5463826d170d9d90d10b869dc50e168db1daeb5)
(k 8 12 0x2ac1ea4db6d4ec71d6970f545a8c6d88bd8d2d75aec9aa740aa3eaacb76b8a30faab7593b615352770d5287d2949d9ae75e041f56e791b66ba7675da622294e3612926b436e1488d245b97735a786d14a6bb5b354454e3ac9f0daa4a6adb3be6628c88b1c4dcec3e84aacbaebb512c222ea59e82ee76a58686da743d6ca6d0db3bcc7c0d243e8e722a772a8db5d14a28cc76bc348226e95a7b5d13652c34e341))))
(br 100
(br 78
(br 60
(k 6 12 0x1cc8525d2b4dca327621ebf2be5649e0e9ba9457890a22af2de2e77048e0e2de567d20c9b6194746c83b0e9e2bcb78bb1c8883ebac8da6d6e2372154461c454aef1091f6421f62230e029f)
(br 44
(k 7 15 0x36cc715eccb0b69062c0d241447d39a4e4296d60485b88db31cc8caf0aa4d14c1ada538c395a934d0af8b94e24d873d1b64588d1f53f350a59e93d644c0f5479b3252f0653a5785a6855564a52b2b4ae27d9a9495662b2109f22dd62ca9acad3d4ddb649d3b12757b6ceb77c441b765634823232b4f5010c46d93d0cc678b906e211b52cf64207d639b6414069341)
(k 8 14 0x3b9d43b9b45598e45cee2adde7d20229a751f42370a290752169b019091952c93a964f2ed410ee8c96520c44b4a820db57e168b01484da5e43b9066d08260a222d79d6659151579536027d9a9247589a405612086b27a2089ac745c52bbc1ddae75829528c6e21dd1147c292da4110110526b2a5b090db3beca7d2caa88b6ceec280e143e875c7d196396128b016d91f8bdc4da2952d29e47dd62af0147e1247e4f4d456421d6831dc6b95480d14498b76b8b72edd64064e7d3229e9815357180af22089e9dc522ae7747c61a6693444faa59a98421475418754d8a54789b26b2b41c9acdcfa22e84a3c368ea42a0c36a929aa427d6389da4f1141d0f1d6a2a4f171064dd3c52ccdde20c479068506d4d6028890120335909f53e212752423a8d44d8a4369119a935909f51651)))
(br 70
(br 56
(k 6 9 0x4346b87975a129326a8691e3bcf71e526af26a86a6c778ee0733c90a933dd0b63a943dd26304d625eeb0fb073dd769f)
(br 60
(k 7 10 0x8b3a90d498feaf0723da56a31263dd2e45420a5c8b758164d621136416388b425472113e5195e1fd4a3acfa57613110975994a31c8b519843b9364ccc322eb20eb49acc49abc49a6cfa0fa20d268ac1)
(k 8 15 0x4250d31c2d8fe3683f8e67d63a1a931ce7998e778ee970ee359269b0d697a42109909214ce6a49d0986acd2e4cc759af0931d0d22d462130d22c972ec8b9de7b89383b1d4e0fa20a0ec73bc0a4fa32a2d4a610828099d4f45370a2967a216b348caea9b854f453a90778ee41a6e443b9164fc064213652905913043035d5967665d044b9364fc04296cb1186832882af31c2fca60d441538413ba5c29c529f3690122280a1cd4b220faaf30c9b80c866a49085528f74f88b4349f5189f28d2f21c4593e492ba27e4e5d9b445a155e3acb8a9ab48651dc2a8da41c092724e4f924fa39d073acefacabc1d73741d2b4050daea9b092969388b308af31c8b248479850142a9642202406ba42a4e8aabc4349f7b9e6bb14a538a72083fe551590b1c4593e869d679a8e822ecc72423ae5e9eabc739ae75a8e2259)))
(br 66
(k 8 14 0x95a36e7116f30faa2bbc498e721290a2e95c1d3e14536bb0e23ca5c24c9b108a2a08972ace2eb1092c8f2a3266a7861146c288a024068a4067a2fc6b3dc51184128fa790c20e8c72ece231b89072daabc7c5d9ef2b11f3bd372772b38d449e8a23093d0ed84236149867b411df11ae95720f2b18e933dc2bca384a664588b8f795aeca331ee217c848fa2b8d76722f33011267ba0245cef41cf7b8abb411df112c8536c2809f483a9ac88939ea0259908189df11242a89213f944499e692a5)
(k 8 12 0x1214444108b1888720a2221c8b289542ec7f1450e445164908f21d463acbb4598421d8e45a222084fabc90b1c90a2ca218ea090475c44921ee9310f4987f43b1c1acf74858e75a2c7bb02888ef6e511908ef22c779aa5cc27d10e11fac84b5d10f35a895d4368210eaf31c3dee241d370ee88cac8bc7eba4261a45e6a972a86dafc87135a8a1e9d8db4790ec727ab8aba31cbb868bf23c779aa5cc2710734e5265746f45d09439510713ec3c3ecec9f21c3f91735a6d8e49c3eb1ceb458a5a723164e8b4244fccd463dc498fec30f7404d6af3152e79))))
(br 78
(br 132
(k 7 10 0x959f4610c3712de4464ec0834b0b6f0d2c2d2e8a27c4fc7c586de12761a5caeca5c65a6d1769ba3e29c9355cc2c7e9b21157499ce8fa2239c73d5d3b2e31fa293747e5a29d5724d374c4a9a428bc7e9a95)
(br 77
(k 6 11 0xee889f43b9b48d03b9243b8a4fa3691a4109296a225125a499c49187badca7809274548b9cc9b87b96a763bad4a76b9e645d4b1cc9da229726e91a431595895a2d7669)
(k 8 16 0x8f9f48d26a0f67d4c4093692a6107d45cf6469044693e710bb106921bcdb1910620e9e5a93e16a4fb9e764acf32ee3e1768322eb33ccee52c97969244cc55b68c292ba90868a0df3329cb5ac8954d66239116498771e68b5a94e1bd3345c99aca1c4e68b5d9a412b0725e908d33be971f20e8ccb44addf11248a72543e87d9aa461ecb623c9b1f2db2d148519b5214d44c63e41d2688a547253c6bcad1f1b645c1cef29c9ea0e45d0709783a2d7653a3cd2c3072148290e4a2388d212ad73cc1b535255ae7989541dbc4f4924f4d3813094947d0b46495c44b8b0a5152a9a984959ce9623c8341d11097e7d473bc5c97a3e9512646acc9f5dbac6d9769d8b523333505ce52535968b58f93b46cf33b8b71ec8d12abb3cc9f23f47758a711e53d252d29e8cc444ac7d861de34c7d1111ee721eb1946799dd0f27)))
(br 74
(br 60
(k 7 10 0x1d693cccc3053998a32ccaf6186b8a73304f1cd2625d2757b0c335909e47eae4ecabc9f5241c879e735acada3ac75a34308e6932768fb0f7230d0d30b4d23ea6a6b595b6921276d566227d093618a7a46935989b35d6e30d174f8f75bc499cc9725aa4c9d5f45)
(br 28
(k 8 17 0x444a724f333ac969a988b0c808e24dec24def23dcdb2d67320ec3256d7ce8715e7725a5a16644993e599c41455eab9079d9cf6118a2233eb5d856915e1c5260e2af9dd761a4dd410e369969110b338d04b9aae73a5a4acc19ef8dced86da0e2d4a03b901ea4e3989eaf388c52da6c241bc50d1f57966c3388579af9d444822bac2de431cdb579667110613592825b46f9993d4ac415392b5b54d066b5875b6a9a738486dc245b6225b535ce90427c8d24e123ccde71578b712b5193e25675b689fa6c244f8f624cc220a9c446f2b68afa6ccdd64d41d421b6a7a9a9415b535dc8ccb0a6a9e999b6dac9a99d086db5161cc42f2b7309072ae9da5aeb126c32569ea0ed70822e91738abf5220e9eb5c5663e9db0c3697928abe021746d2344345)
(br 20
(k 8 14 0x93a9c771ec5db0cb0871586ba0c69a45d0b41c578afc6c34126934dd48bb062a49749388475841a4b3a1044918622870716ba4e759ec4ad761dc42c3b69f4aba82b48a320e39e6e8faec38ac32b0f64388a46b5c47ce228a7eba2dd7355ce747d11b685b90747d0ebb2c2b4c3c36ce26294e9f96851ef31fa6c2415e87538870857618687054da0853d117352e91a176859ee87234fa28cb318639c6bc450ea73089f2bce20d7438453da9c1097108491a228daea7abb3148331372a4843924fa21cc221c6d1f48d15e710ba3e8da39cf64690446987520333d5e5312ba4f6dea58c48fa7b2d0bb20d26e215e4f9864692453984469044345)
(br 132
(br 36
(k 7 12 0x47d1139c5ba6c8f9318893773acc2e9865b498d352d3a89da57014c498d350d5151a1c74743d2b4046dbdd0eaf1111b4f656511438770ee7b262872e88fde4a6c0495cc4eaa723e9b89dd748f8634d5160211a4b1d661c8c95b6ce23ace743e629f)
(k 8 14 0x5b42ec97c28634510f2d12654d274390d53545469f42f931c0ada0c69a969d46190e21cb62cc87235ce65025ea625a4e7525a5d2ba8d578919d48d5985307d27234379753e7102369e91a4d660b730cb73b39c9351893126969d45d539844f94547e769684f1ee1ed7480c9d5e21c8d2cc3a91aa327dce5110d27688a3f2b5183ba4c872567510e5d5387509443915660bb499b691acc228baaf07f25c8a2ea7ce228caf27d455344f9c428d573b8bb2af275795d5b5ce27e5b61288a39aec745c5394625d5e88cac87a576d0a32bebab6c3436d17437020dcc2dbcd318d344b8c232ac2d2c62665895673b452da86cb48209))
(br 140
(k 7 10 0x1951843091729c6120d14578b715988a1c759eeda5269a3bd1736c10ee4311b749a29f413e2125675539a523fd50c69a29e7a2bc61c7e8b311365158628ac3968c38f8eb7393111a7d1b13a8ca5250d5b4fa410fa51176809c55e1d6619f4611c52619)
(k 8 15 0xf7758dd07535490a7330eb3a9353bd0e27aeb3da9ca494754549b3a96c30ef438f69992f61db4438eb3d8eb3a8a620f5d6558610e3aa9c468ea1f95ec30cd645055e3b87e2889b2bceb2e8710db4455f01159d2d2461b52acde46ba4e7592361db480a934d3a873acc738b6a70eb4ed764449e1ef4f1ef3b4b90193abd0e1ce49d3b718ef619e675abc38cbfab94f30c9ea0a56b31d6799ee445c69b46875a9c61acc9b3d9f48f8821f69247c4111a234fb49109074acbc8e33d5275230c21cfaaf80d142929da9cee738c321cb75787babc3dd4e77869332dca74ee1635cc312e93abe1e15ea716ba7b0e3e2ccaf26c77a9c9f08727c424cceb6d29252d67aecd453cf62331))))))
(br 70
(k 8 14 0x13b2eceb26645e8a9d9473cdd622d0128299d1cf393820c84871ad8622ca2dc495acaa29b495a9b212765793fb2a9b0d84aac4593330c710e261464278c235e2a790bb90c2566095bdd0786c2556931661755e5b85788459c066a25eb32ac97abc4bd5e84dc43b9170186845cec3cd5f2716647b0c7ba1aa6c26429728a47c4f663113087798e7d208ef31c6d0430d8c8ef31c7228a6d4844ed670d31c30a2e122fc22e5622e2a7d23cf2a3101057779eef320dc64ec77203113586f4444265e9d90945e22b315e42e228b15e3dcde47917979dd7631d1918e59c247949a6c45cf224b0230c61ccc8bac971052389b445e03351173c89349a293330c8b0de6191671988652c25110d5d873499c6129f)
(k 8 14 0x159124690e234dc44f5611c4d32109211649934d3490921c7728892755c53cec7ba96931274d2236934887cc44998443924712d2a8eb41229ce31fc8f2968b0d2931265d564620774352e4d8bf4592449849b6d170c395a8ec7048f36b61a69a496110750ec23892752e920bb7952493810bb311b624d666a6550915dbc9732ba9ad5ce74ec79a4ec252da16954d61559a49a426cd271909f4246b49cd4b49e422bbb94461a5752d2ba8aa4e96c3439aba4ee2a9395d1cd272ad26da1273f9269b348e323ca31862be7675a4cfa1c5715741864d0d5666d9150d47d04d248fc8438cd6b279))))))))))),
    (br 92
(br 90
(br 68
(k 7 15 0x9109b2f8929daec830a324e3e8a99e11f26ca721c93b1a441bc8724d2233ce428e3f2b31bbc54539ae8cf9a8d3a495d4d549818972acbb42ccf146a7868a725e2e7710f679ded11564986b67a2c47887538631af3b0ca875192e81)
(br 138
(k 7 14 0x151574a5d242574ba4a629ce4424cd321293591464b936498de1a6872ac22a5c9b248ef1c86334490a2cd28509b439561a7213e9c4538fe49a845f862a88ef4ae6240c8b27c7d9a8ef0cb3d10342ca287216bfa4832c0d0b90a442069f678acbbceb4993913e511a4fe7909f5d835a7d9e25c9f3f8ef33d265848fd643bd823cd271a3033d58427cef9ea6359109033acbb10e9729d2281)
(br 168
(k 6 9 0x51c91a36cf123ac8a79dc7c53d669194f9596342636e709d9571f4989ecd5232772b5dbac5da3e24ca7778cf9f8bb958a5cee6b0f1ae1af3d53e3e2ee6e2762edaf3d9085fb5e1a14ed739e570b)
(k 8 14 0x21a96d64ac88a68ce44f8923491f33d0b3c86f174791250a47d3350d244f8d221c920f735388229c50a1fc933c943790cc8c449424a1216925d450d556157468cb45089f48cd45094f4890b49bc8e41250a4d4e224d0b3c90b508d113e348921250a42cf250d24249423ccd49a10213e5d48cd51921624f2f214915591f51d0baf91f2ee2f491cd946b9ce091779cf1f4986921e711ae0f7034189724e1e851064388343d164991e1949dd5c7b4f9e4419264b84f6644ee07572067b4fa0458d3b53d43818494ee2627e1e91678d739cbf24c2cdae7f12ecf8593b344699dc69ac6459244588b429a44f921429c46990f17f3212e8728c0228c73a7c621af3b90a04409163ad3e915d8439561c892b31dc87bbc8b0ba3b9de24841328d2a513b318ee4593e9110b6990b6b9594c4a32cdde7391775a04699ce75a854f3d))))
(br 81
(br 157
(k 6 11 0x12ea38b35395e2dca7938972dcaf97bac8592f5b95e2ce1ed315e2ad4f26b33424d14fa6e2bc5ba9e68a669f29e5e93b8c8a916538c54548ab0ca7a2a8b4ce062568b2ce1e1f48b4ce26d7)
(br 67
(k 7 13 0x1b457a1e7925687a1485a5eb30af97a4f2122c1f48b87a5e9f23e15747939279791f49d2f30e8619c9f246268d87d22ca70fa4594eb714eaf14e49b0e56ef1de0fee33e89f147588fe49bbd1661c0c30d4795a6e2dcaf9788b87b4c95a3624c892ee062ee26d71318da16236a737836ac4893e92127e12e7)
(br 85
(k 6 12 0xd7127b1a432b43503226988af4fc5e4ace3b1a429f1d60e451718e344b4462a161f4fec30e74fccc1c67d2253f091134ae8e5ba7e9b8936b90b38e4e8b)
(k 8 16 0x7b48485c34498f6ef22a718b72429ba4e568d8c538cf685873a168124c779ed4e1634f224e352ca3a1f1b2862c64259caeba7d1de3be9e38cefae9bc2dc3ca7dc64ac6743c9f77b442047b1bc5ba4c8aa7dde27dc669a2c688e34f9170908aa7a8f98b2b77a162a6d72bcbf4be06216a71f509207337391f23e12b99a7e0647e26d711fae8de47da23145b927154592b46d4eef0ce48a72d31333e94e84b9ebe4fce744d1b29c4f8d1498e753c7d0b23ebb14f958ef4fd2f81a2685b16e263206859ce27c1b4914f848a7e5ee311f35d0f409223eaec73c2c27d22555494c4fac5b889f10244b4495976529022256e314893d9f444d3e2ddd6699de6f0e34fc2438e2a85a2ebe51))))
(br 96
(br 68
(k 5 9 0x2fe7a45d3b9786d43a9c2128992e5622c6d48906ab26c45cb72add621dce44dae9f)
(br 80
(k 6 11 0x3fc849e35a26349173c9543b93d488f25d1c63f9261ac7f24e4286a3497a964849a25ea5cd49ac862a7d)
(k 8 15 0x9726c9f032a9c9b3193d4547f2ecc58bc844989f13266228ca27c9b369ac1449ec5d3e18d260fc999868498d174b9743786bd3d168b8a71967a13e658aa1caca629a89f4344fcd481a883f8f69f2e9651024f98637d44da0d7494c4539364f9b44f9958a1869f0bf53c5c4089329d3e5d08ba9d865593e659e9171c61ad866b9962a9129e4dd55466b2556621746b1de87a488f24c2e902484d297268a4ab321242a59acbf0d723949566caa7a1e2a21c911444ec6321d4e21d2e81a89f46b893a2e9f759651353d43d517386720c9125c9b7189b858912bc87a5c45c878fa2a9f3f9092ac3453322e7aa888b8acec4cd09739ae6349a3426dc638d0b13f153f8a893322e7a8acec688fa8704a1567a8a98d2679)))
(br 87
(br 158
(k 8 14 0x2cc6793647c5c25d666f0f6438ee21ddea70d68986f2e2aea92909a447964228b0a7778b721dc640d0f67b44249512e8cf1173b1164853f172a84ed2643b446f19e8b429c44d8879ae8b4991747889a2c6f22681c5d3e23c1cdc69da4c49a9e6f4cc23d6267c5cba22c418de4592e4db8c4592e4db3d0a0e28b329e41c66b8a69f9983790a329dc17562ef1de6ba7e2e5392b44d1719e8bc8c90cb490a929acdc81c3c510a213d03248e26545a44458714f8a72e88b42a8438d6640c9f998c9a1e9daee2e24cbb26e87b8d1622e9d92142acc8ba76ef22d4e8d)
(br 138
(k 6 13 0x344bf0b3759c64e5df4f52427d0f718afa47212c4a7d64bf77d0c9aa72a88a7e45614d5392c351526be5461e91cac938b335ce333e9e14f5152677371661ad3e4e4915893943cef4397f31)
(br 168
(k 7 12 0x4f484bf256718444ae76acac4778b17592b40cb3246ef565c64343165e90accdf4f26e3e8da40e1a485595992124687a06679af2f4fccc3ae428693b77a9c11946e76ef588ef1c667c0d0e1626b99f03909235fa2c90891c852f4f91709)
(br 88
(k 8 14 0x1164ad1347d3127298964938c95e6baac95d9cc842635f43ebb354881ec933507b4fc84e22668f98c40d16cf11699cec9696d9c869d866b173c9541174fc84e2276931bd3313e4b91f173c89f4897445d2e45d3612495c851610e3bc5c67a429a9032ca2d2238cd30de9f2769b22e19f0345a44f26d26eae8911e6aa13eef39eb28c82c9423acf24352229c9136db4244a736d94779c64adce47d434ae4653e1f5d0d647dde47ccf1cea7b8ebb559c895a1f5d1de86e041b469286baaace495a1a919889ba2c8f13f4f94e6d2764f942479e43193347e2e55a7667a466a7d)
(k 7 12 0x40c24922849744f92642942849226b1992466a96c4c77afc4f8aa3691a508ef084712850a22e9f40d232103224a128c8494269221245a4cf214f5d46445a13494694245c7589f71a062eca78bcbc2466b131cd94ac9039788b8988494e45d564227d130e2872b2a492b38eab213e8499ac7193c8713f2f2b2aa90d5567298c4d2244c22d0a38c8542c5)))))
(br 105
(k 8 16 0x9b40d0d16e87a045da2a12f2b21a59b3c75a26b72fc5894259c3cfb5d0599c88525c67166568789e9132f25e9e9acbf272b114b97a3622656874892b13d3992e4f672910bb3691f48a06422570b8684ba344091a6d13b9790f43a1566a722644d22959131132b33e8e14f2b244cf2fe7e29e6e24caea94a110e9da9e1e8b10d409162273943d673315122e424bd3743d670928e81a1e13648b3cbf25655942b7898b1256b71223f912970b1a5a424867aa77590f84858c7d331614e563474542aca56792e5b88948d4ea4cf67717)
(br 93
(k 8 15 0x98aa30d167491673512eaba4f2122e2ce6b0f2861f48ba78a19674f9e85f90f4f8c97d4ee2644d1743d87030aa53d33a88558c6439f46f3392184897ae222d094b52f43a7e1e26684a7c4fa2d7e53b8c5892f599514b6424f8aca242a89733d3cfa204b32e26795696a7e664ac77204a8a5ab32469f538bea1f2725b4f8b8b314926aa32184b9c49cc651ee251d275589751d279d8b898d331f5097389b139525154cd47b192f84a5a9f21296a5c4fcee2e4ec8fa4e8bc844ee3e8bcf54eeb256449173b83790d47c4d161f51722e772428111790a268b52921031a5c8390a048b5384091b3d08d2067a97a9c1750243a5c2128742a4d66d7)
(k 7 13 0x4fb5cb32dc848a79bc7393f3342566619095b98c29c9390962ab15677927539275b846d2d90a9daf3b12d46c6d2dcab5891220d4f17059d7d3b2ad624ad4e46d2b8a818d3b8a9e5ae16e53d7cab1633b9383fcf436a6659956b106b9ea9e2e8b23e1f48b8a884a7d2e1bc39d627d1631742413cae6b8b193a2e8b5584fc7d176184f52349d3e45aac4564235d1f9e91f58cec90962187219ec5d4e91)))))))
(br 68
(br 132
(k 8 17 0x5dc9d3305fd0cd193b8c09f256669daeccb34e2e0ab4fbace36893b4fd8f1f0bb6389345dae22ebb738bb71cdc6993310f0b6d85396a12f5d92e9522d570b16b176b9474cca3aedd626e8fadc55afdc72b095dd5555a88db6ce7176eb38e9238c95a96ba4cce728e5d666d7256e34ad045296a2e6a52c8ab18e55a74da36c6db9ce33ae921d6b568851ccf63a96ba256e3226d73ac35e3e47dc755055bae3e2fdc75d4ace45f887a049d30aa1a92c56d88f9d687cad3e20495d244091fa4a741772f40a92a53158e2ecb732c43d76d71ae5bbad3f10f95b6c879d68d8ab5d55d97a462ea755563ec74ad442ad3a608c12569d6888bcdd1314725dc651dae75cad2a4fd1744d43282b0cad032d)
(br 122
(k 8 14 0xa5216c91174ee6a40a8422f494d53a2752a68992204102555194145d3b3550adc45e929a94a35c45d0d1f4a85356c22d1ba1a3e956893d42cb1aa2eb14e4fb6d9222cdb12a4fcd4a09793266a52d3d36e931748aec525354e8b74a88b275a228c8b0aa8daa228d166d29236a159222c95324cb4886396f3550aac9d8ea4388b22e9d1c69722e9b5b8754ec68a2f2f0a4a04ba4ed473d1ae24e3e9509375a16719a6875393e26a9527c759af175d8a0b4445ef2b48a8de5692e93a22cfb355083be7ad1099d7682576a26d24e8bd24638e78b9161945d4fcd556c114e4f9561de8ba4e39bad1615653996eb4885bbad2e25687bbc2035da0aa29e979257699a954459e49aa454636ca796e8fa1f2b15da08aede67b171066482498248c5ef24ad7955543b4cd576b1)
(br 107
(br 80
(k 7 12 0x489d4ca922552942acb7306da304b54892f5282e834b04fa42db43e87d175225a90ba92941349175c48a5bca7229c7521453916550aa154d3a9244a5a48b7ae9645a8c144ca36a4fa1547d2d4ab488c752cd42dcc5a883ed456a2d49281)
(k 8 17 0x4642ae0426e0686d64409167d11621c8b9dc8122d7610e5d97f0327d4657c8745cab63a94ac8c7348c728c7952a54116ab27a1ce5ea76393308da26bf226b72acaa8b29d46156a74bb241691f5a9031b75f1d53b9993b565161ec99b9c95adc934bc8a8eb1ec7f5f08b57e92409d49aa5e45656871376d91686cecfa4a8278ee4551f409f440ccc20c8b85ad52e21d3b22ebb12a256812550eeb12b0b538934bc53c2c8192b4b616871de85cec5b8eb538955dc5d362268b94e554fb0422d33196ab116bf51826e2e11727aad1622e7553a548b946ac91729d2a1bd173b895cf51345a95760ea3d9f48b26c7791645c874aa9c379168b94e9f6084d889aac8326c9eef0de4d92e21a7521d4e10ba4a1a9710e41a9c9edb17e4792e772928694e5291355a2d6a91))
(br 137
(br 103
(k 6 10 0x41a8c951363ea7420546498a32ece342d4a4ac044d90b0fa43c0d765048f5a87d2733334c16d33344da3bd6b410fa7b51ac43b8da1b4778b8a50faa3274b57784e9f53e1852a91)
(k 8 14 0xa312f47d46d1254cb21a4592aeb24e25e8f255762ad162856a4d53adb26e979b6102a1274a58b91745b4c4893a272b58f8915898a498b14d89334c2452b43aad4613b1b2729595d4e53fa3a8c8b5bbbc55845aad7626d6a07d2aa37354e8db42d961bd331564e962489f48b7187722da638cc50fa86a8662d1ddebf182648274a128d0e399362db691908780d052d28296db45052d438e7812a89516a9b182a79165aa749aa72a134843a744e92b01116c1ac859e0701202a152b1c4389eadb1722c2ee2e2ed169b17634d038ba1caa0d338ca7331bc40e2e9da2d4a34c405a645d16bb18aa326a9d3e84e576d30de3e916bf27a71bbc778d33be7a9ac7d229f))
(br 117
(br 72
(k 6 9 0x2ec4bd772b12b1f14726ca36088f24c9b5abbc959de2ee2e9722e558bb3e9169f11739c9e39a4e36c7722d6a45cb56584fc7c4ac5d76a7)
(k 8 15 0x12f21cca9547d23f5911f5d9569d25496919188a3caed23bea2352691167d564a59c84b656a1a33691de8fd442c8a5aea6a22d3f4b5a3392a92d0c46596f512a2969464b917393686d174b6a724121a2dddf5909f358b28f9545d916a52484f8b2551df592a2aaa724f9f43bd6ea53cac40d36f30861ae91731e9681873a0eaa45c8728652d278f9d447d4e639ce83a3829cea438a3da549afa776d13638d335b9ce28c3aa1d4e7d9584da56b72568ba9d763448b85d21d4e554fb04615498c897d1d5128eb12871516f339589d1045b962559a4a59e94b4f4c12c44faae3ec913a42859324752929d1682c90286adcab304968a8cad0d2a31fc4859bc993952a897b05554b53d0b586ce4968c19ee54d223f490ea4fc342dcce3a93e813e93925e04d250d1642aa054aa1))
(br 147
(br 82
(k 6 11 0xc92842fe0685a5633a1e48ad42a8ce8d916648551256227c4aa2d22bb19248827e0248afd2f9a9029d08f31cbf39ce3a0a66648b51e56222d22a3)
(br 72
(k 7 12 0x2966d87340ca3d48ef47f03354b495a6a4ad04a085dd854123f819ab243e9165397e558db4b48b5d9354356a4d45d956954ece422d7e2fd3a38c4fb6d824cd0b40ce325686b6d762fc99b6d6a29c55a74779b6c122e459c66599e45ca76daeeda27453a2e2554b36d16bb26636d2f81ad7a3491554dd43819436d8b5868e318b0336ddf59)
(k 8 15 0x4b54146453b253922e36d4e0c99689d9ca92d145c36d3a608c1aea9341176a716db49ca92a089d8b8bb5395d1c624982d10e36b50db4cb72a575615a4c95052d16a4d53b39c09545597645cde305a2304bb538bb5a9a436c4faad3a5a84fc0c5594e58b8d7660486a5769554576d3412db4946438cceb1a7e4ece5467d1034e92a28ca70db9c8f29d255a2206a32ed6242c5dc0caab6d83590b4b465a8c8c1a489d9c8c14e486a3264a73812095d2d32d2d2609756c47930692435b11e65a276736d26a9689d4b673812a98113a315762ed6b6916b390bb5b692aaa5ac13486db1264b455d1465d9820dbb1a37696c4c1d4d255519213b69d496932703351c7393e863c0d0b12a2d562e73beb29b)))
(k 6 10 0x27c5a94edb047a2db671adc176d12d60685b1c85b3c5a947868e333cfa47942ef19e6384bd4248b4ccf87886b3cc785858b4cab7793329dc6a5)))))))
(br 80
(br 156
(br 152
(k 7 9 0x1335b461d54308d21cd741e8aa44d3a2145d1f492d127e2155e9693a28eef3ac923ac24b1c9d34a54968d14cedaaec3422a4eb2d5e274a7345335b8e34cc639a73d2da9ec549d5987594a6315e7514e45a1caeced624f5152aa9ea758659)
(br 82
(k 6 10 0x13d629630318a58a7ae339c4993d538e72bc9758bac9e9623c8d2b50b234a3e1172ae7aeb43d4e62b1c4bc4f9671f7590f7a88fac67613eb131626d3)
(br 122
(k 6 9 0x2ac2ca6a4ac044594f0c3415b855abc9761b8c34c975b96655a4c3bd5e2ad8e124791656621d3b5049aa7b4f5ba7431cea3195631e7630cc72499231cd2a7)
(br 182
(k 8 14 0x1a4489d420a146598e2149d61927154752156f490f216e41428b8984ea1625bb4c819de9b8ee2c53795a7aaf116778c381a8caa44d2727693d249d93389dc53a59075a9cc218e612e8c310491428af5045b8af37ccc8098a58c5ca7184ea1a651c05512c4fb0d0ba1e4ea4ed1349d3a0f29d13a3c9d45a1d53d0f2b129d1521e8b162970c23ca8c165863a8c29d2a8491e42dd63474cc3c893153eb444e89d2c8851645d2490f084753c8a72069d146c50ea5194e55b2d221de81a7440d3a4913a793e8c51247910361a4e89a749eb1cd295)
(k 8 14 0xa8c3451963855945892a9090f47da355113698619e54623f914053b3513b44d96434cb55917126699de71c7cd743d861af3d4344e94695115bcaab2162a443f830ccf6314ed34b58e31d164b84f6f2950ea3d26a4d6d2a4a7a555793b49c8ba7645e9e93b0c9ea424066a2bd2b134e9854f55523f351558fa670d5a91722ca708f9ae87a1f0607b95a74a728e7625e4a9aea78b8954d50d55b0c57c4ec5d3b1d55e4ed8625556cb0aa9a64252d2144e6a86ad5221df3b0e35793b270e39da2ec32ca38eaaeb12ad70d1978eba5915276422752a490c63b921435164a9a4fba9)))))
(br 164
(br 152
(k 7 12 0x10127426a0242d3a27d1f35d2c42ce34e98b2f2024e98adb0e78098a4ea548f8e353d0b47d271ce75a174b438e34cd2b42d276d85a9d49d3165e1d69d4a9a431e16738a32bdc61d6531dd730eae3bc861d2c60922a38a877b0c51eeaaabacb4892af2453a59)
(br 82
(k 6 11 0x1247918d538fe7184a42ce33c9935125e5a8b48f32753d8f0112a90a5e639a6c518640ce32d481b1e9e24ce322e558a5c5cb234a9dd642d0314eeb38e773d)
(br 182
(k 8 12 0x11f4cc7389ea9e2e39e6642ce39792b4ce3eeb1b69ba6646d1797a3e4cd2f1831f758b8cbd1f25f1761d3cba95f9ea3e1571b45d1f9b84a9d4b9dc4ab45e6631453e36aba66a712e9397b5c6b9de35cef8d877c6d378b96f5754b0493258653d465e1af1799877a9c7d4cd178fcec77ae6a79922dcc33c8b730c872ad3b23e62a56ea40d0b0f2a3256ce42c4ecccc56d862a4480a17691e4b2a82d394155a76afb0696434ef38e5f27)
(k 8 14 0x4a5d234458f431caf34d0e4792e459546088aa037530e99e353d06f341753d2aa1d608b5abf3d5564203a9a8945d256d3b10c1b28558a8c12fa553ab448f9b64cd1fa589dc56424dd5f9ead4156028f9d62ca09435821b6392a2214e90a27675915a79153ba9c3bcce419274553580a746b9fc92594752668fa744e855dd58d594930129690c54d27d22e5593d47d152ad9224ed3a1c8f9df3b27693aac3593b17618551b6208aa750ea5d14e4e92447cea8a91f9e9a56a29e93ec449cb34162877a745d53a62a2a552143b9374f5b6779d49ea168a9743b91634d1a29cea4a80de693d1753525762274909d5154f56a6922a24eaf659014549d6194b4f56a629249ea2a6589d4f4a0c5586254856c541629675291))))
(br 60
(k 8 15 0x27a9f126d727a35eaa690d7aa89bd577a7d0756ba2632d5e5a91761a444ceba22f2faa94727cd79ebd44993d8fa16a5091aa8579866bada5513e8bbd461a44a59e855244a596964ae875d3d131866909f8998675db4f59e87d3d53daa8428ab6d96b4435d6e30d21244f51a4a5319018b95d54457cf469244ea952261a71352843d4bc1a1c6898f5f45deb352baaa8691f4a58595d0eaaa9a451cce4bd064f9f4f5718a5434b59869512a9b8b5a56771b0d73e9ea52c845290230ca54acbea238c86c2c859c65533286db471a965a49c859c6a51c6f59a92b4dd5d103515b62b69)
(br 180
(k 8 13 0x574aea1b41217514b4a8a5a5055116db42a2b142e4242e6a7d1479abd4639d6a511513a8adc44e96a812028ad745894715ee33a94743e2ad118e4b8af31c9242d3a9515e3a8c362c366209d95b8d0b0a1a979595a6f151a65392b44e161572b20c7571d5449d4e296162bd9d584ef8ad764234c2792e93a9c594b12750e3049d55a770b0af618af68b8c4ee6e52d2f2c663159a9272c435d6a25d4f0b15e5b98261b8c57d3ba7b165a69)
(k 8 14 0x63984c1244309228529442d54308e229c81cccea31d0a52d444890a404aa52d04664695b67a03399a082a9848596b44104d48c1bcb1221732f513a690eb30a967a3d4a53445293dc4d768213a69154a5969641dc7510b85a8858cad4f47eba2a299dd55db095d312676baaadc56129e53d57baac39925abe971aa8c722e7ba9349375049bd44858af8fd555d3e93726e45e7adb3bc4555e539dc8b14e9f488586a258d752d18f3d52c842c6baaa8c73be5a2673b20262d3e830d13a1466115e7115e155468d7a91f13ba8ac4a70c2a8b049da4e44f32dc9271df3bd4a74fa23ebc8c222c9f8a9547d1b6739de9d48853a168fb1d4b35)))))
(br 72
(br 132
(br 79
(k 7 11 0x13f1c6ab33d1722f652425a8bf2ad3b4ad448f9554ad3f36e268b8591b49587b1440a929094917653c858a1c6739b6bb4a9494c58275242b08eba4a622546d388a4a627d22e1c749486aa96a54a2324c51f4712a949204aaa5a95248969549ca62a4ab21d124b29d)
(k 8 14 0x2ad6516b5105dcc498d25215a91338c7723d827518446d4ec514e556422bc98a9cb24bc8d9cf27a4a745255b5d8a76294926ec51af4733c69c7cef172a22d4ea25aa733d3a13153ad449d4e9d6d83a982a729467a762e810c527662275ea8985a9d45552d5f99e9d226c5908859a6bf18ad795899a9ccf1849999e9d3162e8b24e7a82ee16a7274c598a2610ebb14a43b14314bb3054e2ed5e7517e35d7636d5e75d445552d57896a1d7e9d959511466131452576609d4bc8bb28cc21cebb3ad745f90b659ae7591f73d545fcb6422aca718435cab29c9b5d9d46db1496a762e95))
(br 100
(br 164
(k 7 15 0x40c5d53d6bcac2edd685cbc5393a62a2b271df1f22a9e9d64f4a72fcab4e8db40ceb5dc5c5dc81db48fa8dae39cef146d708b8bb0e9e2ca75454c52764e46d0b40cef9d91f30cab27abb75f443adce9790b6b89d3162e779274ec14653b6cab45e6685b5e6e13b5d9d451b161a3be3e73477d067ba908249d215d58a3ad0b3be7aa50a35388baec2ea9cea29cbb42e7af5)
(br 56
(k 5 7 0x40c36b151f26b1523e5594aeb22e11e1dae8ab27cda27c614553d9aa1abb)
(br 176
(k 7 13 0x6940d0a4759de9ba2775116b8845cad37d48eba8a17551134de677d22e6b9df3d06bcaea2a08b13bd3d90d7462890b5cefa88ef14e350c2410a65aa09b445c7215639b2853caea2286551b439d76759f56223ca7074412660ede5411b649e6e2fe267d4e90f13a5dc5e7b3526662896a6b2745d764fd2739d470d)
(k 8 14 0x2fd274dd2f4fd0f26e898c59eaaa4f13dae8899bc7f43eb6aa93744e068698c26b3d278c531bbc9cae25743a556422766a869dc3bd4e3e8ee329ea6d12d5d585a8846dd67a36c8b2347d216aa4f52d55452e7aaac86e211f5129c539d457946c529ea0c54da2e35518b41868e70551b49e4f70e8fa8ceb9a8bacf43a8ba3ed543be7a4f6ab71147a0aab0d1152a93d328fb3508329e5a2c66a51d1f316aa6d20ea43b8d728eef44d1fa79417a941328588efa8aaa27c6dc5c52bbe7a1dae91f2eca318618747a7cb4619aea7d061a14f172ac35074baea4f535aba984a1a3e53cda57cab2668fc5cfa57d1752ac48fc54a791f899130e8eb23f133ea7427cca0d53a52cf66b79))))
(br 164
(br 60
(k 7 11 0x4553d1d493a3f593d42fd263a93dac9eaa317e9f06f67982618c328c9f5fa541dea361861d3cf549d7e9d17e1df4b61a949b9362a86247c921d4552089b27c9d1a8931bc9f19e5d3e885cbc67a2a4ec9c4fc7eb21dcbf20d4ab5)
(br 44
(k 8 12 0x81a2eaf29c9f07d20cba24d463bd4e4fc542e9464f85513e5d53cf45f86b22ebf1ce875789e8af95b5d3b2172753877b0c81b5c3790f2751b1467a2e19ea32be02206af12b819c6a3628c327c45a8c75a9e7a9508b5d8ac92b0357822d064a91f53aec45e82a5b0c77afe7a2068baecd3116a325e8d94f8bde4819de8ba4fb122f4162a945f96da18ef45e3e5d6624cc43b0c77a9c679ce77a2c9d8af294bb759eb17d891f12b1b1d661c0c30e9e7a9d717bc8db15e67c0c6791653b9ceb0af6d9ce4add717a094f4ac6f2762fca29f05a9317653a04fa9d)
(br 36
(br 98
(k 6 9 0x11b16d2962ed722ec31df3109b5d836ceabb34d4e13c9e97e8b0ea95578bf2554a290d3538e7578af9d46ba9f174ed767d)
(br 78
(k 7 15 0x1dd7e2791c529ea27cc4927baab2b55e4aa734d239c9f3bd026b1df3109e5fc7c3b89f22c77358cb26c7720db620c9b20475278d436e8210255206779316d902755a90422e619a475bc8e740e829504f9785ddd555908af106e727cef6d89f39ccf4a867c9d313d4ab1bc3be4e98a7d7e7d)
(k 8 15 0x6315e539dc5794e8b27c22d56538a74fc54358a76b8a78fcf45f8459f4319c6775793e18c812423e8ca8b45c9f539d42ed0b455b630ceba5881a6661c9d4f5f89dd9cc2aead747e7a4543e9d4808eb2f0faaaa3f4b29e35d5547e4ebf13b57d37504408ea410d5ae8fcf7a22ca8ac9c9ecbd1fac8bcb4275179686bb1598ad4579d63d4eb186afa885594f1b22c4fb0430cd2af808cf23645d1658c8bd0933236a722ea2bb11640d1757afc45a2e42ceb38d4e4fb04ea1ac4cc73538a72ad16d747e7a950eb4ecd612b1722ecf106a72be9bc2dae52e3ea5)))
(k 8 15 0x2565fa7a9f17e9ebbcdb13d778836dea42029ec5d5e9fa542fdde49cc3819b64aa74908db38d2a1d67ac50bf5588b45d154f4459d55e22c8b9df3d0bb151de755386322c679dc3913653c546ba3eaccf4659211f91f2991f9e8759866b50d3147e2a651163b90226ed747e7a1c8d56a1020d717459df3d528bf1443915e7799e22cef5fec43ad3116877afcaa1cde53a1bcc317e8b2ec0eabb6d8db45cefd89173bef2a709dc5cd65fa958a12185a0623e2e8b0ba2fce6a79971b3ac45ccb2fccf3a8bb33cc3809379e8e726f0362abc2db17d888bec5791c9b128a752a69))))
(br 172
(br 60
(k 6 9 0x103254db196679820eabf33e666f17e33d3b588b1609f467893b3d6244c955f92125459405828b090a74955783ea754618d3b52b0c8faba585014094344d3747e4242d1f4061ab5)
(br 44
(k 8 13 0x17d43c77a9c6da1a779bc858af2fd967d0a63b9135fa7a8b08f878c377862abdce6b90d3bd4e226c51461ec935794e3ad3ec1242bbaf889a3ec514e73a7429e7a8fc56e2632869e8939f6264f445a7e7e47c4092a6f29c8b908b108b6193158a8c9d77b3c294a3aae93abc879aea36188aabc9d15e679deb13e8c5455736153d458db1629ebbd4f3b093b8ceb7790b869b63bd0343c5d97e9f29ca30d23bd0346a758640d0d42ccb36c818bf2be2636e4f411de6da9c4e946c33790b2072d2172117e28d8a808bf4ec9c93c551687)
(k 8 13 0x9ec5426e2a0e90f9ed745395f1fa7643a0462a2a969b422d764dd139690f9ea5417f234beba4092f4aaaa2aa954dc6bc4e5b0319e8fadaaaaba1b49596898ac2812544a8e297a3e98d767a2e2aecc62aef1865a875314b196c344a9955e486abaaa8d4ca913bca542bcbb4a8aa295885da2c6b962b53a91f8a995187791865a9c4ca8e20e6f2954ec841f52a8686d1b677a550d1c89543436877cf52a30ac586ea45236c691629f9b75d0d21ca7e6da5432dce71a5e8fc36023ac53d2aaebbc3bceb43d2adb4366339)))
(br 156
(br 60
(k 7 11 0x9d0fa1dc9b8b916cf0a34a829ccd171f53abf15e519792aa9e9650117e9f0faa34e8e34049d52b0c458cf32c9da79d614c6f19e69a2e0253ceb13567c04fa24f5f21d3b2071722e1171789a4ebf11649cfacf2cac4909015e61a4054ab5)
(br 44
(k 8 14 0x3bd0d2ab211de44c6545cf49ea7c9ea9c81a1a5564221ed744e7aa31013150e33cde3acbb4f8bb3ad4e18a80a7a9f1ed469512a30d462bc8b5d8bf22ebb22ec39e8c312a45aecc20778b8d74fcf435c619ec84439065d9469562a94318e73bd0e36e2e6787793e3bd5e36c8b5dc5c5793e77a1c308773bcde38cfacf898db06fb191696aec436be29d0ea3938d311e6793ebb20687a8e7645c57a5abb75853a676d2f37d554be88733f32bcd7662b12267a95f694f5b6867c4cf5b2931969794c6fa0e36199fad3687acf57d0c23e986c6af2bed564210158d5416b8bafc3bb3e2653d867ade66a44c52b5b6d0afa7a273d3d42fcaf77cc6e20e4511626d0ef9a9f52a9d)
(br 36
(k 8 15 0x5d86a3294f35d8b3d29e6196262d557d14a11658a943b5d07d899ae7a98622e6dabc8ba2d761163ec4cc33d53a32cc375a54a78cf8989f2563e2edeb350e747f06266b13162e3aebf0d2aa9a8b13161a3150d35c3a9f52a575354343a93a95e0904256da5290d2daaaafa95d4886b140eaaf22d7675a56f2290189556222c9f0aab11ce5393e9d9a8c50d32d4ea2eac61a33cc50db1db0c19e3b35d5e45aec6d9c69d4ac047792d5f5556d826caab1294311de75a56ba0ef58d761b31)
(br 28
(k 8 16 0x1552aac29b53516a62c34aa999628af86955c489dbe951c2a54484da869512a29e97d3aabc43682c4cb52a5a8a48b85599e4b1fd832aa36a1a2fe6a1de9d4aea4a3a6e2babf4f62fd1898c527a956b865a55d6434db1b6751966b9d75f226cf11f5798a2eceb5891330d3b17a78b16646b9de6d8d78ba555d1d62bd2a62c36da09d5f97665a55eb790fa1f62629e761dc9f9389aa7d6a6650d628b18db9b8b67aabc9f95ea34ac04d69550a7779b76d5f52a4fcb1aea1b31)
(k 8 13 0x33c5d99f133ac6197d556429aa7445a942ed162ee9e7596a22d4a3522a6516286b1425a4f442bb2e8cf11753c4b9e8eabb22653d867aa74a227a3a98b4f0cf81c4ca791f61aeceb1aa5414f5b55f3d0cf579d52a254bb29d8a4f4c55289aa1ab52942bc25a9ebb1776d5567a2bcea21a77abd8a95d48a42c4da2c6ba2ec9d3ad2a2c61b3119e26a551b46a5298a574511866299e354a93522e1c63b6194e9520614eaf4ad8c9a84dc871598a354aa2d761d4c5699352553b01)))))
(k 7 12 0x2743e8958b916cf07528d2a53d134eafc4993580a3e8a93322a8b5188b4fb044cc8b45d352a94a4cc7aa2675a2c57555908eb9ac5c6a1d68b16722e2675c5cb2434afa2f212be3ae2e67cd4fab113d4052a4f93a202952754645d012754ac319eaf94a27b0345447e9ec329652c4cd7908318e5011d61ab5))))))
(br 88
(br 156
(br 82
(k 7 10 0xcf39d0f21e8fb8c27e2e5059e0f29f22da633dc71313e8b91943d9e57d1721dce26acf29ea094e872bb5f71c9c27cb318ebe1e50e22c459f42c9e45792e958bbac07a4a96469aecc48189f40d0f6982bcb298d75411673329dc64ac41465d73b)
(br 152
(k 7 13 0x4b56d1650d27a2beda27eafaa847abcb2d11360deaca7eaf2ec6a15e9fa6c82434ef34847abca32cd74344da30839aa85191eaf3ac3bc778f46d579d6591a6ba7d21e7797625eaf25c8b75a543bd5e3bd36696260fad1d6868af37d5b52dcc90f116a7bbd2a9d)
(br 117
(k 7 13 0x5909226c8725c8215e4b916d10b35d2adb4d49a4c88552c8d3591a22a85923ed1ac9e4a89190c23cde6ca1e6aa0f4579b4bc9a445b270224c8f4640f46d5555e69916590da459a75234469916590b727c9b29d5e54546459b46111e45946699e6da7d12e12eb7348164daaf22cfa95)
(br 157
(k 6 10 0x38cef16e13acf3e867a8c51b4d0f132aa2aa7dd49415444b9df55c08d32864bdc669c0cdb28e8faa2efb683caaad11df4f0fa9994ee3acabc34e26719178195151dde9b)
(br 147
(k 7 12 0x1c69d2d4a31c67315638c7d5387d4f8164aa5a9f479478794b8bf1deb2aaa9a9f49723d3a14f590da4e9a43bcda4e9f52aaf1ce4adde594ab9cf5b51e06124792be97a8f4f2b35d09524a334129dc6870fe3d96a5d92a404752553a2ca7d8c8c8e049d1f59227501464d219e4e9476d10e67d64f29b)
(k 8 13 0xbb978db87a3e4addf5f25e87a3f831c68fb3c4553d25d5d26e67d1e0717116479ad48480aab354e8aaa752a28c2c9925511e690b264859324aa66469cd4d29d09d34a57020d6966f25cf0a3be33651a7551699a8efb2aaa4d45aa9f5534993813e88b27c8f103369f43490336a544399e7919e4dd1f719b6bb25e4f97e678a3abdde1acef51f5a28eab45ccfcca7445a664f879c289f8689baeb4c3996e2bc9ba3a6e43877a751932556a3b68d30f23785dcbd233e96a99b3c2de6e4b53367a3f8313a4a89234aaeb313))))))
(br 60
(br 172
(k 7 12 0x23e8aa7b5f23e8733c689155acec5453dae93d6892799877a1c89adce741d8c2be066d8d15767b010db49caeced5e4ed4a545eb0f1ea758af3acf53a8ef34ceb43896c9d136795d4cc699d677ad42bdc6779d6d19dd1c1ee9e6896a44e5a5be7b55)
(k 8 14 0x13d1547d1479edb41cd034fa0222f3da3a949eac21a33d554d23e93d546da51d01528ef27d012db5551e274f16d22ea51f53e21c9ec5e8e1f56daabacae92faa94f09f9928f8319e7b9a8519170f3063daaf55117470e64ba7e7a2be67cd6a2f509a1a8aa1a4154b2154e32d55551b6935545ea58449d5ef50afb0c84b089dabce3513e95142ce713aef09757966eb52b2495afa8a838d1c9da279d24e64a5761276a53d6ba44d4313b33d164aeba8bbd444d3bae96a51e2ea59a8eb345790e342d0e7d3d433deb35aa97964444ef26928e51f336d08b2c8e2a59684b6c215f4eccf579146d38d3c9dad6a3690d227d47b6886964815289da2cb50da2961b4fa8975544809012adb457ada690b240a967b19))
(br 100
(k 8 14 0xe711edb3bc4790e3bcbb28d3727047b6c81bbd5e206db3bd373b059b9cdb13f57bbc77d0551aebd44d91e51c4c5192e1819eaa35d485361166947baca093d4d62e99951604aa282aa9d422f2dcc9643b8af44d066db683f93547c5c3acb28b1373334a744b91e4f90e27e264d8551b426cea5752d4d4aa154da4916d3d55da09479686d9ada4154f5a7a77515782a8daaf09b2a85536a5c175ea2a84934a2dd67113e93a26155365a58114100702b4cd49ad44aeaa29090329eef39e6a550711653e44d3b4994e6d5789b23c4d91eef29e93b9d8227cc11fc0f46d4f95139d2f47d2647abc40cab2de8e4ce2e73a4e8b7580b365ccd044dec2aac85511de22f2b47dd63be2621d170df5f1deab938eb3be77354e9f4759de3acc62ec9712e45bac9aa762e08b2c8c21653a7d06f248aa71438ef07d57bae76a5)
(br 140
(br 168
(k 6 9 0x58c43abe4bd5fcacacbb21a32a751775f75d3c77a3e33d3629d854340e4fa955790f4adc125499e150d52cec184c1176394a94f27ea99b67352c14a5d02f5)
(k 8 16 0xa79a35b2d361199346b64eec3752a64acbb0cf56da369306964dd3bab877b468f6d0954fa1e49d5725f7d5d49bd9451e4e81a1fad12f68ad65ae16d210f21f5a812ea9513f409334ae1583591311c4389549d127528977aa04cab44ca9b6ea2ed4f3ac3693b2713a274b286a94f5b28811b49dbe8758591b77b655d449ecaba8ab9513ab2895babd42ec9d4aec46213a9530840bd5955d42ee4e7ad943ec34436dabaa55834106d3888f4095b51cd2b28a794e51f324a89d68da66226d8d5fd632672b27c4dd1eda28e51f5b69306b220422e3d408814ada4435023ad2a6152cb4528a510268dd4388813adb4aa4c4a55a8eb204d14e8baadb991896d2744f97689936810ef98a558244cc2a94c33d))
(br 172
(k 8 14 0x4aabc93aec8aa0c4a9ea52c3ca5a4e49d0f578a5c4d27528a57594b7a88adfd5520c4553a609a70124281aec3892a7a94b0f31d7c2069d4c4fa1162a8faa327e77a429d52890a743ea8dea22c81a7481a555ecf16e154b2a74fa43cef1df271c677cc4418fa4e9464a91f13578b724ea7758aea964f2ecab9cdea7514f1dd3d3d5163ac4eabda23bcaf20677d0460cc5153e8eb2954f3b10349e821d49f28c90a746d6890b14b27216249833120687cb516183271a2aeb3260cc48690b47eba49eab21454fa1c7273ad4e871de8695d3bd0d248ef1d65ab46d22baef6090d23f5d0eb34eba7523ea190325e8e830de459a25a8f547eeaaeaec4bd764fd2f4183dd3cb529ceb5590a2a2bca54c433d76aac4caaa8f0d969033456315f0f2ba819b6bb063b12066d9df810ea40875aeb067a69)
(k 8 12 0x4ad754545d961294f595d744ac67a6caf939d65ad5389849aec973049d7ad548a97d4569e4ad3f5396a53ca7d690f12a3ad172b3beba21ebb25c3a877a6cfab510f2aa7e4a8932d46d3eabda33112a1c475de458e27611a22fd6b3109738bd4b0a62a51e85aa1c95aad1716b989ea89d2d5715e77a1f3bd48459a25398cae9a253a1c59d43a3a2b171a253cecb21133d7068717641a56ab113a3c5c85ab73baacd421f4f5794aa199d5b4a5959550f669e056d2962636c95346632d))))))
(br 100
(br 82
(k 8 14 0x923e939524d238b140f4851c6829ac044390397a435121e898a7779cf3d1ce4d551818ef5393b858c32ac938fb1c8190b63a5c21e7a22e96a7a1293a1653d274ec63c4e06bb0c2167a99ea764bea24993b5444f676a8a4c1673db396da89fe3e2ad3b85bac154b222c9da3c873088f10e2a9651a2025942835c04931fcf2a32721065a9e841189710efcccf5412c8b0dd44ed4f77cf6421df4f2cea8916eb0f2b2941bac9c3beea9ecee9213eeb1373eaf2a1c0c8fbbe6a9d)
(br 78
(br 132
(k 5 9 0x4cceb42cada16a89175b66642d964cdd72b272a8c7d37)
(br 62
(k 7 12 0x5a4411e54129e758f35120673ce495a6e1cf474ce8230479121348412cea69248549a8dd41cd391d7a9209a92c937b0913546e242d1f2022cd053968847d8234883a9a4d5450539688b253c9cc9c2cea6936511fc88db4dc99c4ec236ce78083acdb93c4cef4dc5fc7f021034cd5f4f1b677c9c95a3eeb1336dcef5335)
(k 8 13 0x5e55105968d0444cd1ba8a36126a49d133088326c35288e74b493a2657cd4b222693a1c730eeeb14e47cef41875a1cee6d0aa5189b9d88726e4e3be2650533759d41acc2313554f4b28d20e041ac11688ef3ad13b893966436b449223c9ce444790e61288688eb30cf541182b4d24b21a211292593c97152430ce4524b3751159ce44aa4f48ba6771266a0d249c9554e492d1272aa8eb44ee2612e2aaa82664c1a49139c9b46193d47e2e999465b9e4836d0822288c89a8f3685543a29c9b619082089b0104d1048b6129e12a7a3ac9b799a822af3354b4bccf4b21dd552ca659ad1f0c28f292484c24846d524424d0eb44cd68f90408692c513b579d64d555899cd0688a306f259d482273d2ce64a78799d93989dc41164e36cef40e7749b68b8cb4778621d689e64b33d13d1712cd57520ef6750c6b09a8fb0c872a69)))
(k 8 15 0xa722a4b8c147926af1214d4aa24a6c3ad2e26d7644ceb27b191b5462ec8c88636a8ec613b53cf5012026d57827b0199cd58226c5798ea734853eeb792868fa435d585390d799d05512ae042c8691c4da166639b645a8c4d57636cef63a9c9a8da973089f1865fa8c49a3eaf3c9350da9726c92f5090a9c7f2487f3c91f42dd614e6121a1de4245ce742d4e1dd3621d3b4f9257621a1d6429726c86a4293609f4aa8e75e5653235d556722ed33a086d5e5611c6a30913e4d845c4c61c0ca7a4ee709323cd2484faef5792e144591b7095181885793f712ca933d293551541c5a9578bb4d9a4858e75dc251a85)))
(br 96
(br 60
(k 7 14 0x1511266911e499f44be929ea26879ce99a162775d52d278f893d262b590de4f6928c9a2545690b7a4db44dd64aa34893232a4a8dea810c30a661ccc8b2028793ed11f6b28d2920de61d44318eb3dac83f88c5b24c3aa76a326c38cea1cd26af1269f7a949126599465bc04599195b984fa95)
(br 164
(br 132
(k 7 12 0x15511747eeaaaa04baaaa8d14e1cd464f8975a86913e49468492eaaa9755b55524a54b5bc97d1a742750a5c7cea5c55f45c42e56718d4d2e3e754082fe172b09a38ceb1f46d946d91f71b144f8eb95873c9d1fb68eb24e8fb8eaa22e859c675cac71c7eca9d)
(br 52
(k 7 10 0x9314e49c5435d2e1a6a7459267516531443c5421e9e136cb3d5389724e8ba6d765aa04558bb4d9011d53d4555e10193aacb7206afac826de475456628d1864cef60ce808eaa722ebb398c32b2eb49eca4ac5fa9c75a066daee9e1d49899d6a9d)
(br 140
(k 7 11 0x101202b5274823acd730d02274b36513a39d2a234950329d20847dae750329d31502274b3752ca5d52a40bd44e91a1f4b5635a524862dd4d2925021d661a4e9d254b3590eb3e87d0c8eb40cb25948fa749dd453d4088fa75514f52b6d)
(k 8 14 0x26eb59694de8e49ceb979379ddd453d8675d9462a2b851d69ba1a53a3e62d543a95d10f753150240475468753152a21c77b0ca5976eb4ecc421c83278ea26641b9cfa0eaafc2c8b96685b9ceb38d2a0d6831d459cf49389e9d40bd409e439b53a40c3a8ba18ad4fa1ea0e8fa8731a8a98a9ecec7ad7d025053322c85b0c7d46862c9c9dabf0b47d2b59041cbc6886a20a1cda29e874bcbf3e8752753d17b1cc8fd3ceb8318a9ecec62a7b5f4a8951d48aa7a4553dc1a1c3a98a8aa7b3b1d67ad7d036d1ea1d46b987154f5460feb349927087b6955310ca3b9f54e3d47387dac8e37ac0457b14b691b45deb3d4a8ef51d17073a59175d91781baca094e8b8512be8b9bdd645d872704fa59175d8ef22e431dce65047d93bd53a59))))
(br 132
(k 8 15 0x38ce79bde57d12a38d4b6346452bb529ea1de4eb5d0e3b4ae22371a1c737bc94726ee34e8a3b8c9d62d542bb831c699a8ea5dc6ea5a57d5556a1164fd74d1468b8dd56d2175d4a88d11faea56f24acdb62838e1e97dc46d9d76d1b675d553b310689b4acaab21257714e9170e32c8a2c51c668482554a2249d4598c35192b45d4e610a239cc22ca752a262751a92c89598a756540cb4beaea3534756eaa59575cc8db39c959ce9bb8d2a56d47596bb41)
(br 172
(k 8 14 0x45c9c899cc870e6f50bb40c733d4ea9d8f5439b4779ce8198621cb73be26595ea7d0ca1962a6286f3a8eb4e8bb0d738ceb5d1272edd643a7428dae43c566213aeb14e872a893274a73e8a32669f0e69d7aa04808bf4e8ef0c339dbcbb1df5d9e8eb30c7594e61ccc40e7a809bc821d501274639de9fcf5ea17edb504aa9793a93b213ea540ea416896a0646d468bb1959ececb594e5a9d453ad6872a262a7a31d033153d43eb43a89d1d71ab28559eb45021046547dbaa5a9e887d6924beaea21f5a594a85453d9d90e4f6be810c5208fa9509240a370b1912e454fa3bcc73449b25d0243c4ba4e8ab1c87bbd030ea165c15e577214e87588b4cd3d89986ab2744056e5da6c3697990abd1a69)
(k 8 13 0xa7216b51015593657a6a90a3443cc7ba8a3dd73244d7d5b75a5e6429683ede4bc9666a9d2b617662d6eea266a3de43aa76da2db8d14e7ad94c52d4ba8f5b29a29d1768d0e37a8adaec73ccd47b68e71035da56e3baa56822756506d2553a40db65a2743e875aece347f5236a34ba9864db2ab68318a72750ec3093d692f24eead73e85d5d54b7aa044eeda276c33ac293e92f32a617069ddb4c1abe9ddd5ea95a8857d5bcc89ba8a044e92a0922ca04ab810756896747d2a2eca740db44e91a2ce9fdd4c09a2ccdb502167cade4b1a1e5ddd4bd947a9acf6d4acc67b19)))))
(br 64
(br 104
(k 7 12 0x3ac64691e427c9ea9c938c8a7348f2eb1471306ddd555524eb0914e4b7024c52db495318e410a3a9c836d1c66dd5427d6625d765a92b4dd4f2d848439b7311b67d166f52564f9171c71fb28c7b6aab09a4867c4c6b20687a1ca3146b325e3590ea70a321dd63be26b58c95925b09292f528cb53ca744646913b095d8754056e42485274239254e95)
(k 8 12 0x10aa55f4274b552dd4baf0418449baa544e87d4a96a40ca7dd481db54b511ae59eda348d72ea61322cc9e431daf5152cf45d53d8c87aa74b2a7aa50874e92a49cc8db40ea227461a941a8822a88352ad4f3591594c4a3262c74a9511647a9a48b8bb2dd0e7a88745d8649186794e86b987594c56a38c2a90a38d3a590c481d44206c34e98e5a9e54b49282464795a91928ca4cc426d76694a89b10f49cc643a2ec318f134e949293655b45d4552149da4964a4a62690c3a48c3a89e54b69))
(br 74
(k 8 15 0x13d2744ecc43f916808ab2fdb5555354e9f406dbcdb4fa9881e8daaf7a89a913b69f5313d53a39075274f52da7d24d2433c9d9894913a274936d3ec643687a2bc8b03b42c92bb3a9394b471a17554ec241f67e968899f4f54e83eaaca714e55a74921164baac7598ea7342a30eb38eaa2fe5a9d8483990e75cc4989f632611593e8391d496aaa9d849c4848925b99e45ccb38d4e40d3623e45a9dd61d4849843aa026d2029b23e9e8cf32e16879dea7638e340cc714eeb4b90f20c6d14e5a4429f890de4da7514924cf4526d301579a44046919e6f1334ea7a80a7c67a4c9f8cb24649a3ebf33eb2424de755790127c4f5014f92637abc67afd460ea566029eabc404fa84a8d6e79)
(br 78
(br 60
(k 7 13 0x1d5032168fb1c20d868db3c8f0c63aa5c3ad133e9ea47e125fa7c8d86b23c9b6190f5fa8c47846ada4e4b477ce4b21ec6f38835cb449ef6a38ef4912f9d887938b350e273920867106930ce6f1554d4b243cce404cf41a1c9aa729f3e9355a5494e5ea2ae590f6411f4679399d8e413d57438de43cf62d0759df3d1a9572c8827a9d6b25252d1c73984abc4b539849992166d9de4f1d7571eeb2b5)
(br 44
(k 8 14 0x4ecc327b132ab2718657954779861deaf9d881a1e4e28eaf15e4fb6cef89db45ed135b53d5558650d535b52d2da96aaa410eaaacf55f3123e9b965555c61876555606779f4879def51339ea5a5b4bad0467cf52d10e3e85a21d1a19cc93d4b7022268590b56d47ba947b690f14f0b49eab3126289a6f2db4887b6cb3aa6b8b8c57bbc618bf20c6f57c0e72674f511fce91f4def3754b4c194f5590d6459575a08a79ea5a4f52d2a8930ea6b59c3acea1c954498eb2bca7438b6da15ee33bceb98857c0cef3adb11de75da6b21d7414c559262acdd4618eba0ab3653ec644deaa5c443a5e93a86a9a6ea3db4438da428eb36c83559897d47d554dc45e66db2ca4aeaae39c853a1e5b09)
(k 8 14 0xba8eaaacc43a8da42a42f51ea3a8af2cc90844da09e43b8cc0c0cef3e9313d48f2627a9d48d2aa7aa6228cbf44eda7d1cce4b086d23495a169238e72084209d43a90b4914787ce6da38d39b2846872411d6719b7491c7391c721aa88f2165b091de3f8de5052d4391a428922cc7f22c7b1bc871d485b697d10b7107275988679df394c5492637529230d139cd94fb190ef98a2644cfa3bcdb7a845cc4b6a62873d47d248a988233d71106db3117e90d546d9c7391375397f2d84893a276d2276517109241b6aeb311d6248ebb697598cf4248873aeda21ceb98cb632612aa18e5fcad379685fdf5751f46793ea3a965fdb40c8192c687e6461b6cf45c6db2d06b0b48db4d663271)))
(k 7 12 0x9b2633911f09184a19094b8849d6a725d162bd094983fc2d154d9a44c54924949585655561230820d5e931d63b916970ea3be2a9b349f4849193088329c75a12971599ea2a9b34a143aab24f5591a434a14a09f632849c44553627caa3e8ef1365193f1327b3b0ea60d57b2c9cebac9494e579594499d61279)))))))))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x40004400000000000000000000000000, 0x100104b1118000000000000000000000000000) :=
  (br 154
(br 152
(br 92
(br 88
(k 7 12 0x4f944499154f9645d9466055910889da521b8a04a50d32bcfaa10bb3ad1671106958e33bce7519d61c4a55d984490874ed464f93213f1f39ee213b4cdad5d2b285d3eaa6d1dece80c96702674ccaf3812a88fa76ef0a353b9cda29cba91)
(br 158
(k 8 16 0x35c5493f0f14e25c6ba8c9f0bb3098221ccf5aa9d0234ca31664fad53234453bbc87a7d223bc5db02b327d4a35ccf54c7c758f334d1f29693878b4dd48326487aab1f189ba9064ca4e375716baeaaa0d26bc3d55c096f606e20cfc3abb0fb4975146c309f6b99f875ad4fc48aeaa391626b33b085a3681236a95a854c3c54c6d4ee710f44d16538759ae739a471548bb33ca7488609226514e8d4cabc458d315ef31263fb5ce7599134553e2d4d714e5ab9d52a1)
(br 168
(k 7 11 0xe733cef15ed10eb33da30b0eb688a733ddf1b17f0d23e6197e46d0b6b90b6791b4adde4bcacc848fa8dd71525e3449b53e4247ce75f8442e9de868a2372a71cea34086d4c9845a589b586d2d599ae84acbbb3a8d4b1a32f23e57afe1e4ac4be9eb5acc5ab461755)
(br 188
(k 8 13 0x1828d2a4991c6a7a841bcd15496414e61e5ceea7ac25f82a8bb1f525a29114ab48d128492264a16087121a4f9545d48884389a2468eb144715493251d1f509346b91367875a44689c6ef14a28d32b32e248aa63e43446ee2a929486a45ce39c2a61ee351cb9a9e71c7d4261012ac9525093227c990998fa4c4f95246932af524a12c84fc7caf52460a34435e64fa645993ea1108d752479a3675c7c75a36af2852315)
(k 8 16 0x7394251746910b5c3d54599a25bd9e307a3718d185ee42897504851c8ab25483e9a451508b54c94f1336b2b6a5aaf891465f851942811472228d3f54c4ca4c4cabca1ccd742057dc8b122fca3c0d144c893ab90f9d899579436910e53d465fd246792f44ca3b98dcd75c621ca3a7899304715fd64b229eaba048d285a1604c0d15612ae43e76578a32d5424cda4305465fd24d2b42c8ad2b0d644210f91684c8d1561624439465fd2417f5d69722b0b72a4d652315)))))
(br 84
(br 88
(k 8 13 0xbb1372b244505763de562eccf48c6c95c345b99e505ef131b62dc674ddee67c3c4fa264ec29e1e34a542ee827157867a76bb27c9dcad365e5412eccf489745c4a226cc64388da268a9be821364898c874ed4e4c9b46891543e9e4c85dc6e829d12295a1642d3d87a26256e736ce333ed62570f4346599e86a1e6fa78c0c6d13a0a944382910453cad221c53613e46d1f95bad1326c8a26c4d9c4992689b0a723cb2912e88326c2287b9d24e8fe054ab5)
(br 96
(k 7 13 0x69174a69325929e68a824c8f43acd78f88ddc491a65ea611420e25d2c8b727d13132af2929b29e45a82898775fd5e4d974459328db8c5422ca73493b137714087194f811a5321a426732da862508b4c4f037122687d551a0e74389b9da9cb4ab23109b35f12bca84c1ae29d956cc913b4941bce04ba02571565411ee994acf434a8227d3242d1f12fb4a9247ef31b2768fc4c899af0fb89695250f44eaa9d)
(k 8 14 0x2dcc72d46396639227711758faaf890eb14459469424c87b9d6489ea8d23687a54489747228448c7c8fbd4c3790bb2655e2bd2226ca12456a22c8f26ca11495d95e912ec543492227f1343d1a1ea50c2d134a8a12456a21ec4933b108fa54b5aeaeba10b24a8bbadbc9815d443cd38936ac0dc541266d22264895f0faccf489913d4955288b22cc87a26bb30a7461d4e5f5756895d61d6ac48a72e69347ca10e46b8a129d364d1ee9f95e4596b1325e67aa6a1a7f1bbc8bb0c5d8cf75a8a145ea57919f691795a5a227f8323e7b19e915ac4c688d7244a15a8bcb5c912ed4f1b9e850922d112633d5e5996e3454f2e8a146a2c53dae7595e4d89daed22a710b6ba261c4a14d85d48ad62a2b2d12174f23e35c9b858bb8da9d3b21)))
(br 76
(br 88
(k 8 14 0x1b43e8da1916a4e89d34893d3d413e87315e8fc9cdac112b7598433d3a19eef27cfa23ebf36a441b55e4add6aa84f9f40e9b52351087b6c43e4e8abbcfa24eaf55d1f368b3698489f449d5eaba3e6d2757e2759e1d65909b3aea27104d275de695ae641cd2343d1b5787d2d54246dea254b3344b595675a7e3f7913a3689247c693d5821b4369a522136a3590f79589f4ac9328467cee268584ed3f812862a49c349a24eabe1f69)
(br 104
(k 7 15 0x490e64f8fa910af608af489711229593f753ed24619665f84fabcca24da42548d609225a432ad2492690f21e5d4ca918ade44acf41e922a48a333cd4b3b7952569ba8878e75a43eb24a879a8c95a8eeb25625c7387abc5f8f757a44ca46d443dd1542d0f2174906206431086a208431b48c124549208937516910923ad12787a27593e8a230c8fa9c49a3ebf2d224acc39887da64eaf2c8b329d029d)
(br 96
(k 8 17 0x24caf47d5729f4d2e6a5dc48fd5487a1642e468d94f5ae3f512168d8a32fe3e9d2ae49a3e1655e274957a842dae61234b550832ad4d33d29613aa72a2b5c389347cafb58932be8315097b8891a168fd3d6bbaaaa1431f42eba282e323ea70cab518149f3e42cce32902952367a60439dbc3e9029713d8da175da890b1cc85a5cab9eb274e83ea8429cca469753eabcc0ae2baa1e38ee71f8ae648faa22831b4e94104ad6e0412dc4859413291a4edd62b4921e61d6b858f72769d1ee4ec4d0f1429dc2e7a43ea3690af89a1e575278f9130e64ba4f1f4e895204f510b639a67a43ea21a427d0f57a3f990d3895c62b591ae46e921a48d2548a9f54248d1b0a73291a3ec555e48c3093a9ec6dea4dc7353cb548c7aa7aef21ea3b1c43ede3ceba3ad1bc0a5475a7e3f79)
(k 7 12 0x93a3ea3274719a697a3e9390d22c8fa1a47d3e459243ea459eaf0496794647d274e91f69acc49c8fd4491579512448f9854608e91acc8b23e9f4eafc1f5274a8ca3693a3dc6d2770255ca123f7930887abc50984858a77be04924ac95c3ca4c2ea2c70a13dc8fb4e2648d2b256d3878b34ac9f71869acd2b31e16b5))))
(br 164
(k 7 12 0x492949d2d486a568a895a7e3e9122a4ae3ea123eac91f206a246d1f4e8a5a0493aeb4123f598a8acc9d1f0a32bc9f48893186a327d0250c548f8815063621d3b8aa74b229e2454e618916756b150ef8aa3e9d34b0467ad6246f22453a274a11ee6da462a14e67a442ec42aa9229d858a2c7c674815a94215f7babcef48c54d2d1)
(br 172
(k 8 14 0x254a5312baa743d53a0ce64134f54e92a492ba64d0f19e8bcc84ee66ea14a3e96ba564579dc8af1e62bcef73116bfcea4410d7b44eba29c9f4896a27cef5c4953d67a2d4cea4429cc3488e53dbc8cc999d6b4a696e2812f2b8a443e8c62a1e643c7c8fa2b57186539155acec85bd53ac1019cc913608773ac4596b1390867887b3ee67721f4f19e43afd2250421eaf3af334f1dd3d2690b1170f7aac447d9d488919e96224e5de0d4133a2eeeab8a44b49824eccb2bd1f48c3cc188fdd5714894f0b4eb44538b70c390a9d3a5285fa9c22d7657a94bca752215657a2c9110146de4409225acf42ad1624e7798ea74096a14eef48c5443d15ab9159da3e7aa75824ecab27a85a2a1b6bb09b5d9b4c13ed7432d0e49d154590b45599304fb4f21e3bccb2fd22a715f2ad3b6d90f77a1ab5588911233d2c5a269)
(k 7 10 0x85986236a74096b3d0736194e4ed6a9d15d578a76396e2758622ad722a835a885a74274b5458b563cf582a112a5a90b44d0f508a3871abe5687a862a28eb528e57e1e79a849ea56f2d119631a765587baec85cac579a70f21687a563dccb5d9f6ba1ef554ac95c2c9dc3d1553844e564ee1eaf25c8593b408fabb68855cacbb17695c2caf9569dc4c41a565dc556ab1))))))
(br 156
(br 92
(br 168
(k 6 10 0x30ca7ac430e5ebf56523276aa92da793b2e2d7b0b4f95c3cb397eac90343e5a1cf4f95c343be9ea484eed6c38c9a7e44b397f795263e4ec6159258d3e5715)
(br 88
(k 8 14 0x4d92f1709764a1e694b422e6b23e2659e565e63e2ee8689133898a725b798f92d95a446983bb4cd245cf2a109b22e9775946116bb28d12146ef0de3091653bad22156ef38c1fd5eeb15e759c6a34c9b4558e733e0640dc60da3cabc9595653a45d640ce73ace35d92b2dcb323eeb21ee339d4624c81a24519427912653946611de8191f054ee91699f4b8abe678a3d7d3b33cfa2cd0f15f031796152bb8c366653879225a212e3bd03578974ed771f1033bd5e2cd2f3310d75d1e2e5d1036992e1a7335d946a5)
(k 8 14 0x1465fc3d17176718d399c4d15149c3a7e968e3da8af27e57c7d2d15e96c3c75c345495f17bc8a3a5e9fde4c0ae3855848f95f17b28eb0eb448093ee24c92662ad117624e6644d9e29cb5604d18f82265a9f9a71f0dacf14e67eb44c9042a4a21b489aa6e25d3083115f491de67b44438af899462d585436b381342acd862a910f5614d2b89813d44d0792a4a5309a48b8693d6261f42126dc6f25a4a7ac3592d223ea72a449986f2b09a4c98ac848f94e57533718e32b655c7cb19a733136f21c713b28e3302b091335d6958642691a66b9c651146c92662aa1)))
(br 100
(br 168
(k 5 8 0xa792f5f962acc7c999866ba761633b959034b4c8ac2c2cae9f0f0d127d22ac8c33234f7465715)
(br 88
(k 7 12 0x4b9a47913675a2447c62c098544943b091fbca44489595155b1065994f3328686d1ec20743ad2381516f228c86a3f270d68fbad126d28a51d0322edb3be264ccd1284af26e764ad1f93a74659562adde7391f81855c5d0f14765c0d3a2baa3bdd7622c93a45d67d141a3a66283474ce1a21aa18fa50bdc8bb0b339588928475de63ea5)
(k 8 15 0x51496a945d8f73d7229109a7aa5ad15044351755a66538d132291227415ded451d1f185689424cec2f730a61a66a0aee2623ed12845094368e14a1a576187d945ba1e97850c4e2e56d5550e4645ca7a391356c89a2f475d86b96e28dee5dc4e661eaa4913916043d52267d85a289122702d128a28c65d9f0252a863f7914340d0f9988ba82ab2a4b728268abc1ad5ead8dba3aec286a7df46ba8aacab773506c2285ad1e6f21569dd847bd043bf02a1aacce262bca543c48a8a52c4c89ab6bb28a528a18983e94e50d861f339591329227cefc88bec0f0243da291103c89a321191488c8af313c09796468aa18fa74a09795259150850dc50d0d1506e39129ebea1a596f2a4f443469259d1f44f234548945644284d1afd2459d23791a2c895353ef3130af489430dc0853d4148e46b315)))
(br 144
(br 80
(k 8 13 0x32cb789bdca738caaafa29e2e38e071f29a2954d577122dc5b986af0955b8795794d5294ec734c042c269d49415c45b93b639135a9a7022bcb514ec348c542c95230c6598e61ec431dae53d877923eb50c38f8c335d4d8093336caf89ea4d2615615a5710b72882099cf302ad734e04808639a63fa93e8691665bc4c63c0dea0f735e26ab23ec30d21a541d4ad5229d13b16e5ac4d2715e4d8b72d627a93484dcecdec4d273e857c4d4ab1)
(k 8 16 0x6957b0c3cd5e4591f698977baec1e57e312ac92444d4fbc9a57614e6961a745d853d76619a6f2a50f24d9171e4ee56479459591e4394fad41c8f22b2795e52a5f4aee246d9ef591eaa0de51548844caa911133bd223bcfa0ff137a9642ecb33e922493127a989488b4c4eb2794eb44d48604d2528f733d2313010ea457e04d251d3f528cb2d5231fbc95923e918a893a2eb985b9a4a5a3c4cac979349ea52c7d3aa920662d672cd4f56c71d564e59cb32074f56e762aaf728e36a678f0d659e8f815cc9329eaa96723d553acd3c79551a4492a7024fd27b9abc67847d3d618b96703117478b4bdcb0b4ece59cee262c2aaabd3b181bcace59aab4f7780d1c0bdcbf658d12fd5f133ac45ec2584d1c2cee862b2a6dcd7d2bb01344a79d7791592462675d563eb1))
(br 104
(br 172
(k 7 13 0x4bd3f0b58095b4cd3a60589616ca1ecb0d05636729eb350c619ee18f8b13aaf18e994b49398e5bdce271f0c3e16cab7a66302c3aba99d9ee638d7b186cb15ebb5fc71af65da77738f899d9cb311336d53c3a6701b09a95848fa4f85a78af25ef53bcb7c7eaa15f230c3c889d594b1c2aab1fa1c3c53585605226144d4c9c94491fa88939f5630d)
(br 162
(k 8 15 0x4ad5ef73acef1ee3dd3a5cd6525f8b50cb349947659473be76152b731cf75089f4ec392e6919e47ba647ba8491142455014895449dc651dee77a74488f29557c4c3acef57986132f3808b715e63a2ac19237d30e57dce271f176638c7c38c7b1863c4c50c9cc34e84892abb36ceb24eef57c5c2ee263dd161765f96663c4c58c9cc4932c34e92f0c72ecfa47d0e48c4c5dc9c4cb12c3c38391e43ca84a9264264fa910bb588b2249712c4f236d3248a743ca555f0f)
(br 72
(k 7 13 0x1d617e3cf52754d1d67ad94a798615ef789963535d77d2c629b01d49017ae14759de208b52b9b6164792a55ea48c3c3c75c54b2c4cdc955b2a93d16f487bd473891765a850e450d6062a105914e8e8c542091a9d3c953712ca33d12808f74e82bd0e5599f138a8cb2849399eaf8b91386d044e8932347d0fa9d6188a9947d226938f23dcf33ea757e99)
(k 8 14 0x15f4f4ecb0ad2a0879b8c4ca0c9c518794e8afa78a31c677abc9b9d855b8cef939611847975ac440551dca544f9466392e2a2af248b8ad31349d3a991614ed4f579862764ea10e33bca5b0c9b9d8879deaf1dec3a790f47c7bc364e0fe55c3428d331575ea43c879809122bd322ed3354933509b9352c8d0461966995c53a274f713296ae7138f89d2ba952aab2b0a2ab91614a3b90a9c38ff8912b4e9537115e5f8cf59a661ef514206128a827d4a81bca27d162614e875a4ea314f4ed5e9387f75ac48d284a0b0e234feb8a74b22822ba671349ceb14189a4e55312a0bd51228e87bd55249c8d152650b189a1e808de455015198e4b892277134e9f449d3a2a63e87bd53381))))
(br 88
(k 8 13 0x21d4745c45d765196a2ad174eb2c7b96e931335d89f5a93a51c7c5193a5aa844386a45cab2574d3b89927c9526d9e22c9f5191f25f7f1b6ada5632e067728c978bb8fb3e9e12f87a3f7f12b8ba3e7725e8fa86cf21e8fa8e8aaf11e3dd3e2eca32d59e2667d21d6e1175d96a5b9dc658914192a53b3c5153e6da0647e56a3578e745ccf4dcec558a726d9e5b96321d7e4b83ea2c9f5a84d8aa5a9f4b18977ba457627f032568b25665a7cb35188b45c3c9f4488b3412d4994ec9c8b85551c6922f652862644c51c973b99f1747e8a1ef5f45c8f95ecf9394f1773328a33ec2b2c5ca72d676a5)
(br 80
(k 8 13 0x92504b3910d2792ac2267749ca724ee3579271330f518695053ac32264e9962270f69accaf8a74389d8b857b4ca3274a22bc9d25c1e55e7715e4ba54d257cab14b17a0adca0851c487229d121253252d531dc3d1ae61d69a11a4993c95f2ac2ac923c9f43cd14539a4ba1dd2b3d44c8993cd141aca7248f2694a8a09f453a24790c35595e539a53a1742e9a4c5abe4adb60f42d4c984349327952b1c4888916421267021af2f2f2b2c4d4ab5)
(br 76
(br 90
(k 6 8 0x35c93126791849d1363b8615998e22e7722c9f48e04209c64989b35d12244af35cb213426d94f359122a0aa245c87f0430ea579b2b0245e92a5)
(k 8 17 0x38d0d45c2ac7b7aa9e71a7c8f9c66b9dc3cab69d87a9b55645a54a72468ba6c3d4d726ca5518652943b92a1654a3d24e7a895348f7ac91743e8a6d1473f926718d67957891a1edb22c89a4e6ba7c898ab6ba4f174eafc3b99e9392729a8650d55507823d4790f49394d43283c11084fcbd132443d1e4799b65323f7f50ee61b655cbc71c9c6dc3eb22549f21ea72ada647c5f5558fbcc459e66b9a7131163e92a53c3d462fc8f14653b6c28cfa2bcf52ca7c4191e8b4eb0c97a4e565131372f6797e0f230bd4e326c8fb02aca8a52afd4636c8fbd4e34ac6b94abf4e88babc9b27e8bc4da6b315653955545a93e923186a7cbc55c7d27ac8c344d27c08191a487a3e951f457a4e9da28879f4511a481984b78a2791b67ba754ac7))
(br 72
(k 8 14 0x2ac8711f5195ebf1562923914e6957869c7c591e546c30f65585d1453e22c28e8489a3f89505592489f2c87b21c9f44843abc8fa9c9b34aec4cd7e1e5864b8c496461996690c38f8c333e2e91de433cb3415785512a61055148c245e82890c20a4a2c4ab245e82591177b889de55e1ef1744d16695da941f5418b9175587a8523e945410ef5928221c9f2885552a24d0b12aca824922e538db22e539166b6275aac92a695d837916515055922693a245391343f5aac92a691e57e05359093411b64592a6961a7435e26a5a5e21d3b10f0d09b28a83173b913226515042e94a86d65164bc4ea8216c9dac96429a565f8e4ac9e53eb5)
(k 7 13 0xce7bc5ca71ee40e268b0a0c5db622e6661266a0a8ca08f2c71ea1a4da266a530852984795f87aaeca325c491e56e22ca745d8e9514e8b837d3ca72c255a27335046b9412a8d726cd6c492e4ac5d762568b2546ba7c276db52936899af175b91f44c8fa2ed714e40cc2a0c9d7e2bea6d3ca722691d0493c5d8e9d1366b8bf21d1735d4a44c6bc0c52c5cee226a54598b20cd713a9fc9d8eb5)))))))))
(br 160
(br 100
(br 82
(k 8 14 0x11b44d0d23689a1a3f24289ddc458fa9991b53c8c8691b49d4c5db0c899877121a49e3619d034de264850d44c61c6cc75f14b49d2d1772f898938af89aeca715ec0a9250cf63690a1c4ad3750d4918675a4f3d8d91b91a1a29693952f74f5330713eaee2690aac9193d52636404f71469ecce263dd3386a6444d4f50dee44cab30e8e0c6022ce599aeaf39ca19e89d226b10be45981b39433d0a130c04ce2eca9275362ecb10c301818a3aed014f66f17)
(br 162
(k 8 13 0x17981cdc7794f2de6a591beac2bcd6e0215f0133ab0a7499966b195858c0cf32ce6f171374ae064de2f231625db222cac0afba917f891a3d48b15d713799bc6c3dd62302acbdce4b12c0c547b95f3ccab5dd94559832ad5fb2b02acac73a2cb99564ad831186e2b2ab3a9808979de6b0f7b3a6fa33068ba7cd19692a44aac8892446d27563a928ea7ab7990b15f6b789bc96753c5646230c04b3bdcc4d6f221ee58a672740c5b91e4def2c58f7b3966bb2a6c313)
(br 172
(k 7 14 0x54d3313230d563ccab81c8c50f32a8887264ab57e0e6458960423722c0d767b151870d16e97932152f74f5154cc3de5a93a1c6daa661a67060d65da667be4c9ba2c5da676712fb99dfa724e99a7f83559014f5555d6be22d9359de713113c1ab658aa22c6ab21)
(br 192
(k 8 15 0xf72c483c9c7b8811b48d99c4c7ba672311744e7a1fc0cb6bcf6368aa9c9229cc227aa914e9932858d1d33368f751d33186a785957cf457903a797f130bf8995e6bcdd3a4124ea78af1e6a1898559e6d726ea1a9e2844b51250ed575bcc4dee4dc4e9631322658bd54914b8ba3646f3a58aeb79a39132c50d0a189aeb79526661af37a8954d4b125d6f2a49a9286712cb795267a14e55de4c227cab28ca74489994e89112bcac443752c4a9245ef3153687145d13184d4b2250a92bcc551a53d271035dc4c6114e16a24bcac4aa29e45dae2864f0727ae4b32156f313226758a1939176bcdd3a912ca2ac5530491449274dc50c4d3a44d5f21ca1c5c49eaa9baad6244c93aea90aeca723652e265564eb1a38611d689a2489a7449d13aaaf2b199aa27d)
(br 72
(k 8 14 0xeb17db2c4ca89611f4555893a44d121967b9911353f22b0a7b892cace98b758bed959d8997d5548f9395127493a243293b3dcc99105de759989dd53dbc86d5e48922e83a75154f693d103522b872748aa429ed8dae5252b4dd3d0ee46a92958b19ba7b8b2be77a569ed8dd64f481c8523434579ae61c569e4f50327b1b41c83c564e4b45f5559089d58a7b6315e5f70eb1ccc5797e6bdec35ecabc8b12eefb4b89ea440e463dc9eaec3eac62e14b3eac496a9699aee26f5)
(k 7 12 0x133142639ee11aaf31d4e4f4b39165ba25762d2bca248158c5c224b193a06a588d11eafa9e895dc4c264a1579463dd8208f559e6891e68d5dc8c89ac244eea40551c890154571246126276514258aa64698361cc880a8f711836154712b48a1185791828918230ac4588b183c9c4598e608b15dc4c1255e60977237a8eb49c4049d2485fa74c241089274c2a8e4448ceb49d765455e49d3ab113a58c87527d))))))
(br 84
(k 8 13 0x64489d845095e35d475c60e15e219bde4918d78a8c193255cce2759226a39e620cbb3cc49d235daab07436b212d5dc4d270939762a9eabd2231c8d2545d92307166bccdc7595ec4ad32ba2b444cd074dd3a15f4719e57a9ed79e850ace285af3dc48b9a068391335eeb792f355ac8af19ebdcdd072d55922644d6a6126e2ecb517667abe27150cb24d035d83291a4aaeccf57850b5d275acf4ac85d226952d752b1489a1303b55f489e44a7a4e53cae965915e5ae244950ee6796e5a96489a4e71dccf54b21)
(br 164
(k 7 11 0x8a92a5a9246b9ea3620cc5d4a8922a3d4929914aa12aaba97d555b116193ac62654b758ba1a5d62a9113db19864b69e7589d4f44cd53bac564e1ee17689beaab177a8b2c56b2c10bb4073ab2aaa353692449e9124ce062e2eb81132918a8ceaab2718148bae36d1)
(br 76
(k 8 13 0x644a1625692f241889de5e66be0445d15bca44274b13de2e224a107d58a7b893021e781a5de42767b6989bd450b126272222b13163074def34520e4ce260f357de62b5912735f5231d4f22f2b22a8bd6e8a27448d1361925ea266aba7eb5275515288192e93afc5cca357926c329e6bad5220aeabcb330c92f533adcb522fdea9125693a971224481a667262a2be2f45266a5a2e91bd49994f918918ba96f22bcf507a5a93a5f38c24eb2b1e0630d3348c91a0f27579137a9242be2b5104bafcb11aeb581881c9d154355e91acc0422e9f57942d48c140457c1d37a2883e04c17a991237754f5221d7a951460bd4cea7aaae0433c9d1955e91c487d0a5a74c18ba4ef5b49272d26092313436b2d1)
(br 172
(k 8 12 0x24eaf11a9d24ea513e86ad45a8269ea9d254922ecb548a0433f3a19f07aa92722a93d7c49f3248b3c8780ac421d5f83899a743debe43ac499abb3d8986bc1d430f3577033d2eab2de62ac1081304499022bc9328cfab115e9d25a658bb57a462657c19e9d2c5777f40491a4f5583a1ad12ba8a93f515335742dd3a5a92465b72b2a46262eacea746b9249193883c9c3cdaf15155819ea96c4d8213dc09824b52313435a289)
(k 8 14 0x89a4435c50a467a174b11032ea46ab812c3452063dd3d1ef558b9914f55589bd49ea368ba267592d20696dd5550b2146a99752246d173eb5c73922ebc092da28a2afaaac4c3cefe3ba7b177ade420f272f27dc0a8a0590867abcc5c10af29ec4deb692c2a8b526a52255448d75517a848c4d0d52c04514a2ea7022852d156cb48848b2d2d758274c7c08774f58248c5c4b576a5c4dea122cb122932842c781304918b89130626f5c4875ac3451d6939f449d2d89858aecc70afa0f675da74c18bbd6d2d1))))))
(br 164
(br 104
(br 138
(k 7 12 0x1d76324e619d74b28651cdc324f240879125220f2a11b677a44aa132609422fd22792024890444e44fb4511f549124c9423ac5d9a4048729d2245989f57a6461a84fa2fcc92245511236d32509f68a1df4b0ab51cdd23a918333e4e3dd2713264abe761635dcedd66b5916849db6ca32fee64ec6dc9cc33aebe1426922499326d3812965192747dc658ca1cad477799eb9)
(br 141
(k 7 12 0x9b28ab92aaf5244515721776750dea3cc9175e84979dea3b02605d63dcef2deeb30ec6186f30f653aec8fb244a91291a2de49d927c0857ae32b324bba28b1a8e834acbb7a94b19ec3a2f270cf24aed229d302605d63aec63cc33ef64499639e4c64e045caee8a19e913cc36d5ec90b957aee775109ba97d1488eb244c90919398675e14e4b2375c09790d76747c67acd733d)
(k 8 16 0x53c7aa562452b3d6ca5a54b9e95580853bd52b316509673d17e67a74a58a7aac074655467dce6652c67dce9e23c52e0230d7664d9c64a84c39652df8199d560f2705be1555a584ed5d4b53d273265bacf63d2a5a2ca4ec9c9e93b572c74bb48b1d9489112b295523cb34ebd4ba975e489db49f75258d792c693c041427d2048224a74a58a1939012969dd4dd458cf330e9655667b11125c5794ecb52212269324991ea75a243dccfa5a4e1eca79993330d4f49cebab85548a74a5986a79d77912252e0264991ba957c2cf7021e6f71b6798a7b6cbfad96350deebb16593a5a13661a3461dfefb3333e8a684b4a8b652977915ec0cf5731715585a0e33cbf20e85aed2251458d56599dd3d24f0713753c2dd619f1717683c055e55d271221e53aa8cb471aa755302a2df58633c5fa7b1725e5fc1d731f)))
(br 100
(br 168
(k 6 9 0xbb9bd3c9e9325153b538a2a9c99bc8bb6189da5c59e04bb99c6c4de8a30c994893741d7315266a28d7bb9032ee9e7b899d14619734f5f94fb3a7b1f)
(br 128
(k 7 11 0x2ea9d04ab2b0abad14f52949391249d75ac90b2ea2bd2e61c5d1fa2b04368aa514a54e88923f5923f4560840d14f5294639916353d3b086b08ef458b8c38f89b30e2a14a7f22461a764e790bf3de663de8a0ca772369658d4553eae52e7a22e83dcd5f4de2a29eaf2945197ec38f9b126452b624cafc4694a50932a33de4f81)
(k 8 15 0x1453ac3dc778bbd4a2ab2515136523649cc38f91b49c5fc7f0242d1faca749b91fac89d2649ba3703152d2ac81a53a46de7033d132288f23eac246ef253d331947d3221ef1747f03794490b11677c6c52cbb584c195a0e9bc5cbe93e8b9df1f4e959296afaf391296b9abf712be57d37bc8654ce062a46d1732315236afe6432af3819ea44585122671b26661c7c7b818adca9208f3174e848e44a2907acdc44c91f4dd467be062a58581234c0ab248a767a810fa5288bccd1f0f74cd1fa28a43de2e3dd3393a3e7d4e8999ef1728aa7c7ef2244d4937a292214937bc95461852bca762a0c3bce04b92967aa1)))
(br 147
(k 8 15 0x3037555d6156c5f99f55d9c304a155a7635d337313e5fd2c4c91f559e7552c22ceb62feaeb38b2aeaa5604b3a544d9572f16665afee62b6bf3cd2baf8b32bef319f63a58c1264911eea58bfb3e06ab17216868f32c785586be51575606fa24581aaa9617f032cef325e4a97ed78b8a32fc285ae659c77352c3ceb35599b0c738bf32e062777357c952fd4b6b94b1976779867c0ce786859b9c59bce2a166b512b79a9cc38f84bf4ac78b532d3ac383e1c7999642c8aa168fc588ba1683a2c83df4b76b8c732c85e2c85b5d4219f032ecc338e1a45cf357cc4d2c83df6ce183518995f9eeb3df63f4f)
(br 143
(k 7 11 0x515976a50713b5a9dc31efac3d3ca896ebf0a12668ac0899d3d3b488d4a765bd64bf59ebeaab0c5face7b945604a2a8433e9e9da46faaaa6eaf09994e619334513348b02a8d3d3bbe94554557af9454ee6ea5)
(k 8 14 0x5fdcd8730e26702bbbd44f95f3b2869d8f75bece17e9160eb656e9e34e6e13bb3ab6971334ed22bbc396b50d5bafd144ed7661aea5f8244c15dcdd5fa28bfdbcbb99d8c4f86bb0e9e2d4b330c6b8c39791e4feacee122bb0bf61b4c6b986c1468c2d3cb3ad6c2e0460c815ccc35ddaf759e8992d49d97663a959f4b1224c982ccaee22499c08993045da94af30e8a30ec656c59d877318b59d874ba7d5c2cd3e67834a748d1174e96a892042ecbf4e84fcf4775aa4451a85ae45ca1a2f5f22f4b618a122e83dcc27a918bd7c81a8641e773757c545155e4894f859432cd3b17d4de8aaf176a5b0c58f3248a962f2b)))))
(br 168
(br 104
(br 92
(k 8 14 0x43cef10f8fb8c85a1e4354f2b240abf37799c6bb2564fa0e77bac23c478c471124fa4c8eb1d789564f2af37244b1243eb261c7f56d02b50c342e1e33c28e1633ca78dc7c186c15163f0f7985392b57c7dd643d1b2371f77a4427caf8f9de43de6c910b20f5f5f499a76859c70f8f85d6bf1f56c75a773d8d8cec7d5b9690b4353d95dc4a58e23ad22685892c5121dea32ec914091a3ac8f95f4f4ecfa4ed6b55)
(br 100
(k 8 14 0x7120443cd628cab8fa24638c744902a117655994322610c4798d8c8a7abb0aa3ca5e3e8d065579562af5223fa9bb91f1deebb188faecab11f2a91f32abe7623ec30caafa78a9e44791768d17e5595e657aa4446d1f5dd6375858abc57ea43dd5e919d8c33acafa78c88f258c6c5f9631f7a9f4aaa6e4ce3e968c3b192347d157589ba0e8fa447d9d8c3c8c79957c3b3ab8c7d15a7e0441e462bceb25cab922bb0f6539235d8f8b1246435912b4ccc3176af879932ecc9b0215ef75dc7cbccde3628495b6c9bbae2b45)
(k 8 11 0x91091a7b0ceb2ba1231fc49831ed62f522ab8963450b175a76256b17a92b46c50c568b690eb246879cede25a97adf0f4352e21e86d3d37a588fb0c58bd487962afaed648aa36b4ab20b1bcad27d1071971fc4a45451e7597590f0ae83c7c4e922aac6c5d91fc4963790b18da1f691e64b52f87d65ea890c7b1a9e53d794894f5e70247d2ba28b7b02aec7d2d2c723ac9362cdbd2f38122b4515691565d6405591c4910f29513e8095d878f74894f516f220287c8eb243ed27d10fac8f73049da9e759e4493e87ba1ecf489955e99)))
(br 128
(br 76
(k 7 14 0xbf2ccac97ef342d330d34a95951881a1eafd64915157ec307b2aeb22ade6998f79dabc859e69995981a94528ab618ab57a1f2f2ba56c56e0634edeaec7c97d8cac922af8a367d3d862946189d57d64c99dc8c2776b2ad3d56d4f6192f58c4d9174f11faccecc394f4ed155f152c6a794f4894f5290321eaf29457b268b2b)
(k 8 13 0x186b1a8a7a85aa44a3b928b711ea9d8c34693b5a861a549d2d50230c3e895aeabcb548d649592b47d4a47dae1430f2cf1f7a82d51f52cec3cd4e3ce9e9989d2d62a97b5c4cc4ad763ef5aca2432246a84a7c2e56322a1234898f92347f024bd1f0f78fbd443d866bd8c90cec6d89d1b67ba84893b8484923cabd1a35d2f4aeff4f3e91f10b95a3ef510f61d8c95a4631e3f4f10b958a391a3f3b52891a3e7d1ea3dcfa8d14a4e9e43e91f529c44ecd74ea048f9ea9da26b20a7a66a52be1f2b0bf61a66a7c7c61c568ac9))
(k 8 16 0x5a4bcd647595f33deab484f9c579246b2b1052d3d86624b17aad2a113741c6241cb53887d1c54a4689f35d423acf5d08bb3ccd71373d46d5d96a71106b211f8da16a328ed323e4dd0730aec85a0eb5408bfa7c9ba3e33e9f470dabb588c34cc83a7cb1bbc6b9d67ae84a79eab189ea6f3b53dae3d45a91f519848f9af3dd4b328112d2bacede63e22d4f47d079bd6447ec6a38ba47cda1569dbbcfab14887aab36736a6196b2d72d5f73a5757dbcc7c759aeb1a773d296615875cd4b8194b85d3ee23bd7758ceb35c206c65c4cfa7c0c6b94f8fc2eaab911f618b9ae93d47e6623ec357533186aea66d7bb8b94dc5290b5ccf6c61723e94f371731f9d91f4dc9bae6b22c461a44839de8f9f457e0e77d8485a3e2bcc34894aa12ba3e8a152e44b8907af90e9dae69ec9)))
(br 128
(br 172
(br 76
(br 72
(k 6 11 0x3e91e4db0c5195ecf34c28e4ed725e30e2adb14e5595ed10779d92f48d158192349d15578ab1a73b8fa7c28c975f8af6186bee56b0d)
(br 60
(k 7 11 0x41cf7085e655787cbcaba7630d6f398a7b0e0630e9630c44d5e61d9457946f516269aec8c2f93bb793b4b861dad0b1a73baec7c1a6ba409362bb130d64b9dd5e33d1f41d871516686aae0d76b56c9b57820f7b57b3e7618ea32b69db0e3f27)
(k 8 14 0x3bcec5ac0c5a9a71f0538b4b249d1f3eabc5798e6916649c97579621656a4d15e4ebd46ba5e44d3b206af30e4612f0f1073cebb6712e34ebb3b8f9030f73eabc1ed5781d941c8ca2cb4abaa8bb918e69938c35e5852064598e6923ea1a9fb98ab0428dae1464ebd426f5d89a9eaf103579373b16aa529e4ce0ec3918574c3b5c3cc5a16b5af7670d34a8d35987325d3f3b8f91f16b53f8a7b23e38dc16478a6513bb9a9e2d6af1c73b9ee0c3ce3ea72ce8fa7a47e9f579394329f8515e4d98626e9f7924630e1f3d8ae04718ca28cd32c8e2164da38d3a2956a19447d5e4b9c481352c9a1e6d0e240ad442cbe36e1e205c69d0c85a95658c0cd4c7c58d2f31cfa3291f6756500962af1a64b93af52492757c8a8c39190393e4c91b8c93a2c85955b595599955a7c3d8399)))
(br 68
(k 8 15 0x40c1f522c1aaf271e655c548fa2a3ce4e4549d9e727b5a9c7999e21cf324fa5455812289d1e491148af9e667c9c6bc551635d2753818cf3cca749113a53b1c4e992b71a6b11b663b04fb4f1ae9d8d73033b868d7638d722c8131c89a7628daf03b586bc0cc7a7ad49392e44c9b28af560855deb1f2264dc9f0244c65c9d22d11ea27dae3d4aa11adb3449524e7a9af9f35838e4e6667b5f23f4d24e3ea3e6baac6bb3a1aec11b78758cd3c0ceee657cf3125021af15123274bcccaf99e55a7650cd4b23674ce2631c81b04b114e950aa9996ad48b5c8c4c5ab5e3e2ac9b08d6096ad78a88f1231f0959ea9ed726e71d9e4f5d)
(br 100
(k 8 15 0x5994e4d92e4ec9d90e2a8f27d133c08f3792435d5785520479518599367d267792468fa4293d75828d2764393b21ce2408da665213043ba4eaf3eac431d0322cd23cd0230cf208761e4ea720e4db0c93ae2ccb121e727b0893e0722d4d3c27e4ea9cccfa29c6bd3d33102c333a492aaaf95679e64521152ce04ce915c092479bc9213063daae7968a749d899d9d3b8f87d93871cc86f22c8fa4ec313e59cccf21e4625a50eebfe14d23c9144b93a3c9f642a5)
(br 60
(k 8 12 0x2ccb727431d86a504ea8d8627c692f2a52755e911275794d11555d6e69cee6649c8107e9d90eb7116bf0facfa78f51a4999b44d93b49d462dccf579f6bab12be79a76246c344c9bdc87b27dea137330931fd5e7d2268b1c6c34688b30c9f28d224cc8b2bea68af9d90e7d58b0411f61a8c49c97678cf0b4692a8caaf488ab9272aabc97588a32dc33d574edc66dabd2a4ecb79cc9dd2d2723e974eb4457ee618f03408f30c565ae95d0aab9abb4f578f319e79dcc8fe7c43a04188f3b2d764e6756510e8113e916192747c57b92c8ae31520640c6226ae25cd615c73b21102818c14f88159e94306ce5c46230503b2d7676b5)
(br 52
(k 8 14 0x4ce4210f215b86198f2153a74638454ea94d1136528da4b9a61b55e49d3329a9d90f4f4e9330d686a2ca7248a7dfc9d9dd3d22a9b09d69a2b1315e4b93b2709d9da9702b10fa24e61aac5596e9b266619161f55d81abd1a206590776d98e2c4ab819f431dea6b91f61de53ac10db5792a58982d483b8d79391b85d2961d08a723ec3c48f34cc90a2a8b29c8192a5293ac3bc82acbf4594e40cdb61a745208b57c0c36caab11a630d5e95ae89b2ac438ca4aabda291)
(br 64
(k 6 9 0x2d4552aace9ea9d0455289a7a86bad46194e9dce87aa74b5aac841866ba7d6a21c4d3d53a3d52a4913a528a56188ae15915d56a41c5a94e619dc5194e5ab473a206cf14b3b21eca91)
(k 8 13 0x15e89dcc53e24839038f90397b0c518a399916539ac5ee3e28d534f6275d1e643c9cb50420b6f25a8379f48a9d0cf62471d74fa43853a1e4e28ccf49c4790e771063e926479c499a7493a26955781e88b189827d1134851657a544cf06aba75ea49c2749518e647a8632152ac430f0a22f3249f226659130ac8a577222a8b326b39173314a6ba9c87916b3b0ef229c32ccf588fc44d27589544a93ac33e861a34998bb5389d61a943e93a52ac4521aea52bc9e93b3b841a94af45c0c3b8a545c34af91330d9e27a8b59de635e769f5a9030aa36a7c819134fad449e06b115e518e7538c88c47258a56ba910aa28c519544f871ced5eb53e91a2349389f8315e93d5ca74e89f2e69d1464eb0c3b88765c9c33d76ae8cf93abd22d1)))))))
(br 76
(br 192
(br 204
(k 7 12 0x4cc32d74aaa8650d876315e28d0b61d3c89a2ed7059b051a31d2a31d3b27019104ca1948d248d31c4c13693d58d5749d3af52c62bf73a3aae5cea628e61dac91b6c9ba7871aac9b246db28cb1aa9f4a99535ed0b8f9134568645da95e45acdbafe169f4527a53e4693a9420c9da7a7a58eaa1473389867d3cb1b0e460c70327e3e22c67a7e4e91)
(k 8 15 0x6ba9e30e762547d508f7275eb4b1a9a7aab632963d457b5e6e4dd679d887a6f3d197d8d569f5d2aab1a7630e9f571424994b55c36d75ea44d636194b58d575767633d733535d30e9f23103b197f28e9da9fa967435ef685a7755ae96babc7cb3ae6a3aae53c8facea7d74a5a8e53d1fabdd752ce887cec50d2d472ce6b9434f2eb579e8f32bd8711f6093a57b8a7b15eb1d5c79b16bea9c6ba46ab271679d8b7cecb3d8d27a3aae49d3ba9c543091a518c32941374f3b91a67abc6093af508d6092e6998ea18b94b286f558c2bcd8bd6ba58d33b996b42ca361d3e4659c63a84579ea6b8cf3592ea39577b1a6b1c2c99dae3e30c61d4d451374f8ade430493a8cda28cc71828d24e49f12d4a74820f73b91a93abc971eec724e9d3e8af1275798e7d1828d22a8fa4e9da289728c8f8f7938f48fa4693a754ac9))
(br 188
(k 8 13 0x52ecaaac5c22f555f9170f17729eab232aa1dca35fe9652ca5d35553c835a8c9d25cc21622948ec441cadbde462177b12a59d6cab8f867abc978bd7499ac6c990f5c6de2b71f45eba43d174be64519832449bc3e5e12eaf13b0307733d5e7a8fa46d962e33d3717e63966286e69bd6c9bc2c246fa9baae3e30c898ee60922af8ad14a5ac6a79ae53cd73e88b8a18aa3eaf29e8fb0c61b321911f579a64e9246b9868a2b68f9e49d12e6993a4913a617a9030e23d4ca4693abf1465155e47d3ac32c4b548ea460c9e594f5329173d94e25c3929e7ab064f1867a9944ce3e8ba467b3c9454cc4ec5d23cc8db33cb51b645b0d22a5)
(k 7 10 0x28c6e4dac1146608f24e8c146d14234b33c9f44b9464e92b47d9d594f2a50fa4ad1f7a94b892caad9aea7ac61874f35f5228485c7c619ae19186ae98391a2829cca45c953e8dac10b20ca75ea2d49d21a39ade4b9e54b99)))
(br 100
(br 188
(k 8 13 0x1b645a8c971e449093a902aa8c973098253c9b3d493810921244a0feaf3c97d5cd4bc8d143e981899a90aa3ee069e1c47d2266da2ac40ee4b8a763e6492308a5e44a5a67815158206953a2b8110e45913ba95d2e74530653a2b81c8984aa267812bca346a8435e66879911e62a29e2e30e3e54ca79af3352ca79ae61d8c8fd17022eb1317fa7a9a56d63a2924348fa79d4a7448e969f89d99917a28552746129f2347f0228a5f3076722cf2a5)
(br 192
(br 82
(k 7 10 0x5909b5d95e49d4f639a465312b98d66198710e45c5d4f6392e1673351984a991f323b92eb89a7a8a5152731ca314297309851644b9c489229549d93b6658309f9da9c9dd5e2e1573b9189ddc463d163e4f48918e6116259eeaa29f64e9d)
(br 78
(k 7 12 0x2266111330dc450cc361083b0cc34d08dd8927309a24124e53d33898a72fc8f61933175d4b134f2064598f4d306c4d4c89d2f6230c90ee5890f6c192753927abd84638ef7135a5c70b3d229a435c9b448d749c5fb0cc222f4f4dca9c7f626a5a3450f64cca3a8b9923ea723f57bf8d70f713308af2269b35cee4cd8355d891aea2e66a61048744cf72c4a7a6f7510e1ee267b8e758d84899ee58d164e7d)
(k 8 12 0x4b9264d9542a9571dd27579827d09ea9ac17a8873d4da35c8710e29e8a29e9af521a9b2a855304c725cfa89116389120db3b8f74b98fa91c489ae8db14ec729aa325c0b547a92baa6aeb8930893b33910ee29e4eaf1171374f27aae53b1c3de42973ea8449d4e4f93628a6d16553545249f450862484da3dd3d24d755e224a11ee51516610c2449b546092af092f74b8b325cc4a84c8b5ae4955c4ec493945cc841c4d74579664d9f5828d)))
(br 176
(k 8 14 0x155828d0a23488f30957608b73ca7489a249da2644cf75d59193f242ed3a588c251d875ad4f60e24589ee6b95554e26556c655db95969f990cc9e43c9f56246bd45891a053c9e42d71628f4e88913b57a4eb126e5fe2e958b16646116e589e64e9d3e8b17aea48793f22f5711659ccc63967273091753cc31876f22e9721a59c9cf24ec3e944939e45d8ee2ec47c9d1639d8e6990a9460999bf8bf468cc95e61c3e564cc7b316b39672b666261ce9d2ce479667914a4e88f3ce644e8e7ccb064f45)
(k 8 13 0x2849ea9a8d14ba6a745ad3668a9e4dd91ba8af284b11439113715ea12c69f7514fc8d37527d14fc4a7a22693a9f9118621d83a7e26eaa515e588771848d508412961d2266127652e9e52e2721082794e83094658b22cca8418a35ea2aaa3a97130f290ceca5d8c6676a2ff99aa9b9287234f3d42bd425893b2423c8c2bfd3d3ba93e8235755093a6111a5d53a1b5623115e5887d4e9e4518fa468c34e89d664622c49d3c95d0fa4e91bb960e44284b3ae69d06214a3772284d88c479d4e168a274556e418e644588b5d9174b94644c9dc5d1f4e984999636191323ec3a79132871747e8a25c9d28e767914b89ac65cc4b9775f2274ba7881a74819ee972eca39dc854b71))))
(br 68
(k 8 14 0x63a267d20668a449b13a50bd4554a13e9a25d1828d2baa696a4e92a4524e8fa94a789b156919389126c63a8626284a7a74956b94a6924e7a9424a93db58bf31c7d1169e68863a8495ae99d20668cf420d556a51103aea968a8a3aafa91836514fd4d74b39433d22f559389eaab5d22a9b20f27296762445525ca3305eab10fa26f02528cb2ab034889159d5524d03898c12d7a524f8111349f035d9d96b5754f122577031728eabc55af61)
(k 8 14 0x2bcbf2d4aeac451d5d589335bc8fd74974555f4f22eb1b7234b0c5893a52d2252ec6244575625fc8d348b148abc349a248b0e9fa9122508145214fd3381ade4babe9e58c9161a94aab4a0fac7294d2664aae9468895509235d1a434d4221d089d13e52a44a20ee088b250d7436ce33b99e7d0e6a53049719ea322eaaa7562f50b7a696f43e5e1ec46afe67e0d990cf5793a9118657b4e2e244a530d7b0c7509a2738cfb9a6f5b17e68b2e3e2bc9d06957a4457a862b45)))))
(br 100
(br 158
(k 8 14 0x9b2042bd528d03a2091330d422c415ea7b890459228a5dc4b8aeb61624529d162308612691330d422c8ca2baa13451a0fe9b0f639a9c771528129e6134440994618afae9a28d20e04b08db3bc2d207521dc9347ca1309891e5a2584d128453a047914e5f9851a02230abb9115614ea48ba6653d84ca910a7579762047915d578ef8fa44cab90651651e5f9815993b538a35c841d4ec7508a9184791adc0b326914359e2e53987690a7309523c9912e70b7122857a9cbb2c4f70a7d48b329cb25c9431b1ae93c1c5fd1e5fa9e8f8c750c2ebaa5)
(br 88
(k 7 12 0x1992868fa9e4dd4fc4d7452d7dd494253d737117268d64899815643b9f55e23ee09a54a069276914e8fba9148b4ab27d6894241d37266ef26ee75ce1468a66ac8b9a7a4e05f28473991438b88f285ee93e0c59d438b96799a46260d189a86a7d1ca1ccdde226f709160e27479bd8453c93ccf526a4614880e86aac923612e4da1de9ba3eeb23f270724ccf62bcb948c4cfb55)
(k 8 14 0x910b9489438133375142c092371137c085488f8a523a9286e2b48a92e429ace14509752bb714895d5ce444894a1dc8f26eee2a733c09336b8d1ac8aaac31757c87266a3d369e10f4f4ce4e216a3b0c1c8bb48c5c3e96148ab2d10817ba162beb9e668f4f167d49a229fa95647b6644793e91b0959705a91161ed6f6115ea1aacce2653d470b7c0afab88d12777f1870a44d0740ec3337797d26668a9e29ed8a84d381053964898ab93a84d1c09f4d49423472234702910fa4885cf5b910c2d889168e17026454b4d0a73b97e61c612de14a347714aa3a7dc4e094f674bdb4f55d49a3598f8245771724ea70abaecfa48ab2d11475d9ee8ad3e6e9d)))
(br 92
(br 88
(k 7 12 0x1035ec8b9748190e8b99e33f3245ccfbcd3c6994628d4a1e4fa23e9728cda83061528fa102971029b28cdabb12e4ed171a237a2e791744551637a2e6d1ce455d67d5786d5d845c0c77c55469f27e9ba26bd979a79795ecccaf34fa38ef39ceb28d3e2b2bcdec9f2e6afa974fb88815e477984ba116c082aa2e5b7923e23f81bcab35d33a53ef261368d30ab7797d671d677a2caccecfa91)
(br 158
(br 184
(k 7 12 0x53d47316509663d6ce58daf4b22e33cbb898bb83d7c5791a5ad546b93e5753f2bb4fb99635754f4febe27e5d2d6abb909da9c57b3cbb8b861b3ca7c39634ed81b591b44c2bd9e5dc5d07aeda4a38a733cbb8b95f999035bf0e1c7030b5aae056f11671aee9f990917a8a7349915094f16b5daa8b1c0caf29ee72870b79)
(k 8 13 0x4ec4f99948d8c2455681bcc4891a2456b551371752250b5c38d3e5491f3d46bee427c5d81a3e7ade522574aeda4c3a07b91eb794688d2066bee4313d54a344a909f2f892b39795d4ba29d1a91021dc9eaa51ce847194e2fca72bde639c73d1c45bcd55418a56b8739aea923645a9576690a33cc69aeca798746ebad71af55c889baec9f2a673a6ed7146294c248ce75a96454dae91a6e911a755c094d1af5d065236ba913468babb55d08aeb0f752bec3d8447d76575ae234b5aae4461dce33d4da598b41d615d66e1a62e9144d236ab81d485a85375175afea42f8f545a442294f1156b55cc8819cf4359c7993e5dacc53a2eaeb5c24ea7c3873d0ca1b58a127e2e16b81ae9641768fc59422ed6639ece30ca717717575afa910358d1335f1641d56d281))
(br 138
(k 7 12 0x48abca9c0ca155c9baaf752c6a9a9ec894f54d57b0d74abda451f520c5b95d522605a917675ee4d4af3752a6a5b236910e84539267991f41849aa4a16b8a72a4b0a35766930255f2229f91ae8b1c0ec22af6122791b49910fb993235d2ae50b23692c9a16455d16381d852281048bbcd7a1a0e35e9e53c838d7b9a4c9fabd1fbc8abd7d736a450d4f77a46c359)
(k 8 13 0xbd96b4733a83a2771185a3dd489d3475a4e1ccb5b1a6e898489b5eb552ba616c6ab99d26f5da98eb6169a44c8b1767594644ce35ad8c7ab4eabb9226aa8a57ada454822d531323f6319eb3d3ee219e4f1ecb8996b214e690bb249528d0927d10869565a2508e73d4b1aa6a58b5a3d75750fa5ad54bd96aa58bb35e9e29c421e48fa878a1b47d2d6aa690a5285ea47ceb3d6ee27fa72aa9fe457b898698ba5aaf743b18cf5554735c67a44bba7dc4c21e7132d7632c73f2c7530cf38d0bb18d74de2755216afa2e2ed0b67d3c19d5f45e8e22e83aa84b91f175d8936b91312647d8de6692c658ea6a58b52ef9d3d68e5dd633d6d251ca9d8eea2fcd138c48bd6aba11ae554b3a4556093a959ebe35d556787d0e2a533a9179d647379))))
(br 84
(br 72
(k 8 12 0xa47162424e26b51376b91f40e264b51b3ddea157135a82f9477b85f59e5a8daec4794e4a8f747ca76587729d9eaf08f28626b51cde444cac9756a49d1f44c9bbdc8b5d846d74d10d627c8d5d94ecb14ecf57c548b84cd796b99e8b2469bbdc6b94f1b5d9791556d8596bea4388b25097459d1f26ed7d48d7bc9956a29c839aec493329c6f35f5235ece9daeca7a4e9db02cf57cf44a9966796a1484aa3c9ea0f670cb33d2ba9566c24cc85c5cb893329ebe5593d1de2ecb226cf2d6f2b1)
(br 82
(k 7 12 0x1ae799844193f3d2c43ce2e99a74684c219ed727e7a650d723cb32668b8e6f219e49b5d4727c40d168d93345d5ebb9e8b350cb1a0c9f1133aef2164279c75241ec3475894f0b21cc5c4f4b2b894b20f4fd4ab3334ee0c5992a0e2bb4183796e5aa0c4a996bba382c9c53e275e67b13a22f6929e7a9336bea67a45d590f538ea48bd856357)
(br 172
(k 7 11 0x79bacaf1e6f535c3691a688cf1944f3893434483cccb5c1aae0af3daaebb349eab11ae1eb4f458711648fbd4416883d5764f9e67b0d783e0d579994e9d14fd494f2d4e25cc38baca7abca191fa7b5ef250ec315)
(br 192
(k 8 12 0x89a6e8fac4389422ca7460d61165763acaf418ab94ea1165af3d09db08508b268d1c50ac2d79ee2455585588a74e8539a28f1af6f2ba68abe7b6907b41832cf6af26e8e79853a0cf3758eb22eafa784da9e9ee0c9e994a76bde460c7b55ca716f333453a2bc5ad1c60d57aaa969bb5e7a2748face53daf3dc49045c4814e895588812c67a2e33dc489d0614eac41c4a129ee21082ca55633db495d4f410e844aac6f2f5)
(k 8 15 0x26c31e26af099a75d621e261263292ad108432ae6379c55e23d36bb13b5791f758af1eeb736cc789a0c2ecb58fa6ef3133bba4ea785bcccb5898a7c54f79b89d8f8c70c240aec8994b99adc8fa9eb59eb5cb896216561297719e8b1a0cd727cf31ae798c7308f2368b9c4d715853d4a91746e0c348b2b089a309831172ceb67a651e63448b45f4e1e68db997723f632e28bd3cde519ec8fa7a53d1f4f62e266bb51c9f83a9ef2554236aaa5de4389a2c8869686f245ca7b895551d57b0a748b9a2999374aac4379ae27caf45a6646d0753cf7520c24ad747b86593f478994783b4435e7a35c9f2aebb4e855626b1a866f4fdee27c9558c5c9ba7a4de2e83a9ed2f5)))))
(br 172
(k 8 14 0x2ce912342e27db08b5388711f6f23cc439e6b8f6471133ec8e38520e81d545da0e4cce381de4b29d1730c5c12c85a9a4e22446ba74619e4578f3619ae69bc8910d279b0c543de26a1899c4d1529ece9eabcdfc8aa0e34d1589dc44591f5a899c4ec644ee2794f8b510e7d29445a66f508fa6e71a7913ce94f4cdea2874f4cec254ef2695d8af3ad270cf999733be9e5ac4c5dc2eaa4ed85554ceaaa1a4899d79d23f5514ea41496a0a489a76ce9f4f3610a7e25733bc8fd762675de522b1079d9d22348f33c87926983176910915dc1cc2aab0b20e859e53a107630d2bb55562d1)
(k 8 16 0x1229d25424d614a8959eb044f5634f95f33e8e12ea5a74489f6aab107a4f9e69eaaac48d258a8451d7fa7a961a6aa27a38e9ec31e648c4cf550903123133ac9eaaaf558ea43ea5a51dea47cf730c5d67a58c4cf550a943d6f244ece44cf5aa8a1885b4e271710e8ba4e9dad46a4a589a7a7ad757616ad494b1327b3b1764bbd5062c41f5794ebd58230c5a95e2d70252c4c89c9c83bd429dee3dca79e830d138baf33d3dd0b4e8ab8c3a1e062ad704795f3d9d91534c5aea4a58993d2c5ea8310b29d6a3d6f249d133d53a30ca1a26b58abcd4244c639d693987813d49d9ea456c6aaa0c26c612d4fa468ab94e614aaec4a942f36888318679857c4d06a1106d11060f726ac4a14f9f42ba40e2e9f0fa8358bd44193e2267ade53d50a94f369)))))))))))
(br 160
(br 139
(br 132
(br 163
(k 8 12 0x2ba8917e5aa642ea443dd765a867c4cf75baa4ad97e1525ab6ceb34d0b57186485a61276d92b7ba247ba64d0a442ddb6a942d243dccf5b8f733d5631d4a304c73ad4e524953244ab047ba6e4d99e915dbd44e94a1b69d294b2294e234ccf21a90df46d99e69e5c6d99e5f176759b6619a749488d734c9d33c41d7e4392aa713647bdd321d5653dca7122c5608991c46b98e679eec510f650b236c952897d908e29d54abc2c6bb33cb8ad221ecb0db3ab612a9f16eaf16ebf958db3acd3a7895e34cedb462dd6932d)
(br 103
(k 6 13 0x25e5f9ee639a61ef494e84bd565392f0d20469d256a34d8a891ee408bf3794a992ba908de13abb408d30bb30cd33597f6723cc552a44ada668ca6ea58bb9795b8984dc4deea9)
(br 98
(k 8 15 0x42a644f93a5d95e52a444be1a32cc1a14a9abe260bfa7cb4a7b2ca996f492465bd4fa9abe562bccba1bdcb0aaa5f555a48a2aaa859d89d27e4faa452a444aa9289659576acb0a9295dfd539687ba5e4b49d5357ccc7593b524ee6582ae9db6cc94288f65dfc6595f950af61966773389d30436cd743aa45396699268a7a5ef735c488d4609224c9dcb3d4d369bd6c5f4de4355d919750b2675289f8d74fefe37a468512e6993a7749d32275821650d10a3b9975d525123ac25d5d95a26f70debeb5d5365)
(br 123
(k 7 11 0xbb2d4c93044ea642fc9f95a24549226489f2fca9abe561775b1a74f978bf32c46aa6af99c344ce025b626202b2c4f3a5cd534bc5fcce1a8f0b2cce1a32e99acab7272af89865c9d33808cb16e9f1965956f4f1965babcbf95d9c93a6632cbf868854ecafa66cb122af898609129d7a8bf69c5fb2c5fb5e91ade57550c7304b56d8f529f3b5244e73e4dabd7669854a9454b259743)
(br 153
(k 8 13 0x2d44cb4c36a92b88713055216a5bb6c4cacc5baa48220e9baa4915352d1924895355908d7256db4aa74738b5292a517e97a55121864bcb4e712aaf608e713adb649715252120473a2c4491edb14a6da552236c6d9d641d966b1b673a0497c6d52bb13e57a7e34e5e2bd3f152a5cbc489926089d548d72a2564ae92aba76659eadb2424ab5efe4354b4bcbf1124e9a660a552113f65aa4c2152853d448952af4694315f2b0a94299657b5e4ea7)
(k 8 14 0x29273aec1b66badcbb209554aa744aa94978d3a5ad41846395e59528aae6439e5e95dc53ac913b525b6205ce6386dd242de92414e873aecbf2dd2a524815aa241dc8d39cd75798e39d6a214af69a6439c814dd4a698c325473a955e52461a553a435491a6815aa44468814e857b6ce760845b42613128da748991b97d9552205371365a9164092a750c23ad94b795e9d48873a6e969fc8f26ebf276c1a26a1cbd1215e9589fabe5edb26ee715e9bb5e035b))))))
(br 140
(br 162
(k 7 13 0x175264b10a521cdb4087120238964816496556d47608c1224710e29d15e739966d0cb4e86239d828158e64448d32bd320c5395893351d82224992c782951020cb379129fac435902bb29e662766595e6b14a4cf5264a0497628c755c63c0c4d9aecb1765898ab39b6afa38af2545dac54b67aa44a8af808cc933c0a729d15e952a4c15d95732d3b12aaf5389d4fcaf67837a7ea90cf57ce562d1)
(br 82
(k 8 13 0x4ed9cb713f5c495ba9845bafa2ec9530a7289090aecc5ad9495b490dd666605394856da38bab32b8e05499eb2411657cf4d61ae45cf50207f45b5cafa39470d75d6425d62697ccc4f992a384135281185af3d4e97315e6b51c448ca41133bac843b8e71dcce4ee6e61113484db4fd964f5ce3ba058a1ac979022bcd6bb0d69f0af89d1c81ce59ea90ba964b8a0495434c252495c089d33d523037d5b454d96729924e5b9471165baecc2256a3dcc6f095a8e8b28e2e99cb2894fd521334f9335d993759094d08954d9672b1)
(br 122
(k 5 8 0x14e5ba744ea24c914e5d8bb29d65a3b0412b3351d4e67a64189212066667adaa6971206cab1)
(k 8 13 0xa746912c917653b045ab447395e9d9715e67aa6ac46785dc0d3b39c30c04cfba867ac433d62609b473b82815c467b46ca40d3b39d0133cb095e73c354d02ee4f99589a260d972a0eb30cc533eb680d3430692869a218ac134493ac7322643064e9dac77a9cd97527d08162862d8d75339654f4c55793d0fe67a0457c8c4f5aeb74e857a9ca385940a75a20af53a348928e2fe66ba8af9ea759217e9e8d7a3a9c9c9aecf1654f5755492ac54c8beaea9d1493467a5f68ec1044d3b3351efabab24aa15e316767399f750a3a75a25c533653ee0414e67e053924e9f93328f27c09479ca742eccf3ea55a2133c0a724f6e2a4a75922bce70afb38cf59a1a4130233e727d4c971434256269398467867abe8f39588af19e9eacc57d9d0d17652e7a6789cabcd7a38b5536d))))
(br 96
(k 8 13 0x68a85794550d22a86b24868af14ed79e8a1274b226686c4d27053d267a86b5d122770d64e043a93a30cd78a90dc09812c89d2c4309630d6482e9623b9430d448b1137ba963154c9f4588a740881254bcad2d10aa4ad751251c4aa9cf7275322549911e893dc35d12bb2ca9da489d17d4e9664213244a9cb1112adaed33112a4d1e5af524eae9a296a2a2550dbc87b9d49d4549ea2a96e04a3bd46293a51e2a457027a9649d9d6207476b8eb4ecd7c09ea89a49494342eeb6a3cb417d2fb8aba604f5a4cf4ae902b88a18695d5d69315648ab3dc3aac4c529ca49a32d43493c553291266ad99d5e68e4de2b45)
(br 104
(br 156
(k 7 11 0x16f650eb919925bd54b2aaba929ea1a6e6354d86aab8112795a862bd6589861dfd279985792eb1274b5808a7bacc328727a38bb32d033bd9f6d12b5d9275f8a72ec9ba76661764edb49bd968e2ecb50ee93abe021bc77d1d9e53d8d5962a9116328e61d9d4f058e66cb618994f77858abc80a66cb2c3659585a5b6759de67abe6f45)
(br 84
(k 6 10 0x9d4b50d0eb1bd73cc8bb1d747c4a933d29286893a97895267a44c64a8f0d0bb3d16db475a26b291229cb39499daeccf9e85ad8c57d3c27abb29ccf57ced278aa4483a564de2b45)
(br 164
(k 7 13 0x3d46f36c3d54e5da044e8eb40ad43e9029513dc0adaa11d649d3d2028aa1c7b30db6be8bb4094f3d45dbacb3a866db0e8e913026050e51cdb488bb2ddea2de762ec9ead5d6892d2c09021547d5b5424b43a9033d286d4aeb1548b242acb34e98e2d2f56055e2ac8aa5a9eabd2299)
(k 8 13 0x27c4391eaf22a3f8ee408553a8da971ee4dd815162aa112e63a344de2a5e6ea5e65a51d075553d157024ec854f52d5a49ee06da4ed134ad37a29991b67bda4aac84fa9d02eeab213a9372572d4e857e5c5f1772f9e937312bccf50d8aa442c5d67a96d0b47d3d545c490d44d271f40c592c4d144b98ec49579ea5af5cc89d31c96bd49695663962eb0854b98e4f53ac90559ee270240cdb096aed3a6387d5ac4c36d3640d0e5b45aa28fb2725a8693db69155b45a3e915a2baca5a4e9b9374ae7a51cb796bd6d212d759eabb2fc1ee9f5d97e53b245a8bf2d67a8ae25228933230e7a8a97959c8f2ce5a16696bd5273acf74b87733d274f4406caaab5249ccf4f52d7a8cf4b431a2e6424f479ee0449e8f695787b9f5815158e29c75aac3baa6938851d67a67abd2299))))
(br 144
(br 84
(k 8 11 0x30e349c933838cf9ba74539ae1ee53a85922bcb39bd8d14e6793ad7d495d1aea3dd6933d31241cef4f7529cb14a782ee9eaf16253976eb838d753d3b9b8db1b657cec29d965da92eb1ee40d5f270ce2ee369695ed79e89eaec6595ec528ecf0afaaaf2b189a4456d8a35c5dae26bee52d25ac90c25889f38da67a15f4f18eeb15ed70d7a7cb428e67d3dae53dd689dd475df6f21334eeeb3d13b9eb3c75a9e9ea6e9d06d9af3bba9de9bb1692a5)
(k 8 14 0x4545513a8a84eb5c5babc62b0caa5913a7d0a76199662a4451e7a62a94555ee629de9bce453e8e7bb221eec72aa83a6e35caf1fe7a53d3d4de929d0af1867a2669ec4c75cdd3a8d1153dd42c8937a4957020592669bea6aaa4a7430933539ee8d14e7ba84fa29a77a275b0bf2acafd484d8ceafc88ab50cf43df2255c5585231d48a750d5453976778a72ee6e14f4ecca2eabc9daee7b49488f70cae088513a4690a674dcb210a6726f2250cf45d67b4952b247bb023ea7a2746d6a4a1246aa1ee36d7948d5672b1))
(br 100
(br 156
(k 6 11 0x14f5144d578cb52cac5590dccae2244a554c4d43112b08174da54a46f22a54249d7f54d6333454a2945b08a58683149d20aa55d51486ac6db47)
(br 138
(k 6 10 0x14f277432bb37063dbd4f2be7a35d0d5266e4dcab8115e4cee240a9253cd7548a597e58cccbccbe0e4ec61d3cd7868a4ced4f13d2fe6681a86d79ba442fcbcaa66f45)
(br 158
(k 8 17 0xca14408a12c6ba492ba612e2a4857c9d37aeda440ae215f2315f334debaa489d13a5918a6baf6556ee35ece2645da372253c4697cc7508e2a929e9684599dc47788d57d743dcbb5493b4920e045d5873dc5090aafae85dcb55d4cd81b889d60692284990f72e9c465075a053a32a924154db45d93b52cc0ccd1bb88af3deba196f7274bb2c552286922bcc7274bb03196967286668ddc45d8a72c55e63d7450d2418a5dcece258aa4ce2755d524a94d9695248da66a99ba948d91b52f520be97abeba32e97aed024ec77865236a76b9ef971627b94e5f136559772f5489daec539eea90bf7b89d9ac8f5d974778bb459d45da069291)
(k 8 15 0x264a1acebce544ea947ad542754b7d2065798e215774508d1f6aabe84e976cb55ce7a29b4ba8ded554d184a6da4fa31cbbb69ea58463bd44e8da7ad547adf4638855dd17328125e9589d16e95b1c52aecc228b2f4ac52adaa68af31e8ba91885d54aa2cbca2caed37105a50f2726cc35d8589646d0643111a4ed2758da55e48d3763d745d6da5d54a6a4a5cc844bd44aeda52dd6d349142a48bb31ca9898a72a4c76b92f2854b4fd57a78af2de63aae9fd6c5794af70b157976634b154cce770d16723e0e30e269593b86a9231adae04e4af36d153452c58a15bc0a965ddc4812a4549765cd619dc342bc9f508b7b3cac5ce26959de58502868a554d3c7ad25ee5b4f5153ab21a57d75b690dbce545d9522a60e868bf95a937f54e661ae61d9d0d2e230ed32b2f22ee1a0e2b154d3cc68bfbad268f2d))))
(br 156
(k 7 11 0x1322bd6230d436d0b1285b6a3a4433cb59d8bb2d4af4896d5354258932a52ca1b7555f436d95225f54a555651326da2e64508189437d0c36da474d21b55489615e4b4f068a2646392ea115e9152a545888559434c62b2943a94893763c9bb6d47162b7a28910db42a642ec62b132258a86db5d)
(k 8 13 0xde9f486db4aebd449cd7ca9555f458d75eb992264ddae61059ae8da2aa6baed2a913521f6daa2841aed4a27452cbd2b28a2ecb52754a811b7322952a176b12549bad6ba86da42744eacaba92aa5b489d2d44edb44abd49226f7d2c6a7d1c4099e5f9869531a2eeea8aa74baafa1029db69ea24eaf274b3a7625516bb52965222554d59461a4420485246ba3dd2f5d6d36d0bada491b68c72d54a5950843db49116f3b0a10bb97a76da48b5c5b92af516acc89d1ce6da06bb2d6d22d4358aa8daed22a544d2449f527a89da2897a4695a4f675296d3d4b69eb495e45955dd48971869d7a8af34e8b992487a94b79308cf274d32d46d2047a8853d7335d0b5ccc34579475a8af52d252299))))))))
(br 145
(br 84
(br 82
(k 7 12 0x6daa681aec9996ab18b55da7cb2b024c9574718b2b13a208e72dcc235962a3ce4479b5b3a862dcc733e1a1324ace22519e89b29436450d18e5ba247bd94c2224992546126e9121a33ec2716287bb1cdb4fd2b4ec241773d2770242a126052d58cc486899ee52d6296229abac653a44cebbc8bfe4459e9ba90c0aecc0a7eeb191d7799ec843dc7ba2d094ce9a4cc8b55889bdd3223683cf483cccadbde76c9)
(br 72
(k 6 11 0x10d46c36aca2d51215f1b40e7a19eaf8ab440ab65c1d03939d64ed2729a9d99f4f579071a2af0af3796acf89c844553d5154f579079391b75845932af89b24958b2aecc24eccf628bb32ccf2d51309)
(br 87
(k 8 16 0x2333d1039ee9c8ca738d12768ccc8ca642cf438ca9c9e9626f13329c99649039c886ac53d8c9796243ccb9d1f4e108de9fb0489a069fb253927a4ec645b6d1d61c4b1464c1378c12c54e4c88f27a8513d9d956836883793f53c64314de53c844293b3d8ab41b44823cccf4ec998f31ee65242c5458de711a23446f38a744e8c132a64086422cd828d16d6495a724dd4f8a8bc9ac8f2ccc58cd14479663893244cf7b28f72ac7bceccf6284fe566d25a59256851b69fa56512aa8cc844f976959c53b0912b8c867b453b89a1a555473cf4e39c89bdcdb3ccde2bb13436b331)
(k 8 14 0xcf1265091920db42ac9996926ab9574fe77591c7451ef3118a998b727dc629d3b2874d18e992adee14e9f4e59f0923246d0740eda39ca1a9e9ec550740eb233c50919324836d12d4c99f59898cf192464c916db49fa9e4f4ae8b53e3ddde242f34e4bb67d6676314b353c9ca2b3741c67c4c6296696a728acee8a19e7b9c486a564352b26d94215eec515363a7e33e1a95a2464a569d8493d3148ca36b10db4ad8a44d0d46d629eea48dd56629b0c9558931ddee7389f9df3b2134d2654e3dd1551c55cf58e31cb72da98a8a84d346487a2dcef8c8a6a2a073b264ab2f8ab13b47adc7ba7ac71e64ca9ce631cf30f73890242d3453a647baad36eb))))
(br 156
(k 8 16 0x5140433e12912565942ce07555f60299284939458cac442522245922fb0132532594c945519589b4a39c619f6d19f6519f7dc385b99ee32cab6d1d565b54d5f65e179b3d94b3a8e97db4aba5f4dad8ef2f353a29652fb8115e2bd624e8b15adb458d163217693986bf24e97abcc72324bcefaab3e0627691067de522c0d94c09238d5162ad12aa294c3a68144b12655e6b16d249327d2fb43285a21de2fcef6998e5356d5155e9928ad115eb18c833e32992845d8cf57b444ed5eb18185fbdce31534fdee71a242fe569184a54959b62c5666386b28eadd9ca10b157d0cb3688db31cc50f57b9c6952442fd8e2fe5659a64b0b2612224ac9ea992844997667b4495ac458b26075d067d554d4e96a40d15488bcd55625559210657bdcc516e5f55ee340cbec554321)
(br 100
(br 174
(k 7 15 0x3bcc0922b6abcc32944f702b694b272368abac81bd54525649e0e132c34ecab0ef4894b1b9e8c38692730cf58085155e4d9d7374f62ba920614b3d939d67aa8b9927a3bceb1224f702b6abca59d84894b3d938ef27b0761a8a7ae249b907a18c72cd079ed64304cb31e0e29a9daeca8a9dce7582966ec74853f15e2bd3f9d881b2cadef09)
(br 134
(k 6 10 0xbf39cb7232978c54cce639cf35d880d3d3b818979ce918aabc5b94f4edcea322aa3b042948928602a3a2ac7)
(br 144
(k 7 12 0x181564a9a9e64522ace343df032d32ac08b1aaf7359e66274a52c5b5a89c1284559e74745450d473a3dc84d472375083bdf234d0af468af50829d5ef746d1341d2223689cec429434d142ab52cf416cfe609338190944d0322675c19a935291206ade0509a6849dcc44d438155ccb2670355913565e755)
(k 8 13 0x59cef2ab3f4ac3ec0c639de818efca9d49f9de95a0641cb33bd2b40f4e0f49d3072a992ce81a7e959def320e97a66629ee23699a967b4d15531ece77a569f863e0cea2ccc74fc83cacef558b33bde64ccb2aeb01455326d0b330cb75189f4e95340d2b5d8991d49f9df3b5358e3bd3f1de31cef40f067514e59a64f30f58ca5a84d37328112db6a8a5654d1eaa2d547a8faa2924ac8ab3cec264d674f6aaa6867321df7b40c9e90396a2b6722a2672a45556a6d4f021de9fa8a3be9eaf0bf81a0e77b0c8abaea213b0746d3d1539ec5522d1))))
(br 132
(br 68
(k 7 12 0x810de5fa542654dcc85f9834d4ad9c2569a55d4c8989d9eabba18f5aaa035d146759275bc8157462a55b73f14e0826d906952d5ce264ab5357e2ab4d5b89931497a26b567c344699ea9901ae8c220d0139a4e20462d750d13639a5576c71074f865c1d4e4b4cb5f86128c754ec86aad6e4ed2d32d8f2b)
(k 8 15 0x33d3b1467330cacb329d256aca945193a598e75d9865358e9521a9093e554bb4192d24caf958c885aabeab2131c9bcfcbeaba176afaa98e11aaf9596f52d5d9fe0cea275565d4954347195b62acb5d9d886a42bb27e86a4355a6b044ecab4a84ad353bb38aba992729ae74beba151ae951baafb9d2eaaeafb91041d7667b9cea33c67e459d156f54e8752accfa88cf62d5642182f513e6dc4d379f8cb304b523c32d766096aa725eaf03acbc9f4a95e5ab9ca6afe1a276558bb52e0e9f16a27e0ea720e97abc65afe56910c331e4e5bca1c9c42a4e5bd2763d9c639675329e89cfcb7caf321c563104b1d6467a156f52e1a28c62b6c6dcfc89955b9a0e5fb1c404a7739c6b313e5398e5f8e329d5f2bae883b1cd34cc73a9ce315e539825fbdc24c85aba7696b152a99))
(br 76
(br 104
(k 7 15 0x368b427b895793af55144366233cfaa29d625531639034553a4b489a073d2b298c344fc54622cc899d6c706d24c8f216024fa56af2068aa7433992328a8cf22a83a7ec6798a319e2073d4c4ea4fabc7b9d681b1e8eaae0428d8656495cec36e8e95d3c95d155e75d44a5a4e71a669e9ee8ab0428d864540ac7197b0c81b3d5e49d1521a8a80481d2c46d034ecb57e91)
(k 8 18 0xc530cb50a530aa2951a93eada7ad745a98e57c342ce269386d27586576627a8954354a103618af29d632cd8e6993a7d1a64ebd49218652d3ea218640abb034352399122454da6461a30d310c2a53d52b79081abcb5ae8af8684eb1cb336caec0c5196a1b4b52155f0d166ae92a2ce1a30cf50090249cc840abb03435221665acec83b0ea3591022a71b989452062a31244d03accf48dcc6ba4b48dcc52a18b912561ac118628d665a873a06a31de97a0ed320295b1c3aa029e98140ea2af0c334cc730aa3c14a895b0c7993e95abc95a961b192ba4a875a269d9f61a564f51ea490da86a46022b2af1a64355157a56321b495226acd74b7a96aec3662b1))
(br 68
(k 7 11 0x7aaa2811b4b52267a8eb44cf5408da4f440cf59ed66ba24481bd52a18eeb12dbcc4e1ac11ea4092a2273b09b8198f2721aa515d6da06f5c48899eb9918e955749dc36b30128a398fa33d2275832ecf0740d3d7a90d11548c9c3e9231327aeb15d9ebd712574914f52d41c31e7b0322675c36b2d1)
(br 172
(k 8 13 0x678c34aabb0315e5fc342490343522811e6b28af80a7a0932455e51c4d0d40d6a2b6a2c4c9ea6f032425f896b3c754ed5e53c1d3ad12aa5d8f53a85fc4de63d4a7abd9e9d9271d4cf1eaf315e529ea31095579249da460249cf31d4cf27b811132befaaeaab2168a62b11833a8af79a761a2ae9d53b838bb2bb3d819434f62ac1061a048d634206754ecab5d9e77533a7adf5821d64ad4424ef3156379165aaeeea156679bc7a94a8b22a93a9efb210da5ac35625f4c109dbee0415e712052a4f56d5ae542d70260d942c6a260d15a319)
(k 8 13 0x9d2d4a8b32a509d7a8639854a9513a226933d502368b52343cc79ef6eaa69f4266754eaeaf59083ea628d8683a93aa8db4a8dd462d343155f3118657d14718bb99a8ef54ab044689330423d5e609d457a1423cfa710a775a056a6357d0322bcb24112bb29f428f6754f0230ceba8db42cd143acc53a2a230d27d4951b69f430caf9e93b315152ad12ea1b481346ca14d93a76af0abb2a9aebd48af13b49d5e89a54d1b697d5d46115ec19889d1c47999e812263055e952a2d1a28cf1d47119e9d0b256d472ecea33cbb38aeb210cfcc8cf5d642811034e9475cd763052157a55ea40c93a8acf2c65da574d10d5da566117695a8f510bb4aeeabec854ab1))))))))
(br 151
(br 132
(k 8 15 0xc926567524a931d3f27e99a96176db19ec3122d396c349998a2ecc54cd9213abb15ec533d2254c84649a64ed762ec6290d4dd7691324a1a6ea990bdc6295b29cb2a7657b161a2dcb7a9eb88db34c44aecb7aecec2acee152bb2dd26314b742d949cabcbeaba5d57d488bb2ac932bd9215ebb2ad53217b8c50bb316eaaec85d72b1862edee2933373c9c2bd396d8af6b9675c53f434a999856eba54a4c699528512254abd8a12b4355d49d952d1a73b12254abd761a6c74fd9f132ae2ed5e6982649131547a4aae7715253d57525ae5f889264a953a1417d515fa4c4c9225b6662ae8e53ea2af6d857aa53375931262bf18e54d6c2ed2651cddcf1b)
(br 140
(br 122
(k 6 9 0xc72949d22453a66c9069accc25b5719ca6441a563bd3f2dab2d266649d6d5968ec12de52ee252d2725cc1275022bd2a25d2712e93dd642b1)
(br 82
(k 7 12 0x1ce42984a4a249e90d5242da690d485499d9494850d3bd0e52556c90854092a248851ded8aea591ce42a0495434c23ad279ca64a8895986fa54521ba895a050db2822a1a4098551ceac47790744cce132e71ce93176858d8b19f8e74cc7392661256994e89d956678df332655ea9)
(br 152
(k 6 10 0x6b985326096235c5bbad533b12a4c973589734ed823ad734ed52af29a59d714feeb573322049560932176629bc6ba569929d52e7)
(br 172
(k 7 11 0x152d7152ef0bb61c1d130c7689325a986eb1e677a26345d63cceba48f344cebab9dc4fe263bd13618bb3cd133bdae55dd693186698d7798a98989faa52175a14719a6898db1532118254d25e6525133cdd6af1de578f33bdae1774936cef4fe4e265d6e7)
(br 182
(k 7 14 0x1010c368d445bad74b1875b16a589525455b404625acb7dc901ce9dc5991b4da266b899324d130586931a2649528521ab89524342d1f4ee2a47d428c68c9a8a73712669caa50d49d94ad8d7182c33b8d730d2630d0b732ce28e565ce7e4a8c9977511e675ce6e246d078690d27a4fd3a2d54abc177514e6e214e2d54b9c2a67a80b8a324c12a71a2a58d676eb49)
(k 8 12 0x5c4bcc345bcee53d73498379925b9dc90a4eae2c4c93055e1d75753dcf75192304da1924c963c1408b126436b26e22af991de75d4539305a3650a8a72992a2c91074eb4486b32204ba2ece331722c11d693ac6ca2ccd75c579151649a23158249d6365a6ea461886b04d12c6760d138ac55e15eb1305ce14e61cd13aceedb162344c13badcb8963ba85dc4cc335ee61d75146cd3306ca931a285176938939648a97693ac4956886daecf335d476084a9a35130532af0a324eaf58893a9f99255824cb9cfb95))))))
(br 144
(k 8 15 0x31abaafb7955421d5f33e0e8aa1ab1057c1d3a41d0d58b44c6aaa48ab27a8839d48da74921034e98a91295422f24ea45a3492f24ea2a244f529542142a52bd795556339030e3551314b16d6baa68eb53cd749eaa206e0b22b8d5575de8b8d5479a76c8ae35d13e869de35e6f8d2569bdf4676aae08aaa9ef7c88869dc9f50915275a227693d1155188b8d5575cea5bbd4890740d155d481d56b22847be454952b242be1a1d6af838eb0cf68a66af8183ad275d96a611762eccf57c542be0e8db143acb2bcac5224e5792152d5254aa9)
(br 138
(k 8 14 0x314914e4368ccd650233248afab2b1b59868a2aa399b8a6431d0286a244493215f999c8b4ab29933aa998ac49e9314f6ba2869ed741271386de5124c5452e286de4ccd653214f3d5e41bca76b93657cc453d37bc857de6634554b04ae962baa6259d4f4c68a5142512298dd53dbc9752c436d3ea3cc444d3e41d16d228579101435a9b4af27d19db4af345245122769b3ac4fabc4f931a39374c57745081abd1b3dc8dde576915493719f4f594778c7b9875de66e3ae9f459cb449e93f40f324f5521863129ea1e342bc336586863cf6ba4dc89dc48127aa90f7499ce36ca92267727d5e50c3483a273f17e1b55d2a55f030af758bf1dca3819eed14886d9865f98e6bdcc89d3c59ca9bccde8ac9)
(br 137
(br 100
(k 7 13 0x1cc23606af077236069d28c5793a51a15271864ecab6d9e6bb27280b148daae2a58a55d775b0c730e06938b12aebb2a61a15eb12cebb9cd1c5d97f28e5a2a61a16f63162af2767333152778bb14aa9b8a573d)
(br 96
(k 6 8 0x3ec353d177790af6d858da6ba2f29181a4e991039e8bb68abb591a24c89eb46b2a29574ec9934662a9)
(k 8 15 0x1b79943481a1a9118e13b9915e4ed650a1249116a4e89d248cf48e641273230d235981855d653f156c793a6486861abc9d2ed2a28cb6aaaaf1b5aa86db2afb9917d57a553215f0d0c3578d763a5543390bb2046dcc8bb4a8c718eb510a5a92abb86a24cc92a868b544851d9f0349d321b45d85bdcc6b51d5f0d13a5da56725744f6ba93a6457aa662b114624ca35893a2d481a77322ecb5276af48833d8e5193b995a46197e9119e2fcb381a142d2af58d742beeaaeab22bcbf48ad3274c82eef259d2d4f50dace6443576435367590d3eda45d90d5fa451225ac3a1a508b159db416701b2abb992daa6b06576b7910e3a7ab6244f555c489eb5bb28b7a685d98f632744a962c8abe8b7928e274b394259abe8a2bcbf33d2259533acdf67213d77aba55e8e98a1c9b05a4e68a21b7357547ac93d98abc9ea4552d1)))
(br 141
(k 8 15 0x434939af01345791a128d7e40ca36198e5a86d254b331c6298e61b6d03bc85aaf2b4cc5625c50d27a4a8c386de44f6639960895d14914c4a79d661a63792636968a64206a55b6d2274b5248c35b4a517598ada4950857b6d032ea494889894b991b6914c92718ed7448a7a4e91030dae30c9959ea4b4a9f8d6867a2465b6d4c5822d260db4baa5a912eaaaa648968d242ecb7738bb2dd269d8a7579274c4913ac58a7aaf68835d3a32cf426d624e8a7628a756d7626dc64acd72ee7b3151582a91655577a2933b53e1a35c629634f1df2d292409a2778ef6f5533d488d12ab714b68a0c7a7dc54929e9dc352d29a9d956639de5992753d3b54cf54ac9)
(k 7 12 0xa4aecc91c6c113254a92292c364cf42d799246b2b499230c26586d131ece9f8c313a649a263aee93010bb5295e152f3147336b8bb618892bcc3688d7245822d29914a12f4f578993cd8668ce468982a91360a97bd753f4e54a40cf36189d95ef7315aea7b26570d)))))))
(br 121
(br 144
(k 8 13 0x29a24dbdba9f42fd3a2752ababd4c08fad10e239d0249cfa22c28d9e5f984a7103757aac48a889a75a2434bea5a51ebaaac4d62102c689d256fa2669528681bab04c693344d27be927baac6335922a1d5153e9ea456b26893d28f1550d24c6af25553a5658d5355d555621ef13122c6c55433921a544f7ce87ba349d0b1579194dd3a55c08bb29cc12848ca9aaaa749395589ac4fa14e8ab5c77cec2be2b2715e589762fe2a2bcef9ec4d2224413a40ac6fac689d2c6eb192a2ade7549556b2c91ae7588523461c69374e979226b1182578714dae671c54215498a93a41155388b6b244c29d9244d7644d6a612865757589c54bcac522a9)
(br 141
(k 8 14 0xa11ee62e442517948a633d0faa2a543e8afb6c5f9ee9398ac430aa2489314cd27cc9334def301127539de1373130d7ed10534faa2a55822970d0fa98dc4698c157a553233cbf68893a6d133ac36ae2868313052aaf58c646bb324a8991d6b18c85da050d256024b53b49ceb68a242666212569b698352d034acdb488f727aa72ed1525abca2ab289128f6d9e9649e9223e979456629922a53a764f64e75a25820b3c0a64a697dc0859cf54bb6b06322629da4453bacc368d245799e5d853d0e24d365ac9336d5f311ae44d5f456089b245a2226873ac67a6c5ab5c589b689abe32a92b62770d3455d9b8d1a793d5249ea932d1df3b1df334dc939499da669b957025954d404579770d3e8526770d22643579a7a932d14f2fe9240a56689df3d4891515f011debccb68ac9)
(br 137
(k 7 11 0x33cd74dc688d1588b18c8b9a844e9d7571473b2762fcc3ababd324fcd1232d70afaba76ef33d5331051d0acf6888aa7aa3abdb6284314c92d562af779653d464952af9fc9c7799e5f840b3cbf0af33d524ccc562344a91ef651ef5b4f5924f55b60cb45594b7796556d474f5ae27a2a68f2735c9c93254bdd5e2733f52d7f2b)
(br 138
(k 7 11 0x13b0c16d9524f4bfab8a97399e13130ec635cc32beb2a2b04a2ac5de1465fb04c92c67f331626093d50c2bd8264d25b615d4f56515e87a4b04b1778db54d3f199a9a7e810c14c9935d1922a7754f56560d256615f532eb49262b1292c915e2beb2a2b055327)
(k 8 14 0xa4932548c34ed933329e9893b53d5e14f57b25ce4c57e2a45398a99b25af2b19ea18e72fcd79b85bcbfa4860b6ca9a3aaed728ecf14e58854cc5362d5ae29d86324b12a55eef0a32a45fabdde3bca9a4b9e6628695344a91b6182ef36d2a15edb3bd523bda37b14658a7a15f7b6d85399e4c5637b77e642a59e2a55e6d8950af58e64a9778b330c773bccf68d9c36cef346662ccd18099934563274c12bede514549a36da3d4c604eb2d4d8b02af4c999688b339caf2eca7315822cb595b553499389f2924a952af14f2bd624ab9c588e3674fa98bbc29e8e27caf62b5c6bafe5719)))))
(br 115
(br 141
(k 8 14 0xef5c5551965ba0c86aec9fcacaaa56991d69d9554dd89524a394999aeea507262a4452cec48bad53212564ed4549d76a38bf31d322dc6295e5bb5c939365bdae29d5ebb2672b0a36bd1d53190bf5d89740cbb0fe5f9319fa8dae0aa3ec9c2a8fb3b13254cc45493345578d751c54a0c57cadd622a4549244d2498a6522c1051e0d6b9ba8e4553d4cca3bb9370ff6f12b4598e54abc95d7d3f75832a32839369eabd3f9d9154b452cf64e46537a2b2458d22484909d483aa848d252115ea956c9da6f515d9491c75549c558a9539c737a3851aa59e5d55522c9536c276422752a51aa66709)
(br 147
(k 8 16 0x27a9d152e333cb112a294c5176954088915ec51469d648c50aba4a249e9215190e9d28e956096513b7d262be8efb29b43e94aa68f5296fa5f6b3210a32ec9d136759764e8c4c1cc9595f642810c12569fa75ea26c3598a47a86af18a556230260d2460a5532294af2b2a28b12054a98a2c988679768b2069599d3f27a9d52984679bc4392a679c64e9629954c64a4aba9f89190854966e3a98a90a7a245fa453971b6c43956a6b2e8652543a595519659d2471cdcbf95f439d89ba863d6ab211b62644eb0566275534919638c57cdd675399c242a576264a94885db8ea636c405225db8e964854b54dd62baa9cdd3d0c9c0ab3499d8ef1569dd24b9a6eeb0c9a4a44284a959abe6715)
(k 8 15 0x9da9e53d3b8693b50c54b8e132126f3315e9f8a93bd15998af2beb5963a3a7eeb0eb9b8e39fd4c9fd2c5793d38d7651c54cf5d743116548b74f9c633cab535961853d33d7733908bb33cc9149998a9326872196c1c4ed826490d254aba7f491aea3aa4525824e932548b1759715249512aa9579453ac64ced4b33052dc5322956228cb154ce632968999773709d2ee6f631152755260d644653d99a8e21cab13d59d7e6eeb17325c7d2d55e758326e2af99f43a38bb176af2beeb9bd3c4553d275521f4916094253d43193374f5633b90c0c6b93da49523aca3d3ca8cee062c4a12249914a98aa46bb261a1b654d63331769cd442bd62b3d6c35cfab68952c4bf528bfa2c0c54bbe332b)))
(k 8 17 0x2645bce4c9b7939b385bce551a7865a5cab57cac2be86628c92bd4f86a67214542969e29254b2c54a9d5f1b23644d1b9fb1c9592181853c653127eababc7b8f75397680a7e57d3e3623663b15150af9eac35789b5c524a98a94f152af8d84351b5794ac92a6424852b17690c0ca7c6d136b88daa48db2427e2ac114e5098254c858e15f1b5bcdca8a8ab194315264d745d9c78f1ef535241c771526ca9eaa22fd3c629627194f3f8d8afc36562ec29cb14c9930d46e5b07232908ab96f33898915546294ed71565995e2bd4ec98dbbc7b8bb245c6998d72162a1873d2a71512b50e1228d438abdc35e2aeb40d3e38d159f91b779090b3192972ae7b1b1437bc555f27))))))
(br 139
(br 156
(br 184
(br 144
(k 8 12 0x8d1f4a68619ea944f52252e442967b611815de7a8f9432f2b0bae9e5854d179586e75d89a76b12e61667a47cc8d343156989d7475885e2cf54a53d793bd132becba2b3d48aa48a8cb315151e67a3e94f50c54d6952dd6619698994b5a5af3dc08aeb1462c4c638f22bcc3a7863a9dae89cf54aa12c26158d3091323ea1d8ef259d4f0f7c8a326123ea7a32c51478cac69a584a7a8689de4b0b14b0ac6ba28f815dcbbb5c2bd165b8b150c4c206af4590334ece5b869b1469ac4f750d3e7ab9)
(br 88
(k 8 11 0x16f650b79ea9e51e764f533165bcacf4789db49e899a2c9eaddd616f3d4ccb6baab2d1e264cd1f2066dd1e76a523e60450a967a5b4a59592b256eba792b0ef1f4ccb4d1c48a573d89887de4a1054b9e7b61a291f14b19584a19db24286a3c4d4f21b3bb693b27b1f4b7023ac87abe8ad11221665596eeb4b841c7c9dccc5153bb5974759bc75d1c44d3375add5e2448fad66f206a50ee45adc8fd1da61f43e8ba43cdea3a4576b9)
(br 80
(k 7 12 0x605451e665986a7294b727b5d12f454750eb3d5793d6396d6153d4e8c496a7a4f48527689a76da4f702454a72768aa915e63c349e92f1a696a5699a5f3d53899cbca7a571315e699533d628b7152ab34deeb915e559863e94713b33456da4f461a7689ccd2dc08778ae9d29c5bbde8ad1)
(br 104
(k 8 16 0x9ea66b322669c4253d3b44f1a37d9d4316b0d13b44d3a4c8b44ec2cc4d3a550992555eb19ee53d134ed3a58d3b968a1a1b334b44e9322db68308b29d2ae042929dc08cf456da7d13d2ee456c71f4344ccadd64bd2ba791f33c3aaec559769d8983c932755948fa57150ae9d9da44275659587f3de3e2eca713adb17ef7998db3ae8e67c242a459428f24c89986a5a52591a68c250d134343cd352d23e96986f2113c9ace9dd1cb7b291353e7ab92267794344e662751528f4b16f5f8f93347ca4ac3154f45bd965745)
(k 8 15 0x21aa5234a28da9d25ab692d5b545649132672b84aa45daba2148a3692b44d3d54ae499861a931f3b8bbbf933a9895aa4c247c9da9cab2264ed4e55936bb3a895d253a1dc9f2a4579770d322a4cae2a5359126657a8aa78ab295d7491d65da3f5d256a2a9e899d6a99e85d996f736ceb21a10f4995a3f7f2ca868c334e3e7725689d4ccf21a9585d9645da554a1b495559134ad52611a6679863dd1f33d5e558c5255765a9d48f9c1526569d8492f44c97a277d2264cd1f25dacc90f34705aa64b23692d86947175526121e0337921d4db592da391f4b55d1d74964cf57291)))))
(br 178
(br 104
(k 8 14 0x4254517657ae41ad7330cef918de5b4799ed15a3a742dcd6b9a8e77ad44e9421df6b2dcfa848a10c34e9634dcba3691a9116e7d09d7bc2473b9079d2c3fbdd3d5487f5a93d3dd6b1bc84d1d3a508b99138b1ef5f27eaf15f2be477d173c595ea4dac3df1659cf7579673debea4d1c59d795548f48a12a2b6c126f56d23f0927b4522647e8e8a87f7b9459ef445796b011ce2493a26758eb1d78f5f4de4f5133de462fc4f53ac3187811869115e29d6661d15b62fc579d6c31eec72e68e991428195e4393d585d652d4750e2644d0150d619d89de1d031326346f939d640d879d907022bcb52ecb0c9ceb16f3b3e86d1e4bb25d722bc579f437a768ab1)
(br 88
(k 7 10 0x5cd2728f4514a2ee4e2d677851b6a392e25d766d0b9a475293a765e53da2d7418a2df4e44d14a29d63096aa5548b51b6022f25aaa6c319091134a5d88a56070a24637a8e5babca396e9728ebb3692b50cc29b4a511f52ec6bab9)
(k 8 16 0x1850652d4211af899eaa46d0a71c8693c81a4d661aec5f8f34ae7a4ec8b5dd254a6242dac79914aa38724f7134927ad4d756a5554733cc3186c734cc0a1251d4ab50db40d866792b639a64ad6b990f7a389da9cb36d8c72d54a0c320a7aaf34cb52c84dabc6da9c63a94a394ab50ed240eaaf2ccb50e9452cd74679863c92e6b479639b53215653b1c246926654963a94207274ee92aead51301089a761227491405121457221291137d0ae69233cbb2752d29689a570934234ae4043a15ca45536124e16a3962499cc852cec9e9ef2712e61d1692516ba0c44f54e6292758def49136526569eaa41ce6bcf553810d24f4f7a4d8572a1)))
(br 166
(br 88
(k 8 17 0x12aaf2ec9d1531912a8c8b250c846d8a3a550d485a61a77319355abe042770a664952a63240ca1688a964db491a8e2bdb66485990a449e99e5d93a0d33d51e322d301464a190992a51b62aaba778d3a38d33bcf73cc8f8dba3c0d2b1eea3da46d9de79a073d54ca994781b3d5f4f064db581244909924ba967a4adee3466618b3d1e74fa3c9c52a3e575924649ea86425b47d68bac919014856e13675c8c75adcfa48cdb325222fe67a1b01324b7a66a3942d1b6847d2ac3adcdb23ec9c09134ad1f1764ec054b3b069286ba244b234ca12464211648bac37b4ca3aecfa0f2af1645ba8f0d15e349435d0d33e92250c858a34c9723e9da5abb52ae4808e72bd721633dd7657e7d8951cb22e45c967325e5913245a4cf57c06ba2bc4ec652a325522bc9534e37a75a345)
(br 104
(k 8 13 0x3db33091274edb4b913b4ed144e9123dd3d406da3de121f50912a3e9734e91a911cee4406da3de125ca8a2078b27a7bd7c3dee6c6a7eaf2dc2ede65e53d7596d51607472aab6a121d48d48a8adb0483edb5091560a94244c75e3d2337a8e3ddb691514738914bc0972a29794bd871fd457b86daecf729e8e0af258fe9d634a2de6661d591156c3e04b99eb244e867cf50113359a74821ef3d4049d30e404836dc089d33cf73e8c309d819eebf33d221ef794068a25c894f57299)
(br 80
(k 7 11 0x9dcbd1352c6da27333034730a54cf46da2630cb797a7a16f1316ec369861d24a2a553a5754f30cd75158f011965a8fa2669d29e4dc045df0ab4cf4d20c734c0429e6b9a4c9c2a74c5c08c70c953cf464b154b21069cf54e52d131533d4858ab9)
(k 8 15 0x1131f4f49edad2310d5250327ca98fa7ac927a2ab3d548c58688931454cf573810d7a28bb31e121aebb31c4d9aeb73125921236d556bd246b85184a553a1b6a4adcbf1ae869492a8612145925549434d6bb2e644cd6a3b1d4a246bb12357b3c91b0c48cee679364f8690e54ec5196629862559e22d0915e7b916849ac4f69255212c35d9a112a694ba9434b120622c9a4514a8dc945a16243dcd2c4e9555a4a752214e44c9b59b4c4355653966184792154ac71662ccb235cc3a4a7440d8640cd32cc3f9a681b0cee44d452cca3a46c3468c72ccc39e91348d9eaf4cc045d9860e58a176694e94a44c4ec7d3d2aac893da4e0592061c6ad33d13d34e049ea9440d13629559ea455247c4d226c54f430879234a5302b4aa67a690bb30913628bb9eb257321))))
(br 196
(br 80
(k 7 14 0x434a90b127656d1484958a989ae429d22c092128aa964875a9cb1162552062d14e91604589ef4568869ac581575492a5733d0915b54554a1a57642277551f457986912bf45688c51533d2c5731f1492a50d5c89ea92c9c08a4ea4cb98f8106bcdd4e5ce3f7d1635d908c0db54568d1cbea7a5248692b554f7022f37d4f44a9a64b98e2d495488fb5dd49552978532e63ac6554b35d24f49436db01)
(br 88
(k 8 17 0xcfb6ad2aec0d534ac244ef2da9ead35752d55576d65a54f52c91ad35d556eea98c0db5691039bad35da3c4c8aa8e55547bf8916067a51ed2a9bac53d5751eda75521326ba4f4b6c06ab2727a4365a16f4b51c379925ba8f4f28f27b6ad2665853453d33268c7eaa44ceb23fb1aeae4a58c9a786dc068e28f6db48d14045cc7eaa2dcdb484c92e6bb3b3426e5d54ab32342c8e1444af35d2f2a964947276451642ce64228c5d8d7572191c2ad24d605a345)
(br 144
(k 5 8 0x4f47d3244f4c2c0aa46148093b4edf6922c77d344bea7aa9bc8af34cc52d4c918a9eaa6ba91)
(br 104
(k 8 16 0x2de9eabe1fc9540e9e2cf81a594f27665e2c65c3481d9e8f6d075a9e090af9e8743d4888fa6f035c96d6161208d1c93242a44b9196aba076d6153d0a8b94249b7909d324818b6da5b4fa5cda44891f849724247d1ee9ea3e91dc8db3dc2bdeea5c7d3dc0d547ba2a0bb29ccf579ef3d26f152ae8fa069da742893289428af2e4a91e66da649a4f703451865b5559391551c2bcf7c9acf3d758db9d9793265bcf68b49)
(k 8 14 0x35cab0c331eba1e93aaf0611b7aa25d0a36eab091271b73bbea7a48cdbaae04899133785793b2b6d94b6646996b5d9192349c79c7cd7a3db444edaaeaaa7d1e62d62616b3b4d8b5254a597e6d92a9d6ba249eaf23dd15b186f4392b2f2628eb1f849556b49ed748fa7b4927aa9648aba96a3db579554aae64c289d6b599b6999aa9b481986679a62bc34aed8a13e855ad74b58baa39b7491aea7a9227cab2ec44cd73ba4e67abeba9e8d3705491b709aaa56021b49bd24aaa5462937b68f7aaa7ab905fc7d374f69254b270291)))))
(br 80
(k 7 12 0xf72544a9442d45a9452252e846196eae8c78689d2c84b9aec312eb7256c74a9a46198ea294a990755798e2958158591a491f3dcc8d16ba11a9113b81256c0b234554b247baf23de2a5e4874dca4b24549a44ba658ab91225291f4dd1322a7bd845a91f5b9dc12e63ade029b348a49229d64c84488a3db44ed3a8ae054564932d1)
(br 104
(k 7 11 0x155812e635a8e5a8db4ec24209524ad1444ae40e5814e8c33ad134894955613b92564dcc8cae2a172a9abca9b2d0321b3b99854a44b910348972c0d545cd246053a44d163e5e56952521584b3a868fe068ec92fe4049d3b99e5244ed5702202bca2ba71bc89a28c328a89afccf4888aabd7299)
(br 144
(k 7 10 0x3a2590a55a9e42bd2a390cf5784daecbf4e9131854a690c28a85d9ee21d0ae4185155c8754552252855c91296667bd849dd253ac913a4549d108c21447b904349846ba769dc089d5286145410e857245522a9)
(br 72
(k 8 13 0x12a2c8545a94ad6b4b491ad149494356bb913a4a8953c913a102bd2a5b067abd2b634df723dcd3695794dc18b7363d08e426d761dd2733d5e1e49529c9b629492926c52aaf0772555e7ba5d4a187ad35a591869507914af3494e9a41dd270ee79a06c333d5e664619b461d253a165496989d1d56a99149529494e8a52d4a21c8d31a66199eaf2d532524a92d4c790eb1ee48fb1eb190e9910eb1949bce87225744ed246d2a4288daae95269693d109da4aafa1b0c24a48b397f5d2a5498f91f4ae2a524bf52d13292f711393a6f47b08895844cd2702c923e3dcc23258a684c98a8c9184c545702293a1326c2b9)
(k 8 16 0x352691366bd1486a9221a513098ea5156113b391eaab6ca3aa6aab5cd3c28d3a489b35d2a1ce4723cd7292239ae21d0973665a11646984b235b749254a29d03b94772d0ad4276af31c9d2d69260549b68c31a6a724e6394748d8648d9eaf3499953d4b51c23479275b7492466dd541b47957d76120d6ae92e6f0c75395659b6c5395f47a2833d5e4b9e42c83bb6d03a4a742772fa4ad54a9914a4e8a3c2552274f713b5289be150d2a6dac0d1d923dc4b9b47bd74a95c8868aa63a9455d3bc292aa4a74a4ad60361)))))))))
(br 164
(br 178
(br 104
(k 7 14 0x4dcb4a6e2e6a5cad334dcfa48ea452e569bdb45babeb4a6f4517e7bae49f89127ca5aee5e5554b41d1f998db93893a9699b6c25d475d9556d8815cd96f71336da8eeb95c244ccfa3ac60952db848b994b5c71b33b68cf17ebb5c86de9c6fa2c645992ba5a7e9994b11ef5489334fc99a7f99b68469792cd0adb3136b2de8a5ad472dd733d)
(br 140
(k 6 8 0x425692e4a598d5d666a905db6d4b5497361085529035a91234c639a65a9e5330124e406969994b2fe1252cbf4f5724cdea2d74b4f477afc1dd8a5db6e8ac1)
(k 8 13 0x28499127509327d13250db42efa24df529110a112bb48a944c89ba349ba64a13489bb068a264a1b688151d6b36d23150d723d5e5987aea46b91e915158215e61d156d19661a45422d6a3a456a4dd272649b9424cabc2150222d22bb29e5a64e9dad54b3d12f4ad276394b4eda65aca551d6a294b54484ae9630e5e7bad44bd2b5a8a3ae42ee56a926836d665aa64ea256a94edc502176c513b5da94958ee4ad1621d3eb52563794a23e8931772314754c9272167bcaf43910a3cad6a47c52a8f2b6285dcad3b714885f97286a0e9105da75ea3d50280c9c5f8bfa5caec225693d2c342809befa2e38f177a140880a1ed631ceb34d6f2f1365595350d764bd3369bdc11248c065e4bd4f4ec772be564ae4e99b6c34e5e9395d25d7351e562968d2e52799afd8309)))
(br 184
(br 140
(k 7 11 0xb6a748d27b8107327d4f2d61227cb53ca6413aa54c9724f45394a5aa649eae7025d44d13275276124ac992e6d22eccf2962ee5e9d3145d702b694a5ccf5528127642501c68b52ecea4cd033bd3a3ad6d2e67ad1)
(br 104
(k 7 13 0x14b8fcec7ba0e8fccc5aaf25b4ea4ecbc3a97d5b71a2cd1f5156d17f554ecac5c967c0a12516f223d2b3bd1f2568f9de5f28e325478f9df672853b2d11b4bd2b1a48d549774ed4f2f252ece62d2f47bd52215275cb475ccf02604a93ad334fd4bb69a1644c8adac2d2c5494fc8b4262d67646eac2da48fd7e8a3ad4523e5f0c951dd6a7a8b672dcb4a973b5ccf4998b6bad4f2d345959695ce7715)
(br 132
(k 8 15 0x17f235534fd3b0c76dcbcafa972b0b7144594a93225e95aed1a1ee8d12a4c97d46c071a4cd2dbc94d1337d554be91f5be34bee85793a85f9eeb717e4a9bc2fe56db4e85525d736286d89d34932972a42765a99aee8ec11ee5c93254835d0abb18ea5264a58b330e5e7bad60227c950c75988f5aa6495a3ed0b04ea4ac739b67b897cad5230d324125e8fa567917660a553a810f72eccf47edaa6afa08d53a3e67a5c1dccf96abebbc6af256cbbab7334ed2f14aa3c7c5cc97379b64ce8e52cad8a1cd4b2568faed3a91)
(k 8 14 0xbb3dc284d795a3e9d03ba44ea47d3b8d13a50983790ba9329195b141d71abc85da458b0d16e5c82293345548b6b434b5cf022e6d247c428eaafae6314549d6d747e96291529928b79488a2aa58113369508f51338114214af230d3a46d15833d27e4ee3e1329eaea91296286d3452976d95861d754894260d2d7399c54999632ef4b9d8a5ccd2b2e6b4cee2a1a7695cc5298264ae6af33c599432b0bb5bcf740d8757e8a9fcbc35e962da2d54ad7b9cce7b01))))
(br 196
(br 104
(k 7 10 0x63501beced3f16754ccfbacdc5b575516569f9739d86dced459bc54a79ea938a12ce769592761cb6973574fd45af93b4851f4ae9651d5328af31d6a2972b39bcf45b6025d57d604b95b71a2eb815b5454e8b95167b19)
(br 140
(k 6 10 0x3529d23452d3dc089d1868d908b32d5325ca04c094ba2972256bb256c5ad8551ae5d9e664d14b99e9812e4f5a3b04324348fa990fa81d49757a840a74b5266db01)
(br 128
(k 7 12 0xc354cf329f371b62d66ec381b68d5793f73a6864e04ae96a913d6fb3b4fc939372db4b2db739dc5436e762be6f0d29e7a8a15de4e959819d93b5b49db9f0e147819e7274aebe35cf51b664ced274ae9635c6795f3b1536bd3e6f3d)
(k 8 14 0x5d43bdee2779a274c54ca45612966d91f7ba842fe8ec10f7409430d181515823048fe45231509d28aa9c09452bb812e7914887bbd4aee0545608b0b22912a4c1605433d13d4091a35d3a35d1f1eec11828d13a816486b47cd727a4eb044ea055235c9b937c2cf5424ed372769bb24a13e8ab877362751b47d209272ec93add029d0da40a344dd3a6294735e7aa926e29f7314f379e98aa1c084794f4ee3e6bcf40b4b234a749dc54c514f5de5a9da6e5747de887d27b5dc0b2434cc353af21ae9d9cd0349d3a2bca762a845d67a2ebd18a98aa94885baeca72775b09bd3c9f5dd1cf70b71a55b29e4fd1d764f547539637baa5eb21))))
(br 166
(br 140
(k 6 11 0x2749e98aa513a52a12a928e67a7a62ae44868e36cbfadd8436d8e34cc74a93a6291227fb164933010bb3a93a62a021d669c7d5b51e127a8c54f572c10bb2750133cfa2b6eb36e1251eda4f572d1)
(br 132
(k 7 12 0x605610f72fe3e9bb04a39064fb445b8d123ec1408c14c8952649b8db4a922d130742751763443dd764dd8e814a8c71375da454a34cc74c834a448d26583011b6176952960240585b084cd4abb5852246c7baecd336d8232c99a5edb68a242fd9e30e8e4ec5fc8d6d97e32def3312253adaabcbe021a37d16f2f3dd672fe3e9ba742949d4896b2dc61d1c96b6da21ee696858379)
(k 8 17 0x8f59cb3057983739996d5de7ed726f4f266b4cec4df021227ab0452266db2acb32d2c34c8a1306f2c92ce4cd1e5995f5e56723dd148864ccd375a70226ec5a3c85a857959c4dc82b3b68eb3cc54a34b55cb44bba4e69cf753e5e35d1f3be7661d5f9e83169f2f49c8f9df3b3e82c82a965024042d6e6b4cf4d2a10a12d4d2d1276cc8ca17d5a67693a754eabb244e9759e98aa9c08a7b0d3b14e63853ad67a0727962a849d9474cd1f0e4a755d3a9e8ab9e58ac927a62aa54a29e6b9863acc0b234f35e7a83dcc93a5e9fd7c35e037d1776b9d755488f733d1f41cb987ba1773c2cf4b9aaac55cc8499a5e9f92fa79811b76d9d93b4bd8653cb6cecc324fa15e448981bab15930d3024898a549825c9812e49d1ea5ca24c996eb39d6a7de5a23142fefea9973330cb6dace3057f4725eb397f1f3025cbdd932d)))
(br 140
(k 7 12 0x15b99b6c955841869d979b634c9d4a8cb2acd3294954486de059234cc717e97a746d0e6794cc04d49ea2069d5292a13bd4a744ea959233c39852b25964fa75525cc844ab4264932186bb316b66044a97ef517f452e66617ef52e68ec10952660228ea72eccf4071a40ceb3bd3ad1)
(br 144
(k 8 14 0x792045cb2440b047b8f5d4881345723df0213e6560ca784aa44894a2949197a6e26e97a44817a848c2454e6697dddae0770e4815aa44c1324a1938a52d4c11b6d12846996a8114ac99dc04284d2276a16490210960a041a38148b271a30468a546099235d1f84a4742751d6614ef9385ae167603b9a2a764cecab94277c9f021a4d1136811529fa5f071531f19737848b728e23c9f5daa440b04dc879d0b45ea1a4591963993ea907327c3b8e4a79db254a1833b1df271d62ecc17a8a49dad4d129613f335d869206029ba3f0948a741ee65dae6647e7e9b91f4dc6e4c9abba199a7ef513a6da8eebc587a9afa73dca99334fdea759336bee47a9ae35c5ff4e7bbd6669be86ef79)
(k 8 14 0x57ccc99db4c0ada35d2235ce752c9c97a6f4f3262ee6693a96606bb3b27eb696d294b0e34c0b4a244b9aae845d952c593937a796140454b1676c9153348bf2aca25a8db5286f51ca525611a9712f4b97a76db4c8b72cc53c82bb0c3979ee30cd7a5ad45aa6431d0e6da949989d9da6f8140828a74a52669ba5681b08c52ecb99cc8330c739ae7bd4c6db4c8f91f35c7595e442fe6617ec535e569bd85220af95a4e99b6c5565699bdc4adb74b1763a8bb44af262841986692660236cf742c6dccc439ee6dd6f42c8cbc97a6e958b949e66bf6085da566399f2f2fc95aab4b266a9bdc9785da8eaaa577f236664bd2b9db6da309)))))))
(br 144
(br 166
(br 92
(k 8 13 0xcf192a3994193918fa0ea716f8fa5a305cf9914f27e8e7b1e6a3b4c245766995239f4261186698d31fe16664912775734dee34c8fbad271933b1828da7e57b5d4e39d5747caf678e70f335d16af24ea7d5c859af3b5dcf49eb32b093d2ab81584555818f943a90c1abe650224f3dd089edcd2d554a5b0ad2aaba9666e210aae92e93abc73aed9251d5b33269e35611d669dc632c50f74b95d25c508ee833cda61c47924e7d5787d5d88f9f522b1)
(br 84
(k 8 12 0x2ab6946489a9fa929e53c838111f9da4e8991f42e9ea511347d194e8c309212c08a5424c25d581176a59e98162994d493d5a44e84aaee7ba90bb20cf3d4c64d24ed3d5a4b98b137c654a232bb20c9f2323390661849ec8ca7a4f72a644d0ad33d528af4cd2753d3bc095584d5c35d02d0b1249cd7649610bb579af3d32b1934899ae31f13a51cc31984a9c659075db4253caac4caac7d8a44d55588a511bc914f35f2b8915f19f232f88f95f33cbea67a91)
(br 180
(k 7 13 0x1551a258c1c1a74f27c5d9a653abf1a2ecc1206739aeafb78bb65c6555c57a76a79796f14f0914ea59fc04689132bca558b3c14b43588b1608c12ceb9abd3f80860858abcf6539a73b4fec249d3faad1c53c6d94e69a8f4359e764b4b9b2250da6abcee2650ddef716e648c132481a86ea286aac09750c2baac43ca84bab254b3d)
(br 100
(k 8 17 0x35d091af3b2126ba762bcc131cbb0b95518edd1b27693b9c9fa5e9e8db35e8e8f9ef4f08d84b020c2bb31d4a6516144e6653e8e352e71cf812967a266bb32cab8f89d284d723e659427d154468aa4bcd73eea43e8ea4291b0907d5898a9ea94724f4c532e644e97657a7a96ac693a764f69e4ecfa4b53f3433358d274ed4fca899a7b134ed2753d4a31cbeccd6353d274ef024bd3347cf784d5c7986d91f73a74274c2a51ce7ba361250c91abc4f5b677b0e9e4f4ef0cb57bdc4bc972754a57936e79d857bbc3494b3d9387349c9ea4ec12bcc76ba9c50d2fad875286663dc4e8af26ceabb314b0a9eb1898509735789f9de5c6d8ab759ae5f15e689e67a29ec894277204aaa7ac89429f1553a93a9eb463e91)
(k 8 11 0xc718e4ba94ab8cb53a74665b9625a14e8f713a7b55ca74ab4497b1211a67abec212a68aac83a3ea7308c312aaf2d4ea19f855545dc1c5dc04c4ae31f4ea44ab95e56e764b53b1767babe262be8651c4ee15558fb046292a18485254c55d9a62ae3d94ea54e88d2b63acd38f8d7a3c24ad8812de3e62481a39f58236ceb17623d435396a692024e9f5a225a791c44da04578de4096e6923e4ee8e7d28e51c5bae33b4bcd24bcfba9276a1a7e5d42ee7771584d256d4796a956319)))))
(br 170
(br 190
(k 8 13 0x1ea8fd4c7a95e93d1c6091f48cfc4cd47b0cdcdcb3251d37d48404ef93d1c93d0cc194f37c09474fd37848a1a7f1325e9fc7c539773748b244dd27c09220bb235ea93d1c539227a89133daf37d48c0ccc9fc1d1f147b0cdc6051fa39919fe3612a9142548c12846866647e7ea97a8af2fc7a9aea94888fd4c6bd2ca3a0e8f92eb7a973f0916596f577733784de422cd39b8a92047921461c68a5c4d1f4bc91d0c35cd2b8cfc678d2d0cdef2b9)
(br 184
(k 8 16 0x28460963a91bd6a5427d2443ac4ebd513588b51eb9716ac1b3253b1d3f4b52f5093f1eb3d608caa847d3cda4bc94f27a96c4f52226285af3d25b69c093f08d9ea5fa911a51e5aa1a5e51e7f797a93365d2f18a53cf5cba5f7948aa4ab94e5dc55e671353f522670126696a8499b0653d4eab9070207989cccbba9f3f3e865cf4ef47c50d3fbbb5c54cc3cb8f297a7f4f0f31348b2462a8e2fcbc8a962c1d8556e6651ca389d315927512e54a968b19254ade7f092c2a18de22799286db95f69a389129d922d34f44ed6284792a48d15e855b83d50a2f8f5b396f3dd0850dac9fa7b472def235ca1ad74f27aa7c7ca7bbc9ea9e4dc4d8a47d133d462a5e9fd3d62b9)
(br 92
(k 7 13 0x4dcd485d94e67cdd2fb391625cab2a4c38d35248d425b82fea48b2845b8f7508e44594261349334bc6bcdf4379246286d65b8bcb534708d2854f23142b0dacb7349672dc42bad1335f423dd1315fccd3c5db5d023acbb64cf455e7a26f790e742136851e4a12459258cd744d02c513747dd62ee260b72e8fa7f4be9eb1)
(br 180
(k 7 11 0x13f89a4e4b69f471a2cf226f728e5de7e9b8d797c0449d628593f4be024fdee1a5a142cf72aeb13c877d1ca3cfd37649f4608bb3042ea5c6da75623dd42163473dccf3c8b13dd52f513764ad6a988125aabb268f09)
(br 188
(k 7 11 0xf535245942911a25b8af296b7509a43ada3a1182488eb4ba96b10eba78b1e0cd79ec6396f578998329dae2ecb129ca1bdd330837b97653962d0d1dea2c42375245bac5dbd4d748aa44596e6a4721a7470cb549828b13754adcd309)
(k 8 13 0x4dc6e60268e85916a421602778a154e662868625c53dbe7f99091a868620250d1d5f54e669b98355cafaa658d4246e6483812869b9a21aea726757c095326f8329e6ba9d57b0893c04d1306abe07921ee9d1a2b126f61d494f5bc3fa9f6159c91e0c5867a9fa875f5ac50872c1d4f32690db40cc3a78a134e8d937b0ea48b758db3acef939475dc50b33536ba4428e46a9d8355d924dda22bf3f50f2213a690b5274d2912869bb4453922245964ddce51eaec919629dce4feae81b09070b7a9abf3f1174331e96aae8fd1f330906bcf4c194eabe05a12aed0f24d23ac469df2714ed748867cdc899d66bcf4256266b93d274e268e841b4792ae713443de8ebbd853a6451af50952d48d9e98a3d56291d4867cdc41e66a1a6f6114750f1e34f4750f038d31612a9))))))
(br 174
(br 196
(k 8 15 0x15b53c7a81d495508f2f5b48bae0432c5ba8e91aecd74a8bb47ca742bd48dabe27cbb91a455230c4690b952968aaea29f2352c838129e9164cf453cade358262847d13b3ab6a794f52d7db0e350b113a5afad75495b2974f3bccab0ea595b52d87c08ef52d233d2fb1f6482a563134f49ea276756c326023bd813d5634fb4cec899ae1ae6597e62a448f94e62b0612304b0a023cac434d6253a86d20af26e4665a9ed38db37aecb1aa689a449f3cc5395348a2ad75492332c91424a9b5c36cefa3ab627ec659a06a9cec40cb354f5e2c52253d3d9337)
(br 184
(k 8 15 0x53d4b2cc14ef52949154de450d626087551cb729453bd515508f2284a51765894ef554da4a79d650cb37a9475797357d692f8eb40c7bbd72632ea7314b15096eb929645583245d628769a7b245ccb9e4d7756e1252d7d23e6e67b73648a72ecb99933d15bb9b14b9ac5722af4f5ccc593d578f5679df4315750d5e2c59e77d6ed33b27a29444d4aa9bc875a773d29761648afcf4afb14b1226bbac7795cccc5e6969dab663cb7324216c936f22bcc1cef3d69e53c84e74f55e6872f)
(k 8 14 0x46cf4a16844ec919ee449b9623de7b6126e4047ba867ad088fcef23c90a59ea6e4ef225dca5a6ea726ea7a4557b0ea47aaae9dad653eeec889ea9737d08b33ad3b35d4341cd4d3c53cdd92a909ba04b19e9ea4f7424ec79cf7222c479cf6c251c9e98a58cec4f503910f335e7a23eeb3d68fa1d499d1ee122852355f3d1d6b1e849ea77911ef6164ae4404b9a196f2a7019b93b4df022034352f2218b43202b7cdec30906db7e50d1d6ba194f3bc53cbb58c4c28582284b5408b729edb58857d3d93019da5e15e7b276a7b4c69aec69a9c2bd926bc54cf1e633e86a9a9f019bda4d0a2a6a4a1a6e4ed47d498572075237030110147e7791585b927647e9661561a3ea59252d4730256ec33784856e273b24e9d9eb4322a67864a84b580cded254d2f4dd43287b9266a38b9a18b99be86f37d)))
(br 158
(br 184
(br 92
(k 7 11 0x5ac4fa94c923f4728ea9ab78114a64ddc2bd165b99732a7950c4c508a3e2ca9e05d62a6ada9767286eed70a5d9d7616f534f92232f7928769a3bd464b525a4af296f54594b5a56fb395f52c539a76950869a84af5bd3ca792da3ab654f7227d478c848bacbb2bd9219e4fa0ca7ab78b2bed33b)
(k 8 13 0x91226a7ac4699472dcd22bd222c4f73154aa10bb62ca7d9d435889d2048d034b560881d3c53cf653e5c51c9e50d4ec7187155088aa8458942a53cda435d3b5294f4ec53cf64ef52539a475a26155739da95631914b50a32cc8cca862a53d3b5395b27689d2c61d3f5229d152c48d22a63a8453a2a31d42469070253d3b08b9905093cc38319431e76a75295f52ca5e4450e269dd844f89f2f89f8aa8522c92268a8f635d3b5393b53c3dc4ca393bada9ed7d4865236a1baabae0c5d9ec8c8b4a5aa5b5d42a71a9313b55d7061d7473d8d73ad4e41c08f72c51f29c6714ed713b12e8e6d9535b96937aec51cde4096e9f7a94344c5898a679765e54352c89d1d4f27e0c7a87aa2d672de9e27c8b176b789862b5d739d994378670debba38814f9ed4a16a64dcc7a9ae75a9f5f0f553ebe326e79729e9dc5522a9))
(br 196
(k 8 13 0x2c4a9e55812a6af98b59cd7a7967ab94f55f522c48d2aecb98ea1344629422751a41c092d30241644d11aecba8522c9167a39766b889d1cc935f52336c935ca7ace6b967cb95363d1f022ce5088d68d1cd77a95316b2344cc915fcba2abb226a9b5d22a90a7b1d4253daeb3857d1cdb32464b1e7655eee56e2a147b3b44639a2a1142791764f9aea97ada49daee8a8a17a8f2034d1104c0ea4a59ce9daae35c41c0e54ab9579d8a997cb3e5f6a91648ab94ec92ec53b5c4eceba39766bea45d967a39ae184b5208a159cd715e29dae41cae04316832ee8e51d3e29daef50d72f8a135d67cb9274ecd7ca8bb7aa2a9154d842c5426ba321e65dc4c5dd3c60942d734851cd760aa489a9eb10d254a875228419667d1cbba78db6baa5222ccc128eb128e6ba8453cde4f92354d7317658c4d8b2e74fa39536baa5eb79)
(k 8 13 0x2c4d1ccadf5f0d752982589a353352a90d7afaa653eceab8412854a1aea13452255f421af531536bd3d57c095f54f22c918b2856735c89a066ba04b1a398355ca714eaba946ba44af8a5899776b8a9dcce775e64a5aafa9648c93ccd728eabea489947759736be6573610a52dd6255f4252c58972f5173137986b46d1906f48ca534962b95d8c114e75a262458329e9ea94647595e65d76b93062a4b97a854b2dd62e7751a72d604b9dbe9eb1172759936dcb9aa4b97ae868e5857705baa4c12e4d2d0d7c5c9425b9a1a3d4daf79)))
(br 176
(br 190
(k 8 12 0x2f264c046b993071525caf264d2c54972648b932626808b1a3d6735e322328f196d72864f471828c9522e3795c9922a4b9169a3b264e5e4b991d0c33eb659cd7a38c92b6a5aa78d157245929d89864a74326d38da18ada3cb314a60c6460da45793ec980cec284d75e522698a3a9ccf8c864a84d78396335cc9a1cfc5499250d4b1ae40b1264d1d4e1af5352c3aece4ed63a1af22a4c12e5af4715e5fd6d7652cd12049114ac9808bcae45ca459e35e2b37)
(k 8 13 0x48cb720ec90db32577998c93de47430f5afaef3f2a636e0267cdc7ba6685cec589374fc58cec819e6d2344c1277d1206124dcb113a5896740ea4bc98b0920e2c5ea3d54b69549334ec9dcdc40e46406e7992ae9dc2477a6e9fa776964d1c35e869b8759af37b48eb35c35ef291548759af375cc54ab9078594f7b9378ae242ecc52c57267858ae4cf9f864d6c58c4e762b713a995351c649533f2b73b27f2dbaa2b71))
(k 6 11 0x2e6bc85dc1d19b3840d9669ac4b39aebba7d1c59e8ecf3dc4668e9fdc44dd4fce860d1e3253d0b3dcf550b2389))))))
(br 140
(br 158
(br 184
(k 6 11 0x2264c9923ad72810cb2cea6a594b899539dac459dd654e76d12f6b796f34ea635e1e9fcbc192eb35e969fc7c3acd7b396fb585b5925dbac80b5ea6102d71af7728713af8a744ccdae653ceeb733)
(k 8 14 0xd319e53842a93246b993751169692d47ccf29c7a294b5d48a39aea54c8d751d7365132514b9cce24649322d499325992c8a68f2a50c38916552b0b6916552e6502534204d3894ac044084095702664d090264e057912b8915365a285954d40aa572c12f26669a5a7120f3895e4b2da42d4ea5153e4e94e405691e54b992c8c10f260e2569176a29d63064ec88a580e64349133ae8a286a6da54bc14088994a61305694a9995b4d0b23792da2d26952d345172265d2f5d8a292d4bf22a52be1e44cc1a3d9552b116bc09452a7812bea9e66ea62c54d66c5acf99b68eb3034f51458db6f23168f276dc90ab3173c5adf672969fa8abcc8c57af2b38af2e56737157a2c7f1220216476264d237e041d46962d1e43cf359acebcdb40ec6f2c90a164214051b4528e10ae6ca1574ff32b4db479ae69ad1))
(br 162
(br 104
(k 7 12 0xbb33c50d2aa70af4a8b4b0295caa9b011374ef02b49475a69a5d48fd2f129d095998cb9b88d14e1ca0295ca93728e67cb53fa68cf4ff13790b75f9b62d65b9ac80c4c3ce8e5bafcdbd38db2266d8ef8240446a9ccf10877afcdb37d94666ea40547b4937bc8af0bb4d9324052e379b4408de9db28b4abcbcad29d2569a15e7919ea3da712b1)
(br 88
(k 8 14 0x579e45d984c1257912a651d779ba7f7914793a576917558503c10c2b49829519632caf938af32e568fa5b9918a2069dd84a9de6666796927681d868ea923ea39992c851d764e9856928ec14a8d364461665693050233cccaf31f2d260ac34754d34c8a022ec97369914046992e5a4615d9824ef050225640a945d13e4b8c24c94e25ca726443a70bb43ef2b49820c2938f6c2c89bc3acbae28b28954d94d49921856917230983a9324da2c86d1673247d9909d2cb53c14088fa8ec15a52b89)
(k 8 12 0x6b90f4b18b1318adb1a621e9689ae4448a96293ac91b64a8a9b2b129910a4e99146932605694492b09729cc2bb34c4eda5022748d65464a24938bb4ad33899b681cc8819cf6918e535a6990815d96e894ac044a84ac0512594c55c98318b2b29c52d9e6294f6519e53d34a394e628f5523126d3328116752d8aa6aa59361266a3a3e654ef625473689d2c851d766d0a7449673218a8fa1c7936d0251d1329b4b36d5210261aec4b9870115e5e6fb332767a95f47302bc8bf52f1262579a6c7d2ac1)))
(br 166
(k 8 14 0x2a4bf44c96d2c549655cdc436e12424fa55d2b4dd3bb6972d1097d5cc2274552046220552b13124b90261b042fd4b6494b4b53f3f93a4b56714e3253b4b2550230caf1d70913a7d2e5a23247921c40d0f4b2f2848fa951ae4bafd824b53f2969fbd49fd3d3b2e5631f05d9a73bb18409a33721f2fb49374bc609a73ba592f19669ceeae5bd1f23f6d55ca734e7f01192548a95887d60856d1fb8932814045951f54ac54a1a54b479664978d2a9b8a04c125e5c676b1d497114b609631f14b7598679d6d72c512f4fd2d408adae443e96a9b09232769ba8697aec9da4f0f5895740c77a7da21a663d2d574fe02cf2d2316ae18b27b1a7e256a92e4c9169b0ac440ec2c1404b9b1ab4af2d125a95dc6963cd131a2b8d2d7e4dd2b152b89a260aec809a2a721e50e4e9fa5ab10fa52b15b624687dbd69277630d3b8cb6cf47)
(k 8 12 0x1792b7912f2d11638910dab89d2c6a61634b4fe3e52d9e43467e9d5313a58ced3fad8bb33c75685792ce9d2c68f710b19dae22e35b678bcb44c12c458e242c6cf71a3da4a5858d4c58ae4a5b3c19eb19d8c59fa975bb8d8443ed62edb6294b95b96bab8c32c258b151f33e9e1966d9e699aec6b8b1ca8b75cc7c939615c572c51ae5db3e9618140ac221ba158a9454902608d3589a2b7161a5daea62c663dc434696bf0a558b6c3470235d3bb8d9e8f65))))
(br 132
(br 162
(br 176
(k 7 15 0x1334dd23b59374cd23bbabe4dd23c7b2c9ba66152410a240a553a11260952693258b3b16760e6ee717795d5c33e268390739d3b9992d40460d6f96947aba76c52ae9d97f96a7657711ce1cf4b2fc69d9e6e3de46245074dc48a0e9b8c3a15e48996d349b8a3a172b4dd3a4b4a5b0737bc858d2260cad3762e242ee26102bb51e4657c68c1d43998489825cdc4235b689a96a911a5cb465765)
(br 180
(k 6 9 0x2eaa529a73a545292a8909da9595c2abac925e32656d08811c53ab2dc42553b2be569ba5ac127641d1396857b6d5b2de4ba96f72cf4795a6ed1)
(br 196
(k 6 10 0x9d26e26e96987423524117ea59ee954e8c8caeca645a92bac8b63555c58ac12f2b298a23e21f6d95b149db882ed2a9d12ec560a443dd4747d3a69c6fb2a7e52d659da6ed1)
(k 8 17 0x4dd4a4ee155d1954a8a965497df722911524a8e755efa2a6ca07295a6b044fca7cbd373cb224b52f19737ca8d0dfd0126661d1c6db269a18269266a1e86cad112e578d1608a731cd32bc971f48d15e854c85bad6a3b0439d76810af6db452a23f912768f92e63a04995294315e65afaa5cad330f795a5a5fd67d49334af0a346da61d09532bcf555ce743ca1d2d3f19673a3f33091304c32dbc8afa036753c8796e42cf76d94b9111396a6779132548b751d736db2865ccc99d9c4edea4ce275553c99a77431762eefa378bf648bf5b94a4ee8f1f2ce8790f52c1292af5d49a164c3b9230f4b4a9d2eda53ca7b92091e4abc3d4bc28d11efaf61577aacad3a214b2a769912ea38a92959247d2d4ed3241cc2aab2b5c9c4a7a3e28e52cce0e192a3b52e09736d0e2e09735595a44177555e68e184712a52eaeb058b71))))
(br 150
(k 8 13 0x3dd4e69dfc4eda244e746458252da379342c8db42a747d09476050251d83690f75494726f615a5826a4b9304a599e52d3f7bd850226e44dee67d8523890a5868a7de5221a4810979fa9ea3de5696886d97f815a48384eafe3f79608aa9ae95d2c55982adcec89a0f3fb0d942a599aa84e913555a464d674e8c942885c7d374ade5a20d3aae0569342289a254de5822cd63554d716768e642ed2a9134c48aaaa7bd42fe662fd4b67c1ca5ace5fcdec34d23e25cb09a29595889d844ad13b0d4c6793a62aca596d35b1134e98b559d8c998920552b7c4d0747e7e5cc5296f915e4a997241d9f6112b6d967b58c5275925bdb4bc98a12a9d182c55e762274c53cd569616735d22cc9a683d846d9134ed54eaacaaaa0e244c18fde69a59c5de0d6321a42e3e59e56c31ae2ee0e5b657332ab532568fb4e8f71)
(k 7 14 0x4dd3f0abb051a4a94b810db35cd39995797dc469a7ea1a67615a4409c16a5225c48d245a2254912e299809d49ba5e1ce4bee291264ea152cb39cc3a12864ff122e62de972f147689825cccee2b4867c9c60ccec3650bf2563e33c9536cf72fd5e254a965891344c19b8f752e7e244d1123710db57a3ec197de4688a91049540af239ed24eec289)))
(br 158
(k 8 13 0x12724e9d9133d4d79bd749191eb3aaad1127aaace6ba542051eaaace89860b455d9d9af6124e48eba688db295334aee228f271475ae4e182f52ce4644cd73d66f5d14793847abcc7919139bb44918c734e6e304c793a546da5771c4a644b982c79ceb98c144d459596d18f659cf452e7139989d2ec579e4c19d855eab8528abab444291a2148dccd74297452d73b44e67712e22d727186b6aa73b27737ae93768e245b772b89a34dc092b5749da8ad113a428c23ca06c2c90c75092a68850d75922ced1574954496b5dc326373b0a12c4c9aecdf02325771426bd1cafa8f2b236959933bb68cf2bc7915ec90aea96c97a94ba294b52cac60ca757d4fa294f52cbee21a4a519297a577117152ada81302b6b469a142207526915d3464e9be046998258d1416ab12c8bb1e48940a96cb69)
(k 7 13 0xd74486ba9e7d5b431cf2d8a9411aaf25c6bb067644c6529e6f812676164899296b6aaec925e2bcbb99a7ed727e97d3ef230ca79866bcbc6bcded34d2e24cd3b4dc079304deaf30e564be9f71648609226b94361cbc5fa97331af37bc8af2240d164abd713ca74ae9024aee2a11a2b2ae25964e23ca11c47d1a29d257710db6557ac6d345)))))))
(br 145
(br 156
(br 190
(br 144
(k 7 13 0xa730c5757957a54bca944593eb509d989134c498e252222681a445a8af31d2ac693a79acb4426c8f3a8af4a8a1d8555c09850d2344f361556b2232e74ec9527662113a3d7481a2b3316193a7698ad493a2aa7488b52628cccca752ac4aca760b15793731266a58ca06a912240662529032bb01c490345513349814c4a558a84bc869d0ab2266af34ca320691206a129562b9)
(br 104
(k 8 15 0x2bc9b18e40e8e9d262b528a98a543c91a44ae450b021071330d222a69d2aab515e3a8aa3696a548f74e8e61210f4a943511531452a9d98ee4254a1b689d2d612284aa12a5092cb3a28269e48d22572276622749b92b4dd132596580a44dc891426ca50db4509eea5d14bc93aa8cc47244d312629b09589a8a98abc63bacb28798a94ba8912b904e2451a762545589881cecebc09130f24aabceba29832cc75c64255454bd5f0f988a6a76af1d69da8c895cac4276a2abc9db0cb9878aac7d378489db0679e1c58972ab14347cf2952caabcbcc8d16261865cc7c5ccde0759226758a3619133acc3c08c344c89866b22a681a564ae1eaf13ac3a2889afc67aa64e94675b0d2215e9d12a27563190954bd5f0f988368caaf12236a8d7299)
(k 8 14 0xb5959aea64b51b69592b26647f0aaed65634c942c31ee739b681cec576aa9b8b3a998f2712b256950d35d4c95d5084c92b5756b132ba7797f28e570f58cc46da561b55db0aa2262db1164ecab4fcad224c495a62489b4a9a5648aa3850b34ae024ad37556a226cbf4acb336e635d4c8275b628d8e95cc553092021df8525477aa73315ea7589532c5510a5a88af4ed1f98a553215f4529458d844c8a758cc553190f2c8b424dd43a8ac228695ac495a8531256c8e14b2206c8903d0ac44cd63611439d986acd448194e84987ad09957aa69f8c395e64da4ed0f0a14fcfc779652853f2b0b187a26b3256545619bc0eba5853128552b9)))
(br 172
(br 144
(k 6 11 0x80d855b1874363430b6b30e26346034d09994e7d5896a689868990126f5b81d541ef8558a0626ea1b44c2ac6035d)
(br 152
(k 6 8 0xb1688d1556f6556a62e4d28d2b1aec4c3133d313555b5a231c7197258bbcdbbd8b9b17992cda53d6bb0f)
(br 88
(k 7 13 0x2778520653a666d254939039dd74276a293b0f26e8fc0d5e2da3da8cb52869b0d6ae9cc3d8d619ebfe0cbfa66ce264958f937a1abe2640dd6d12c253a661de7b55d0f40da2aeb2455da22aed12ceba1329dbbd3f2ce1e54d3f8a8b313268c7c2ac99546ba68cde06b9)
(br 104
(k 8 16 0x15550d372b649e869bb8ceb1ee978f73e8cf0f467aacb2a8f2f19e80a54b6acb5bb385dabcbf33e86176db59c4c7b955718ae93b912ca38d3b8516f3d89a031f2aa2555b615de50c993cd5f0f462547679e64b5c63d5132e716b7d6cd292d55d3a7aa546dcbece2766de1d2f2d6959f93d40585514a1e945c952f53243ccdb38f0e97a8ab3ae95737267a66a70f2b656d770bf156b0abe4e63c06aa56c5798ecb1867aac6a6afc9f98f8b2b6afac6a2ac232c7aa9ab1afcefb398f5525e619722be4e63ace7a59d4755c5daae2ee8e1ed5763b0ceb27ab918e2be1f458f8ef176af31e6f03)
(k 7 12 0x2c2a1b6c29dde45552aeb245461e58e2a2a67e47caecde06b92ba156a6b0d3b818619b487a555d6d85ac0c5d94e55666aeb6c2561293b1d1231d5317e43c8b59c0c53a6643d86db13e6d98e22d3b38d662cd1338d8631cb330c8b852daaa92231cc3c29b45994640d5e63a545a9b647d656391f819131a651bd455a076559d753301)))))
(br 166
(br 144
(k 6 11 0x15b2ada301a57268e15635d24eabdac5c992c30fa1f53158992548a9528c52c5731916250a26146b139ccf9d987012ce4f4efadaaa619d656e7703)
(br 84
(k 6 13 0x60459db5452e4bcace59aaa57457cfe3e3ae6f09133190cf57c0c31cdbbc93a6253d27459a65a24f5721b668de6333119e8492b87a06910b59899287a0616b6d514a54c632b120664972a1)
(br 104
(k 8 15 0x952745092a4bc71a7aab25473b90722bf46ae8f74fef3891eec923e1ee7b4ad57db86ddb47b4ac96173674fd5dc1966b1067de4679d47bcf4338e64a8ea3cac55e3dccf518f733d8e25eef36ce34ea64666ba1d4b527495147726dcadb0e9fabb8336c63bac5c9224e92ae3c489ba8cdb2aa9bbad93092b67186b13258de431295dc8c34c963672ce2628cbb3ce3f0127647ca7579b624e9d3624f4b12f92697abdc6798af31c58932a775c6425f474dc5dc9d5e49d7e1232730c59abd9e2776d5158f03)
(k 8 14 0x9128448a66959de899135c898ad4a78cac44253a314c34c880a12992e6a22e76b5e50121eb9588619891a53a629122bcb3314c730d3301172a117314557e1d798c92b5cac4b38512b878bf1575894295a7c58942ef2cc7b869946b177850cad3e2c5670f5c8a1544b114595c3d92263518482cafc6db0c6991351acc6d98689a62c71314cb1489a842467698ac6035d2665398630c61a8c61abc1a47d29626c74c91230cc52dcc750871aa298a663230cb331c639b73110f63d44638c7a8a24545316da461257477c3c5762633e77010af53c656295))))
(br 178
(br 174
(k 7 14 0x6e49db0659e242459e991221ee9ee1d5b4bdea19f79a2c3c56d43bcc242bd764993d67c0c28b0f68a843bd2b2ccd15ca1e342b934606b12135116ad688f50e7abc88198f274ef5218659a64a17a8ccb0ad4a661301)
(br 84
(k 7 14 0x12b40d3f039849ebb93028486d7a9b16068ac913fb395b20caf899476d9ee3d4eb27eb926e9619f039ee24274821d641c09ea54e8a992321ef7351e12684695c8f71037aee484a8ac968d8414ec9342b9b08b50724dcba9ee247b94e8fa2a9eb249968a4424c9d264821369da28d14cca7649618cac42cd0fc491564972a1)
(br 104
(br 76
(k 7 12 0x1862347d195222e4b1368bf3ca8c3a90a0927d0c333d22752c659a6e8520843cfa5ca8a6d588e33ad0333cf2514c4af237a7e759eabc207454ed5e938b30ee5f966af8994729d2761a747b9d61070222693a74679e4fa40e8ac7)
(k 8 13 0x2348913f3be4e7ba7457d479fa5677ad45d9863e8ab36893abcbb3a881aa77330cef0fa849373ddea514e87d24e91424a194316b02849456a2447d3d47a94543b9103b98d61d681dccea3bc2755e7798f03558f73bc2755e7798f03af9e611fb3e043dd1679961ade1676c915e57d81424b95a8f31eb831c6b34e913508bb30655a76af2123cd832cfa29d0fa849372273d48ad4a15447218655a8cbb2a6a88cf51b1a9fabc2b95e6d8ab31c9eabf0638cdb59a742091348833d5f133e8eb84ad42d7165793d3dd81546beb9048a5c7d1527679d1cadbdd3d64e249da261d5d62748213a41c08832bc4d8ef57ceca39df2715e77bacfa224579467d5c8a32241e55e7d0cf28c6f57a768ab1))
(k 7 10 0x81a2ac0ac46d912509620a512c2527122f54cc046d8b5449422124ecc3d8b32414c901588c71325c96303c0e144ad221236154592585515c8a758884972911728cac428c3cb1d3301cc84ec77a45925cd8433e13510b330cc74cc04b9899778a7c3af23ad3b99ac70a6d))))
(br 174
(k 8 11 0xa12c460ef25e56dc691f9e89ddb54558b446896260d3b50ae43154228562a888fe3c63e765b2da5ca8ab333233f0e7bbd5a22db2b1eb3d64c3c588af47c9eb3cb16891f648a3142b15cc0c9d95593863a8eabc9cadacf3bd491f55c5995e4dced270d250b0eda06f6355e2ccc351a6448839265a244a545b986a17ac040b3698e7638e7214f551a66021c6950cf429eb793738d688993444edee719ce856e6a309)
(k 8 14 0x15b54c68987633ad8d0f5af8eb3d531a9cf42c5532d1832cca168a0230c778f581b446d9de81ceeb618e6dcc481c04b1b0ab3a7e4de06d1a38cb31d3b1624eb226160268cac68a033f1b703ab8b1254b5a138517284aa495a7e33cc781b46976d172254a94893b39d2b54d0320654ef299256a7588a950858c96ef1672b1992bf46bcad7032be1c6992cd9f5368d142e46dc0491849012c46db58bcc05094a8b9325790c236d3a48c255228464ac46189984c070a31aa33acdb09d42b02e31c68fc043d4db4acef54eb654e8b0f0af8f92730c8f31caf808c72ce63aaf6b5e59f0368d5430cd8b5309c293d15681d55a21c6c2c252b51))))))
(br 152
(br 172
(br 84
(k 7 14 0x579ea5354f96b447aa5ac11ea8fa5aa697b54d824cc9955ce24d22624453a0e165d57d8cb1467aa6156cb47ca7d756de282ee3285c84dbba91343eaa116eb2ae9da6c3889336932af26826cafbac35539686f255eab126633cef36cc787a321d677b44c736ef6a985dc2d0faecf46d9de42e42a991343eaa9d)
(br 92
(k 6 11 0x4ed672eabea2639e172115725a8fa773d2c551b3b44629629e8d187d74a395dbfaaa344b34c99f530915898aca8912c4c521eab99d48d46eb0d)
(br 76
(k 7 13 0x10d204a99b60e2af8686486a44bad44157cc9de39dbd27b3aa62f262a7b1342ebac10e693a1b1924e3692a2ceba2d4a354415e3d5aa461ab127a4f442a744ea7a19cc95357493a74aecf582087abceb7924e9d15f3d48aa2d1)
(br 140
(k 6 12 0x4a98aa893abb5344edf49eadb671de6d98f7b157530b55d975a68a7be97d534ef36d5360aa2b117d5b74a5472ad1)
(k 8 14 0x14a31d3b2113a4a86d20495575b686a448093a4090f778ab22687abdb62055d63b045d9e6719ce14abb275024a8cb858b58995d2bf0b44d0f6d9de29eaf3aca3a1eb5067d754f5796b7586ac44a90f47d6a15e21eaf3aa4446b06f215f0f21e779b77b54c2bd225a9835d9e8b515f2158b4452921cc89214eb530c52a2c3cd3a9f2545296b0d17639a96db488db2cea9abab51cea998e6da544892154d2a256bb791b636cc7b3aa6aecf444d0b908bb49ecea9a758214e6752d4f95e9116a44d233d1b63055b4bece25b6748553859274b54b55da589a75a22f6db3bd535750d1dea98af2961a4914649d5e528a51d7758695d55626294eb85c8489a166d9de42d133bebaa9b04555ce22c9f71a2633e1621f3353db67797586a456259)))))
(br 84
(br 190
(k 8 13 0x19709302a5a8ea2ea47a8b53acf568b1355087d558232d1f1b73b84a32c521a5fc5596daf99f63156a699f4729a67c3cd224239314a2ea7425b54d5171230533791a247ed651d6f47e9e25e831965aa4468aec68a570f14f99961a3c34539ee679570bd48db2ccd12570f29b0d0e7a699e55c2d1fcc8a3976879a44d9351f14af5bc8a2ea4579335296632b10691ce1224295dcc799bd5e665455b52b52887b45990f749db61a48190c26aa9d)
(br 196
(k 8 15 0xa6aeaa2adb092daaab44b55ac1a260891bdb6cef43553a6a8a43553b6de48593b33d6b5e54e4c8a2aaa6d2da46e8aaaa55a2294eb24c9b2d6912d6812656a2163792a2456b4d51555a7ac418e6dd56125cc86d846da6d2b539795ac36eaa246db094c8589234d21755a7b1412d832cda24c8f75a94714ea7aed2b858912a6bb8d86d9a263d9c6dded2b87cf4a2ada8da1e2574585895bdc9521e93b6d6b53c8da1e85b46aa9d)
(k 8 17 0x15d5b43d172910f51ead1aaac2baea51931e859ea43d1346f424c9135c98246c81684c1d49478ccf473aae60885196b9aafa12ae67a7669266125ac9b6848121299d4a32c518e86867aed0f9ea8a69c6fb690de88b54ccb6d7c48b3c33e8e4fdfd0f28af3d093d25b6d4cde4265a2029d7695c84d2485024cd5612bca7453d8246da26293a0f54a9335296a591a35514a5aa456216a913accab02d10f733d021148126582c52168d9214ac81265833d199b0aea4370243dea1de959a58a0df4f21b3352836cefb186da449920471459ef811d652dd487d856ab1d4875ea44aa4418e6920499aaa761213f3d2c453d8a9eea44e962595b5618c8f55750d18ea3a1e799a44e92ab10af4fa648690b28c9fbf90da390d3bde6878f46892f36d7f3cd0fae90f778d12c61ba91a22c4996da46f34d)))
(br 76
(br 190
(k 7 13 0x95984368ea7349cbda56274e69390a24f7564502544739268f962731cf27214db992a6958d358893e657960981545c18ca547a942939821d4b51b4599b7275890f6657225e4da9e5fb1c62aa2db14e639517bcae122cc87b6cc7bcd74428e6938cf18e93286e652c93a974d17284d745d726aea9751739013146da97512c6770d342625194e90d46589a886d5e487d452a27562d1)
(br 196
(k 8 12 0x1634d5b463b264f6de731de6d98f27214ba94f589b45bd27ba8b93067a28a9edbca6a8a9e9cd27e0a04958c1426da2a6c71eedb3bd2ba691b1634b28ea6a8b81a88ef18e77e4c63a567796b39dbc8516327cc96f36cc9d4cef2a727e0a5455d0a28f5743ede29eb193884d1d3764c58c9eda2df75a8c345cc6f57979535554f58e1d5554e979274b78a342e9693cf58227449d3a4690b3d48887adec99cc7b92a43e7a8511faad2ea2d1)
(k 8 18 0x2cebbabe31cb557d6ba18dba78f7a9d74245b75510b6d2ba2152b5120251ece24f675edb636cb3a991b77a1ac12da5b53a576a22375510a46d748dd456d9e8579833d5452ad117e4d89bb38952a367202a8d75b636cb3a98812544ed8a4eea35d958cf3428098b6d86c24cc877a575d43722257993467ab92a6808db3bd53cc94b86846ecea9cf5a37921a6890d5fd3ea3868d46571921a434e6544c5ae9673149d938af31caaed5512753d688d1434869cc6093a8594727122bfa1e55e575d588e70a72a36754d2a546badb05452accdbd27b3aa609b2fd4fc0c045fa9f0faeb1c4045cd5e73e86ea29ccf18501b6aa30d8490d4f4b112b3467a58e65095c813661b1e0231cdb87d7426d6754d8e6d9621b70143d4760a5443ce75cd5e5feaf0d10da3b46f227d470f5a5cae334d)))
(br 92
(br 190
(k 6 10 0x2455547ce72844361ecc90d4ae12c492b1ded1486ab51042a135d204424aeaa13f2b43522c51215d95348490abca1b9848c35ce8fde4124611b4b21857946442aa873a3e9d9b522b1)
(k 8 15 0x39c84d5ca110914799aeada486c210321aab14b690a21702b78d14ad7646d13ae8b7851dbf33555b5612375d1222378f2cd02d1dca333d11b426bad092b1b4a246c68c3ca2c250246d0b23685e6495c25221a31b42c8da1799426ab51242a9a1a514abdb5a37918a5e6961cf511a3793165e4ad213467a5e53d314bca7a30d8a6b898a722c9f21eef0ccc3ebb2b2f2a8a7ad17b8488ef2ccd11cee44292250e8443d9946491a889dee5199ea0546434d11de68de4688a3511de959a33d5f895a0424d2b5d893698e75195e7d146a510dc090d346f28c88424d762847d5195e592a6b5a9e68d543e8e786a569158d34664da5ad4f2d4afa8d02a9862aa2589b4af9e627aba8f4739de91d6b8281959791465fd44b12f258db458d144ec51c7d02468af48cf452ea29e963556881869e68ac4185636d25a28cbfbad461b89))
(br 140
(k 7 12 0x5bcbb2745a91f236f26293a2567b8916d9eaa26289d3153dc4951316fa31d5724d1f3d69a8114765420742b6aa2bcd34429033d5a8db3cc9313e959e6779b6a733d2a2dabcd357d031a6afa534a229d02754eb44b694f3468a9e84aed6bca9c77ad6bcad44e8de5396a308f56096119f7590d3cb6af2d1a684fa56a3dbc5469e22e6668aec51e6651e9e53c9efab1)
(br 72
(k 8 14 0x16d184b09d501314333559092a9d095a54a5aae4ab46da4352bb08b6b46a2406bba12aea2aaa25695176b6b46a247da123e73d46bbb9202486a24e986609512756a8105fa5451a1e8fa7e562d50f276e749db619ece92aa8d554568e244e8aaa74739ef51459512753e60c752ad3b6d897a3e9f95834abce786867a8cab1d458545574723ade4aab5a90a748f839dc91f2d4c340953c4d45a37d0bb7b8b5678f739d163dce74a9015449d4f84eaa2d0c8453a0454576a5a4e2fef6a9a544052a60d75b628c659865a97f51d5e7511b53f7296a744ade4b1967a3d45a20d2af2fc5ab9e1b4d)
(k 8 12 0x349d4a2979a694d3147529a5554d3aa7639c4a545793626e9092b4d1ce3692a755e7128d09fa997d959552af4d9092a9d2daaa873aec42a8cc74a8cb28cc71214aeeabed454a18ebed35555b53a1b74d18e6de54a687bd56424aa75828111a2aeb094728fa15e69a36eaa755456a2aca6de4555615b72a36d0b1be9a1d66dd34539276dd094dbc9d451555c4842a8cc740d452a2db4d15120a437d28ab69642c6bfee485a68a6aa241486fa750954083d6b64ad9c42cac67d4f1214481486fa105211b695a6d553ad1)))))))
(br 140
(br 168
(br 178
(k 7 11 0xeb29eb91930913b3ae664ae138517275e6463a0640ce339e56276c7132e76d8b914fa38c341d8cc90fa30e3f2b77a049598a2773353d623cd6351d2b14f3e8c24ad03a95c9335ac5cd3cc3608c131d6314657bcc63cad330d1de36d4f16264d155e20e77d3ca7a6697a87595158638d07256ef40cc95ca124bcc73bdd6d1)
(br 190
(k 7 12 0x5353b14f589826896d42481a95332b2669792f4f8c5958c12c5776314a57bcc528d153d5e84897a64c161d1c4e98a4c84cabca59da9e30467a0481a569961c044ec47e565dbac4cb0eda2670253c9b3ac5db0eb2849d484ab2567038d)
(br 166
(k 7 12 0x2d4d1324819074ad2fb1b0cb596a3bda25acb5528a72d436edad1579075ac51ad4d12d641d6a3bda3a93257251c81cfd5761cec51dc66d8bb73c2425f63b78998188fa9cb731e9631d2f4dce75dbac588b13052a30d0251cf3324b7a07955b5a345)
(k 8 13 0x15e5ccec3bd72579874f0f2d49922d5a24cbac818c32bc64a9464ae67630caf302b9a78b975cf41b7b960475d8464ea475a13c140879a56b91094697252b264229f011332b4add41e6c12e4c9425022d4c34244c8c70a53f32265094a89933c9fcec4ac0ccb68db43cd2b4c93d648db408c930732264c14a881264c968d145ce763ce869f8b398b9350e7a40c84a16da16a32586bce14c2db62a325c161460a543ad4ec1b44619a93257275c5462d7b4092a64f0a68db72a53cc3276808b1c6aec29676758b348572f3212c29854089d2c49d8ea79a0642c9ba8bcac4d48efc2a04951856568e798ef64b468b59))))
(br 158
(k 8 15 0x1532c7992d6a9e0429f21407222ecc9172a28b5d0992c116a52c07322b6b5c0d2114bbbad76722a69d4f03751a1608b359da2347236d1821862be9e695b4b5d15a3790c919254e357534b525c88096242a9468aeb6d242549a2b9c8832ce74594f5a94eb12da5cb048fb0a32eda5cb4732304b6b46f34d14e14ea5ba8a72e499408a7b168f15e4ed8767132b38088112b81608a2dac90d3c9092b7958857a54b5264b927ec59664eecf6d2db791e65e68e64d15a3890c3c082d54b01cc8b9264c12c46654b01408b3a073b33c99322b113657972c154858d33b6e643794781302b91de51e06a9d15a36509932702588589e430ca54c973813022764cb0d45e0b05020f301145c0b04b14a96329e999324fd4ec11b6a9a069fac5522df6750cb358cb3af23bed697ccc81cfc40d3fc18ef3d93f53d15a359)
(br 162
(k 8 12 0x192ef1335336c4ad72314b2af2628f55220462aa593610892c8db44c216a4899b799409534ac6dcfd5223eef54ca3cfcb0cad2ac11c6ad95952e2a3ccc1685792c3651024a98254d3f54d6666184a92553227693bbc4f992a3cfc54a96b5cad4e6254d2f2bea9b91584952fa5869aa9a7ac425712c097d13260e262a0f3591916669aac964a6ab2c94e8cea3ec7bbc57b3303296ccb232b25664d4eca5653750cb199240e8f3fbc8a31cc51a6cb93ac27c834acf244d591b49554abd62d1)
(br 166
(br 104
(k 7 16 0x2878d5f433cada3fb116534f95426ce59a3f8d9d859e376f5ec40f1b579b94b958e336c38d1fc6a03955b4b99fe244bf5255d2b4fcadec6da5ce444ea0212b01ca85ed213ae842d4753cac4809929dd28b12776238d01614cb40c29e7f1f55f1b59053cfd43c6de4ab95749d2ba385cc7e7e1c7092e68799)
(k 8 15 0x1ce61a9e628f31d4a52754f47067c254f15e34a1230a9f1a4254f29d3a62aa456d4762ae44291a4253a44909125322129d2248a0d25ad4f42a948d2b29d90884b4c214f284a8c84b1c894a8c312a4cb4c9d19ea3186c740c046798e0b54092b09448c1adb0953cb529c3098a27d63286b3a7f47848a3cece740eb27ae34539c63d54937103010c35d8812a54f4710254b159259464b157361202ad9c64ad594c94b49c4aaa45195e54dad4e3ac90cec9fa868fdad6a3aef20b53cb3281254b0aa4c4ac2627525d6b25cc869eb113b50dce4dcf34adc61ce8d18e3e9361ccbb40d5e61a5602102d49f454b73592e58a0eb2aede819533f26e9fd5c5e61a4a9534b8f9133d416e779da06499ea9b12a86a0629d763164e54abc90ae45da4e81b0e8ec1))
(br 172
(br 104
(k 7 12 0xb128e51d524c9638d1815bd7b9d8c9274a7a3ac650e9640d53ab9675ed5399d949da864eec61734753c67d4e664ec8093e79cdca7d0d2fab9479fdf45ee76a393ba59675ed53998a9c0591ab9474067f6d)
(br 88
(k 7 14 0x29e5ac345a89fdae2a29f15c693b27733276a715f4ed925dd3c9dad6ea2bcd328c6d0b393a743a8eb36a9efb212669f87a8b59ddd453df64253ca72d5025b42caf24cdd52ac113eb19e65d4598de3cd177d1e6af8b928e7667e145c9b422a0666204bac850da78bac8475c34815a86d435327927e51c314b393aa65199e8b1be661dea3a2c6fa78f53ac36abd4e51d323aca526d6aa9)
(br 96
(k 7 12 0x59c99a8f0354ca3cfc8197240ce70c51ac68998c35d9c68d2d4798b59da76ea21255d3b61a3461a76fb212c251cbb9d93faf8ef36de630cb92137d27f750619d72a4c96b65e08e76346497679dd44edf642812a658e7e57d3b3ce424cca730ca1b02412065dbd6fa3ceda951c638c40c244ebd513399365944c91b153155e4cd4f29d72a9)
(k 8 12 0x8a93abb3cc2371a8a89f628842141d58653a349d8a8a92745293b332875bbab249da7e4ef2a50d3fba8a730efa1777562ae4276ea36842a949d2768dc28db1b495448a9e049fc2431cf245302848f26d15e368f21a7534feea954cc04228993692a2e4d0af23beca2d62a16b47c687a64aa6c219f8d0de4596b150b29d19e5fae642711ea36e1228c9d31cb53c8893245a8b5d6972790bb2249d316762ed9e79aa6c21763cd3a2754a5add452df414f154693ac918e26e2a629753253aa9276aba066498ab9908c722a4493ac90c72d58d4493aa92ca33d1324ea38aae451eca8a8c736f0a54a670281))))
(k 6 10 0x61254d2a9c6849a0673b04c6aa4b98a8c129ebc98a8aaa462ae462a02c9bae5452909102f56089f8f54268f8d548c18b3abccca714ea558899ac5737d))))))
(br 168
(br 132
(k 8 13 0xbb137b7d5c3a99ee727e5599eb5abecb286979434de764edce65d7495ba2d0961675022057250cb7cdd9375065cdc9ba9eadceeba2de91325474eeeb8913b2cf95ae84ed7691326eb5914a4dcb56890d0ebb7977374ad22555737d1ce4ed3f50e1e56d3318f431ce75cdd764cec617e4aaed4b2cfb52669d96f2ee877514a5cd968e4350759d5b176a38e741d934390d344fd022fa5ccac95cfc2ae5753c29536881b77d95e1471b472650c6589536ca39d8d155cac95d4d7745)
(br 144
(k 8 14 0x31395189a7b0c79b12244a5bebaca393756d4322aaf2967650d86345d759156177073be9a1de911f4a5758488faaf3ac579d6ccd1c75dac819d78357c579d6c1abf89a798b58453cdc7796662d3d431f473a44a50fa3bd2252e254d9d93714361a7701346b2c919e4b4c9204409622c6ab7d535d625b5f102cfa791540c8aa068129ea18a39bb254d10258df6764550314f4de8ebb2b641d036566f63058c0e6e5e45fc3686f31079b93742d07ceb26b2b9)
(k 8 15 0x7396e67897ab2993244c8a764ced5e25e9932587152b2648c9566766242ce59c0d3359325873d2b25c83bce333d326489932586264cf5cd3c4ca964ac5798f4f97864a666e51e86eb0c1cdd5b4c8db595896492b4fc75a8cb152d733b8a84df12409a958ae4891895b656991ee758f73ae3e5e66ec9a29892c4302a2e25d689179625865154d29b7929ea2e255e990eb10fc4cecc4d3d220af42e268ac915e58c87ac699325867593b192c33af0aa2d6458d0f42e3e818c395681ee6762bd1f40ceb23f4f23e59cef124ed0b26f03aca9ab99e8a7aca41e8a44d6456676a6936758ab2caacced4d57b24bcacaa693d436b24d8649cc4f5334e96267c0d5e40d4b75a645da064493b6493b33d022153258c67a047ba64b1326ca53d0721b65516b22d485a6ae65ad1)))
(br 144
(br 172
(br 157
(k 8 14 0xc190d53b5240ccfc270aa9143b0975ceb044899d58582585927526e1a25abdce3152cf89a069d1e655aea6794771ab62baf733e264dca399f4f56e06b116f56d4e618e384851ddf4f4de061f48b30e26c526ea7ace59d73c183cad68ead8b739f1a53ca794f6750c4f95ef720630d4669976cfa698b0af27ccf1e5c67ad9c38d5eaf99f4304fe76dec1dcc59dce67d3eba1c7270b767d5eb7abef717f4f96150d5ee71625295b424ad9e56acfbec042d471956a716b13b3ab616b80abc739c6cf31e9e3dccf31e8715)
(br 121
(k 6 10 0x9bad467b44a1d741e495688bb28d622bd1340d8254bd4674b3b0ace9baaa16aafa1c9c53bac4fe26868abd0e2a4350345562b9)
(br 166
(k 7 14 0x32d571ef2d0b165aaf3f103a7bbc978c598b33b0831d3b09116539a2a7abcc349c51d3a93986a7ccd2faac1c29f0355d6262856d5eb1978abac67f0d2fa718afb99963bd0773d0caaab615ee7a798653cabb0e5e18f7332ce7a18e755e7f01)
(br 103
(k 8 13 0x7aaae81a946188b57861abca5348c32d4f226e8b13a9f84a4440d5e15f55077a272dbc8e440d5e7548881abc794a89b903aaa5a5928eaaa5a794eb4452a267a87f244952068b5789b2944ebd51328689881d1d5da7abcd239d5740d133d44d91545abcf2b10a5a9f0750c7bcdd135d913314b1455220e39b903a7abc77a072744d3ea917652ec62ed1343503a3903aa855e8e61aec9a0debb2bd6220c9f62a2ab9)
(br 85
(k 7 13 0x5fcef18a80a1b731975b19684d54b3aab2f21aad90daacb43d6aa2e60e2b630eab07a9cccad9073bd274beab4b15dc09267aa06658ef152f540c71a8ecbaa97313ef540ccba997f326af371c689967555376596743537abcfc8a9c65ecebb992631d7fab8e37a99743)
(br 58
(k 8 15 0x24c4fd5d03206969ea4b6123ca547597d7a8a73492d84a7449aae81a5ab5081a74b580a04348af1a60224d2d55e12911733d503aa85dcdd3f176a5d0efa0db9ba8701aeb445d5154e9224dd4324ee68187ba0775576ae2765ac92061c6639d6af1f52a25abebd53a2ae96a06af5a8f54050240496aaf094887adfc81c9c7aa8d622e67aa07550f59ba869fdf45e68699d75a2176f73bc4693ac73ad93831755f6027a9574b4f51de83a44beb4451ac6f2176c13447aac4bfa8e792fabac244fd43bab26c214357e052d40c424796898258bd6ab5f)
(k 7 11 0x1013d4ef0b9cf902778739eba3a7cdc96d2ccf9de49cc7a795d52eff430a7a799d4d9c69699620d017acfc939331d72fa795b1eadb32ceb9b8f553d61a597332cf555e863d67e204ef0bb978ef99d3d4b4fcb99967ad0cc64dd4b4fc59d73579967ad0c628a7e562a50d094ccb5ba89d3165a406ba2a483b44689737911a5a92301172c5aa8fc5b5f)))))))
(br 166
(br 92
(k 6 9 0x11355ce7276685ce604e7cc90b1e65dc6d07dc85dc6d0764cf4b08bb555616650255f423dd92c524e5d893abce755f4228e9da867d27aa5c094f1770b41ec2b1)
(br 100
(k 8 13 0x41e662467b61323c91013168e7b8919ee24538a76294f998cb39e7a7be643ad8a9993b809ee4ed2744c6892745a6ceb11a42b0cd24bd272573b27693a6c95a9e93a76c33acfa434314b1a7c1d134f523a91eeae901a796b28f4f3e961999474cd0120f3d6194f4ed2753a9477a8e2c2aac1d471873d50e4e1a4ab56d6b30e2650dd62274749d579d8ef28f0327b871df5ba7e049fa5e41e66286e73ad07a3ab65855b59c2ae0e80d54b0d0def09)
(k 8 11 0x2749fafaaaac2d08a1e14c4d8455d553a23d672c2c2d0c4b547838e3a1d552ad1312d083e90aaf2542bec2a58089d8af20ee74aaec5792ac32d4ea44d0108117e9534a5b6125a44d07ccd553a9107b943555ce8d372958094309f7392a48c04ea287615553ac10bb4ae7a4e94f4353dc08b096137d3cb5528b129ec51a233e9f3d4888d18444d2ab112b4d95f3d107c69622be7b8116a6282ca556215f0716acf3de7a911615898a4ccb59ea97520bb31c4d839a1606878d2ce2ec9f3032d51eaa1c6bb27e8650d3b20caad1c9f89a7612a9)))
(br 190
(k 8 15 0xb12962c67789186317437a95379179a9897de68e56e76a5c24d492255d4b1a4a1ee62a2af3750ef26a5812877958ae49fa867a986758b5274c496ad113739e023aaf25a875408bb49d3ac11334dd1e51ece51d534ff1a4def25e56723d3a91848a53d459c73c368e4ae7f09213791672cd3a3d6f221052c35074ae8e4ae97a9084cdd43bc97958a455228691297a90bb34de43c93b52f52bc88f50d79174a19b522b15cd846884eb456a2d451f32b0a743aa058251d370eb8d081b0947cca75223acf50c21851a41c2ec9fc0cdd2b4ec255244cd09625098250d0740d52f530657503af99e54a44dc8ab3067e32caed5e6f09bc9376e49ba86226832ecd250d37d0de436ac57355)
(br 196
(k 8 13 0x1272b65be9f3b0a7648a754cfcada7ea3e146a49154c54324912967e42e972d147a794e5a8a71ea48b44b5b08c33444ed86539a3952a64069e4ed4f5395f2ad3b61dd5922be67d1cf30f54f87ad7ccfa3aa6f33d0d17aa6e2b75315f33d5e73a5693d1d4b18253d5bc68c162cee122972b1e66795f33ea633e9eabcdc344b555abe53d9f3d18ae0915d3886d8467d6d4fc689f53ccf51ced5214f93d1c2ad5fa9aae57e9f372c23bd57958a51f509344a755e6e2bcefad8b14055ba7cec509ce658cb75857c6d019d93ba7cf5935d)
(br 176
(k 8 14 0x79a849ba7ad12869bb0468881abd821d5426913a6098d3149d488af574b5095578956149bdd6f215ed10ea95c68954ea441d5225a93ac13485da549d09d5aa444eb0503090ab33cd2408812ea8d268692053a628f5294b1b0eba9754349a29cb59e8eb53e2a690c29e98a81d48f504ec24f5558bb0fe5d706a7d1ebe2ec91679e669bcaa4629039e879d5e2a42d032077520e85a073d19f153487999eccc5481b1502b9133267754e90b3dd8a0c33498a60d54a7dd602274a124453a94b99e81ee7f304ea55d5655ebf5518a3ad7454c9d99743c6dd6122764ed4fbaaaac52aea7aeb0129e22727a390144d4f9d9559be344ed9630f1f3dd48a1e342be559e727a395f54e7e32d736056ba1d54a98afd1e9e9f90953e87752be9994e68cf732c9)
(br 174
(k 7 12 0x81226759eba114f8a883a067a40c691ee40c570250c41d67b1a5679cf7424f4454c5a3a9639e7ba1d4ae428e9eea5012aed19392b2e49eb45d64f5633aca9d3c80a7aa7cef2227aaf61cf70ef9ecec9bbac8a8b91d4a59eee702c912739d6b57e02abaa662c7a9cf67a3a9639cb5b06e342c499967390b012af3b52f22192754070309)
(br 170
(k 8 15 0x1ea34b04758c17ab447a8b734a843a8ab4e9d13a2390eaccaf2694a9372869f8bb9b9444e96a4a9a42889d34ac649e64314a3914889ba676f26ebb49c55abfd10afdbc4eaed4bbc9a58240480a758140c24a7a2633ceb488ab3cc6914e99e85ea50cabcdc32d562459e6906928f8d3089ba8e694e903810e3a1a97918493d2262ddea691d6489474f5eba120752a90a1a8ec3808eb6896b2264134752284b59429d0b9af6bfc9e8e2167e3ae867d11a409013450b0935249d4268a47322847d244afa2675f24799132acf3b9acec1943af95fa9e64c19b31febe55c27021ef434fd3dc8b24648f544f522af4320737057a34a11c8a1309a4a1a6fa1bc8f32accf0a15a9871319f0b19f039e8c920464aac81aaf5f33d8ab9)
(k 6 9 0xa7b02d0b5254c2ed4767d3c81d7f32b9153c0b422bec32bf4fcc94fd4b2444ceb529ea11367d1c67aecd23d742206d11a2609a47a95268e84f23cca39e629d7669296a3e857379))))))))
(br 132
(br 162
(k 7 13 0x15d54c4a8cb54cfd2b1914e856f235db297b54d3f3235d62854aac54aba4ad36f254d3f576b2c11535f49fd95564fd536797f2ba9fd1cc9a688f8f74fe6f790519b73b2ae569faa69d0b99472b5ee764ad4f15f1f9fd971250caaa869bcfc9baca17f1f50d3744d745999f53acb44839ce23d552ccb2bd5431ef379f84fe9b79224c5ae8b2bdd3716660d8a36cc5c4acb3b0c66589d31712b2aae5761)
(br 150
(k 8 14 0x1651538913b86d649f8e351eaab2a9a089b2c35671533fbc9674fc4c95753acb04a1aaa59c55cfeca1933f59e9a44c8fa9f3f29a9d87ab32b6a7579e08b2cef23672f2b29130d15753acb4489ab659686112c12aa28ecaaca061a2b22e6cb0d31ca1a1a63b04a584ecec67d1eb250ecad1b38d35b4b69a6c12dad1a9e042ae869db6a4fc86a7eadcecaf9569dd0ee66650d276d1618c73dca1a97830d260ab73b33d0218a2ecc5a5c342cb073d6776754caf99e61cfeb22575f33c4ad3f7b8a9b2cec95d2f1241c71d0c48982859ee3dccf6898f670b3409a2489797aa873f2ce59a867ad4e9b61)
(k 7 9 0x4dd3f27ed109580acac10954895d35b99688eb25ed336d837912a6d8c114765406762fe6e38d01a1e04aba9639d3750eea326ba22444a070238ceb68d64b29655ce66392892df659d8eb39e7e336aab8cb7d1c63c068761)))
(br 158
(k 8 15 0x1b663d7463a5423f16aaaced127659e9e6d95359851c9d4f63849d8f5d4a9032aa59d75530adc9d3b53d5e61d9da257468d3ca992744cc33d491ae85ad742498295bae54a98c3819032ceba68d97329930a4ecc3ae9666155d63846d756754da2c916793a7613bc4d75936103d4af196c387b44c7b39331876322a30e66132c318f6f58537938d11965fb0ec767122586f65ad9359d0fb78af29eb3a0ec3998b5196c35aec7550c1618b50c1b398ec33c8a53d4810f68ab0d32b38191558c61ccea62df651ce81997272de2ce06f5312a3abe7e26eaf3450310739db69f98e162c160441cf76da0663e4da722661dff168f0c753d3b5785fc0dea156a79965fc0cdb31d87670f7689b62bcc363d0c44d374c9924ded61cef530efea1acebb59)
(k 6 10 0x9d9324dd431ce63d85924fc2bab1362aea64c0b255e61d3ef226c0c4853c922af30c53d5e61dd4aba869be06b34d))))))))
(br 151
(br 172
(br 132
(br 168
(k 5 9 0xb3176c721edb1d6d1157c2b3a29d5768985649792fb9d0e7839ef8548c8487ce468a1f45)
(br 144
(k 7 12 0xcf30c5f6b6db122d31493d53ba193ba793b5f6b656d4304fd7875274c54894353ced7669bdc83a4e49d662ce83a4f330a729e4da46024eced76e718a3dcbc8ea629975e677326982eef275274c548bac55dae6782ee966bb1a2d53abcdf63f0b)
(k 8 14 0x9d314c918a55d3aa930aa293f27f854369a2cc51b6c952174929286d3455e27451136dce53216e5fb6d0b1b686aed13011666d859c9e925250da685dc4e8a2ec59a8c4cb1cb51524c9345392a5a9d444e329db8a04bca9244d8a4e83161b2d52545c8839e76bb30c9f0bb5794d30cbf87b6e0291133315676d86b9a6b327655b6ea69f9472b6a7ae2b3b6d3f23f53968549671f49e922cd0f2deae97655d5313a2b0451d5e5b93351d5b87a161775b51cc78395b4ed331525589d9d8bb2acc399c1ca4c2d9e13914980a248fa4e9d273659daed0b7b8bea761869155ecf1f23e99c65d6d1)))
(br 156
(br 144
(k 6 9 0x314a794e5a98568ac4324a94e9625566653cf5a3c0c5c861cc6fa59d5b192589734fc2c54c68c34e8fa5557d5a85a74a2470b550c3c2d349ddf5a253ca7344aaad56301)
(br 104
(k 7 14 0x6b2e5555597655585b5e64619722755e911865cd5c618c3799ef0115b4cd3a5b585b28a3db5575885d9b6af2dcc78097317f2b9e76d56c1aaff672cab6ad29b9f71631cf33bc5bb8c38d3a58acb2d4dc277237d8f92d574c35989d2c663132da2eece599672cc57986db9e9133d6b62ecdb2ce6e989314dcf561c81dac2be7a7acceab0f09b3c831215225553261555405125748fab785555630d)
(k 8 12 0x4f52d224b5a9eaee449ea2ab8aa2b916d8aaa2455233118e27d0331d3a4a903206c75a830e26db23e9f14e61c344a9f44fa1ab54891347c44db651cc347d15c29645f8a336d86638c34cd666d10e59b1a53efa2d47b95f4f5ac57b0f0a29cc35ad4faac3487a3e5190f63a5533012664c96a6d8b3a9a7e255534fcdbcc8dcad56b28f4f868aea1a8964889bbc47d330322687acc1a6ba5c69f0d5c8666da43eab6b17d8aa3f4f57662b1)))
(br 152
(br 104
(k 6 10 0x1734ec2dccf5d98f1f49cab9de55dd655de719157bc9992a5630d0aeb8d7357a3e9d97951d3d17675c7eaf1315b5adc66d93d274b19d8c37a857b6d4b4eeaf0f)
(br 92
(k 7 12 0x16d574c52bab14f485a26bcaa21a65195ea72bb4f265629ee546193234a9244d0fbc90b43ea25bd4b49d5d0da9953d6375242a98eb2a7735789f2a4a5bbca9ace3e1877516b7d0f38cae63de9e245370d2febeadb5313671cfe7654d4b176e344c79a1e89cecebabc5555)
(br 88
(k 7 13 0xe3674f51826909e39d1f48a2a69aae49d154644e982693ed3c47da657927294af2c8a32bcc18c89b2bcf554a9c47ce74ed22579d644d0fce8eb26887b6cef28e878bf10235165230d3490d8c89da26671c6a7936f710f9d913abcfd52b521e55cf5bd93b3d6ce44d0fae893c4c69acea6276af39c89d5cf59f9137784916a912a61a99)
(k 8 16 0x31d6b07a964694eb0c61a1a6d98f4f1ae38f3a42a92b510d5d89f36d7e628dba790d21edb525861030d27d6a910912d60249d3a1c73b50d4f8a87d2d4539225acf44f92315276ab8ef8fa746223c931f49d14e81268c31f5ea1c6a726c85a7426d2742d1343d6a61b6c26d6a53b1cef348f347c8fa4f0ba4838d5724cf547d024ab0c77a7e4853a4aa9cb58cb04aa8da428c74e90b5a895434db20492102b536c6da7d221b495a8839aba93c4c7389f1664f9644f8c6e23cc591a47793e31ae89d9275747ce740c545aaf2b598e27c9752e7f0f608cac553d1c48f9b49eae6ab9ce6b6a26b5828123e62a550d8ca646da1610fbc9574e90b9e8af8ab05323cd0b2044557662a4471c64718f547e16c153835c9b1c642a4643154f56aa9))))
(br 144
(br 90
(k 7 11 0x276a529ed7206c3186579793489327c4ee029b3c861a4e57bce32c12068588140c9da7c71a164ed36619e60291057c048195e9d9389d54676d1081abc80a32a59d886acf4f15f435564eb104fa4606858792149a3bd0ba895d7044ee86ada9f85166719de27cb33bf0b19286a7de62ab92ae1c871245ae27ed71ee9fae49b29e918a91929481c9d62a9)
(br 104
(k 7 13 0x13352d862c55175c7c5c9d749266a8cecf5151759727a87a97d5cde501e2994286af5894fa88593253a2c43aaa234a548190b3ca74b91c8cb9913a5c90e21b3b4d8f7579eaa70c3466e6436ce27c77decf7a48b93d66e2ec9db269f5719e7995e2acf3619d62ce71b0cbecee0229cbb0c38094fbcabc68579579e4c93a97d5d59d20785146579e4c9a8881b0caf186579e481b253a91)
(br 97
(k 8 14 0x28c5b94653aae8aa74c519e79a9424c83c0d3a1e5462e6f338d0757a441c67ac05794a8f54e8af488489744e9ccada877b16e57d3cd222ab3122af1eaa33c8d09d479de4ab91a48c0449cb253cd29da48f51e67d2ae952a693a748aaae8d8cb045d8bbcc8a3538e31775f33cf3136f255c91628912bb6756d4325aaed3ea253d795cd0319e4f96e6bced578aae485a5a9d94f8f91f53f3241cef13af353943296a1a77732774f8a84fc7d4fab81730eb5e744b2934f2925cd744e9f522c9)
(br 83
(k 7 12 0x11f83d2c5599f331667b99f0b2328aa16e313647e168ca2af329eaf152859e6778c5544b12868fc55722e463b24b1528a1d751f1b663bdd5f3b2e63ccef8c936244c12e6f250d372177326eba36d0ba7b5c4e9025c9522bca9588b180a0ef52024e8a9428ee3ccef38e76ab8a1bcd5f27)
(k 8 15 0x206b9324910e354f5e2c4c92e73250e2a3ccdb2ad2240491324b9de9cc6649134e921af7da1ab77b21680bdc488b75499241d155ca7c554c12a72a2a51aa98eb26ca513659abe4e2acb32fdea534f3166ab5c8ca92c57c9c55ae455d4dae6f1a6c38a3aad3bb9abe1ae57b04912c42bd3eb98a949a689134eaa7d2f67b8e331469a0f512ce5e687155c875545922bc71ae5273d5621c6544b11727bde6fb4318b4959e675d23e3894964972556025353b33f16719715ed79a9879464a92e43d56280a32232af35cf5b89d49b951405b6859375dd7c4da16872b642d5b868b1cc9012e5c74d37885adc455576b9ea4555757b042bd829114a4ec9b36d5e55e4e7aac442eae48b24535761eebb9d8e385ae4fb4f)))))
(br 140
(br 104
(k 7 13 0x4aaed2726c4fdc6b944c2ee0e7798eeb10a93a2620e63aece3759655c8eb2e5691e4c11d5015e78a651c67593d1c6b115e4d9869d2e3519696f2c487cf45d99dbab0b512d3019d96f43d2752c77ccee62a4a5a66c121e77d46ca1e4a9306936d12a47d3a60927438544c14095242bccef38d724d95ea70c3a66a7ae45db0de647d0f719277784f4b94fc7caf31dd757)
(br 88
(k 6 10 0xa8e14a918b5f70a29d537b29e5adc449eda8a9a62654f59d4c4cd574ba2a4dd53a593b93bbc7795251d3249d4e3bcabaa56b3f2d6a796a2d4f253d530d)
(k 8 14 0x4549ea2b6906d4e8b58a9e4a7a665aaa44cd52c913f9eae45c8b52945aae4f229c55ca73989d2e4a54f8bb26ca52e513bdccc44d3b4f2d5528118e6da7e53cc313f5998eb51534fd666d98e99224f22d489b4c049f9b66391208b850fa6d254c28da4ac0459936759576b8b33e95739c77d952d18e8552a05325c53f14b45502ef5c8890c34cf0a711b6639de8164d4475871a036d16b1534c705024a899cece762d7dc29537b6d89726653aa44ee678b2677d4ddde2653329eb596ad08c31b7332d6a24f56b4ccb5e0a044ecf3619325b4fa7aa54b58ef24ea5accdb6189db6e66164815ae14a7a66a9a99573d4591b4c2aa238ca7317828112753a5453aa67e4ec29e763bde636d57331df6b2ea55f2280d3c5d8f3a5b0c79ad692c1)))
(k 8 14 0x3053d19148c341c77918657a763e47e7a1726195e91071a46cf072cb0b26f0f15f4dd22aba1613b5dae4c3176af87cf6a2d114f938915a69a31c6196663c7c5994e2bd336750c2655e29f0361d462a40d6f06932586bb1a25a9035bcbb61e5438cbf6d827a65af1924cdb4a7599a33310a30cb523d43123552ce0623d5535cb3b785a9870354d7713091aa96d55d6621e30e0f031a35ad4f81b1ece9f95f41e93272864d95e6189929c4cb0db614e61b6d034f8c3638a72d42c9029959c567b01))))))
(br 166
(br 132
(br 168
(k 6 10 0x11b0a78c9678db6ca1cfc4a93a25d454e5314c8d6a0495575122655d28a8164b1c3ad0b3de3e8db44244e61a6eb4f96a7b95b9d8a763d3b578c973aaf21)
(br 144
(k 7 12 0x152bb21ac2b245fa1ac2a442fb314894b465822541d77d4892ad1122c9307427513e54a8ead99e1721768d54936922e4a91a753ee261c2e347b8f71eec9529823dcc7344c14a859d777357cd0e35855f523010eb8c8abd246d9d731be94f2b6a7ea51912254cc6e241ed256d5723256d6780e84122772fe3ea7a868cdc464e670a9d)
(br 152
(k 7 11 0x17ec7244b921a6daa45d922d10c74c8db6090b3dcdb688b518636d6a911ee67a6742750bf30cb56d9721a44adc58242cf736da202575342348e4268a77a8d26154de436d4a36d222bcb7a724bb1d32524912e2a4a3452ee29560c044c94959953525523dda224c8da1eaf4edb69d)
(k 8 14 0x15e5a9d58d27463579268c24eaa49f86186ae431e3e13c655b5767bb244c89f5c952264a9c68b90cf8c973a1634c231c86ad4c93a8a93253a8105fa14698685d9076196b0d27cea4ea4436e8e2ea4ad152d1a624db70dbc9134b4b28f730c36e221ab8d1d0bb482de3ed709336c51d090234aec7ab1abc875aa4dbd0d1c86dc692c10a5304918685121a914a8c714edb18e4fcfc53aaea9a7e5bc972ed8f4512e5d8815285fa8c3c90aaf31d32176814a88d255830db8825c852edb71ba4957294a4a7431d2a8912a44ee2c114aa2b26d2226c72ccc3176890db5f97661a467301176559864ed8e2de1628eaf2dc99a8f1b0bba3c1d0b6d92736d0b7b84cd5e63c4cc1922abaceae947a4c7c63c6dd6d1))))
(br 152
(br 164
(k 6 9 0x244b56885db44c1bc8d11c65db053a2e58b1b1274e834932c130d4f6295dbcc2c8daf25d557a78b7af71b55d8701)
(br 84
(k 7 11 0x16251d837913a42d8a1a4f558867c64b14cd3c46d1929e7bc7ef25e5399e94f3d56226c42abd3ad12728c947485394658a53cd19e89b4e8692556246d0b36ef2a71399e8e711343cdf57277194e56217687c6ef2b5)
(k 8 14 0x53cc3242a117389b44bea5693890a9e023462629e1eb109d08361a9d4f126b540875e1d7915e36d6abca9c679ea9e8eb8fa8f4f5884e982c35cc546fa5b9b73b2da61d4fb88b751ef3571624e893759b6af68c64879279eaa24e8db2a37d555a221f8f1ceab9eadb12287a4d4758895226d121a3462687ac67254cabc357111b6d9de2be1ac1057c3db677a1ab113989b46f24aca3e9428cb5b193a5e53d274b13455e31cb327cdb18a58a55a73919e62a1a68ec436eeac10eb618abb0cb5408db68d46329915f555998d8e33ae325e461b14b12061a14f1944ce714f8ca1a89d5c8ca733b7792b272bca64909de86a7246ebabca9cbc8aba0539a89719ead46092ec3139628d358d3d6616a815c50d16a61c4d0f4f863d024996f1b42d131623de3f732f28ca1a89d5d3b22646dee24d4775abda2b9)))
(br 144
(br 92
(k 7 10 0x1331478ca0ec3272c78cfa39934f1a6b9aae939d63ad3b49c83a334fc6984538e342c4f9f48da16a7a790d5553919349998d361b14ab899d8dae15e96b45d6286815c4c99dd4429cd19d957938bb49c5ddc5694e69eb1)
(k 8 15 0x1492e23145929f1940b04206929ca84d114f8c9273ae72b121a4f8c35dd63759ae4ccb4b0cb4b46763dd5b9390156cf71afaf24e6b9d661d1c49d3a58b169ec9152538c9184b1ae8b14eceb68850992732030d4e586274b4b045a602d10d74ea02b4a72a12a41a74757a4e75ac4759275d98d4049d61b269e690aa68438d0b509a12c5a3552766b94f4ed87013494f1a65396aa7b04a7ac4d08af588b534b46322c49d685539514f4ee92b49694e5420aecaec6759579da4ec31ae61e7693a9ca1a93330a36288cdd5854e9192eb496456980d3d9236c64869286733b3ad27588c52c464a72a4cccb554a944e98a60a023429d688a134481a02b19c89f2072b3423096262c34619ae93a9f070ee4fa959229e49d4ec52c55291))
(br 128
(k 8 12 0xa79f56d1a9d8a94ba9754cca76b8c961975a7de461aee29cc39d8b6ded3355e9f49087aab636188558c6bd5e9f6931aa893b53d3742e9230cd12274fb4cf4b892a1b73b5e54e25c64982bb52d862af132db3b68829ecebc98adb18ed755e9f1922651579538adc3c6dc4e661771f0c7b187d4cc9957c4d19a790344d0f434869a4276260a29587a1aa110d818ab2762687a658613a5123e1c667abcc789a64a2ac5a339)
(br 164
(k 6 9 0x5c95224e5db0c3d7234f60c64869714097121b91488252256d4f52d46582c91225d5375a50b47e7a13a44a44b99687d28ed08eb9eacb6d1e6719d6b2ae632d1)
(br 168
(k 7 11 0x9daf2a70d7c98a55b6965c85d87ae1696812558214bc3a0592c30b9b889f9deb90bbcabacd730d02b51622e4c92c6e22c52a81895ab73b87ce48f97946e5a3d6725b4b9156ca957b685da72af5cbac2bdaf2ceda28d3f5ccee32d1)
(br 140
(k 8 15 0x47ccf16aa92e45db24c38b4e1d32665926649d9eb87538eb173a35a957a7a042bc5495f3b15f275e54e2a5995a457a4e47dd7870a975de56a2550d2a4779b654e447594a5ca36abdc69eb11ea4ed275e54e1f4c3af36d2e56a2cae32dac78de4996e64c7d3d0933d50264e649ea8f6929779618f52542eeb68fe647aaa49ea3fb1a7b04596d2bc8bcd950d53f522d38323f994aca78af9d8af938519571f38dd7a93e8e32965c673655ccb2b4254ccfb8d5cbaae29cad33bb68c8b32b4a7233cc24b5991cd94a38a9468a742cf457ac572d1)
(k 7 13 0x10f57487aa452c345c61a1430d6d90d4f99154a4422771a7a6629d4aa2ac48689f2cca943d0d50852ced271323be9e99c4c59c3d62b90bf7a98632547578772dcc72c69d19f3f1676dabc67861a74afa28cf2fd225cdf4a2973690b7aaee333d5f371225ccb6265b4719ee91224a7de45cac61ad1))))))))
(br 178
(br 156
(br 128
(k 6 10 0x1792d4a70af4cb0d091424acdb4c96399051afcb330c4b986c74c9626d1038fd245d8515a86db0cb33dc89a1e7babc819eec74c8939f43ed1562d1)
(k 8 16 0x10f227795250920689ae489a2a44ee22677145572a10fa4484d9b485549095a8b5afa6f103bca93474e949554b68b73ea13b10a1b58b73ea127a9477227aaae656908fc0cef55b064650faf91979de484a26879858aec4818f7c19155590f79a77c164963514719735f52d8f83ea669367c4c89b0a5cd3747ef31515b898db9ea6e3de570f0fa5cc653231f034541f533a396e63ace96ad3130abc4eda849995cc6415ebb4ec71d6e264253b8c8db95c3ee2d104ca671345572614a91735dd0836d2bb694b1923289ae6e2173ada8f132da3ddd69da4e7d17136836abcfab916d55d0f47ef29ed15a2b11124ccc35c96258da21f4a51deb9324b11335add6d18c861ae46c56b75a76d18a8d73d61e166639a31f39c68bdc95c3e1351))
(br 164
(k 8 14 0x30ebba7650e44a7a4eb6b057114bb6a7652e9e2da52d3e4f01085967511ee4fa02a3b46fa3455d546be294a8e3cb740459b5e961ea48dc551304598bf2cdb7018d8d341c68bad5f1d683d2c51cc56dc6c5595db990118ec1346d235ebf0b958d71670115f6b8b780a8ec13464f09077a4722177735a6e213b4560a0e5cd272d72b859378f91f689272d6a7a6e1865aa96d31b80cf414b33548bb264b91d44cdce9d8494f426d22e4a5a64c9059c245a9676d295320e795acca5bbd723d59281a88759cf091d693ae493a9699db4f51275c9337af042ee1246d2752d727ae44b5a9e5c96f1af4b2eeda4cdeb516088d976a5b6c4ca0e73b1c3d70e84ad6b380899bac691b675c249da66a58f3a8db4a88c9998f33269693ae5a319)
(br 132
(k 8 15 0xa9bcad2c129618f474fc5cd0c8696f4bb68db14a5bced3f0f786d2f222e491306f37113fbc875a7ea1a97792276d29791b894353ed2d12e6b382eee6a5cacd1808859725d98aa91927117352e56c11676488d60c04d1c890b08533f2654977132bea5c6c898c595a870fb6863dc460aa460d745756775a2687b46f212b53f2371226d1b4d14638c96d92b31cdb408eb59c59d4cdbc28b3176c70a7315325b592dbb8847caf5da66eb6895f3d56d14387b468b51)
(k 8 14 0x43f5253d925c44890ad1bc853a9eb1b4d141e502689873454f64868d14b5a9ea5b4cf45c8db588c92e44c9925ca0444db6b1b8899332c194f9533252f224eee36d0ebb8ae5a24043bd6231e02810eb35cb4bbcdb31f262ccc75d8db31edf7129e3ad6a2e54e3898214edb3bd62a91915e4b385a34e66da0a799dc572d19ec64b48af3ac9ba865c58564458ea69e2657f4dd4353e8b691d69da9e3ae8ac92c6d48f764ae5a22c685ae59143e5a0eb4cdac52dde3d5b7332ce778efccd3c3ac61a9eb39592b29f67638499f4a53d5b625635f26971865cc5461d33c2d2dde810dbc9a2a5b543a58992e44ad72b5ca93b0dbb6d2f0e296ef36e663cc64accc722aa5bbc326965db6e9f712763be9e53ca7ea44c8af58e55d618657cec79d3c2ee0e5798eebb68ef1d72b32475a7652e9f715cb463351))))
(br 184
(br 156
(br 144
(k 5 8 0x2a66b87bae69f0d056e76a7ae61b851336b9d69d8b530e637d142314b15ca075d)
(br 88
(k 7 13 0x36cd12db2b3bc5f656778a28bba7ae6071f0d17591f9d8d15ac778759a7672de8a9ed3ca198c541435bae92ba29319dc3c3455e5c94a1a2af1a65dae69e29eaf29f3b284dc9436d576630d0d2285722dd5b54d5d1434717636d5e54d5da20fac92e4b68af2868a5cb469e5dc379b76722a8fd5cb9ad68c96d285a25cd1d322bab751c5cd5e6713)
(br 104
(k 8 16 0x11912253871a971fb98a7aba06853d4a14b41d7094c6fa4370a44d0fa29344ca12645315e522704a3dfccf22779b685dc4d1f21f79ae9d42e63238ccf16ebb89857aecdb87cf42a4b98da54a64a1be8eb1e49da2621662a90eb33eae3ae769916e2e8af3a8f72aa62a1b68c2a64a13e93f58cf710e36caf4f9325491f64a14ab9633269ea9ee461a852263c42a441f4d8b3285579ee990aa3ea868b150af818f338e3223e95c0cef1224dbde2a465311b72b8795b18f5318f4f1c68fa675727ac2a62848bb429427ad1e269d1e62e50917d5cc0e3e2776d8a87acae1f51)
(k 8 16 0x2bce711fa38eba7df49e8e7bc947c38b52fccfb5db4be97d5b4ea5157d5b58a4ec242ccc22ccef1f4a52658a9eae429efa2d6da5e443efab6b14b6a7612184c54f572a91762d4ea3ad791d7631d6876289527d3a0ea8aa7a0a9eb731ea9ec3d2d206ae95286de45f6268a93d8783186e45496487ba5b0d2a489a1f3d22653c9b4ad8586b15729114736c969d616986da1854a256998484693a52984990c236abb790918fd259227c33cc2ef1664f57d778a5d3e071f12b5993f0f5cd4431c62549452a62a4ae1e4cca9899132961a314af18a9f0c262c3438e562ce630f18a99c4d72a1))))
(br 164
(k 8 16 0x18a9728b692af7357c9fa8b311a33d1a233cd31a707316544912a2d1bebac54d7669bdc2ed6663b9e129e873a1680d2d5798c7c53ca7b24b3972d1b48bb344c9b9848bd442bac7593d5468ac9968b530ea7a84d1132515555b53a1a745bcb04b9988cf34c6093285a66a394fa8b6c8fbace7029dae5d9230b4cd3abc8bba8d1480969c6dd4d2b2654976c3ae6af951a5db6131b04cb5cf2b48a5aaf6d2f2b6cc5825c8bb39c48c1c4ca66a39cf1b8493b2ae8dd3d930d172848b5324ea324719d6a94e8b95a45c94aa99e8a96294b0b331e123e8f335d4a810d7408814f8971af4b77ae44e9763d502c9a8863a949d314b53245b6a25d53d5b4f299808eb1d7091769694fbea7ab927a29785a8db5a319)
(br 152
(br 92
(k 7 12 0xbac64a2aa6a3943b9aae73c24486fa1278f5f4a52deba3bcd1a2868d149b7928aa791342ed244ef227c7599ea98489dda4adade8fdd632c5071b46e65acb7aa97339d3bb4a1630cd18993f2a49f276d18793f8ccf45d8ba204aa2bce7368689debca32a32ecc246c68c3caec4d0bb483dd2e4ed4657a9caed3e4226486a9c86d3d22b1)
(br 84
(k 8 15 0xcf3156b27e7b99eb122a4557f22b995a6d644d1f456f2c10b14f63617659cad1b3ce2a859152c467c65334f16b51cdb2dc6791ef64f50f1371542d1f7b887abc9da6c912e891464afae71343d3e5e53d1df1547c67c2d19a7b44578bb5e5224d84aac51516e6da753d27b995a448977798d8f52fa5bced1f8586b95ec12c61e3d46293f8aaeab6a7aaf26e32a721e5b96628f1f39d7633c67d143292253df56d0cf194a7be936f22cf1f55c29efb3b628a7a972b29c8599f452ae8fdb53b092ae55da2053ac4d1489771b42d0fbc90b137154f6d22ae9ddb49dcf5758ca12b5)
(br 140
(k 7 12 0x5ddd45d9bc30a42b4ad44d93b26d6a5195ea72da23eabb0ceb8a8bca9f7d276b9db74a1ea8faaec31a76b53c8fad6ea5d56d8482bf2b151159d9cf7d4f6d29913a899d647cb1dcd57cca1222a9eced7355ed2d1)
(br 76
(k 8 13 0x4eb0c8ad3d6b18e4fa1ab520224c8136d479e8974e97347ce78ab043693a5a9152d66dd75823bc9f43522b122a9e9154e93d45582274b7cf522d135a4a95d58885275a21b745454b13089f3bd0d27ad1488930c73450d49df42bca1b994bab9cedb22aa2daca5d1d83791136293a43e7a2763690b152e645676456ae9d2773d688af2d69b42d0f137152af1358da452eea47efab694b14b6dd14b7a977d12ea5db6020f4852d45f9666129675d091b44d1f1576dd1433d7f6d4e8beaeb3b2275718e59c7d8b09)
(k 8 13 0x29cc31024e93d5ab043e8a52bd4e13b2130586275154f56aa11151be9e539155aac49e8d6cf515b991343c2ed625ac567621e89ac45ac56aed118eba8c728d4a16653df56d4e9734ad4f5a8318e743aea951661ef3b39efa8d15d5f56dda9d45b52a5ade414b14aba3e3d53bbeada9d608bb2fc61a9439c695d8695e582434db27d6a7513b6d9138693ec513b6d93e27edaa2a7522297750af4891f5adf56d0754a96ba10754896a4ade45a9eea794bd68cf3de8ab6a75a309)))))
(br 140
(br 158
(k 7 11 0x36cef14f29d626882d4d154c5453da3991aea734e54689922bd134c8eb588d71a3154b89dd6c9dd4c326766bd47262c4c90c2a8b45762bceb08f899ae69162688b5536d14e549754c992264c90caa934840a64c92a50aa5176b79a635c972a5de14ea99f94f23f832776d29da2b9)
(k 8 14 0x9fa96a3a042de96a3e85790b540992750993250238d4768a7456e76b113b50eb6b78d7a3da44eda234453d5e9929eb1ca8d10b132676a50b78c329d769f9dae40e6d3e17264eede5dc242779353bd4344db5da2b4fbe91f068dfe562d6b61a2b9a1cec56e760c95dcee86a5c24344ef8faaf771958a8d12c468ae4c95da974f0b1327262e4b132696f5ba8d313bce9eb7d12a589ebb961c2769d68851ceceb4c9924ed631507335ecddecc3ad6779335a68992345724a93b58aec6d99217264bbe3e7ad2eda4ec35e976d242779a2b90ef5c853a94b94c8a75b5a3953d65b51))
(br 132
(k 8 15 0x57c1c70abc98595ab77d2fab98b9a194f152712e71a2a4b9bc8bcb04c8b24ea52caf2977355d3b628d4ae45ce7579a8d7410f9113e599a2c14693f4ac21d8e811b67bb452a18e8152859b04af296a32de4bb1d3239d57067d9f52f51333dd82489a38518e7aaaf6d256b68972156f2eecea1c074231d0750d4f2e71302ca5583010a755d525c936f2122ab9d66b99f131a31f28e8590b47dae47dd647def2b4e88995f732273b226a7d5c5998f1f62873a168de4c50e1e5f63f6f15e73a76bba8d142772223f67bc90d0c12661ba12a78d12e5da96750bb89a742970d4897325d4760b16da18b0744ed32d)
(br 168
(k 8 11 0x2d656a10b558915509f4a509a9690729f952954258de4aa94b575de598a3d3d33256c3818f525b6335caed3e0e40cb385ae4aa9553e94f5d55d13e9129542614a7d5572c922a4549ea2b4f2d6d2294a7c54a7d1453a66a7cf59229eaf0da40b0c6d9933d4cc04758a7e5545b48eb29f79107a7a8b694c883a3e91515922d7792765e56957a64b49558fa160df8f2de1eb90a7c6d0f7aa7629e85d563ec99e841d5f453ad692d65ba8e16f3d8d9472de1eb928a4f63687b24838eb8fa665ad1)
(k 8 14 0x286c31b6619ae52869304b1b493353d6929e529eb79549432d38d28ea1aee51e9f7914f86ad221b4fbcb149d8b751e9eb15c9432b6a1ced771623e97357c874ecd4a8522528c52c572216c5457234f64d74aeaf20b961dddd628e61ae5ea304b1244274d260963691227aaa4274b1314fa0a59113a62a8522c91472dcc26295d2ed4b58ae69f55099b0c21d8f4f648af1b6c319e608c18991f2858799186c94c97359c64b0a327234fb480d3693269e7ac86aa51c19304f53276d226a517339d3b99ad6a78a753d8e4ccafaaaa75993e68b2430c64b456b2074fa28b55ad4f52da67b01)))))))
(br 190
(br 156
(br 88
(k 7 14 0x3ad0395e0d5f113649135cb42908a5808eb1d475d7c5f9eeab379a1484c2a8ccc2bd7e678698c8a934ccf12b57afe620eb37a8e6d5ca6436d5ea28e7284af47e6234ca32a46dabe764ee4ea71d65cd4755e261371321eaf226eba297347c44d5e44d3675cee6225c8926572d11214894a14a2bbb948964692ba992a662b5)
(br 100
(k 6 13 0x1de40d3e54c7ca7c5444e664edee52d558f8aead30d46426de44ea3349557a23bc75c54a79def7c8b442e52252c848a9913463e90a26a12ba1734f818d147c614d195d3d378a8d18ca1f51)
(br 76
(k 7 14 0x62ae42dbb53a93a47d8a53d478c86d1c68aaccef28e9f5ccc44f9b65992b59d8e2bcc74a8cf30cc7cc881953639a434a624dbc8696e4c736ca5afe51caeda123851b799aa9272071f466930122a8784acc4a58c81bcdb1543d724ad4921f5d61613511136396a44d72a1186519734eefe6792b1871f15f131870fa2915275512928feb495988c3226bf48844c9149a8e3acdf152248fa3287d4572d1)
(k 8 16 0x424891454a889d15314253ad11a248a42a91a248aa2b91a230ceb44c7594254c84898af35d134a9426289f5ac05221512a315489134eb4430e02435a2a1988a1a28911d6d12a612274b54248913a98a12d12a440662a2a84a3b9152509722eca72d48aae45c94aa1908629b14aabc4aa744e98e890af618c329d8ea1809a4d8949bc94e2ee665a89f849014484cec6d73ad2724228a44b9a93311de81d457224eb929484a429116b315491f29d332d489ae543a1))))
(br 164
(br 140
(k 7 11 0x10a40909549938d14e64a745298a38d3a4499218e794cc04839ce75854a4f3351dea4cc4cc06da3424ca24c55cb0484909c28d7325ea193851e6d0992f51de79edd2e3250a2eb09b78c92e46097264db45cc2577511517589d9da9ed1)
(br 152
(k 8 13 0x2135105aaedb9123a185de4556169d176639e67bc04609a218ac16b8a916ad10d2c15d84e98ac12a24eb46aa14e9d2d466575869b69130438d8653ce35396aa12ea304bf6d8a75998e9980c6cd08e34e8996284ebdc4e98aeb848f30996d9e671c6e022e5a1404848bf5a9a2a7a74aea9ec585cac29cb51c6c318f4f8094f1ee6dc253a1334f30c6dc258b2713238d423155218b0b5c861a16849724cd44a3de4549329d6894f13e910b595a9ea1266031f)
(k 8 13 0xa730c33e068db4461bac998c33ccf780933838f357dd657467ccdaf77186294b9326a2244f52953a30c913d45396aa580cec54992508ea8093a538ef69c912e4a5618a55ac9c60a4e9d9a1304bba7791648c1326d0b32b4db48fb3220579267a2d4a449da4e4ef0ecc89957a96030d14b6d9a733e8e17edb39d7626491132c118f516b8db1b669c1c5dbac4ed7669bdc67c2e42274b929e4e907529124cc04614bf9093e224c554a444f899639675119b5d87baec911d69fbfa8ed18f8eb156639a6344b975c7c42d8213eb9a8b5c75acc80982c59585493b21123911ce83b064f09)))
(br 168
(br 140
(k 7 12 0xa7cacf31722ae8161532d71024cc0436f0a40a42c9095615324ccc5649a2851a64c91f618db3be6655d1f68a9e1b6c935d470d175cac649aeef266619a2f3c9a5c6096234429e992c56630e3e41b6873a0440a64d11a2b1988af5cc5495a7e6d9791024adad3219321193858488da1e79cec759e671c7d5768dbc8497252879a433b6d864b0c6bccd09a98e738c7395eabc3c688d1a795761bae56bb)
(k 8 14 0x836d10345244bc8795e4990a19db26da1429ba3ec9489791b633ac8cadd6c9a2881d0d1f5e42edee15f3b75b2572d10d7489ea588d12d4a5b488fa569bb1aaaee44ad1f3d59d66522aaa04b15c847d43c8b0b3b23eaab3a4ef92cca44405699da95932121e738d18f887b9d1fbc868c6d0fb493b1a31f5e50b43c9da1f555ccc427d22539a6bc94b5fc6b96785958bb2cc48bacd39b8f52bd571933bad8b92641ef2b53e3e7a9ce8117239d335d13a47d023dcf5d0b46621692176f95e1464b468b09))
(br 170
(k 6 10 0x50b0cc1aaed17a8d73ad223d5911ae488a77ade55249d991866ba4e91648d0cccc3372c8984348eb3d743792c57321162808b12654f34468c2d0f2168793b99548c56657331)
(br 152
(k 8 15 0x1431a35316bb99ce8fd1c73a3f792f2a92a6bc8b1ccae467aa64fd3bad868e6579a3c6452cafb9a3e73c24455a224448d0d5323f4f58871a2a89b0458b46f2344b10a734696314b1a7ea447da26091f3d56379548990e7a5e844c952c5182684c554de6122e6c7a7ea7e44c52c439e87a118b092e68f9639921e5b90fb99ce52e3f795cd7448982688c124562574d1bc84ee655d346122c4d10b248de45891f43da3a9122bc91f4e98b095488fcac958b1aeaccef2a4d15cd1421f4e3af0653f724553256d535754f588b161d6b57453d3d092f28a8756290f58a6495a02b57389970521574d12a6a5eacd5c2ca9a96aee0c67686bfacf6f0b91eed18a9094e90962a024550f4c96b5754f58d6e7769)
(k 7 11 0x127a195752f52b924ec928ea5c248495b47d924eceb49c409845293b49d72c9a18a9276c942697910a1a6f3b24eb1c2da47a943207472c5720f567d1d4bbb8c1d1cd0d2e13792ae31cd1b3aa653cc3276d1b4831d3f43956c1322d10d19dda61345))))))
(br 132
(k 8 11 0x68de4a5aa62a77357a3e405ce25d675d599abcc462a0215f731ef5739eda28ec134240b465b69122608cf4c94354c75d0895cecad9ef5747d8a54c85d2d47091307427563452f22b49732bd57d0b16435d101b38d4b16ba30667d9cb9a9753bc9016655d102d0b46d345095f05022652a4ac40d9e621b691073c99762e6de819088f9eaabe848ca05a2614953444a90268cc6da1676d59d61502b914bd0b446d93e27d724ad1f2bce74c9a1205a331ae889264b4a0495a7ea99b7853468b51)
(br 140
(br 168
(k 8 17 0x214611c4511d6959de14eb316a9f9d85bc85c12a677a571f39cf5baa7a29d6996a046b7721af75296ef2eb2b40ea4382b6caca5bbd3f40e344a8eb35cf5d094f289752a76d1865393435eeaa99de63c7ce72a72d266a794b53bd502c10a531429676b540c04578af9896b9d993276bb52e664ed6a5d5152548ae669eb12626a6da4c4b98aa5a304a331c77a4c5b25663c7d2d18ee716bba8a58f9cfc14086bcf4257a918db70a5bd4b4aa646192b75895bad1f5785cdd56d1d64d96b2dda95ca046dad699107759362dabb57ac6762c44cb522c499b4ae4d4db65ad1)
(k 7 10 0x1791e6bcb32b115b58b3253ef2d11537199e35da13468f6905ab3ab115258a655e2bf835e55bba8d721e2ed0f9dd6cb9a3f4b0b9619a35317357a3e73d1edb31153685628098f5cda254f222f75b2df53988a5254a92f6a9b44a7cc4809865a9014c69e5cd1f68e66ea29eb1153312a6a7b46f33d))
(br 152
(br 84
(k 7 13 0x89a8b5f21e39e2a43cf558d744e96248db487a168995744d0f42c4d3d5624ed542c4a71634f34225562d1ae90f42c60a654f1624eb46aba9059174856894e5a9024c842cc134a9c9962857b453a19e992ae9db44a7226b516abaa8a4d2b62be2a858af898d187e75636923689a2a3449929e8a57d0f9e887d5edb79)
(br 92
(k 8 14 0x59dcd7b63c6ba1eb725687dacc7879d4e425cd0fc898a57d0f9eec4739ae20450a4de687e845ed8b5bcb5eb6be8796b54d3b4dc9bc6c73c3ebb512fe598b38989f878a8a0782544b1314ef2cd0b908935acb715f0f42da35515f27f578a96f5ed57d091b2bf3f55553d889bb4468d56a36d21e516be1ceabd7c63e2a2849158dccc79ceabc3eba46d0b2e7152c458a46da60d0f42cb38d1b98d1b7cf42e89242c69134da48ac6ab990efcca428691f2bd5768de4c796eb5868c54c5348799ae5993e68cec3dd765ad5c95aa668aae8da1eaad44c5408b5a8f1521acc9a3756453222aaad3c4ca9f9923689a1f5d09957aae2ecaf9db456369)
(k 8 12 0xa518ea730c868b730cb590a84a794e21ae353c9b619475ab042bd4e5a8b5ba8b58a88aa9c409deb5cc895bdca753cb5aeac4619423dccf10f58e3d5e44d7945487a26b1ab85d90f57ac676d114f55ee61b6c12c4d1af95fa28abae687b447985adce565449113eb587ac6ba57c738d1abc3cabaa65bd5b2a7476099338ca1588c116485a45a373b691343c639b6a9c044fa9e5aac4d1aa8608db9916f52d82952af0d1454f5824891fa8b46f21af1b28f1343c73aae44d0b3ccb5cad0faeac4879ee19e7babee627d0d53cf7ab887b6d6b9db46d299)))
(br 168
(k 8 14 0x81a2b4f30cb528442e9eb10b558983692064dd66c78a7e45795a52d556d65b8d73acf5d094f6649baae81da45ae9e91137ce94b1eb5f40c67c1f535d0a7cdf3a676d240d07d4dd42ef232d1eeb5a6661ac633e9e6b8c381d550257481a965294ef513750d4f3b366b58579f4a74396bafa7667d3d62b922a35cf55d515266f2206d3011d67a9124f48958826f1557ac42c52d75a26d24552d1e649e3c8aa5a5548d9edac9d91246adc2bdd67aa2aa288d9ee84aeaaa40d996e4dcea62a665799e95596ac49d99e4893743c91555999e867c6d0f96a057252d0f6e5991b77928a1b73bb6ac655e8e87da42357253ef33d1225c91f3be3687cb532d1)
(k 8 14 0x1634dc40cd73ae8f6710e67867d1dc67bd3c2d52d489ea34857bacf568869508f558853cbcb8c5abdd822d4612c5a23dc93c350324e6bc2d4269b485ada42d4a76bde428e83a9ef2f50eb35cf5bca455235ceb3d440ad23d4d73af425a4c38d0cfb596e19f4f3d42f892509345b94261348eb3d7437934240b1464cbb52e9eb15cd5452c52f53636b96375891214a52c5ea5bcab98b3b0b762d3ca7ea72226ea5ea4a1a9ed4e4552103a1c9c54e5636d6b40d0ba1cec6898262857adcbb35d478a9775cf1a51d0b58d3ed35d01a69ec31362fdb6f5122d709968d16f21866b9a461b32276b168d16d301))))))))))
(br 157
(br 133
(br 152
(br 172
(k 7 13 0x5750d2ccaea1a912642c9164a8995990f63b043dd634fd6a538b745845ccca7628a74e88b29c87ccd82a91155392a4594f116539dce32c8a729e8fad4245155a9214551f53cfd5229d332a4995989fad55d53e1ab1091a898a29d6233d163ccd754d3f525661628ad3e1a4cc5396a99c553d54ae4c1ada4894e4c90f548b9a891f9e92154487aa562d1)
(br 92
(k 7 11 0x484a7c345da1eb310953a66a90b7b48959a369be9535b549c4c5447d0f35d2652a8e133909892edf4879ae9351d22aad444994a5b92b21ed1b48a9126a396ed1c4cf495a7e21ebb688a52dc68a578925668da69e2de66b1)
(k 8 14 0x87ac4c10b539cb733d625088b60c84c727a8a85ba1ebb58b4495966534c52758214eb52949d14a9522c2548b53cad2216ea3926b529a29c9b2acc34896b5125aa694d2092a498c7a3a75a3091a25a509b890d34468da509498c7345095a68e4054a992564ac45c2522405421a58219e9d6888a8994eb471253d334248ab46e22669d3169b491499997124d475394f293336089351ca584867bdd634fd3327ea728e4996e8b292c10eba3b462a21e7b60c65cac90d3c20e12a396ea710fa3b4468a12a4ccd3a51cb72e395534caa9ac10b554e9e68e24609a253f13699e93f16ed127e68ad48da969fa1f4f09b5a89b538b733e1a43e5624d472dda3a910243e8e528b55b8a719e87b44b5beda562a9)))
(br 144
(br 103
(k 6 10 0xb942484e24a8a922c4a92a2b940df4689625c8bb2d6025855b53e261a37d2eabfd7cbeaa74b8f8f761d692c35fa1d645d8a92e5aeb7176519094882456b3d549633ccbb5c83bad53329d62a5)
(k 8 13 0x14ef726653b9c4595761a661673d4ad4ed706bb2547296562967ac7071c04c4a9b3d538b3c0480d253d50dce4f49996aaec4d6f7b96f13d53d7c9eabab517693aaec3113b7abf336b83494b3d44d8e8f1765b9a62eccb34e263267a2dcd344ca39933db9abe1965994ea527ab932ac4a8eac8bb2cca75296e5f192a3a3dce1494ba0240cc39eda464a0286dcc2dcc99ed2c326e6af94b809692a45492252b24a6ae67a8f6bd3c6592b52454a27694b56e5852b524a5d3dce25680adc95a02a793852cad1363cfcacaa2a68b31f6ba2eca3a7847a9547177595a94f30ca4952acad5ae2e4b5344c31a74b1ae69dcd6e424d130c54ad58e28c324b13b9515265668df431d9254868df692346b2424b9326a22a4c99ed7c648e734ceea78b92a4c99e9a34b2a2a69514f5724f5925353d5498bacdcd4f1f))
(k 8 12 0x67a571519e8aa562e5593263f3d1472dd72ac90f64cb449c29cb793b4493acc64abf2b9ec048fa4e9e88da3e61a9e99c34afa3e23ea9a7cf59263c7b98f5f33d1b4ac5cabea5c7c9993f33f12b8c55a3490cf31e2631cd19ba865849528d5f2c33f9588b22695aa41971f2a2cfa99134ae7eb32ca6292b60ac2a8b1e8a33c33d3f5389119ebb548699c668d545290e4aaed6614ebb63c7cac94723ebb5498e595552ed67270c75194f7bcae9309)))
(br 121
(br 152
(br 172
(k 6 11 0x25b0d0cf39cd78ca2b331334b976548b127ea9a7cb32a62a2549f2ce031f14fa3ab69993f3463e4fd3a3bcdb4fd5da88d136d5d9e8b92a53f36e2b0f172b587b9164553261e5d3dae89d4f5a313)
(br 166
(k 6 12 0xa5a9c61d4e51d86a7b04d123e53ca74cd62508b168ce48fa66a8a7a146c3a9c52a8ec353cd18c94f2a2d1c48284914994ab19cae4499b6b994a23ea74cd8a5ccd74eaa430d225098246d8b49)
(br 190
(k 7 13 0x29ca8ccc539862c666c11474e962a8b44a5aaa436a2689636056d1b7518c868d1d51b4a6451d4e688d799947b6ac24cd1f14e95a748fa32c51b6aec575253cd1c4915b4aa48994324258d456d8a82124262dc6325571251d5125715b4ae453986d591345501cb9558f8d7a891f1a313a3858955a729e71a3ea3172d799ce48da3e46ea246d8b49)
(k 8 15 0xb13446d9dea991a243755892b4c9a3512a268db561162609a2304d18c9514555d345336928e8a95551d5b4cc8da7460b142c6d315d496d58632a92a2b0aaa304d761d4f345332aab6ac3b34992159d3d44ed65453d5289592bafab7515863222b4756d51b4ae49994e4cca7908a32c4b3315814c89d11f4ee05a2454a730cd114e68c6489a8eada2a99b491b454ba9758a8d1b6c6429c998ada55216268db414b1f58d767244c8f8d1ad8932956b99a8eb121e46ed254c51b46333d5c860c56937110fc794aa39514ad1343c8689f6299e6994943572991de959638fa1ea7b598723e87dac89a1f47172a561887dd5551df3da789d5a549544a3db5550c18c8c12c4b34c9b153c935ad475ccf5a389))))
(br 156
(k 8 14 0x13e2e55e739af2b099809a249db629ecf4ce9649ce71334d95e5cbbd6319151a59b6186c93465a93c3c2a5921b4a927d7268893294c92324aa8b7d14a64d3451a7f7125668a7ef7588a394ab1324d12e268c642cd4aa3c06ce2e44ca7f012c4c2aaa86a02d1acc7c588b114e7727ca92ce3e324b91936728cb136e5640c9f2a4db99c54688d79589f2cc50b2450962b92fab993ed18f867b465b13142649628ab12456b2266b1455891a356ee759c298d2c458563712e759ae8c910451d33b085af1301a4a445cf5250d73c2ac3590c28a89128562b9133588b52c4a1809334ea96fa34461142751a250c0434f164195eb990147e565ceb6b114a56d2bc2a769b21)
(br 164
(br 144
(k 8 12 0x2ec609665dad68b0c1afa96546d614b8d5d70ea72d6c3ad461d73a394a29cbb64b0c64b1a614f5a8aea6067ad10f530cd1c38b0a04c911e6bbd58199864e04ea0c32efa2c0a44f50795aa9602192b93d4a5a8df446d72c09813a8739f461a4581296022e5735a67b4d266c284dae7a53d59323f85ae985a690343468aa4c10af4a98252c046099275c6893aba999878d2d6b9b1671e1460952939ceb9dd62b59)
(k 8 16 0xb515e5aa64c91523a96144969808a962a048f9161524ac7c9f5ad4e5a98636d4ba78c55b5455f56599b042ce3e9b9b6a5d4412a51c7d4e7788b46d5167b4444a9e36d6752e36264a914b4cd44c18c8a795ea6a7f1b0bb32caf30eceacc7d930d053b464e998c1167011de59b24d18d8b33243054e8db463f3d102448916288facc578b540aa3194c87d59542549515c95f52cb5947b2927acc6582256a5b0eb5a9cc329e95a3e99dc447d275398699d942a64e99d659315))
(br 144
(br 172
(k 8 15 0x226f7455512a280a86b38ef8996b64d8550c8aaa2b7dcc38cf558a2b673ed7428cd31a7852eb733d47ad745197657b0a7aae76b8f96f5ac8fa871515eb5abb0193a9c8a9614dede40d2717254c4e8e5cce38faa240ca1c9c67c4cc7af6b3a7e5cce34f96654c7f0e44cc29c6b9c7ed623f8513671ac45cf0a26cf301546bab513e8989fc4d0367a4e27ecf0973d9222e9269f10e489727aa9e3e36ca777b4459e0615f43939635f55f1a6afd9d5b13f738fb0c2751e719966ba021a29d2c4b5c54b0c051fb38f735eb733)
(br 84
(k 6 8 0x4cc5a91999ac499a7446c5ac4d622d2b92c629d5e45a462b5d14ab0cb4538c224cb5266a52456229d3b4d)
(br 92
(k 7 14 0x55cc9c892bb4c5464ad2b1192ba975c0cf444e7b611a235f66b593d528a734d7546d0320695ad248c55022d7195753d455624f51564d440c135d81a1ee4c9227698a962266b1b088cad2812c4409629123ec9a8df450d5b58ac229c5768e20d1fb5ad4c34ce7a4ad3340c9eae71b17f50d5bbab0b0da8dc48da262b7913087795f1b1a3139e96b2948ca37711198fa668da04c9a888b23e8da9cd14cd634d)
(k 8 13 0x294b52ae5d48fd35615456a55d3d5466661d330fa1f54ab553ac4beb2a0b12d54f95a8a7a093539f69ac12a2d1142619a251d515a8809a2b530632c09ea1a3810d1304b5aee542865a306bb71232b08cbd4b034d348c316a4654eb10d2a152da45cd3d14268ee4afae6a5e46ba0af3be575db493db0857a9c7d2448ca96a218668cf4619a3511ae4789ed7c95da55e4de3e77d771230cd1233330a31070229cbb2c52252d7477a3e50d3747d224cd4b51be8c323ea70ef9eccc6b9ee7792b4f461dce3f5db884cf5e7b1a261cac8f8d24657352cfaa755c999de8f8cb349871ef7352cfba92ba61a662754ea52269f91e8fa448f8c34ccd13d91f4894eabe069ac9))))
(br 168
(k 8 13 0x86cac64c6c4fcb3acc7cb59869983e94e99ac451d7251cdb3ea6477d646b8b3a99b628cdb958a5ae4b177a075a30c77a566dad4779b733c28b136c2e6ea519b63be97652d661d344c8b55ad4f58d661a4acdb187538795a91fa78eb2bc9b99ac46d82dac8db0b6da5654b36cfa1665aa050d52a64a5a06a98a755cd32bdde95ae4959dec9b8c645cab246c5af1251592acc7e7a2d2adaecc315927b714ad4f1f16a61936cf3be3243d0d46e5ad1)
(br 128
(k 6 11 0x4dd3354cdb34555099ea56d5848fe05926153fac94b55e334d1b636d024cd2a29ccf6898118769565718ad1435cb350d6793a668986dccd2b8a8cf2be373d)
(k 8 13 0x2d477ae44eb244eaa45654a5c9933d1534519254cb48a8db99899a9477966b93267a2a4c9a68a93265a25ab50b5a6a5aa927ab9324e3711325ad4e53454d656a204952a69e5349e8f38912a8693354d64ada7b69d888fa9c8fad436e675923e99cf4679cf2db8ac45b6ca2bc49cb999bbc7796753266dbac8a730d33a28db302c48ef54cdbaca04c48dbaca567a4f54f21aa728ec32d69ac114e28f6b5a98656d47a78479aeef19260b6ca9acab8cb46dd1667610efb896d22781b2854b3d1f1d499a3eb12da2ce5ac291fbaa744cd9e30dde8fd96b227c4f99e779ec59acf6d2b35723e33d1fb3a9e7a28d132ae53d65890a755eb2c4cf451ed2be957ac969c4ac456591b3aa695d968a23693b3ca2c7e9ad1)))))))
(br 115
(br 132
(br 141
(k 6 13 0x75594a4a244a9529d152a7292526be5567e5555ee3090a049531d0f1b663d7caf5d93f2bdc75115e2c767418db31c57d9e8631d3f43caf51d1c6d953332962a546cf)
(k 8 16 0x28d4ebb32ce34cd2d171584db4fe5b072a69ca6232c86aa6bb266b396c3c225525a89d2255627ca551cc12d54e28c3dadc51d52c10b94fad5c614e565234d4e4151afd7499d375e254a8ae4f612b510ea80d74a5d3559488aeab281254a92669f53c84449724894d566422b248982895949d54d24102893db1d760b52dd03212545b9569f10248a4298aa444b1d96266679c628a81294b74ee0c5355d526421c783196b3af17651a1a28c54aee92192bb639ec609526494f86a7e294b719e3be154fa4a9d671f149808e32ccdb15d6254d909b659489ac9975e5855d18d276b2a6c842ccacacabb408b360d24f617699acc2ce925d93fa3a72e31b65da6f062a42a6920a38f93e7726e42bb1524049d90b2cdb4885655ee34ceaf27))
(br 153
(k 8 17 0x254a92e69eab62e64b9dea925762c11de28ea614aa96d9594f4ef54cdb60e04b6ab61ae75972810aba95525b51555cf2b1ac8c58dba7ab7755ae7b710b932502306b6aae53aa4795886de34c2b25822a5655c65a14eb131458e5565a2d845ad595993a6488facea6167039f9de6dd4449e7a4fd5336c408af4ad146dd44abcf63301052d45625f5824655229f512a29edc57d27aa7d359240c4f6e3195c90117d5d6324563f731ee8fd9c47966809577794d8f9ef4facc84809824a8af2e4a549c5494a5cc7d1b519276d8b2c64609931f46e7a3155d53454992508ea4e91f808c9a8df642304eb2bc90982c0e1c83dcd4b594609755ad1b64dc62b491325889f2ccef3dcaec3eb21631b455591ae4f9768d858cfe1f195485da1f1946d72a4cc45f477c0e4236ca324254ac565163718c8d72be2b39)
(br 90
(k 7 13 0x9b81a2a4ad1b454f2b1304bea9a60d2449ca3a2b0347d635911fac85da36a59e838a6d62a91768d91ba8ae42ba8fc36924ae7a5f44894a57d643e94aa4840abb03ac9e6430110190a2a456562a4b9879495663e2e637310c2ad6aed65314ad1f8091f5c92b15980a2a53e8f0347e4339)
(br 83
(k 8 12 0x9f9df2b41c9fa9226eaf33e4228e631b1470f12b5d996b9906149b792ebb598909629edbcf7a1867d2467c8467cfd471f10d455d62633f33e364660e13e559768312e27b495dacc3dd1b90d0c0b1a8c661a2e45cbaccb908cb9fa8e3e2ecb328ca199659cac51cfe1f871598aa0243c5656260c551f9890f1631f9c877cac518c15dc7ca499254abe778e34f55e67c6e435d20e32e1e22ae322a87acc8cd0e5628651ae4c132c519214ae86bb2864fd96958a9324c15dace3f4f)
(br 167
(k 7 13 0x257394c44ddee8f8bb38c5d6d2b8a9a246b34781c84103a6d1d1f908cf9f96d9c8bb3acb3abc645c5655ba8e304b1acc5455e06163039c82bcc12b8af324c1a38aba6d762aea52bc9167c0e4243e6214659aa70f162649522b2b3d1e429cc0d07968eb0a55d8bb2feb5ac55f031975322a58ace568b20e41d0f4365a43e568a8b338e3e99)
(k 8 13 0x2ac4c61ecb41d630cb131b9aee1e8da0c95acc294af5899260a922c67249e0214757caca8bbe43030b181a364f91b578cb87a8c206e2314e347d15609624b51f4aea2304b8d448fb26922e67249d1f4ae0243d1b98a6429315809015344054760da457a8e7ba3ec918a58ae46498a8a91f58d66424ac58c7c2bd63219c8c15c5494e4b9566624548fa570121e8fce4ac90252cc5324542ecc1166af95c0495a1f392065cd2b4f49f23ebe20c9b176afb5c51cdcb3578a9678b133ddf212568aa361529cab2b187cc5175d))))))
(br 135
(br 152
(k 8 15 0x589a3511776d58456ebb092bab0a3284aa456eeab6a2a2c6ba5491568da413284a075a5b61a133152ec89ac49ca75a25ec9ecac8acfd5389202628b7cb53a2d6a7b04b13446293b094c93d62d6f424689628aa66d214ab4ac632694275a36d57672554c14653d12257ac4999a29d316b7c55537109d6088f489a2544d115eb18c8b1344316570946532344b116299b488ca64d114ab19c899a12c527457922b154df4a7a325449d848a12c6722744b54a4895eb154d342a53a5d9a229562304a934468ac6262ec5295eb18c8992d56b2f6b8953335762b59)
(k 8 14 0x5c56128e4bb0527330a9b0982c514f4cd822bda24b447a2d1b2bd52bb0b52c269ccd4a4ad5eb10a7c669aa282cd3244e2459b24574c9619a3699e9692f6a9c666e13dc0ac2c91ae9ea2b59998d1264c35353d95c0499a562665aac4c9264a78bb9996ad70bb609154c992c3162af8c915099326569692b8cabda35118334c31d772ba893349e9a2a66b12b54d548f2ca2aea9d8555b8b14479673312a628972dca34186534c91478a359aee5a2a3554cca9cb427493598b72bdee5c55d2a58a2e27d152c52a3552cd772ba2c2431522a88c326602588c32659230c59abda208b34d7680d843153264d445db44b18c82a52250b1464952bb2c65a35c589a2b71aeb88b3b2c6515998bb2c64f39))
(br 147
(k 7 11 0x54a7cef26664d846196a99b0438cea5d8af27d4ed10a74f9de46cef57ac44553d29c5db0d336493d2ce59acb1568d24a4a7aac95f27e1a2869f4fdd6163197784e89158abe072127e29d434f8a74ac4bd0d5e4fca1aca9f838af8dc245793e3bd9257d039085db44b18c95f584b0a461339)
(br 131
(k 7 11 0x555512da4894f491518c969325199e83261a4fa4d3c55567a49518ca2b3f3bc3251329e5396aa526e333720284a932b18a2be9f53d7626ca55889b5396d29c30e32d1a8857e1a89a3c3bad29f53e132d)
(br 119
(k 6 9 0x4b415ea29f53158c646289cac53d579a64e498a324f6b35f34e671327ab4883245521ae48aa4a6a6629e7ac99086b9933d4ce322256946496a7a8cb26a224260b5c68a4555097998a79eb26931b)
(br 99
(k 6 10 0x4545489bd3e1a8a850c351575cac96a430315d9fa9e9e854d1d374fe2a5dc4ca38a7064a9e7a7b864a9e8e4fa78a74555e4567f1b)
(br 155
(k 7 13 0xa7854cc55f1b1822bcf264b122beb29e847b44a7be8a516229593595261a29254abe37211314789b4f8235454f6d3011a2306cb49193514c55f150ac85dabd5f45c8531ae8c3c852b46d4e484af27d6a2aecaab25a9ef21177194ac5995f1ba7b5c294808bf4f1a651abe3634c2a55f1b24298d5e26b7)
(k 8 15 0x5744db4457a9c27551be971a793118268993694b53e286972ad5f0919298a9a5965aaa88926453933393253e147392725b5cc65a5c5aaad5f0d13126d3e1f499292b52e64ba9d5f1519257d3f27e51d575793ee311e57d6cb9abf4f90ccc718a7a18cb192a70bb5393e9e5a4a92bf492a2326d23269254b2c51976238b61766324d2ea757c6c43642454eb9589f23caf4fcd19374f4e44fd5799c552d2666196a2a4b513a4f95ec991faf13da5e0ca5a469e53eaf21818a913264ad301193511762a54f1913a7b976306da2eca9489013254f4915227551a4cc46294e8a9499089d29cc5456633f29e4567e18cb340d2e4fd56af8d88f2665aabc4f8bb478aca728c91946ccd5d2d55f4715999aba5acfe26d7))))))))))
(br 133
(br 152
(br 172
(br 92
(k 6 11 0xa9c549bc4c9fa665554da796a2c53d93b9c68933345522a49a434b32a58a24ed19e89158aa32d14f1e73f16b53598b12fabad445dcf5a23153d54c7c8fa5a4849a5ad33127bad3d8a5b62b49)
(br 84
(k 7 12 0x2ea7116a538b7a79734987114e9165a93150a7a049145841a04915397326ca4d3e66c514e26e6647e9e9d21e244a74547189b2773893a7eb51373329d9610e4da9c991c64da7ab54ce5a54c4f54f3f8f9eab125a4b51f43c9a174992545ba3e6d58847d0faa9b48510e594e9271231f9eb448994f49c8aa7ad721dce7a86bdec5d96862c9caec56923449927a9ba9e3ec1)
(k 8 13 0x274b512a29d3a529a45a927125694853a5918a33d6a1a4594a87724ce745927869b6910e74592d6d8b529d8e1ce8b13a951ce2d65adb1539e96a408f54eacc49d154e94653b1cb24047aa751522a7aa5a8f9242fd1626db6639a692c12663e8975394f38d6a38d2d24d161b4a7a752a3d44596a3e94e631ea756d866449a3ad40d56a918694f14e7738c38dce8b0cba7a54759ea3dca7318ea14f2d3d69adb0fa45a6653acc3686dcc89222ae71ee934b5230d2cac416a46b06f223ea72dcab2d67a242bb2d56214e910a348cf444ed290ac449d8621d2148a2644d2621c4392691969ea60c4393c7590ea714e918fa74b2d108124922a8841936b5127799ae87acc5fa7a4db1d820733dd3a9eaa32d2ba29cab2cce6a7c7da23d43d67ea9acca8b4496c356299)))
(br 166
(br 92
(k 6 12 0xd714f8f9429692d458f335d6654c842fcb735ca1b98b373c3454ae657cbf968b32a63f2b16e9ba5a53e3ed1048ae3755558b49)
(br 84
(k 8 13 0xb514f7395f6594f8fcf461d5b29ed7408b9d3ee2c526647e9e9d19e4f56a18b73a7e2453ccf998a15549162d24b8922bd9ee658db31d49bc8879cc49a92f753c4a9ee899b6cb10230a9d3b0911a254d2b8891848b5c494f51ca3c7ef22e2f733cc74e95f23647e97895e67ad111f958992c90f47ee25ad332928fd3ca7a1e8fa93716290f4b51347ef26057329ee747e7ac112b61d6a47da239c95b2d1fa798115f95b9c8794af525668cb4959a31fcc90f1b686a56e712b4d94a89b2c95c7cf5d490f4b51347ef2b1)
(k 8 13 0xc7274a512d4e9861d56a4591f2fcc332d2a2fcc313aa8ad5b691101276422549313b2d6d9615e50123e9d63b044a9ea6588fa8c53a574224547bc893cb493a6ea7b2ca3c7d3a47ea2d111f61a9e31ef21715ab6c44cf7b997e4db1e1243495a1b6b1ce39d4296b6c95d1d82254b343493cad6255448aa3895e5a29919e63a5653e3e176458bf6da7429ed733e368fa57014889d29e8fa57014c835d274e98b215091b4ad1f0e62352e4dd1f5d8c353d3393a7496a3f7913234b1582102609222ec924ca748fde5a349)))
(br 163
(br 184
(k 8 15 0x5a98634e02a129e6193d5ab045aac48ab445a88fafa2765ab69d4274b596a1cab6088b25473a1e89b6d3f1ae8fcad2247da3090badbcbb95a3e8ad2425d155be563dcb5638b1868c768a642d4f52665aa6d965b8b522b4f5d862a449b14f4dc552b7389994e4f56aa7c8495b05ae4acd1264cb5ecb56391587868deccb53c6bad63ea91ae7990e10f2d4588b958a2de495a7ea4b153d5491f68896a92d739e1ab9)
(br 190
(k 7 10 0x2c4c110e30cea55a847ab44485223d58247da3090cb489ae288bb7991f438b4a8ba92446896b5555aa45cd424852b73a3eb917e95a3e938bb2a5274ad1f1ae95a4e8fe9d56344bf4ad1f18727af8d74aca8a7f1f49de749)
(k 8 13 0x876d95f8aa5b211b64a8b5ccac486b0421ebb58a2ad111621db6609a168c241b5b61b58e4ad2a5a61a545555e496da5a29911a798d1558f543979289755e5092aad1d09611cf5528b790ab659ce7aea46894e5ada56231cb54caa496a565a61a21c51685524b4a8c7da2b91b66096d688a1304d1426d24b4f52ad5221d7218e6d254a93450d4c8f51eb091ea8faa4b9524608a329cb584a92751a2849525ca92ab0d136c47bd8d15e5ee5261a285495aa9e99d389fa569128ac1344609a284da49f98e53cb595a1a3dda2992d25cd1338e7aa293faaaa486ae45cadaaad26be4850d344992e4a79a3491a2a7aa5e789)))
(br 169
(br 184
(k 7 10 0x59c7f2fa5bb3c2e5265bafc35d2644efa32db75f12b849a36f2fe679ee42499df484933bea4c5aa1299b6ebe2931b52d33b7b9c32e368aa561ef2b4cdce678a2d24cb4844ecadaf4f2aa8da2a44e5a7a8419e6a965cfc39cc735c71943a14996e53c5cad4d1be97d5557352ed71f)
(k 8 15 0x95202db4ac5aa84c1256d11555b46dd74958095f5cd8268895434d1bc96b1a35535d2bb4a6479a56689821624cd54d74aed23cef2a923e5ade627ab3435ae24cb32a4d1aa91f95ae435d2b549a2304b9347725fd2b40742555014ad33090c1a796a688958b56da44c12aa95b46125745a9a355040d553a62c246b9e6b0a8b790b369548e7256aadcca79a31f5c97f5ac47ef2b5ad4b78bf559e667cccbfd3caaa568fb46937d0cf23e9fa4f9126f7b434a2a7b794c895d84b0aa37d2976d5144a8f723ec554d561266569524cad453d152a4d556a2db6327af34ac1976d2464e9594b8fd55a258495d14c191f274c5549a3554f69f89))
(br 181
(br 184
(k 7 10 0x14b4cd2b0cfa58cf99d9c173a732e56a58d131e870f12b738d1879494552b6bd3c8da2a2f8fe3446596ea987899524b95f8d121ea96790f4058f3f0b931c2659ed1a592b3469e1525cd2c54d767e5b462dd4a5d56931f)
(k 8 14 0x1214fc9fcac90a8486b0495aaad124e958cf90982286bb4ad5568c24869a2575271268aac4b9b04a8aaad1cc86ba1ec1256d1b484db1d3f4ae12990aa9fdce5566e286e74defe4dede2dcd7a78f39f8c75ed5d286a7cacaecfe1e4850927ecb2d32d67aa490a5654a1a2ab1f68ae44ad3f58942435824f5556896d28ac12569fa4291346124fd0f0de47d3f2ab4f43e0c35e7aa2aab5f29ef321a9fb3d5218e5ed4f68d9ca8a9f2b29e5aa3e52e5b3f4353229f2b4fd0d5c8b9674519722fcd7798b93459f75173451825c9a36d23f55a4e245292b485226089d68895ac4c10fe318eaa134509b491f6650929e27eb148d847ab036918284d144853a3d51f625995898b55548a9304d127f2127f2b122508c55489d68c7e9215590a56e7257732569fc7c8fd25737d))
(br 190
(k 7 13 0x284c124295ac47ab445292727f214ad226094f68427f715548290a74519564e96b5168c2487a1a33da2639553ce7e8a8b1939434fe4250d3f95868d3d4b8faa4959422f258aa3214adce4acd18fae4406ba3cef2a793f90860c0461a9e9d0bfbfb164e2a4a8b463e36c5cafe5749)
(br 184
(k 8 13 0x34495962809a2990f7489aea924263a5668c254912b3467a62962b927e434c7345324acc73461232d0f47ccf35cc7549732851f5ca926f1018492b404d14253233ca1b5d3f31c6bcad52344899eec5266b15ca928123e7b890aa44ad526893309256a4ae526242a92e4a5a8b0952503a11a24e8d15196a16aa12c4d1426d25cca118268cb4f54c85a98a5da9ccb09190a2a95b9d0f14b90a268aa56d731d5246d154ae92db)
(k 8 13 0x4351531d790d74ad336915168c24cb9428fae46b9424adea2c596a91211a369424869a2b934887aa4b95890d4ad32242a9256b942742931a2345795a5322d4c134499849212ed0f33284d54b4cad52db1624c8db4ac99848274d321256b15489eaa572a51639fa3e31d427a89eaa5965e6922e46196b87132a4b44a2aab4f155a8a0309408cb4ad211a25cd250d49955515490b9c394968a128114995a4f425153d2a2a2a93a113fc3949bca9e84e3d4a344274a32d522609a30914fcc9274aa1a68a6453e7aa28d1aaaa468d25b789))))))))
(br 144
(br 172
(k 8 13 0x1d71f2aaa7a1c5cd615572aab11f5198689d7c6296289a3f4d2aa8fbcc6144896b79be8b951c971a264b0eaa5551f50d273ac48a9e5aae5ce57d7d122bc9a22d58755a48b512ebea9b09147688a32cd4e2c56b2716a32546c3658344b55c98684df5692275fabcfca7abea69569f94f938a7e54a7c9d536b835e9a67956cb1af578983dd56a699f491ae5cb9c2ab4fa69569332e0f331862e4c39f8d7a5812264a9d722e5873f0ab5c99f3308b345734b838e35ccbf344759726ba9c4e9726bad4868e66596ac38f8c353461a9b331869fa0eabd2e272d)
(br 166
(br 92
(k 7 13 0x1eebea4da11776b29f4708b2a4d240ae24af42610d7685265cc55e6649d4e61e854a57cabd5473aafa9524aada6d65552b35d6e53caba2c5269ea9292d1a3cf45acc3d08c314921e8f4f4cd022dda1226b1daca7b32b4d1ee2c50b1a131f213574b50230b63426e35123e89957938914ac73d1e9eb1)
(k 8 13 0x24e7d20249d42a514f3ac81c9d6230cb731c4feaa9ead5422ecb1284b568881cf52d65582691ae30d2231d4f266eb2664ae9ed714f4cd3a62c9d4213da7b5ceb2d2bec9d822454f2d251eab27122eb68d244ea7e2acb514e5ba55a24cca4a3eabcfd2d609491863091347d3b5527f0148c249ea5a08742b892dc493da485da6c4ea7ad726696c4c9ebac899d64ad3db086badc75a9f47c48a7d5465a0761b4e5453dae99a5a51e4f813489ead40de5ab5e7aa1a7e35e574f226758c5a4ccd4a63499b14b119e47ebea5cf453e7b895252218455e268fa7612a9))
(br 169
(k 8 14 0x574c0b235515f998d79ea7f61544c0b2260591aa955b0aa2b92c260491aa973545612d65a9a3555ce6459d336babeb986bd2ec235cafae53f1af33aaaa37929e95a5a4b67f691b9156c9aaac2a892baec245454995a5a0a3aa5135ab5ceb2e74f9e9519fe245591f50c84d26565567e2e46bde50957484a57511792e5ae75a13550d7798bf5599f4999df44fe9e152b519295d3c4e98254af3336b864a7f4f1533375816f3d4adaf332c22d5334fd2baad3d724ac246ab3f4ce1371)
(br 163
(br 184
(k 7 12 0x142691f450a445885acf53f4b5424b5820c3509a47d3cda46393358dae30e9e29f3d47dd6266b5a9f5589b24b1a9e4fdd689913c082d54f9eb5d1348aa4aaaa22ab1f959559f8bcd565b0927a95a7e7987b97e9fa2c5aaa5562073d4fc84cb50eb9)
(k 8 17 0x13d2c5a129ed491353ca79d69124e899d7a114f2473381aa8eb606ba4f507404e7175afd3c57cab44d019394f95a7ba9b08d753ea2c924e27f615752d508bb31cb5689822bab5344c12c5a13c95d554afa9f2b4b53f64da45d55d2bf61d48d7b48d7bc9795a70249cbcb5d22575615a54aa927a44cd75589eaa36353ebe2c689a9e692c50eb90e7b08a9144af956c9aa975a8abb0925aa595d545792c36942459d4fb4a1f2a2ba68b25092a493a13a7558b0a93274b4619d65ce2669d8ba7cf489ac73faf89eb5c9ec4caeac2a4c9de7891e65bcbf558f735ebe55489b5c8fc265656c478739972b44d01af97f611335595d798c3afd248f8ab203811569164981246922ae122c57355938cb525512125cd567f7d))
(k 8 16 0x23ea7b24a7ae4a8ccc33d7264884d555196a674b20e5463e4ae9f432a2b0ad33f0bf33e66a1a7f7d12753e7a3ad274267f89061a2633d734f9e96316344d733d29f2ba18bf33e66424b1ae67f71107bc8bfaa8aaac6a7b5d099585e6aa196c9b0d3d51998688d15d7323aec2545615294f22c93b4522c92f2b0961528a7b5ceb48aa455caa887422aea7de555584d258992b99e8bc96164cf52da5884b2cb4cb5579f86b8c335d2252cad4b1ae61a267586daa4c9ca81a6d2a4a84b118653abaa7b245aaa54a5245391668973a7b2475a9ea948cf489ac675a133fc496152c2e5af2b11330ceb15264e54d22c4b523ec922675aa52230cb522653d8730ec78f2c689daca7b25733d054ac73d2e464d3d576b99e1ae5ccf5137bccc849d73fb886b8d7426932b296a8ccc73aaea8aaaa4cfefb5f)))))
(br 132
(br 164
(k 7 12 0x5cd551a2afa8e2fd67a6cdc4c902a89825995217f7d565a231d71244c10c35db465a244618d1b2a9b5551e7f1f166344c14fd478f8d715259aed559b8913055f1525556699d4d47be9610ea4eb44c1a6955405474cecb2715623f83b58aba986bb6c9fafebe18e6bb6c4d93255a7ea7bdc4c955438b3558dbafafeca35c9fb1c4b8ab9fa9ef7091428914b9475dafee32b)
(k 8 15 0x14d51d43b3b1c28f59594b0d36ce51ca5a8e5569b1fb8b4423e9bd6569689431a31f0cf48c4ee2167132cb434dec22fd1312f434dd833f0aad354b898a92cc59aaad19b859c3e86182c71025cce360accaab463f530c1b4859dae7b97f432da25f22b5abf3f0712e52e2a4bb5becf47b89371555c6be314b3b2cfcafaa6b2d0ec32b2ba4bade4055130566244c15491f5753f9b860b1cb8ac260cfcc88a1e45835396854cfd539986b95728dc465a5aaba1c992c21670f47d3f1014292fa53236f102bbb8aba173c8dc487d8553651514c83eace87266e231c8b2a55747055b0712274f55cd6555c55d6587dbd4f47ee25bd1fa8d4e5745))
(br 164
(k 8 16 0x1374ccaca8e6193f51e9e99c9ca7a661af59594ac986c71595958699ace4e2ce573d15957d4730cafd3cb2cce4e4fe3e41d330d760aa2c4cdc2fdae619225ccae2a52d475e4267062e6be52de76b151b5a66244a1306f37110d47d2260d665a2bf271172b1d630c65204a1235825dacc46d2b47eba4ad1fb5af2c713223eeb6094246d274ad1f48aa67ac92f23d53aa88489d65c89d61c7eb22d5b14cd791869d17289a68ad97e2fe9ec9842a9cbf3a96e38cb728e6bc58c98b93d7135f1774d2e6a5d96ce24581508f33246798e5faed67271672b0bf488b3b022ed22a77594b61848baccf2fcb75cc7e7a4dd2b0c32e65652e67655c62ad1)
(k 8 14 0x6bcdd2b4cc648d7b4851d8e51da29932464ad6a39034fcd1b2da462512345936117e2d5aeaa95d63848a6eb0d9c48d55a227e571a2aea7e64d7c1ee06738d1aba65675993855d613464f59998c958451527539a25a90f2fd876995cf41872b9e819e89324eb13257d92c31713ad4e6795930ccf5f96eb98f8b930e573d45451c4f52371565925654d448b8de559147596c6acb24aca658623cf731d1f758839eeeb0c98fa1f595ccb5a351)))))
(br 121
(br 163
(br 152
(k 8 14 0x2fd6b29c2be4ec312b4ac7c2bdde549a230433d537d2f6b5a96ef1aedb1365cb46662c54d4f45ed4f60972ef1dea9b44304a92655edb938c31a7a715e6b97f7b32d4f95c64a4abea5854b2d578c84cdc65a25ad153d339b82fd2e99296b918a58aa6570d0d7b598632d49a786194eef2a63e2f6658cb539336b0babd996c31534f9396d119afa9771132b8b52c094219ea9658a973df47794f548cb6dd6667152ce15e8bbd97559ed62654fada9632d4d5b45c987150912956260cb61a23e8cdc4244c3968cb8f9df7b43432e3f67688a9455270cb458bf4cabca7a95b64551f9fc3c43cc1314b957857c349cb6c5f4db9ca1b6b4c8bb272ef15324d1f5d972cf2ae275968fafda2304a32ec60abd8713)
(br 156
(k 8 15 0x50ca28b1544d1a7c3c2bd622d5b62fccf68c4c5c9ae618a9544b1346ca2a2d72ef4fb8852dde54ae5018accc35ceb185575776b9d7715654d99875df5599b867b447a8af2eeaf5d176c317636d5eb589c84a7932484d733d8614e61a8c75956af2ee1a172991aea753cc329e4c987033696b14258d6c2bc9d3b8af36aadde18662c0453ac52a0ce5793aa72d5522ec57d76f50d65596354576b913a5db0ceb68c7c264a730d4f649a32d27a589b60b9bea9b191432c4a1bec064228490ac4d11a3018f836efb872bab5aac909a29fdce262b2ef36cacb461f27)
(br 164
(k 7 14 0x6b987334ac57c5ad56b231252a84c925481bec9c1fd5e499762e59f032c626ec93465a4b4b2cde7b1b1965a8c93465a9ec7c8f93358ceb566424ccb930d4f64c34908a7c9ee6b492b1b727afc54484db938d7183275a89eb5ed64ac9088b2574727619672dad749d71594648cf3bd02808ef60d666613367c9da256571332b19a7612566dc046d959c0927b0b05510cf5c8bb61b469f19)
(br 168
(k 7 11 0x45458a968694b778afa96d76d90d296ef36e5a30a40bbd0d9b8bf36cf5103452ce6dd3e57190c33aef22c6b22b2c114eb18c9333dceb58c8cd6592204ef1eb2b16b374fd73210acae64253c95b0e320a35fa42aca96c33ae5ad1)
(br 128
(k 7 13 0x93da450e4ec9182c49693c97d8c868ababec9d93610a9946d730e669f86bd8471840b2efb439386bcccbe96d819a3278cd6449ed20a74590268afb2764861ccc53c9eb35526e998c390a334d266586566d9a240cdb8ad148c9923258929ea1997033464e5a55f959214666f3d)
(br 140
(k 8 14 0x2d4cb625714341972735e6649d4e61df4a7a4e619aec4ae25c6da36d4bb2cb468a9e1c71f1870f96854c546bdf450ccb5794b6bc0c22a8bc58d7a5bbc305aedb346662c2b130429cc3bec84a5bbc2be86a7b6cb6b464f5929655d4b958c335e5a1962a4b95ac84539862a69e2e4a95ad846196aa7b045399ed193d34779b64ac9929cbcb33335892d4dc57ccc61b832b15edb6092720659db73307a64caec210e4dc9c9595999b0c4cecab968d145c96260971304b1778c1324b5ae6422d54f6d89b14e5d91f51b0c28cb58fae5a33d)
(k 8 14 0x1030f568cf47ad746b9d67ad545a94e2bca730c899136254d93ad54244d4d654f560893d552d1635d3038932ac0d35a222693ad467aba20652c9d6ab1304349ead13cda4618f7aea6647dd64cceb23ec3b1a262973d5564ec918d0d79bde475a2693ac4d492315ae899c34436665ac0cb4b5248c56c23ad1349d813d6aa49c5ac4e9aa926e39e1a7a90dc6a2a3ad1349d62bc899dc57d0c2bee345f66e9fde4b1aa9792c458c0d15b085ac4ca5c550322681dc67a0d15aa373d24eb1a6ae4a1a6e1792c5733786852c9d2c56b3f0b15aabb27899435853316a61cfe2b59)))))))
(br 166
(br 144
(k 8 16 0x5f99e4fb0c5f943c3a1c4f96b61d77989331679726777aca5c619a29595f9ca7b672b29889f758c7afab5bad31566ee46d5b4e475cad3db3a9c28d864f6665a92b4f54ed7089ddcd7ad84cdaf63566de29d77266d7afaceef08bae8bb50d2b46d4e5a8ef57e66e70d7959772035f998a71495ccc499b5e3612665a5ad12d68b286b589bdc54454bdc2a54ee78d89329480dae3e2a66646d3314e8da66c3b184f54eaec7cbbcac36d7dbb939b1ccdae4c52d4ceb21762d55f1f2d6aebdcd789d5c1a2b51c667b0e26b191f4ceb33f2be57d4b2ad96508c3578e3ab84eb0cabac6b597da1a9cb514ee316a32586b5cf4549a2cf8c94312b5853a58ccc4e53a5d9633d15258b3e0727)
(br 152
(k 8 13 0x29c30d3c47d2a86895a9c8fb0d4f40b04938a724e9f32c5ad4660d3e3ed123e899425754f24e87a9d3358927434499066dc4da33910d272ef5888ca3e89bbd8218248a7313435a3590959b691286363150d47d825e5a34916229f1bb88bda9f1bae9022d62854a408bf53d271b11661c4e1a23ea32bd0d23f535994f22cb34646bc35139583dd8b1ba49372374f2a2608f753e362c6271f1024651349ab357525a2b912bb5913bc9ee47c7ba2e9e46d2b23286b8cf72571f53853ccf8da26f7179274de49ab31f68851ac50d43e66a9)
(k 8 15 0x27b1f1d661a1aa2c6d2d16630dde2e5a2102c13245396aa923e67b465a1b6a7152b515260ac34f0a8d5d72d19b94f29c50d52b51538f8a9b290336e7ac12cb6118647d3e4f458ecf1f5386f25a815659ed19385897e30d4f15753b468aa1c7c93aaea5b8c53986a7b1657190d79ba5629e61b266646e7a1438f9cf2b8cc04998c93451f9e87b9a31b968c94044dd6b5396a49d864f50147e9ec111b5c846e7aa733e4ed18cd240c6baa495233cbf6895d52489284b11629fa569f142449629fa56952ccd1808d730ca7912b917261b44a7986c91a26b9713469f2b8694530d274b4b5a4eb9878b93253f3bcc5b4468c9c5c57250962809a32b1a32d8993d24ea724eb50aab99dec88b9b8d3d01172649635124e3e8c9a28b1aa31f5cb463339)))
(br 172
(k 8 18 0x346ce162b336cd1a1a972718a5e5c63463eadcdcb8961408a9588bf35d8220430ed6ad936a5b0460952b17789735db625ca7c9da3331722e479408795898355db11e5a2172811869523ed160cf459a5a9b88155cc0b26a5bbcdb9993327a4fd33619eb1f23f2d68d4447e6e29e6db5d1f45666344a1acd1522b4593c0418a80982d745666404c13450d9b93738d7d8f90134496c7d1593d240b33d4c387b465a3450f93ce436c73c56661992a72abe957aec564e24eaf2ce2bdc7571a2cb898d159d7d5463f310f789a7e3447bd7433cf76b972b59b93f13f7185fdf555b39039bb9c2fe6e2d6ae9f9032fb194e99ed73de6630cb52629fb449ba7e99b8c55667670c134632156adcdd7264d463e59c99d858d2c22bd865256b7d0c334692636c2b9dd4cc8f755286b9d764f21)
(br 178
(k 7 11 0x1811a3371af3319f4b1335485e666a9609334ada3452e24dda33d12ba2c04296d7998eb2d66e8092d68d445caa22660251562688d11a3191a32d0efc5a8b2b899451a32787a2b3914f809336092768a1a49e2a49e364ac68c9d374f63f49)
(br 190
(k 8 14 0xef618d11a3815e666404b134657190e735d2b2f268cde33512969ba7e11ee735cb90e78cb24759ea5cde6665a5794cd4b15bb4af337ae937133bbb5ceb58ea2332bcae6ab210a7cad37095baace5f9b733346321336b9eb7760414b015ac9e4349127998e7609a25e4579ce7ab04b124e7a9ce4ae3f193453246c4cdce50997152e22c4b3191a31f5493339c89a84b896b8a8d189c7d724344069e68c6c80c7e9331113958d79086b9d73349c6ba4e5524293a47021633343d2744c2c63289cac8084eb5ceb99c854a29f2b1af33267275c92b24e95c0439e66a8c65151971398873ccc95c551316268c3e8b39)
(br 184
(k 7 13 0x1633d1733914f4cd633128b012ba4c4eb99c849ea72152b998a022c48f9eeb92a64223f3113254e644ca0235e665a9a3195a45aa6668d2503a128aa4852daf3329f3d8ca02256d19c95722b3f53c96ae6aac7e624cd573dd1f4fe436b29e1af3377a7e4cca7c6dee87b6c23f3d8c92b1ee73cce924fd334ac87cb6a222687cb48acad339c8c3574a89d6b1cce42c9)
(br 196
(k 8 16 0x304a14048096b8728b792aaa29815b545d1945c3af2d12435d13d8c93180d3c9c94f988b1909392d4c32629ed3e02a523290a02c393f6c587689194069eae931484a7c054a28ba32d44c545d1b0ed1577428113f4dd7e8789749d37778972bdee465016b9372bd0f12e93a6eef12e57bdc3f9ee4663ed7c7886cc48f9c71940486aba4069e7d21e8b2d4879de7bb450e21f4f2d487a2dce262d11454f582b091f4f5a3192629fa6f011d689a4f213793917258cc458953212da44e7b015289ec6452e2aa88b99ecc44c9128ca930119e7bc85036b09ec6c8ccadde29f1b7b91b9f921465139b8f74564e5461edb0d19ea024f537a48d127b5d9090f56d3d456723acf5516a2c9)
(k 8 15 0x71da4608b5b23855a579588b15e5a34517958881255824dda33d08cc9cbcccd2ba2c047b8d094ab5ae468b245296b5ca33799e93f102b534499b6c4fe2a9edac99a7ac9b08a92d22e742815acbc952db133b09333e972b493fccb26aa2066bcf53727ac915e3d656a5a6f69aec846897f61d73ae8d15cd2db6913aa91b455521035d5b5555841cf5d34503a1294b9a6eaadac8a8aaa074252ad7995c8d15b5618c8692648aa028129468a9edb22b6bb4868ae5192a49927a2a68aa51ce99a268fdac99a6edbbccc44b5a24c4d15c91b61d0f4b732486f243ed235d992665b66e95e144b9ce6b90fb58ef6196a811ce9bc849bb463351))))))))
(br 132
(k 8 15 0x26256ca6d2ec32747c2fcb75853193a3e1771f12b2754d243de6e0ab536c6bb2c74b8f85754dbd8ee45d8c55d4c5f99f4b93c844860e146ab8f931484a993cfcaa856ec6a5aee5a4c61e17f5b52c71d4ca31774393b6c459529f89529ea90cf48a2c679729f153495d8db7b93f87855a2cbb2f6db54c6d8bf5dd264f3313713ea79ef339085da549f8f24aa0c1dd4f908b59fa8c63d0e3eeb05399e33dc755908ae8c95f6ab212a454d2451b1e6e5ecb536caaa8a27565a4aa6663064f1b)
(br 152
(k 6 12 0x455330cab8ca35ac2c5c74f868eb28c54a93338a8589974f4ce33270a91565dae61a2c4a9524998a8ef8ccac719d71f0b58688b52e7e31c99a973f659762bca7a45b70f)
(br 156
(k 6 10 0x53543a785ad0e4296c0c8194f516321deaf8accc1b74f8ca5b0f27a808b2ccd4f8c8991336b14380972b52be67a02b0d3e1a38d3d564db87c9c718a7ae4b1455d71f)
(br 140
(k 7 11 0x4ac9b8bf2ae57453d527236959eaa29016064e3d6f2990d751636a194595a9c28cbfb691bb19033beb22cb1b43dea146af35c6ba6454aac54b3e8a5f5452cb4919e50d5759938bb28d73331464d88bb5ab62e4b159e5615ea2c0d0f11e87ccd2b49db64dc93b6d4312a5f9b658cacafae267ccd764cd434ad974f)
(k 8 14 0x8ad3c31cb53a927a6a84a7a362d54f81b041d4cf5369e534755094d608f50eaeb1ae759eac1286f27919e7a9d657477d3d4347e4e535835924e49c71caeba2574d33c4ae9a67a2e9e33ca7d348da077919e53e068ad666646d4d33d4e4553d207275aaa44ac8bae955998aaccdae0fb5d4ce4e20628d7cb086bd875241ed241ceb35ee211703c49d42a4bb2c53381d369ec9176518eb28cfa5a92713f3329cb555881a4ebb46cb529d4f6784ad6199a7cb553d0d46e9ab9127678b5af93d3169a2acbeab35f5358249cab57d7d1ae9392b4ce9f4d50862d655f33d4d5c88ae05512babc90d47e9ebe9d44ce368fdc48d94e3e92745d7c9e9213065a49e1b4d64d249b94f4f60640cf52be35e9b4f456660b1256074f516568f8519370329e9ea42e313245ad65a91599aae4f01)))))))))))))

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := by
  intro c hr hb h110 h127 h112 h125 hneg h
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · have closed : ClosedState 0 238 (0x10040c001000000000000000000000000, 0x210e7210002000000000000000000000000) := bundle0.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, true), (97, false), (132, false), (137, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x40004400000000000000000000000000, 0x4b1118000000000000000000000000000) := (br 148 bundle0.2.1 (br 136 bundle0.2.2 bundle1))
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H2.result
