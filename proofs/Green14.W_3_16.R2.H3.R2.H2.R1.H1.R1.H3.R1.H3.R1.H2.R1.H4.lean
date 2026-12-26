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
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4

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
    ClosedState 0 238 (0x40080c000200000000000000000000000, 0x1ff210000000000000000000000000000) :=
  (br 157
(br 156
(k 8 14 0x324bd28ac313a9f0b13e97e54aacbcaca274c799a8f2524a54d7b848a98e847ddd5b61832aad615cd3f432ae2af3115ab0d0c64983797684d53e5baac59bb6de46448982ed316ca11f4b13b3115250993499997f1236758455cc471c95491567196743a3c5c9882c6c256a3c9d516870f07b24c9f286ab579730938cd7c94c3ca89114e95950d82ab6189f2be87b0d362a291126b12a63b07109569454a49d609355086d13a50b944fa5450923350de498914faa5925755b4cc99a7488a6ae315b35f022a4fa8eca44999238d5b9ad15622b4af45c38c969a952589662455e7b2e687a4c8b8d352d0faba0e9f5e9732af0f25263a8b4b5bc4c489524e8a96395b5455656d9b2b699dccd32fe2654cc7274ab9895b5444dcce932f)
(br 144
(br 79
(k 7 11 0x17b55cabde4acaba55dbc49a8659d1c9b9575b4cc9297d4a545156b9d86861663268751157618d1a19675b9bc9c1876147a52a288ed0cc355c2c4cd5752dc6948aed6c649cb519b937a2895284a755cbca28a8d168651d511275b9b8a1d86630f)
(br 68
(k 7 13 0x49a6caf0a7398fa29c34a5e3dc9d221a72745d5e285ae324a9525378eaac28b4145d5e8e8d728536b7182305564d88ed04c15695b2ac3ba4ec925e4dd2550e4f8d11e55b5c49d1f0f50b0c1b5864d8c1348719e4a93e89b2be8a4dd492b63a1a649aace323d22b11752bd562be8a204b9ab6ab1a745a48c92a4810b156ac25fd145690b29a1885a8eab9294314256d92730e655a4e6ea5)
(k 8 14 0x9313657adc3c92260b0c71a66c903ed0c936890b4bee671849a855aab1424887726d2554a9447dc659a66254c90ee569c6a12c21bd5a8c9c691618b7294499c6ab15a71966345273718659a6671d2455a6e71c94bba70d1ad8e3a38c9614d138ea25ccad0af55b44e3a1a4a98856a8457b24d1246923048498a768ada8a4464a52a1188d114338d922a2ab68a44244a53d91aa0aa4a1a66599c6a123e4449a1650ea21874950e5214ab309b94b0c2e81b174ca32502939b85d34cb330ca8a528fd0e8a47dc623e254d6379c74334c93b0c568ba9355dec0934da5442936a5648c930ca89a256aac5f8ee64a22a548849706c31565bb444dd6161a664944996f37b99dce31561579bae6a1c9d0f61ab45ba6d424dcc911e2555e50b0c4dadc6192257aad8273)))
(br 159
(k 7 12 0x52a6c838d33b86f20f5f34d4b478a897464ab36520e894d8c75151f49cafc1d16c318a1deae465ae639478f8b3b1c2b98f5716250b5e5e2fe0e93136d791d4a4539da5e9865156319af8c9294b15f95330e970b1453792f1bee61bcb0a8b13af92f44cc7a5adcb19a66b9455b94e5cd8e62e16494a89531d8398b1093e97e54dcd5b9398b5cce356e5eab)
(br 153
(k 8 13 0x262a09a6af17d98a8375131a9d8c5091f45e625a575a0b94aca9224ab134652396835d14917a61c652241d490a9ba95b194a5624a5422a52916319a08d315aa6abda3452f6a9abaa48aba0ec954942514b72f5a210fd3a52c725e47ef6a4a6b4554dd223f45325312b6d128a638c7bdb0aa4c66ea4c4d1a693531d5328a63a9319153293455b5112257986464becc53a13e5ba6c4fabc5694227d1ead88927d36c39485ba6c2f4c98caa2a0a448ca52c308f2ce329ea3eafa29254c6a6c1)
(br 135
(k 7 11 0x4f48fd24525231d11256d4329149b7a97311314752a112a524c9fad9354f4adc7d3147523511314a902a48b124e9aa3f11ae82249fadca46bab71f1369e97f31a8a74a8a7a26cbdaa65eb0e5227e6a50cc398b048f91da9aba2a6aec7c5ec76122c4c1949292a75168868c7ca89a71da4d1427d3652a6e938912963e5150912b518e93d2fe62a9)
(br 147
(k 8 14 0x9b28aa9c5c284af6497a2b25fa44c75154a28b7356da6244a111148942a51223e94ab159909474225631f192589dab2c96a67b2d24dc4da3d225658e26e639414d51da9a46a25449a955cfaf6abcdc57d4d296089b7288fc444a9cb192ae63ca53a47d1d4a48b88fb06b3414668ac317e23b513e98959541ac98b152beac2a2dcc8ca7b5b699110e6c75845dce737b184251258982509ac35ca2a3eb3732123e935aca2f5b6191f4dd8b1da345114dea37356ea611d48ad30909baa6915a61254d3760d04ab8a9306d254ea2a2ca686ab0a9967294f547bd8c32a69494355c24a9aa49db492926e9b26eaf186e52a49dab855a6f3d13b4715622337c2aba9aaa751489071a31d1676998659c668a9f)
(br 162
(k 7 13 0xb0c7460c7c8f9a35123b490e92a63f411529b89f9aa3f192ae6b98e8f95750e16344c197ca4a6a8646450ef6b78af162f4c334c5b98eab52eea52c5baad5e52c5b98eab5d543a4977624c35045ed5dc4986a0c7e6e05ed852268cf5471a2a8a831f089246c2a0c2e3a2dcc747d0b9493d50d1f14268b94c92c268aa31d2a63951d636ca47512475294fe7c63d4954ea25098268e4c5463a5d63f6352e5f09)
(k 8 15 0x53ddd3751c8f8575d54997d744a4ab619c659d2c5f855abca9cbd314762e4bd1f23b17b38e35cd5f52c8fa5eab5b90ba38c132497a9cb713e3b94e5bddc3394e5bd9d472dda4c5ae64d9732a6b1aae3e324d12a751574b9ab62fd3659d8e5e5ccbf89b1c344bd5252f0de4795f1f4762e42d4e1370b47d132758e42d1fa387751cc7157414745266e63b0d1318ea3c2c3251f4666e3251d6394f2fa894706f9b98ea3c7c3b8b363cbc23c9f9b9a64749f23d565fc5ec65854950451e172524a88a92a0c7c4971a64941b1cbeba59d3751c23e3e97c5e9691))))))))
(br 153
(br 142
(k 6 9 0x2dca52624c55e48921528af2956ea917ad1098da552a29319c9252628cdd54d12254ce6a210b572be42c928a9baca14b2926e93ab8932444a5519c9f57a2463e1268f273454a55eb1)
(br 152
(k 7 12 0x26caf09557af41429b2be72b1162a5087943395890fa3858c5ea6932b68fa1eaf84dc9ea6304b1136a18bb0c45caf26eca57d1761949645654e56245e82b715e5eaca26cd1a4aae55cb2d9c5797aceacaabc5d0faf8af26e8e4e468d5c2cd5b4d9a327a9a7c4d8d14f57a244c316e499429bb28a530ca893a9fa6e930b)
(br 147
(k 7 16 0x1928514aa114abd1222854a7b044a849d4795e519362526393a830ae8f26e0e112a120c18f5967ca3d38a137dccf65648fefcb99beb6252ad28cb10c942d94a0a52af26e94d5cac93731e42a095794a870655cb9a96a19788f0f6832ae9b56ea6c3050ce541a293aa9c5c9499228286c8529509452762e2f4a1978af26ca515e7b2ce8e14329494304b19ca8268cdea69f)
(k 8 14 0x5bd3f165a5d9c6bd06b98c127697571414a53e4a6ce183295bd7c4894a20c3dafcee47ece2727d26ca55b89cb24bd2958f2f2823267317232a0848cbe7228381594a5aceaed5e52272c9272c11925893760c66c622e8f9dca32526d15e9124aa68a19cb244dd22e915e4f90f5ad5f45e6e4dea62176555e524eb06b2c30c7858c917ac7979414e62e274c12a29f89331d3a7d10a9b5b84890aa14644dc9ca3294a7d7a50425a6b394a5428fb04244c12763294ac4466e6b2917a4a3ec96191f32443e93295288aa524fd1c618bd967a5d7d6f132fa5096e648c316eb18c858ce54da08d1a4c5ca9c7d5f45))))
(br 133
(br 159
(k 7 13 0x13521b292c331252464d15866228ac897539a1b314d529c0af43b98ea394e28e83cd853a0f5e286b731ca755a971f09eba4d15063e4749b14260b0e522a274a8313978a1ddc5bc4c5bd8cc326e636518e8f894a968a4d4acca458543acc8586344a8cf4a1ca5218ed5c2fd3662c9b5195f2ad4b61851c745f94745145908bd8eb0f0628b1f4c6c60e6a714ab755e8749)
(br 144
(k 7 12 0x1434bc28b434bee6a1186bd945afad657497d45452ee41d86284b16be4d0f16e6bdbe861af43a39312e6a1b5c3caa24492264962c3a5d2428e8ea5886d6545a1c7c94975544e5304a5a288b39551304a1ac5ae5063b57)
(k 8 15 0x16f28f5328614a55d4e3e2bb5352d432974792cf4a494d50549638c74e96352d572f292a0a86bfa7a51d4651ea6286bd2a76517e68d26d24bc51ac74750d53a897b27e97312a647d6514751a18419fd6928e972915152541978c1325199a9515042255ab123ec1949632cb671675cd1256c7c8fd0d4912fb0aa247d833d1195e971232bd136a9b2a93310ad2fe872984d1426317a9851ac6a9cc535a38bd2d2a287d35cc3abca494a2661cd49e8d12fecaa4cc6862ac94a0ca1a8ea2e745152650d43731ae61a8b5714189aaa51d6b58e622ab9358e876597c54a9a3aac9592871d18ea2c7e7a52e529a94b161b2d0e630f)))
(br 161
(br 137
(k 7 12 0x2726f10dc789ee3d5e32545274afca6ae284e92c4c9b297745e3ec30d120cbf43c37906d7a986bd5c83b0ebe4e62e93107bb9658b96555ebe49d17a9a7c8aa8a3473a8f8c345cafb5d67b2cbc4e652868bd27365b093915ed1182689633d1a29cab68ab7)
(br 97
(k 8 15 0x4849d5145955a9eca56b27e5cd3da2d4cc5ab658ed664d6f58c378fed7bbcdc9bb16cdab64ded6b724298857ab9734256b213539b95f5ad6f0f0af23ea524d222b68fc854256d3d6493547d5b23f3d609314e5631726e15f3784941609627496594857b04b13a4ca35f59595410ca9fdac3061274a825075e9fd4ca0aca26f59cd81ba26d6a5ddee65656b2af514a45ad598496264d955bb0937584559574766e5668b2111250982b096b5666f412b73926ea2ba4abacb295685797b614a42bd8264963459ec9c9b91550855b5d3713f2745d7a424e9324931d2bd212a1b29452ad4b45c378ff3712641ade3e484496e28ec253fa4cbc48b2a5195b5452928e8a93927749214a562253512b339648b0a6e94d642155156e425ad5f94d158307)
(k 7 13 0x11abd294b10a95e94a589bc418fe8bcbc8e86f21447abc5e95f470e64790a57d4e4e35c47c9c90d1e3e1cc8b10a448fa6f1fe2e21453c7c8b9af4997aac2c5ae58e8e5155351e3e878892a4d12c62e5160e931a29ea1e51c5e95f539394924ebd97a7c2de3e47e2e47ca52be8a1425ea44a54bd0f9885797a5bb44a490a8fb249cac63ae3)))
(br 137
(br 151
(k 8 15 0x16523eb2d34aeaa2b1cf463d0414a54936c92c4a8af4de275865456754c72aab573d9734fc9ca9a6a2dd2938cc7a0a7b151922454a4d96612d460faa12229b28d8658451a750d13d64b1d2613a6d106c7152a35bcfcb6a7ab0894a4ece54529ab872a4ca95e8e9506e61ca932c4a5324b78f8e511731cd755d068ed4cabae75f1264f96f6318eab92624d6f3fdd8b1db53155454d63b2aae594c74fd5754cb7870ed848932a6837324eabac62af6d4c555d7876c2454d06e6832ae59d61b2941b9d7c94ae6b2aff17450bf6496e12958d9427d92548bf58d5d260f64db249f2dc4893a94ac6224d49aadc9ab24b150859d4c63a2e931ecc5aa6b1e1d9b2b69edcc5195a54a0c9ab4d7b39)
(k 8 14 0x5ee8b572b29aa7b5b157928c75164e1750d9acfcbd85ece53d47eb61f55947eae2af312ae63ca46395794c9e961c67713ab0c9d5714264b1e7f770849579cd2c9aa3ab999b41a973fbbadc27aa2c9eb6283271c6c5ac739ab93d4d539a5c5c2cb314d4595254d6c24c535a2ade7e1455b89f61cc5351095b98729a5d7c5cd1f3d91d4789d418fe1076f57c9fb5cee262276528e95cc7a829fa2a77ab884a22a1106c9638e543d554e498a739b0694788fcd8ec9fa824fca21228f1de144e8ad275061368f4349dba98a1dd5f59192509627d939251a31d143311314a6120df3943d62d72124893a4e50f456ae7717a274a90de8f215922a54ac749855e63452deb28c952cbf9ece62e4e515444a111524a98a3b392bd5ca2a73170f64e6b6515358792954696515410c9a8acb39b9c9d3f53))
(br 165
(k 7 11 0x12115751c9b9893155c3f97360d534fcdd870f13151d6e55c7c4d93161a8b2f08928b6525261aa69f112b987d619652268ea9aae4e1ae57d1e3e27b274844e957398b8ab30d092b7312234918655a144e5453d8fe4faf4908c3a2c7e5ed3)
(k 8 16 0x1418a888a4672a2945a3939abc5c619562ae2aa2931516ae18655dae7e122ab4fd45a3c7c26c44522c347672a2cbcaca7ea291518698c85458b8aba7a9bc5e1e22a9ca445b93e9b0919c8589f662c397d6c26a9f252ab2caa894151d3e2e75155c94b09366898655cc64e1fc56aae7715e2b51eadc9c588ee93047e2c226b254876479af7356e4e23c7f53aae3e24e5268b310b1988b1a4ce43993a55cf62e14e9f1fc6ba4f7322e4facc2a50952a0c4c622a4a6c14e8fd261298a4f5b9788ecdcc324a5251d0eec39b85e99258a44c326cb4c243452250c545ae92abd1663171573b87f9b95657455c55458bc7c13661ce53f989398e8c94a4d1a2cbdc753)))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x40c000000000000000000000000000, 0x1ffa10000000000000000000000000000) ∧
    ClosedState 0 238 (0x31040804010000000000000000000000000, 0x4b1118400000000000000000000000000) ∧
    ClosedState 0 238 (0x30040004010000000000000000000000000, 0x14b1118400000000000000000000000000) ∧
    ClosedState 0 238 (0x10040004010000000000000000000000000, 0x214b1318400000000000000000000000000) :=
  ⟨(br 129
(br 152
(br 77
(br 139
(k 8 13 0x294991c6929429f16250ad45289926e935991d24d5e242912d485173094fb1443966578812cc3991eaf498a1ba5092e55651c588ab49a4455c74834c8c524c85937adc944151e6289ba3d26a108f2e68689a6e8b4fb0499a8e51d228e95a528e9425562b46095a812ac5094a8f4f88eac56f56c27c955591e40d1c60c2c57ccd32cb09f5a93a5692227d8214b0925ec118b114c83cd653d4bc875cb1c4c972274c12e45ca650624c55ac44b4fe99ae63abf085909578aa1296a8a4cd4531efe244c71fd3323a4dd3f9515a55dfc962bcb12aa82a6ac111d559622ad5e912669daaea3a92a2a16d218e24d3ead0f24e9961e53eb121225c9d1375a50d372ff2ec08952feaaab266458ab4fabea61829f0e64eabcee2ae999e4aea6a9127572c9)
(br 163
(k 8 16 0x1674dd5b2b667192619966994411e9f8290b2a32f4c90518e9943a76414e911eb155d0c53d43749714eece39d5597dbc659a6619827d13a2a743558c163973591b2182c534e7234e2a314c3272cb304d3cd8cb30cc5106c13e9735fca738caaaf662d3c4a96337b7c44658812558a698e9192b12a269d662b2d16f96873b1c9d16230aac9d93255ae62a2e496b1c6094f6f888a8d2d5986cac69982424e9183393258a2b48716a9f29421592ab419154169220aa6b0452cb66632471a7c69992ab57c8434c6f14f0b17397a7a419a6a5a7c5cb9d3253ca7987952ee20cd3a7a650e182b1364b92aec9558a5b1c64aacb92ab612c2a1b8e771d)
(br 151
(k 8 15 0xad4755511339ca5b186089b972428a9e449c4d9248672324c1aac148692a27c81257164e49f36a92274c12d50622ab9324d91c653b063a2e4a12b46c8c15cc7555ca8a10ee51b260a870ad4e52b529214951b738ad4acc989aab4d2728ea564e4ad1b31d30f5a474ad4ae2623b6f16243a9dce5b471d44d318664c2eaa4ad391731d52cec2e4c12861a25664c26265748125464a569cc363610564a569c8c13c8c7ad09f64e5c43a5664c4ce721669d562a1ac9327284b150b13ed3888790d95398e6344ce7293551a54d515a887b27c87718eba715160a2a6ce54a4cee3a99)
(br 155
(k 7 11 0x752acbd8feada67052aa89d34314c74886f6495a324ad618954847526acbaaac92b556222183438ac1449a4a96d2c589422bc8b64a129ac84499c7134fd4c9aa823269a53482a9b6d54535d3864d346497335cd94b157ab0c7d5a4c64a9c96d6ea6e7115589867388f39ec6132a098673a46aa4951b44c30d77bda9f21648e7242ab30d5b3b)
(br 171
(k 6 10 0x2ad9ba199756ca795b9c829054992547556639ce52e2654667530ee2ad4b6394131cb9ad91d2b4c92134b506de31ce721c8e9ec3693234e3aab53951998699ecab21dc73b)
(k 8 14 0x56c53ab71b17ead8c956e3689d2c2fd724758a2e48125592475415358f430a742d8a46eda31cc9a1cec88a3aac8ab31e9a4b6822ae772b18e558ab24a9f13e55b1e8699854667776183de3c6d254bb9dc958ab3e977aca5c52d2b3e9264748ea4b432ab2bc784aaaca5a4eee52d2b4fa9c5c98630cbfa58ad476865055595a1e16324c5192968ad4e64a8ed0c5454e42eb72b738a7314d30d95398f514d412a670cec550d2bb38932967b256ab5389330cab63e3c4d69623aa71dda62f6a8a6b4b34cf652cbf8587725cc76189525cbfa9c476869ab1d57772725695150d35648c6a4a9338d0b1a6a78e95b156a795a1c2be6aa8a161025c9577f4ad4eadb9e774f))))))
(br 154
(br 92
(k 7 13 0x27cab8bfbfb24abcac4bd0e4b9498baaf632a258a5f47157bf92f55ec615ea8ba52f584ada3da44f8ab6492fa3cdc2fd59b1a8f4133e51af65eec69faaea0875455b2694d9113b7a2eac97eb5132b0c56d22d315a8c74696d252f022f2d2da58160aa2604c15453b252265ccee2a34b5669e266562657f0d)
(br 87
(k 7 12 0x23b595244f951aca92c1122e92422a36153c774889d518b09d23ba468ac9079569325854f1dd22244a3092a8d153a484912d5d230ccb187471871d13a5ea7c3e93ac95895d13226702ae9b49b9562651e86a440e95ab0b022662a86ad424e2e9791da78e3a3c85826315a4744a8ee9f58942d311b64aa227d82326ba5a8912868ac5)
(k 8 14 0x3265e9fa5ce745c5693f3713a609f464aaa9fa3e8ba1c64917588b10ab2cd3224c8f26562c13e863ab44f96a5a54956b044f915539b299121569324ab242ae7d2b582304ad9096ab143c742d4ad3cab220c6d3144f8f3692a64752b348c73cd64586d2a89695460a86a2a9960860c4d5912b5e98e60c3450559aac942b33d5594e4c8ab24d1556c75b214553b1427c8753956c113e3062ab5132ad748a1256a32a63b98e237215158aa713747cca24283a7a56ab6486d197a119660a64305321b4c564c1446c9f51cad3c971ac8c564c8490aa24ec948d93ba9899326c31d58a448a94790a8a23c51b255527c8fd1d2b2c22fed2c0947908a1a29b76e284b12aa9594f4ad3ed9d08acb04b1276c98e836abb21514b56289bac4d930460ad4609b29d51692c3)))
(br 168
(br 105
(k 6 11 0x855a4439fc5ea934555c4ae5ea3a848d94795a269128e2b48ad1d43211372434f55f4253712ac89557532e90c3b4a42476ae24b5926522c11218a87d6095d51522245575153a455215a44ed5cf2b1)
(br 98
(k 7 12 0x162326424dd47969e4508a32844dd4590a9c90abd925c92529a3cc85629109ba971b44e5e2c25fcdc9597f57192aad3e4624699326764ae8f0909f14590abaa4abd92509234ed4784a147493e2933b535625754943532c1)
(br 63
(k 8 15 0x52c51957434cd2b1ce63ac6b7955a58b2d56ce31d2b59d96485154951da196717f778985fa96b971cbcbb94eb289910b43a7aab30ccf8e90bac85c92e83155bb90563d2caaa5665a96bf978aaa0a586fab2e5db70bfcb98ea7192576aa8edde474f1ce2f471a665eac8b112261b2465cbea62b5393269a1929130c5e97ea52e6473726689acaac89baaacb979255a5558e9054de9a32c65cdc61cac65d3e4757166658a52e55a474b9b088eab561b18a7438b332c99a932b6190b11e4756641aad2b32e9f47)
(k 8 14 0xa6ab2e7172cf1ce9bd4c568e7a7cec95ac631ce752e3b2f23a2e61a484679736931e2b4724a20c991231549521a98c930521ac9555f5655dca99d25fa433719ed08b999933579189328c9f14687272284a3648cfaa95c5e99e410912e57a32492ae59e8320a2e4918aa665e41456a3691d94588ae208a331d33152fa8dac224d5b9bd56764ec71ac6294b9a790d4850e834cc2b57286a4699a385897315495558e9c421e862fe9699a565151b4acaac767e2ab77095bbc7432563a28e7aadac5fa0a5cd55b3d9429efeb0a873b19295d669e494b78a731efb2b172416d64152552d8c2c52261972c91255cd565e30c8718283256a708795ac256b2c21ee654d5a2e6c3430bd43a76e308f29ce35e8b0a8aa738d926099661d3e8f0b))))
(br 161
(br 105
(k 7 11 0x524a3a57590af5295a24d8a3154251d5327c9baa72f4cc244c90e54d3e20cb52fd2655ba4398fa4392522e43a8e4b4f48da4b5348a26292998eb041e4a298b395664254e4a89897c851752939579492a7395663ab1)
(br 98
(k 7 13 0x791628b46c5893ec119260c3430643050c1a7c94609231d44c1e5d258a944f89127d8251c9f4756251c9f50842d84bf53d92af2725a8996094796ae4a3a5e3249913d2fe72a58b891325394994745d3f09)
(br 63
(k 7 16 0x11d44ca53a453a3ac923ab123a928a390c67419c659ae46399671926791214552b5594e6596629505173bf3a8cb24ca32cece294b971856a56bd324b950c24aea6ea385eaac5cafd3755d47b185fc5c5c9934784a2ca98bf1472b45e124ad174957252a269d0cf54e9e31ce323c5cace2e9bc6c958cfa7a6e4de8f2d)
(br 133
(k 7 14 0x27c49916a713e5394651d4f559f4559ce2574f4bd4e639cc28d7a2b5965f98e872a69e8e315aa3d4d3d5593e11e95c24a327d7a14f41a56ab0ab59d3f51ea651a9d9262c834cd732c210e3d3669e9eda5416592f63a44365223645fac50f1d16a5895a28a5aba447b657a3658e5fa944393e264a52745a93a9f1925f97aa74193f28f2d5191751d162d45390f3f12b43d3c459225ac5cb294a5ad1d56b9)
(k 8 17 0x536369315eab28ca99ce54d6b82cfc2e59e2828eb2eb39ce63aac63b2ea619f6731ed608e5fa1cab39e774f276a58c765841a9c9f28e5624ec6304d98ecbc14a5c95eaba98c92b676196ad97cdc414bf23d5622cab0bf45957973588b23c52aac43a7dc61d483162ad474579564fb245593ec131d2615eab998b967c5c959c65190927460a124ed3d3b58c84a3a7d0c132506af2e4a5559052c69d90e57b24bd1598a94ab933d164851743443c749e95aaf29597470bf6493e21d5a274a128a21d06ad17e99848a3284c113e67926b32ca11f174dd4731ea651c32a7b174f92b73a82ab12141a664cab44e58274ad52209f9cab2c132443ac63a27c5fa1c51aac97ab289b3c5599e5e95d4252d474cb6527296aba4092b86ad4ac9b29c98296c9497d157217f0913ab917ee92c54a71)))))
(br 105
(br 80
(k 6 10 0x3c9324ed752d4544ee265552b25747a594f51c629872b2b65e574952f67b092aa2d62a629495664ac10a53c9375c53e5665651515a39154955b2113e9595ab1)
(br 76
(k 7 12 0x1655544f9062b2914ed745a8b54ece51509f5aad32d1225793e4bca727d8a1fd5551c308f33910e9e8ca9125f2b52845a94732bcab9e49156c249595a27d2b2b6fa244958cece2bab528a9d4b43a2b52b9d8a545ba4829392449f5793b898954e5154b63ab12d236aae3148542505488878ea26c1)
(k 8 16 0x27cf2b50e22a96a51d2b428f2a514a89a744f88b2149d408a527cf2ad15a42a2628e8f618ab3e8a727c9d43b04566ba1645ac34aaaf4aad76724149da14950c327c935794ec524219a2620c713c92a2bd0ea5186208cf1bc934189357ab61215e9327c54e9e4867a2ae56a52ba45c9390ad449ab4a2a75d20ae36a3aab01e4dcce3149daca2e9f13f27a3bd3d4e2ac9d8f8779ba4d82911611dd4f4f53ea3a56568a3a7c53e7643c74ad0b54fa8e56ba6d207d9092b1d2bca5105b8859e6c56c5c931251c9f6421f4691657a2d4a52bcc5446ba4151d4aa444b42b95f992c92aaea767226eb1ae29f14b471572b4744856a2d4a5d2aca8aa4b39ac8a395a95b0c558c3a9c744fa3aafa49215741e862c8571d2abb391264fad41dd223e95e29ccb398772b503532d224c879cc6c24672a395a4fcdc9ca74f2b1)))
(br 98
(br 96
(k 7 11 0x1d284a44b5085d3d3d48a9c3c87548abca123a1b55d2732148ac45fa2612b97a265fc26ba25eb94085994e912e61a4269299040c85d29c90d32c8b4c890a56a72149928612899170ea4ca2e8322d724dd5e9f)
(br 162
(k 7 12 0x34ac4d3c45ac75717f372125857253d3f5e9094cc2c4e52548a42428b932490a859e2de244855e83294a91216baa4c25332f1325093d5c9622c4af64c5cb894f48d174ad7a96a1a22c7d294c314258992af90d1c4b5d22a71b215934d)
(br 90
(k 5 6 0x91264aaa5a90a8448522b12d2ae889a7d8942e5ab9)
(br 150
(k 6 10 0x2c4b9284508815c9e4509330914285171a999e5ad5b8ba3a47d4f9192b52c71dae8f9705cc5d71368c93a451ae4f248ca5d1e122850b892122c54a6188fa7ea4a8d730b)
(k 8 15 0x9f51c529c4792ba2bd7a3a471528aea94a3abca36196153d0d10d5994f630a72bcdb554986d2f49529f2344d2b14a57c5d3e910915e98620d4a1c4b78ce8ba453eb907d256c228c9f42b24255494371a43495d284114e519e497a462f62e2f61691ae8a727d0a9914986949b688da6e95526aa17a6d9e93d2c695cbc99ae8a742a84428aedc6c230ca54ac2bd229f51dd222c24d22a727c46d0a4dd22af6484595e8da449295da69e4a6d25622da9ec24a3a56792574950c844bca38689f2657a13e551b52a236a72bd92495d21b4bd5750d5c8bd57495588b8a4448b2436922244af46c722369164ac6424ad1d28caf13746d4ae921ab929a9ea0a2464a8eac4f20c327cce3e85e92aa527e2e5c55d2f50d49a444ab24338fa9d93d8bae4d292faea661339)))))
(br 92
(k 7 12 0x11f4f2aabf1559fcacb298192b0427a75aa84fd953d52c2453ecab0ab253ee6103ad1579927f492f6aa2fe831517e554a5849256094f2fe2a46d154356b6922aaaa4a2ff3223a4f96b6555525b88a32a64eeaabf2c54b408b3a7b65294a5d557a2d4a513355496932d132705023a5612b4995e8bf2d6b0d9d4bb8a9217f9917e58af5498a89946d619696753d174be4a2fe1b45)
(br 82
(k 6 14 0x84a64d9097a7a993a4d94856a29f2b4f556133094855a28d62cb242a296a488889e5095092b6c8a728d32bd23e53d1e32c7795b0ca2aaa56a563a4aa95a4be57094c962bf)
(k 8 16 0x12a93274a108322d9249932a712bb1a9e9f19227d8229cab28c9f5e98e730a32849f5e8a728d7e608a9b24c118299285567d12b5e8ab29c9f608264963ba7aad4ad7e15a4f9469963a1c84909265464f8e327b1f4ac439621c7534453d2b5264ca9c24d4e47a7d824248f28c749b2366b2ab2c6208da99ac4a3a2e99a7caa88f25d6a3a90a99658566a6a714f38ea651aac538ee514fa4aa66b1648a3b2c55c7c56cac24d328fa8ea763a44609322fd252556232cc924ac14889916b46d6ab2a4ac11965fac50f1d2c651549ad91da589eb2cbf14bc3a5c20a6f0fcee34f2b4b92b43d9c5fdde7e25d1f2fc6392f2b5265e2fc5f91e4770e9711faaddc19c875f8976598f21d1e46cef67a795947c4cd4955a1aa29494eb2c6589da7a3e8ec3)))))))))
(br 142
(br 160
(br 157
(k 8 12 0x304aab1abca6c9cb1abcaa438c934d88fc68a9bcd7caad44a782cef36753ebe14f67bd9a7250cfaf9c638c69aa38b1526cde55512e58ace9e304badb4a7aaf7b2135fb3cf45cada2af7b1b36d4d8b9a89a62fcd9324c12e553132be57ece28b51aa93f57d672b18d5e551bb8bf5dc5592d51c1c1739d2cd7ec713d5594659b9ebe272c121260aa4b91368593954552d930a54b24bb94e83ac69e675815f5855245c92d64de50b2c73d19e73dbece2a4b1304d932467ae6af43)
(br 175
(k 8 12 0x1674f52d0b4fc2fecf3327e564a92cebccb535a3c1ca5957a99515e66a52d539694b32c9b99c4c32ea68d96962cb354459c6d0ba58c5a2ccb16251e0d752934b59e7f251672ce962ab07a38b35546195f6799cf45464a20d6d6a96a424c115351868d9183815445c9b25493360dd4b5aa8b52e45c8d9559c7970e3ba90a5aab4baa4a604a8dd75e4b70a5460ec7b389a936d92a4306eaa8a5ab959cac295b25c844973bf6090744d3dc98bf51c60c1c9ed5d1628ec118ea3b25c60a32c4bfb7aa6d92ae639cec1928c116a9998ee30b560993612670d54ecf43)
(br 103
(k 6 9 0x84a44a193550d5a5ab6450ca19ae969ea26b90919a955a88ab2b4b92be86c905c9aca344db228e122d452922b32be4225592a9)
(br 184
(k 7 12 0x9094a912962357e5a49b23484d0d121aa9ad2d212a6bf9c96752d3da4b045f885da55731c9b11299abd822574f55e42a905922672a488d26caf5495790ac430d465f88d1235fa279d2165fa27b95249a96b2d6089a943bae752d9cae42ce8710b9f916a32874b116b18f8bf172a32c65654e2647d4f59e7ad9)
(br 85
(br 220
(k 6 12 0x46d2b4cc9a9a73f2868f8d929555173434ceae4367f0b05c9536753e56a1a669fb9d7701ba7eb136844b04b12a4b93650e28d218491fab8a1b667b4729eabaa29a9a628d3d2e55323)
(k 8 14 0x16251ab286d0d3d10e4dcac4951e5995152d592fe1a2fb4731c92ddc9eb9e874f316bc91e54d771934718f4fa1c1c9993d51c4d97252d4ce7a1d5c4aeb22d6973f14954f165793550cbe916a942d23438e3a1d4f2be8e28c952c4a9afeef1f2cea79471a654ce438e8ebbdd453cbf5488b9a9a7578f89cadaa8aa4488bf6097335838439625fb048529ea89369ab6485aa6a9928a492521552c14845d63e59aab0924699b667a1bc5569e9fa1c9fa7ca8a6a21d4f5489ed550d2cd37472a24d952e795e0cb3935a789fa9f0d29e9faccac9926c9515c8b954d9e5628b5128eb6aa2a911f358395721aacace871b254afc4d522205b254ac64a5e42a54785a5699d9ca3ace7a0d92d4c15c92257cd460a4a6c59b5beaf0b0bf2ce92a0c8f4397d4969e1ad5ea934e3fa7))
(k 8 14 0x4fc4b94e30ecba9d67c7d3c1bc6725ece0d7514d60e63b0c15f3f53d4f230de91a4c9fa7cb392ba7a7ee7136a89074f66a698d39190d4f89b73d1c8490b584712258242d514d5722345fa6c5ccd5b27511649946b6957a889328d52698c3acf4f297574fe1628c95a6dce29e8fcaca8a1661d579a9a73f61831d46bdaa454db486a7e47aab3521a95d44d3a392b4fc65946236da4944354e57a2ca35488f436a269c8c2349b1fea269b0c4f6f22a32bb39514d61a14e4596d51aa5358fd1c2a6ce2ea5ad9e7a928c186851b64c18fc2f4e87))))))
(br 156
(br 146
(k 7 11 0xbf2e230cdabaac4bad445167aacac2636a218ac36b53558a4438ac25c589566a2a9322287494d4a9588a52c43eaa6a2d905196335488a4ac4bca93513c85397f6107d55d4552c90c3af95955a7657e7a1a4c91533d153593c93b11238952ab5f9431e4e74fcafa87670a9ab94e69afca49533d28654d650e2cd5f50cafa86188d3314712cdc42c8e2b0cd455aa6226c26ad244ed1e8d84dd5d3355aa562c1)
(br 143
(k 6 11 0x3648b93d67a4661ae48692a152a3b897914f916480c5658ba4661dc5724d5b29129691854a1e8e2665e61847a1d3d152bf55b046a8ab649456c93531455d0d72b1)
(br 158
(k 7 12 0x53b14a52d4992c244923091225a85fd7d6d166d322ec5093a9a8e21d3e55d0e42b12a2d69d54445f95fa1d96e2a4ae42c4a1aa7655d4afd16e2286a590a92d92421ac8f2ccd315729cda90d0d6a2429b50daa5c52116b4962b04a89b21ec91584bad457220c62a6caf1374f29c62d4f5293657accbf9085529ea1b5582a9)
(br 161
(k 7 13 0x122b0d7c9927d532ae639ceb5aa6ab33cd2895bad44abccc538cfbbd1c6c972b0854a8c952cb4b173594885fae4c9366a21574b0ab46972a9afd8222c5ca6ca31525f982ab58c1c5453248848522ab29cad648a3c856245c610a755dfc55d4d82165ceac24894eb6dc458cd458d2572e3)
(k 8 14 0x16d5446d22a4fecaa88b96291531722bc93f55edb7119258a546296a546f2b6aa45c98ea987f2969bb2a6aa2d2452b16294b6dd4b5516ce0faa32c6f21533b26cab46d1e5c5352a49562d3c2f33512365152c564847a8cb111ebf5c847a1c9a98a5aac4c5ace4798abf60d8460c609b351a58afaacc354c256f2a8d3e3617e5999671d7ccf06339ca54d9529912226b49608a92d6c1b0e0c90922b0de65e2a5112425b722911526cd446296ac11456495260d868e24455d726cd445ab067e2fc30d36545574f29ea8aae306d233cabbbdb42bd5260d86670d)))))
(br 144
(br 158
(k 8 12 0x2fd0aa52b416b79448af29c4aab45690aa584a445a98a224c2a14c5848448f285684354b5b3966695c6d215ec53546aad692c104daaeea9a94326c4ddd443937451373556847a6c43d0d6a1368f2cc65d0d4ad90a52d5235f98a618c32fd1246c23cf2b5514a56c85915b7917e69226d20f46d1aab551692b10a52bd8a5f9a6608d310ac53063655c315374f0d3bcd0ca4cac48d4a57acdaa21c439264fa6c42a9453e36a8a129163860a6c831374f0c1419372b12252acc95afd56a9)
(k 8 13 0x182c535457d8254d8467abf59153450af548a9a8ccc5bebe67a6613b56956c92b2a4b043c9b964ab2a4ac5c743112648852a6d52d552324d92a68a364a9a88c1324a956471d46662b2b1136c91513d9a6a9969432b2c12d264917acac4a2aa6d92f65a93e23cd5a7aa66b130635ac9104a90aad84a24369221f5434289b50daa62b2445a9e42d33a1a766044db9d6ba3aa6c22da59d43c8889dd6c2c914ad909b245aa5d61a656c2314a5b6aa6a22b48915659d4356b24a5b646cac4aba9e5457352e1a1666910e55a0ec2a9a29832cea3aac30e8ea2a877d161deb0b4b4b4b0a2a2fb431074752f0b5fac8a926c63d7d571aa22a6ad7cafd3cafd5f167d28e5f6be57ccfabd0c60952b308baf99e9db16932b))
(br 164
(k 8 14 0x2a44be56a1a7ab913db9a8e3087915a615c947185535115a294ad4c9515857231c2b50abf54a0463ad2abace11a87ac89dded57a589b214c5978c59eb04548a9254993565a51440cb6c247d6750ca2aa46aac32d588b159d430f32d13fa2a5a850a1a6c7d2be4a4bd4b95aa6a2214a5dec43936b3ab2979514b696c71699a90a6d1c686c3c6aaaab4a2a4bea35760b242657eb3899a585fa6485b8842a346197335322b3ab2a5a5f4326a9d8bf958b39e95752e5e9b608a2ab49928a853122e4a9928a54c8a942a0426d4392aaa9ab06a22fcab276546875324a56ae49f87da893226cb9264a556d1562d918a4c98d5c89fae42ce56b18a8c72ab572571521e6393dabd444365e9fda5825a56b11)
(br 136
(k 8 14 0x15915134eab3f1b25ccccaaa962f2a391a5b55f4dd54aaac24ad46769fc1cb08306dab0ae4b0a64ba96d52b66a2296911222961289264979474ed3f5197ea5ae4546962e5462d57ed9aa8639569b2aa872aa96b0ca8ccc57e0f4b2be96a974f0892c5aa57d5134d56555733faccac2c35fa7aa652d3fac93f1b2bcceeaa0b35293258b645c94a4cecaaaa44aab06a31313625e2367e99ae49fa662054a58b66a252d3f12f5cd445cad35515f2ae675960c944c912528cc9646d5c8955a8ccdc444e245c6b38118a698db096085c6da8d0dab8a6db2304d91b371256a33d)
(br 108
(k 8 15 0x287711439f848a8cbf959434ae77554f41e53f5a9525d5722acb954c1d70a6d27e9edc45bd535ccd5821255493252e04cedc4b8a6ac1488495566d2a4a29733558d645694aaa858ab589a29132ab2b28aaacf4b6945aa86659556d15755567a311899e85c9c4c1aa916e2495452aac109117ea299475958aba6e66998690d25e99d0c4da9e9994f1829b9dc4c1c50a216ea5d54aa2846d4b75516ab2b14a13eb9294ea4cd3f516be50d0e28cb155c95022b555071aa91467992438bf4d8fa851564f543c39062aea72519e5ca95525553d65571624868aa962b90eb79b7a36a98479c458de4aa194751ee9453d3d5993d53d1fbd2562cd2b44ee62664bc356fa7a7a53ef37529ebcd166b51)
(k 8 15 0x172bf152a3146a5a8628e7e9dd545f945a58a951cb44c95359296a19439d887256a1a8e8a50e5a2e4a99e93b09936ae24a859aad1b2e5532b25f0d0ab5c65a97a77430bf2e5533d38d843a96163ad22fc9dad24eeaf4baa8a5cad3f4beb255c62da55910a6d18a42aa67ac1143b08a3cad4328695cec55e7e4ae76a1dc4439575a57ec1256a1a7761aa8a323ec1adf2d5e50d147aaa0e86d868a8121ab092fa58a1d2d0e435915854616195a774b27e9dd9eaa186438f24a94b51cac95ac260cbeb22d2ace646d2544ad843150a36b067a911465fa96254a9b094ba7a7e8685fa96b910e5fa9699155435325556d5cdc459d465f9c197a96811021dca348975454854ca54a5b42172a328ec7c384fa6463d7c63a1cab4194b4fedaa99594730e5fced2fa18911a66797e14a9163aa67b51)))))))
(br 157
(br 149
(br 77
(k 8 16 0x67b38ee4858743d8ec321e4ba6e7b22a96a42e70b95f96763a1c39caad8e6e2db3758e5e445212436d242c5b3888a436d31535218284a56195673cdc738c5b3ac72f53c5f8325e15621c975f8abbf8eec739ebe39e9e5545858b66e5aaed7c90b9d4fb389721c2e4eec312e43aac5fc77af911aab1eaf0b0ee1dd8e31d0e43cf6558b398ec30a59baae7b2ac5e59c3e98ac710e63d5e176f2be3788397db38b507c9763d7c64aab5753c284f2aa94b37618974ddbf1024ea6e6f12f8f3d967285555143c94a9d19260a04b92aac74392d2be62a6b2573d6c969595248494574d462a0c33c9ce52b544b90e812bea498ac726e2949eab908ab4b5551573788d1c3053a5c92528a9bc85ce1936719260d54c53d8a2a049d0d6b94395517e5c9926b1f556a7)
(br 82
(k 7 11 0x5153d14f411664e5414a8a75f8c551c8c2a6829ec4c63875518e9425225753a6c96a31673110a33b8ab5f8489628d314519163d956a9598951ed4f210559024baa6426c9219cc942d6b22863aa8e12166a990a732d)
(br 137
(k 6 8 0x13a8d4d4bf07b619a69713a5692e2aa62d6d7e8b2b63789a98a8b6199e4d4c52a4f6b320e33d515b51a628b954a6aa3)
(k 8 15 0x29c3dacc8b08b25ca337a162ccf627f0b5bc69a9d56730e334d4e1527b598971d5465547b147653546095250a35567d0ad5193751d3f41ce3558ab5387b27eab59a445555a5094e698a7458bd51850e045f993554fd56871625689d1425f59d0e2ab474fca38cf38d4419c8785911a399e8d4d5560af47112569513887d46a6ac75180fb15446a2b6a3492cd45a946c58384e9094855a8b1625aa5ca2aae4ba8cab5f8a2ac445a8485916ad1163894562a6aa33b909272a4921b6921afa34c518246a5a92cd566c31565f946514afcf6161555195d74d44555d35926a5ece42fc59ac51aa18c785d262a554d52da1ece3aac2c31e923a8e3aa8a16aa346096a9cb162255d3f36457d55aca93152874519e9aa8628d8a54ce64a28d350a328612a0c2ca0d0c51b149caa65ab9))))
(br 146
(br 156
(k 8 14 0xaba7aa45f94ec93a4ac8d49f5599088d489352a666c126a6288fa78c92b57e3a4a7cd4c559b0cb8a9223cbf38d4f56e6a1577b4d55229c6196653ac4a3628bfa1ae460839e9e8bc856224cd52ad52274a96c9175c89aa4254d65450f2a4a6ab9648c157d430b1ac9d251dc47499258461de563210b983a9f351262e556a948846923214d4e9364b8a6ab93a8a19a7491926cc845ccd4a956a6c6c8bf909a648454ae4d9bd8b936686a5)
(k 8 14 0x1790c144d6458915509e42bca5c38a5a9aa42bd5260d04d290a54a2aa28a9cf54d5164251515acba4ac9828ac445c9158895f41db220571444c094b5974d8c5c982a0915749434d5b222b111454da9ee910285a8654a6ad948d548aa5a5c68a5c5352f45ea6a54b66b257c3b94eaf30c28caf29d36e704b9163ba6d5e22d4654c4c2bcfa4885918e89ac9e6426157148490a34a92ab0b0a98989b73945aadec57ab25cd0e8245c8a9e45f94ee728b550ab90943a2abc53d675fa0ec32e692c915242d435c8a96490b2a5b223d792cc549b38107960942bc8af54a44ba9a657d14509b2a5908a9514a0972c117252b645798652c8692ad))
(br 155
(br 86
(k 7 13 0x1d25555d4ad0469cf469c5ca2ac664cbc34ca95f92b232d2b892f12a1739d5e66ae9a88b92fc95172b1a48b113661972aa95f2f48e831512f48ce9a88c9a491530a54c6e830535a3c91e8986f2ad3635a3562645d1e935793526c1ac71a89a64da6b830d58991e9356c46a7b47618c72fc7128e53b4c29ef74326d4b21)
(br 100
(k 6 11 0x53a6c4d916af2e435a8ec31154b4b7b06a394f214d89b25a84936a745b9c84a5a136a72a4524894dabe427912624293284b961821e0c61dbc1ce42a0a4d5f131418496d50c97a47518aa5b55)
(k 8 15 0x48d4106aac4a13c945848c135561ac98754d522a76174c843169a9ec443a6a23666b150d925e4be7aa0db62248c7391f615654182874d45418ad8cb4ab2544ab5c97b18e8953d2384891c25592e68244cadb0cb9295d24bd234d5b252d414f51748caf9b2b49234bea3110e93652f48ea2236d92a682acc146191aa18bda8c552355093598a92848d2c45091a58933110a71be5ed94d82d65f110e931469d25263dc852d5297226d2d364598d62c4b5284a5499353149bb7c85870f14e598b3348c131d365a5450ab6097aadc855e18f115c86cc4453d6653c854a25b1148d1515e59937216182adaa48eef11034b0ca5508c360c846194ae9136d93a9050c348ea3114544d8d317ba922d5b5798629d4b2148896a94b904ddd56190b0e1f47)))
(br 158
(k 8 14 0x5a4e918eaf8c78baa4a5abe91c4497a476312f8888724434d1ea2854d4c8d1468763a6cb49aa54cd531e9ec328ab489754a926ca964218ab948424c87638a95cba65b0f2baa2a826c8a8cbe222e5593a65a3056931cb3a9e914b613550afd4cd542cb12ce638a718652d9cc7a7a2f7118658c3e4253d5558c85c852f84ab414234d43b0863d74bd2a5830929f118d8c735434d5f43182638d5a7945ada6c57b8c295ce5895b61acc73962a7908adc850591854c8460c24a1ba65b47)
(br 161
(k 8 13 0x39cad88749d5c586e29115e2bc8751b2443ab42fca70e753a06a62fca72cd5610e73a6d8ea2ba464864d754db4a82324a4ab458aaea7ce482949bed1d362b42f5574757b8caf8872567238d133a6824e4aaad351163418a94514e71ce5418295d514a72cd130d31bd3657b8e431b16b588b19cab22e4afa48e7244c92b45a55f749c69b28eaf908e344c60992af82cd46994e2428ac3cad325554d96650626485c72f039d365cba61e2dee9a394f484605454d95e5cba461579c097341648af2e4a51731543e732d)
(k 8 15 0x53ca8d54b3a97455045054528a8d2a6a25158aafc8caf9552ab5f5b4b6ccd3612b55a889cd6e6b150a6b14aaa36471130ed08c19c95551c2e58258ce66a2e474b14a922a88a1e9baf93931671a8b5b55488a7361a8cb49aa6690856992a3c86ce5b53548c56a7226caf64c852fa794745d3348c64abea8c86b65b51122254c8c5c98264cd60f492228a8b0d756d2dab0d1515909219a8af9a6a8cb474aa31516a6ca5e99d05350a8c2505a0a8a8a91597a669aa46aa155a2d7cd90a396ba48aa5b512bea8a125465b4116db395b5b561af8b0ab6a3ab8a12db673a44bb169f2164869cb4d909b2fea6a298755cd512f53a7957ad8badbd5f16a6aaa7771a757b0c861e151489b355514a2cbc426aa26cd3a09775b54f4bea31528a15355a0c148a9b3350a7d9cee59d0e24c874b887ab89ada54b8bc855b13))))))
(br 137
(br 160
(br 100
(k 7 13 0x28b0d28b2513e4999f2112a8697590db49b9452464a4be1296840c952146d44556be9f955a7a3e9b8bf122b92b4952a851cb4c11829138850c55254851b35077618c34f926266c327c57a4cc62fc41eb699b0c930ee4acbcea20f5b1ac93146e727d2f439212137b5b484d469a9b25e1ad3e2fd26ada6628c9f54ee21c5355ea9a2b4b967d0c51926534bd978ad12f43a0c9b4f925214ad2559ea9)
(br 170
(k 6 10 0x61a3f3715b6199f2b1515cc449593a5496ae912284935186ad9c699d7d715c933acb0447e1250e2a4be2226d5150d352a64ad9)
(k 8 15 0x1518d99650d372f4dcb0a7e9b9d2245830514397a6e2e5826cc545c9522a5b32512e5dc97af897a78afaa6c32869f9bc84455b24861249572242c3a98b9305ce365092e59e137849d25cb0c92b9c15321849b25cb3d5a054d45435cb045de9eab8a99bc85354ccbba7f2d4fdc4679ce1ec9b979252125c9b260cbd35488ba9aa364c18a8e93060b2f20b351b325568c133d534d49baaf2f29e32ccf839cebbcb53f6317e2cc9b2fca3978d309b1dcbd5c45ca1f2e6b15f4695f4da6a26c4590e8d4d4d7832be2a38bb3a9e1352c91b839b9fcafa7f332ce9f8d560cbd2cf711d2b3a1f2ebe95b5b61871d7d2f41ce724297933619cf374f8b328484a2490d6490aa4a2b642a3674b96759ae59f2b)))
(br 144
(k 8 14 0x2d6c333c4cc296db374f6e29127a5c52ba7aae11695d7ca9af66e9f161a1a8a1e4a99e832ea73d25aaba6f4527b431364894a6094511650cdd5e59860a2460aa47958dc53e4dcb0d0c57a5a52d615666f45649435753d2aea98c9bea9657e6f4556c5cad8bb9cf5353d3e26ca92b3516484db25593a4a91932da2873aef25a18a91529f1524db2426e2e4baaead9995f53c67d9d579589f5c4b492b54b9c6a95356a1e95d5e7b4d2a6b58afd4d3630551a596918258d64a9142166b2285d254dc52253c972bf7745c4d95365a9737166589695658226d530f162488b13c937748c12f4cf4dd53714f8c12a6d913eb8ba44faa55a2964dd7d4f0e9bb9dc6793e87286a5a8b170cf29e8fa06a62068a7195f8da5c4d9ce2bd2653d8645cbd4fcdd9335)
(br 136
(k 8 17 0x16ac526cd35445aaa673cdd251a692a7aa8cbc1fd33b88b6cdeb2a6ad622c5fa6c4695b4dacdce1825a9b2aecf43049dbd89b6c96f38eae51d465e2cca318a69a5d9f2b1535aad24f64a53e5e3149b34d514952faa89727aa694da7b9ca8cbe568318239c67cfc56656738c349cdcaeada19f4fb185eb2d3f53eab2f19e1bc5cddd6b172e733ee333a89374ccaecae9a33c30d53a8abb7112667d8c97d567a912b24cd2b25737a68b5cad2f24a95a5e99b0434ebab59e835d2d2b32c5ea2cc093d53d373fa6651ad21fd6928e12429825ab14659821fd332d58a9b12ebb87f5a4b59bb4e5a4f44dd0726e4f2752251aaeb58c173cac4c925595722e5822e53b3314699ad32d136bbaae4de56aacbea29f)
(br 168
(k 8 15 0x12528b33266599461e4c1171318b33a9378290ea2a458622aaea45454f848a8ac92b563a9cd49a9539295396d34196cc964955762a2c664c566a54cb92764a2c2a7daccb0e29b96cbca6a5653c9128d5711ac9122b4aaf630c91170a4ad633257a4dd53452ae28459a44a92e6c73d97c244f64a516661525eb25094f44ac9b4097a275532597848cbd330c3488afb0ccf9597799c342449bafa5e56c9ba78cf39eee4bd0e2e4914bc966ad9)
(k 8 14 0x152aac942cf9197d144ce1a92d3426d42b898211ea9a45458294354e2a244b9364a992cd43e92f45d535ca8b2d069a1a82cbe8a2ba95a670da695f53d3f50d531774392e73c345752218691a2c166a192c31529f297171732f302a2d34a1d4e5b6106595a3153e52d922c317afcdd2b2f2b49692dab4af3a150895ac664d9c2e6c664a56a1b0cbe8a2967f5a4b09434509b64cbe5a594aaa5a95d7c4b537aaac7532c2183691a6a1d86c72f9e8b88a15868b370c958ec260cbc206c22a49b509832d4f69b092ba142b0cbd05a285ac366a2be57eab2f2a647973358a8b92a51529b45928549a6a11532753e2759295ac44793a30d72a9b065a27a4de8b17161a28b0d153db193d95cbc96a5e4bd2260d36122872522e5552b3265f4524b3d2e24892b509338294523cb98a895aaab1ae48f54c284b154e969d92cd5b359)))))
(br 162
(br 87
(br 144
(k 8 13 0x1628942447d9e4957aa93a44883e9126d0fa1851a5909b50ef23149b4493db0a456214d5894ac514a55afca9a7abd0a748b3d533926e32e7394b37b893750ce926ea99ca7c33d1746a6a549364dc9ba3f1719ea99864dd438be5cc6296a71224293e459529b7391f50f02b5b249ea86235127489b508a12244da15924bc5e9931b3548f54ab458a6a2a6bd33cc95494b62864aa61a2a4589523a4614894b0d53e39d93950c9224b1628a9c28ab86a344fa4655dfe6e3a4b12a5231d254e14629d2bed6e7b47)
(k 8 12 0x97a6a96c6c4895aa3c7c97865a44a15466b1509fa6a832526e9193e47c9bc8d5a2c31748d41aa93d13d97a5aa15c497d8433cbd549364dda74124751a3c2452d178f93d97a4650d0db88992a497a4691b084da248faa682504b147d15495d24946aa2a48e4a86a449293646a6b4122ab15cce431522b0925ac91f50c9192250cde1226e4545f22a8b86a4a9124ab19c8a924b6120a96a4ab1a488acdd25a8892d7d5121a9b23e9bcd48693f92aa682c9))
(br 92
(br 150
(k 5 9 0xb126b4956491d85511815849da4b24a399341286246a321cbf3891748ec2508a957e8309)
(br 146
(k 6 11 0x1514545895fb092354d2fa8ab2d90a195967284a523d3fb18a34bcbf566aa275934118a27595626a254523af951ac84edc551a9857f12acd465e2744faa682e9152629715845eac62e2f6a957e8339)
(k 8 14 0x51ca8942b8df5552ceaa9d250d044dd3da393752e825cd4b167374f65f1b09ba068e27252ce9b8d1ccbcbd2251d2f5095d5c45fc2ccb91e2fd4a7488f4fedaaaaa6831f10e2fca35398e21e8e21cbaa96a32fe0e2aa52a729fdc4b6953412863e58483d44a1a485ed455f3152f0c34595122ca955afe6f2325e26ebfb893d4bec24f52f50c5c5a539565224bd592466cd245fab3391324890f59c91a2d02e9b0897c25595254230cbf5a45f9b35906323d6bb193a9fd242868b43e6a58c9da497b395890716337a08bd5254130a48e921f4ad9aba6a315212ac8c0d250225eb4c2497d246cd654216a6cd649ace5222749128f0928e9aa36312a32fe46d9a885fe24c9055954a55493a5aba417a5fd496db392b45ce6830d)))
(br 97
(br 100
(k 7 13 0x4da9229abf32d3f929358f847d414d52ea398c9aa1c9fd3656a327282831cdd1f908e729a634fe4a1b49d96ac423e5fa8d69858bfa88bf9a98126ea398c8da5b554daac84a42ba873a7eaacdebe9989aa0a9d214a8c8692ad)
(k 8 13 0x9b546564fa144fd6a5454a910b31671b14aacc7d23051422853e30a40ac4b8a1a40a94a148c9420f634e547116a8cad622c2a4e4c5f1228b123515689b34d43152564fcb49b8914f6368f89128451e462fe575186891285059a9491628b1631b26b3f8a89b2570b1419592f506ab5192b645197a2456a2d41dd0b45aa291529535d55f5255a245474acad1a66293646a2422d2d44d644bd5995d254213645a36294bda8cac4d6eaafd1db22a32b14743cda5a91b4890f51ef2890ab95d6446a568fa4a9ece49597534e724555b4958c842564fa054a1368156895a75b22b42b6e27120428d3a5e95b4113ea395f5255b214481675142caeafa0ea527a4853dafa0ead23e28c8795a74529664ad234bd46c54888fa8eaaa4457e6e9ea0ea4ab497a5a9f1475050b5597a43cad4309))
(br 82
(br 144
(k 8 13 0x28e86ad18a8290e4f54691256569493090a32cc5564894894946d2d5aa84a395a27c59ab547248544e2bd256bf428890e25993ed346d6a29ac548ba419d0946d516389b5996a50d0b5eb643b88dce4a19472b43d3623c5593e518ab9ea0d7a26c4dba4a7936a36291b34d2d5a94f26d0f2449ba1a9ed1c8dce49c99e69c14a891684a5aa33a5664b491a5e73cad395faa4136a9112916288b28caca45962a57e34d1b4b56ab1)
(k 7 12 0x51aa48914682a0451a0a4e52327a86cbc51caf229113d97a4621c97952bf246a395d4482946216bf448bd2cc216569cafd5341122828bd43a84598a92157a2568514e91659415457e237515045fa745eaa491828cb102bd14195afc247714898951d1ba8b161216240afc58d0f4ad395f97aa917e5ea1442d969192ba441a2e5045ece636546462a2a0b1cbd8494326ccf10ec7282a8af64ad9))
(br 77
(k 6 9 0xa5a7a5fc5c585418dce48b8bf73cbc27cad18b479ba7b211558584555baab1cb33168f2b19227cc98ba572d)
(br 67
(k 7 10 0x2a2a1ab4354859592b5693f55b24449265191f50ca3a5f2b4192b28695a0ccb256a356895a3f5555b1c6988d418c955854a0d4e0ee8127a7156afc4f451cae162050511485548cba7f2b4f6a25a495a733d25ea3a19a6bd)
(br 72
(k 7 12 0x106554144ad0644aac415524ea9c4f52155ab4285562049956b2c9094e0fa539549bc148554b2427e9eab63e47851a0c126c29c9f44f9468f10637916ad2a9438a8ad23c5f1a64911f5142af433d3d1c48da8a8627b05040a16569eb3d5219e4f934a1dad5523da6b31615094608335c8449ba491a5ea35495731d372d69fcbc4fd1d175984698c9cb3c28e4685a654ec5)
(k 8 13 0x5eab42357ea91c44ad7e7492bb39168112b51c9f54893134249c62fa9e6327b6b23d5b2113a234d35686b2fc452150554d04599054557a6492f62a84069468695c4e2ad275b23149d2824089271916ad4487120495d453211a62cdc91a5f2b648c92f44ad7ac5509cc324c5548a78c2a999e51aa44c953613893f4dd2d4ac5492b5e99361408bd2564faa454d5246b264227d4725ea39735f6d662d4f9faab2b256a1b26a2156c91a6b320a8aaf5427d))))))))
(br 172
(br 92
(br 150
(k 6 12 0x14b26c2f4925a982c53321833db8c2c276e2ae97b511624d8b11e4b53058a548b19a915a8ce43e96a609524cd4b445474bebea891747e6ae926a22b0b31535285934911f9aaa257e1741)
(br 138
(k 7 11 0x57d69143b1a56d9153998c297ad9a1c944bc97cfd336c92b4bd3374d5418ee9a3a4a9a95f3a52550e5f5115f54732869515e871b04b1544a19370f122599d238e875f5a66b390af94eab98f0b2beaad1e5651cc943d5599a6b492be50e5e2c7439a943998c914755d0e3f41)
(k 8 16 0x54539316b398b6d293651b29cd543551a2ce8db696da88e9284b34dd74a884dd75395467aa48bd57e6f2f2924de731714248969576822742d6eaaace46c8b196a4ea46720a1bab649ca76a3352b65a9aa2766aa88b5aed065651d49244a11559cabb4197c344ad5526aa1a7aa0d8c878528eb4b4cd5795961506c6506ab75161285419a93350617991356054258a83696c93345c9ea67115049a8c557e22a0dd4526165549d13e559d66a2ae86d918a468ea3e9b2a0da5824341d57ba526adeba5412a43c8aa1d6ea23d2b58f4ad90aa3674abab0486933b883acd4a96c92f7492b326829da89611b3512c657aa2676e2b0a4455b046cac47397157d8667a744ea0e8fd04b8ac227cab6089d58c5e7325)))
(br 97
(br 149
(k 8 15 0xa8cfc5f14a5a9dc9b2cca0a6b0716a52b9c12f3f5194a4fd6b6708b90a82a68d9a8d1c4d9668390930443942c9b38a6c8509ab87521e8ed512d2347fa89366996727e9ed5e164fc3395f43d9ca89370739e822cc8aa6ca8eec8aa1a2ce136d21669c7e8e21abfa229ea6cabc2cd3a695739e6aab10ea689b2cd0748951244795094d4d4a8c44a4a6b256c8a0c34589164fc952d648455353392eb1222874bd822be8d28f0b0a5a0a5aa4a6c649435184a74598a0db51a1f4b32347fa8887a8c951f44a8fb1f1de161f460ace6a235115fc60cf49792a4eacc21d921d4874ea8cb529536c72829a886a745eb145597b6d27eaf8a54fea3411364358b4d4d706107616daab24a86d3457537414d5ce65caf97b6f9788d305214368f37)
(k 8 16 0x83cfc4da933316d1362450f326a2272913258aafc1464d05470c564cd66f210a7accbf2830ba5862a17113a460a7c26db30f0b19ace44d97ec91356c99274d566613f532744898226d4264c1541534326429cb149089d6ccd4ad95ba9b4ca693958d8b6588d5ff36add7e6f2508751d67869254e9254f57e24aa4a7b7324b6759859c35254f69e29b4b9bcbc13b2f92947839251932143e6e42d0f9ecb44f68e978c95568253d3d3168b28f4b28e9c94f1dd235b69851e429121a2c66ec9629a35ccb31aca9a2ca9a6ecb27264aac9b8c74dc8e69d6e6a27b471425888953d56c943c44a9e9e9713ba46171f))
(br 87
(k 7 11 0x16927291182b494622f39153412733d48c7cb49472d09ea44a39ca8f2f1374f8b0cdd9215da5956adcdc55d0e8f211219b99e4bd474392f33c9bb2e964b49ca8f1f2672526a99947a19359bc85561216793555c7c2ae433726a54ccc4ea6e4e54b86cbcf60a9a7cab39e433724b4328f332aa3a932a6cbd374f)
(k 8 14 0x525411714898211a5199eaba0ce4558c1b1899305a5aaa733d15360d479c93951d559ea9251e3f370608c7469ab5f558d33159e41c435575f10ecfa084e9ab6713dafb1c9ed5e1650d0b1494f582870a8b1cb3325569b53e8f2b19e5ea969f9379e89d35537a88a1a4895d054d64814b8542d1f63cf6c634ca32cc9ba387518e4e9ab67322b0a8260df5519ccbc5c4e2a08b32f4c550871504a110b509ff1a216752bf672bee363871504a1519374f6d32d2be26ccb446a68ba5a1ceafa2e9f4b6e250cec942b0cdd9221b2f0e729556a58bea1a96a7eb737a394109bbab26add1c5d50a1372f42d8a27cab4adb43573a33d5fc2adaa4d7467a92b0cb65721))))
(br 167
(br 87
(br 77
(k 7 9 0xc990cdc92d0c90a8650c39e43374cea6931254896a51d1b193379084ba6f530c990d1e66ab088c94a9867a39cf219b92d496861219bd4d4799a7c132a74ccf60e31bcdc56992aaa9d261929324b7b12549d2dcf2f)
(br 61
(k 7 11 0x24ae95243a68e4f93764c849ba7b091064452626f213e8a3969ab390c1418cf5992f33cee20c32e6eb319e77a89214246ace58a8d2667491f496722444898c8da093790cd49c922155509b4918484fa84b190b4c8f94142492ce4da4e50948a6643537126869aa55c7c48a3c9cace42a9)
(k 8 13 0x1112868fd05352426491f9cac6aacbc73a0f2328e97892d0d352353a26aa1a7473a994721d234789092162a6ac3077b7921339213ea5a9f9bb2c4459e61897a4c549a68730ca0a738d2229ea4a2a6837b368cf10669a1cc31924bd3d849d288a4d22272c550d6a13749ce4c914258b4c69d4456d1f51d863250e679268d50c18cb367a464e4c949aa6431b26650672908659c737af8832549fa8890a3f4739d0724282925486828da19495048fa4b3911f4dd929cc866a424a3a7321698a0a12506726d23e91a4a912733310a2fcfa28ec941c8552ab)))
(br 97
(br 144
(k 8 14 0x4f5374d431e7a9ba2499a6a9b9e4294799ba7c449d252474a9337c6ab431e7a96a6f0f24685a5e4b6c24beba29682a696f2fd2d282a6ba5122be7f2828d2829b14ab6d45b21ceab31e932b21a42cc59e8ab56d1b9b899a830d4f488a5e8dab73718a449b2a4cad3618a9a935b7b0a96ba4a8a6ad92be62d25665253d26a2f787a8cdd962a73534cc58fd1c314be4d44997fa93aace92a2219c4dc6db243ca0a6b2558891135b6a4cd51567d60ce416256cad373b8ab46d37658795452d2c4ad2ad7e1a4559f49125781216a398c95a6e7939d36c9)
(br 156
(k 7 12 0x2ce5ea3a9b1b1365fcac629a71f0938dc1457d1a43e6a26695df49aa570f4d9a62c458a82b9326a31515643c87db536155b5cac559b263c6d2fa891b2d58b111b224d82648bfa98d6ae25ed7c8697b5134e8218248c3449b1c5fd84d554e6b2510f4d9116290f9a9a643ea32d)
(k 8 16 0x13d0d360a2b254b4a68b1a8f154ae6a96d845356d4d833f132d6295553460cf617112469aa1a1650d18a50963353421d493b8962c19289ae8456dc4b4aaeb18a891d1e5a21a4a95485575154b441ef2b49e41e51b1e925554aaaea5a51d2f8a9825c50d4eae6224dd3527e97a6b254b5924dd2f17a2fd5667cac2af0b26e6657e6e9f8bd97c942fd2b8685893ab913ab7b0a49a44a59638192cd491a369293e87cf5b35122a9693e2669fc555a4952d9597158d0f10b32e6697d1c2cca14e96a60cae224d48aa4a9f1378ad1c57e4b2b6c9792851f41460c34a88d23e9732511f5866aa8cb593491115b43a4b192a2282e058223f0515f4da169ac95b21b3251a71fb4864e044d5b2b4992911625fae62a1824ea2ab9256828b797f2b17b5592b64c9a89471732b26aa8b265b41)))
(br 92
(br 150
(k 6 10 0x5253948c32693352129ce445264646e5f610a34ccb55593617aa362c449aa5e46e8e0f26093ac71366093b3388949649359cd446a92b26ca9af855c7e6a236bd272958a364aaccfa1aa341)
(br 146
(k 7 13 0x58a1eb1aab232870b2172f2be18a54ace46155759aa5e4f52fb4ba44da2a1fd0b26c1e9712aa451521ab8a76a255497d4583110c94e8c98a842ede5fa87630fe4dcaca197f556c89ea5e5fd8c5197f554ac31cd995ba552217674f52f1714193655afce960d04548a8c44b195a95d058257e2a2575f33c56a56ab6cd2457d567399e2bea9a7cab33e6b39)
(k 8 16 0xbf52c26e56e919e8fa8e97ce491a5f492d233cab46c57f06adcae7231d2346ea3411aa31abab56da47c95a9495b56ca28cbf48d3747eaa46d1f51d2f9c8a3955a0c7e7a1aa62c8c354c5b2cae93090b0ad2e9aa89b1573526b479c94726f2f26a97ba497a8f39a88cf2daafaa3232bea8d1c95c2e922872f27ea313755afc9bac68315182a8a7e556822ae6e18e73abe67a6e9f89bdecc7a3d444f95667ce45996d62d243a4a32feab4195857d4795d45399993d4ad394de3630ab6d44aed24a8d1c3655d9e9854dd3da8d8c3e89b6a97f3922aaea72a8d565f11)))
(br 149
(k 7 11 0x33c55d7c9f84f9ab515566e594d5a4c8c63863d44a8aa4d3918abaf854a8d9f4115fae96d596825856d17f5d9c9970c73fe0c294f643a9c639aacfa89655b6932f0badb68229d57a4864d06ab0b2ba59682456aa2f4718ab4db1c5e99eb3316a22ccaeb16925247f634b3b1c6aa8e5b47)
(k 8 12 0x24ccf1d29eaac4153d57d57370aac2ca9a0a925542ae865ed6354d1e7a33c69d34ad956246fa33caba0d1e731f0ad555d254546a597e47d499f85eaad5b2aacb2aaa6a93051262a556ad996952fe6f231562a59ea4891436e264a8e29d7132547a18a1a7cb78b331d4a62d1e7a5749195138ee29f2bea9ab4ad93d55d1c39d42c99bc8432e82a1a6ea48a6c7d4313665cdd9250d37282a1d454d26ea98a92956b8dcf6c621a9ea0cb5acc8da169ba381d742c15854117e9bc4474a7b519ccbc55a429192f51d8a51d494f455cdebe1fd215a5a645464c86872d)))))
(br 132
(br 149
(br 163
(k 8 14 0x18e5594f0b2da85aa5430ad2e4ab6496d6058221495295155e9555247d5bc46d7c4a9676a94aa90ab5ec2c4594655d0c5eb4f3e11d1f22cd31570715663a0cdeb8c60a9f6687121156d54b4d64f56d544c5838baa935131566c3083316ba35565a095f20cc5a88c72ae7a316925965a27c55f6c96eccbeaaa96e54438c134cc95593f812faaaa5b9fc98ab27c96b0e0e2ccc755c304ad2ccb9749475512a51d2451cb62a25a751330b0b92ccea4b5329f0a75c99261a1eb69b)
(br 151
(k 7 12 0x14b50c57eba4a95f528b5d8cb5db6ea2875d15fcbad69fdb5aa306872f4cf2cf5fb2d0457daab2965a58a928e7e586af39286585024a8d350d7a4e4c2d06ca30c9b0c561937a926ec698e6cd8eba3649cbb2791b2abaceb7e5d6b4fedb510439876b2a2a5638bd594c528250a957230c9f2a2a0942a59bcf4438a14d8cf618b99e853e2eca2fa50d7ca1a1c62b3edb49)
(k 8 15 0x5253f27f652cacf13916d469a662d26ae9fdac35421d7e6089ed558e8d559651b39ea42731659ea9763182871569b4fd7caf832d8f5fa88e9ab9391d24a97e52d449c9614a8ab354c35fd566e2df5160e7e28c5f58c8729d57a59570e9aad7c5c9436d2a227d6530ebe7f26ed313e6aacaa92c661b16932304d94690b1ebe57c4cdad71ab82a6af6b18ab3aaa142aaa1dc6545722855555d7e7a05e91cbf43acf5fa195152453e0c57eaaa8d9cab8ab51cf67f0b15150ed60d5b6acb49153551574352d5b8f8a72a307b78aaa1cc320ecfb38a32cf0b1466cd4451aa67e2eb5134ca90bad4706c39b851e5d6331c5292aa5c6cba9ab211c64bace2eab2d9d435558f0b08e28cee4460e3552e14a7538c86d458e9ba7c244a38395122ce34b8752aa9ed458e4853d9baac638c3b3b3ebf41)))
(br 158
(k 8 14 0xc12a7372a654e9b2114da1a6e0e64dc5e5a9f0b318e8327cb594a2655a41c6e5e4bcad15ac12463e96d8c56942608ab38d0a31cc34a863d0d4a30d8a2bc57c5c2adc6a9d0c558c143ac657aa63e13e9b2a64fabc6998bc7236316436f09f90aa66e26f6f2a543978deab7215a44fa8c61ad2adb1e5b472c260961143cfa44a3a9b7b28ea1b1e3654c65cdcb918e314a55cc5c4d94e4dd73599971b978a396862b063f392a6a6854d1c608a9b0c5e6e54cc8a846998a54b04bdabaabd063e584a131d6928e5b55)
(br 161
(k 7 12 0x48dc42adaac91ab472933f09f51ca3c7e9228e8fd269a1d2ab14755c7e822bb715045260a326835f1714f96d5755a64d4c2ae1a0a72af2a9b13e55ab6afaed1e43372c2609775c4a5d94b2abf0550434d0e73957472ee3a73f538d891505478fce4a3aa6505478a88927cc990cb439ca532e6e8f91f2d69fe3592546c642c8aa6e8f2f)
(br 155
(br 84
(k 6 10 0x2e217f232372fa8891d56c3390ab91a3f49064a563626e5e2ae3f412dab0a92a0c84284fe63a432d)
(br 77
(k 7 13 0x15f51d4b0c3a38abafa5432d39aaa9aa493952696525114a97f17102aea82a4a7251c5cce4c646d11284f23244fce547cb8a116650d45ce52cbc654752468e2bcab2859214b7115352d5baea1b4711650b253e505490c63c91f6d1538b95651ebf5d56c8490921629a72d)
(k 8 13 0x11ec322c5fa42ab0e62b586cb0c12854727e922b4c990855dd5551422bd8305a097145c5faae7224ce306395f1b499c75b1865797e8b17e90aaebe8d156498776196330c6597ae911665a5464afe4651cc99083cb2e5e1d34151c748b34a97f231972f15b213894151c3252a8297f2317e64c84a5cbd1b510e34fa8e27cc951ec2254bf28f1b4bc244a14f992a3c86a25d50d2a24bcbf60d744bd3e53db4576eeafaa7559c951584c151c8ba5e90a7e9227d7130d5f54d2f51e5ac529aa0ac60ff7b1aa52a45579c8a0a554b2af39246aa2bd23116c32b6a5a4c90aad5a2ad63156af15b47b0e8e2b48945cb0cb49515a55d51506e2a3c8490a5b4b4bd3ed3)))
(k 8 14 0x1214fca6ce49c97e58d39658a0a9ecf2f1465555ba88aad455221cb0aa248a543155548d2c22d8a54975a889511ec5b0846d7caed44c52a2a9aac8e7251c9b155a3b143f98e51aa65b070a3b4ca9a6a7e143551c747146a58c12868ec528ed329a28eaaa9968d55d5655542eb7156992a3aab0b0a9a477156848abe8eaab4c112839c6832468e25592214953555aaaaa68217264d04913041d37148982c512f25522556aed318221ca3254a55568214b7112f6a94a4ad0522a99cc7caba8e90856afccb28e28d5a2b5471828db695262c7e7e5a47f31d552bf4720e9f9682d6832b63f479796120e97d4497b067349)))))
(br 156
(k 7 12 0x167612b649a6ca0a9a9aaa2adcac489831f27a0fe49ab73791c144d5222455a5a8b555d8217f3526db24d44da44a8db5922be8d5445fcd497a6d731526e8393728f3d8d859cf65e6c4556a24d9a6629f44db56571126a27d6a47d11b48a4a0f5163cb4b287f13d9ba0eabd44d33164648ea610d4dd7d5134e8255e6b25)
(k 8 14 0x1354f485936c08fa5c95f27d556cc95154b427f154352b9aa9a48e7a96d84928a5a8ec534e5a5b485ad46c96d42d72c14b67a5a69b112d251d2f12fc598b4b18a83a5a60cf5724acaea0b3d4d50d26eaba5ea9c948695f2be4ac10fe2bf3751ed2abc552d748a5cad2f53457d539ba5f250a9c96bf3512f88a4a83abf3d6cd449282aecab5a9ab152e564b48fab48fa5b470b98aa4a96cadd226b2347c9acac95c95b24ac5c5513062b352569fc94878ab2e4fe63cb5934916752d2f6089f46d2f362b78b9525ab2b88a0a123692d3812d2b909bafa6ad9107295816c9925cd464a12558a0a912e62a27d2b3265b41))))))))))
(br 131
(br 149
(br 81
(br 148
(k 7 14 0xd961c5ed8c50d8e4f9530921e216128aa2d3f0bd2a6124eccb2f4aab64e3610ab48cb8abaa4a6b3b638cb4f8991b2b94593b54d44618aba991a265991ed3f1128a11ac313abb2ae2a4ed4550e12276664ec46d7e7e812b21de125e88d26ccb2f4b93151623552a115231d8a314a5556a2316c62fe8a32cd92f4a99ca662344296ac52a67f41)
(br 132
(k 8 13 0xa1c742fec630b5117e5cb167eada874105ec368221b414753e1971d0a1c1a874155d7c2ad458e8ab2b78f21b5fa0b3c50e3ead97a678cb44d3e2daaac9c65c74a0a72a5aa2468ff1155d4c9ca8a07dc3aaf513f85caa7392a65c98f41122a0ac2a89434562855932bf1f51a283b710f831567f272995498f61d5f67cd71565e976c328a87a1c8c4da8633d7665a46559231ec40d849d23ead8f75318b54e4ea191aab4a8a997255c9c5590f435e8a198b1f2be54e4f5b17a55b3c91a9d1614a812e4ab54cec2b45e92f1627dae2f50e27676544a2b1486a6c86aa7436195117aa90c9428b95097b43558812a4bd27d7747)
(br 156
(k 6 12 0x9186cc4486b2cbd61d8c2a6ab5c862943a0a9a9ae0ca0d7c88d4d8759156223836189d2ad9e32c88aaea7275145c826d86468a5314b9a0b1d538889d2e4ab968b92a64b3b)
(k 8 12 0x4549aa3a276772d0851dd3b8a92351d3b5165b5102652b3b4d62a8e8a12c65b59145494409522e67f1d2764758e1f4a54e8812a57214ea1a068b2da89154949fc744ecb6b2d90d749d595165a132812c63a4d53b09b61cb44b50258c75d2187532a2c72e45cc94619732d22a9fa5b1d64d2413a63d64b94765a4fc4ed8e4ed7247eb21ce8b2d475d24ec93a76a55646797a128e653d144d95254c9d93a7f25145968b99fc75b3410c7748815c9324eca5a83331864fcfdb213f511e50f226b1ccc5c9573f5a8511b3591f455986bf2a2574a79391b3f13f3313361a770f4e9472aaafd24276bf3f1722758e42d6d57d51a9cee2a13e3644f20d16b914a5c932c7106ab1024a93e63a765b11))))
(br 85
(br 88
(k 6 11 0x4cc7f2768f9424ee5a8eba496d041514b52ac335eb24fd2d8e8c354d2d1873f9d88b116c34cca896b5393c445c9274ee4a9686bd64a9c9ca9cee2339)
(br 67
(k 7 13 0xe913f59116bf0e921693a4448a852a2550249d7a4d44bdecbb142734f9673a46d21274d146ba4516c3186234bb2748faa4da5a89524e85af481192a948a0c4feb24b6a24552d32692a09154b67228e96a765b2f4298493989b61a148ba76a0a86124fd1b4e4ab8fe5ad7c84aa35550653431524a95174865d54a5a59091531d1533b96848a2c9f2a67323)
(br 74
(k 7 13 0x4544ce5b414e41372d9da3ae909d4548aa24e90458e2c717e4e4dce5224c93b1332750c441ce8691871234295125509b4493261274a96386197e4ea24a9284da50c9dc9c8d26ca9ab861c44cb214a12a61c67b43045d653d27d86a18c1d654ba98a14451d41c9c9b2a52309)
(k 8 14 0x26c5090b512834308b8aa72968c12a5724e52d6b95150e135928299a7e9c8b98a95151d418493526e5247d2396d1422d09aba8a8d9432a67e26ca996c742349b639434d50b4597a4752d54cec246124d9ae4248e943a2e2c99b5ca992da1a669b74d2c60a12244a15e8a1c25161af114a46bce4a1c253e224a12669b54861a66a1b0450e12bd0892449b60a129f1334daa4d6444304a99fc752d2a62a4bda1c25d33d14a20d3648d438490d368af8de7320c84c346093a96a13174097a2642f62a96ae4919862f44ca1687094590908537916d74eca0c9c41a8699a6d52bf))))
(br 77
(br 137
(k 7 11 0x849dc8ea824b5b24cd27888a584a543147d5f9091725d9b4748d63e942d90d70f245868b0bb09d64e4439d3b94a3b7b2525d2259e1f57ea91459692da093726f274ce2245c2852341849572af0926b154ce529f)
(k 8 15 0x13925273a2e9f05cc55273688b9948ab9e8a2229f4898c7391d49c8ea4f63678b558d0e831ce2929690f429ce6320d0e49c938e76b1729398d3e2d74549d3b67d0c49d9e49d3f3313e3991d58d064546bce44f99f27a9a66cb02eca7b1a871d73873d0c834388bd2c9e92a2b4c75328a93d0d3367c6ca28b9418aaceea636686254a298c831b3439685f949506bf53095a9a0e4e2fc4ed656d515272e6670b16a5c97e43887409276d46b21cee3a419d72445626d10d50d721e54a1e53d509394551b58b645d99e58d4335c3c205d258a45162b4a50ad2d43b87c2b4b53b8cebe57d064bba409f4e25b6725d4daf8a567cf58e2b48aa1ad925a8ea1ae9176419231121e5289156c252a0d5195353c939444bb3d24e9ca5a2048e198de41ba487a1c87a6e5295a5aa553ec3))
(br 101
(k 7 13 0x4ed6493a773909daca92a12b2a4a729913e3f90b57d1a27a9f939675550d4952d476a2d913250ca44a50e5653d6189f21e4e22c94a7e26c114e30ca9c9d134fb24a9a2621e46678a0a7d5318ea9cee4e25c8726443a2452a7c868a52ecae39a8491a9d8a30c62c8c49eaa5098b3b1275294e2855a9fa8c2492a3aac8d954c4cab3372b24ca762207f92a3ad913ec9a493f4cca2c951d28b2da093b51672b1)
(br 97
(br 79
(k 8 14 0x14d19e93d443ba3494d0c3a98e4ec2c9fa729692d18e860c63ac55458591d4445aa8b4125b4d938a12b448a951a214912d58ae92124b5d24b511b391123a91286b22f4aca4f2d455094746245474cb51d4270632a546a8d5b093a43e52244b517645d9cca2450fc1a1cd59454def65054530691cdd76284509ac48b5c87a0d165052999c4c8ea1292a52968c50ec298ee672be9ba1f593554319f2d258913046299cd550c60cb4ca4749cc952928f2dc1cf4524ee3057a324c19692d525414a54335)
(k 8 15 0xe93649391aa118a9391aa52c44aa748490a489593a4f23a42f8ef094a8ada352742e260f27712d9ba369527ea8a8a9ca5aa55894144495173130a4c449ace676a6ac53a425414449da2294b146b9434d4be4d5273b9c43665a11e2b0b1091acd71debe496766783ec4e528d508a4ab3155045064e38850cec7546c24929358ace43a4a146a862866b2956a2c748469dc81216bd047858e244d1a8b21646a554249d0b17f0d28a488f289a2c48a554a2450f13d46b1cbd212955683aa9a94c4c47cad45afc954ea0c2456221e425228b2555a4349521e48a2d422e4a12229523e8890a50c353a8708788a128ea1a639161d29125ab10670e75984a5aa12d58a474acc345893a22c9550c545cab2366a2a0959304c9a4cb4a69495ecce162942f8ee4aac51a0c9a4a8249672b127494a866a97))
(br 93
(br 79
(k 6 9 0x5151d0afd2e46a1c243b8a5a293f4b63a4f612730a5a29434552d8e85e92a2f5d32350e128719e858aad649bd8d0b39a8699c9c96a6a8e99d1727f888a293b2da08a2c8e122865313)
(k 8 14 0x6714a5e97c50cc7170e92bc2ce7246a1b3c163631ccc61cc475522f55a5898e467385715a5298e164251d23b6349c2e481c1a4713679fcb1a2e44d2724e63859ce50c8ed8d1331e276beb5c9d9e83031d8c14a634aa7b3b9191150616a703f9d99e73a2e0a72fd2a2958f3b39c73a2f63398a50b99da8b0f14a6bce44687f54c264623b632c62759f2741858ab2b919f27998bd21e84c8c6a93a2c5165e9533b0a984c5c5492a4eb3e267b0e752e8a39cfe52ce74884aced0b27685a2f633994513b2d28b3912aa5c26462349125484a52a527696a2242a76262d493dac4e94f3b42c9c8b64e45ba484d16e5a15b1d7390d2b4a52750a5e98c10a8d84c8c45893b252a73a1888c3452c5c93a5493af50687))
(k 5 9 0x21c4cae444d7e9731c365726397a50d139f841ae65a17ac193a7c4ec41c9e22a7)))))))
(br 154
(br 148
(k 8 16 0x27eb513ac913e991366b925029925749d2d55aa90bd5ca2a9684fae56a2aca32bb1326cd75492d2d44b626a940dc4226b9409320c2b92662a204992e53a13e63ae4e95a93b44c604b9899465fab32d17e8991338d74ac9465fce55361055a7e4613ebb2ad7249c2ad533b4d89ca665ecec919974f49c8b97a4fd155e4ec6393f4528a15e8f24c974349f43d9c4ec1449f033d15a5e93f59618a916a57af493a5a2ab43999672ed7143e8a9f89b04186e92b2c90a39dae58e44c1f53a38b24e90af89b053e4ed2346c4f95e73a771354d44aca8a5455949e1a1872d2d4939271fe26c15e889cb4136b9969e4919271370f516264145ec4e66c109b2ee2644cd244ce9a2ad53e0569e5c7591370527e93cf4a31361a47d0e73224f0611abb27cc93d84f98a5acb5455ec4d52a1)
(br 156
(br 96
(k 7 12 0x156a927c2ed527d1565da445493e2f4559c6a99d8cba788da469daeccb38e8aaf0a94693e71896aa49f55ae44f8af55c9c2a52631ca955945564999c73b8b93e9b2b2828a1a1d058696154ca9d3c48c9c86a2b4525b595e9234cd3ec3)
(k 8 16 0x1c617a91b0cec586776d0bdb0d3c4a93f1d1aea7a3a9904ed62a0aed236b82eec271ced4f579238eaa46189d146474e2a9b088eaad2324e8eaec8dadea9b2c4a93ec324e4d97654d334ed9647646254c727d878111d48d464752a30e0b612765789527d87714889193b475278d9c6a9048ced3625c91618918ea4e9524e9f588489531d5654f49e821629d24448b1c4cd22585629f25a4ee3aa9a8b249da3aa293b286a9c754549d365142d52a6397b1b2328698e5eccc2d522a08bd58d0d8623b615142c49161ae71b28a5163631d459dd0c8d8b18aa4f335d848c74d72a6a2a8cab0914a93ec391ba45e90e589360a9a19473b13f335d89f152ab12d4f89f54a8e462b2871414fa8cb17189b5643ba8ca1c343ca2a28c4662ab148af496a7d86b9))
(br 160
(k 8 15 0x1132fca32c4b515935d535d0519542b6b29d2452a14655274914f8a32fd8e17f272bd7a2b315ae9522449d254c72a6a230c55162508aa9f24e6b95ebd31cac98e2c4814fa74918c7a7aa65ac917a5892a5084ce1a82d155d54499a2627cb935e472d5485494345435195aba45c92524b3f4cc324b989a66476871511d566c22ae8b2d4f9458691b44c91c9c469c64591d55ae42ae8a99abc27d472ae5a9b548439232710e48c4c48abd7ac1)
(br 164
(k 7 13 0x1271ae569aa4cae25082755a9527d63150c3878af8a8d8b23751bd8eda48a89f8ee064ec11274e9824a98e49d1d54d44a1a964754b6b8c1ac95b52e4e56ca8ccd4ba7cb48aa5a2e4992a44cad52dc09154b6c22d44fc5452e3aaca9f2d58c6435ee6b48a3d0d86183435d945456661865db05519385c8b9519572330e5ae9)
(br 116
(k 8 14 0x2d42b4b515a4ed6b718a991aea4427e2a96ac48aa8a23aa916a8a9154368a91b894523a246ca8b93f152d4d8b432d58889a4ea2c54d0cb54224545171a2c34a3aa6a29139fa4f1d1728e947a2cb5836916abaaba2d50d9991353e7e5b51328eabaa71d10babd3e2a0d78dc344fc5454c768a44c6b8b52a7525ccec64afe6b972457534f2aaa793b17655c8eaf1d08eaa5764f8a16bd165b61142ae8b115345a7e57a462a2c44f98e912a68a152b1152a19693347444d3f152672d60d6424d8e4f9820c4a1548499cf1315e175423eab29531e2a49c4cae34553d598686ba8ea924661b1c91a7e5b51)
(k 8 13 0x2768eae49945451932b509f0f769576266ba3aa925a53d475752d4e8a7cb4b55c8d5274b5296a7cb55d548b54544dcb49d4ce042e49996856d75524e92d15aa92656a2645ccb44b572b504fdd49996abaa9b89c44e8a30e27d08728d3e5ec549d18eb55c88118469454aea74408e2b54c99127c89d3c96ad42d6268e851aed0f44cd7474c36929f5d54d8426451a26c8ac2b98a8af2ba8aa656a0dabab14952d2b5146579722be275d54a4457a264fd1b6ba3a4ccb0cfc5867e99da56a53c6b9379da9f9504cad52a4f96154c743c93ab913a1c67728d5359968b0d3d5915e9527e2ab1))))))
(br 159
(br 84
(k 8 12 0x8729c4769e475299c96a931294392749482ca55647526a327696a524ee2e92ccc53caf4f94f4ec9dc9d562bca549b8c73a2e15f17a1a6645d3b499c62bd272be73a2f7323a14d73319075311da9abf4327693276a7ccd571b0a749946304b1544fa4f4a8ced22146872464e464a8a831d4b57225ad952c2c535054757638c84a4e2e1b2294b9a0cb51d8591d13ea8c96a608957a4c8b0235ec8d9754f2d50e2d526bb28e7713)
(br 99
(k 8 12 0xcb1961cd635dc5c8d89327d975326650d2753e36ab306b5983adaa64655199855ba453706a9cf446a5636123713055127a54d47292e2a8d3686c317638d1b2ed2647451d7c1bd5f519415696b191164454727129c391949ee6566bf51618c157c3250961c648e882a72c347633511472755cec4f45192b3b223274895152456d47411125e93e4eb64c112b116189923a88a5ad95282ee96792fc3994ea1a8d730b)
(br 79
(k 8 12 0x8324e73a8ea324f5312da68a12beb5aa6c9142af94848dc55127ac18ed0c8488ba4ac59c8a3948a1a971d56632e31496095f28a6f2acad8abc1a0c4e8835cd8cac8faa32b3539386194b5917255c75275165b0b0d5af88b32ea619617abb32ebf1928b179b86096b378e8cdaed5b52ccb30c2c2c1a09618cc2cb4aae5aa16514b562c5e5a2a741544546be8bc664b1313d38ed6283375ac5cb9ca2c5d475d951465962b2a7c648d253435585359b3792e4192d55b0c51956b92961733)
(br 94
(k 8 13 0x388a34091148b0c8da66e70a7c96722ecd72565a4e4915aa2ab12b2be913ae838a1495c2a0a36539928715ad04a08e355d694cca39693b1271b38e724a68ac529e5ca8a46e7646513294b9998b0a83131733b5165b0b129197418d941718284a54590e38d5e4a546c39d88aa0a96d04a297349858a0c6d4b252a2ae665ab67192951ced0b21294a735355c9c94929509224e58158929253816093942d4d15f5ad86a9ca6e24dd3916b619cea9ca6c343)
(k 8 14 0x4148716a9532c53586a3aec2d52aab24c5a95629ab5284a2aad865288b2aca35c96956460d2428d76aad464f0b09354cb555851c9e1639ca9a4c8caad974b08c992956195349864a5460d2d56e329a94922508ab252812168b60939b091d556a343094a05464a94758c932adaea7a8b332c2296cb0d7498a5438ad47aec2d696ab409131965cac258db4899c71917671a27430a15db145dc2d160c1568d722d62cb18aaf226584b1b685aac6328598abb3b8b157d0b16a5dd0c84a3a57c649cb152b17)))))
(br 139
(br 156
(k 8 12 0x4ed2d1723252258982af27616a93163534cd8a2c462a32af2951a52d3b19ea3d4c9dccd36cb09b4666613b62552afd4cb6ccc24e763055e2c57b438d846afcaad2cd4afa92b5c94a4b451624688d2c686234b154cee46ab0a95295656850d3655d657254ca4d0e3a10ec12c68a2a4d7b0e4ba6c54aae76e3111a3aae083b19c7478d8b1b5c35d5262d164620ca29af2328a57d6d419265164763a5862d1446aca58b5e6611d549925c8b938d841271bb38d92e523459c691045abe8a8eb04459c6b1a193323a92aa438a2253522584e358c64baa2a8ea236d0e22e52288982c50c9364b9b089556505488bd60969234b958d0e76bb)
(br 150
(k 8 12 0xb513e9b11f1f57258b8c4c962cb19223d7258c5cced1d56562bb13d5c9021734b536c25353d5884aabad9ac91d14b451b264ae6930b296ab8ab91a3628b29425c6366160b5496e28112a9296b6112a5aac632a91025885aa7cbb35d3b5662227c9326ccb28abb8494528a8728b3d564bf949d2c514991a962af4d13e64ae2aacf4b1ae34b898a6a6ea5c4c89a94858b171ae6b2159b0d2dae51cb0d2e3a48c5eb04a5dc4a118250ca44997665b668b5f)
(k 8 12 0x5345dd245da962ed7f4518250a8e26cab2ece3a1ca444536559135d9c62a6a5a6d97371365da6e4dd4b658aed4c9bd6d4371cf44f51d549612c2918c85dd158a2aca2a6e8eaee873b27a18b11466762db491622c67b19445ae13b19ac9494368a5345cd64d71426097f4594ccc5ca76928e31c73b26692c2d1a2f6b6cecb68e985ccd36af8a4a52e3058d266e94aee871513ba589dd554d4a871244a13067a0ab4de3b5523a84cf5d251455d0c1b287b09456094535d433d3a6531b)))
(br 164
(br 94
(k 8 15 0x529ae5cc8ce31395b55f5593325292ced762e5c6a91ae2e58652d33a0a2243c92ce5154b56319088d7eb61ecc3444a12caaa95665d0461a7ac12c6465d4acb8ea628323a5818d195dab665b0ccf2b6a599753182ab998b12b4c91453055a6ba72c308764b8c3055a64a72ab1826ba7264b2c4a5864a545b38953198e30d16bb9dc9c4947913f630f25bcc7b1a8a60b0ca50f2b9999254446498315938d749d4596c2c2c64e2c68a9d896d049f2c5561572d4a49d8b1306b64e5572716319618af30ca522ab97184aa9651c25154b52928258c6458896a84b1a6a5233cc3a09299dc9d7628b2d4ce1743)
(br 84
(k 8 17 0x1412ace71726bd1c49d334e63249d339493916a9cd0c9ca8aa324e3a4cc60ce64b3b296324a51ed7e475d2829624a493ccc60ce48ecb509c19190c70bc3ca2a3b2d4cca2c276e25a94d149ec74ada873b738a547420d4b2717ea5c244990ed73f88eba43a53e63d2c60cf492a32b1a785da4c9f17664a1c5f98e589f474a72848bb4ee52a5094a04615054ab95189528cbf2774b10a2c4c157943272a25794a5cccc475164f4e94f98f2d125a896260ce557230bb33e4655a7624b3b4d843a7ac184894aec4e50ec15794a24a7928a9294a8728d72e309b2e6322769b2e4a592827d926c9831d1b260ae65a07d64c94a894560c7427d9260cb64f0b)
(br 99
(k 8 15 0x22a30e5ac913a4a51d52b6461ba49294596ae457e46a18bb4654326e770916aa288b8a937848a32fd4b96dc46497217f2384852cbf92cccb55145cc54a7a8b2d2469dc250361079274ad265b2748952971d13a7d6490b4ecbf3a54b5c8e92728ab2485a76b93084aa964e932d90d72a92d8e8fac925a5fa96b940d4449d4a2d5d2272a54c84ed7685ad50904edd54a5ace451c55731117235d3b2e66617315125b1b64b5938b6c8c2b4bb93abf3b0893655a529734384891a97271c74396d042ae468584dcecab7489dba479ac82255656b0c4ed8685ae5099e93b2167d2e696c1)
(k 7 11 0x5fcdd0f5142545dafe6ea2c9c93c2ca2a72e324ea0a6e9cd2c5f97293909143275157651a16296c1719294dc9494d4a542a8983274e5874304f18263bd947b389b546a628d3e157834a485d9461d4c50d364e16d6053a81445411325cd45ae13b81217711d361216a1296c10c3304fa499ab51a786cd956b54e8b33))))
(br 99
(br 169
(k 8 13 0x17b1375f18333ee6306b7272b68ea5351092ded3656c55a6e9b93855c96a3331158f88b2ae3a1e4b0a82a8a8e53432222229b27b6b3dab62b29ecdd1f50d16a5884a529b1054db0c9ca4c4a539bdada28c959391da89ee76e311d4152a9ea9622d8642449509ad9ec84a4e8b23a2992741d2d4628d274cc88ce5572309d2949593aa22553da1829a66a1986d919f3b10f9d9525296a934d93b455292771d12654c154b2128294374cf424e3a24d3d84a55571b133ac951565154f533888aac745fc950546d331225cc56830b24e8e929475b24dd3b4cd152768e9af398893b1e49b8932ae76952768dcf612cb)
(br 174
(br 157
(k 8 13 0x156bf2aaa1a82a2a8c4e52a50d519ec6ca89821574359ca8d5682504c19ec9c62af612651b0c61aae871f28a47e822ad1b48e73050a33a502186e9a893d50d2346e8260cb45b55f4695f0e9aaa9eb0d465a8f93927367186b19c75593c44222e928709aaa8aac9674dd552b70b57c5f94743a095532d1b1732da8c544456120551619aa57d51a081accb46937111766ba054114632d7eac9d3513d881305411ae74d4592414a0a8dc729)
(k 8 12 0x13756d4352c2e5455dccc94891a6c6ca5a868dd7c2ee6628294a9b6b57e36ab24ead9114a4b6a6c3c9114e8ab26d832713d5070656cabbbc64a0ab24464e9491996d466627b2912a9ea0b415363656496ba53d12dc1abea3146ac9d34da1b0c35d76659864669628aa535c55b0e0a4b47b24c93a8aab32d7e22291222d71264f9c649d965597f0923282a7ac34a9334e52d222a094a2748b48c9c56d579c8c1d6e8222e87092829ca0a9eb0c4f4bbad8c53d93d45a96b92134551c8c5dd63566660a396d8c99d6586544555b2649834193a8b0b))
(br 179
(k 8 16 0x49d5b52d43041ca5415dccc4b51ba1d7c20b4527b4d8d860d64b5c4453d45bbad7292b741999775ad5f0a56caae96c74cd92db5ab7412525065b4da1b0c12da0a5288b0e664a51d5363625ac346e86ab12d4cd43a894b50d334f632297334f62250c618b1b64c923547270b9aca8a93cce830b0f64982de1c8ca5d736199b286675585dc2c4d94aab13652919b9b069338c4aa4e85939516dac308b618b614a931270b32d7e24cc34b8c3b99331d2c350d578f156629414461652edba71f8c3414a314649afc499877316d465274b28651986abbb849b8c22d5a5296ac30b97191949d0b25ac3ae74361a8c51b2c8c95293a86ab37849b8d7306b0d6332ad7649927ad92d42527d194171ae6c30ab8e9395170e8dd0ebe2969b0dea314337943c3943b992d4e6be55b0c9e92613c8c97c8f51a66a1aed9f3b)
(k 7 13 0x46d4b2164f9775588599e55d464e5c8859374d1d22e54751618a333cab1567492a51b0e9f3314d17261d46462acb912ac399a97370bf91a3699933a5d0491a663060a4cd7e212a0c8d4650697452522951d1c6c248d0b1d34d488bf52d82186b2aae93216d9a88c32e68343))))
(br 94
(br 169
(k 8 14 0x1292db4112284ce450613452529292527284c8d464cd414e5c648c6ba9e9dc6d56a92b64ddc6559969da4a212a2ce64632cab8dd7c2b73348cf6459398d87b18c67ab68b2be76276c3272af29dc644c5cd5b9db0c9ca832351860ca460d043e97eacce5965045f94729147091225491b19a6e5ace55727133456830b28a49e722731b49e824e61a0c64e64ec313956e46a324628e4eab849414e62a38c4558671a2c35d873b2ac5695e498e955c6e5343)
(br 174
(br 136
(k 6 9 0x43d2d4e4a5a468ca835f0cb14a50b0e761ec50b0d417189cdd5155c89db0cb39174127d57271c64cd15479570b)
(br 96
(k 6 10 0x11325a5161250626a942c9c91f48e1296a2b4321227caaac62aca133a5ac3949294eeb25b44dd3f7f3245ad8d55a09231873b0a982d067327)
(k 8 14 0x4249d8c5a3a9aa2ca4316537110996a2a2a4c594d841ecc39486194a515732922b5914a6b92d4657339b8939b09c4a6ab2277712776184961236a197158677092e2b0c1672910a2b149dc9ca98491b48c58612c516a2d703271ae5caa652a10aa236bb38d521c75b272bb32d8a32cbb38a1628fa92ca91997932877d109489d4e31435ad63938bb38ebf3b3192349cb298b194149cca451aae6ccb46c973152da4e6324ee4e51e8685edc57d524e6324552d4e6868589ec25193a64f8f458acc656d050ab5872725b0b24e85abf8f14224f0915b19488e938a2cee0cc5ca2c7538c91a322e64e49e2a911154164e94a5aa12528a8b9969c53e4b505161a1c5499a4e9cc644ce26718cb5b55f9dca6cf41)))
(k 7 11 0x183334542e4c1a1ce4a094b9cb5c2af23a0a962acbb272c3a1c2442515a0a6e9c8a9316660c32e55739a1d3ca68a13066e3034d556863067327296272c3a1d6493ac2ac851dc53784a721531b11b54c24b93068345)))
(br 153
(k 8 13 0xbb286e92fca1a8c5449d51a04649d2318e9535554e6f6b3951a9a543060a324b951a7c58cb4ba69a5a54d55652183539c9550a3619dc8c9d26ca5455a16a912252952a59194a87d50ca951a7ea32728e32c51c8ca6b0ca88c6abbd8c33b8c3282ab16d6195747b384db0c9324eaba995b2ac952829cd2d3ed715e27d86204295764d9dca974874d355515e5a98a3a587514a85d95723151275765454355905ad936c31870b51a974f2e260ac2123b89dc74846c8d465fb66a29c95115ec12e68345)
(br 161
(k 8 13 0x5c428ee3411726195122d7f4d1711825ad8541aa8a9304b9146d9a8c74c7aa62ecab28e1287d3c6094b28cbfb8861ba4d9b08e917ed9a8d1414381a694d8c83a5874db4853542c3ac8a11d2af19e4d9462049561b66a3271c65d8b1a8d8628ce314260b0e4e15e2fd596cb0e2b290a2c8d7646d5639d73594a2c14a08d9a8a54bf61cdc679475d95322d5647dc62449d26cab28c49a3e6ca54579268fa2c4e922608913055e49a7d8739)
(k 7 14 0x17f090a384b8cab8a91dc9f3a5462ae51a7d53a58aba968b5fa52496368ad041874754d4db396353e0a33cc32ac8ea4d2a186af8c327e8f6329ea3d6c12b5928e4ea3d4dc628ebb2ac27e8ea9b8c57cd7a3b2e9739152a88c1a597e9285f95f54d4d74d4452db3599394d282e9414e31974b9cd14aa92a5457e0c332ec6aad464e414bfa2860d454112661956e928249cc3a8a563632e9737))))))))))
(br 133
(br 84
(br 132
(br 149
(k 8 16 0xc4b5ac24fe8628e5f831423497a4b0c6899767f17b4f17a4ec55af52d27f49c186344d612a33d18349188634fd574ecbd2c32d2d69fd249655d49a79545087713d3bd5c3bd244093fb0cb45c50218e6ba1e8248c7cab551224592d2853e28d8e06938a92508ee9f1223ea65c6c51469086b26c3da9cac9a4acc7e761a51fa48aca1d13102a34865a4b55711f51cec9dd3c51cfc40d24eed50fa304b7439224847117691545aa30450aec71a8abf14ebd4083e8dd971224d98c5f906bb10f3f558aed252d55cc29d2a4d14559fd3a850e24b51d90922216a22fc438fab77183c9ecbb28c9b63890a832d2aa9fc7c5da14a1559414b53a9518a3ea8627ea1cb49ea3b3b214e2143ba9f4a4ba4a190e50d468ea938140897a86bf53c7716e852f6a20ee8757cab18f3b2f455a168217a63a0442aae4225c9f2ecc72f522a5)
(br 158
(k 8 14 0x95314539a71f1831d4b4a199245daea38c518ac15463a3063e3065b4513e50e3a1ce4ca7e5b6128a4eea622452d3e429f84856ed709590a7ea72b8a729ebb47c6c5b93e53c9f908bf314a2b069227c912967ee310e5291f1dd224f8a521c912a2d7498e354c97a4c9d9ce96b6a4b4e7a2d0d360bab293f435d8871329b23e9151b1c4193e142950892ec8b90aa250a15ae214bb2f4c748890a3abf528c92fcc74daac54445a2850a829f6294ab9)
(br 137
(k 6 8 0x12d1829d96197d14516ba17341a9af4aba76a089f96895294d5a684fcb45dcec479c741a2c844588b5b848a2c48a4d3e484915d88f38cb9355473f)
(k 8 16 0x53ca0a7f2114f9fc8c5298a4eaa72713a5ccbc90a9229f1b564b88912b6eb450b956d251d0a4c3cad24512b2856c869f4d9d94923a3891d48dc4c128aa6c867e4fc6397221ee28129643b0435d132112a42a865a2349328e5e2b4baa8b7b1ae8915aa2a9b4f122498912b54655b1cb397b5948948eba28ce9a9af4ce8a5c297f55d4daacfc71906aa95556a3a555af49a0c7c596b229f21a691d5369229b6110263972910d7a4d465e254c512a62b1c316babd25e2ad0a31cbb4a98b49a096113f2110a81968a3156245471f0a3b3a3eada9c5c922e318b4f9fc64a99612b4bfa4a824867e4842ad7e53c76762e65e29b410ab28f264fea245c8ca4cecaeb1626edf2f0b9b0cb63254c8d16e5fa2c5b8874594f508919daac2433fa2aa6a38f95731d4950490cfc8fa373b1924fcb5c743))))
(br 160
(br 92
(k 6 12 0x31a368b727caaa893ad9142c146c999830d266a891617eab22e7e8d925315831d2562ae3e2b3499292504d4fb15832d27f19)
(br 82
(k 7 11 0x5151b28b33237054941668b1d12b46e4a31e3a4ac55c7e5ad90d36ba3ab7a8a17e4ada650d5d62d4c95aba46d1502126d322c26eaf514fe1a256a31ae930cea8a5a9b63838b5c9523c5ea0c33aa296a7ebf26d56514a1cec5bd3e3721)
(br 77
(k 7 10 0x15146d332572d0b127c63aae4a9e8c7274ab95c9c90ac2a994f54d354793a71a1b1328a4794f8d9c6558ab23699c64649573d2a260a5a8dd0d8e49d33a49274b6573b29e23d0d126c746ebe23d1bb890d49d2d46d0e53c8f46c2d526c79d896afc86953a1b1c42b05571d)
(k 8 15 0x56b8c5dc346ccb4b08c186cfc9591e2b5c64ad5663a0a31ce92b2a2b0451b664a3665b2711e24e1a2fd5663860c348f31c5faae7e2acc793842b065a8dc744953590a3215663a3721237194b50d0ab9da9e939218d90d99a5a5526a92a3286a5a69c090d12b64cb422c5ba4cc2434bb44e962159321a28a7dc48da5a872a293a6696d7c2dc89458c749cec42a4e34d5199a3647e5aab8e886d7c5a52754e429692199aac2ad4590a5b3bacb5c31e5613ebd0934fa56c52ee2627c2c636bb05f5e97663aac69aa29318a8b6b8c78e88da66d7476324853324c8b27e99c4c5a64b27093af95629d4f9dc75920a393c9463c75b291))))
(br 140
(br 92
(k 6 11 0x14f9aa4ab72acba96a154b5355259692524a6acb6c27109296a551e6668d8a6dc5619f89f0b52ad7687cec6aac31d96a04a4a7e2672b5264a1c455a056b511699a96a91)
(br 142
(k 7 10 0x4d4d9544162b8cd5b2246d22dc63cac24d56af9330da8ccc2d3354f52226a811f463a46e22ad622d4953545aa447da8cfc2acd54d8ab18e558fa4da06e226c8f16a4aaad6231ea22aca8b1c63a249aa7ec32d)
(k 8 16 0x1e53b53d611c44866a8121e8da5b5129229f219a935ae97f1dc61969254b6a253d519e95f5753b53c53ee2ae9c453e42aed8447ac4428f246d472a5514b2fd95b082e96b3b1a649d3e42589a496aa22748d5d92d494855582acc669ced167d06715686b4d5122e4216246aeca7a3eab22e361a48399a4434c8314e48a4e4213a9327aab998b15456196d64264ab9990629c914988f46c30951b4a7b334b6c613b3314e4ce572dac9574d50d4ac9290da8c850f46e9e29e5ab54ab1125a976c38f2a8a4c6aa8c64922e31264091e4ec3c40889176b590a2e2ed65174b59a8c0d0c6aa8e572d0b524ce3908e35945d2d66b1b135b28ba4496a52535a788f274ab5fcce769b10a26b61479c635c9b6a834ec28f274d59984db5420c9f3e936e31764fa3c95a6a9d968b0a3c9d3544793a27dc67d161478a371a467f13)))
(br 144
(br 82
(k 8 15 0x10d50d251271f08334d6a24da12c51291cf492a8616e92c34d546e5e2ae5646cab9ed3c8f89595d645f93653ce917f3d2a6acc7e1e2fc9b1471fa383baa74b45c6111f48cf5ae204911a6459562ad37b31564d98443a9e4d9ee57450bf26e1a17abf14699a6e4a0d3a39af454fe3e31c6b8d7a3aae7a54559149a9a04d531c41936ab95c9c4349fa5a815d8699ae8f2053e354a6a06571323e89a5646d592c48151c91062d35455663ea4a7b0f4ad121a75323c5d96ed51ae95976ab1371ba7843aad132fc7721e8f1332ed4743e7a89a569b5aceca4887126ab8693f2c33b8994323c53e771b286c71365faae7a0c24ad7c96a1c63cec4b57e4daae571d)
(br 77
(k 8 14 0x2a69989149974894344fa5686d649e92da990627c8943527450ce3c933a8a374f0bb324acef64a324c512655993919ea921575328e5612655cf54918e55cad6a156c39828dc9454daa8d9c655cf52ba78914ad133b2b6a7a5653c55cacc613e812ad063246ab0e7916aa7a1b5122d465a57d2ac55d5d3b21b51306662adc72729250cd710e5892655ad455a2462a3646d1e55d3c639569f9e9338690d18a8110e4fb1cc09ceab95c7453d0d6488b91743a3d0d5d92b5f88718264a3d0d38d3f13)
(br 72
(k 7 12 0x9727c9d90a50a3eab236bb11b2ac975ea3e8329e9a987339a6a8a4c2ea1a4493e8b0c9558bd325461073d096a7cad1f698958beab3392b4f6a247d3d16bbeabf2b9f8c9314bb2b51727056cfc8b5d92e0ab3f34c8b5188b204e3102934fc4c4189da3e9e0c99dcf50d5389f898e74ee571d)
(br 107
(k 8 14 0x21ca723c21d7a97292479029f07d1a5175e90e5894e508b14aaec5b8814f8b75da0c44a9e4951fb4897224c2254a123c4a9128325a9f23e97a9867112d35464e0ab81083c18a18da9f4510b1d9eaac969352a833e1d2d5468a2dd87545d248caf92e91b0e7927a44a464fcb486d46ae23c8125ea2c35a620444b1d0d53a4c4f463a99a6898931928f09795a041f656ab063a9c6cba49d2b868b72ac934492728a9ab24b73153e8b)
(k 7 12 0x22ca8916a324622ca387d1c718a32ae8e8310d53aec53a7c7190656546ad21a4095643dc62ad0643d5f51cac9e97e204ee2dca32ed5a2ec91a8e562f4b5314bb4fc4c3551b14624d074329cbf9e8a750e1a1a651a3c4f94681898a343430a04c72ae571d0c78790f419764f8e320ca39594910a4ac342acaa428c76292b2b8e9252149525610ac54fb8c4fa3c2a89f9a89f9289f62a06267d)))))
(br 108
(k 8 12 0x1454d48baa69ac94b89631d28b611059a82754258c9c9acce4a31c48dc4b18e92b23f712c4a196d64b1a4a96893c3449e1b3524e276672527f1d23a96dc44ce4a96d8502173254b54228a9d89d93c945591f1d58d24177134ac4e8c7a2a92a6c9c53e4695a27331371b869432e454d565297289ccd1b29e958c9a28b1295360c44795546172bf2669b4ac51d3d5727928bf26c8da7e99d3d431335fa9ea1c949fc4c55ae6af8a32c64e2967f2b8e85889b1f5464acaca9a9295c965b51)
(k 7 12 0x13d1224dcd460ac2ac82fc9d65566a2565512a33f2a333a696117a50a7e99a37519ac3429a81998bda9a2e4ce6a28a60c9d33ac849d7b531425ecac8dcd6a32513d9f9719a8b1306b2516c31d151304529733f24693cce1a514a8ae4a2982a8c9c5293733929271025ca7693d14a2ae2589833f8e896aac87a5a8b11622cab8e9f492a1a145afa2e55c9450c364e41676544c143d2d8ea6d9349))))))
(br 79
(br 150
(br 158
(k 7 12 0x28288af447a94388e354cab0e3614a912c90e28494a18e9f9095ec4452cc4f24c56ab9109464b9988bd88a646b8c55c8e32ad6a38cf2b121245ca526d13426a642511719092233f0ea43c845ac5d1e494751e452c24b55c89b4245da1556a111e133093982168b09438ab515861315ab1c8b9cc8f262ab4d8b5222a8a838514598a837152572c1)
(br 140
(k 6 10 0x9d2625a93ad9226544e24089527662c913a6b89b98a3ab111e4253a55a6463a7e5e88ba7e6d2f41e6e3353881e69651c751322a3ac25025656216b7122abd22a5aa0662b9)
(br 146
(k 7 11 0x30444f3e44ea3530934cd3610ec1a4879a9b1c4ccf24e9625095960893ac4a2a4ea36c849d6251d254164cac6b8a4d65b2564a3ac663171ae3654a142c3162d7ac83cac447a84608f2c98996138c53a6e6321)
(br 152
(k 8 13 0xc321c21d0665a8c30c8b2ed731324e29ece32626b113a35ca7639562df99525715cd64a2957210936b94e2de9d5146184cc9d46b9959dc58ab2a588730e4244d5928b21af8a5af4c7939535ac5cd362f732564ad53486be2c4a194e875654b484439974b96f139f94d243452273f8bd84485424fc8728c9fd2d595c91d2e48729562e328a408b121d72559272549392a43d6493d2d8e183131835916a49d82b18b863956a2d7c4795671d1c99c5e429b)
(k 8 14 0x534d942549223551322b2d749db249d921c541204a184a54ac9424c8a0ae499204a1848a0a135960a1c576b256452559a9c9c55c74a4ab3456c951648a52e4d7a0ac4629322045293a89266121cd5518652d9c409f5b20d681649274748729562a3162649498490930eb210e7754ca3a28ab6bc84156c92e63a485ae161a9c85672c265906a3848b110665a8e8a5145c9430971d0c5cab29997a17ab9585539f8bd112ac897cd572c10c65eb268214260d14a2aaf4b0e3586d2304b7a28b7306ae2648151cfc55e8b2b18250af6125a55928a8932455dc664561a9e5ca99c67918264879304b550a4e4313)))))
(br 153
(br 77
(k 7 12 0x4851944486a325164ad910f478e65599c97a8a1225519e2a4c5193656b630e654d1e868569195ad7d4b43d8e1d4b5455727910f52cab63a1a9aa8a2049531d0d4d5224c5195a88698e55b6455b264351156256431ec4795667a39434ad8e53d052656e0f2cd8ec5599cb391e62a6359938509672875e3dcc62ec1)
(k 8 15 0x2c627b639893d93a444864a8ca629eb0c2c662a513d146559a731475221dd272434755d86106a32c53d5c92152898a449aa329ea62c3295974f09d5be9e3e890a7a1daad865283e9727312a909599eb0c366b22f4faa3358518a398a3a9112751ae46587d51a9440a8a5cb0cee25c7d27a156d951ae46ca95072b1924c844b04c92661a2648baaf6f099aba2f6147846a4ec14c68a46465cc43067f114e8bd17aa32ed73130c35594624ca31266b898ab6bc5bcfd0622eabc4c63a8eabb0c8c9b31d0e7519629eae4a54784ed5d4723a7d2263663a53d3d98a44a565d0ca4a8236549889258c911465a6214b50938aa8a5a954d3b194923cc722acb34c8c8b12de428aa4cf21e5451b23cc844670aaca86b50faaca8649a46a20ab6cc9458c648aa3292cc53ad7))
(br 147
(br 62
(k 7 13 0x514699165586cd44d74785e9867765889538a54dc3454eb2a6a2a6caa2122b13a44eb245cea2d9a2863b2ca726e5e9ac9429cee34cab32c698d32aca6328a334cee8fa787320cc34dcc49093a5caa656551137314868b130c79893113ae9326a232440d4cc7192ab909471573f21eaad26122e4c7293536c8b1292c9292a8ba5313668b2b)
(br 139
(k 6 9 0x274a49428b24a9eaac284b1306921568398cac508ab54c508ee73ad860d25094c6569b1452ac9d6985334c83a9b2c8489d5166254e4313)
(br 172
(k 8 12 0x13121298cac4c6422c549224aac2442a9250b2656ab182285474c62a4567e534ab475159a836b0b2b526fab91462ad4d92a7a58cc328e624ac95cc460cf6fac716a4445cb65222e4993a44fce248b66a22444ada6b5444c910639b6542574b9324b9ac651b66620e6419a689a84c990c3450aa2266569f92b9aa823069235d0d29a55cac60993139092b6cd1486931143213a91329e899af251d486a670635d552430d4c435c9b9092b58c9556183134c426d826cc960b53)
(k 8 15 0x12b9fdf49d2129ea4a496faab24ac71091b31d9593589860ae51d92d4c909256cd14366a24fd2f888a1366430d19654e9e4d6b62226cd4450c861a26b515254121c4e98e55a5455ae669c865630455c867a11639b04979d243a1460a2a909e49d929093049fc44a2c86261e455142d316aab97664a56c12568b091898914ad354d97621d16b92565c84cc45491b33186a74459069185ec84874158632c9b17abb89949484c169d144da4a95b1c4a92b90a0a58cc65cd0669aaf363b22695877699135d916658326b6a7a56c309998c4c734d84789165b4cc295b4d99695b0c4c9ceb28e9224c965c4e8a44c89aec65b0c8b4e8a710e48b2c4953d4890e8f0c961a6d5667))))
(br 135
(k 7 14 0x29e872f0afa9b433990e38d362875338e9e97cf42db21a18c518b5d59555a494955c53af68a514e331e7b2b0aad265631d2b4be7a2570916a48c868aa528aa7860a1238e9f49213452133d959459795329f4991895a9ed929f199aae49e89ad9c92a6a9b20c9ea469aa3e864f44f519479c64dcd69e65c88d9d4f08723ace6b09ed9d2e830869b95b0c63a4a1cca1a3ce311e71c5ca1b1e7a3666b1d)
(br 159
(br 137
(k 8 13 0x4c54249d94b79213e926bd32c50c449a945434b925c3e926775e86f25c9aa439d2bf816591528b094bd354748497331b28b92742f6ba60cc44ecbcb091f2188d9c9aa42b29432427d24d7a2f49988adc9a92126b815e9694844beac6097a58e0596426cb17027b1764ae35f2a68e992972e28eb4e422b45471ac9282b0a23635565e34cc5d7d55464a698baf8b98cd64485114252e69abe8caaa7d959110faa124c1d8bd284b13e9267712146686425213ea1e4757)
(br 167
(k 7 12 0x11938ca515671ae4abb0ca2a7a1d2ad3258652c84a299671967418a338c43aae1248cbb28c59d468329ce35c861c850952cac8c86cc657335132bfad6a18a732e32566564d55954e42196a330d5388cc4a89c632ce7c186ca22b91b260e5465e0cea186b9434b3afaa8d150e34ccb4c850d0e25d863eb2c50eae8f1ce83196a4b8d571d)
(br 67
(k 7 11 0x1dd868ec3519121a298e425573d1a64f4ad5193d61cc4519764c5562948e8ad98aa26323a2b662a32aec3658cb13a5aaac62a8d07430cb1d869b2eb23e897a42a2c251d15b31a1a9c28e3a9884ca8e1247531b198624661a2c91aacd632cd316aab28d061863b1cf591f4ee1571d2873117655c254f2b)
(k 8 14 0x12b2447d1434ae4284a94b9050c15552d5225c9174154b312aa5a8e350c3edc58331a2e4cc7429ce322cbb1f4919592b38c719f49e91e539c629e56919887d27a29e5671a463a20d5b38c4f66297d0c146b74194f2b5c92b4c4c18ea8bc754b632124251d22c8caec5ca3aab1567396e2ad4e8322e5398e8fa184bd8c31efeab28c4b9ce83157519a6772be9193d459a647556a795852972a155cbd2925eaaf8b26284d8dc6731219e9614be6255c48d8eaba3c83a182f0ea319bd230ae33aac5097ae316e0bc25d9d2e8325ec19465349720cd3b396eab9de5616cab27b4705e476ce9703aa94bd2b6ceab9dd96c3))))
(br 144
(br 151
(k 6 8 0xd742465cc4ac94f565ae306630d051cae124ad0935eb212d6928e62c70a198b8caba92284b11a833dd50914a5dd44ee2951a4254745)
(br 139
(k 7 10 0x6b94b450cb749b235e92a286c8e3d5a2ca2c2462ad2a2b06861a6d71c6871429ba3cc471a8aaba8ea5cd4424e611f131cd224c5134394a0ab98a8b8719289a8a44e3b5752d362c4a1156d5b2c63dcc516a6a5d25af3d)
(br 163
(k 8 11 0x38e628ea44a697a82a94659c62463a2461223d0d52d3c50d53a88a991f5118f0955959698acd4c62902639574345b5c69ab2a295914291988c12c4d98e86cc749ed146ccc54a28c5dadf4338e12870e998a128e8a8cc455c7509298c7434ab319710fb052628ea12aba982d916a5dcd53419c69b13d32c6b30231a6c835595129ec11368b869111ac9b6389eaac648d4a7a7a8c9364f2b6238de69a466920d1e284c9425c6c3)
(br 167
(k 7 14 0x1194d450aa271b3eb7cc4a295671cf442559a99c61cf7b55c2f59325a2860aa2e72de6a9ec4ca9956718b7d4cab38e9236471aa235d432339e8a1c6672f67d5656f98cac2aece425516b9735b88d5a440d4c2dea646a7b45434d6b0273aace328f0e38c2eca343d9cb8b1a8eb9c4d9c6b72a2d7b78b8a6b45434e30c984aaeaf430c150c60cc61a4d53d284b74968a55911424b11565eb25c74b)
(k 8 14 0x459f56f23a8491d4396f89d0c18c87a190689cac89d2c3048692d7f2c36928e62263873064a58473d167a67d8b13d848c731516d712e7387d39ef64c6df13a9999424d327b7515686aa75d2b3511518e8a9d0e12574a334d5398e1c4753155deca9a62a48d7a1dbe56142a8b2c7720ca70ea5093da8b5c545aec7918a1ab6a71ce6394eada6c73c4c50ca2a878f6ad7a6c8ab31e92d7a5d7c92ab24968a5367a44d254f46bcd6964655b525359185c6b2c327a64941b8c24a98a154541496e31313d848c73c93d45891dd58b526a2d70ea4f50e19673cf5571da18a9ba5590bd2acfab7c8c2f6a646dcce70872acbd848872ae3a2ac55d4daf490b14394a61850d7e12157536bd0c7195fa1cf65757)))))
(br 132
(k 8 16 0x292a9d0cc71561dc8aab54fa9a9259d8e5244d9c7472c6aea8b438bcc48b8c72d2aec5e633d0add758e31e9235d431024eb2c4098e5ca6e2f2f29253d43526de2b34150ca1ab33d15946555a4c5c9ecbca1a62aaa934fb18b298a2f65e315652a6cfaf6b7e16bf41286a7cc4a3a9ea1d5454c88b8cabafaab3d18e5668e8b89d978e3a7d26ba3a54916faaacb412b33d09132499638a55c8cb5253b2f14e2e6ce5b9af4f146438a321eea748c797ab347a8941284c7b2cbea821474f51f1ebd25e51b645f65ea7d268a0d3439565ed15470a18bab33d14260d2455a22609d297a3aa88a1584c154460a2eaca5c55b2e7b5f1132968a51d43a88a2ba43ecbe93231514094348c645c68aa1a9245d439ed56af2b)
(br 151
(k 6 12 0xb960ca1d7c8ca2298a1c5ca64306be284c1439330d0af933318695143572bd0c126662c70d960cea16749dcd57284d9828d90ae41a850e1dca30f2b95e8b72449b2e533350b9a1a8b17)
(k 8 14 0x21a63d1ca78d753ca9d1d7a28d8f430cb26e8e2744dd75450bd5cd8e87170bd284e7af8a9ba4a3146a9ac559a795334ca32ea5bd57acb0e8e28ea7aaee93668a35d512a630d535ca84e313135d16a89437346474a8e8baaf55a486cd65511c6284b1b9aab4915d5bebeb9cc4aca625669f19a1cac9585bc648ca83131874394e6b96f43a7861dccb7a8a2f5728e9af43ab97355c586e7438b8a32a6305069b106a19a6d71625a5d31d106285d250d6251ae4b8aeac3a3cd4619456ba268e943516be1af491d28c9b3352a34316341a78c3162b9a3c8c53d726ba8230e8e36495ba68a2854553c95b0ca2b5d13a184dd1d4f0b18b98e5ed0e6325)))))))))
(br 69
(br 134
(k 8 14 0x5448ed0c60d04a0aa34504dd7e97311ae52836922c9284c1a08acd1ca38e7abd16562af1d14b4544e861b2609435f17a609b226d434798c84608a348855a56c1438872569198823d825157aab08725e56a12861227795a8ca2a6a91a564ae629d619113a54a274a510ea323a64aaa95ade26565114c41ab2b4893b511b248d14c15ccfc136c917aa39925da86422b2e917274d447499250c85225253129298d75514e8aec4474d44325424dc845d8c364921a3d242650a26d425ecc5832710e90ab2304a12653614653a44525924c98250a6e4e2f4bb12a4e97a4cade2631c9716f3f14950c9c516425fab347618bd2549d6b9594c5571b3491565392e4caf49588d4da857315)
(br 149
(br 159
(br 137
(k 6 12 0xd5af9a67721c4ea8b270ef5702fa1c67b38b95164e14c77abaec3b8ae9de4e1dd0ea30a393afc5fa5c1dce66a86c9b4994e84ca0c9711a98afd72b7)
(k 8 14 0x14f091571d1d258a9458ae4909d22fc44a5ece2ae7a2b45c9aaa32947197eab8e8e91472118e51cf66238c639cc25997c1dec38cbf55d94254e3afae24b69a55a26b212c6560c4b98c419c65faac848a396a2abd25b4da2b0c25cbe57c973b84eadc975f8a56981bd5f639ac57cd31faba770ee3e972bf1222fd72a751cec2e68a28a55c74a569839a9db3a1856a7677276a7518509ac509dcbf61a1cab86f21d2e7386728cb723a5ca5cc735855b9c51adc6ca5d067182ae3a7d16ec321c63ae57e2c484afc48d7248a8c2e5624267a731a71ccc62fd567397c514c66995f51ceca2909489468753d8c28d7e28d4e244a34e909224c935556535c63044ce345b0da4097a9128d7230ce31925ca8d8e304c93a496dac96d368b27))
(br 144
(k 8 15 0x35c939ae9b25c5e94a58a9c26ca735eae8fa4eb71b226d822249b28cad649875bc538c5329cf5714a5353621d4f270a56192e53c7ce7451364c509538c25262226ca7bf94750d1a15ca721d46225492126ca345390ea3a2826e9251612a728cd317a5d98ad70fa6bafea6810a34a8a34695a184439366d28679589090e69b14e97609593255744429d36e7488bdd654950b545294e24e4d91c6b9748914a4d94e73a988d2449b29c2ddb2a5a18910ba44a6c9711248a9586918d922488a4546c712e1231f569464c54e44c7928c9729d42e315a21515649622451d4c55949c5e94258e049a35c9729c20c7f6185697b536bd1c2f4c96b92261c7ca98c9c0c9cc635d7b5bc439af4714f5729284993275d8a10e95e96e89044af4c32fc7ca724e8352893a0dceab)
(br 147
(k 8 13 0xa12149d304ba8c5b9cb4a997213a60ae69a38d532b28926444ae68e2ba9d30693110baaaf81aaab2286a2142e32e450aae7a2fd3d12250983595468e28ce335460e64509837d14753a4c2484aa260949292b94e9514d48498349a989d1834922b51a2ba44893a28cb28e644ae4a1326d7a4612275d2424a2cb5921fc62a4496a3b4531d834113abf94531d825885ed94735c85c98f7f2a663a8b6b8a851b1cd53a46aaa76b8492d454a4d7463b062331)
(br 135
(k 8 11 0x287192ae63d2417e74d253db1b5c142a39691128caaba4556e2beacabfa48b1b1c31dae4d92d616c75318e218b94bab75f9ec249e8236869d13a639ab536b96f354e310ec7619514b57b1436c9cc6ca2573591b231c9d29aaab64c18882ed554ea6c39912b98a8b892aaed64b7c645fab2d9968a198651b1c9692dbf89bb7adcd396ea71d2aca7b5784cec92a5a2d6aa976bf2deab965b3a1cb38a5aba8e122f525455d345)
(br 138
(k 8 13 0x20d130b19894374943516b231a63dcd55a4c5c5198e1b26a9c6a9d8c365ae63dbe922b2c69225198f7d54c63dbe7658c63dbe875f2626b8d9a191d5156221cd75ec4d9af6fb385be129b4eca1b0c50cd35f92ad7ba84bb0ca310e4d9af931554d9866bdbeb34723a275ae0f34327755519455d56233655a8ce3b38a8d16262acbb59c8ca926cd0c61a8689b5eb22e4ab5bd5350d352a7490da8ea924cd15d357)
(br 150
(k 8 18 0x41a6ca50fe26d3b51a8a515b2364992c57518e51cf70e2a77f2b6acdd4a988948f0254cf273dc43245dd3b2244daf3e099a19a6d730d3b26c38ece872cebaa5498a76a2a8c9da8ab10d328ce3c9a6359b7d1ca3a92204c128549162608c92e6c2a6cc68a63484993453f8e363858a749925458a94a16cc5ca4a82324c12e499638896bd232478d1c661a46c73f8a0c4c35ca555a544a94ab1113596c8772c69d936c721c43a9d475f14a399454745bae4a5b18918e6b9438c729aa1d14a4a8aa1dbd8617341285af1f2b22c499176544f24eae63217a369824eae49915d9d9739ea9b598891159c2de8b13222508ea64a8c60ac33d143598488eac4a9a8b1319226d133aa8c61a2651d65b357)
(k 8 14 0x2ab4950caacf4a197355693172d635f555968217e63dbe869d85eb1c979ed7c5f92e16ea555556554a54e9c658cd7a993d5262e5f51918a8cafaaae4cbdd6d23a39194f5492929ee8454f3eb7e14a1ad6bfcc4d38d7448d7b1ade4348c54db297afd74554a5baa868b9712f4b7d84b9dae8f450fe48ace3247f28d4e38d7d27ba16ec9d54d8e64c4a947750a334f262f66291afcc9d668f5108ed5676476863a460d669228ce90ab74c8c295d22f627730c5898c574d568a22eaca5cab0895c8c3639577314e45d594bd7cc2a2ea1d567b57)))))))
(br 139
(br 77
(k 7 14 0x54d1316c8a8b7491dca11724ccb4e705b96942738ee4729274a624f5093a4a99c689cc48fa727a8984cb048a922b9989d21732d8cd9460942568a2c54bb588c1194c72631b5b97437a26639ae2b6899ae69214775b9cc2e57e6b84d07390a156e89)
(br 161
(k 7 14 0x14ac717ebb2dc52a364c6128aaac455095e92515a8ccc5b28f8e32ed424708338c8f8d898da557a9909364a4cc68a1d260ab4a12c498a3a51612abde9744191e47c992958e284e9565054d5254f51f17219c5c97d7a835585c8fad71564c94a835b9cc9e91d9d8913045eae6622b331495b22f48aae4b72a6bf74a336514a4e8b15f9194f4a50bf9ec244267b1d2e55644c84cf53f4956e89)
(k 8 15 0x36464d26c23b92156c94a98829d353b085e972ab31c4eadee60c75334c9356cc45766208f64aac5da864254d6756e8a2e469a865b3d27634e8f19049ab417d73419261d321a9aac98a75ae274a9906ab3e82ea4d0e25a6b2637316598a7a31d4c5e8ee44a0d72bf15abfa9a3a5672fe625754524455a84c19e843ab450b5c5598e910b731d5aa3a96421562e57f6324cb1aef5334e7e28458c7450b5c58a942fd06b996c7c4b88fab49d2958e21c4c93ab95f9191265e97c98c9caa94a8755b8c2f52e24243ab442532b92ca44a757e2b5312121dcd7a99ccd50834fd094b932b9155324da46456cc5329d5b8aa8b147ab44897258a949e8673b95aa12757713)))
(br 94
(br 137
(k 7 12 0x454a195750ec28f051d7d1f49f1a4f6e34538c738ee1f52d93856c852d4b91f49d7e1dd5715b275d896aae93ae43ba3e939cd6f531435851e57c96d5c96c9ea62bf3148c5dc851549e8a71d748f9452e64f3508f38cb91865157669d5d673b896a8cbb2fe4e514b94392e51456ae56f3f)
(br 161
(k 8 16 0x4b51513d9091996a2a2c32d456c626a9ec86dad714755e467488f2e51b54e3e584afa1ea38abb5d778fa5b539ec2416e4cd5d4757c8e54cbab291228cb12128ccf45c94b25478e9424b924296a4aa55389ea4b4722a84a5b5f5f8d68f2618a152c84c12a7098fcec748c93644f64292ba5ae5c9215292314a9fc7cafac6485af3d84d142e4a5538e32fd0e2ed7f58d8e0ba39c8492d152d2bb156b8c16f523424a9cb45fafab0aa715a38735967f31)
(br 113
(k 5 7 0x48c864a9ec9c1e5155c94a4851548cc45ca8290a9345)
(br 95
(k 6 11 0x54c9390a2aad06323ea68aa5a93aac558a72acfa28aa734c2419c84d1d2755893aae8ac3081a289348d56871458488343c75969494649da4e9fcc62ab9)
(br 83
(k 7 11 0x24f731acb9d4c930d6a313fb18b993a0c49ce6515091f428f739ecb6a652c44c9c4bd1d06224a125a84d2d26d712728f611dc3cab66214a43c84c126293c245c80ea8cb67a35c872964a2e6335b26212a898893d1dc89508a519c7d21252a4e421e424aeaa6c265a0d32151488a250a21d831f)
(k 8 13 0x288cead9396f4b68f31157b0897294ee364c92e55b251565255a4cc649392219c9390921a28c92e4990f2a196cf49f93b4fe9a5cc772b66220abaab547326824445c9565119c63956939e8c323c64b1c0ed732f91e22506ab14a294912629ab5ede224fa0c652b5d27539096d4d461cfc8c8a0a92a5265122427354ca356ceca694a9aa4aaacc5b21cc56b0c8724a3aa458217758ea65cc2484ac6d70b1b9a3254cb99ecc498a8327968528cb730c341b0a2c6e6771d2284a59096289082a9643dbc6727e938497520d499094992ab4244c184a9251e4298cf68b1f))))))
(br 99
(br 161
(k 8 15 0x1490b9968d9264b92466b1929b251214667696cf417f314f67614e55946c9264c149860a9d8345541969412247348c8eb0499429232432512a594734d97e47cc5b35f0d2a4a5a2fdb226292c5454e2aa0cb6ca1a48524499304d92e9252832d192609b3214488730e47471766b94e30c994791528a6bc864a515c64252d9ed5c5f8afa46c34787353cfc55891505ae618e6486762e255d8c73146b88ea55b0ca0a42d70bf56f224851239cef1e17ed74ec485aeb1a76ab30e8e594a2c8c734396f1f)
(k 8 14 0xbf18b5b4fc90a47411b2489325ccd45188f4a98a4e932544815ccb490a96a38ad9395324ca348d7e186518c44eebe9391c734d89da22b198c7348ca31829fa4d4e4fd272234771cc4a5ac6498cb94c9ba989335d4e21c235469b2e57e2e4d729c4485d22546a98e69bad8a72b4a3295c7252a64994622491264b96b8265469b2e57e4c55525aa354c7315184972a7172bf15684972d7ad8a72b4a3295c73d121242951dc8f618ab6b8fa294a9946918e6ad6c851a9452ab49d0f24a8a55693ad92423e9216bb25120d64790e39ab4a76087315ad721ca54c93d5644cafc234c6399ac38c36918e6870815065aa35c93f54c55a7ea99b458d3b30e7f711c638ea69fa04529b295182a2cd45153d84a628ca235d14a306ea62c85231f))
(br 144
(br 68
(k 7 11 0x29ca30e6ad10a2463e3b840ab54251b0c5394246d5a9313656873a289b8dadc3c95a49e1ea38ad8986743d3649d13488c52563ab111d479024963628c9b6296ea50418af4725d865293d8e8c94953d938a527aa113d49cc647b24b711e56afdaeab)
(br 145
(k 6 10 0x2c4ab0ad2c4a56192755d7651c4c23c87aba8f430a51cc62a1e8629527ada9c51d8629cab3e8a72ad0ebf)
(br 57
(k 7 12 0x57d5b2bf1b1ae31ea731ed7af8ab1aaa2957bd17f4f54e6be3eaf430d7adaf71f1ae524c9a291f559c72704d8eeb735e2661caba182c56f43878d70c9539af431af13af8a4d6d13938b73063f53060ab63e34c56ade2623aa7a19c73f)
(br 189
(k 7 15 0x324c53049da629f856b5ea6a2a043b97e539aed52928ca7a49d4e5f8d78faac6b8a9acf3b35d4f1b14761a4ee30b9ab6c321d7e27a8c92f7356c93a0cd354dae1ae8334ca38f850b548f1428189850b0c60a1dc61b035b0d7e54d976b8c349c9e90669b5eb654e3e142d523c818987d30ca3a1dc647131a2a36ad849ab498a7aa16b8918f8ad285531476f14635c9121d5b4589853c9c8715658b0dc65d)
(k 8 14 0x539423655b1b060a454e5194256891364c33154a8112a6090948942d5142e31863e8c9488d952aac6082894a46c24e91e542284c52ecc14887923d1347c5da26a11223eb9c77648b0d0c812c28f15b1b11b450fa2b5af536c88710e61afca99a61ad871f18693d6c296b6419a617f1f0c669e5d5ba9b5c2858624e7943b8c52992489ae5dc4f4e472b66b9574fe2627a6932519da864a13312843153656a0458a3c6baaea61230929298b248fa86690ee56b6455ba68a50c8f122a70a1a1ab69b142d78d8a1156c9314c171828d928d1b2950bb2ad9226d82911822057655a846498221291305260f2c93b8c91e549508876cab72210ead15a9111f56e124c522a7142284d354c9356b5c3548f56c4c6098a3c8ab64855b0c87a4b8f4e5d)))))
(k 5 8 0x58c6474932589431516250a742ecc38aa4428d865f976d9)))))))
(br 74
(br 108
(br 82
(k 7 10 0xa8a04a117a59455d56562babd82d04478c78f951534c71625ed4c93a669faae571128612eab28e3e23e260ea28e76c7286acd4c518614baae57211134ed53136c7146164d74baae562eb41284b18fcb4b2917a6aaa257a52569f95622154d2db4a8a135d90855cac9b257112caaad845ea665b31)
(br 77
(k 7 9 0x2b4265565195b3110953e328991b2ae6321113999472a333939472eca30c673aae630d29218e48cee32898915461a49d1b486633512d5896f4e8b52c49d16281a98a32b58e2ecb586899d1d2721293a5b9739c849534465a93d55572b)
(br 72
(k 6 11 0x153a19278f90924f67959532572764861c45274eaac45c93cad56a127e465159aa2e24eab25e56b108f2c4875d88ad4d2755ab499a2a23e95b0eb226a8f21298b1e8630cfaa3)
(br 67
(k 6 9 0xb12b44e942878eac30cb868c34e92e83089a0d6a5095a930c24c6224691f4c64eab29ea191b0e30d5a889a3d1b5895abb)
(k 8 15 0x2c497159398890aa8525cc62236d25b594c6aa2633350d1eab13155a0c95a625687b5892b2565556450ce641cc5564351abb09d8683cc552d1432198a4c09daac8c63559062ac8d5d92624c9d3495531c31b244ad46bd15650d5951926ad08195906518932355a11b2b50aece709058a3c46aec5093a936b858a3c9311e418ea5a95aa315a5cd233d91749aece71311310ea24acbb9f8f28d93a0de3fd1c8dc9cc71dc8210649d92ab2c486a42b52229d12154511559133254623d624ee54aa434b1274d23248f23ec709795893cad92ab2569d256a1849614841074749c9755cac4ea3ec724250c36b223d1b0eaa31112c92d2d4c223ce2ab2c44d51e8d93f46e1aa12c242a9a51a225364e9d98b0c1cd1b23c7f27562204b1508509324e9d489a0d467d)))))
(br 72
(br 138
(k 7 11 0x176ab30c8d93a2f4792754613aa323b5349d564351b31cab53b2427442b26568b898a56ab1313ea86a35ec24a08c3748bd848671e642a1186508ab5a97a31cbd98c4489a628c84e9dd2754e56197318b8679097a4c622b1)
(br 90
(k 6 12 0xa8a6ae910f44886a1c28917a9aadd211e4bb0c8750c844f4213a45d58c6431863145b15bc4ed669a9d893a430d23d1b274e743953485620929da2499c65565a4894657b11)
(br 168
(k 7 15 0x1532c4436eacac4444d7661852ab452956bb10a3b942c39589f94a4e8a5658ef2b4c432d1152cf58e2bab2cacb2cc446e873d5ec2455cee659ce5e9421aabb30c51af622791566397aa0a7a828aeada9acc4416a7434f513908a72c442aae3ac90bb30cc9908c386a6ae9162648b119673b2498a12bdca8c7146bd828c931d0d2f6cb19)
(br 78
(k 5 7 0x1191868693163c448f92f98a3215661cc51995a2f09)
(k 8 15 0xaa2768fb54f2a327e3388fcf636ab156a713f28d56628aba3e9ab0d5a2ec46ceec352ba44f6365844f6373164953ac8ad07d61936899853d8c84dc6ce32ad12b12b2748bd31cce474acd353d9f8e98d85d986a52f4f3110ce1a4e969a3614ea530cf2a118a49c774f4ab28ca129586142284beab6482169a39ccbaecc51944c65cf57611d529564755b1f23a3391fa1cf453956518ab4d91f56cc45698b196388131c6a93650aec15d924090ea70d543ab4af8c32ecea286a319663986970aea79d8c72ed0ea51762151f648cb2151f56850d31afa3a41b2c5b528e94fca52ed42ab958bb2aa63976648bb50aac2b596639135da962e5842fa77414f454c8f98e549ec14a0a628c94311e9f99e7a4853d95aac50e7a4f54124931a694d4f622a531a53511aea844af624c4fa23cc7a1a8d7b09)))))
(br 80
(k 8 15 0x95c4488ad4618c33e8d21a59215961cae22132b144663150852744f62e95ac6621332b88cb416e5052d4bcae7e5d931478753c90e0e995a5aab2051b13d3ba3c4091e8d9aa796b84991e40a1abb079accacc9899491aa1d505c68d54351baea5a7952c84208a63ba7a27f1b2acc210f39d4c98c6cf2534398fe25077398fe5192f5d1463fcb4128ab96984559b439902b78818d9c67917664a16422364eadcab2263b8ab9eaee2e28c5ea5ca710e5294e61b8c15d76618f242a049d09d9f97652aae5709)
(br 76
(k 7 16 0xa4cad3d41556699cc4d96e4ad4a7f28c2acd33985eb4ccb3f87517a731f5464917a32cbd95891d251db885544a28ebac79883ab1cbd889e4989926d0ab8b8ab95a1426e321cc8726663a569b88ad44092bb08a327ac79885394731648810c36154443937318c82ad6b31589191af3118e408b155cac51af6232d0a3898d23e883438bf31d3715)
(br 88
(k 8 12 0x971763f9754bd244d8bb89c646b93f1ccab46d763f9131a5594c434a231d4b9b4a4843953399568daec26daa8d9fc888d2aca3a46e629736cb42248d9a447d664226d138c8ab23c6915647d66224854711990aec409572b98871465314463ab52628e8c22ecaca628ead497559310e67d44ea61fc97232b51851e3251950e37152624648a86196cc62e4ccac99244e3232e631507f98cb430d132c9135dc46569d)
(br 68
(k 8 15 0xa3055308f21a50aad29456949535710ae93b5556d0443d4a56c863e146ad8c8888c238a94a0ab67ac709356842ab49d5594b1704bc45565194e28d8a505150e2552822aa2a611e4855686734c7915a418eaa31fd4a2ac88add3b2b0fe96a2a4450a10a8aab4a5256ab309113caf42149d23b2da08ad1b4790ab61a2628cab4da1642c917a2ae565d48ea1b610da3c90b5d536428a888954a0a22695656a4353ae9)
(br 116
(k 7 14 0x2635d283532a7491a44c549a99e51715a206a61468155cac86a9a1a471ae829d3c5b94e774aeea1e66a23d1b6282ed365389b519e451956856495d23a550bb40a1a8d9e54a1847911d61a143ca9423ea4d4d1b3c94d474c25751d42dd4ba8f33556c845196e539560ab90b0cbb2dd5b15147505118688724e3622255236889a5313c921545590c321d1e55cc46938ad4938b72ae564c62e9d)
(br 78
(k 6 9 0x1092322c32d84a0435c922570940d0407f40cad1784849ab495a162a1dc3b9972b4d6a259523146998ff2b45e5b31)
(k 8 15 0x27b6120450e5610b2b8ea7b510fe518ab26e2e2aa551466d6389db1c558e64da8e57312764ed752a8da1b455c7c51cec8595965154855ed04128c30a32090273ae87f136a325caa1fc55a5c39a8cda0fa6ba9ca323686a925b94e525477509ea1aa4aed361054951b54208b298905a4ab4f218e3c90239a8c2374f5d87951a6c16442408a2524a31df0a30c9b82ab4408731f67e1f51e5daad0b210e2a0a62544490a329cab408a31fca234974988a2ad0694d9c4aa4842ecc4713688dab4713c8b707139a8cab26290a2e2ae569b42c54102455092a9313caed364853131c8f23a98a0489986731022a8f29b51898879409cc8ea4e7d35c8a8f29b538a32c29712e51a2a55262a0a426d0a21f47326ce240a15572d)))))))))
(br 99
(br 76
(br 81
(k 7 14 0x26e56d90712463e1c5510fa3893664a1e3aa048aa3a91958919ec245c8629932b43c91849512a32d8ec64489368ca7a2953daa98a13b27868911d4d92763f1110949e3e53936424b926d92424b921a9b3a87d07d84a22a521c9693ab924e97abe9b22aaa9158ca46911155c936c925a919d6560d9b8a932d4563b31)
(k 8 13 0x4c4a984398e8629c3c94e43ab4e691c24488918e6875293a27b231cd4f1125a8492f4f5228ec64438b61e4670a7939fc82a3c1e6769710952915245724255a8731884a1c849e505399094147913a4254a873db8c8892d49e6249e1a2d63249d151e50525b3da98b70ce6b95a870a78c9151e456a1d2f9898e864251123b1910e82cc5c649d0926a2dcbb3d15a878f65bcbc8ca63053992b2233123a98c64b92626ca94ad2de669b1364763223f1d4c6224e8912752d36448a3b095290911d6092f84cc445523190f297c454e2628ea6d6e930f6499095283263b3142498c64fa22a96d0c9311198a33334d91142484afe7a4f51927ebf909a6cc60aab))
(br 92
(k 8 14 0x13a7f14a1dd3a870ee3988d3da9c3da969e87b1ccf22b49143a5c4891e44498a226911f439fc8f4e94a21c529e52ec311a4788d5287b23d3a2354ebb2c64e9439989ac7d2b50e7e23e989559594452afc7d2d24f6ae9fd0e1211f091314365671a8691256738ee88a76a256549505311438f93b2f48795c268a474529032b1028907795a3e872868fa3c9aa765a4b4bd262e317aa7112b38d959cfa6dd83aa87398a1b2b0915ed0e2aa309ad9cc58c95945d2d9e94998898cb4a52354e4b4a354d335f9414f4b398a47c645c6be62a93310eb0dad90d54d35262e72674921e8d9358acec40aa6a4a6b2da18aaa1a25e62c325e7321e93a2a3153196a8c8a8a34f65b4318a51a7a5fcce569b)
(br 72
(k 8 14 0x1e493a3a8924a95a3f590f2354691e6b33112115659ac93d4ed2710f1d44d042254647d5623a9347d4e136ab274a30691de768fa9e620ce8da7f2127698c545397b518c89d17aa3136ab12549a9e82c9136414874e88f11ebd2568f9569d5188fa96ab21c8ca355a495314754ad927e978ab15aa390a3a594a53159128ab298b6d14755a089094697c7e8626d6b5854d21ca30a7b095a4dcbc56adaa68ad535aa29ca3a28a7528b9a3f4562c866217a29c9b56c1498ace9fc5424b163214a5dc84659c65d93a5584d2f47752a1c50d4a6c8ab8f8ee5ea8e560c9a298a50d4a295272118224cb223e65d0d1724e435d1566d14abd9ec248c820c848489344a1c21a93449e54a0874f5218f93d95a25562f484b154628d2f1468923d3a12b6192f49ad4ab4d8810573ca94425194ea3490aac989216296a52a4d4f11)
(br 68
(k 8 13 0x11d11ec314919e3a87a6c8e98643c674dc448e92b618b591e33c7537411365e8ab28d3a5682b5471f25e3c9472b52b6423d5a4e890c7c3bcad460d71f558ab14e936b890aacfa2433b4752725a93a964b6429eaac738f64856e504b78e94193896d0d2b61a8c9da5a49a9d36c915a14a56a1eb25f8a72b64297890a82ad5184eb0c932ac3a94556a8c4ed5a51b8e8622aad3163229ca50a752b2c4e94ac314a5fa42ab08752a6c3a8ab21d5aa395875314bd2aaa2ab41a541309213888728c238b27988a967b09)
(br 100
(k 8 15 0x2349d2ec931265688f469cc4e91a274a1a3ead47b0c3b95649b5c2ed3a1823c91a935392b21293275567d20a5592b25a49a9d0211e7511e3f9e43488e39a1446e2a849821dcc1424f242a055a1ecab1a4810d7555431f50205131289821dcc2127318f63ba8d334091c9293b564d78c842afc7928d2f988c493c353a29c4999c771cc848e755433d0cd7189212e921184812385f1dce650ca34cce31ce730dcec908f20f286d0d7621b435194e6324223a1a10461399d4a493d496428cc5d1a9b)
(k 8 14 0x256a32628fa561e43ea04658e6ae94da4cc461a66279593c94697cad361e48756c90b2c4753624e794bc876bcc4564f226e5e1d5472b47cee47a944ad364c47d23c4dadd4a0754ad36812aa6193671559470eb2b51a744691e2359621d5623c7908f849cc38a1d4623469242989e4399c536ad039a355a2347d15a8f618a710e30d1e21cc32ad1aad8485a9569706b438874b91ead29e3a1e5090795a94e1e4811e87d14e79234cf1d27b0f1b22d4a73ccac42692559411e4d92570946ab536c1))))))
(br 94
(br 92
(k 8 15 0x55a5c4ad062228ca0d2b9f88f2563ba7e8399a8c368b6d254130aa1cf58a4f52b314ea2929fd353d529314bd2310656a4687a832ba2850a5c52a8b494fd8654c43cac4f6a68ba567f2569755c2430c509b284aacfe127a98d99f879444d9aa89ed4cb2a473fa3a0c848f2c943c43ca2d1c7729c294e6546cb27419094c848e62794250f2b5193f1dc408f2c943c9a831c8884a0cc9b289da6264d7c64cfd0f47ce72b26a9f8a3294a195b0cab4bcb429cc316243aacfe15a87a3c56a1c1c49394e3ba047d2a969424da4c509309114fc439dcf283091cac8384a65461199f8ee832b50f14298aca4b47d39a1b2b106878a195b0c369125190eab4bc5427f155688f5092e155091e4959c63ce6c426268fa3c8f9c65f2a2a28989548c9e62b6f11598892d451588a324ae127d11e43d0d4628a9a95443963152969e9d55691)
(br 82
(k 8 17 0x4fd1ba2d045164e5066626657510a0d4d3f5244ce830d28298c968a851122363aa1c87a3ce230cbb2a2ba8416e4695068a2ad1bd490f3a9c451587339459f8ad8da048da7e89428932050d0875d92661a771b3c8890ea225695269a38ad44fd129110286a367950c844393d4793f4491b089a9a36b53c87122444ad50a2924b512b52364351b90a5a795090d23d1b4b5325a424e4289265231110a21c4b8fe51954a0a8aafa9285408932051b3c92b1a47d12e611021de36795081ca1418c774ac7961883559fd122b451d1c28ea634ca3a2cad3223c47cf4519571f28a4091f130875d9265195627aab0eaa347d0ca9883409572b48c2444e429291247c40c4cfa2ec51a042890230ce74509121e86619271b125a18918fa56ab41828c9339d4c958a34092b47ce7450c392a3f1b3b91324282aac9310648a8d1ed9)
(br 72
(br 81
(k 7 11 0x21b190a1c859211f3f4cdb24c84fede8f38e33132228c82162a4bd43a2cfc24d439fa67516493f6c93345533310f26c932364fb2728695877a993147d434ae8a12189a868fa57450be4bd4ce64ad5666ca2aa7430c6298ee8c9f51f09)
(k 8 14 0x11e4992ec95044792e498bb25c1d64a8ada4d20d2b8c95152a671de4f210561a3c6ba269724d132111544c4424ea647e36414754551f0922aa082eaf27908f24e9a8925e425a44ba244b9269988849a6632b511b448493b91b1f576236719dc894988d9dc8da252e24a8acc541113112a28ac64972222251990a6a48e7ec30ee9ea32bb47ac4286bb24e128c919073a9c248d91e71c542a23c93265192a68d91e71c548cc944a4251938c5da3caa36421e3624ce630cd320d1f0942ab452d054191e27e99a4f312561c7692a29fd4e6238d2b93c854b2a293a8298cf59230c69a7f271b26ba4f411ae93c4512544a896b3130c58da5112a33d8c8a9d148c8a9d0e630523ea1d2c3aaca2a285a294382cf612ab))
(br 132
(k 8 13 0x24c3a90650d921071595a8c3a830a4d0a8aab4a11322dd2e1973d47d43509214fc9f942bb2429fa4d4f1b0ee415155093d13250cc450e7f234b6c2102ad18a82a2aa18da3c20abb5094e22aa12b4d34b88aa8491a3ead29d2632456b6482a2aa115f48e5687a65462ec93284ad0ee49a5a1fe86256971dcfaa34091f50c49cf63627abb24c628bb82a2aa12462b92669ab43c9423ea8d1f530d34c8309022151293182449028f2655a50c8f1266197705257150995852e5db154235cad27f2b12e930814391ebb538990aa20cbb2b50e61a046491550841954854092b43d327310250a3d474508f608736489db0461324506ea8a9d55a1464bb0c731271d8bb2b67e8ba56874092152c74a044bb24fa1463fc15155089728a42a2aad10a8a9d43fa0c5393d4bcad12ab)
(br 97
(k 8 14 0x2ec8c9d2364e23a8e94293c1d47d3390a368ec339114f68e9398c3a8e9419773f08952582485d2ad28a2468f5d91b5161e3a55a9328227e8323e424949ac844392647ad5d227e95b0410647d364288ad51225abb21ab528e23e4e4fd0ec1a48770c190a22e312522642889d31b3ca841023cc8495d15d22048f131478fa754adb250a8c1a531428ea28a34ba487448792242247947d1d0f089a2cad620fa3acad0f518894f444a7b6711fa3cfc3a636418ea770e9a2a1b2b508851d4891f55697)
(br 137
(k 8 16 0x4550286a4c40a1a9712e4c95a50a3c4484859274a0d764c8a12ed1e06c9d28523caa38c8f3c944ab9cf6f16f430d9266623668b2d5180e2bb3ba2f5f056942bb3bc8c5b4992d2d4ad132d3096d4dae9313fb792627f315165aa34b9cc20d46508749b2a32661a265c6264a12b4106d92a8d998a8d1e26451b6493ba68a8713211ea9a8abb26562364749d41032b749328302dc939fa5a776c8f28caed4645495976c11e5427d)
(k 8 13 0x1452048925a7f2144c9233f90a8f2a699a5c8daa6a2a2a9688f5093144532d30b74c94253a0c409113a41e642749cc3ca054224a9e89e9e662a10ae43ab51ebb1151b440912b5038b64aa3ea151e5087325b5310a448fb334baaca284bd8c7921aa9d4492d1666324c090db68774f68a18f0e6734c1fc976c8d93250b5108f1cea6869e642514539428f10a4baae5a2c28f262ab1b292d150d8aa4c54d1b2ad4227aa12b442aad1e34d322b4a0b0a29731968fa74962a71c69914e5b956a10e9364fa96a8d0f27)))))))
(br 59
(br 139
(k 8 15 0x3da5c359069d13184a945a8fe1cd32528731ed3ab709887346e12a11094c51939a6498a329d5b92ed314a418912d4a54b84ea1c4e9254551948ac42149d6b922a547b2c19639a747f44c44d31659a6911231d588c52fd4a1654eafc4b91b20522123314eb2d5a21c65a44a55a87f2d473042aa9153c92d89a129d5ba4c408e68e8811ce2625731465224652124458922932268f568a2a622047389a56d9262b12e54a173192925c9933117248c253a24d612b498c9490cf46c881908672061313292206132b50aec6296a11548ac42771574a428cad44ea36ad65864a1214321425af534cca9a672b24284c4d7644c8cad41cd92851926aa756e9b)
(br 134
(k 8 14 0x8724c4996e9d1765b8871a4895a8bb2048942895d44f2a527ea88e64384391e71214439e5364fd5124d2e4eb6428a515ae61ba54a564891367946430d4a4393549ba56a910c30bb9f8f291519362454e262bb4eb245298a4c5511554acbfa8ba49f9335f91b62c448ec656a44488a3264cc46498a715ba64455862aab5488d5093a1da6b5314a7a8a939113a6b2444ac9a633c85124fdb2c39593f2759223c36459324ea364c982a9b1329c364c93aa9b2b5da8446d224b94a123512744adb33f1b24893b330ea419231551895a1c89a56a1294a8a8a8aa9c9d5d9511e49d2b71b2a28989d95cccaa97695c5536b9)
(k 8 15 0x112a312e4992d1a5194da2a1133fa4ca325db21ae551a492cc51d3c8792c24fe62c929a30e4b1948ac406774a22916288ea4562a718a256d918646a14795da84628a35f8851ae18ebea6a763a90f2b0d9a2c9442922589433114d28a7654cea43c4d762147f244791316b93b1d626bb14db39aeab94d4ee8a6acac2635f319319d8eb1d61a941463fa4c8f2948da6cc217f533551b284f226c51936e92850a14a42b0ccb48ab46b94a438889e51948895a3ea524c976c8d747c6ccac5dc4d42b5)))
(br 64
(br 139
(k 8 14 0x13a2154a870a5719fc29446522b1285968f0f6294b5659a6970d348839922cb8e848c85156b942274cb13184922d3568915aa4c08f48ac439ab5961fc9727496ae484a957e9b0795892d2857225a9b2849d64850da4c909b1e562509b228593130c94d94a5694325908a14852d142568a1104834dcc443cae122b4b185cafe669b08324d7ea1997254342629b5fa5f2ba489d2b42e65a9b8caec476c20915889b5fb24b911b4cd3f60abae9988c12e45c90e52b6499a7ee926693a5a3e9ae5cb269214364977312565354960972e91064ae861848d49afd4b8492b13a5accc5acfc5ccb6322949115a5a94a5254d55d5fd59844d94a29612324a1294b56ba3b690d792a9238d254fe86294d78fd4d2717e5da3642ab)
(br 134
(br 159
(k 7 10 0xa760a267d0ab93855b04998ea1c629462757649d565aa443650e296d92ed3a50887518a12425fd1c5fc9c2256a4e942870fa9755b0c4882ed3a48d15d21e49128642a514a295762226cd44a15186c9828752c60afd56b9)
(br 149
(k 6 9 0x46489364c90b950c54364a14b86c9429735e9e544c12768e2e4d7abccc5154d908b929a469562fd32d9a8a6327)
(br 169
(k 6 8 0x9aba44968a324a198c84a4aa2525519a8a8a644857eaba38d5172bf98c9c49d3615fb3c9d7e1e4e9485ae2fc9392e9b35e9f330bf2ed364897315)
(br 49
(k 7 10 0x53d2f0c198a5f2129e978d7a392f3312e7394e39e8f15132528bb4e86f1fc8723d4647d4f2725ea79ce53d2f47d2e29f3348515a391d295155395f414a5a0a51aac60a664f8f182a2a629794753d2f8d92f53c971aea7d1e6651e2a29b1129b210996093b491973193dec305d292a629788ea9cb52964219cd72226c92697999132e62a48511135515b3512e64c93555abea6d2464cc64f67)
(k 8 14 0x2836914b1b0c251ed31514f6b94fa3cccb9196619c648557270d3a0a5e988934d52f173318d852aac5299c972be2d49d55b5e662e62a294a127453586699c6ab192a3938bb2d4a50a190a668a92c988c9286423649755d471b2d799a2b691318d8ab99c44998a18aae4afa0a2ee9a4cc98cd557271dd9c1f68eab8e747c8c86799d1d5749d562960a51d574158317293aacea26ca739d571368999671c9ebe46d33455325152f4c45394a5cc6c9085fa769213abf98c9c2e5562e4ea2e50e4cc542ae9e1aebfa3a4f33bd869d052f4c49aa5e324992e6631b2927494997951a2a632717e2ac996b86b94a48aac933382757eab93ccc6096a5cc56ce4f)))))
(br 159
(k 7 12 0x93176a728464976899cc2ac6498aa72c63a899f44988d55a8eab8a32d48faad2e23ca32ae4ec326217f318e8a72ae5628cab18a5aa9d765fd27196a356a1c2ed1e518b124ec95588ed0c98c7d2b2c465a32a1a568fb248ea4ec5539195a90932d5716b1f56a44988a7963318e9134c5760795f976e92c4a1568a1a8ca194f61354849426caae56a5)
(br 169
(k 8 13 0xc92b4a119228c97899cc558ab4b895ac4ab738c12b4ab16255afcd593884d0c969265692b2b51d58cc456ba4c553a6c539560e636a9cab6498a43cbb4ad1d44d62509f429cab2c4ad6589d9e4b15f8509e58a2856aa5236698a1926b1444f22c2b10fa4c51f49a9c3ca8cab64893146bb2aca52b6121f4558cb53d0c23ac53254e5195656a4dd2911221e4b55087f2d5b22fc7d1965dd0d621625395a9b649aa2d45a9776f1767d16b432fd5628a628d3a7cc4a8c9456c4c69c7d26d7)
(br 149
(k 7 14 0xa164a13511224ed935d5344b93625c9b5893b649434913634c8326d4e30844922a529cb1286222849b262a7bf88ed7d714ed1a15d571629721ca751d8443a9a14f3b2126cdc51a14f7111f4b94f3b53484a1d47451464c47d53942e324a5a8c22c4a12d448a92a5888d914b090fac9938a549c8725d4639cbb2c4ad284619765fa951aab)
(br 189
(k 8 13 0x2e6c319653b06a30a398a3ed31ae65ccc6aa8ab0c4c98b8c4993b526c2535aa2c4ab294c2176a52ae2224c8f126699c6a712260ad484a8429ac36b9768ea9492a3eabb48c1354e323eab938ec9d956a29ab1d36915b09156b491a51b0e3235d2711a51d14589b2a59288f1a48510b4911e5394a51b2c35ca725e9e97a4e621459da46a5d7c73d3d278994551c5895a5a9574f52469d2e3e632628f8c55249dc9450c4c32e9f31b08a728ca5285aa2a269a8c89a368a29433926ab093b493bbf91aa78d8a71235718643d1dc64f)
(br 179
(br 39
(k 6 11 0xc134c698892fd4646d142389b2e94d69ca6e6545a796ad5232174cb4d933184a8abaa6da48d4469e44c6c23899a6c74d0c8344e9e17f3144d9644d8444e3a21e8e2aca32d522e3)
(k 8 16 0xbb1055589b21ccc25e765a527a6981294bb5585dda51149d0ec30cb2d6d246a2214e55a374f22439e36cba18b4a2287618d799a4c649d292a324670651c8729e8624e9b2949199a8c2c36928d2798887a94918fb4c28e8a69cb553daa21d87b0c4c519a68d8b524702b5887244f289b8c61926535aa1fc85246c27184899c4896a5594ad739cc247465a444258217562bb236419a671a9c23cbb64aac3c90a84a8432dae32d768ea94a694260ad6d25252544e22354e323eab938ec2352e4652229e44b5c98c75261229397c6f18287126b15d8449625d98648b25462626ba4e8eac45a57f49e6292b048eb154e2ecc11698da5a10b69184a349d1e5db255624e3492653d0b3b2764990b4910acb1231f56879196852923cac44ed1f74a2284a445db64895291922511226c13656a63))
(k 8 15 0xa10a3a39ae9394f3b12729e765151b14eab9cf6128d7c5394618a5fd854a750de739270514749d866b93650c93488b535cbb52aac5595a5a88f518852d54a276a52b89da94ce0b55595a9115a55a4c56a6c245d26ca95ae1769b2b45d936a528ea34389d9b2b9d7d5d5ac8fb54e393849ac4b51625aa8c5aaadce2aca52d45296b112348fa8d2e2d2469474328e5af5252947bf94757ed251a4f312d25191b1928a55c7d4e544a7dfcafa9f69444558915694628cad4d9254c51f5289126cb4a95af472beb59aa71957271562c536e71565296a47e22469469708ea134b16a35b4a224687d26d464c51f938b552a9f1e63))))))))
(k 8 13 0x53946892425194e91122c51222431d448e952479112b712244aad363a48ea2443a454ec107928ca725d0e498908e298a6c976c8a712b47512474f29b60ad46491216e55cc5b249d1319331608872eca329d229d0bf5588ccc5115a9314456e1224ad373160a646096a1d50545d76304bb3e8ab1591a5313aadc5195653ce32251f272be3a9574712b3aa5d8628e4bb0c90c9c1c592ac9b331488912ec938ec1a4d9289564c93c5dd4d1711a559332b4da84a492e5093f5589d11a5b9573346d364cd1b4fd6a1433117699a7f495058224a38932a18a826d4331143415268ab9)))))))))
(br 130
(br 137
(br 159
(br 157
(k 6 9 0x3645156e719a6305455dc5c6b8a36494530509569192dd76bd2c2488a2ded6528b236b8935d9314650956acc4251916f415d8c156992a9)
(br 165
(k 7 10 0x4f49eb0455623511d35d13a719815d582594a996ea37b159c0941ae888a46a38d2ba596a254d176094154da44c50d2cd354249ad753a54a8c869534dd3548d265193516ed716f6327b5559854a050d4dd76d9)
(br 173
(k 7 11 0x15924b4128a71cd45b9414d706cf162b2841ebd9b2fd76718b0d95671721aa2935496c235d551b3251b33549d165bc9ad849ad145bb8d7649c9aa4ec3222b78dd7ca08d725d57436c2193612aebb4e8d7324a0d563671cbc8d916c38b322cbb8b93546cbb6b85fa2c6793ebb19227d7645a8e4f53)
(br 69
(k 8 14 0x8d2c498a4e24e2e9f1664c52545d26b710dbb860c96bec31093255558ca8e352251a8a58cc9555b3230912b4c935d26618e34fd4c61a2e426a65859257d1728b5328298a32ad2c29885e99583a8b271a60c618c32bdbd1f135495b248d1f88a8298a4ce3aa86498234cb339d146b8ca39986122651cd67372c2a9a0498922369464d5b29d26284b8ee20d98baa691a4ce3b1dec262c1456ae0fa50a7c54a4c62919c6aae2b509454c1bdc8c54c5d22222a0b051536909504a9cc68a48c5496f35495b2bb21a2b57a47d6654d261675f5dd6f1b)
(k 8 14 0x36450b045894a50a044e942518a31269391aa1294ee40c34868d99aa5464935464b76c89128e12585538a9822b32734cb2a82b7a2af41d288d453a2c62a8485ea44c922ab13e98a424812aec1183112c51e2dcc5235429f1d2ac959699094698a585378cacc4d6e65fa7aac95113e58ad2ac9dcad74a1238d378c92f2dccf54e82a92d2b08d9a8a820bb6ccd52a2aa589424254a56b0c59d5e4bcbcb726e4b96e935e8d7554ad54d5f0ad2ec88d7e6ecf4bc932dd6611b5115a5950d5dd0449d4d2f2322ecada0add531b)))))
(br 154
(br 153
(k 6 10 0x43456dbd45048a3ede718914ec642a6e227ce9186716094557543291225089d17a4fca54560d641c4a160952748a930248c6d0d515b3512ee4b96e869c62b2c13668b41)
(k 8 13 0x1a4afe04badb545141c0adaa2b045baaa2dc6ca8b2f4dd7664874a834556aa4a0a322a6529d2c225ed9a8a822a55d8ca44439360e2408e7a8942872769b548c12a53a2bb815b44e92a548952a4aeaea41c08baabe41932b348d44b0a3e274a12a64b596cc3c24c8d2dd824c8772b460a6d424646d2d28cd7c9958848932d925298a82c12c4acaa2c95e848942e92628cac48ca82acb64acad2a8b252a39c8b163978a3a7b2c54ece5b8bd11b739baec609229b17a73d6d3f1514558945608a2b0460b66b20c12a68b73137514ee46d37516ce6ad81a9b66a215228b7f4fb05510c14f952a1948a12c4b4a8ac12a69b8c9a2a448f95e50a76623646ca5454d37609629f1826caa68327))
(br 169
(k 8 15 0x2b4bb1155d93165a2c87d2d1b0919ea6224682c50b18a98a25e98c2498a5e94d14589831524b1b3fd448da8a32ca3738c327c84a8ad739eae5455d15a5dc550f9bd0c8496287951515ae306aa0fe9f6589f2f6b2a469793e3f9dcad5d898d0d412a24595f4551c9c274186e9489b35118650d3ec193898ab2366a327a2945506370d2a292a7a2a27d294af9492746e82565291b294d454186aa42b63e48d3152d5d2628fd8e6e4dd23a789baecd713763979453a49eb644d8ee6b93b26d2e5466f298792f4ed7725ed72529799761d26978d95f544469314db9c5051a4da5cb1abaa8cde2ab329a52d579e856d5d3ba2897a874d5164f17)
(k 8 17 0x93a9699ca4a0aa450932133599235dba52250c5bccdb22674d504d92672954d44a596d60491aaac2a6854a7c94b0cb59334dd8691db491a884f92333a09511865bcce62c11224bd82b09374cea224537ac893a6751565b2266c1a08c998d1412254ba4c1a69615668a21f370a14e8bb2feaba5e9f6095333948a1244a913e8db06822a3152869bab31909f1835152e66284d714260a7cbb9b8bb9dca45449944561508b0c25226c88dc65094a55227c9baed833d1226095235c54a7cbb948d71169f18666ccf24cb730ebe284774f65e9daee6e4556755c5bcdec271d0460ae22844f976c194ac224493b06b23a4bfa4ec158683455ed742cb43988979fc649829155e9a2c35d2aae32ae8f9e85da353d4ec4f9cf37189509795a5822bb69536c32f102b88991fcb75ecc68a27a98b04d90c998d166610da6a74acd164f17))))
(br 145
(br 143
(k 7 15 0xa91535753f609424fee345153948c15c68b5527ea9d34b8a2250d244a6baab8b387a964255d9f9495562a14258d2529a2b5c27e874dc775e9354a8910ea56923371dd664653563b0c8baa6a4911284b1156c19f9454d5498a94999abc849526c9711634914329a2a94a9a922f6aea59822f5334d68b31)
(br 113
(k 8 14 0x55d5d524abcfc559763989d294a132c52d26ee2e6aba4446a85862cc90a7ca957cdc2bccb2bb57908abc84b3a98af595579f8992a4a1a4d0c4f8bb2fd5259a6e24446a84b1619374a54a293372ae86a92284a99bc84286ae9eca55f4527ea9a922cd3f54e86292a1c254a324b161854c843154254ca49faa69bc255f4f11a4855d52686157772366e4d448af4b31769c95a48aa55e244a126e952ccc7618a4a87094e52952cec31cb3a9a929982aca764a4462a844895eb1908bd223534842aca74895a4eb24528bda9a922be42b10a554d7aa4a667331)
(br 135
(k 6 11 0x911519aa8ad7294c312f5157e57e9e6b93b5154a324a530e1b49166516a651692294c386d0c1473958dae296c3a7c9454493ce5456b8b361885286d92a54b3d)
(br 139
(br 89
(k 7 14 0x123394856d1259cd8c2e73f8c8995b460932c52a66e2e67511a258e657a2ca1a1c2423632236864e5216b848a355e34d4352ceca4a1a5267b4509962809545976c59b9aea1a4462b1e72998b1286422c68b31)
(k 8 14 0x35c7d14249d5a8727a8c98a5151a23c9d436e6235359b898d1ccfa1abc4f64e5dc9f13ab1a194546a945297e24ab12845882320d2250dfdae4ec509f4234d67326291262a293b23cbf3594565abc2556250b5c4698a54a966e27ad71ae52cdcbfad8a2a7686a63612771913158952ad28b3d1525894abfa1aec579264f8a2e2c5f4754f9277f65909294a2e5ca2e2d7e28acb21aa2afe86d313e2558e2c5532b67b24a35ab69f5e8ad2857621449a747d14793a1c4dd3e4aabca56585e976a5c648d2b73513d93a6acb13115eca116a62bd3e3051b43418a532c48976d70af46531908fe3049f2c522263612b53da28afabd0d1e4fc9d2ca3d91b092122364e8726a46952af2957eab))
(k 8 15 0x13b5753f29ea287315691a8a7e284bd15246ceccbaecdc46a7eaeaa7432a629c86d0d0e1623b94f3750cd311eab48c9c1e4875391e698a123490ac5762648d434bd29e20e7e6713f9ba4a7d12b43558ab2344893ab10bd4893a50d0a9959b5c5e8a1cfc63d3c9fcdd561228f11e8b26a90a556250d3731c9ba2c95568954e8ad163554ada7b1cd72129d884aaab1a44d74e4ad199214d73e97cdd66c32861b24cacca7aa67e29f4735e429a945132d724235ea34f868a7945a1af4a7aa4a3ace7a35d4f928509325498351099a8b395ed74868d9272c1264a1598ab54cfca79ae5694728f3b35d4fb0a7253c54ceeba2768d2a68b21145a894590cd66eaf151152224d9b0a8a9cc855d11a619633f9b85ce4337436869294f28b3f5767aa5)))))
(br 141
(br 162
(k 8 14 0x69a6b612c232445b652230ca7abd833926a54cadcd5336cd4454983411ae528c92a55f211524ec5c5533f848a9204a110e6195ec1948ad2a69ae6c56aabb115a930e3a392226aaf56aa6824d460962d32ceaeab6b72a6aeab6b6af22cd4a2b55ea990c7c60873ee573b89734ece9b0893b04afd86720e963d753f4d42ee7e9aaa682057dcdd3352e6b29cf3f09135db260c36a215f732cea78b72a6baadaa37927621abb35ee76d15e326767395bb9d86433729e212ad53edaaaac229d664d5522e6a7adaaaaf4a9252b38f8a8db5550819096633d7b619b9214a5c6122b08b39165babd83392bea9c84a6aa75186d0c8492f51e72948c11272bd8264ce42a672d98b8a91835d45d8e3129ca52a934c5e8d759d0d51a9854a13690bb60ca5615467f3d)
(br 167
(br 159
(k 7 15 0x34ca0aac9088f9c7415e93312e4eade8f9c63359cb79c74b5993363b0c9c992336b334cab27256b0eeecf09caf4b3accc761863b0cd35b8b31537356c1f4a9b99868355dacaa99230e3216ebd16eb331ca992cec6389094f432a4a0c9d5635d2731d866ed9f53)
(br 169
(k 7 11 0x54ca4aec854d0d35e8bae14c524d8e54d04a68b792654abe724e6830d0e94355649d8667d0c9cae25a454b6682366c25a5712eb4114b4d58643250c1367022a67243d33ae8b8ce49da1e99d757a18a932829daa58f3d)
(k 8 13 0x1868ad554d0932acc39c8c3a8a9b191ae939394ed8725272488a960ae2a8cf42f52735c4bc97b0d2260abe72304a9a0860ce4afccd3716e67891af8aba3abca3b5cafa8f27a8c344ce32aa8a93067a1833d948a52be9da467215e88ce61a4ec32e6f9b27b8525e294bd61a769324e9daa58f5d0ada0947ae8a9a69418c8aba18a395ab332c49aae6e2bf37192b6a9aa1a6e4ce4b3b4d9435e5371a6a395a2a64a9bced4a4643051148ce49bc3c58942ad32586504b72de53cec534fac2cbc59d1dae284770ad619c655af42456250a5456841d1cad4e5c624d3620d56a904d8f6916798649acd5f21)))
(br 147
(k 8 13 0x1d232e723bcf4608579565394a913067218291204285865b9dea30d02bd23390c548d461a505399aa54538aeac6739b8a9a0e8620caed0d53658a1a3c4792ab1143a9a6aad122a5122a1618c11b48fa869169891056a45066745c449f45096254ea246456d4e834355af4295361f55616e9b1328b8faab418ab28325a999b151ada6f851227d61b1c22ea9a0e86245a634c2f5128ca0c1228927f19478c12f507434dd560e72ad075b21b434dd36a9)
(br 157
(k 8 15 0x14d90982c5155bdadab7282a9129599414a57a54b4c61856c852957cd49ca96a694b504a3d8551169424b4a46ceb0adb4d908b31c659abcc3166d79f82c6cebcada644cbb0d1c58d2c48d366b1914e71848c5cbd24d66122b3618b1284d9091b095b396b88b31c4996ea3acc324c19c9d317126539c6a94d84dc84d31d2509b35f136a952c94586ce5045ec64b2ec22ccc3af8a9b6d4642123519a88499274d445d9d254d06bb371825497b304d95a62e2a5519a8d30bd2a5826ce0435ee751a985bdecd3544b1976a3992c128294aa6bb3d0baaf73738ec20cbb0adb3738ea26acb694b69a698f59cb3af969584a6c844894b398b9555843056357ed3bd2d29ca425d6c2912ea8adb66a6549aa2e8d141748c971da4a8a833dae85991eb3afe932ec579564db9ca735ea743)
(br 107
(k 8 15 0x13f2328fa7ad322e5b83ed1d56265a62dd2fb9a0c27a46a44a53da2e45d4755842a64a15baccada964d4b7921addec9a97b672ccc79b8b2c95554f56f2ed1f9fb0c8f97f9f96f1f5564f62f5322ea98c354c90c5d22455512c2a8c872a22f3952d0c5b94b51d3f8c92f091aea7e34d51a9af4c70915e95a50ace7a0a12656eb327ec39b8b745d47090c7d5753a1c242ce7e244aea85415365e4fe6e4f5439495353555504bacd49fca5b254d4b4fd0d2969fc6456d0cb0abb37908244995e86caf4c79ecbd2916e97a8f37a89438adb49793d336c2b1eba2ad474be1a6056d272a8a44a1c543091a9d9a89ccdd434962e4953d47ea763)
(k 8 15 0xad4bcadaba2b6a74116e558af59cfc2bac7a6844ab497d7682576722ac578e6b39fc648b97a2ddc631cbdb182ecad326a32115f3f0e7174cb4db1ca0af5264e465b1ca0af4a895ba0c842dce629b6b45d5f3f59cdcaa824672b332e96a3ab617759ce54d5554756c9796ea3b1ece28e34e1eb4af456e5e9b90ebbb1624ca9b1b1eba2f449a3e53996c70d32a62ea3a528f89b2bd6397acea62ecab0e624d5eb39fcf43067228f419089ec5c9cd757a2dc2deee57aae7e47d3da9d0c9b8b7a19434dd2a47cbdcdd8e4855315aaaa733f5989cc649ccf4a0abe3f98b3711eb38a143a6f435e93d1231950c0918ccdea216691306730d2724dea24a52f536ce1d291324c1aeb1c2cd2e47d8f530974dcb75984893a649546f4a8d924d1f63841b6539454c15ecd6c6c3))))))
(br 135
(k 8 15 0x2b65255747ea73723f3d26e9789bc242ed6b9bd654fa9894a5ea12c696c314b6194b450c112f74d2493a9f2547ca29873da9b4c2968a17b214e64e54e127187186f57d1e3061a8b1599ba1a4866a951539b8c1868d99aa7c848d911ec142516434e3a5af4848b74591f48696b361d0c1e4c1275366985faec59a5345528b30a7d2c48a6d3ad9222a114f51566b113ec9296253514e61a53ca8cdea64e5299ab05873313d5292925f4304dd4cb38b8b33d9435b97b5945f8ba39c2463aca2e8e69b24239a95273726a99a4e54ca8d74a8d265e284c194cf57622e54d245b9271f2525268b3d698529624ba3cbf2b4954d40f75312e8b47a8a94af4c726a62a86b311f53d8e23cbf5e92959cf4ceb065452a2566a2b4a5638ad29445a857a42549564275432959cdd873b)
(br 139
(br 113
(k 8 12 0x264892844850250aa498a6ea9ab62a4a1a18a12a6767d13e44932509cc4c942236769ea728727a3167650e429c9734ee6e2f45ea64ab09922b115ea7c55a74ad07fa198aa1143a28c550e42b198a442851115a55b2ca9d266e08b42ab497a7456a449908b90a84a4a8a244a4a2e42b1988ada8e34d7634d5b2113790d145266e98c5533091a6a92526622a6862a64b399da6c17a914ee724f53f1114c952489433712250cc6124c562a5)
(br 105
(k 8 14 0x13121293a6227efaab43484865a4d6b2ad6567465d5e63611225493158865926abcc58345052936ab0b19c9829d98898b068b33048ce5216b8ab93a8b4b27e272d70b14a902cb1094888d52acc2ce669b559114c498df46bdbc55c919cd853a4853da2cec51d36b095a5953b32c90a7f735997e42521515ae4c61a5144eccb2ad5b318f9394bd334854522aa2db4a2e255fa4855c84608ab275633992898a729fa66ab18258d167a1233917aa28bd40957092a43989355d3b4d91f48b044e67693a8a49d3f157394554598ac68753)
(br 153
(k 7 10 0x4c4469dc9511a9f13aa527a8ca7613ec11438a9829d988b152458cc68a9b18a17aaba194a32d5e274c14d8af294a9a6e764c68ab30c559d96a19459b9370ad98d0d224c54a4653d18258a93454ec306a63053e5153758cc536bb)
(k 8 12 0x4dca9d65154e4525152ff5d4e66e5752f4f539a9c245cea655909456d248452a324dda47497b7b9c90d16960d8449d4eaf310a6cc460df50d558cf2ec5d9ccb2a0ea72704ecc55a2933732ab499f31b0893a2cbd5fa7b452724dca4dc5554e61250d539382be87374f68b4b15a272b15948d4989d204bd1577d4dc2b6429cd8456a7b45a18775b456aaa24e7343272c549ea64e5664dc5fa6e7317e4789b4f44ec94a2a2b37c188f26c9bafec6930916292152d3f4e6322bc9126e6ab318a3156d9b96d316629ed4cb09562b6a62bab1d84aed4e122ad5393a2a2b5614f68a4c5192b5619cd0d773b))))
(br 143
(br 153
(k 7 13 0x2b298b0441d542752a63b2490a8a60ab456a1a365195e94f4ed631e4d32752a365195985096256b049d156d3938b3486629112f4b96e9394f515311279dd8d22649414c6aa4eccb56abc5153158d22aa95aa5)
(br 113
(k 7 11 0x4ec25d225688d276a963d4c4195b492a6618872963a906afa38870f2c315250abd5a4dc9ba9eaf15ac34ed3148c84639470a957ab4a5a76a1a46434508bb58aba6e4bd4c90963435594f4c490b0e96244af2949ab0e773f089285865792315)
(br 105
(k 7 12 0x1232145456926678cfbda2c48526cb1ae67a5e13556a2d875b0ea2134f0a735e82894f522425352cd2156aac9093aa2aaa4fd7b28d4518254c855a27494aad45a39092a7212434548cec55ea6060d057b53938304a92c6a6ad0ada9a46425252714956c868a2f4b38a97b56c90aae7f430ab2cea6a4855d4d0d938910aba98a9a2ab4a9a8a62caf55d1e4248461b067f4b)
(k 8 12 0x5157a63c9c46592a391956c848c95393921629272be6a242c529217aab31e7f191926b92a156a9a8a9115ead5e8a52b58f271538aa4e1cd4f9f8ada2cd5873b0c151515a98a9b25471024a916ad90a6a3054586921515155981aeab44b24648c12471a56545b8ab49b91e2b5564853f9aa5422d5652942455451625097160c855a504c128506504b4ab321282a2a7b0926f1948af45159208b64c85230d15a4888ca466e284b10fe916b8c15bacd8743))))
(k 6 9 0xa797ec302850647af486a55874326ea194326ab9aa65fcdc90a6a9b5dcec4345da8f21a59534d67613f2143686cb)))))))
(br 132
(br 137
(br 159
(br 84
(k 7 13 0x45c4b91ecf106b712145a7c4ec85a0a7a13ec5254a5909735953b29e5b25ab9a7721a2897ae6af28a9ed942468f2050a52af53b48aeca08aad053d634da2c2206e2a893cbd29a8da5f41a294d5b4bd29b4190890e2d5b4eeae33c97a4690a76bb48a4ca0a7a634da5952d4ee8aab92b2b64233d22b30bba999e2dc5bd4ccfa0849d44a122e462dd2b56d510b95dab741978bb2b676a3)
(br 91
(k 7 11 0xcf50433d6615ccf51cbcafaa68b94145cd695d2c24295618952f52653456d4c56cbd671b0d68fa9a889415351754d661ad1f51941514d928c4466290a3f7b52d1b49a2c8b9114f9b2254ad12a9f27a969d26ca964245c8ba2c5094abd27e8a28abd27d46bb12b4a92b458bb5e92b2b5673b)
(br 70
(k 6 9 0x14519e97d04a09234ed164acac2ee7a24cbba2c5c316da9e88117e2b55e51a2e8b2115e1772fb295b4aeae5753d88a7ca0a5e8b9454f58a45d2fa18abc8d2fa8a32b3)
(br 161
(k 7 12 0xb8dec53cad2feaa3168a54ea2cb52c93a322fd8abb2caa993e0c14fa2ca14989f0e22bca562a2c75285762b53d465671726eb38932ce2e45d5330e4e13e61a54d58cd3427d9256ac62b4bf2cf9b35d635d8c1546b72f)
(k 8 14 0x2b4d69f38c528de678a54382dda4a7a569ea45214faec5294d29b534bcc627ce2c329a61a4633d5b246bb4f896a7b5b97a8ca08993249d318e2282bd2829f0b9a0ace2a0c6bd264c9283151924ce552a4b56d2e2a0d35ab191965997628b7130646575772aab2c8ccf1af53a09459d95348d174ec29683897497128d6926227cb3a0d54479724c6a76526e244a3478a35ccf6222bea999f414ee364451724661dec8b95f54e82cb4ad5b1933bab82657a4a93e2fd6731262a10a35e92a2ed3e59d04c197b1497a765052f21a5993e5715a5c9071622d21434aba229faf86bc8d2f41867accad2fd321c427cb348946172b3abc54a6a7aae8a355e2acaa563229a91b0c5eb3d534bcc6946b4a429f938b2d4c5caeeaf8bd2cd9ea9d04abc8d3b28a4a93e59cbd8b51)))))
(br 149
(br 157
(k 8 13 0x16f575451c6ad8b75d89128c62ec2bf8a997d174ad3166518c19768b13a9526ec199eb35b859b3c5068a36e84d58b35d91767dd467a653628caba2c9525eb36295d4846aaca9795b450b7ae95d9ba9f414f5537b1611aa61d665a2e298ab357b2c644dcb396ebb56d160ee4bb0d2321cb74a89b972c5464b75e85d9c75d5bd5754d7c28d5257d4f4b9230bd6597e5bd667b16f53d5359b3cbd89d459a6c39b96561c5dd7cb0abeb9aa7371532f1c74f5b8b730c685864e8c3a9dbc4a952e30d361d6eaf51)
(br 160
(k 8 14 0x16b13e5ad52cf19e5d57b530a3484952f762355755972e2f55a2ec51a1a2852a5497baf30671a5d6e16f0d25aa912d52aeab2af59e12e5b9aea3165b39af7b0ee4b9af9f49c5952e5b9836bd8d3f5f16eaf99e30c9f17656966cf65867b2c67dcd42145c1976c333c54d66b76c8a929495314564a92feda2fe7b755157b370baaf4cb2b3652e6adabf8d67c94abe5ea8cd9ae975596c62e6bd32cd919e5ed968a32c5cdd54517365a8cbc51a6e0a35ea1e5e4342b50e57d4b34cee2a52f6749c3d9764d92f376795f4bd532a2c1a5eafaa767223370d567aa7274f9654442e56633d465daf428d454bcb459b656f4f)
(br 158
(k 7 12 0x13f530bda9d5c678635adbf594b7d4d3f5f0f62beacd74952a51a2f4a938c59ae6ca1fc91515574f89116ed951557a9c5c4c87b5b99e14259d74a92dccf469570a95dadccfa99572f4b3618a118aa294abd2becb17da294aaad5d3f290a5196a118a50a8d7a1433716f1b4a95712260942595737d2af3759854ce6949515cdf428d735f0cbd656fab8a165cdd3e2e5532f)
(br 162
(k 7 14 0x1425eb5d4f0c3438a306592257519aeb32e2dca7d3254cc35ed5c264bdabae73729e659b22949f354b72d6c32db53abca45b9966c8b0887265425ec3c6456d5edf6ca196698992f4d6146bd3fe5c91a6e616fb6fab8991838916f6156428d6ebd123b0982a9b9cbc6c8a1304b7b4c50b14b796848e442dd7b315c4c4af7612faa5db6ca11ad326cb2b8c54f12b6dbc4dd6eaf17)
(k 8 13 0x5ad5f9497191d74afd855912db09214b6ba4a6b35304b9029f3f9966c95fab9578a91796d54acabe2cc599ec2751659b0c88aae4ea7e4632c5ed5c659b35d1b2beab36d97871d5d73446a613f5f165abc8d531150d9b797f655e91b54c9d4acbe63510bda98cfaf8a304393f5bafb5c556df57919595562e1ab6155c55d4a55d8a2cf576ad746c996abd56534b09fab99e4a523af84fc45531572f5114fc8e6e55cbed75592f665aae444cb366ba2cd67316dab2d465f4f)))))
(br 169
(br 89
(k 8 16 0x9b94d595ae55ee287aab430f6485168da76b70914292aa92eab2a2b512823046bd06864dcabcbea217622dae87d0cc2b2ab2a2b51b099414493564619ae8d26e979fea210a519ecaaa1e8b46d6e35442e1597549dc4dd8a21e7725d3754a864bd375acaaa1f1b21f3b5bd3c5454318b2912e9bcbca19534d8784aadc5ca34a96b85b4f645a36b712ec52a498d46c62b37b254a922e5ba6ec5122a0d0eab3d17632c87b5c65a77572764eccbabcdccfaaf17a18a5997376041cccb9bcec65d5ea21331b4ec8b5b83148c8da774f54ab42566e22296cdd7618aa6c852d18b2919e61aa2509832f8788bcc487cbc62c852213b55e6f7b16e7316f4f5685cb9c62a87172dcab8bb8894396cdd3e9b)
(br 139
(k 7 12 0x1556295246abc11e894f58a9f33c3d8e61dcad4eadc5b8b71728b4fb8c11f3d3054227d4a27a9f57a4e22d1f14a56a4e86cb0fe58d0651454c85922bcb919ea948848916b912d64972a9192aaabcad92d1ecfe49b04b74f89edcc6099757262a1ced5a9b29a97a864f5b24f70252d4d4f6225a4d91526296f4596898a5f4d13671d15434f6ca22c952a4a2adcc550e76bb)
(br 94
(k 8 13 0x5444f52eaba6ec526e6bd0c615435655b2713735c4493250922976289f3f89f35d52255154a51b23645c342f8ee735ba4c9ea9e1ae913fa4e5288926f3d53c52c8bafaa27f50ca7c9d3e515511af4349d5acb1273997249d714889129f71122c94f9731dd4f2b73d8794f4f6c649ca956a8caface59d5225261a475f4bdae2854325b5f29e9eb1496a76a99b835d869793e77141678774fd3c3f952ad9389f53c3169e568932915a6b84aa84ef1b0eeb0945a7c34b0a9e9e8ee569cd6ebb)
(k 8 14 0x2af31514ab9619889f554bba1ca460943988c8ab2a130531a2cbc55d82b8aa22c7611616ab065e2e29b2aeb7988c116f31a28e74dc60ade874d0cb63ebe8fa9e536ae53d579191f16e65937579b95798d044f992609592049f5684faecb73244f902c11269196e4f8e958502ad1926b8bb67aa50a276ad32cb727656952bb27ab0b244ed4254e552a1369ec3c9eab4cf32c2dd274593e4a9524b53dca91bbaaed4a12691a7626d6e8b171a094f9195d9da54cb896cddc649cb74da9e5bcc943cd79ea7c4f99e9daa58a50454cb46295a276bb2dd5229e9f60d74a189130662b0d35aa5d56d5445489f57b9c43d22648738ef295353e27ca91967756d5c5495a32ccf27c66748ad51a5c2b5162ecad5492d4fadc2a6e644a7a30d2327cb756b5e8b21))))
(br 139
(br 162
(k 8 14 0x16b56c8b52c9b09b739b2a18c59d89b9884dacec69125a738a535523551964bc8d49877204a94db2450cb7235664bc8d49996d72ae166a91969b738d955d9b39d1a4ec9b978a6d5d3b6aab4549294d88d2a52350f7265d9f5bc932d64dd8cadac7234bc9ed2e5a4c52fb285693671ca52d2fe3b97331192aacf52faba7ca1a5e4bd965e8b71028d6c84f9ab374bd4b968a1c8d2d31ab1cbeca4f58325e9b2dc2cd5248942d325ec5169979aab2d0e76bb)
(k 8 14 0xc2c44e7575690feb4cb4b4a3ec689bb7cc4b18e34649bad891486be2e6d5556ae58c486475f56c38d3e26d9357968bbb126ada4bdad248d766e24557284aead2b1d84ba9aac197d34aa9ae908bb6c8c919355ab82469abb252354c5bc94db7dc496a336314dbd922b4d566f4b0bb5c4d5584acac36d909595856d9496d2b75d2c36598961aa94b574b291fcfb1a7f2c260da5212c26a97291a6d0c98a9ab294d648d54c4979ab4d56852d234d18a5c6875d5957653469cc6ab3b2ea2354a4a9435d8add5caca9b3750d3e3149512aba89f62dfd92075ba92a62cdcb926ea1a3dae52c3d9a6c1d745caf67f1829892a52da43daca4693e91166488956495a13cb74fd5eab3d))
(br 144
(br 166
(k 8 11 0x112ad286938fe27d6ec12465ba7667aa4a1a1a4ee367190d38ca0c6d0b75112489524f5924349ea76e30e79dc6eea1364fb2471a848daa72a950c327c47ab51249c9f2b49d88f9ec3d42102bb27d5223d0d1531b48a949694f679869d93b4b89b1825faa5ce2875f6b89b1cea9ab94355c5199f4f4ed6f4513e568816088533a1efb25925aa2a77a9276a0c649d9a63dd85521cf415153b1525928a9dea5614c522d5)
(br 157
(k 7 11 0x35ab8d855908b62a86c92eeb396ebb14a5e8d5548a5315422c3753545ec3d2230aa52c287dd454b555a57c5beeab096f57e873759c54916b75dd745f6ea60ac214b7f56861cdc54add760eb7531446ce3ba95ab0a55933d116544c5598529525997b7148851975545525ee453d585922a25496ec89d3411025e966c30b754922d55687722cb319eafd9c5eadd7745)
(k 8 14 0xa1a7cc92b4b68f6a919e22cb35b8b5aaf3725b43142549833d4fb142a65a2a6bad52861429f968ad2ec54a7e7aa51aa55d8650d4f25cd755d3e2af5f2af6b5b8a9284c92869f73d1455c4f9774fb685865ab8a7cbba58b5a7cd79ec44175256c36d157c1937b88bbafd76865b494ab75da589bd769e12a5c58b6d0d7b0d7439d57b6abb434c6a239cd70bdb9cdc3d96fa5ad64a4bdad92930ce765d5e8b230912266e5c5824b5924a51b19f375491b324a94a89eab496aed71529294dcafaecb6dc4d713742b244dee23259e3048b2a50d46d37aff14bb96e5c59e91ed58a29ecf29ebd57c679af3d1aeb8d74aeabea7c6c4f9573a9714ab8eea152856357d15e5d95a608bb35c91ab5535d19254cb5aa2a2accdca5d7c4f8b75685ea5ba9644a1648b75dd3c489855fd5a2bf85435926bd5e8b41)))
(br 94
(k 8 16 0x9bd14b997eb0cc4305312cacad8559a2cbc3065e5c45fd466e48d2f4de86594b0ae65fd16634d0c1205154298a2854b292ae52885629518a850ec72f4c6ca55c2e6c65dcbc4997f3129a7498337a2d04a6a222ee761af2f55d4f23ec21eccb27abb14a0d47749d2abad34366a32313d5dcec288b74997fa197e27c8fb5cb9a766c98254aef0a5453dba98b419b85bb5d71167630c13f8da15a60d054d4453b48e349ec3e361b2c1204d2a944cb14a7a76a8c5652122ad116a5a7c4f95a4552287a8c31522b35c9291772f48cb0982cd8774f49e90487b797e306b2d31724c69a979712ee7743102499294bd464ed76a91d2c514d9889f2ee8260ade8b5d)
(k 8 14 0x14315b32eae13ec12845cee2afd466f45143af89fabcc4a8ad6546ae52d51988c90cbb48feab9469f2ec39d854d97ea7957b0d568729131a1a9e5acb9aae9b1224fd8c65946409525acbda6ccb3b93eacb24b0a62d70a927d0ebba2cbc4a94a555822dee215752e1575a88952942ecafc6edeb4ac6aed84b19aac197951054dcec2325832fa2860a2497a529b2fd4f25f61a186b9fc35ebe97a8cb284dabdaa912bec7ae627cc973d14b19926bd5e634d15fa186ad7e9639e9e1926badeae53c4f95b5af6e628a957d5e4618b6931b5710e67a9b452ce5baec28eba316d2a28cbabb5c50aca2cdceab99763978892fc648b34893ee70ee13ea14d97ecb0cf5355fbdacf730b72ccd3b59362fd97579b85fd8c6bac6a5a87674dcb2d7c2dd9250d3e6bd5e6341)))))))
(br 141
(br 158
(br 84
(k 8 14 0x4eca0c7c43b9c73b2225f123a6422bce74ecbdb093ba892f24cbd4ec7397b2117b6111f4ecd2c1544ab451a6598d34387b648d35e93254c47c5d2f22e5e8bb63ced26c510f253455d9a62656654c9350c8ba56d32b89334c9b2cd1e51d4d4ad3f2ca9dc5dc61b4a8a76911fcc2c842bcc74555a142b54d9092f4eea218eaba08c9244a12a695856ced4d63d076a504a1cc8b2a4caf156a139c5058f3bb0a5410a871769538895a1ce9255224bd4da8862dec8928ea6d3e4217b2b112a7b0a62c8682a5)
(br 74
(k 8 14 0x9d9c6659575d1566d0daa88ad909e4288e28515624c393254156830a323fd0d275e8419557552b644ed5a2ab4155895a2eab29d921a541143318ea4ecf68baccba906ab2ba4bd0aaf5e8b0cad170e32122e909549caa269a4ea1a2f5d52a445b88562862c5d3f2ea36b1d2b15a9caf45bc443f8da6c9c6c24ad532577557485a89691fcc73643cd746d2568598a644c8a1aad7a0e4992a695871c292baad055a24e69a4448d742de22a09554a892762dcd3a68b729556126bb2bcab1c6b78b82c8f248dd55d5e8d3234b7599470d35e93243cbc5b9671722e65aae56a1)
(br 94
(k 8 15 0x2dd4334d1150493a868ca44a9d441fc971b4698fe7950972242794485595e59b4d4349d225445595e5996e3fac34310e44932d349d0b751120da42abd222cd3218448dd55d090dd511585866d50b14ae9615d55d628d91a6c12f76150459a450b651d2439113c8b92a83cd4ca1c5c544f243cac2dd43a3a5721ba92121c5517669996792421dccb3c94143a46ba364992448942a944bd1798a424eec22ed424a53ba1aa228490acc52aad6e27691224c1285a745)
(k 8 14 0x176a10bb4dae462a4ea524e69ab41333769936af095a6ea129576498734d8a571adc315111c659c28b72acda2cb734dd4543c52a624898369ae8ad284648c92850b7505ba15822154211ac956d14234912255e5b94e24d42c51365b98a65a964233c4a5425295ac32dea1d1c61936b70a16b9272dd0651d4eab95a2c2875d5c93b648539575db2999286a8e143aa4e504c15baa2a1d76aa1124b932b709149a9d8a1232118b852da5b98aa1d768a123212ba90a1c909e54ac722251c24d8bad3692b4ef0a45c5458f3bae8474d758ea6266565467f850a72dea69fa4c54541c293baeba65e45c932f63988b8518550e562e4992862e24cab9f9b45953b5b956314b92862ea19275d35849a441cd6e558934894546b04baa8aad1b21439dba522a508d4294728ee952a8642b3))))
(br 74
(br 144
(k 8 13 0xb8b2b615454128eb8aa37514f52e6e294c565464b2a62a3553a1a56296a7e14a7dd6824aea31d1895c6869f854a14afaa775306af97ac5a0840dd51d5c595a8a636d153488a9dc8bd122a934848a94d54088d54d924dd2b2a72fc492b48d1708d1dd699ba9e98a3f3bb88770512447154b5454d0a389d2c51ce35cee46aa775a0850cae235d1524da7ea099554d3f504e3a186111e775a6322d2a9d0c50adc5292250b4ca9aa63e324a5356634d)
(br 151
(k 7 13 0x89266225d51d596c3392c25a5618a9532948fb14d5296a99d24ce544dc46ba54c5b98b3fb68bd1696296f3f4ecae8b7b1d3ecb312ba9f8a72a6b329ec79895d9b9110915998669af48aa62a132cd995d4448ad247d8e36ebd98f832f55f868b2abb110b7619dc8d95862b2cb39fd04489b25ea2e54d6620d5f2658e5959527f1932ab2cc6c24dc54d8f31a890d4fe834d)
(br 165
(k 6 13 0x4754748d2b2628fa575345c9fa829ba62598a9a15755757a8bda422d5673a4e3b8c39591fa9a2e554a9a2f751668b9b49dd8864aacb30ad42ababd45ed2912a65ea570f11f4dd19a6a624ae82d9)
(k 8 13 0x9b961a1a764546d8ed5448ce44568e9da23510bd3162e2db5391965575559dcc450d2bae93f1872b18e54d76ca3644995256b1eaa5758b411378e951a389cd469a2761cf372771fa089120511a6b1c504c743e6e12263d063ebdae82ef439da4f1d11d59571246864466f395362e17b4117b390cb9cc342aaad17b27a0c7ea60899cc451d1b2456a28ed1c5d97a17aad1226ca946ca858617a6c9d4bd98e6cd448f97a8b285562a4c92856f4195dd49c848ce4499694e6a6aacc62e26f5113744933391873188848d955d0bbb2911aecc498d56762c248d0d371619ba5755257518e91920486a7293d45610c39bc445b98634e2e365655e96657c9963cc69b67))))
(br 165
(br 94
(k 7 10 0x1514a4b49b341087a690faea94be9314e4c2d06da625613a569252a8c3ebac529a9ca83752ba4669a4ae829cd942ad522949daeca0a42b314249b0d8a2acb35b94763d3b5cc4aea72f131579ac95a1da64a68745)
(br 89
(k 7 9 0x51d1728f2b2d26ccfc8ba56a98c5594d95a67ee91321ecc39592b47ea65a4d99f85dd35170c63dcad3f35917262994edd32f14260952282a6aa5aa11ac12768ba44a9628912a453ebae9529734ee8b21)
(k 8 15 0x51c558e326c9f8f59c506d26ccfd531475d972558ab1364fc7ace14ad8a44d99faa6812629c94db39693667e32ea6771265b941749274754750523439232dcf28b043b0cd397abea9a8e156e91863656e7910f515868745cac57956508c128465a94ee2b4a115ad514e325565093b56d1465a9502324a116ead0ad5bd1460922d5145489265b94e4d942c5077619564d996a545c844d93965862a4c4e4eed39b865d4c55a0ca2b4e561964d9568b1763a52155a0687171126b8c9315174ac6a8a147d8a52ec5224ace326e1e505170a52c2a0a16ca5cc94a14c550cae8a324cf282435232774faea9ad51ce536e69dd148f8f647526c529642a9)))
(br 144
(br 82
(k 7 15 0x53d53610b74bee62e36159ca3d7e7673d14af95e2eee6659cf5d136449521c485534d548c342be86629531f2ba2861a116a1b0cac2b69a26cad4ad421fc713152331286a094750551869511fd4331459a6c6297aa9a2943544c50893f9165528685166afaa2a198a910896297aa9aeba426ccb868cb8f8ad9888334d4395a1c1968fa877928785436ba27f0da6856d745092256d366279)
(br 98
(k 7 11 0x28f6128f5130b410b32a686b4a822a6a31d143b0aa26866236b8d075c2b6a8536b75a0db4afa4632d234a6a2a9a864dca1aec54b267647c2457659986bd23f3ba38adcbd3757c5ed1e835d15e2857a2f5532f32f3128ea82b7b995351e3e47c5dd0e7745)
(br 162
(k 8 15 0x29c49902448fa2451aab112b70a74891ac91222ccb73eaf43f93654e86364c1389123651f46ab4648b32ae3e23d1f50e7624cab5e9cea911a17753235560694da4457a35920fe7d2257a0fe4da04712562be868fa355a6516e579925e943112712349da055a26c8d1b45baf487a566b9dc81508e71c7434ac7188355c7d524513b4d8ab11aaf2ce861dcb35b89b2dc48a348150846a2c46acc8fa055a26cb0a6281648a8a867f2dd7a2b66b9925edcce70bda1cec24d5633d671f54a14b99ce56e3e9589ddfe8615b53d531f50f2214f54c7d43bc8912b662d5)
(k 8 12 0x176812cc22556578a115689698a13f8895baf4284c25054d6c94d3cab4a695ac912b5b9365fd69a19415447f26c59add422a234acc4d96e8b1363892ba8a055a2848b648c935d955fc77166cf548c92a50d2876d28e51d53a18a9d0e775d0c991a864ae8e17aa1d76764ad1997d444651f97a774d25622c50a055a22d925b57a6d45ea055341baa144091a50429d0226d1b5d535821a6468fea713b50531535829b23e8ea9aad4889dd3c9dd0cbea3a4ecada57a9256a1e4471aed0457943739439dd44a1a3247d194294356d3552d5))))
(br 151
(br 84
(k 6 9 0xa74648bcdc2457a50cac8c91d53a6e2f5538f88fa9e56d32568c9265086b8f9452455e9dacc53d26579422bca1a08a139d3b9b8c757632286569b)
(k 8 14 0x142d31421f55ecb0995b9722655e50a6c4e94a508a1618a2a72a6d4cc314e934d8a7122a5659dc2943aa9aa15d97229cb960a0447d5a528a529d76574ada56c354c831375b9371e5295394a934d84e51d49a9cad1263c90ea565b1c988a50a5b9cc596536b624cd356d4d9b86c9974595c5c4994a1fd422854e54d2324cad08762a844890d93a959624caf106a50874b97693a858615a9723e286566b0a54bb2c435538f8c395a0da6bd30a304912644893226526bdae95b6b46312250aec48a961a1275d2f4adc351fa99290a14db3c9494a99959311724cc652b9f84ed4a4cb4c8d14514a4ccc541aeb14058c65d94a9b13b266bb51748bd505471774d277671394ca9a26d8e2b49718a99284935ed74a6ab7170a15b98a4d8cf2f6822f6a226e8f2b18a8693b264853163295cfcd6b3))
(br 67
(k 7 12 0x23b4351c91d045053b6393b5ed745d8ad2ad8e50d7a54cfc13739a189b98c5c2ae828e855d0e2e34cc3a3caca38739867724e8ba68e32769b11a4ed3abb29e8f893a1adc4eccba1ab4a1926a563894a4e24e76c74fd521394edc674d0c2048ba1ab69dcc62e50c9332cd315a50b0d7a51469adc444a156dc6a19a7472228e850cfd5ba3b0e5767)
(k 8 12 0x143514a29554e6871d273471374e68aaad04a3955516776728218b4126230e873b6392727293d1d112873b5ed749ca3e1566193949b1c9ca76b328a9caf68624d43286b32f6635313b24e24e2b43aa859d4d474dc2cd265288b5597b439c89dd54b284dd96bb4398c5c2f4a55d8bd31d864648ba3b4308953e8aa9558c52a51950c54a32a1eb48ca87bb59d673f16651ea614b31555398b852936569434147433adea1d1d8615f63a6e4bd04afc74a1c5c6394354485444a1599525ed1d572b)))))))
(br 135
(br 113
(k 8 15 0x1495151f27a525374f6f64ded64dd3d4dd8c9c88b8f89b2ec2ecf3591365da566e2551f152bbd1c908f24a8a964e8ea7a6c45929485377b11a649865252d4faee7b530bf919864f53e0875fc8c439874754ef625a47e729ba2ed610290aa72d22ea117260943495d89093e61d1c90a7b1724e4865b4d4dd0cb596b6189ea7ebe514b2afca4a544facb590b3a86aba349fac89fafcf62e2be4ca7c4ac5ea65154929290a54a198e5394f30eaebf9193d27b1f2aa9b959a295f9ed5ca28c39ea86532b0abe249f5967a9b937a192b49d376794327b2baf8c726cb3137bb936a7a7c4dd3693b3c4a5214da9e93a982e73d90a6ea155c90aa72d19e9ea5a9cd268e52421d165dd0c9592b90a54a1afe475b24e94a72a98d513750ec2a8aba54d479eb149ea554590894b0d5f12961d4c50aaf239591d54cabc8e934b)
(br 145
(k 8 13 0x2a4d3add35471616bd140fe936b97e4ee9e515a62f6c55b551598629a6afcb53924eafced460b3adcbe1b4917631cbd518bb254a3478d3112a3539732974f5988b2ed7e2b456a9c49b5cbf17ed30be399ae24e764ed4ba7acca298e2fe1a584ad2fe922ec8ba9a8dd343186292bf25566143638a15ed74a5d4cb8a2250d25471f15a2fcc1538a74f84aa5e52e2e8707b5fb1c4eb5c6b848a346bcbd0e234a93d88753d3ea75d92112a265ae2554e632a646a429792a6f053a347fa895729d527b09553aae9f5995711ac721d862fd4f4ec77132619513db5c6291a4b53b54b1c1ecaba7d2f3b8a1b1d06870992d8ee5e93b678f61772f43a9d472b)
(br 149
(br 97
(k 7 11 0x171564b2ab383272546936b166526e2254c55ed4c43a9228b6555d4942895295b257ccf21c97508832fc3dacd7b2f17a5b555ab8bd9c857d4a6a95762d74a9d5696142c507950a95559e957a2ca4116ad12aa124eaba8cd6204954d91f5f94346435a3eb74dd5725d673b)
(br 89
(k 8 12 0x5952909fac89db2894acb4b13f3d358b29aa4698c7b5f8631eca4dc5594ac5c67ab650d2a14eb72b69f8886793ea394d4c316ca1cc9b2b6b29464bcb93d1824ec44d913267d243daf4c613e7317c4fa6d761425ed145eb165227c48932631ec51886538e64b2a254a865f0962dca93dd8ca498a4ca6d4b2f17a5286b2545d98e2e18eab94f51464f6544556af7b147392af65678398fa5cb566b27a90946cf1464ac7c2365e909464aa9d6f3b)
(k 8 15 0x7f26c5eb3c51cbc5393b5f97a60a1c356a6a292f54e6e2954594adcb3a9e4bcb73054e21d114a4ee305369f10e5ada613695a98a1106bd526862849d0c1286a6b7146cf14fa99469f888a3146359065f94e29f666b9cc2f4f66797c4f511429455ea928706cd0ca3318a350ed616fb71947fa9a6e5e1425157b53142d328e524bca2d94d52cad30735b9271ccd3458b74d8aaadd4f5308b5f8b74d94f430f631c9b4395333c8793893a327b538a15ba8e76bb)))
(br 157
(k 8 14 0x4752f49c6395228abd5397e59d0c4994e5ccb324d52244a74d893129526baaaded8a515294bea229b539384d9bc9315a4dade873729a2cc938ba9319286d68b3bb9ce50e2e18aa8cdd5b53c5391f43a988bd4ce75952f445611ce96a4e97d0eba26e5f91e9323aa8a32b3172a32a2afd4e933d0a1d8559969619ea9a22cb3a28a2d0c3b9664dcde2e0c73747d3d17118d4d9bc5c9ea6ebdae8a291ea1ab6a7cf44a89b8b9522dd4f598b35ecdc23d7a59c7ea62c28f12a6154a62aab3711e8fa7a5566f532a345a4b4c15b1f479365f8bf50d1f409372fca9c7d2a11e246868cc7c4dcdd8e50c62a32a18959ba3ca4afd7a12a5fded1f2a33d27b4346566c3)
(k 8 12 0x514abce497a724be1b4947c62d730eeb3bd8bdad72115ae928e95458a7cb4bca8ea8d2496a5f735d86294b211772f255364451f4b6b73723e6ba9e1673723e1fca733e6ea3e2d1611f8b4d8d72e6a4a5b3753d764a52d4beb73d13d4e5378babe1ae43a4ebb16586adea2a6e9b2935b97937a38b095aa794523e7abb1ae93a2c4de92aba5a379269ba99394dc9ba7b211164db1cc1aa6b31365da9652f061365fc350e52ebe5ecbcb897a8f97e5c4bd2f96647cbf17cb3b495f5c44797abbc9d1c90890ded3616141cbd194dd3d5d84d97e6aaa7274ded6544c14bd372f521a5d358743)))))
(br 145
(br 113
(br 165
(k 7 13 0x2a686a43472432713baba4ea397749d3be08ec538915168e11a8712ac353eae2a545314959091f1264fd5e1a21a79256a6304b9a495457d27bd8954884a98b47909212cca3c34465872babe9c51c4389f25586a7d5e560ca8728ebf314a3b0e1a5149531642890da25479488d51aa95316433f)
(br 74
(k 7 11 0x24ec5324c30c3bd9b45251749f1a1cd2721cc3bd9fc4dca751e56869555362e910915294947d5a0ee8724d52c72a29690da6a8227ca0ab6935707b549411c4da2a4fe4ac54b24adabafc439265593e4dd5a14ec926e95ab5220b235ab5121ec8721a6aa34ab24d522ecc932b0d2bb374ad4321)
(br 144
(k 7 12 0x234ad15ea90af24eba55e9a91057d0d2b32449ab4a191a93a86ea7528664922548ad28464aa70a50cc92c2a8a92a6a5aa92c2a8a92a69792ce6e50cb395ab440992a1baa144752216624c8745a455e16657a44894f89f54857a7c57922a950b1446863a355a234ad64857dcc1dae69fd5d3b4882290aad4488b0da9f1dc46a14c550859d5cabc34a7a7e1f6af43337490abb9aaea4cdd5345)
(k 8 12 0x24c8ad944695355314548f2a5152638aece6f66d24e7f362474b91c6e225aa4e4cafdeec22a4d3a0949a8d148b9174fd9221d5b57127576f62349924c4c91254a958e53cfe57d472bf7b5be8a574a7986544b32b21a69e56c9256adabe442350e52947276a3cc51950d378b94551e1a2b50d14ac7132b311a4c902a8aa69257cafa9ec751d371566ad9322cf66188756d5e579f141bd9174dcb7a4f8d26eafdecfe24c56c54c529221e56a5638a49932b282adab85496663d1d571435e55560ac3174342657160d268b75))))
(br 139
(k 8 16 0x294d30d720c8a15eee34ca9a98f62153e5253946aac8c89155da65496d5558a4e53f2c2a9d5e86b312b15eca6a8f6304429c51112681468d9163b0943b8931cf931c892bbad14529fd764652765846926ad2a43fa95a650d6526ea3a875553462a3229552292c728e7f1524cd151b6313b959434655b572d65da7674cfd66bf0bd558bd34cc5599392e281444aaa44a996355e9296aab61157a4a5aa6a86ea2a4b09c42ad3331444cfaea815fa5451e9aae8a6ba6865b454abab6c6692284d52bab6b143f9a6968a1aea9455ec234d5a5fd16624ed4957d5b0ee5f9ae3159633d532355631566525a75d153aea92a2db66f21091579ae2fe562fe865c5554e52b6591932caaa92d756caaa734319f2f8bfb19ae2350f2b5588cd0c43cad764642a97a6bcac50cfeabba52112bbe9169dafc2f6ae90a55674b)
(br 143
(br 84
(k 7 11 0x50cbc4589ca9aa1d1676bf2544be8a2848bab93b3689548b4c9f90a52850a766b21e965f93b2852aab0d7a08e24886b1ec5c97aab52c569c4558f6a6a32234fa912f881294b90969121d164acc92b4a697a1f6569fa467625542a3)
(k 8 14 0x12b458e921d8e4aaac5fa5624439afc7d24d8ea325656a5e5f9464aacc5395a579861169dafc951655ed2d561734124495a2c95a545262a6a92ac72829894b48af5462444cafc5fd2c951224c532a359c646387f5eaa614745cac52b1c3faf5862f495843a2d3b6397ae9102608b9a0a76bf21a5ed2d561426d14e9514e8b14e55cd729d2a21ca745cac6588d3a8ab30c87458a09ab5d4a5459db1c325191fe824652250af5462a6912854b2eaa5a8c9dafc50cbd67431420eea394e8b17e95958bea764592f95aa6992445192aa159891285572a74717f37146775eb4c245460b6284f6a33b8d31114c94248a8d7a29c28cee5390ebd0a751e965fc351626211a49a9ca52f522a36390d122a5122a72bca14a89126421532bf1314c8631ed22a325566c5))
(br 161
(k 7 14 0x7363a7e871fc9312a54cbe5ec5693ac74fd53a88ea50a0ca28bf91a9527d5390937a495d525535e9372a48d4667ea72762ee93a9e5447543aec97d6d062ed5b5ed531773f5393b47a8c254bd5dab65f91ec305777ebb56d4b3a84bd5e5c5292f69ebb56ca7d2ea22a542574a3b0f499dacca784faed5b9393f4855338843d44a13f828d229559632cb)
(k 8 12 0x52498afca497f5b53c528952fd862bb210ee952fd773729e9b9295154909545ad6ad92f484955d8cf4a58737b6a34b99755ad4ba7ab64fce9a497356d4f98975524bf29246a9c2baea4c8bf12a5f9246346accbaa4e2fd2f2551a3fa9ac325eba9326194acb9bd4429b7328b4f5f8bf5185353c772fd6628cb317e5195159c36924852f254bf12aa72429797e4aace6ea915a2a52a53d5b5f95d4fd494854e55d3f14f5b13e9fd3d464dd862449f29c992b44fa75964c454d0465a6ea7cfc4c8d64a9465fd745192b494856719)))))
(br 139
(br 149
(br 89
(k 8 13 0x58d5744425d333128650c9a3197691284a2945488b750db226eaf4b28aaa93b26cd7b285ea4672142b72ace61cd3f3d139488a5aab89ab8752af552956e2948554939132c74dd8a314858c96355d3911b1927b4b55686e90a5408b715a8d2ad43608b1a7296b1c56d36529392ca3a56d5c3890260a63454c92d1433e936c114a7114a815484edb51950db2bf0e24089ca2a610e7571b4854c9b223e429c55255d422f49ea7c5568654a952295)
(br 93
(k 7 11 0xc1276a933ac1a849d97217a96d848154b1c17f49b1927a994ba1b6462a865b543b0862a86bf52ee24bd423073d4bc65aff6e4dd2d52ccb45111284f227d2a4dd4b4bcae97a54cf4952beb18e6a190687c18418f72f0b25e9533d254c1a1f6e14acb3653b32a4435ea6558bf1c72721c9b136731389b6784a942e354cf67f)
(br 85
(k 8 13 0x1912bea1c54751965ea14a487b98a72a514265d54b594aaa9110b89ba5a246aa31e88c9284d9ce8cb3253232cb72f5d295083459524f97a584a52a693a45112852a0a5abe7438d3e3051a4b0d6719367f43d644b5494e5062a48b718a4a14bdb1860c7ce310a6c97b47a1afc2fd1f0ff73418a1304cb2f5a6256a6564cbd9529a1d2c46a3a1ec50a351d4188d27da628531554e91226ca56a6254a927dc65855357cc2d54afd2e873d)
(k 8 13 0x27c9c8bf26eba2849f36dec5e97e294adc689b33ef67f21a6a89ba98d5556535717a60a44a58b79e896af50e1fd475fd14514ee548d34b8b93253e116b925c5ba745968a42aa43f88d2ca3a41a9442ab57e244a118e4b8a1244a52b53e8718288afeb2264a112e4f96ea518e4baa4ad15abf4a856942529524aadc358f24a8afb1cd343a5c5696554afc488e62a4ad43a7e7ae313e27c62a4ebd5095731d4523aada3e9da4e911a6a1a4ebd286bf5292f19f1d12e4dd4c93a7d5acb))))
(br 105
(br 161
(k 8 15 0x17aad1c6c260a6339232aad74b1931aea9658c98d771a6d1374a58a4dce31569babf534a9aa2a454cf254d754d4f54b211362bb9f58d16285764f5564dcab2ef7b486967f052c8481448b32f4b8a04529ab314c92966c9bdfc94a636317659d1c94b02b0d55422e3653555560da4b2b1e2fd7f23e9da366e23e8d4f696277635fd71b48bf52d3daad145493260a721d68e2cd3e294a99e529568934ec8fddd855a6ab570a5628c7b2c9ca5f654ed7627c81608d720d1f5e82b8feab27d6691)
(k 8 15 0x5dafc3cd649ba54197692457b9b8ad989579c89bd64f217a5b55d6294a6acdc6a94aa2cc5499097b15acb2ec4b66e2ce6235e929b9794947c4b549b094223f5d90cdc48943314a8aea44bfa8e606aa32e737b17a35d8a4754a4ac844c55a9ca3aa3d5c4b5552ea43459ed4cb9a8a9c8b1cbca2aaf2d2ae48ce63e272e947e92204d52ae322955518232d1451d39555ae5563eab9e961304a6dc45768e576e32117155622b9dec449114c94226d8369196584b594b7130521b994d55622911555b692284c196d166f4b07948a8a51766516f6256aaa49612d2ac945de974a29cca2b2ca2922535455689ba38d554eabb312f2fe8aaaa9b7b9b891304a92645d95356dfc8eacb471c6398b355d567a27b534bcb493d5354755523a50d5a6a8eab93daadee622f440aa4535aaad246333b))
(br 157
(k 8 12 0x2a73113959c6527122509195999352c579437b49ea6c526e1c4c5a2aa6655694f49caab534995361d5726f7b2a793c18ad32555add0c70dab9ea6e988c52a53114d4a97f3716e4a98e54cf6f62acb92a557152918c8bdaeaaba9b3d938b911d4d91ead2944293a489429512155a04b1aca55ce69cacc6ad7bc1aae48aa686e31c625521a98e35b9525ed8a26c5fb166226e71d4cb71c6a928a54ef6c549e7a2a49117ab31236309b48a4e32273190b798a329eda46bd367197e26ce32fcba2bb212555922abf3988ea4ca52f597371375fab29ed5686bb)
(br 113
(k 8 12 0xf655a92968ab1ed0a1ed26bf17e244f35924e9f961245112866e9526e4c45ed3737526425dc5f2e4910daa49529b0b9b1537210cb2f8bbbb88b5ec48aed36799e91f167566c64853737091554b34dcf52b53142938919c8ab1774915a5da1455a4c5694acb5f8b4b2c65afc93a56ce2af7113943b0494a4e9ba844f94a4e50e3ca46b2196a4cdc47c65e0edaa6dcc256daa6da6422c259dcd5f1965cd5f50dfc25597391434719650d567b432ae94a4e96887ac919263434dd7e4c5494dd43909274b444537374a9532a694a5a2b64f7f088ded574d9659389f43d1c54abea196593d567b5b)
(k 8 17 0x9b4648cdcc1de1a8c9734da4c4dedaafa4e4dca2c358b5328a272918cacc40849ba5661552708735a3ec198c275562548156966713142551559545294c645545294aa123890fce22958a49232a597f262049ecc4a5dc4c1049b077363d57b0939b8a6260efca5a7b933a8af2cd771322b526484812454b1d2c2a2d94294c617d275311926ed2a992152e4e52e7a9f458569666b2962fe6210cb39ba7abb28a949452fd3d219675b26e949378eae254e7293b382055a7111640a6c5dafeaab154343)))))
(br 143
(br 149
(br 85
(br 157
(k 7 15 0xc728f7336e63d044ad54a398ea92b29e9494f6fa06aa8cc3b5a7232eeb5d1735198671d66825acbf5d53daa84a8cb51dd6a727302b59454e53d4754a6858535565a08b745585aad0c54b0228d4a948954f6aad32b28e9815aecb19)
(k 8 16 0x8710e63d0d1923a4fe832716e939274f52a20d49528a4cf4952f685296ca524856a8d721cb752493d654fba975526aa5253d17eacaaaa78959ca7f278882de9eaad045b9534918e5992a54cf63a27b5594dac1534b56d4f24f6ba0a52cf05ea56eab2975c084292b75594a0a5ad5b5a5227a956dca2a7b754744b686939528315349529270d7519c659add1912721d4659aa67e14345afce911a951028892250a8cd38a8e330c519c659adcb2c64abb4e6214631d7d525872746450aa4d3add1ca191124f41ac9110cb93d06ea2dd0d2a494af69631cbd2a46397a54a8e7a15ac0927216d775152d5146a5908a950dd20bdba9ab4112269a865b952a528688d552b53))
(br 97
(k 8 12 0x254b308b448754a97a224815c840a34989029da559235c86a8acb0f64594b939598c9a67748a8c40966174734e5163a490a252a3555928343519195f4e310e8b23269ced22ad14612a914baaea38599068b5b889245a643448815312e64e32c2264231d0248a2e86a51225f8e6d0cda5b467a771911743c592741881364b9306929d1024597a102cf2f53b1832918843c9c4aadc2896db790d4a6b296b144a50f43c18b750d66a1)
(k 8 16 0x15dc9ade9fd0410e51d3e822c6a7a5ca3c78a0a5ed6cf0a92556f5302a4ad4192ec715a5284caa49d2b4a5c9afc5497256a8d31438c708766d27419574b8a55f927a5a7ea909d17c971ed0e955bd1c5694a0f6a95f8a90f6955b9194b8812544397e4baa5473b14e8697a5684aa5ca129ca0a8d1914343979555ed2750d199db2c519292e25ea5353253472f690946a2ced6e2dcad252bd67b4c25cc69494a4f5212fc286d64368ea9b5c4bd475f8a9a5e5ed3fb5a0c39a5c4c96c4c8ad464ad3c4654b9796553c730ac8b256a7630a3b99475f98a28da651e868cced6e4a49092b5351c628c6264bdb58c59494b2f0bf548bf28c9562a333b3d8d32a453a969ea5f631065292228e434f18a8c9a6a3ced9eb3)))
(br 105
(k 8 11 0x5ea929094963d9e284c14855d5265e29457d14c518aa28abaeaf68f4b121458ada52a6ddd8f6197b2ce5e1875b242a4aae8f43182508a351552535451d452a8e912e2a38aba6a7a22cb3a2ab64251458d225968e9cd74a2a8e9cd257b3b0a528745568c1408ad2452a554d728297a461a48450922a3122955989e8a12ad124cb5cb894fb1a44a5893658890ee932dd1624e8f4a556ad0ad56cb733d16a58b32044acdd57475e92f14f4f556d70ef1d0af9d916ad18a598a35ea455353)
(br 113
(k 8 12 0x2d74750c32e7a4ad4c25448a8c4a9477b629372fe4e28e32504c352553a1ceca38b71562fcc32ad1747a185bad6c319160ae2a0d1e9615ea3256a70d21a4fd499e93b1439da657e232a1ced4628462a452ab31565194215e3056651dc522284c924455d4c254b362d2c4595743a39272dc25485ba9aaa2d0d5b21252a68ab29acf141868c590d1e962dc4854955d1e8624c8b106489ecaba987b18e9fb24a0ce449946d7945a0ab423e42a99212ac939fa4676a9)
(k 8 16 0xc913a5691e15b734dceec70bf56a8e9caf44e57a93b145e891598d54853f5258f1913f2ccea2cd3f5b9424a46bd34ab98e4191e6bd4d7729286a4263d1c90b5e436e63a5219b9215fdad161d29e8a31ce424877e7506bd4d49a085721d4720d8e2fe1a598ad12956b5cc951e428b0e2a15587131459a4e484b338ab4bf14145c66b64fc8b2e3210c645a7ebd0d755eca9cace9628ab8ab4c951c439464f52114556d24d647b1c244e6b2a72b3063449635c522a3a72bd9dd0c2f586a994530c9ed4d2f6294d4be32146a9af4a9b1c5367ea4c644491d325559e94ba7a32c59d88e9d4a114d4a463cc638aab41c993f574ea50b9c63cb3a0a524844f522bd2ce9ac311249ca356521568ab39e9e505559ed4c574ea315432f095568932a6ab638a0a4e8cab4c94e57a232ad53d3d59cee86cb))))
(k 6 10 0xc315b86a8c9bac6aad4c2f68e2f4c7a694d9ba5256cab23c86a429ba98a8d34a090d2a2c7a6e2c5469b374a454576add4d9743286484bd9b95329290afca4aa6549372fe429b5d8a9aec63d6d973b)))))))
(br 137
(br 144
(br 166
(k 8 15 0x295591714acaf2ecb348852aea795e849a54a19e495a249594a439264fa456ae903b984951a69f9d56a5d55d2d4f234c7f26d220f2bb43ca1dc6d21863c9229f0b574cad122ed2b948b0d0d312573f16a48d16b2a115e4d84f936953c93f5d54550c57c9c9b48b245992e22cb34d8d32dcaf26c87a5d8616e4bd4d26918815a448902c932b29136894fb046b879116932a26095e9fd4d3e2973f50c52d045196649d7c3e94a57d4c52dad6e2f4af47d9e2bcd727e2be835791864d05cea9)
(br 160
(k 7 14 0x39c92a8b4b1ec65accaf2863f936bb2f44f9769592b2276aa2ad4166b2294b52f512910cb22c48dc53e565295d9454a492a255995a842868a5aa5247491b485a95f1d4ac5797a9f44b044952228b5f4684a9426d142c15b8929828953cbfa18912aec14db2455e46738a535caf1255ea7c5e8bb57b3cabc8ce7cb9232dce719e9497b97d88e710e5eadccf2f82ddaa6099f1d29e4daec60a4ac935d26a9)
(k 8 13 0x6cd4457eb257e674b14ac2aeaaf86cdd6a62d45bd3e5da846193e57d2691accdc4fac22bf732fd61a9895976a12a691accfc60857e674b53d43b093f364c92a6b21755ab64af99ea9a8860d6faf99f37173afaa73fa2c7439eae1cf5753eba1ab57ac9571f55914254a96a22b6b72ae9f39d532ee576a6b5cde962bb5f55c34eeeafd3c13ea5509b254b0b5199959324a9aec509922055260a7e87291a62a67e32d7739c439cf57a195b2b6a5850b25975f0c993a6e2f6af6b342af99f5315f9ba8771a28a52d45aa44ba971a2a8450926c118250ca45296a48982509e4a2b64739b21f6aea9a886cd0c305526cd145095337ae8d93266323)))
(br 160
(k 8 12 0x13a5445ed156ae91d217512c113a2dd82c915150d3a50d69515515aae45d9ae5e92f6084eda44dd1592a90e26aabe2bcbf4d84eda54555d6e16f6958d57a189f28aabb244f922896089b0d55097b2915fb98af4d97f3112950a3e2355ec15cc54544a12f45babaa8a744f923a896e9aad45b99e5eaa5d22d49d5745aba5315c8a357cabadc5b93a235234519ea2aa59215791957978b71272f30f06870c335b0671ab62a44397ec949d7c629455b8a2abcb954aa34d2f5833f0c32aeb74bc174bf4498594da582284bd16e9d26e979695bad4bba6e979455bb05d23549a95f8aad2c11862f65e4dd9e454a697ac15bd1592256a12f44ac9bafa7c62a6aa1cbc5ab3c4a5828aadd725149593697a7c64b3c2855e5cadd5333)
(br 152
(br 96
(k 7 13 0xc32dd2f16f3713e1769f05eaee8ac958ef22febb28ac958caecaeb60cea1a7ea32725e50c5bd466a57d37a9c54a1a8a50d452c22d665d8d1d32536546575f4f8b9d348e895a6d3f5f13e8edac26e9b4fddd6e5dd2723aa6d7d87332a2b1a56648bb1268b56e2e1275f45d0e5e92731459add333f)
(k 8 13 0x27cbb23a99132912b24e8b7275322649d48d744ad2a2455e4b8bb24448cad4612e71136851e45da56955a8c321c99a4c8319e52d6f2b2453a19ebb0ee3f96f7316f6126c1b4b35bcad4216f730bd2ddae48d84bf1962dd472b26d32d91328da666349ae067e2d2afa6f532a6b6ab33f50e2a132d929a4ca7427d7a5357626d5e91a2b2422d465357627c91474c322c2d9154ccf645a8c93aa2bb0f6459865ddccee25c9f2949d2668aa7eb324e99a7ea32a2bb95899a8cbb5f89f324bb1b32b16a4e8c93549948c6c619b24893b3324a4cc5536b9))
(br 168
(br 108
(k 8 14 0x30d2316b6196e918c32cc9b16ebba7893256b32ec5ba6ea62b29d2a6afdfd6b2beb897b75a5cd45d66b3750c5556557e6e52d671865bcdc6848115e60dc586144995c56f5f9ac6c4da9610254a6ca324a2a4a1c4983810995a93b592466a54e8648e8b272528ea6ab58811af714a51daf935bb88d166c32eeafc4421e59a6d72a2cd4599531d5b96b5dd111775ca8b350a9bbc759f332be2ab8357caa976b733e6a2eeb733e3a126d7476a621d8d4ac604b9bbaaf55126d72eeabc76473f)
(k 8 13 0xbddd5574fd43494af899b289d244c1456e3450b55c851173712652227cc354d6539e8a244a927eb5accd41ceb3aaf2ba2a869b865cac39cc3959dcaba6e4e2ecd71872b9f8cf0a2b8b0e674d2b226cbb1325cad4aaa74c11726796e73abf1b9b89f172c330aad969b9ac3532a63c93230d72b51724f9592e49995aaa9d0b555d724cb067e02469ab56196ee919e5ba642d4c1275865b99eb999c44738bd39e6a9b8b92af3750e2a32c9b303350bf5daab43938e92e413e8ed7d6b5b9554d586c11864fa742bf02abaa66729))
(br 172
(k 7 12 0x322b09b59a88aa7f355a8b0d150a28b2f5353a49d3f54a845a93fae897b03274fe8a57cb8cd62a910b54555d50ca48aa96a2a7e29735456e22d2b1a97352869ac554509d6066a5489d2bcee4ac9d3f50897a4e9f93f54d438acd4a7a96a1c954547522d90d99b84cadcb512baed367f11)
(br 148
(k 8 15 0x2a6b18bda5cd4b898daaac2d909aa85b254d374bd836913750d74a1ada0d5afad74bb085a93a9f30e9a136b093a9f2049722265b0c60972b51024baa6d22977129761554a18b5a7aae306ab696c8afb02579b2abd3c4e9522ed834d171629775b98653d67afd2ebb3326aa18c350ca6aa735b6826d42ccd55b21b254a8430eda355553e8bb5cb06d22758115288b02a10555d8aaccd374fb06bb2705bdc6ae2bcbd2dab4abaa126b812ae9ba6b712bebba5e3666b61a796115d60943372d335a9850da460d5455d76aad868715)
(k 8 12 0x9adc45ce8a574a9302c8ad69a645711915c6e67709f5a9528aa6e6aa11353aa2ea6992c091d22a5acd487936b9d37224d6e29111da28771b265a6d739a8a2914a2a6a652d69ac111daa8b72e6c7aaf9513a57e7f65152a1a7f2312255d831da2857ed35350ca1c542d542609321cf6757e37451672debea1a9eaaccc8a95f5ceeab495fa2cfe6a4bc5cccbb48cbaeccc2de8aaecfe9b6113ab0aba4dd4b16e5a5828ecfeaa27d2b4fc9b8c31329f99a7e2e45ccac5bcfeba27c9398b3f2ab37b4ad49b9699985dde4b1977699fb069b11)))))))
(br 141
(br 144
(br 162
(k 7 14 0x14326c912a2a1af423c9726ce244922b523a5789350c7d2367244b044d89b2d4915295e2bd12a112626c699ce932f459c7d4a25ebd6b8d74752f23a6ba8f2357d3708d1cee497e848e9a435d47ad947af8d751ebb4157aa4234bd5788d284da137532358226cc55fca1d4c57a3522136af35d52c91422d4a98e9ae2a4a7d35471532f4d8a91523ba355ed9)
(k 8 17 0x1730cb4dae743156afd1cb6ae34b196a1d4c6297319343c28a9b68b6d7e96a9d04658c13245592657aa68619657e16965d6a7611b226c932bcd954d4448ee25457a4bd41438cab02d9a69415349fd4d56505615463a2d4a524454d6a4ab645b92355aa6dad718264891306223a43ba24c9508c12857a5d585495391374d222b6d45b22a291304a0aa3732a2d98e855d44911924bcd32ad52bd1571f29aa8b65ae57d112beb9d4c326eb2f26e55abf4725ea39434bebe8ca9691d8447e8e5ce4688d748ea464dd43a3d4469a86619564fd434e6a667a5ea3a3291abe324d7b9d348eadaa694d6a8772cc2ad0aa9c28a12a64a2856b4157d3c5f497db44a8f34d5a8535233917a79365820af29d8a9109136536956494331))
(br 165
(br 152
(k 7 12 0x1712e3a52944c97ac52d25c8c94e8b0ad5b250cc560e55255146c8d98c8e757ed2536735b1ae6495635d39a692f54d4d58cc9af94f2bb5fb8de4354992e4c99c82e56e790b74bed29ca1d820934d9e44da1c57f2a9aa55b36f1b28e95f918b93666b51)
(k 8 15 0x8ed14b89853b971b9855b04a14dcd4a2d845a8e330e9b112d2b6b021226cdb6225cd371aa5adb5821a6c1dcce3b88c1b089b38d61088eed365365671ac3636189b4ace35cc4d5b2194c564e04649736cdc4749b36117247d86604bb5555ec1a28d3187811a771585ae4bc5b98aafc469f3911d4c8b55e572264c11aea7ae67248d47173357495f254871866593551d372729a6066aa9a46d72474f1362869b438f31d6cd44a694d9caa25c4a3ce45c56148d3491d45ae0d9c8a44a68b9a3d464e24751a7c645fd0ea395d97855d1c5a982a8d7e3a2a4b9325ae2a4b516a54da457a5e74b046392a2bd5f74d469e4d55f23a18d812ed5ec117a609d2b926aafb268b41))
(br 74
(k 8 13 0x32cbd0911c5ae5854da7aa2d9055c9cc34893230cd713a5ac9e9a1866bd3c3c9424cc9ea22463b1129e247512a34d93c64a991721e8e1dc899196d0a894b43a3943afd8d86504a0b0ca0abe9e246a9a8e9ad464e2a63ae92a65466aa68488b1d4ec339544a8c45ae1d28ca44a12aa30e9b1116e61d464e585555446c932aa8c3a8c4461ae2b0d369e1225ac44c98e888a64a12a661b64a9a3aa6b2663672321aa912655d23b55889425344e5b264a22d7474aaa9b4fb0854992d722b4fa095d264a113ac929aa7b66632f)
(br 151
(br 160
(k 6 10 0x2bb2b4dc578a515250abdd2648bb2cd73451523a8a72a5a7438a72a57aa6b5c3049d64895accbb26d73310c3af8a12a57a53454af4ba18c774aca2b1d7b43850d15d34f)
(k 8 15 0x54ba45eae449eaad914574da435e9b1916756e8e17a912eab6ae499a794fa985d966b9266ba2d471ab6618996ba9f39aac4426e6a57cbda29454752715557ac62e6af93a3b910b7a6ca72cdb265a3e53dad554bb57e86725b4c52d49cd54a7d7622c128a9aa22a12aaa68c93645794ae9a294d272a6db4aaa9b631d3456b9454442bd82a3aa7398e8bd465111b2870a1a2aba34eaae9a7d8429cb39ca56648b6ce49caecc92e6d7ad899284c12e4b2b26ba304d90af5c9835da69615cd2b1726ca6c35ee64e5365d1a6658499dd3679a9857a9ab0ce4d904cb64c9be86cdf6f2ad9733671a63d53b2da4b29423555e304c949d769e4e45d8934db6429d026397ac912b599764dae68b31))
(br 67
(k 8 14 0xa1d7ca1d1c9f93fa096d28363a3b5c9aaaa51d35a8c9c50561a1c745c6a248ca8b0e8e22ca15466a5863a5953f47d5fa0d145458635ca791a3a888c127455aa4a2ad6834f14f6c8d9b88a2b0d1729f4715e5c5874d15e65c758228ec122ea3dc426e6a5c68f697494747453d5ec128ed928e9591d1cf459aba6c229ac11279aba4a1a6a58d43a3a9ad9a886ba9f470c348d36325455518655d3c62ad2afa574712653d1d619a73f889454fd510e7356871744434d6e5595f6194373d3430caba78d9a1c766367)
(k 8 14 0x12b1514de6b6747c555519a8b5a0d7c9bace4d6b68f8b2a6e87472a654646555395445ad0556224972a2a526d864d428333a3aa6ab26aa9a8ec32a323b683dc8c5066e8f93954541a3aac26ca5a3b0ec6d713251d55584b4d05825489111a9ab0450d36b92a4a59cc7430672286a3da539aaaba26ea1c8c489333517b47a8c9c325222be91b88c324d82244c18e8c15c68e57d1d3049aa8f719c82bebf352bf1d061d7e6a54d1ec21dd611af6521e30ebf7151c2a4a1c4891b893335a885449b5297a26d428515649a740fea52bd7a49ad44d8932f55e2f54aa9a0d14a199e465864e6c250ccf1425797ac3a88aad842cd8751918a2a737115f618e8bbabe5dd5f99a7e2ce8f51888c2acb691ae5cabe2d55f512a26991d548ab14e93dd89d2d4a9e4d16834f))))))
(br 135
(br 97
(k 8 15 0x4bcaca89174b27c4d93e137434acce5c499a8761b184a9c4a6b028ea06a2b50af91b594d5234bc95389610fb51408754d5232552f48a748f90e5194916b194084d891a7487389034b39cbda895917a99a8739266a5c6522b91b2a48ceb1851c84914589ca453ac9095d6449d2b516c92f21ca39492b5d4a49b35125691b4ca289b93a2e42a128623f295253925287a593997822d429b474b9a3e52e934f23ea4d1642c1)
(br 105
(k 6 10 0x16e8d1235d96e9349c3c859d150a48a94a2ad44891db094da8a3254652122bd2a691b5c9789347e9b451271d90aa4524ee5e90a4889f4d8a721c911269b8eb0494921489294d85a922a2c854aa1)
(k 8 16 0x2044cd449793a1ed4753b045194ea12329ca443054e5a95355cee429429b053a4d831d2946792252854565a19c65186cce6a74d4d4a9b5c235b213a48935a8d654f7395950ae46092f748bd9cd15761524cadc1b2a15444fa46b2534a3a7ae42e4c19c94d74d15672b1365289f0c15469617ed94dc748ea734516e26d5b49b5d66524ba9e4678a15bd444d89f5cb044292650a75773313a5088b539228e94a1b35113e4a4854eb0491149a2949a7ae493a8aa50a529c3caa6a24eb5c90aa25c4cfa4c757633cbf4845269eb92431d0d9a88815469294a42d7598b094349127529726bd44584a1a4b24545275c94a24daf2908b5299235c7922d5250c854723)))
(br 139
(br 162
(k 6 8 0x17e658bf9985fb2c5faec4db8d934914b4bd2258465a56916c8915c8718e32e90f2f24e5c93357afd833912b978c112f4e932c92e57f31)
(br 147
(k 8 13 0x35e9b2554b14a234a5318f6bf1435fc8c4a955ac8c15f959a5caca58b989ba597e7b12aa5a7e662554b14abf9186c9333127298a44a11369597ec1a18275326cc444c9b3310bd64a226ca44a109f579224db06a6cb1762ecb5294a12a5365f84ed6c54afc526b62a4c1a1d9d0e285114a888a44a1acb8c27532888a9275022bd824accb48cbfa58a1cac9aa56ad91da197eacb8d23439312326ca442d5224cc44a14aaac3a552274b53a4a9489420bbab96a870e3aba665aa6c9ca4582d3)
(k 8 15 0x409225ada4446935d15659976d92aaa4c5448a565c561a5ce4baa96488e948d5b54d4bb0cfc5867e364e9325112da6993a810e9b0cfc408e948d36662eb4d1a7394fea613334e72911679cdc697772eaa58ab599768a9392a73f6994d4565613ead93695acc4a97eb3aacbb99d8c4e6962cd5345656122bb143155cd6422c46abd2216abf6084595e9126a6296ac1a58c550ea62a4912a6a1b05a61929125ec1718812fab39c65a66a9114b354b55a45fdc672c116a548e960d84305d35599874ab2910e9b4a72a4b067f1d05cd7686a98e39f8a6cac719a7539c82e686a3a1c95153718e334c95a198d5be573917669ccece304b9060b2cd3a191595ce46489b609722bcd3136c1c88c12e6cf334fd7e4ac95b24b90c92e62a92ce471cfeb331)))
(br 143
(br 153
(k 7 14 0x25f674dc2452a51a5ec724630cabb5837aaea656ccb979115b8cb17e90aaeee1bd774bec6d7090a73a5354a12d6a9aac25586b733e9a5266b2726a52d579caaa5a6831d0aab0e5634ce330d23a58b31664e4c93da9695b0eb614dc1b3d772faaad4d2355d3c65a9219f1d4bd4d9c86bad4a6cfc9d152af30457b2455ae68345)
(br 149
(k 8 12 0x14d2bb1915d514d9488d950d64ac9b229759ae8a6b64a6d7545c086b9735919345a094160cfc1d26ca46b3151562a6ab488a3284a6a8f5d29aaed3c3267e2851669d646992e34d5651d15864bd4711669d4dae1d2911165664ea2a8434d3f55966a952c84488b314155dadae2744b97ae91465593ac917a5a8b54e9350ee4bdad2f519669113a4bb058659d4b4bcbf282b5a5ea325c51a529aa8222b6b33d165e94154aac304d555e5e51acd72146c3264b928ae928248aa54b39)
(k 8 14 0x2eaaed1d1518215661d1d2f48ce460cfc64d142ae9e1b2a3293751b25a982e99f8bf304e914260d268b2302428b54b5d554743a4a95c642916985792748c85c7530c11833f618c318719ad84fcafbe93f2bc9d3a9639294f50b0c518c3153a3abe42e31228eb4d5651451d0e55a3aa2b8cd327eb1a3aa2890d1c50c9cc721d56273594745fc9ed622519adb0d164848e95e61c6493a3aa2b8c3064ea2afd974312250982182bf65860d1d53719a632cd30e929b695a89135cc9556ba53523186a9b2db38150421e3a5797221d86c19f866d7161b2471ab2a2d1c4bd5265b5e42244c118329504cb12f5794a324c161b8c2a4c197b4e734b)))
(br 145
(k 8 14 0x4a9514e94abf11e5fb0c5d911545315f95b47a8c244992856aa2b2c116a1116a361845aa52732ca330d0e49c50cc451b0d22544b51e49129244a84536a2a95285492250aec9ba2d4b57c842a499a8ac650c4a94a61946bf091264a1a8b2e4e28ce95d45cd5e61c84a8972599872b17e2fd46599874ba7864d04529866cd4450ac2a8d24439222a54a325862848b57c868b3f12219647a8c9d2858622d5b57c54a3a7e3266621d4747454956486b6a5abe9e2845fcce6224494a848c8a594aa4536ea29491ae94ba8d1d1d09d618a92ac9d2850e4853148b2461a2252e5355938a49422bd532123a61a82304a1474c3a489198b268ae3)
(k 8 13 0x9fa1d1d4d453d5ba698b31e8e474adcd547b9a0c5f93541d8c4aa42534ee3a521255065357f531065d45e96b592fec616a9b296a6cb12a5fa3a9a8a3afc8ea8aa38874869a9ce0d0610f592fec6486a6ab10645891284b92d536528ab29aa1296422750e2957e1b351142529573f1428b2329d4ab0c2aea62baa29b359484749b35129b3161850992c30c661d4c64a8d974b0366a359c1995b59514c68e51c5f6b38317eacdad53a69214645fd1c98a334d5594d08ebf92f21c95a7a0c3fa8ebf0ceb1881256a24a53a9b0a1559368f619512644eb2495a859743)))))))))))),
    (k 7 13 0x9cabcc713e970ad294a0a658ecf2aa52a82214a59e855cad2fa8b64395164b871284a554d1b23c59926b957b141cd1b23cb9428e534462aa3215089793ca8a7b2b28e7b5054a27ad15c49ec851a18a52c8522bb2a2a68c11a4a3aee7b234c327c5d956e525696dc6aa2aab6d453908b2d2433d628d153497d444cce433d0a5c58b2db294d0c590cf490cb54a9d),
    (br 107
(br 153
(k 7 13 0x334b924291bed4451cb44891b3d11a44a0267d3436a1a53551b8a437516e5793e245468d84fa24599164fa4445ab4a1558af3347d2451e12667d453d15e48946895ccd454459c293927e81d44da5cee28689313f3f0b32e4ab49cac24e6f034297129b0d3a95119e6ccfd2747c22ee6afd1e6b65051c34ee244a359857a3e9342d1623c4850d57947374fa9422c1573732a029f578489864ca7c4fa2d46c5)
(k 8 14 0x14726eaf97e4fc042ccc727e6a86927a9c7c0e72b57946c513f0b0919a90a4d54a26f3f28eaac9e0218e9329aaace44294aaacfe3e13eaf6785353da989ca25194ad3d4fa5eaf62c5c5c8893e89ab347d21a4f66a913a8910e248ae4ca40c85ae4369f44b55536a450a6285925f7143442c9e3d8ca48cd54a2373d4b46295522dc4a69719e8c72e65a5917223f394f4ca3a9b4669724acfa3347d244ea4e47d19e85a44b93289c9952b2454b3529a96a730db5862d4c93cbc8d27e2e9916622c9921556528214d70b13250c042654a93639356088b1274f93f49d16c524f0127e9351b0c2858a46cc729a9ecdd4a1138111acd06559a449ea944bc042ad8f0b0916695e2cc9f51b3e6a31c9bb3c529424292251b164222452b3d0b3161b41))
(br 133
(k 7 11 0x25c51d3a5987751c9745bac93a6edb1765192ecb09da392e6d92725d962accb8fa7c28da25994f23cabc7d1627e8b27dd625d96b711627f8327eaba095150532504996db1c9aa7a2b7274849fa96a89f4d1a78909a32752c4b9473f13f4491ec7a08669b226eab4e9cc9baec2b66e5ba8c6d93e97999372dc39c9c35a8caa941a8941a5b1c63a5d32cf)
(br 109
(br 99
(k 6 9 0x155b1a5aabcdca7a833f29e0df65a0932cf0a7cbd762659f512aa4d5425d84fe6a694e84e9bc56a659f3d)
(br 103
(k 7 11 0x46c265568525c26e6a11f3556847ccd0a26ab1266ab4888dab532cd13226c974484bcbc4bacf3f12f27559331ac44923891329fa4e99a5c32ab66e12e489333749e36af09727d125053345d22bb13618a7321c99a6c2db68ada66a89cc8726caa141ada7b174cc5790e4d9bcd225c7726aa69244d93555963674ec2cae24bcb19aa9a752de8da6e2cac244d44fa39447cd44111f61225229d)
(k 8 16 0x274ab23d762758b5b25e18a9d9f856cd4853d4c547ccc1a53a55ac24fcbb9bcf45554d5067eab84e91ebbad93530ca6a728d0ab7a9619ad06662c5612ac58cdc9aa767a2cc4dcab5d89730cad4ecce4e4d5550a0d5d275dd6c6188dd3d7658d44a091e8d96d2453a50539545573315346d2e57cabab9353466f3d97abc4b8abab8bb4f66e2764e9f1395d95b4f6ae2af0d21a59a8761999554b5573149a9321e643aee9f5117325d1b5dcf4272a8b957512365bc893274bba19662ec9d62cce6e18b5b26e154ad5587d50cc54ecce4e155349eb013527a9233d314aba6e2752f339f96d314499773d13a55d6c8d91e2649c9d53a55ccc50533af93255d465ebf11722d4155848cd53a55d1e4e461a9ebba8847ac44d4d248a767a2249117655a758aef)))
(br 117
(k 8 13 0x5bd5b5f96f24cb754d8f3f14d4d58f4726a4d5a25c55fa787d295332f27e9794f4fd2fa8893cd56f26b5346c5bae42fd162fe82555358baae8eb127e9788ba9497a2f3558837d3cd104868e9763a2c52e6a52c5d3b3d25e2acb931e8e12f4b6ae9ca973d09f4e9555c98f478b8b728e93a5e4f5478ba74979478bae48ba3c2dceaa6a2ec7a788f04fd1e2e97a74296426895523d439aaac4be7aa88a11ad5550e8ec7a0aec579962bcb35c8aaa6a8913e97a4d8e4bc9f55852cf53a287352e227556add343a9433d6889089f9aaac9d24259ae44fb1c57e6aa6a7ad118e4ec5d162de8da745995557ae44f926c7a79351569a8c7a8a249ca6abb8f6224a397a4c4baa22ae9a9d4cc7ca3a5e157174b8a091b170f6499033947755cbd5e2ec8f116659764bd5e9d26a7291f449764eaad3e22e93a2c4be6a9f2cd6f33)
(br 129
(br 99
(k 7 9 0x16521496a9a5c585a8a943a90b550aa274a1348b32855152cd4a7aaa9c8a199a99a88aacd682d914b8ba9e4bc9f4c8af25ea3aacb3a0b3c4689d2366a2429ad0517528a3d04379a34f45cea15c6d20d0abb)
(k 8 16 0xc5282a888b62abc5596262acc4e92f3d87755d474993e51da24ed0d28eaba0aeca886f5d98a25f012c445b14a6a2e9fa5f335f92f12f4e957174b845b14931338ba753e2fc97c6c4d562ab0ad93a7e25e5e8ba755ec318655937274ab8b82bd3a55c5d2e2ac62a66558c98be45d1cafac245ccd3b174f95109d4dd3e55ccd7ecb13e4b93310e4bd054a25c9f176a5449320f648d3c28d0e4b8ad3468f4109151926998d92f112d110a5296150e6a2b6ab4112e93a8f33091978652948555682244f64fa65562a29d8b64baac9d9964bc7751d273d90abb13b9aac449c9745d56589cc56ace20ca099e8e8b8532b4890f6834b8733babc3088dabc8da8e42aecb13e8de4ca1ca7a824c84f196de55a36a50e50f7353e8de27d32914e84b9267b194913442a32f4fd2eb3a4e2ed4ba3ccc216c2aac5c4f9262155e66a6572cf))
(br 119
(br 93
(k 8 15 0x5bcaa94b9a92b1a4b123553a6d6c4e4ee44c7c9aaaaa69699cd1ca9ac24ec93b7cf43166b29a9a9f49aa72a11394ba4eabd0eb615f4d8f86397339a389a9ad1f50e7ad118e51d2d28f39546de11e8329b731394ed2fb4b064bc96abab94d26aa15f4a3a2e4e4f44f9224d28e6736eba9069b139a3d4696c3061d444ae8e6889752e2e61dbc34aaaa1d85534e96f594b99214b52ec3a975b51e1a2c2434c5a6a735b5945998b3d51ca3d45724bd2725e67a5c4bea29eade361066f22cc363d3ca8867a5c5095e4dade3609748c6d614788531462e64d14847a8ea56cfa52cd556234a5639355556551e1b41)
(k 8 15 0x97139b5a2c4894a8b93923751b5a64a996e4d83992e9cabcb731d2660c9356d674f33260459a44a59ad04428919a8af2cd4a1266196430eca30d4b431868f09117285b88b92466b554ecf45b86ca14911569d938b2a5e9913341638276369326c4bc7b27d328ba82ab4bb3c4e8678d8ab2829b364b2aaa9ace55e28f4b15f391572745941156cf26a52cf445d452eb10ab9c92e46cb931cb32aea5c5d162cc275175aea63da5e22d3eab04bd4c7b5798e934c827a895793aab13957a4da22bc4793d578d12b53d45a7431d169361c7c4e89d938a5aad1b3649fa4e4fd1b5b97e9d4592b4f44ed2b9c86b4ed2b42a4f17139499668b9874f24f4121a5c8b946d0a39a4e8b579412cc1cc9d2aeae2648b8d94f9fa4d2ec5))
(k 8 12 0x55b0c3691658d573baecb32724e6d2aa9666593d30cabd3d771f09b5d94f30c997291659c9c5595a6191f598379128f5d9574fc2ae2e459331f11659c9d5e9713d0cda5d1d7628f4b4b94b1671b2822cda24ca5ca39b91b0979ca7a9bd5e3e0ee59abc345628fa5c68a8e7ebf15e26a9d23d7623e6d8694f47c8fa8da223e9723ea3598bb099359273f1bc8f26a808939e93fa3c5c629761f48f3168f27055a1527328c15c4ababc7d16b7146594b11ed3a0f63eacc2ecfb0d13ad1a78b318a51d3a2bd130da090d2ee571a27b50532cf))))))),
    (br 157
(br 133
(k 8 15 0x59a3c8fa4e5da9c519374d90d668b8ab6a35cadc4b94e27e06c30cd12e9b2e4a597a8eb384fa9d419b8b929686c7322869122cd3e2929ebd4639764e94351a6da259c2647d29d4a48c7c86d6c97d0eba4f4b39990d2cd5b50d37a09371465d92e80a7a28e6e9b2ae538ee27d2e9ba94b912145937599374fb369ecf0af93e8b1479aaa2aea9c9eccc8696e56845a4d734f5059a21ab327a8b27d824f413f3dc3a9c8f90d27d9a47d5f5ec49a249f9e8a714a9997d7497a4286a934163b5c688c12ed662ed3e1cc972ee4233c9f1ea4da9d4628cd127e7acb)
(br 129
(k 8 16 0x13f59d4e59b0d2f147141b7a8f4f50c58a835b53966cf1b259d4fa3b1c146a599a8e6c8a362b5c6789f4d89d43d2f19a52b3c5d9b7431b667d9d4e598295471b6bc046c84eac52f50c97d26a2246afd3cb125b6752e8e2ec61b15672c6b6ef2e268a9236d4b28dca59ce54294b2a2cd166a1a8cb1528938b96ba8cb162c642bc9f43c57cbd863144e956b14bdde31462ae5ae1824bd4f5793b1519a14b2f5d9b3511761864693f7548546668a7b3d1d8f2b090a5ebb2b6b3504d17791505348e2a9b1369729e9f24e97a9db629c29d5e53c9f4d8a4a9d7315364538aae269e4fd1d8e2bd0f27c4d91aa993f172ea669b6454c590901364c5c48db4853ea9d3c8ad05af37)
(br 107
(k 8 14 0x494dc8f24259ae428e670d066a2e1a29ea759885554892671511a4fc69bb9864568228e5ea725ecf315b71b27a236a76094f504db14f3d578ab4ac49b0d8eef1339e85593659c6d9a27e93a668b6082ce365c9bc834dc486824fa5eab578aaa9f1547d471758d941aea4296cf58f1704cea64cd1ab332c24c3ca9ea763b0e7a186c70c346eba2e666b3978934cd532cc4f66aad18aa16d85cacc2451edb22a4992f53b1d470f)
(br 109
(k 8 14 0xb15053314f27127679372532726f2f5789ea9d8f1b1622c4ad6693a5d8b31670d4dc26e5eab1355897660a3c30d334da752e19c8da7e9711e8b3944d89761a7447aed4e149aaa6b012ae9f92f2c59e2cc8f5dd6c558ab958b1d55499bc5426b01466b733246286972cf238d88fb093a5052f5588dc8cb39bcf55e26e95c54aa8af53d2f466873d63c5c3e88f4495b5091a49d224a586608c31169b4e92b49d514a4aaa6b3d57bbc659364a58b2ecb13e858ca51b29f37598cd24458dd4ada6f1515e4d89b2bcfa4899b3547880912850d2274fa66923353954221d5725d2726d8b0f)
(br 119
(br 151
(k 6 9 0x31c95aac8f95da8a7ab324ec307d18a42db4916184f6ea7521536314314ba855c95d47c59986b1a4f5b0c350e9ea0abb51166a1cf54abb)
(br 158
(k 7 13 0x274b714f53a82af053c6ece0d2b89831baaa6c53d534658e22f1f314a0a9d5e60acc1ef12a9a825891b282af31e4631e56ab14a6289e29241966a1c5ca7286d125741358a9c5cd118aa1d3ca4d04ba3d4a1cd4a558aec2df714661e6089d23ea76386294e73574855783161e8be0d3553d76c3)
(k 8 16 0x57bcc62b0d1b04eaecab2cd5e27536275864887d2442446b5de150a19f5b54547ba835aec7b06b5da349f30e6a27d4123e6916647d865cd77711275dd6c29c9d61a82ab5297753c9f5048b9232ad5e9fa4ec362c845591f5d9661495dc7d862ac8facc62b0d0e30d350d2b88c355a9461b16422cc4eb0cf34b12e5b95d53d4157857c6d361364894b0d1215454a1a55b9aae4a18673062e4d69e68a74ba9ea9aa3d7628e49d3fadc348f15b3066a52a742eeb68c983296189494cc146423d775b5993f46c971225c986bb1ca45ce5554ea6291b1273ecacc39aabd56b1)))
(k 8 15 0x25e58a4646d2999acc91a8c2767a51b2c8f933598b14be86bb16e19e5b94f1f283379089d4ad3726f7523e5399e10e3c963274dd6f6752dca3349094658a9c25ece9099ab716f37242668f653ca715729d4b33588cda0b3e1a061abcb943553b18972dca78dc7c52553a793daec3c8799f3f0a7948a74651e5cc9cb5a822dccfa7cdd6625c852ea90a9630cb99eaec29e3e9389b6793d87a8c47d4e87a75a2f3))))))
(br 122
(br 119
(k 8 14 0x157275888da56a7226968b156157298da569715158a4453d1722db69e8db4f5260fe44cf63e1276d97f29048d55238da533d5391b09aaac8f3e8ab3a87d27d74a1a5c8fa532758abca1855cf656c704d92244c6e7a52d3d8f89b0459d47dae87d9aaad372468da3d62c12360faab4a65646d2ba19294dc9ba6aa894994c6d7e2531b1435265254eb7272b68da2f372aead957a8cadb64a43b0eaa8a5255634a9ac6a190689236a194395ac48dafc93a6e95b6e964a4af95ea1c7c4a5378b9a223f4b56d4ea7c6c2e76f24eaa2e49ca2551a1cae7abb)
(br 109
(br 141
(k 8 14 0x1ce93a2e971223394f49d2e45a9c948a799b94af92b50d4f8b823e2e5fa9e6e29e4ebb11e4dd275388912997a9c7f6ba8ca4a7ac295719aa24ce6e5253d2933708a4f4da4bd6349e9201d08a72fccb29aaa93fc2955cfaa32b2c628667372664de7a24e5f4f2786d25697dc4569234917658cd46a2931526b3326f3d6892f49ea6af216116795395112f53d4e57cf51a53caa91ea74494f0755185d47a9d42c7)
(k 8 14 0x6ba6f4f2533f2ae9fcac9989994853cdcab0f6a99632979c9c9f8a72fe6e0894c94e535614f69f290a199a9f370a1e34a1a255e4cca751a3dcf2314e4495a508a1619854d43ab95624f65e2bc972ce65cccbb26a99d842b55e4b9863956297ca51e2865767a286af3347d2b66ab112b5d9ca2c33348d2b1633557d0427b3324d4357cbd561ca8b143b19414f4b799b492b66667cad9fabc50e7e99a96971638aa96bb9b9294553d27b2b08f5693d50d2d8f171ca4592e519761af29a9872a2c72a5ca32ee6e2eca347867d0493a2c24d1250a9d8f0b))
(br 107
(k 7 12 0x57aac4cd1512f0b1467f27a21e5ea78d8a12bc9728e524cc9755acc42e362bc9728e5255899cf48db349bb062e09b2cd0b94956cd252559824fd9b3d25255a8e568b12b8b93330455a5e169f08a8fe4492f53c5e3625e9ec5e5622c9786724e7aa7156afd0616c7)
(br 101
(k 6 11 0x58a7b331774b11f231464de97272662fd3f23d171b1222bcbb25e5225c4cd3f2262eaf47927558bb25c45b066ef311e4f4b12cea1b3e6f0f0c1588c19e846b4455a7c94acd470b)
(br 103
(k 6 10 0x11f161478b394c9ca79a337161599464fc51b45e65361f231664dc8f345e62cd3787ccc174bb2dd1e558bb28da22e5292ad66133353949719a9eaec47a6ea34f88b14a44a9c2cd4397d058f0b)
(br 99
(k 5 9 0x11f1173f8a14f44dd2d764bc10ae69fd2c8bcf5672b1263f9291773d8b8bb2249345c6caea830b)
(br 133
(k 6 9 0xb71372fca723d46d112b5ba2c4a4b923e7e29e4eb329651894cad161472912951a3cb959853ca451a653ee7)
(br 121
(k 8 17 0xab0ceb1aec2ae6ec109b949722c55647abc4b90a136bb0f2a723693468a7488a759d0e176a7a591f14f3323e9fa6f29518b0ccc55ac347133b293330ca7a6ac32914b99d4429c8d9bd0562e51519fa6a1634f4fc49aab1f9e8af29c6b54b4f453f5c6e358a25715e4b92451996522c49aa9c935c93f4f53526c7b12e51d2c8baed1e25d2755acc50d4f47d766189fc7d375b8a7a6ea1ac4a7d2ca372857a6e94a9c2bd623fb0ca79518f8b94de7eb7958932dc9729c0dc6b144ae248cb2914eb923e3f97653a3cab59a2c2369ba6cb721e8f13d2e53723d1a44a9d7623e93aed2e4fc5fcdd270a72fe9a9ec7d46d1)
(k 7 12 0x29cb1162a5aec94a6c554bb4a6361771b99a46a30a5d8cc119d76729dc8d92b47e524791f29cbf17e539cc17f1b8bcdc5094f295d8e51cb230a78da532b4d9468b13d99836c8c53ccce651a7c91a665851e1465dccd724cc51c8e52b3)))))))))
(br 102
(br 167
(br 138
(k 6 8 0xc34cc4593f2342c4ad164a5532e566f3216cf08f2e5e64de168db5c31ea2a494152602282a4b5c5091a4cb1e6f03)
(br 154
(k 7 12 0x2c6a597d2937357e4f032f2b2ac233e5e586530b14b85bcc79c5c6c96222edb142e72faafa1ed79490b3cea6544d722ef35c95163cac6da1e45de62e55385cf4619ae678bb0bb5c91e8b7989f434b985c7ca39ae63a5627b0f6d86de0d291b69933e1645c6ccade737)
(br 186
(k 6 12 0x4f486a44b908d2667a1b65998f3d36836e36a998f3d12b8d98f51ae91b31d4d4f6e2868bb1b69991b67a646790d5da4692752e230b374f5512c9012ed3333e92a5)
(k 8 15 0x524d923663a6e8fd44a6c045c8f32165db9cdb468e736e9b3d2425e529a48d748549ae8c8d757148549a693f2f2c8b135d48479d267a24351504bca434d2423cee33d322b0a429491fa88c79ed772a4cd3f4dd2126e63cf479ce54926e63d470aa508f24c8b3087751cb2544a219f49544f218f51388db1b6638dc63dbd890fe49a7d1a1268d116791f57223f4923f514f5224fcc736c809014dcb22eccf18d344fd666391b4bdb73d18e61e6e8f903b6ac2234a180d44ccd04176b336de687a07494293f53431e7f3d0e280d446d98e2ccc79ea82a89b45998e36cc794991a6aa35d1436d901a8a9a36e7b711b67996233cb1246830d1ce87848c6d0f6d92f4ad3381d24ea5353d544c0a7a18f2b4fea38515195a7b7123e4a55195d741af1ba0c344ad0d7990d81d254b65))))
(br 147
(k 8 13 0x36d05390f349234b90c26ca4436aba869bd12baea8299dbd89a49d4505393692b406ba33cbb4069285332b4937a09895a499d94739b76da4c54aea9a2649116f624eb6526f15a4dd464569586420ea94d74808ea94db6924652b25349a68aed3541322b0c872a2575d4344ce0749b285d8f380d26eaa514b207734da92b3891b09654345fadf612d2b2d26562a6a6e44b995a46d335fde5498f8f31e6b5a64a716527ec2a4d066f35)
(br 182
(k 8 16 0x16199d442ed0b54572544614c914a8df490901a4d3463a2eb0b22cc899b5ca3a66f394a9a2568fa2c9eabe4243c95bcc3ac0e924ac63a82a89474ce535d123a0c34a8dc4aba2e4a5518f8f340e6f21ca8a9a6e42d8e90cf4ccae290d346c963392029ed2479a065a61751c2a9447d862a2a4cdd1f99a824ccf24e541389335c93d4895312397b6c799b622ed661a832b40c58e1e81d250a151cc96495dc4a0c3481d254a5444c9b499dc499a830d0db8792b81d24eb6521a1b50d525226650d525322a25925e99a574952dd416248c85713a9472a6b4cde522872b28f9908b8525771143219c91f206a723ec3266a245d334a494d9494acaa12e49b9729112b6da669315)
(br 177
(br 138
(k 6 10 0x5db6d230ad6dc6c6d89b6bc0c6dc3c4ce92a8c04459664fc7c46d1f59dce6d917293332d68ba2daf2b23655aa69b9214ad165993f3d)
(br 154
(k 7 10 0x295ae59dcc8ba86a491bb3a6c94d84858c70ef79436e627d852674956c7c36f0a1dee63cd1b4d9955f43a94b65615495691bb0cdc739ae3656518699d470a23f655469255d0f4dec32b2f639a563cd661af0b6392f3cd0b1870f6d83c86a52c2d3f3d)
(k 8 16 0x1b280a349c933a8df431d325c90f42cf346cf45acc39e9b2a8a034d2ba5c495d269a16695d75499e89ca92a8d748ca0295d346393e79a1e27e173dc28b0d05292a294d741af192ca434d2ba9f8d7958f342e433dcaa9491a3e5453950702318db999333c96f144e242cf340d1a2068b1f5335c8c3184d91b73d488b34045998f1f21e9faa681933a4cdc4f48fe45ce42dae81cad0a54d2b16431e7a4059d646575d2561b6a74ce7b7123e40e5636cc794d24b7a52a4c34ea4ac86bcd0f21a9fa570b2569bc0d4b650b8cf5494897257425edb2ccc7ae891266e33d3224aee22cd348da2e99a57493a97116427e6695d254b75)))
(k 7 13 0x151272a4d7442d1a2672b3d23e80d3442e7a46e9a8684fcf494a674dd29915ec9f33290d344fd74a0c372aa52569ba3e1ad6f27d1a27f335c95d1b50d4892b4bc95c7d0a2932b18e86ca52f21b1f3a89ba372b5250d52d948da5e46549146912569ba5e993a89eaa2595254b752666da0650d3747d0d27a8fa6ea1b3c59b663622caba9c3a94a994ce17352065262e45c9ea936b4593d4e54999863d268315)))))
(br 107
(br 81
(k 8 15 0x13350c2e54f9f94f11a6d26edb1b69094f1fe568b99895a2c5cace4ef3059cde661dcb316695a7a30d3390a2de71f0a7598912e4a7a5b2b4352145890a2dce49caa98b4f24ea7885ca9541948567893a9d8a4f52b8aa45b71b08cae67e31c8cae68e22b4115e9fa9c488909954a5ccce6e13f371424293c9be1c830c51953256915468a722cad2668d2ae043161a8d8db2fc62c866e9127e95a36638c54866ea51394fd4311737628c356c30e56ada2e668aae69e1732b50c95a7299d1ca089327e662bc6dd3d4f37b69352da52c048db3c6188b4fb1461a8e67a9e4f03126468b9818cf185666056d24450d26c740d862da48b6cc726e5cc0d322cd0353831515295872b1b6122db2bcdc296ba42c6cc723c14f95a4d865bae5170f)
(br 99
(k 7 12 0xab8ba1e5b5b74312f4f55627a97b0cdb8794317252cbe2f2b0db45d47a1aa625280a3f5d216c693829e2e9b30c53b6e9f1b053cdcbf21e024dcd9a8a8e2daa7cde2b0315f5393751d1627a97a94b94c94351cb591f51eba8b14347e4250d8743e7a97a9caa8baa5b2f5292f5ca649ba8f41b68a9a2c59d04db4bd21938a3a872f08b8fc840d69093ea5ae90f51d1fc084ca94b942cf6c70b)
(br 96
(k 8 13 0x9913f5454d507527d29aa09a44c8d36d0da9129a5767a15e50b6c779b72f3e8db3488d91ebed24be9b52223c2fba95b69290cdeea7517e4ba062fe4e2367512943512550451d5124c9f72a4a446accad10f672869b90d4de9e51d695364ebf252a9a6e234ad34cf7021549e9126516642d1f50890c6d4e7548cd42370222cd2489510adc088d19523352a2b6c84b6d266e4de521dc8b27d6d2451f1532a26b3dc08fa455221231ba9848cd61a1d4cab0335293159b94346d1f55)
(br 87
(k 8 15 0x2873711b2dec0d8d4f9bc041a4e72355308f53927653a95133d0112765428489130d4ae6b330893e8ea13256e04a9912509f66b2911b2ae5611647cd4af8a7b1a4e526da8922e8d2924ae6a919bc5426c7722e0622f335989ba0333455b64cc59c5d1f1376dc3c4566f03b6845c0c49acc4066694b6e9e45cdb2ae4ebf1414fd2718a52cce1a19694a2b4f127335049494f49c93a3a82a795824ceb033bc26e8650db65995353d97172eea7c6e6e29c53bbd178fc8454d2995a2e0b64ba2c3492277a6e3626e5cccd1b5983bc5cb327d96243a911b54d3734e049ba36916d832c9bb6cb38bccca9a870f1971f13759929659b64dd4155caeda1376d9df1b4ad1f1666595d6dc3ec646c87b2c8b8918db6e9f3d15643cad9368dccc4994f2b598a7ccc5d5558ba1f6d1558ba36879f446d4e8aa45b72f)
(k 7 13 0x2b481a7c4353748acc9592e2cc738ba3eaba1e81db486aba2466b2701d61a915988b569034fd3c4d49aa536353e365fa1c528aa9f4a5428a527c49e36b3489332a29fcad2f2f04c95a41c084e70a9acdc9fa37295289bacd2223695bbc568854e54a48acc9fb18cb30d4355ca9cceda4cc54d6677c6e9f3d)))))
(br 167
(br 92
(k 8 16 0x9f8c59588ba1bbd1b0909628b67c2c1332b4351961858a3221e1a8b67c0c99a3687862a2a6d20735434d14393343d1b20643d9c86d2d3d3c8a545562f30e73bd6651c3d936e7232cf8192b0c63bafca8a72aaa2ab1143315de4fd673d79abc45cee1ed0b48d334f92d5993329d1730e062fc9bd2c4596668cf5e618b429f50d554a8d0c50e6aaaac458d2ca3aa3212b6a3a2e546be46e532f236a1cf5de22e45aa35725f5513a4890b5890f352aa529362e90e854559ebb2ce6294286a322cd0f12b5bcfc95c9c2cd6f37798b326a52c349f73a8c4ca2e30e862ee562cd431772b1364bd771b778e787853d1ccf132284b39bc5606c7)
(br 97
(br 119
(k 7 13 0x29227e96a7297b16b62ed2b54c40e4361a392b143235f43ce5691d86a29ea749792f24697b16b648c5dd0e8f0d10a4acc54e935594959ca4298b95242b793e5350ba93e89d195353149a98a42954ab89d939765ce967dc084e976c5596da24297aec91a569d52ca494a7ac7)
(br 133
(k 5 8 0x5c4f32652925293a5f0109936cf35f96f0d4f49e92725d971f)
(br 121
(k 7 12 0x12743c3163f3f1224e54a62a2a274aa436e64ad0d9fac44691e4c90a2c4772cd2243487a3699b94d14eafc22d3a4291f11a47d3a429570247eda23d4a4ad0d48a8cbeac28da52809618c8e74fe1b4b11b599a33d)
(k 8 14 0x10e9d11729434c723e879bca0ace5fa4297e9c8fa4f3f0c79e8c74368297843a9b414bcaa2eee639521435465bd1f29e7f231298f894c7ca0c3646434c721a63e9c1f56e65cfe574b0bb8fa3264d7d59ca59b61a435661ed2b52cbb63d0c47d2b7295359ccc2ed0e4c9332ee9a4ce4e31d274be365cd553146290b2910a62d6cb98919fcf62e2ed331625dd44c5266a5aa6b298b010bb62c642ed8b3d87b6c5c4a3a1c99a8f4d2653a21c995358e24ea725cbf16d51a966d92745d96315555f8a1555369d1365fd4c95936c78091b17e65d4cc78c92b4fc4fd365984ba474d21c9953c9c439332f12780887265b299afc4d9b22429ba3b1e1b03))))
(br 87
(br 119
(k 7 14 0x1031a47d244e51cb552143ce36a521e9392122c9b8189b918c518a690ca428b1629f48b8c5525e6a5242918d8a1cd48556caaa873d545b7a709ca8245b16b6a8a8eb389b9091b0fa68a75624a45891653d45b6551620ea8b6284e652bf236b14f5e6484b1434a14d94346d0d274b14853d5d89aca49ad453d6da2436cb33e94a6c836eca7d294d90fab1a88b329c8b628a52467b3f)
(br 109
(k 8 14 0x39c9ba8686cd4e5202a8d544d8ee85286274ca21a751966a575ca4053daa9014656755456d294cd124ec3480a66a8d0cab8112e54d2fae8a12a867d6d33545ca312b79cc9d31ce5196ca3950a4dd5125f01aadb4b292b4b52f9aaaa4288f11e50a1b01ad8cb26d37679373cce743d1b99853cfc654d45f936859e9a48d92f293012433333d5124e8789d379124de7f653a98910354e6e869548ba06975766a15d4493b294cccf729174bc80a6ecf546aa225371424e879545136539467d550a7d292b2a6a42891cdcb1a885557487a5c3290b1b9999e2caaa90a32c6e7a91)
(k 8 13 0x55d272cd3327e6255d25e550e64ea257629c8f5ac2453253a6d5b51c8c2c6522fcb14f53a479234ad1f2ce8728c95ac5ca0e5589469eca48bc6c8f45846f4e28f3944a7eb12561eceebf2ba9ca8e1a2369fafc8fa1aa32a694cf566f308b9e9ca585532a71b59863cf4a373c3c1ec9b4e84d9170110622d374756e1a19ca30a34dac4a3c852f9b82a95a9d54d1b28d6713f86a364eac5e610f45e028ca74466471b0a3a2a62c5d622ab235f862a2c93a855190cdd9614e8cc6c8d90659c359e166b3c5445656b59eca38a5a899e8ac6c95a028aa6d8f03)))
(br 72
(k 7 12 0x10b28c8faa647a6eb308b868a34e92128e6ebb08ca3e9d23c99cddce85b2c2cd1e236b353bcc8d92e60d5f2661612ec513abbad85d93abf13a9ba9c9799b6c5253a8d89fb9535167494866e8fb3c9fade292c526e4eb3ecaa38a9aec8daceb6ef)
(br 82
(k 6 10 0xa321a9baec86a6eb32369b89d23d377392985b2c91a662751b819671468b85b3c588bba58b351bcc3cd9e0fe42b6566141c5aea41ac52f48576ef1de51e06c7)
(br 77
(k 8 15 0x6b5550c42d3b0d33224982ae9a272a4286a8486b1445d1a56932b38db3bd37406aa4568640c678ba710ea32a74891de8d86844c3521629010d56750c2e8ca4d51a1b7354ec3490a1ac52ae04a489d9090d57521aa90b284991949d728892758a5262a3443cd245b966b3943751a290abb550992de1a638794eb9472994a4c5422ccf36e1ac5208a125e2861aaea435514258b95152922861ac52adb42433720247aa91ba18a70ea4eac4b7868f34781acd4e5266689d5155085dd258a6912e42879adcaa9033be6ab14e8752168b43c39d7f4b2caaa9399aac5214bd7610dca8dbc0cd555608e5435b27d)
(k 7 12 0xa71b677d0477ac456d3a50946e72066da7c4b95a4c8ad3791229d15194c5518b12dcad25c41996a31a29f0b1799de6da9cab811966d89d23de62eccb11ef336f2a0debb25c68a7cad13a2ed1237a9f026924622d96879de51ca3b94a6a936528f558185522495a8c65d9d4b798cf4a462d6db76d1b629dca32d82236b332db21b679a8e4ba369d29c87a7d767d)))))))
(br 147
(br 82
(k 8 15 0x30d3326459996490cb2ce828b9325f19663899a46bb32cee23f2b32d33599d42b6564de469987921e9647e4248d3351a2c4d4e525caf58a4297a8497a425797e519372e56629291aaf6722ca1618a3484808ab99afd962cf73224b39624388b51c6455c059e2cd431667519f672858f0318e2cd2f52ca3739964051f4dd9f0f12b52451cdd8e137a0916999d451a65ce52451cdd1f678b1266a327e95a3f2165c2c3955d589374ae964ad37908b351bcc618f340c55d2d0e176cf292c52372951d7e574a3c3461ca5414d56214352587292571f0ab30d5da1a1aa4d1c95d6e424b5294d51928e8dd2456d0e5eef)
(br 72
(k 8 15 0x48490afc56e436115b5d95b51d8a274bb67d24ada2a8590b3646dc54378fa42d16cfa085fa9ae5484b992f49998a5b9428d364cd7f4917f354c8f333c4ce06858898db6d4f37272535caae8c5909754b4a3d345d6826d2eaa6d7428d422fd67352ea62c86c24b4b2d053922b21ce94742ca3a173510b559735d21677c86aa267371771b2168aaaca08af286bf99a2e9d146b9a4cac534872657e59d2114f0b6582ce9a43b0d1728e85a2c99738a72ecb2a6a859358bccca6a72a4b15b62eca4b14619774777c3467a660db5d43467a674906d5259e65b289d29c97b3d2d099d949d67d25ca4290336cb0975a0b94b2a72a09b42e6eb4962c6460d0f42d7e32ccf3bece1cf4d19ea9abf49a593310ec33ccaec2c61bbe431f)
(br 92
(k 7 13 0x91aacb340c58a42f31ce0874859e61a2e0622cc38590b40d3626aa5a1cb126f2179a744ad1f4de6a8a8aaa15354557e2150e286ef979154d642bb206534caba94d23e85aa9039aa2ac70c7819374ade6a3)
(br 62
(br 77
(k 7 13 0x524a4aeca694d68a929d4845d9b2345494ed9452494c36ca650bb29c8921e9d5f8bf1e6964a5b65d642e5272ae8af68a9242e42162469844920224abca4a429d364ea42cd913a4cb3dcb5529210e6d8f365175ca486aa851b6438874bcdba4a42c503dac4b72aca714ec12bcbb868bb4a44e9624cb3e6e42c5faee56182b14be0335)
(k 8 17 0x1563f99e8516e3cd6236d569d29a628ea9aa5ea38f34b92b8d8752dd0f449355889f4686da5e90a750abb05fcd4aa7294122ca73a8a732b0465b642252b798274b268dd55516f27e073531562156ef39d7e97895bbcf3908ab2749ba9c5994ecf1354bccc3293e429ca9aca5b6af14e4f89cdb57509f94a73654e92f36d3246c22a9a9d2ac4e932e5aa9013bc8b9e655cad1f0a6cad3a5d8ab43501b0a3694ea42fd0147c798f65bcad3a21a55509339516217f1f4e933819a831a9cdb581b298927d819aa745785127ce54d53a6ca64ca4bcdb484b11caa4a658a2922fd3a4cc643bd3b2b47d0ac3))
(br 182
(br 97
(k 7 12 0xda3ca744351f4e96f145325349972aea650654e86d50932c54544c91947d3a3289d0da4ea84996284ed262a2d030d55154e9155697d53486a9290b1515508629432b4651f42954314a722a8f18a506ca8aaea3c9953a274c5455425683ca748fb150a69)
(br 67
(k 7 13 0x141142d11e6779ce6dd548099ea3dd445d3a36b94ba95a39532650e7a4c543bd4e2649d8ba82c51e6365de6d9ce404cf21e77d1eea328a1265ca284b12658a1cf554a5498a8b46d9ce47de651dde2848fac5ca164a119ea3d56ea48517504a7629295262a550db379755551521ac58b83b93662a748a98ab12851640515688db15e60976752ea65162c54554e69)
(k 8 17 0x6d434a0d2477b446da4297d5499a8f750da2253ae513a4c99436e931513ac52929084ca75ca1b66f1b63c9b28928ce5aa895a84779b2892758a5262a2d112589911e7674852faa8a32fd214bd8a21a8927480a84a0a92c528e2ea9b55ba9498a95477ace3ceea3bc99a2aa76d899b6d7e56d1f45642979a420733a4879688a3a1680a7449364859e6aa5749d0f289264a1ba92d4e499224a11213a9123ca75ca43575394ca1a21e49d3f983498a90d4858a28f4d574449424ed24449424ec844e89242cf26cd54b9a164c942328611e53ae513a509124cb1439e9315168a1a1a892846ca8e4de1680d5434512436ce508a1112509d54daadd4a4c5495a424ad01a48892861ac52a889274ad0d999b94728892757e4cdb65d4e59089d2b4f27509dbaaca6528647879aaa151529286b14d29b)))
(br 192
(br 52
(k 7 12 0x2749727c4ea2e464df4119662a2cd11034e97660a9c819675d5625f8aa96543435b647d0d90abc434ca629354e9174690a26a9d2156752d0e23d434345d314ad2669d58899c3543315b650d0d90a6c36c8ac851a4d4c545477a6c77a3c6d9953a4555a4850ac3)
(br 42
(k 7 13 0x39c4dd2b2caaa2349d86a86db14e4f92e23eab4491a4eac431606879ce79a8ca1a3e86c845e4614e92e4f861106629be822748522aad458f33bda23950f1476599f0311a56912db182ef53a1c8c8d113f2b404958d6aa11a5552b58b968633caf3bcba974652ea4ce6a9d2ea9aa361a2248562a6c5588fd348fcd57529b554551a234612425f9b68306f3bd1a9b11f9aa2a654e9554555a4acef47d0ac3)
(k 8 13 0xa3146712248b87b53919a09a29d16e4e94640cdb3bd4e8d2823054e68ab43298a9914e518aaa5ca338899a8c484da2ea5c3a8baa7448a74cc6d9ded14e899c0c8fa876b267374691523f355555a36c9aafc9aa8d32af26e8c8ad232992028d598b311568cdd01aa8e555515a185bd5d2b1ec678ba7122e99a744ccea89266b795e77a361a274892658a9b18a47c72a2a539b49aa72a0a9a654e89d1caba9948fa03354551a18a8728cdb4c9554555ac3)))
(br 52
(k 8 13 0xdb3bc799bc77c5cd113e50a2c799b260976a70c5505554d5625f9336da5e4351f90abc4d5153154245d0d23d1a4d4c54548aa846d94d5f9945fa3d3a5555a47d0ac325a95a3211723cac23cdeaa22e96cac99cdd01508ef4051947949628b5a2e99a745ad4e8b9a299a24a129a8ba361a9b2ce3ceea22aa76d8e75f8368ea8923e8aa844554e9d216422843d94247a74ad242856183b916752b4c5274778e2315124d53a42afc3bcd9394ea5693a429e4aaa6adb142284ea4cd154e90b214d9211033cc9b4e86b3513ae5202186822eda22bcc12ed4e459d490c54728e5a6aaac523eb0a022e8f290a150f95)
(k 7 12 0x1423ca2c55a249d0ee778b15047b53b6c4b93abf21e799cea311f435121d494a3e89508752253a42c841b6834e88322d4247cef42b0c62d5795a3256d3740435aa9554568642c7b2aa5d0c244a761a21486a258a266db26aa3085aae569ba1b2150a6c1ccf23894129c4fb45121dc8f8b27511f909a239e1a611a2894e9155555a43535454c51ce751a253a2468974249c54234462c850a87))))))))
(k 8 16 0x12f46447a2cc7143a3c342ce7a59d474fe1a2bc4994f3f95c8ca189329d335991628f4363c3cad8adcbe5652d21a1c5c32a524ad194e91e2e68caeca38694b48cb94a47f28cee59841a74b68fb2922e90a3c4790e909470d4594b1071b2969ea432b27b4363c7c1229997aae9f93355d2f8d91918e5794b97cacc0ada48d0e2e27acb15d4555e4f98f2b87b6c8791f65c2c29cb350e2e4fd8328c6893f28ee656c849aa669f88cabca39cd9d3d8f91f4f61ef325e4be024b6322a2a0a972f4fe570315395895a8697aeeb64fc55cb790a5ea5caca6c8c62962a5a5f438f84bd8a2ad632b25f4313eb38bb97a971fa89032328fd2c86a3f2350e8e14a2acbcad69d62c8c52edea9c7cb7aaa2758a31e872b4be7aef)))))))⟩

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := by
  intro c hr hb h110 h127 h112 h125 hneg h
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x40080c000200000000000000000000000, 0x1ff210000000000000000000000000000) := bundle0
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, false), (119, true), (130, true), (93, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x40c000000000000000000000000000, 0x1ffa10000000000000000000000000000) := bundle1.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, false), (123, false), (119, false), (118, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x31040804010000000000000000000000000, 0x4b1118400000000000000000000000000) := bundle1.2.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, true), (119, true), (137, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x30040004010000000000000000000000000, 0x14b1118400000000000000000000000000) := bundle1.2.2.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, false), (137, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x10040004010000000000000000000000000, 0x214b1318400000000000000000000000000) := bundle1.2.2.2
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, false), (137, false), (117, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H4 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4.result
