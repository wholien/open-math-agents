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
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4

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
    ClosedState 0 238 (0x10200c000000000000000000000000000, 0xe1210000000000000000000000000000) :=
  (br 84
(br 82
(br 156
(br 139
(k 6 10 0x17f451ae66d5457927de97bb78e323d3e2ace3aad9412ea3afe8a93bb44b92651e3e4ad5f2911e559c62dce3087422dc4eb34d22dc45a3c3fa669d126e35896d316534d11a6b8e32362638e4f35)
(br 144
(k 6 13 0xbf2eeea4595f450829990657ca4af8b13b4f94a6da0febf3d8ed415229585f9774d414cb1b0555169a94c342ccaf6689adb491678d74c49ddf5495fa3c6897623745177315f87f24d9aab)
(k 8 16 0x4d49693357ca466857cbe8a98cac4bd474ed7e276bf5d92d5154725aa2cbc5a949a2ceeca11ec5768a2d9d753dc9d92b10e844b6d26bc7b5b52b6c93135cfe154cd48e2422d3b6299e669451fd3b5f976692d2a29b13b5223f92b99ac69a2fcbb4355329e2de76a2d2448cfe0a2d4cd54cd14fd2b94c6c349621a44eac6da594e72c58a35cf54c4cdc4895e26a233c5da6e5368a65434a6aac76a765e2fc96a8b6506e2ad5bc4d345fbb68e1945fade8f5149d9d88f1ae93aac9da4e9d1165b8bf9dd166a514d7684bdaaea2abc9aa56c518a8323633d2e9994c7c7191e38e5e3452b9d8b325e9dcfe0a0aaa293b0d344ab92251cfc4fa76d1ad6a7cae9a20a4bc352b948991165bc352923ce32766b13)))
(br 66
(k 8 17 0x1211227195640aec103459092147e5a2041dc9b1c50255aec47aa25b9fc47a263a23686d14515c65dcc44370231cb6ca25f4528b1b2a2108d255c343f9128f38c96a629d0bb2747f3b93647a069a25f0d0898ea633f11f9f89bd1637490873f913218291b4844bef685d14a2a5ae3216b71764493b3b94afc2fcb7a68b72fe0a38c8f27652d124e08c3924494ad51e1dc7123c9b40b3c8da4e6d49d17e71ada3daae95d16622671b44e5a23c95aae4224e9fd15214b652c9)
(br 76
(k 8 14 0x11349cf550c49d1ba4aab1d26a8ea76aacc4b52c2a494725c8125e5950e6a12f9fa3657ddc57d0c8d9663a6048dd260a47c275926292f67e8d5598893a672f292998af93d554b11b5f9a30594d148fa4e86848c7c9dcad279a8a2c7c9fa4f1346e62145629a267ddc3291e5596467d0e3b5126a3f9da4e8b328d8a16529649a26790b46c3192e7f275f244c3daae43712b0ddc869279a9f276e4442e6a8e9da5922743a88a32cc835b84bb647f21a85b0231a8d164a48f2045196b1316b0b46e772d)
(br 56
(br 176
(k 6 10 0x2d2a28f9206a31d1ea50e8b3523a7aca4475350f6abd55455f935688af678f915f1d66c849fa56157351572b8e9654a61a4352b8d97750c9fca6165445997668cecb7336432d)
(k 8 15 0x2364ee7e4ff1a4eca4718e3c693b311554ee62cd0ab2063a49e0a28735414559031dbc8693270227e6246c9d4fc71abe5345236324f9aaa6a2c5a93270223e8dbe4115031db49831ed5723b6dbc9554ec9f47662344f938c85cecb794cb423c9faae3a9a84347ea1b34bf2edf216c8f8cd8e8fd433d50264d444fcb527652276621433295640c745f93f64c14938972ca86b88afc0cd44fe768f93557ca417667e8c3a4faab31a29274ec8ed547c9033166855c75350a1c759af90c58e83f3d66a812629ab26a22bc82d55514c440cd498a6ba928a9abe49aca643b124e9f9558e93f11e2511b12e949d98889a0a8e91b86cc59a4ad3b0ab8ea0a336ca64cc44e96b35a88b52db3121b5116b359089587b4af021055f2bd6228cc63dd2ebf2aa44ee20fd43b28818eb342d8a1d44cd3f946c5083519433fb265b89))
(br 46
(k 8 12 0x545054c48e9777ccb4448b699ca496844dbc448dc9f1dc341ef0a2767b5f91d689361463dafd128f10d969314b6be4b7164c53b49e9246e66e325a46e929fa86a88d726ede1f4891b898dc4c94a6aaab22619c8b4d8b7325ae2257e0b2a1cd4a2a6a98c766e475312ab2d2266bc840eade35e42658d84faab314b5357184faab31484b2cb46297f3516a5997f1d4789a8e41947b4ae3b7120a9a9a490a5ac955dd48d9ae898658e8a8cc455c871a544b4a92a899448cc48d957216690d38c4a92244a3caa47563544c3aa3212c6a8ccc1dc7d3491d4ccc5b896264cfc81a429dc6e8a5a5215165238cab2361ed2b55d145d97e4fef251c9746ed2a4994a1a169aca65b4d)
(br 166
(br 16
(k 7 13 0x364486bea1a6a3f0d28f28c8e8a396a6a44e423366646d0b4349d2ace311833544cd2ac6299a8138c7383133868cd4bd3323627d033b9090d204555d63a4866b6d25a71921475021549d26a9bd161b5724247ce39992111f1d9da6e40d49103219691345d219a9ec8d85fa04ab908ab8e88138e6a53d134761b2b)
(k 8 14 0x35c9d1564083c99481d2aeb1d27e8da6729133bc88f2ac99cdd61b4b024cc99e065226f034ad490f38198b344795640a6a68d556058d98b645592b4089d86903204c998a6b511465b99aa883da3c2de9e4f912810f695aae3a4ac9aa56a38996515694a249f85933256d98dcb4a1a624ed1e205ae2ad1b4a48e2524791f222ad1b47447c4cd74edee35d1311f3b449294f8d74c44496e4c59e649561b210d727495a6e99d15518694903a40c6e4fd148fa36d95466245c45d139fd1495a27519a8b73355125638cb638c8f205471313f0b12ba7acb1b9682393b35def1b08e7b93e8f2f64ecd77b93e811ae478aaa2c364223ea4b35452932129290cb65235))
(k 8 13 0x3d464d546baeea1943dcae276d1490a930d1556491b2570bb291b4addb2d2da95a1a1a55635ccd28ac5408968e43493c99db4629ed1f1d0cf3150245cada178318a7b22f6d4791345d3a2674586cd48fa4e3d41d23e95a4e372269f0523ed5662097d4e3e8dbe497bb48fa3765968bf4dc5a9ee35ccb1b17e8f17e819091349c8fa2e546276f08123c7ba75378fa2e47d17938dc8ba269f103219a9335243d464d16e213e5ad15f22fccf76c8423d0d2570b46eca485db2d12785a2e28cf74fd278985d99e8119e8f90cd4aa99a20d499088122685a5d1b96ca6c235)))))))
(br 72
(br 64
(k 8 12 0x27c930b32b60a7a96acd0853e48da27052ba539eb350a7a2c753213481a3c8fcfce320a6106e2590e7f558828d54d17562bf11f82893c1489a4f3522693a156619447e9b05588a2d04ed4d56acf1624755655c4d66293d24a18fb3b47da623e9ac9c9da3f1309f53e8a9acc59e06b4527e8da15356caec498d92a8fa23c9a0a6ac63a76a6a4d20673905679f4925850523299ac33509a24dae24e274d1a88ea0a6526a76a3a4d20a7d4c94d3b45a68aa8887544d9d6c750ac5)
(br 88
(k 7 13 0x1fca9a8246d134869ab08d43296a46924a0a623168a5aa645a941a2889b169a44e0b3908bd767298945575f24bc6b99b5da092126493ce60a2fcc519e6299a2713f47d179ca62908e69b470b69b903478b569976ed206474fa3f8a3b3cbb2fcaa504f926289d34b5c74ed4a87d1ed6a5d044e0a5ace45d6693746d8a93)
(br 76
(k 7 12 0x24e7a90a9a99eb311da29ea4e60a0b6bec14416a2852e86b0c2358ff0511af5214de1eaf92328fc168e2bd3f4ccb39f29dce49fa675d23a89d466abf0ee1dd19479134761a4763646d050de49c7428cde4987c49e9422e1a4d4939bd5cca1359b9948f46cfa46d0d3b449c750ac511d5f9ae49d1d6791d52cf721da6b5)
(k 8 14 0x1bc719ce8706d1f48537a6aab27c15e368695671a4ca38bb21c9f33cde21c9f9a92623646ed6a39bc73a1c2fe8e2fcbb3786d1966aab2269aa7c628ad66a4e0a11b6785dcfd563353e6f13f3521a164f529e3655a4e3a690e74393e2ccb54988fa869bc9d1312643ab45591349acc43afe0a2ecb511e9a9ec4d4e747a1c47a265aa7c2ccb5b59519a8bb4d4d2ab1765991b5aa4e3a5d23a9c87b21a71a4c9f2ae820ae6f1c640d1e7b2ac67a7c7219e392e86f11e7b236869c69311e5d95e9f34bb471876a9c35c7ce31264366b135d88d9c6cf59849c159a2270d4dca38ba3d51d9aaad7e8d))))
(br 87
(br 153
(br 147
(k 5 8 0x22e8fac29d26a4e8b147d1452686a7ca447d43478c92dd0650d2b4daace3)
(k 8 16 0xed1f28688f9fc144996e950c9419123dd1495b141a60a769f25588529f05648891ed622156e1bc7b1ae53a4cb70f742aac388f6b12672a28695a6c4490ad729c6698a8f38f561c6790e237a2437a147bbf92c9fa9295a2e4b52b8685da3ce38c90d909053e43251e7108f29d264f9e4829928511f4ad92769eed21271b21a7196c8faac959ef562ac9727c53a4c5f9eefe351363788f26cf65148ecd495047d9c762249e9fc15564ecbb3047ca0a254d2cd4988da564ad56835b8791363293a7b4c98420cde4651f484f61ec3db044db2532136c91c6ed589354f92b38c835b9dc66a7620cd39586699276a0c938d886a3647a0c9338cb62fc8f11e5fc7c53592a75d8a12247d2146691d60a0d5628a5586a4d51e86afc4d57e60c7c5fcacf68d))
(br 144
(k 8 17 0x1394d51d23f05126b13242159e20cd75b9052159222482ce56222c7b16e4710af720a76ce449a24ae3246badc59d1f53a4c9c912b11d905272b1324cb1b28a8292b49e8e4ad13a68ed24e5e49e6ae311d469625260a08b23dec8927c71089a192f8f966ad14bbd8654493f4d28673a9682ce68a1dc8926ce3272f527345416aa4ed130ae32c5caac9e6a23482aaaa2b3cbf3250b2920a4ac42da43e1126d19485258654d50523a95308cd256e312b47d063dafd1a26ae326e4eab0d339d1a23e9fafccd5587b2eca3b3562112cd4988524e89a36470d79aa0a42bdd928f20a8e9457694d25e95c748ea53134681772fa6d15930d)
(br 108
(k 6 11 0x1955522697d145162643a5f350ab24d2a5553ba28ab8fa2ef91492773f8da4e2ad458fc147c849c6cd31d11746ec24fc95c6e9a46d5a24cbb1063badccf9ca344d5056484ac6d9e99)
(br 162
(br 147
(k 7 14 0x2cac93b482cd48fa3a7c91d9591f4766a8b91452e564166b7d19b490c94d60a66ab47ca2e9acbc5051d228ed264c956a5e51e2e38df25051d958ed3269244d054be6a2511f33cde4fd17a387b20cab6493f45dda47d1d9a9b4679768f9c64749ace4992289dcad174d6fa2c4cd256923265e3255a5b)
(k 8 16 0x21b2f47ca588a56a932b04c98d552ee5e9894f085536529dd1d2f7c8a7ca53b1932fa484bd0a69d1e562635b4ae2f1b2764d53b8ea621769dc4d1d97864cbc64c4d1d958719aeb72822295a97d1c64aee5b9ae4be8e49155a3aee6b95535ccf2feda2fea26998a5b2ee4ae8e6b9b6361935133c9a905b2a34a6976535569dddc4156e9ac74327622154d2286553c8949864ded514d55b4107735d6e5359276a8eb18f89ad6d431571f8bcfc4ad1a4c956324a0a359a214cf2fccd438f929a56a34994a91945d1d47d630320a51d41535293b5053e6d21ae59b04379dabf34c8bb351a1bc4fcd48fbb4669172dadcee4ace316ea3c6c9aca59f39))
(br 171
(k 6 11 0x11347c9cc5c8295daaa6a9693593895c7d179f92b45d139cca45a4cd9788d1ecb322c9b959172ec9b56ca3cae7e25e95d3d134c672193654d65b0d226e3)
(br 45
(k 8 14 0x2b65069f314ed2f2dac68aa9591d2ace3ba86bc4d2fa8cfc414ca13375308ee5748b942cd468e367ce4476ea29f2938eba33cc59cc9c18b29434ab8fa5e5048f38e261962e1a4f54753115a6292a3d28295a7698d7456dd636162651627ca565a0d2669ea98a548db144c56246a0a659c92919267c6cab38e4f6915a4a4e32ad8247d1345eba4ad2f47c97da65a21a479571f08d9a8df134646ba2698c5e7223cab38e4e5d498b049d93ba0d746097e6299f390c13260a62da6366d)
(k 8 13 0x23d0d21acd4c51d071589f2f523a7c9413e68e20c459ddda9512d4c592c527249d397c8aac6c4597655c7c64cbe7e4e6930505bc74d219f3f828457c86f20a693d4b2aaa82c751a64a144ee364a64e38d2926b835b52b9f8ab38eea50498a06a591d9fe059a256506629dc6c5b471b36829aa62524a4b027d20b6d4c4cd94c9eba415292ecc0ada2adea98afcc516246b3486a5271b3e72475172fe414c238d9e4e51a9327e4ea1a49d566f25aae9274ee72ed24e4a67e96b271a2345248dcfe0a2151a7ca4c5051a829417c9bca0955588f5215f24fe0b472729490512a8290ba9349ea2548da163aed0e23290a82b26d26d)))))))
(br 107
(br 85
(k 7 12 0x7d11aa292ab308190a5a42a3e2059ab51062662155469439329133f4a9394fd0e0ca44cfd3323a8cc9d463e43755444cfd2990adc4b48685f4f26d2a5149347cca1b48f99447e9e32936959a94d4b4a79373110e4dd147d42b2497a663d692254a32044cd068d224878f84bea659a7e8321c899692d27e90ea49fa421b8d243adc98a5e43a436713643d450abf)
(br 73
(k 8 12 0x11d3d53531462a3c8ba3e44ec29d1924d917b59174867e8991744d3a23e8eccc89a3b3f1135bc850223ac53251f4522e8fa2645d21ad92144d1718a4b0caab96e964bd1d47d134867622e6498a652049d45897c5d214dcdc5b99245d21aa8b77a8c91825516e64994f5a288fcfd8a44ca34866b290d24c91a51445cd49519592102cd1615ccca3ba9f670532d8fe8b103516288956d0b25a90a2d6e26a7726d670d)
(br 79
(k 7 13 0x8f434214718e9324fe525d25e6f2268c9da94a3b350f74bd36359274587740d068125228b29378992366ac1252479da514f531502b11374a4ba378999a85b28c831ad02b50d620e16485134588b28e76b7)
(br 76
(k 8 14 0x42c40d4e45c40adca74391b4b91e6b12e4ec40bd4853bacc9990e4aa2644d17ad8b325ca71130cc873091a939ae964ccb725ea725e1625b414748190a2510ab516b3316e5392e7f366368311d40a521de1a4a50d44eb6465130ae6ba583bca489a0676a3145475318191b195ea194d24291b4352a5191b2be9ba3d6220440c649bc3481a1b1b7b91b4a43b90b0d1b28197a6c226771664da168a226b76c8fe49c2590f1f09643c4d468b)
(br 70
(k 7 11 0x6b46c8529c4ba2c94a1a89a32a30fe3d4ee27f1b4187f236835f9292750d4391b1950d4a93f4cc8cc9d460ee4aa2c215164fe368328e26b71135b835cfd395f8bf59bb4a28ca4a94e4b90e23e81d14f5255663d546b1)
(k 8 15 0x2fc32c843ccbc3ba544292a4d6424fe5e692929d90a6693f979454d48590a0481a2e97a1c4391e4a8872052e133d7894cc545ad9bc870e2814d881a048753a0c4aa422426921d4e0ef454d52e8b065a292f1b66a5150a252554d48543a8c90a2626f2144c8a44c721131b22cc6114418e4de1150e0ae772144a90e8309f9ac8b2b90ea36495b22d0b1124598c459bc877c84a9dc872cc35a76a308dcb53b2d8654d5b2154950fe653b93746d0d42a2cba2548521cb310d4aa0c7a90e16d2a1fe26436428b348872cc0dc8935a76a306b5194242c6b44a0c89885909218d8572cc832267e8b40adc254ee1024eadca74389d2052e0970306d949dc948898d871479293b98c2488f9d9a424a524e91e871573ba069d877aa8628ca77a29ea814d8973d44ed1495598891124b90f29113370b7a28ca5a9ea8123d46b1))))))
(br 67
(br 147
(k 8 16 0x34c831068f0f94863244a049d46c8d9024e8c92c51e1dcbb29d163d88f518d10ed3f192505a28f558b728cab41c7c5b9462ec7b0f5a49a38b23685e8c5347864a6a68d2c85a36d353885a9c5b94655c7d062748f2ac479571d0c9a48c99fc6c62aba7cc65374f19211d7f53d024e95622cab8f83b6da5b48e3791da5931a0aec8eb4ca89f23e56a58992ab4784710a50b4c90d2d4e1574b41d0c36932418ae2ecc53251e2ecc93150227d3a2de37130b5d147f2d54e4d8c1344830ed589929b558cf33442b2454d614f94ec54085bd04c93b5354ecac51a727ba9e27695a8c89a32bb2d88ca8cbb28a7a90b8723845a9c9a9da58aec89a32a3a58954d4c689bb99131742c4ac65564d495334c12dd06e3)
(br 137
(k 7 14 0x5338c8f1325158a58a6c34a5e5a88da8b3f62a4c48486877225033f4e4b64fc5b3b4c3cd48e15a7aa3ce304d20742baa3a77a593f3dc76a3447a4cc937aec458bb22c8e1028b4b88b3792b1831b41adca7a5e90a727b856b24ee2050d4d8c5418b52c4c93151ea31da2d66a25a7bb15029f04792ac90968d5d91742c7f4d8a0c2c9b4ad4b46d064d4f6bf)
(br 142
(k 7 15 0x1bc4c9636b27e96a42b73b4499da572a2a58bb28c6b20c9b23e8ba5ebf29e4dcae7e2fcb581897d0d2b2fe430d1a620c98a5f67538992dd7e1636b3b4b795c6c9face4fe3e53c4296a5899b2b4d93f1ec4d67f4123e9a92a42cad7e1a48d3b506ab1a62ec9b20cab5f841ad44517f05669354ac5a9b33f256f746d8a811175f858ced0b16a6cc6e9e2b4b142d17a18a32ad033dc66cb63e8f)
(k 8 13 0x27281c64409c647c84b99a67193f5fc6c9586497f2b8683b94e5fcbd2b9085fd3c5597f2f17f3f8d95b38d2b1f2bf8bcc4589f23e72a204f9a68f9204ba4684095c81a3e6d52483a2826cbf90cbc6cc6c49916518ab28d071f828ad4e44517447d1eb116247d2ba08ad94a056a484b728297d0c368ae1150647be48d4a82e8e28162b344a4ab978b14a6564be322fccd15c44a745f906ab17e811768f8f8204994a56ad31624cb049faec1da42a4a064ed4fa98ee2de7ebf8d86f4fc9fd9494ad48927e2ef5))))
(br 77
(br 85
(k 7 11 0xb525a4999494c1464a544de669595397a324dc978d85f92d538bbd459962699052158212d535f88124d9b1d12a3d5626992947505243356084aa571720a4aa5c3da833764873d4c4b0f6b103e6b20a3292a612757f310f52848ecb59a51d35688994dc692852d215822152d2859327)
(br 76
(k 8 14 0x4bc4ce530b1625fa5e7bc6c5cd1b58937518a3256ea11f2d36551305ee4ce0a2366f204933b53597c744bdce28d2b9b90dab845cb5517b9359fa3620b6b4d4939cc4c6091b2cc6b26e898ca8f5fbd49b9c625f493452b1031d29295c6d0b45f16414599f4f526ad4afa9daa31d236409c7bf2168da2f8b1c8d134ca2a66c1368458cb29204e3abc9caba8a2053549d3e4351b539466992f23ab328eb16790521b1d21a71cd529608a36492d272e728e9a9a4409929ac0cf52a651a157f31)
(br 79
(k 7 12 0x933e497a271d26b0511d3e6d63785dcc4c549a6b371a64c66ebe9053782ec166a0d698dac829bc628d698a4c82cd4cb2912676a6ae31f294a3a828f94a489c76d64750537889cdd17499134166a76a3c252c1314ba314d30d13b829297a945414f528a82b3d624c52722ed3365761333647f06d349ba6a94866a5f1d4a6c23dc45154359f69a4919aa8a8a44eea4fcf7a69747ba158a81)
(br 73
(k 6 10 0x3d9bc309fc4166e6898a8f1ea8298a770de2d9ce544a10ef3b9baec45cca45cde47899d3c368f799a43373bb4c9d8f78d8f739c739de2618a59a52739de5ecf23a7aa62a7)
(br 88
(k 7 13 0x5b1dc3d63290a163d44e1e473470ee3c8e2c913aed0629dc36926364ec4a9ddc61fc3598a77098d14c53ba06739f4ca2765b071329dc98b9d0347974479163f89511671a77452e9212433b44cb2a0b27648459c72724285cee8e2748f769a4486764859276957324ed3b89d23e0617f477a9ec4b5213b9ce33cd3262bf26289ac2a690338914389968a5360a01b4d08ee754da29745152da69258a2fdea81)
(k 8 15 0x4bd2111f13106bf21a1c4ca47a8c4864e26f212372f98893a2e8f242672427789847cec199f29dcc57e4bd2110d90a373124327539a4436421de2644d3b0e239c1f42cc57e26a6527e93c14855192110d90a373149d4e8111b97a42486629393b39c855f890a4e5510b2d1e5467b086c86621de261fc90a3e4e414c512a414931b0aa4a98b0d2865066e18a828e54189a3c174695d8899a47d6486962994de44c90cc52713b2e92f3ea924155a49d7659d149097659a0a1747122d5449d7649d67350fe5d9210554964a142174d2494526b75534ba3dd0ac54086f26e7ba4e7f23c8290a772361750d909494ae4ec911b42e9244e1a282814a6569ab14f6cf))))))
(br 102
(br 147
(k 7 11 0x2428138c7b22c4a9162851a47c234bb6b1164693a8151d62b30b32da4244c95accfe4ed3712b2b129276ae8b11ab33b8c93171b4a48141adc4a5054091a5147f4bd62106814a495a77375b9454149564a8c4aa567188b234955994f27f1b4844fe87174751e1bcb3a9eb7242c90e28141aac9588f44ed64dcde44c7720d6e08eb14b5b0924ba97447529a29ea82ab5029f)
(br 157
(k 7 12 0x4dc25d37498a0d1562b32fcb708d16eb1689316dcc59f8b7204c995c4c5f92d95c2c588bf25eb350d37828a3a5fa125ea3a6f8b0bf649f29cd7c64d268a08ec94a840ca4b15ac844b91e4848f137358eeb729ecf4996d4ad411dcd333d162e6c297f6d4ac9fa734159862cfd394cd471f17e4866e0ca8b23493948bf2ce3624c56966b727d0224cb127d1f1d)
(br 167
(k 6 10 0xab99a5f291932b17e5b8ab24c471b2524fe570b04688dabadd0611a8311aa324c41aac4616e51cad0b1bc7c8f97e23e8d20493418ad5ac8124d1f1d05d204c98688b46e7e2de5713)
(br 137
(k 7 12 0x28c8d27c6f1461eab328d624b4f54fa048da56282d925a9c9fc8ec851647d3f4dd464a50520a94a048d9028d41adc1a63a8288f588773d50223d1a2168da5c4091a832d68dcdd6e236a5cfd216789096a859213dd2c9096c8b4f92129645cfd46930f64793f485261dc9327e90a56835b896a0c7b5f9210da1bc8d41cfd46c9)
(k 8 13 0x4851b45c99aca62c7c949265b91a46d1f58bd497a6e2de36504c98b94186a16595412fc8323e3f4520a20745648cf409633117e22c8d5988d418ab33c9347c7494a164cd3717f2f908bf4dc49899a4cd75b28b0b8f855a043d93e69956933262e2870b1274b2ac7b8e82fe5f212b71f15a71c6d1725e272ab8f8b78da2ef521a8d8c98b881a675b11e41c6d0b8fd147a8812dd5a718ab2dd7f31024e7f0b2ae3e46d6b9ba871d25ddc12729868812728d3262e8d96b11e5faad1b22c3b97f0b8f85f5265b893b5cdc55c7c47d0e3a0bf9ca6299a6f1b1419ba66236731723685ca449946b5a368588f235571f23e5f90d2ad6647c744763)))))
(br 62
(br 137
(k 7 13 0x464651bc8122c12b213b8de479ec76902b11164796276a343b8fe38c7b4792ecf0b3925514ed322056233d1ab328a909b251521364d63189b8debb3f92b4b8771fd6634494892648bb47da3451663587ae5c793b90b211ce7f10264a0ad9458994148d11ac10d945b2506b7071a34b1688329026b38c8f6798aa31161bd355d9625a8b12d59e39c854ed8a9f)
(k 8 14 0x8d0d24c88f8ee41adcb34694758b448da32113274ee4223e8d5d96ad315622c55a25624d532c112e558b13063e20566418cf584893d54e33d1e264ab1a76b2dc62bb4810a7a18bb2ae3e5ac53c6e6e4bbb929434812ac5b8b78f9dcb30b524916a8a3c478bb42c6e46c96a7b182e8de1dcb320d6e2666ad12ca4f9ee50d1f5d96a29d1f58b4c5986f3b5354793553b3c1265a2fb4b27f674be8a45881a8b1453a528d956c1938a328b1f09f5d9ee678b7306568f9dc5d89a96e659ba524de36132c540a9c4f98a5a9628f10218aca5aace7619c5458a5d9827b1fc3490a6ca2c2ee8a6c8678ec8ddcd4e4a63e28e56771ee174815a9625458a8f16a27d8a60a0e9f1d))
(k 8 14 0x429123910a450458284576a4c9f1265b97e811124596ea3881081479ed7e1e47b22582b112a215a22dda60c4546768991d4f4e57e8d041255262428d24cb3a42b76988d93a9327c4f957052c447d4e41a6455c758246d13096576768991c46e8aaed944d4f74f23e4163689ce44a93ab10d69d8831fe36b729aa491ba2847908e72de728d08d2586e13d03a7aad7e51d351625591a20d6e4712a4291a3112923e7e93d948fa8647d3c4791a42a7da269)))))))))
(br 79
(br 147
(br 155
(br 137
(k 6 11 0x26caa845d5cf55d555a9c8416f53445415da973f17645943176b34db44458f728b6b4d9594a57656499a5cd4968cd30eca136c52cc5aa86822847726cb3a9850a666b2b)
(br 136
(k 7 11 0xa5cb46294231567284ee19e912954e335372b1b25ab2e2d59e137535ac52d2d773f07726ea64fcc18e97527f4b9689baaacc555362d51e29566d12ce54ca8cee0a5d5460652ac9d6096a9111e59b0c5aa969735)
(br 140
(k 6 9 0x136b50fa26d414ed8a4ec619dca7b3cac14f054f677211222dc4716a7d23d36d1256be851dacde5753d2565d1beb218a68a44c31769b35d0226d6eb3)
(k 8 14 0x292774ece715a850f9b4885a2ad4295ee5886b9e4ad518a535cc3a5cb4624712156a2158a4fcf74b53256b64354ab959a2564ed2de7e0d3490ee6ca646c9cf599ab044a454e5a811bed655d49366b223d4a1fd335bb344fd762ee661dce736499a575f28ab0aab6b2926cdde3a0b33b97542d5ce718256b64aebe4999434cd7650d3355881294eda5c16b2545393549c9126c99a566eb050d5a4ab31d162828f52f35776d74156f5539a63dd56a6214a9aaaf518269d5ce70f5aaaba9ea86520a1ac9b2bb050d65293657636557531293d6ae738a76c95f2f37550dac6c9434b9a839b0426d6af707b4793659b3cbc9422451e142c12553659aecb5ab2408b52b66a2ed4a5153d4d4955ba9e7721))))
(br 85
(k 8 14 0x2749fad41f48f58b3414d8b20d1e1a3334dd3c304b590a6a445a26b82449b6096b35222d1a7a9c2fea79fd334d8468fecd5dc35cfd061ad3304e34d514b6ee4767ebb47890ddd4f431463fa16142c3142c1336fe444a1b3885a1cc33441fe2240b35062869fdfc98d3d361114d70244535b59a2c10f6b553cacb5af6486969f94e30dae29d4b54c71139b5a971910a4ea36ce52c2a29f887ab52ece52efe6b2965712f52f2ebf9fca7a19594d59732e7f1623ea2e8895990dfccb9ef6729e56b3)
(br 148
(k 8 13 0xbb4ec830f6a0aaf4b08591687699064d47d29696a708bb58a4d9d572435385857d9d7f9d860a0cb30a659dfc419676762e96d72a61bece66d0632f57738a9acd2115b351064cb469713039dfd366b8bb478f9345214fcde18a66a3cd711e6b9666f0a74d8a7459769d91f0e19e8b26d0629c9994e9b2ed3b698b52ed3b73862accc3142599866b14257a2c4794ebba5d0c2d5025b84dad63a858bb42d119f8c129711183139a8b4a72b5136cd274a1b05a34f)
(br 78
(k 8 14 0x9ca866b967170aea2b112bce7ac8e73d6829dcac3d4af4c90b6c92b45d139ccd47c9173e56e555053d5194552d4094a2d4f541515465515549fcb6221ec8b226bb42d3b16662cae6b6117d4c91a828a0cad3f167175b97d2344cd64f92c505409594154a7686cc2c52d67174566b4528297a6a4f5314d5398b8829ea813b632133358ab545d8f62cd2b133358a87744c8f2cc2566a68a9e222ccbb22c959ee2e23cd726a68a9e1753)
(br 169
(k 8 18 0x68d24346f2a4a648922e90ce41a673d3d3621645d3d67418d1183130a562cacee53d2b090e4c4395a86a7b4c85a0d4e42c7b22dae7311320e8616a61a0c9b9587b50d130ff2b12d9591d662aecd30c9126d3b2ec7b44c1eeb3669861fc732158b2b3b861cac89a86831eeb3b38d150c768ee1ed372b0f29fa5b13a7867cd521344b35388b1667b6ba040bd134ad4f4d8bb3054f4acee1ec8b4edae2732126b155384551d4d6b2792aa8ea2e8ad249909ab053f90a2f3959b542ed6630cb16b8bb1773f3469e26c8b42cafa96bb89858a2d3b0b63791d69aee868f)
(br 106
(k 8 15 0x1ce5790b450e72bc85a49354cad495a7e9a86f2a335a4b044bf425890224481285f21dcd14acbf91e9592b599ae79142f9ac8d74ad430d74dcbc4cd0257533ac94b3ba49594ed2f4d673212ee9f94b22d1e26ac12d5ae1dc9b958b530495ce5671720a9aa5e4f5353c8b54c91255cf52859b29ee79cc4c3c8b15646f608c142840a156b190a190a922b2792251928250e77492e889292a1378acd24a4a841ee564fd673b40891204a11e4508f34927650a666b15)
(br 71
(k 6 10 0xf513f9d8f7a5acc8ca2a85d3cac8d94b4e78e965364f539e2e3dcbb29e77430995a962d71ce7aa5b132763d5115394b42c9acce9e296b52c5ae39c6f1b27aa76969ce81296863362761)
(k 8 16 0x62dfd67262629dc458d64c4ef131a2b38ee832264753b1ee3fa672b18b13bf8ee31531a7a6cb5a2652a7ed7135b59766894aa70d353c83a184fdee3fa66a7a6c8310b629de56106c108a56b46260ccb553c95a86d31a2835393f26c7b22d0b6b9cc629193d56a232b516bb13889ad24f539d2dba852adc6bad4ac9f282a3ab342826d0ab730cb3166b54c86b16b434c442acd5a5ad3308ea78a52dcb541d0c3eafe3653bb3839b14ee2dcc325ab54194315946562c54dcac688bb9aa9e31656a1a9c689862259b1327e0d74b1ed3b2ecee4ecbb27ec5556fe4ed4e4fc7b2ed4b4eece1369d91c9dd9ca7a188339c96d2e26317ab50c8d5fc6299a771b288a776729e56b313f6c93f889ea2953fa49513dd3f9db5ec281))))))))
(br 151
(br 154
(k 7 13 0x14595a96af14a4de2651aa635e7ab50795694a5a93a136a5275b22af152a33313b3926f2d4c8a548855c91acc8489ce49591a4dc5489cb542c309bd6ca893750a6c9bd2c318f289cacee07f29d37212971d1371544ea65d44e95715217519e91d44d1ac115b2334b3d9312bd132965661d2d2d5364b616c51424c56645e262267710f4f4d84dc852d9b91d2a69ecc54ebb)
(br 82
(k 7 12 0x2ec35ce2256599ae718e93989d445987fada7616653c8457c3517958a75dd0c2bcb32d91329d768d1760fe999e473668bb1cd1d6c82da06b31b2bb4287107c949b35322f3d5aa6c6c91345d2245d3ac5083959ae4d94e8193b44c9b9fa6625ca735e5b0b)
(br 73
(k 6 10 0x18a2cc832d8d75b0c1315ae57d2c3045b46853c8686346325258b3b0ee7b9ae0bc7735cde35cb6304c52d5062427316c90e4d039ba6c45e263dd17143374daec48936899af0b)
(br 118
(k 6 11 0x16951551186464a89e5295a949224ac9e52960957284af5dc8495a165dcfc55cd74dccc90a328bce4a9a7e286432d)
(br 55
(k 7 14 0x1512daa2a629dce41af55b69ea3668a284ad988bb1771d535299dc8482957285aaa0c542d4ab6bccca1a6f031864650b5a8a15d98a4cc5696b212766cc5503bea043b8b30ef2b44eae4b89de1d574cece336e18765596d7b6be3c30dc641a26465ae15e42a06d519af92af29476d22ccc12b44da26bb3b8a1aa31d1326ac551342d199e8d71ae9b5448eb16a642d193154759)
(br 64
(k 8 12 0x48440eea670cd98a76f72062d6428a9e44662a9d226a18c33891330e3244e1630cb32ed3640d8b2d13babaa2a283cbd47bcec5a99aa136642524a116af54ec90b66664eca13662a13ad69349bd54669867981df4898c344e8644ea22066cd0c8ad44e2485158c890d546bd16161224851d4559ab10b6bda06b30f2c3142bb4d881da44fc8e5aa448eb648ed458b59056c2c59a6c8d6690b4ccf723a89cb5a226d7615b1d206d55358611d4b20d8b8f)
(k 8 14 0x535394550313685a32628a1244ab7526299a2a9c90b8189ca069b42d19ba8b540d394570e7923a6a91a4ed6294855a6e664eca13667245d2b4362a2c49981b0455d3643a066c99a1429b988a16b84dc85159dbdc145713e642859758c9218aa27510d1559134666e7191719b214650d7c9534dca5b8d0d8e85d8fe3dce34322633d435ee42273218aa6c534f990d44a4b15196a91542ca8a165922e8190bcca548a915caa3b7128b493448ac35323147523262b5499948225366bc550d27313464559764f68650c71a88891a5368c98b1d2422862a50cc51cea6a29434666e28556245c6b11625696928d6a5dbe4aa913a2a6e718c13455686a6415a9b9090b3168a9cca4bb59)))))))
(br 153
(br 83
(k 7 13 0xbb0bba7951464508a15dcd4e6f50ab24e9e364e74dcab398c12c4b57a888926c1316629109b9cd76a525669882d3d573dd06559214452d242d99b8418c59bc754a2ab377a9372dcaba862dd51a79219bb049baee629b2beab96720d3742d4b359354847ba0cd3243374d956d71ea4894a4d9c6296ce26daf3b)
(br 77
(br 155
(k 7 13 0xb5304a9a522a353acb0cacb34546a694b5c25aaab4d512dea7310936996e6293f30446d0dea19b31182a1bd542316071729ea29292dca52ed6954e630d13f4b59a5a9825d866cc55f5b8b14152d628b14f5a64b6a311086b46d65da564b5a619a8da18c1444609c640b6454e432d50d6e4b4d962c744ae3a2ddae485054f58719)
(k 8 17 0x434e34fc30c66c1d3c485bb60f3685aeec98f94d521bf85ac86b656e8620cf94d50da78b13146aa1a94b04b59fb5c485196a921a98a9c8652868bb2575343490a16bf869a6b21466b64655b4ed0ba791995ca4e33bd5c85abe526d6a98c1bf953c58b58cd835fd8bbb97b2ad7f9f866b04af15e60ddd3f234285aa478af55cf686484cd1629099a37e6caca7a90a0c988c161d7cabad8670de419e466cfdc65653d142b1334579ec57d6e571721aa98a1cfcde48432d1442a04619a2e308966a0a90c36be4a4e3121ada2eab95b9fb5c0e75fad9c6959dc66a0a33505e19195ed2b2335bafd3d06b72428c8cb8bd7f23c8cb5c90a3a8c87ed238c8cd6d2b3b91d4667a2dccd3151af7))
(br 107
(k 7 13 0x4d48aa42d32524867ea79ee20cc38be6c9f9ee9722f371825a8c54994620d874b2ae57efe2235f20ece4666e1ea9ead4b12be9badeb61469ead4b1a59ac498b552d4661890d6c532d8b52dcd73b0c1a49422d439926b1296be1a78b316b3a0d43ab886a6b1d46529a7c2c4e90b5a99aab)
(k 8 15 0x262913d452529bfa6e444f5286cecd2ae2762e52cacd5c7d59d5f315519bb0c28582474a56290d0ec629ed5e57ce71eca32ced3a78ab8ed861ecbb18a3146296eb63048eb165614b9f5d9cc3da9623ac5959774f12145d19ad8c59592156d2b284a32b4d61426b22f5b5db0e6e7708914252b657609d8bd7d4b4dc2385e4dc772b4ec22ebb4eebea58ad5d49d4b5519b9ac9baad86244a56882acff432359ae31ea444812dd9a3154a18a608af5739c66ade9e3146aa1a5b18a7b2ad5e18ab0a9a88c5c3bd5c1acab8bd6c59eae85a5d862532b42cab1826698a45c4a48f576182396cab57ebc3154acfaee2b6a596cab5797756cb725d87671cf4fa18ab83d531aba5c5635956c3335c6832322165d9cc26a796ae2ec3a185d9a6a59563bd9c62b9e9e3145d9cc8cd3c5195a1dd7655b0e6e8f))))
(br 139
(br 156
(k 8 13 0xb34ac6ca94a199712a60957671de5652e6e2dd352968ac32525acab52e6e2dcc50af55a6e5613a55caeda16e52cad37a2b34459569f84d9176b2ae6e1667f1ec8b2aea62953518293a5b5c5be6e4d6969f9af1836716e77ab8c1738b7dac9ad2cb3d0c3bd5d3f5788d1829b256c5256b70ee46cd54226a62d2d3f0ef5749c4c2ecab2d2b9dee7a3567e5acb59dcc5ad7699b8d538eae0f6599c69b2ac4da7abba98a9ad38718b9f1c7575ee5731)
(br 138
(k 6 9 0x4ad0c589552c4d59fc846b9667197f5a46acf686166c317671a6ea61aa9b38eaf311ae2b57f2353da189b30eaf3519a26aa2d64989433d618d33150e444772cd5e262f71aca2d6cb31ed372b)
(br 144
(k 8 14 0x46422dea73be452b642cdaa71d5c295aa479574b0c335e92295b3530f23d54214258bd55ea49ce554e7a994312e69cf425cd39eda4e717fa1a9a2dcd39ea9355ab83b51a55e7b4334e972927ab4949564d9a98d538eaf310598d6fe11ed946a7a26cb338eae44cd7a5cd4a99564191e19a9bad89b7189b2bd6656489898565354dd6d4b2adaf3f136514689764fcc88d26f065155d329455752240c459fc45a348197645a6ebe35cc38c84db04b52ec52f0648b0e6a186bb0bbafd6d6e1dc49a6da737)
(k 8 13 0x7395f2911b350ee366fea197bad859abecf2b2635308d8ca86476929e94338ccd9cf7f59c4d9de524f44ddfc4d9dd6798877295314766b57052d0e522be6b4b2e6a594347aaa2ad662adae5a54b13657d6ce32b6a0a96d7948ada9655b5ca5c4c48982314d350d1356e8a182732ecd35aa6e6e2bab511d4ca52acb044ca53453666a122a2a742b6266b8abadc49a848b4db0440ad25a6f638eaea28ab2cca548b3457b66633f286598a5b5d459a86bd4d45988ab13655ab75d514515866bd2e6f03))))
(br 133
(k 8 14 0x2274314b2b4ec4d471cf69610a8b16aa2b0535252a9cf68616a87334a519a9b44c50b0e562c2810e634d03530a76989b29d832938e775714b9895314eab95953183459dd7c9da564d53b4c52ba793d29d3b0c18ed0c1f5433168a8693b2babc0c5b541a1a969d89b35d3b5389da6c9da95ce2d4c130d2e50d4b35c29cd7a1a574525616266d4e871d296a9a1a52c5894b436894d95c4c5894a1dc9b38ca76891d264b129656295f214f4356d4b9aceeaf2d0418eecd244a59591e7188f23a9894b2b4388f38c52ca5310b76694a2c4ad3b9c72ba785895a5b9dc8f1625a96ee39d8bb28640eb6958c52edce8712b66a8a4ace39891d4ae9e4ace39dadc4352953d2b8e94f38e77574d87721c60a5c314c14192eb70c5305af41abe4bd5e273f)
(br 149
(br 155
(k 8 12 0x30425aa762c74a52a24351d3b9c6cd2229090d18a86ce521ac83e96662cb63a4750d484a5a2b0c44542565864f4f54847ca530d6690da2862967570b162cfc66cb48696e69c863a9b033d9a9b29e1a16c7b11d66a6ca762826d9b1150d3c4f65a4b63a8c86196e7d16f672a2b325aa190cec9a98aa88b322428622315623154b690fa61936999695f544b7908ac932c59f8b75445092d598731428b4db167313)
(br 167
(k 7 14 0x10d0c1439ce8326c5a90d60a9c235512dece2ad29508b79898a0ee71abc7915e52a54a3142abb361a1dca726e3216f6716ea11064db1627392869898a2862229658d0cc58c8cd52ca3868c5286272d19e3b9367185ba0c9b888e72dc5b9827738c9b86a273f0cf7388339eae13a62942869dc40a0c9b38d6e10f592c54e2de67a0ce31698ea9ecf15)
(br 159
(k 7 12 0x358ee71c745a541ac9f29cb3462a9425cb7418cd304c52dcee16d66af18a16a6098a4715f67418c123ac53ba1c6a941949562ad2990a2a65c8d33c6095e778690d2ad2988a6c9686f204b71c6a58e84d966d538e2a5852988cec689823051a344c15b834d649913a6ace58a28ab755d3713)
(br 171
(k 8 14 0x29c66a77292a2e314a5aa6a62a74335314ec0c4f6772d1aa2a6734a44296a6993b66a046096ad57b87ba05610d940d165b1d0918e91d4384a5ef1d4d89aab25bd155e4e52d61861d9d599dc648e94d564e613630cee539cea6334a539d611a66689b61d4d021a64dc7498a3aa2d3461d4c52cedaa1874d54d3b718b515af52945ba876916ee752e53212764d98a669861ce73a286299a61d4c73d150213d61cd5c62629cc45352c53a54d4513657cec26dce26ed7312b2a4ad31d6ac545a9821831d16e60b34e64745bcc4cd4d89a89bc78e3afcc51d5155f0d27ab4ae68ca965448d1129b14645add19909531ce4babf3b8a93d1c74d2245998b1918a999686258abda33af29a546a694e5c1acb362aa21cc8b5bd9c6a9de7313)
(k 8 14 0xa5c7471ced1323a0be279711d4d94b89dfc9da9c26aa1898528c19a96e8319a4658a772cd5e4851d2e6b4c56764651d4354b22751159a8a325bc84a9a629aa7a275539dc5418b9f52e262bdea2de62466773973d9c8aa422ac6f4d5112955e20c773988b89890bd457c75314ef0e1136aad49ca42d1156a993ac1296c57389edbcb78e3276f7152333921b215b8a12431d0916098b3122a7a8cf1ee629b27a14ad554e433b5393b19b0d4649d881b09568694ba9c84244b5314cd399a6c393bbdc56cf5f)))))
(br 137
(br 159
(k 7 12 0x13b2841a4895da965a6771d26aab94618b3b56cbb28657d435b9e6d22dc9b4491118ab12967226d57514a34ccb49d8c19a93b534ca9a6d22aaa5de595ac94d3b476da559448d8d3673211456089b2e671937793c89d306b2136c14c85bd4e7331)
(k 8 12 0xbb4544e9827ba63390f255e5226d324de732d26e8a8a1097ab96ac109b9b89babcc6721124dcdd4f2a6a518a4da8729099afaaea7d065b0d182276c1a5aa25656f59cb7acf432cf53182b396f4f8a8ad2747915a4eca4c12845aa8a51a665a08ca44a37bd9c7396f4f9ccd4505359b84cd2e524d48894b6916e30553436869aca44eaba2766b19182999689d304506ba9ac6454d35529332d9cb44bbaa65de762e73b094b0676a9951a5b9ece22c4091e564af2b2c16acecb49135331e9da5a73d2ebe4a457ef622cbbc589bb5d4c4a559a191a8cd2c234b74652e355cea58d5afceeae5ad43176b7162529aa2955daccec2eeae226be55d6ea8d4c96aaa5bca4284ae8e9455754b8c89de4d6f52eb294cd66f21))
(k 8 14 0x16f090a339f232f739d36459575f29635915475194d94b45d5c5ed36459564b5398c89b2ae2a86d3c26b4b2ae3a1ae6b22cab26e5a26c4dd4d4598cfc6a926aba7e16b2152c90bdc90d5f164d5112beabc8519ad95f0b390a3a4f63357a186792653c75110a74793b19a7cec35c565354dcc42c494a6a58b049ead5362d54b3b908bb5ad531373b27624296dad3b4db4c305366baa6a584dad4c19dcd49d81a4ee46dad3b4db163a26cd78c856d4ba7a765cc9dd3c9b34d3598c44ae898bb4c4a86a8d66a62c4ac926d5296762b2c12b6a5a76c39ac84a5853ad6767a89eced3652c7f65c359375b61c660737))))))))
(br 89
(br 147
(br 85
(k 8 18 0x7f26c888fe4d91a911364a4391b4fe46a049fa42a109d88a0a4148d5088d93a9fc448d415221bc8f0d2134f6979f2471c48d13a7ba5a7f409241ad223d5025052f5091147ce246d9c4091a4590532e37555293d91e23d554a4feb12c2209c69586f23d362c4fe469f40d6a39ec8322d1905741916710f63ea6cce19c409b48da448b478a1204de2c48f8e4409b53d3fb0cd51161ec8b14b35943a39ee6729d22244398c891388491f488a6a4e94237555293f89aa447d0ba9aa227f4684e8c27b2344dd2b3d8fa4299c3e9bc26aaa949fd36c11164e91a235ea1fc9d5287f234fa414828dc9a88d29c7f8ea328da3e6b26b2148911102338de47d1c204be379ac50d2b7aa22969fd36d1046d153a5152145850cf52133490b050a334a51f4feb7)
(br 155
(k 8 16 0x2849acb54514ad91326b8fa265772dd36c12aacd19a9486aaeb6baca824fd412429fd460a5d5513644cb066a27e9ab0452b667a2aec1336aa1649fddcc113fbb8f46f1aa7ca0aa0a6a8da28a530cd72ba90d4455d3b58b342cabad90956191a588d94cb046797626b4b29757c1d148fa7091408f626a4d8fae74682edaca2a5a8128b595889a8a3274853e936c526ac14c8cf2375f52bdc4889111646696c14c8c13352a304cd468c1336524acbbd2c5de971112b19719aa10b45186d914f2d2969db351e29d855756714a5bd252b16f3f8dd944d95962ca55d850a2254eaea094e8b09d88a3290a6c52aeed627f418d8aed4d4195ce44a942205223e89b6a8952749b1364e9fc8f618911ee71a6d3214d8735c4af024acc63e9fc9ad154ab5)
(br 65
(k 7 13 0x61d2c7b1828b0a1458f6a595c6294b1332b6189930d1a0ff2b52a7411cb5b0a8a9489129c6798a992943bb0e962b4d1465163dc79274515298c8ef4b3d91912251a5a95312908d2c392b5312a9d0d94d5593e51d35891334a290d165681226a18b630c99458f68f1492558268895d1c95c7c7f618d92b495284a75b8ad3445aa048f2754b1b)
(br 165
(br 90
(k 6 8 0x1ea3e9114d522813544e895274fe2047b47b0c4e87f539463549d3d9454ed1b0fe5b1ed1ea512b464f53d8d53151e99)
(br 123
(k 5 7 0x2048d1a228a916294529c7b60a6450a5ab11534ae3689a2ea5)
(br 178
(k 6 11 0xb0a92aa89930c50d4a88a6bb18e94756632e3282b5853b3c9930e224ae8e29ce33554b1b0a16696750d8250e5b292aac58cf2ee2636551b386cd649fa268ba96868f)
(k 8 13 0x8b0f79733cbb18244d7f61b5cb0ac6a9aae29716e308b718cd484d92eb4540cac4885b4788112a398c8cf30ca516cfe5544a47347294a2a3a814451a2533f629612af552438b19abfb16d71aacb88f1ed9e28ca53f977132b29a94a8d9aa116c3334d140cac33c765f71a1ed8f5195f9fd9c55d02acd0c8f911f251555ac943949295662651c94a05598c9592063a364c1888bb3448b2bca4e1d3f0af908c542d14d919e47a8a949c6cd28e949c6c123dec5095aa28859688d26582284ad2959a4ad5523cd522290a32e327aaac6d292529aab345c88d5514a9a2f1b26a989219eaaa8cb8cbaa36409aaa2cac679771318666b5f4e214d933442a8a66a2c66a8b875d46c99b3f1c694b06f65d))))
(br 175
(br 149
(k 6 10 0x484af17fa394ec1214b50771fcab8fe43d58ba9eef62447f45b8c26b915ecb5b087f22dc6a9a048c91645519bd917466725ed6a9d14a27f7559d2a898911fd631b)
(k 8 17 0x2044093abb1773b16e0f8df1b0f74e87f60c52aedaa1757b18a68976f7409dc4c5496a8d51ee81b0921a29498ddfc6a902294d52741ed4a810fa9c3f8de07c6f2ec8ea328d8f63dc3e37dec48a8b3b3b88b4ed4e163ab14e444ee44519b1deca4a3204f67cee9b1827bbd9773bd18a9ebca727a8fc58a4a94b74d49dd644547b2eef68d9599d8cc9e8bb4eeb26fbfb8c9d8b5bfb164e93b2c37f16f8b40b5c3f945485533d9161ee8bc5847a6c3f9ee8bb596158d5311f7b62d764fe371314e18aa733d133d92144d6b0de23e2d16565352946f5ad13356c5d4d7627ecf07b60a9c3d887ab19e3054e8b14abb9d89792a58b8c52aec9cbdc294f65ba9e3767))
(br 115
(k 7 13 0x9523485142af0f24287b5aa6c564ba456ca284999c96a7d10aa52a68f8429aa9ba1ca417cb71dea6214912368a9484ad4d29514a98c5a2a525d2a6354c3909b24fe8b7b1884890a45cad432393f51d431464594348d85534a5ee2567b5aa04a39763e445cac22c7b2b9768fdec62244af295ee1ed6a2d71347d432f62c53d3dd172b9ca744e9163d93554e264ee868f)
(br 55
(br 215
(k 7 15 0x5553f50d5315ecf222509fc506c663db3aba7e60e86126a68b2829aa92b3a5e47d13ab9b51f6a67b1a215e4edeca9d8d865b94a2b29ea42e3d58e35cc90d0d9e16a812763f3b0a1679571ed4abb2922eca0a2e8665c6794abbab921526762dcd72abb518c3d9f6a78b292aeac6b3a7e2ed49584d712b1f2ab1359ea71b135aba869faa65053b50d3f117537185191ca2decb540a365ed392d53b2b)
(k 8 15 0x233a754d4722c529ec3db2eb3e2c2662aa0899294f73b2ec23495608a5689390f642ad5322437b2438b2432b50b546c9a24641bbd84ab554514a4cc451945e725aa745291a5092a628a5334d71424ea7e31bd8992947f14aa35aa04a9a7e5953b5067a66860a64d52952a234812645da965f1b03fdad8b4d976284998d88ca2d8b14a4cc6c9e0625aa048d93a6aa8462a6490b044d89d9d89d266364f11e354b75191b5092f4c8e44d9058d88eda54d114d452542d5136998a91526c5162a28cd64ddacbbc1866dec4a98a47146b519e5bb643695ea48a3da949b3a84d11ae99a08d559cb3a7ea9c4ca9c8462a8e5787))
(br 195
(k 7 12 0x4ca148d0313dd02296369119735cce4ed533b95e9b0ee2051b38cce254c52dc50a34ae8b09e578b73ba8c46d6b4ae8e38e8625677a99fca3a2e294f76794346d3b318812648d2ba3c62ec6a99552ab8b9d93f2aa22d51b0d4e2646c816b8bb1871b2325571e97ceece51d2f63caf62cc5a2cbb25b6b0ad34642516333ba18a546ca394a9ab543b8fe53a065647)
(k 8 14 0xb54551945c334c595df45292b5bd4c9d9768ca2b4516e5795363d472f8fe2dcee51ccf3d976274af4fc3d94e3bd8ca32ee76e308db5899254851425dac97f04e8b1ec4ddad2b121caad73ba38c30f2509ec90a366a4854ad528e5ba5e26c8b4ed2b2ec6287761dec622dc9938cd511b452e87f1ed6a22d2b2edee811624693223499b587f2444aa64cf8887f514d52650228aa492bd389c9fddccf0f63fcbd4a2cab5e94a0cf4a15bc6ca398f51d1651cf65d9514fcaf9d92114315214b56a9532ed3b4ac1fea66aa8a0ff53517225d0ce54ca9dd4f254c90899aa94a68e65ab4596154e7f7b0bb4ae8a1fc8ba9bdc4b4f63fad5020ee3fdac5891a4cc442574a3367a50adc54d2fbd8a12e9ee5aa049d8762d5026aa96365b)))))))))
(br 149
(br 157
(k 7 15 0x15161c4da8615e729fca41439169c679873468e8f94f7b2d6422847d30c2c4bfa3a6e2a39c8fa5ca723289a2b579c89b3167ed50b725eae55d374ff561dc7bbd88aa35194d4b751b8c3382dccdc3c8515458a4a94a1232ad23288c0c8c93315a899196828d6f9169c5a68a94ac271dee7e4fd2d5aa041dce74d91a5b8b79c65395946463154fef60e262a64a55a88f94f7b14e8fa2d0328e729d)
(br 87
(k 6 11 0xc1284ead511b4a93a509221d516c309d619aa7b0e36089d489428d135718914ea9460a8630ccf354898b2aed45433894544c60c751a4e49cb8d1b4a461a76324353699)
(br 77
(br 64
(k 7 12 0x6cc6c46c0c94cfc9fa5a25d178d82f19b471fd1646c8b3547ca52cd20696afc5bb3c63910e7978adc54a6a5321ab86ac54a2c6caca62a296f21a395b121a2d1e7f7b262a2a3a486b2564f24c9f294c34a893fa286929279464998a8971fc77334cf2de4227f914365a5d0a1a52a5a289922f5d23529898cf132aea52bf316622de3af7)
(k 8 14 0x3e48d145a4a727cac498a642d6369fa7290ca43ca527c8c12d4911f53230c8d122aca8a98a64930d2ae1139ca43574dc9be0c8bdbcd610a3bd5d37679133d49fd1460cc6b6242f551531a3b5488a064462a5659a3348da968a4b4d91aa52dd46a91a6d2375f316261b55f2b625ce7a38ff7b2d473ce5ea1aa5b94a3114b0d3dc3f8bfad9ef3998a749ca5228f03121bd8b681b36b23346c932a5a288aa434712f2f237177a89ba2f6f1fc9ba7ef78e89fd6c7f17e96a429fa07473de62ab))
(br 137
(k 7 11 0xb12642c52e5193250ca44c8b72349924c342652e2661a2649733462a6a911325092e7d9ba525714227e8d316aed518a314f22463255d153dd3faca522453244559505356ca044693f5b93fbd87d26aa57b9592652986899354a55a9591bc62c44509ab351eab72d68ba96729d)
(br 97
(k 8 17 0x2238113a632af6b25a90a95291415ae8e8baae234b7d794712f2f60c97921a3aae17cb87f234b7bf897234b7b389ec6d2d2a694c872a4f51540c4cce452cb521b692d4e44668e8bc6cab2729d4a702f52ae25cb74de36544abd0cb79085acb7afae7492e6998a95796c749a89d8c8949ab1f4349aa96b7929abc5e725d49d2de8b1329ad4462b5645c5c356af6b2929ad762a116a8e5445982a8dac6094dbaaa35d90d6412e7fa887112eab9fe860ff159a91b2428b5b8992758b3131e3ba3e3e4991323711ba3a6e63c084553aa8c0d394b420563217389acdc6ca334722a8ed5ed62444aa04b12654a4e65345)
(k 7 9 0x7f2348c8b13f91af51a22ac818e8bf98a445591a23686cd23a418e24e51a4b5399a8d533686a51a26a91950d314894312a46946b76682c9c45b59a39d51a2a3455adc55d0d4a28c9711a62840b166291286468a35bb34306325b91af50b2a196e2058a2074546a94978b))))))
(br 151
(br 98
(k 7 13 0x1bc46cbe61e5d1f29c469024c96246d1511a931267f2968328d22bf236ac99a3368a4a63a9d91b65ca72774356ca64ed1b2376756d375fd849b8b3a6f1b2ec4bbb8cd040c6cbe25a46c6618913655e54d3f1378dd26767726b192624fe3a8c8ce7b9154655346cee8b9178984722ebf22a6199a9d9deb62533921b2d20651e928bc6e6e5ecbb40e869b)
(br 154
(k 7 13 0x45461a0468a7464ca3688a9a648d6083fa8d535f9314651d484cbb5d132422862b43bda6c3d4a5b19ae235534d9214fc60a7e8d287534f6f6ab15944ede35caf9faae13657cc55944f262b298c553f4e521bd873a27154fc354ab4699f3926eca99f2db1896c4d475b0acb0cd72be424ddb13b63a2ac772362e30e334b2c657936294afa28af26e622bf674de26bb)
(br 161
(k 7 15 0x8d54c969154ff37631aacdc0c22a94a5e8e7387ab0648c853f28f15cb8f7d79af7b2c6818cd26cd7cd91d15323582346a3214553fbdaac8aa7e4b5154fec64fef75b22ab18a7456f681cec55982619a28c898c8519b49196795123acd5151b4b0f745d374d95e3f94ebb)
(br 168
(k 7 13 0x13913a3c9b2aca72245325920668a7e8f8d99091f8ea27771da6ab04ad9ae3e5499b8e314dbe9daacd6e428e8998a95389a6c9ba3e57d1db1871c85154753640d5352586899fc40866c851d47df21af1d47e9213a911fd1f455139c9473b5328d1a229abe9db3b2b6a5d66424ee9319)
(br 140
(k 5 7 0x35e5af945c3d53b9c8f530cd796d24a4a8ea59ae29b7d1a2939d94d4dc7ba04e32aeb321)
(br 77
(k 8 15 0x2778766ca9aac4b85b25dee738cd30e2e25ce745f5e55c4bc6d9bcb95769d532ed1b4ecef730ce46d2e8bafc51cf725e368b9598a93b2be435b33656d53c991545ec65186b51cf78db5c55e1a9f95739ea68bc4c435534fe2a2ac9739d578e9311ef611823dd1b49909973dc90d1c90a4dae1564b97f1b2e6559575fc84a3ab24cc56b655cd154d3f89deca49059c9f24c8d52ac81a64de2422c4f3691ce9bce4d921a81a2e991219c9b244d174ce846c9059c8b54cdf5262437b1330d3dc3b8fe9322a3de422668b7d4088523a89b65210ee4e62e7b9fc4ddf2b55285dc8456d624cc54bdc74a2a2b13ac921525594e496a65db5f)
(k 7 13 0x38c5dcdc9b8d6558f6c344c898d12650a5ed0d3dd3a5248fa27456093d2928fa2e89d159a8a89dca4529db493e64224ced51c494a50d182d51264568e7694a81a744568e52aae72485153346f1223fa42d08f2a48d79ca4c8a93b90a043e68a2ae422ae72a52924cbb6be8d)))))))
(br 137
(br 159
(k 8 13 0x4dd2123b6d1da52d0c2852652a229b31422e42a2adcafa8623551888cf3566a4c54a484a35b88ea4462e3c46aa3112a2a198aa524251aded2791022973746d260f74e94281222a0c6d6e20462a3ca9a754ad9182244c1a2a2a26cb79089333ca554543314b72c96133cb72948aaaed5115afa865b98ab13c961514cf1024ea949daddb35923e9893728b314b498ded36454468d71f0d54dcc44dcb6b650ca89c4c5236962dea2ac2812ae5ab56760e24d98ad91b34511a36a7a912d636992a646a821169da64a52c53a9b8aed9448adb4d50636264b147943314aecd5ab39)
(br 144
(k 7 14 0x171355171ab532a71d5344ed438e8d523c5aa066a354afaa25bc754db49e49da8a2c268db422cbb3f8551bd1b57a188ed5caf4d8571031d20d6e15ac12866b2909b8d91e4088f14a819ab64a28d157cb75466e57d5516b4b9a8d52fcaba6cad988ababf7b16fa72d6775909eb54b19d8811228f9aa9b1927616252d0c57a6cb79489b2deb226d192de9a23e6b39)
(k 8 14 0x163432d6c5977372529ed4c4eaa62bcd9a294394a7a2b662364a15966f4b28255545a18d154e6e2b49b989539ed5c9888f9ad444c4f24c8afcec5baa337688973dc2fcad98d7ea71b1eeb2aba5454b286a5ca49493341868a2adcc52af432ca7b8f2136c52af4394da488a82d92ae55cde6b8c551a66a657d9928b832bf6d1ee6b93b9b9ed419acb42cf4311e4e9ab3b9a93b22cf72dc975bc4756e9ad7c9da6b6716957e622c65b57a9c54a192d1dc4caa25bafe6e1332956541536ae26296cdc50e5a274d598d5ea6143aba6f5d1434e9ab6754da21a35b30f3b1ef6f13a47868c7dab679a96355c8c957b5a2c62a322fcd19ad2c2be86abaa69b08d4996252aee2f39)))
(br 139
(br 156
(k 7 12 0x46d672c4bf135b9d2c55a97590bf2334bb194b4f5212c6da2ad4bacb5c26ec52dc46d0ec62428b16f6b16e24541a1aad4bac93f47d214a6dacd1368c9c66894b3b943b48c3122a533466962d74695f464b72965dd0e7aa9d14619ae28a4aa44b9aa68d9ec4cc55572af6d4d88b0d560a6c3f8c14daacbba187713f54e365dafc4e9599ba869b6296d55d6f31)
(br 159
(k 7 12 0x66db4252cda5d0c46d9a52b144d5ea16eab56d4b668c51378ea63432627acd522514b552d8c908c12acbb56eb2515210d598926922866296e9ac74ab89348cc4f208d5750652131475835718291183452d5329b2da5b536365215156e244b59a991594b5a1b5c869ae8f8c5ad8b543686af)
(k 8 13 0x14355c336b250dae35d5f31543a2cdcac97e23a6bad696ababa254bfa2cd450d569b9433168b312ae15f43a28af2af1d9a9459e85dab7571565d8b4d8cbbadd1662f71416296e2dcc5a994526ca0adcc5948bf594b50f6292bf1767726d22a0b14b79b953234b6a82b79ec6c2dd19619ae365191365bcc52909ad6d43619432af5b4d8a1245ae47c889155ca1adc9edb5192b33516e8ca6ba716e3e5199ea6a28653912e898a94af7b9434644da868ccf452d6d55e8729129a2cd56b210d5629555b8d5a3a8a264d52c68626cc52b6b72b65597743a08abaa75f156b750e7a51cadd5c5ad36ad9565dd0e6b15)))
(br 141
(br 159
(k 7 11 0x11d4ec4cabcd719aa29378e8afd9c9714b479d837d9ca2d1c4c922975794528b516ba3438ebe56e8e2c4ab4b9476b9519ba6c9ca762c63e0ef3b2c377b3945a396128a9b9bb142f89e2737347c66d9edaa096f27290a4ccf262a2b8c98a8b5b4dd365a44dd499eb65212b6a3d15ae242b89436d28b1550676b7)
(br 155
(k 7 14 0x594b509150676535475068ac31414ed45a4a42d723a66846c7531336c65053919b4520aaa8d95968aa6a831d21aa4a43314d94511d652d676276a4a44b39ec5fd05875f2227696518ba2d1f32234c335ca6d153134eb296b3b4894e1b29cb36835128a98a3a17cd71b29b27286ebc9e336824754eb728a29e764e4991dc4ca6e1a514a0a76619dcb1891505869dafc7baea82a6e92c5)
(k 8 13 0x29aa0d44c5167a6a835b16756eeeb19af53062aaa8cce52da6939536522be8222a53adcc516e62ca4a898b2d1866bd06a6334bf484a4c645fd44a4b14459263797e4bade771f0bfa5d7e2bcc34c6ce0b77a94d5068b394b418a91a6a8331ad89cddd7f1450974d98731bbd6d67a98aeb8c2ff16bba5c909c6a72dc2ee921ec91b086b24d2e538b2d25458c83b94f4954d8a29d6f679dd7ca99aa6896316e9b2bd7e96a529e8b69ed152965897e96a522de7b63618286722d6529edb4949224f5b25ad8d9a2be5fd6d6747c9c9294f5865788fce54a5511f9ca7a153b694ef52be53a709e335394b53db68bf2ad5f3da2aa09be8a2721332db6a6c908b5a4c64365539ca83512924f6a690addae5551f35cb496a53a2a4889b2df0e970a7464c52decf5f0c5b39af4b18a16b49346da47c55292d7488b58aafe7747)))
(br 143
(br 157
(k 7 10 0x16f35440ade6ad245bd4ca8951d39a11b4afc886d16f492bef61a25dd0d195ac84a0ad2a49322648da889923a57ded652d66a122bf62945455415bcfc539760da509776f4e8631631950c51a428d315aa182d52768a26a6296ebf3465339)
(k 8 16 0x4c56f0ee1235751d7f0d282234d730e72988fea3a86d523a6693f6b987292ca30e6aa18c38ccdca985d5950d4e58627337b1877465ae2732957939102d70e717cd79fd8c3165247abef68b15eb19ce58d7e5ccbfab921a99ec2968a989ea2349128aa53d4962443ba0c5ba86971294b922469fd862fc2b9ddae28b392833f4543bc344cca48f578cd11af512c4899b6316d5ba6a264d5a8b5c868ee234913fb0cd6344a515e710e3510c33b97ec528a7aa346195f1914a4dd867f3dd6c2457e569a220d1da88ad346861ae718c85f10ad758d6e19a909625f30cfe29460c747a8beb1b34c317e8cb5d1aab26aa191a1465392b1d3e93147522475310ee58d7e56d154a1bd5ebb))
(k 8 12 0xaf96fab8d56ad6f2de53d5f16d70975de32909455868e486af5b24228f3923c81276324658b6709dd5daa3351e51d5626cd72be3235457cd5418a84b9ae5a8abb2d7c5ecb56ad5e3a4761b4310d969459890d514bb91a4daae3b3f04d54b450bba18a5adcc6428c8a5ac74913635ed655d45b1aa75f2c633cd7a5aa735316b1936c58e8bf4d42d4f65393586cb428aa1d6e8e69cb59d8b59ac84b296a1e5ae2b6a5d8c47d14cda962d6b75916a2468f3b61c660737))))))))
(br 69
(br 144
(br 91
(k 8 14 0x9b2a6ed1b23c9da348eb1d41529105515150f28add4ba0369a24c9728cab429132268fa0c9310d34a6c8e9ea93a9cab60a2486a368a8874291b608ab0d31d3e59a2ada2950a198657ced27106578954b947136489b29a8eb4439b241ad3681668499567d2548326e35a6d828d0733e94e29cb20cb1b2ac73348733e4f215651164398c26690aa49a5a22571f2726510b0d0fa86a9a336723350a731ae35cc242aad12434d7106351b21ad348540a9423a61d9cd61028329c4194e470c3399029b893949ae86226575d5492bc93a26838f8c9236791f28198ab444a722be52295050eac10a7a9c5489936cd3993744d2b29e3619b151e502b1)
(br 93
(k 8 14 0x42c5587baf8734e50f270525575326aacd2e4ee31295647a95e50ae669a6c55a9c4a5429d95e8f938a4aac5095e9b1b257a3e2f4313b4d858ced22528a8cee362845094a771428f1ce678e67b9534a67239c8520aa144a6ca793844a6e2f37126469622c456a1e4e1493ba8444ab5861a48d204f90dab14886ca9c7715b495297357c7c5094a284358cee615c509bca1c5e6e276bca62aa942770d9989429b1426b2ce93a3ebe294509c458942529fc5295a50a369713)
(br 88
(k 8 16 0x39913430772e9027ad5476c14409d440a94a3893bd4ba1d48d4087747d4acf2628995593b248e8a793a26d115e2b49b1364528b552eaa2aae698f6951d48f937056187721caf26d9e0fa9b44da26d052ef4ba2045920a2368ac93e42e9a6f623ef916446b24693994d0eaa6974519a6ad0af8f91e714495924ca54148294b459cb344c45d51d2a4b9a638d5622495578d32bd363d493abc4dcfa9b53b041429b2a67307d4da04ab9589f94eab23e3e19e61a044d94ed52ac66a3e8628e271508198c7939d4e34d365589b2355e11e40d142e88f76a548f91f25c1440c54a56195911e25d1c5372abc9744c536174753dd1e8111e3ba959e3e46914a49a259a91)
(br 87
(k 7 12 0x1ec73a1c3788f9a47976a3441aac4a91f3891f46a4c18e6a3e4e71545698e4e8c8691d5362532b50ca6c7c8fcec3e942418ee4dc4c4da8a39a532746b24aba4e28e83959192af5149e3e47c8fa194726aa3c9dc6c31924ad1f5288d21a7126d42cf2861f4a146847b24a111e8993936cd)
(k 8 14 0x334868479754d4491ac90ae1c53936927ba92ba4a84524ee2735f5254243473449020d226c9e3da3c81256736c81ad8439d3539668d510673204f211a3f9dc8948a9424ee3225422570b1fc8d5284ad432724e30ccd2952715c2c3354a7f64aac43a161ace21b4359a4874d9134ed27469ae1ec8724d29235a61927507d6a9ec4e473939924ad1f73a1c2461693538891275092744b8c252a12164ea707f234be45d863994329c9aa531f93a0d56c113149cab11ea35285594f2743931262a74d848aad8242c93294d3127949f2ab669275448d124479c679464bcbe420c779592b9b92d71877159a4924508ee793e4bba72ce508a14b5c6899294ed2da1e44a1aae46e8e9d8575092b3bdec1c73745cbe4790e3b9cc359171ac8ba0c778f94214a9120b1547a2586ad)))))
(br 139
(br 72
(k 6 11 0x4448111f478eead28423ede23ca2a51064788f6688360aac931026995a50a6ca39268f91351c89a86f747c9362986af03e379561b257a3e862949f9ef5f24f4b1be264e51b9b86b23e3ebb)
(br 108
(k 6 10 0x46c9ea6b3952b0c64866cf49521d8660aac3e85389844a64972b4d6294ad1139ca74ee4f4399031341adc2649e94495a3f6fa2a363151eaf1568fa6e8991ebb)
(br 63
(k 6 9 0x71b0cb12ecb721a2de8a04eb79ca746b9361952b1ee4e4f4b18db044de062dcab93813adcab9cb34ab9c623c431565fa189b2dcab959af15)
(br 45
(k 6 11 0xb70af6196f391566991332aae81850963134c458d167251636c11625685571aaec9c50a7b39bd8a9c9d39b48b1292a52b4afa2881434e3abb341369925d6e588c3568d723d5628769256a1d155f15)
(k 8 13 0x30d1b3dd0d07a556ba2253a4ae36624acd546534e7e81b053907aa3f435d8b15bc548691b4fd822c59a9c8ad2c62a3032746c35cf69fa36c115a58c5423d564fd5e5691558b34608af6199a4c57739bd8ad26d034fd1b1862253f46d829d1865dce450d6264847a3f435dc5423d56579624555acdb49b422ac35895a30461ce5155d939434d5578c33dd0d13a5951d556d238eba819139fb045893b391622750d5b9771524d5c0c5395891f44871257815a4612645ba250a272b115e58a259a264892c62a4c51b454228892ce1464a545596256d2457cd457c358247c9b182ab0c14c912af19a60ab466895354c560a2ab1368ad2dcb115a58c545d857b256e2bd8a8515e739ea2be364f55915f139f8b18ab049345)))))
(br 134
(k 8 15 0x60a9c4558666982ab2b298a3a26e26bb26a47d0344e864551a26536af1311433f40d2d60896b5d314ea2a3048aaec60abcda27213b1396a2ab7262bb25aafab9242569bda495a6f5725c995b8b75288f559130c14567ea5a8f1b22a668294890eef438eafa3d9b064c4cda3cad5e5b19a8a9a22353952457b25823349d454c144853936bb14760abcda23e73a5a4b54960a2a3450ab72ec60abc92294ab13244abcb74514a3054e35c770796b90e9929c4e59a4ea956e5d9567f02256e5595f3f6684cadcc53dc95c0d3a16e9d142cd9c8a2a6227f0b89adc368a54eb0caf9684e5866695f1f0835bc4c2be6b2b8aa8c98a3a4e4a352939454ab2068da2aa111f9ca958630cab29d824d545455410a595d651130c89a224cb055e1519bc6c5794b1f4557691)
(br 129
(k 8 14 0x9d454a5cb49347449a449b091538a74d946a50779588f8f82bb2e3fa8f1947e6e46d1d2364dcad1f52b0c4391e294a714a8364aac1de564992e21d3655855924439b49153b04a2a6e4b9468f861947371471f3b91d3d4a55386ab167d102c54c4a10816294298d3c8da333750d361199ca44a1c5451a74a1b351eb116211eab28d9a29d824dc4d91ee72569ba3e772561de3e8761ab42ad824289b2acd523c4d9aa5591f6936885112cd15a4c912589b4429268a0cb452ac8f5188d91e5668ac5156c130d22af)
(br 104
(k 8 14 0xa288f9fa8c3cce4aa92a668f32d23e19a969b9a69d0e6408f744d3d8d92b46c514ef1f4c87f11f3b906a50a634939a28fe8d2559a2043fc6cf23344c94b2d23e8c88f94f1bb1926a4d150ab725a4e866a0d6e64aac668b3cad1335893c749fc2d13a18cd19a87294918f91ead0e64391320d2e4d893a1c935390521ce3122a720d562355ac112d46dea46d2d8e8b493a60911566726d27224d5c4e90a60d14609fc4391a40a464e4e43ea869b23ead092234da48a7626bb)
(br 149
(br 98
(k 8 13 0x7ba348507bb644942a04254f74d9575147f899451fd0e990494de8a0a7136c8fe9d22a1dd224c896c6c7322a96a0536b111b3b88aac536a111b1b2b73b84c902b7418cd1028db649d4da9416ba28ff274384ed1d8aa4f5927613bdd3607958cc45890e27236cf4888eb646ca729152a9c31a269f94a244cd16e5394a659b9454e4a2a33156a8992953a94a8c272918a8c92948ea2ad51ce8a10b5f52c9fa0e3613550ce652af)
(br 96
(k 7 11 0x890ee9510e3bab49ca5a8da2aa11a6972625688ab0d429b0f62629126c4dbd56225258b4c94d2ce743a9c6690e334b121dc63d53d0fe87538cd41aac7a92a4dd29ab8954d458a7a899268a1dc8326cb64f5136c87720d930ee5389cfeb7043b79350de7725c93a1dc620c9ba3850e328710e6326d4e29b1b27f454a63eaf)
(br 91
(k 7 12 0x88a373126293a1c3babcb3a62364fb132360ad449369d9686b132838a8e72df371388aa0d2ec315a29c774eb4c365325888152b3c428f944962234a52369bab49ba74ab6c8206629b1dc832d89b9ac7725240a0d461dc8344cfecd)
(k 8 14 0xa50a548ce52d13648a3614298a6d03150998a92d455c64c51fa28a12963694abc678f62b4b12968a20c9b4e8913649d09d58c64b3a6249d3550c4c1ac834ec7e7211f284ee41936913648fa76361d44ad1489a84449314cab48f93250b641fd5a42c7f5294679145589465288956a765a46c9d136812bcab286266628f942ad2ae93a8e2ac3226516369f8af2ac2b4ab28d868995e6d162579e65a28aaf2ad0a29c53a6ca32ad3a29cab1625587751b0d132364d68a55abc2c4af98a8650a6e2ac90ee23f2d4e54a2849707f245024e8e69b1ea52a2aa35886d2443b9fcd30fe43a8d5a0a34725c85a3a8ab8c3fa0d561572712950a354326d5ecd))))
(k 8 13 0x10b0e7294bb14a73a292d9b8af2ed1e176d92455630c6195d75314834ec7c294ad2edb23f85bb249903f9956ec1a28c9314b751923131824e99f48896a739f51850c5448b04286268fce6f625b3735453c7364a729d22ae3ab8a53044e982c922a60a668b270852445d9571fca35ba7453d4366c747189d3369e3366f119395f51d3f16e2c5c6514cda7c9e162bf4b048ac587474fc57d7611cab20d4e19ac584faa9f433def312853633451214f729caf9074747d3c29d62569562c4a0a6ca75bcde361569bcfd1b16e5d8b72ec5dbdd2a2eac333cb7518a312a6d58cb42eea29116e4d55d4b51b619769d1625695e55855d45ee2463615b31504a0bd458d74ab9231d938b6a82d909d6cd5c499567f2aec595685a8e5acd07f5295e30d622c49d5b8b15dce63ef9)))))))
(br 64
(br 144
(br 86
(br 80
(k 5 9 0xbb3c96a4292d66d5c26c94bd4f2d3051b0cb73c99a428b75acacaca0a5666b15)
(br 71
(k 6 11 0x11918727085246a28d8b59698c6694a3363e1e51b7aa06969fc40e6e9382d1a45f7a8bf276c31245351d4d586794652266b4c49c6249ef60f3514d5192e9ee9b22a3c90a8d)
(k 8 15 0x11317e9ba266325a4dca77a90b2b10b172d63cc0c399ee56d190f3495f927122c327e94b366e4b5370923cd25c7792169390e2d4b77a8419e55161843a4f3f66893898a321c21c832deae1ddea9dcac334ee5596f3712748b8c34dea8190aa723d9c1fcba49c571fcb721ce61e56a449ee49d4e4b4d313b3c9a696b0c69aac42adc42a9c8e24ca71ad0c5ec9f9cd7e5a96e28c8d2765aa4586544d3252a8a7e96a36930d2912559a106c312acd12a8727e3c9ee919392d3dcf924e792254a56449ca4c90b5aba2a8989c7c34d3f46d2d399512e91bbd9ee23a9120a6d2144752242d24699ee4d6ba244c32ecda42d64d21fc731b446d36856489fa5aa31fc4d9b44d51d06aba9119e64a15f238d0517e69bd5151ee29636245c7a50c37aa2a52d44aea6e71cd4f331)))
(br 90
(k 8 14 0xbb2b27ca52b70f65dcd41e5297ab4c23db2739eb271f2aca6a76c6424cf26c94a3d5490f5aca3a794656234cc34752718652d15f25251976979524b123a52d6476c644b9ce49ca473a0649be47cb66c235135ac9514d5b25153510e5192f517c9353c8ed08fa2be5358c9355248eb6469a3a1428361a4ef910647942791f29ac66ea5d23aa2a769389aafce34aeb224c8f20c435352a94aa13c93b49d457c87d4d449d1632d52663d63a9a8a114af5c49aa4b4e73d45194bb10297a9cf6194887475b211e89a5c958c95912a1ccf551c744bca4a2bb473a06969eaa5449c4364798e879768f7524d91e54a23ca17c81cc875bafe5285)
(br 82
(k 8 13 0x534d50f69705699a92a30731d47f38a9acd0d57c87f29cd2910d7436c21fdaa565494a69a790a7a485f184a73489b42e521594a536753ca145f8fe1552d518a32c2351474d6c88e9c4a8a5b4d668aaa86555af610fed50eac88e74d3c87f0c2b0aea3511b348f34d48b0c3f94601b4d6694d35522b1146434d73c92d1a59a46c6cd846a28c7912b6c8d69a4ed2d388bf28c53aac89a861a4f998a1a509ae9b42adc1a96952529a69aa14f4d6c886d84ba8733de5b4d11a43936d53c87f2343fa54a74883f91a38afc50a6d0abb)
(br 80
(k 6 12 0x5534c3ba567912a9acb42e8ea61959524619e62a368715359ab10715359a42aac28cba3889d9af532ad371fc976c8619ae5d534f221cf526c4db5d0ab712a8a87738c8989898a1536bb)
(br 88
(k 8 13 0x1363d9fc30e5635c8f4d8f6971ee9f9a6a325a388ca4991a25ca321d1312651b5d121fc875386b5547ccc43f986d74d8fa6d0935f87f34d551aca6cc430d192dcba399eed74d93135c873d54e1d48d06c5191c5d3dd1e790f551515b68f546915c485d1cd591a4a2a5a893889fa377b06b35d363e9cc8aa26c21ccd88fa828eb552f622a0b45a6b341267add46a4143ba06951d69a26c69aeccf6a8492b22ee92d51af4d1894d1a6350f66999ed52ea34d89248cf6ae9c8e45575354a2d34ba1a695234750d319d3f4a8eb4d1745d99ed53994511a8cd344d91a26da6bb13647b3dee91)
(k 7 10 0x30d465d9754d2262eca3215368d0e6214915382d8ee399e5864752724e399863ea8c3e5223ca6d7645498a4e899ae2b298a8d86790875b9568564a5453485499514b58623a9513f5fa355625aa325c4284712e897c87f2163a9515644d2e1273f518fe0d69b42a356ecd))))))
(br 139
(br 138
(k 7 13 0x950fe43a757e479264bad44392a668cd34d6a1fc9b6497eab1921aac95646250559224c4ac26ad249225cb53349db4866acf495652228693d251d2c288d54f2b109b46c9d6189b50c61c9d352355626da6ad1622fce38d861ccc35e362dcc535ad95957c5658666da656505534748d55888a743491a8ea143ca5d36b723e478fa4388f488b728536bb)
(br 108
(k 6 12 0x26a9528493a368321c9726a4792ea524e8d838c7511465355a992ab09fd744c8ee4198b45536828c89724ea4a8aa0a663a3dc93d666ab71565094abb)
(br 102
(k 8 13 0xb7506925f662f5085a0d54324918da66ab8f95659188861246834d2af1d0a5a48abd65498e9ea3d4c515a5594a6127e791f2a4ab291a6852e92abca45349230d044cd57a6afa52cc6ab8d266a58b79f90355c4295b498e91123a88dd4889a58ea969a5354916e93c7531aada4c2ab2615755559227ead7c8aca22750f556df662257111227a98b31a68ad43493a571115b7d2354da4842d5456ad6535d1ee0c956aae7e5053181856ca5597a8aacfeae5d42356e52a14949438eab69345)
(k 8 13 0x3d498c0c7ac6c5bc9c5f8bf24f571b8315a4da2fd5940d1b49cfe30cbb489cc316630d24ef71369392635ca58fa0649ca573839afc39912c32ddea2b45da945293f49eae35ca5a49eab742919264ab13aa53147ca3262ac4564f9588993e54ac308fa49198faed23450850c4939e491aca321db194369206248d64acadb550d7188bf30922f5a08c344cd749e6a3b44fda5aca8235cd5696931d089584e38ed56d24fc3f18652c0c1cc871ed7e47b9c30ad23e92289a4c48a4e899ae52a145bafea9a4ef5a2888a07595151317e32a32d71865bbd4559765bc9ebab5))))
(br 129
(br 86
(k 7 12 0x143284a2cc47a9862966a535413d4c32965a132d329a64d46631f2762a2912766226ca596c6c5896a26e762745152a5aa6a9161c6423258987454888cd150a5a52d123455a8479dca1a1d9b1d31219a79625626a89b1dce713ba8a1ca7a0898b0c919a879286b5a6b4911a892663b15)
(br 88
(k 7 13 0x23b595747cd152d0a32ac5451b34649f28ca748ea5a35ca55a91f11f151371d66da41866b9eb195a86d2d62a44599669994e8c4968732d6319ce479fc44a9226cda9728e2a4b4d3315435a91528af9223594e9242963a5a93a2b288d24676931d8a84b93b331ea529fcb528e5a7913f4ad415663a4759aae8a6c643e69ab09496ac768a1ab4918a1e537594662a91)
(k 8 14 0x1154b49d4d89d7a89ba359a4d50b4648d488508a1a89542862a7906b2b9ae43a744dd424ecb586a3106499328e84ad333111a49c7522564f74bd360d73b13b310c549945455329121cf55fa9c1cc834891d5554d6689113285a288326aa3968830f641a9c8f13a9b629113342249b3f9469d09728cee4a91e910f24ecb586a51265392e518fa0975f94f454552225d2b17f371464385f4bc7c28ce721e9e8f95d9ba3d86284a3146936691d5044ecd44e94251b54996b91d2be7f50caca83197a88ed254514f2d2be7f50c6ca8a96cd54ab5122529ea3d5a623c836688710e73a3e6b1199ba3c21e569ba6d8612a46b34235222650aa526e4c54e7b90e9d5f86b3346688598a6d92ab)))
(br 134
(br 150
(k 7 13 0x2845fa8cb68d2a28fab728a3eaec509462569d28c9b19294c4c51d3d455b9110c2a8d4d3f4ad56cd0c95d8ab6689919a3c93ac94dcc44396e444a32ec88e3cc626e491565d946612daa1abf69546a63b89d2d4a11ceab1428aa8e56c31864e932428cd0fe4e90a6913a892645d9e622274799a83f9471330e52a5)
(k 8 14 0x1513dd1b27e554d5b4a94a89f4444a199b0c224ab9cca51f67f132661573f8f8a4c75592950ad7129252d730c62cc6ba4c498c6d33a8a74475a21548552898a6653a9576618a51ee8da9d8a12a62cc48dd453a0c3a4da4999866ba27515756a91296a885b9e4f913b2911d4ad6f572a31f23f499987924d1f2845bd2636126b518aa5095a74a513a4b926ae47c85937575266624d6a126a4da55151adc1a4594a6225463e50a92ab9fb348da3a2dc4ea24993244892b2ee7f598f85da94b5274629769114b3f7391347cac9932b2f264951accfeae14a913346299a16e5d99e66c6d4a85a4d14a2949a9949a3949545aa18aa1cbcb1a8b332aea4cc6824c462a8655d372f2aea8a8b2bac8308f2c92643c899a895724d23595266b15))
(br 104
(br 150
(k 8 15 0x1924c90b52afcb48923cac447ab4bb2aa5569ea1a3e38d4344d1fb8894c9ca5c74f5336922d49d4a4e316b619a889e5535536ba38c8ca174347d1325252ccd8ea9b4916b3526aa6d74c78f14a44cbf38cd663eaa2ecfa14b1b5163e2b51e7721614543aecab939a69a8cda895b42d110b72386b1d26a69c7eaa34c649845a924d9544fa26f1d19b111ea66c7d1e1771d42e875314f8894f16e5dd0e3a474f5156cd2963e1ac649f51f0bb5bd0e273f19a439367a84bad4a8aacb11578b3e858c742fd56cd1565f94ea58f88329c972329b162a5aae872b)
(k 8 15 0x1eb414d51d1555254d8ea6aa5122bb09fd65b252541365ea2369fc75271e45d63ad95a6aa1b33f27f130f3279a91f4649aa4493a82f526a94c4ebab526a44c2ad0e4d8fa48c9cf5ae9b29d0b72c4ab9f92b47d27a49435543d6566b162498bf55c7c8fa3e825b54d554bea9aaada48891a5aaab5d94835a864ce3e2fcb147e3493a7ea093346e9aaadd63acd0489eb273363e336363d55d5362649e321538fc9c93c4e6a132a6a94bb14a2964e8d8ab25ca59fad4466668d8f524d6a24d769116e47d495595acd8ed4458a662c4ab2f6b750d516692916b355284e922bb132a1aeaab938cd19a52a14569769119b4114a66ca636177272ce5463f4113a5acd48da4f298986c89d4d923272ae8da4f138c86154549149248a4adcc2a8b344ca9ad914f1cd7e5d9495aa463b45))
(br 74
(br 149
(k 8 14 0x89d6489cd51124e9f8d5316d264cc493a27191364b9465a5331fc61a8d3a324c542cb462862969ea998fe518bf236c306339d4e52b15222fcc542d14508cf34dea10ed3142c33164e2fc7a90ad33163a1f4a189ad428d6b1573f8fa2605198d3fa0c7e5a47ca49931b44e625344feb2a4d752d8887ca92acadca50d23891aab8eb34518a76289ab3c995a8cd32556d92b243a264d9220f26cd653244c216629b0fe8733592274915893119b49888890fb5919b492663b15)
(k 8 12 0x444a0aaa555698ead446d11a6aaa2af7529aacaab698eb3424cf59894f46e4e24e9d24eb52463210a918ed1423e36535557186517e5d9ec5da9cd33187f36f372328ed143e91ee33b95b2fd0b17593c7c98ad31d2ab11a987a94a93c7d1d4467f2d0f75d9195694a2927399ea72958a44c518fe48c9c7bc6447e4e3de33454e88c89d93b0cc527e5754593aedb223a6bccd3f099889ce50c9cd90938ea32898d993d14ac9ae89a325664f5d5a8c528a52aec2edb22488ea94f53f88fa95467911d28745619450931d439193ead489a4e44d27a29ea9d968b095a365334533230c9b3c899625756cd6455ea6a2cc4264f21e56a1e55b1d0790d29d6199e55a462b35))
(br 150
(k 7 11 0x85b8c4287f52c6c66ca4a7a865fd1453eea2bab12ff22978bb7b98c8f97e2fe52a289d718adca53738c47d176e2ec3c93ab10cd94a36add19dc56cbf8d8f51315fa948588355b363e294a6ac4ad2663a53d5b5562353085956cd2963e34c34d56cd8e93788cfc539464c9515355f4d8cd2daa4a9b8b3e945296621625f8bf3fab7531876f19a5faae3e14a55b3455a8ab152e862c54b28d432b)
(k 8 15 0x30c6791b5f93561ab49fa365d986a5252187271865ba629acce3e4cc7ac9e32888f516d15662918d861c7d110a7cd63e88cfc5b97661c9c3f8c348c6ea29d09ac9d1d5b85094b2746d865db6428cad2ae3e2ac47ab63627e938b799c7c2674dbaaaa52c6e625b54d55569576525348d15691282a8a745356275214a5888bf30c295555ba34911364491eb113fb485196e85a8ab63acd13fa8a3249d3fa0919b69275244ccf74fe3e8dd049ba4f1919b29ae91b4a511aa95908f29d2b4388fd455d48c9ca59a9692a7510a9d6555baad2a8ccd1b2ecbf2a2d315a4487f4791124d06cd8ead42c5aea7a524fe5617658c9c912143d48593ad63233424d226690b4916e5a8c358bd42d57f3b0c3a0b663624424ce7ba893b090ab52645a9222ed0aa51265a89348ac63b45))))))))
(br 104
(br 147
(br 85
(k 8 13 0x2cf3d465552ce47aaa34d244ec449faa72d1110e753b3a9c38c83b38a9a7e9b3e87a88c5b2a29fa378911b5a9b25134d1e59c6ca5b534feab4f111b5a96a39472394752efe4454e3d5492dcc11f2cd3243354b969ce51e938b3e89ac4453bd6cf2b0fa54eaa2235347cdc5b94a8b905566428c875544b77389b23c837a864c843356f1d466924665b43316244299cc7f21ea61127f1cc872787321c51dce7e24443a54489f44a90e3fa24761cc909fc51a1e56286a3caca28918dcfc448fa4d46f19d224ad0f6735843d9d7b2f63b13a398ff5310f2b539435ec21cd76731629a87530d6a1cfd1f1f)
(k 8 14 0x21c7a90e10e731fd823c8771f441bd48742a644391b41a541f51f21c773988510a7d41a94aaa5244d2b8d8e6242854a4a7a6f1b16a6090a733e8a2a537f53d37a181f50ab72c59e2c5a69b1064a95a589a68f043a5a90ac52a0958f96b163594d51e8756858de51308e9ba9f551593248e4fcd74307346d6e9daa25b557245c67d26e32686a7a3d3615737a965886f52d92874eaec20ce73550e06f3ea6c99a3c835285290f552aa7d0fa1fce7530831ae564edc647ce7452764dca49dcdd6e2dc4491f4886f52d3a8727e8d5d88fa1c8d2955a0c68f0ee4789c8983ba6e6e959fc0d72b8f9598993f34e434513b1913689cbd62a313226f1f5556e589371ac6c90b434d8bb10ba9a564713258b4ca98c9b3a574b21695a0d0e26aa5a1c8d33c47eb2a3a6a994882376753d2baf93b4ae6e730b247a0d4aa7))
(br 137
(br 81
(k 7 10 0x46448cd48cd5c4ee575117947cee5b535c798b2a31f436a61f50d95cb4a9aeeb38b38fb3b52eae4d63e2cf359bc8486a3e26aa55a911235762356e26d19265633923a3b8e2418d62ecb72c4fa544b74d6ce2d4b78690b28b3b56e3f3f)
(k 8 15 0x4bad41e52eb112224d6a588a2a1442c844ba442154a4393549ad61a16b352ae5ad463ebf0993e89da369721cd64fc35cec2588d2247d35cac388fa35c6c47d1aad11b8e91bafa944ad2e1dd823c8969dd0a9939827aae39a528d93f55c1de8a734a51bce9f45a90b0d28a9ba5286d0d361174bd6c18c71cfd2e9bced0b09b9ccfa86a6c9b89096b3f4bc6d262147350c7d25a4b67f0b27e6b09925e1a132529ccfa4e5214fecf2b29e485394f67f1b41adc0f2935893f45c96a42546ea8e894d15392daab9233b5473a7d0934490a1b51a48c3443486cdd6e9daa3434d91f50d5a22293136b10da48a353abb))
(br 102
(br 91
(k 7 14 0x8929499855cce7ea98ab8ba349511a3e95a4aa1624e362147122455a557e2545191bbb90e4a545b1a773f09555c5c6335c7c2555653d461ccab276a35f88d0469ccab4b92a4e5478b12a874ecd72b29e27e8bd6c55cacd62aca4a6729a1849117a1a56a787524e6e732acfa24e1a9b0a38f82b4e649c6d3b9b8399f50d4d9dc4d933a7933a196717c52946730fa9b28e7ba1c86acea1d3e5683)
(k 8 12 0x11d11e3ec449525c0e46994ab4a8a165a91f56a8c82a3a5249fca488ce51a42d2a565394a53a4749d0d28d6091d051174fb1110347c938e93988a52755a92d1f2a4869acc741a63e1a693050ea4eca55aab222908215130d23d361128d13986aaa7faf87745c8751e164b55911e86a3e8952539a88af9fd5142c38aaca8a16a35a896d0d1f28d5aa509d9de3e2371f4ad2e555431f5360fa9b0faa1cac8594335c7c3fa3d562348ea429b42d46b1))
(br 82
(k 8 12 0x25a9d23e90a4496a149090ab716e46ea24da86b513ab113351a42564893645d4ce8d92f9fc84366668d8719fd44889f2a491294cb56a13333484a8a42b548c743f95a4e90a22e8da3e9d071a891a45d219aa44b6abe484a6c6ea2855f8851c4308e36d1375f2b3512426794f4311f9ccd56a2756246c3f94721272b5073958bf4853d8da156f452925188d4d50b4891b47d3a2374511f214b50a2155a4e56211e3ea6ca390e4b54f0b50c4e63e88cd56a242a30973e90eb50e68da156f3b)
(br 142
(k 8 14 0x1210b74cb042dd324acb450d62b51c635656bc91b27e8bb8c486a69fcdc6cd3c9fae64fd17719aeaa2aea753c99cdc60b12829b24d52e4711755c8e266b7bf94e6ba1828d123cad4998691b5454536456c844ccb51e9b1463545d1d41ae5e90b05560b599a5aa311246c8452642955b834a32955d955514ab8da3ccb424cf321589f452d455a8ab0e6ad608891e497d45450adab9295a92ba2b0447d562d51ed99f9574fc7197f1740ca88a7a1cbcb596eaccae4229f2b17e58c7c49a6b2f96a1c4c86b1b47d4d5051d6b256825dac90d653511b2e95a3aa4d4e4cd755449ad15212668d8acccd1ba8a8a4d642a7266a2a42a35f89aa927aa3eab2428db3c935d83cd648ca8224eb25d3e473a3e499d56a91)
(k 8 13 0x4e9825dcd447d0c5593a275766096b511329fa72b725e29cab2edaa356b2948952466a2867958c842d4b795a7e2d6671109b5a933485564853f5d96f1713a26d82126910fe4da643f936c1538ab13a4da4d765a88d16a4ea6d6213d42a64a7936950fab15bc6c4c98b26672546662dcb190a2217658a355112e1cd4eb78d8c793cadc0c485aa3993b2b292b9890d25c64a6b7790478dd5456d4f4dd2b5b89d5888db8c97d3d375d9f48582c54e9b9ccd525a69ca643431338c93788933909378da3d373b))))))
(br 74
(br 149
(br 82
(k 6 9 0x719fc86a8c314fe2654739142224c9284f3210af1572d46d866798ad9086c86169a8af46d8628d9e4e4d962a442865a364398fec92848a44c1d5bd3b11ba6c872a3649dbe4b7a429dd24c2cd)
(br 137
(k 7 11 0x5aa1c9b1625a8a161a5c10e3fac58a10b3dd36b198afc8e91a4c92726e222232726eb23548d2644ca6e6aaf083ab8835a90d908fe13a9bc989718c3e92186a8a8321a4ea6ef628a9096a3fa0c4768a5aa429b8dadc4dd276189ca4279224a16a8ad3349b24ec36491a30c93abd3221486a24992856ea3)
(br 159
(k 7 11 0x439c623671c9d06b710ebf0318b6772fda618ad523431636869c6b741959444e6af15e334c993aac66a3a7a95e2de7619345585373564ea315642c282b79999f1b13ad59884e94655cc51d19eaf8690d3549d25f1b628b7326869b)
(br 115
(k 6 11 0xbf0af619063d8b52bce745085a28af90b553723a5096e5a95f0d2068aa9ea295e45676355ea26cb72be4e9d25a5a96e2757eab)
(br 60
(k 7 13 0x1cd1c5a9426f06f3acd43ac7428ca234c44274ad44942ed142568c59b89726e3686b3c48546284d25651d49c51b3cde0deaf23ebf31425d42c13a8f6d504ea373149d4e49c9b51b2456939455468d1ea46d0d28cb52b53628c51a8586142e34355e9915e474fa23a9b23aaf868c326ccd9b8c326ca4c746194f4dcc45a8ff278d84bb0c5095ea31319996a51a6d3ab7)
(br 181
(k 8 12 0x4ea1d4e6b0bf06c3b57869a9cbf439cc5096a2156e5f85b8ec609426c8ad5e831063b8b71d89d1f4f5334d6a3192476323364e698c95b8d946aac34a226c8c9428c93e9211cc90a2e8edecd784f33a18c930460a64d99886ac6c9d6288586a6c578399ad4e42c6996e539ac5b14e45d7e734388719b2738ca721a98afd562dc992343ba4e6f518bf15d1722e7729e57adc4568e8b92daba428715667c9d060b15a5a8b54192718b1d0996096af5538cd5f8619c68716a835b8b72fc5f96c671cd360de731aa83106439ee5f8ac51ece43c6c4196c5fa6d5e26cd923e86a24911a657a654663)
(br 49
(br 192
(k 6 12 0x2b4a7132af0855b89b5694e57924570c58dcdc29caf1aece2dc41abca73e8af29e86e311a315323b5115899273222768895b92733451a6d9234cbf325629d19a33512609230d)
(k 8 15 0x1ea9726c4b936b512e5f936ad13a489ea49c9b3b8996ca9ca2a664b866a24991a5ea1fcee4ed2726cb60c58da1a4ea6d0ab71926990d969ee2dcd54ea8c3790e5b8b74456238d0d4c89d0833eb8d0d159111326f8d87720cb62373119e7d3150d4dabc9690a3162a2d44ccd32fd6e768bf88a75624b46193715146cd649394b486c54cd4489b186b52b47aa9c3e93a4c51d8da1ab70b12c9334cabd8215ec333c2e9da31622b1488c9234996ceb4418b12d52e51c71cd46c9326f1624cc455e34c1fd867723a830fae35b8971dd4607321cfaf50be3990f1d0876096b27222af53857e366a8c93553b310e66a93a7d09d98ab28eb144c8afa7a3aacc353797))
(k 7 12 0x13a832ac2dcd63ba8c8d8f655a5c51a3a7d13a5a836b04972d4858e839a9cab93a1c50ca17193a3061a264b11d87320e3655abc57a369693a679a62c49960bd45b992cd0e64e8c93e864aac9da18649b31b22e9d1b2ab9889d62a1a9b))))))))
(br 134
(br 68
(k 7 12 0x1454542be3739155414aba7ab7332672119a81a7e99933908cd2965b0b0c2a999e4b6224b521858fe46d7c668c3304cd308bb678bb2aea615ec14551b4316a5191d566421fd211565dc7e724fd21156499771b9b8ab53d4514a669f24cc7666504f9265112965ab71866695ed3)
(k 8 13 0x26ac329cab4846195655c7f5b92d26c9fadd46cd0922e836aace31522206431288618db113492d5848fabb4d0a396c44929d090a6ca5988a3455218982d8feb76685b95ecd16e5d95f2d16e4984da4e3a24cb757ad5f2791064fd1789881abca533466a2a44ccda9a069f94e9e3345796f1322a66d3cee27313335c6a10bb4d8772ed3a53d424c54e2dc9332457a34f2475112223ca345b94e50b269215e50c145bc448d9cb045f8f64449cd642ed249989b8dbe4696183aabca114ed539d0e16488be4669a5566343d85a47abea1a6a5509cb14c32eede28d14cd0bb85a872152a445f96e1135195e79968a32be2a15f35149a2c74285119cd656a18b454552d42857c4c5395f450855b94257cc498b1258549a2c758299))
(br 144
(br 85
(k 7 10 0x159534c32ec51a325b849a15364fe4ec912e4e56ab115a649da6c8c23e51d2d69fbb56a42a2466885335ea2dc93d0d3729e7a49dc6a113f46c2854e8fb4d7626d1914e5295b355f8589f28eb4d6a2959a91)
(br 71
(k 6 13 0xb519a28caf295865db645382a91b318dec321d5a474ed5a99a30ccd52a44518ed5a95e1ec8d24d76a10f64e4f94656a177272369fc2c6197f1948ac4569b28a8f24299ac9)
(br 141
(k 7 12 0x2d5ae9724cbb0895296abf28ea706f0ee7b30dae44cfa4bd3f9891728a9dd1d3f85a6c25cf79889b9b9670f68ed55315f9370af46d9d4e1fc8d89d7c9c91216b39224ba2d4ad378f55153ba391f4dc9ba3ea749b4ca9913afa8e3d4a9c4cbdabf45c188513649dec4dd7d0b27835d9d1f19331136d7328bf47d37698d726d4eb728e4b53d536765755f60430ecebcdacbba2a2719)
(br 113
(k 7 14 0x49cb716e5b56c93d2c539ec49d0ebb42c6092224ec124563792324fd4b8993f45e6ea490b52c9ba96bbb390b49f166b16ecb8ada9621c094bb58b72bcf22dcaf9f9734dd4b5dd0c163498e935898d9ac9351b3592c64f550539d51d235823c8a7649221646d2d491589f430caf336b29d8b73063da2b358990b4ed4b2969baee4ea1)
(br 155
(k 7 13 0x93296ada76a32b67b0fa61922bb14e2fc33ea78b2a68bdad3624ca3182a72d6d39d85694a5aa6c6999e930b59aa8eb6624b114e330b1326a69f97c589924914653d9c60a5a69cec24cee9ea8576730b7518a3358b62dc2319a649ad3114ad74d8b12d4f628a8e8d698a6ca524576650a314ebb27e5dd396b56cbb2927ca6dee2c4bf2ee72d5)
(k 8 14 0xd314f3b17e539ec518b553c2c34cbf8f94e89aec9392f49d4e5fab6163311f626325ae9b0ad829f28e8bb22491529393e5621134db04899af75176415473f648cf30c829f2930c15794656a344d9ea8c9195ac7a95a8cd64ba1f28d49ac43099a48a945397e28dae2fcbb28e26c939d148f97e4b9264e519126bb4d82cce5491264dc655e21c7523e7b24d4e1dc98cf5422bc8ca9cc901a273594c6ba475da3eac4da30cc215e5687f52b0c294938faec9dab2bf07f529275195ac9304a13c8bf2ecc307f2c8a51c8391656226cd33907b69c735f85db4eaf19d3f348ed1f447d775d9cd644e47229cbf2c8bf14abb30cd34917e2bd76f90de7694a21693a8ca1294720c634b0ca51ee6a389e52228ca72850ad5))))))
(br 154
(br 72
(k 7 12 0x699749cbb44e94269142579d444cde514d213abb3db541d53a23c9d738a2d245da2e89ce4f96aa1c9c8ad3168a8a87b5ab3c2757e22e8e95a4ed14d94e5155d96aab186629760b35924f493e68a2fb1f44c5dc5e72a5)
(br 80
(k 7 13 0x23d372ad131771715671a6f27113666b222f593c9b29d1336aa6e4e8e38ba22898d5226e34de4ec10f9ac8fab513a5592788a2e2ed991ed4189ce4ad97655a161f4a5889831ed4189cb4479534e9561a457d64619f5c715)
(k 8 15 0x13b2d25a9cad4999366b91147e4e44d27a28a72b4ab113718a33991e7911f44e9e1e4e69d96826ce75309756d1453a3cab13b2ac9b568c326e229d8ab244c52755896a8c51a7445e665164e9c90b47e5aa561838ab4af67861be56a2629b1f2ad2d40b273a2a6e71956a55d94529e3ba328f14e52937370d29d62b646294a15ec333cc56c83991e790af618a762b665a0e74538c8f2ae2a1866ba4e8995f4515621c9b2d88f579271d206498796c95f595aa6413685a64c95396a2dc6ca348b8c62be7e2de2699324828af2b51a276af4c99273a29671335b9762dece6b053a66c2ad9332ecaf2d4a7bc8a72d6ce7d2268ba3b5522e8ed0dc628ab70b793a9cad132b59b88724c36927aba6626d3ba2abc47e4ea76a88ca73054445b9335db2453b553ac1)))
(br 139
(br 156
(k 7 13 0x51d112dca5334274ab499da3354a19a52d54ed1235d536c6d728e5b8b52acb76b8d747d435785ba359a18a913354b451375d956a589d23cab6b8f9264a5a28a566d642fe3634cf65593d2fd762ac9d354a9d0c6aae6a1b5c5b977374dcc457d765b8a15582ad36af364a1a186b1ec57a229b16eab6bc9cb5a96564932dca55d84ec44932bd3713)
(br 138
(k 6 11 0x224910895bc44166b22dc8895a5d1a4b394259a48ab44ac4a0a3a0aa8958a3450d866ba4e2a71b274ab2b67198aa1ccd2f49d36c92862adc62bd7e26697d6d4338d3699)
(br 162
(k 7 12 0xc9182d5182579a7592fa296ca35eb3272866baab2f1a737112524f94c99a2650a163590b349265821bc55d64bc8c2a548c744ce164debe5b98a4dda659d5593d041b3633049d34d862ec9b578a1c767a2ea6093a69b0c61c0e6e16e9b23ce316f1393c644d97d534ca2b49ba0aae183496a9f2245625293331)
(k 8 14 0x11146499a6e93cf41ed32a4cc4aba964f51d13b31999314767e26e4f752b28ca22556621bc932de3b692828c893d663a52493c667a565195249b8c193cf7022c519504aac445654946562245f31db4ad49fa929e869a6648c6d3798a822463a56455d27ac88fa4cf452cc46492341c691d555033dc9bd2c9b9c6a9cfcaac9ed247d3f4dd1d23a9bcf464cc702cd28249d434667a2acbb2be9ad919a38eb226c9ed0dea2b341445ae4653f8f93f46c5bcf5199b8668cdb49226cd04b08d5585ae8989faadc73d0ab71c664e1ae4dc6d37222cd2f249eb249ed21e4c9399ee9d366635d))))
(br 129
(k 8 15 0x3665d24d3f127371ae53d1c25d7e4794f0b17e4dd1f5f091529655365a53d7329abf98b14295ae3592d3e8ed29452cb58a324ed296629b182aea8a4fe8258d45968b1264ad9562ae8f391332d2163d91e9faab416991b1eca6a8e2d8f73929b2d628aba1c7c6191a29234e825d24d6211e5597455a4c5591e99ac84e9569b64c5498a5aaf9394dd332a65554d9b93b311929c9332d6289b9379dc6c336be62cb49faf646c9d62cc5371125a668912c4995a98255c76ab235da362c8349d3d1f6996711f4f16a52b5ebe1aad70d56ba623ed3d3626d451331b28ad523d8a1625694932d14d51628f2ae871d17e24d624dc318f31f1aaac8912e8de4de228f6183e98ac327aacced3623c2d5271b11eab26d5e16262a44b53042c51e55cb63b19)
(k 8 19 0x5388f6b957a7d152d08f4e92204ca3d555f94e9bb4c3e8a5aaa6c9bc9c6693ab79c95b53c631265296e7729eadd4e5a0cdaadecaacfc5fab753a08a54dc5bafc5b8f72deb65fa6e9b1265296ea798c6ca6aaa3344d96f399884cd375f14f99ade5a153a7a6f2d93c449fa5a5945245dd96a72d938b54dc5aaac53e5a9ca756e1565dd4cbdd04aace6871f2862249956893588b72b48915652a459a33491a297558496c4449d1b33cde1bcf646d6e2dd43499e43f93693a868925aa2a6466a8a515334feb2915ac745593a274c623cee24e50d1258a7491a282de4eacc752d12218c8f4cd156b19)))))))
(br 59
(br 134
(br 91
(k 6 10 0xa14852d0f3151214d91244d42455454cc8296c7f4cb040e6a528d12cd12929d822427338ca329d12314c14c898abd1350a1496a2a26eae2244c91249a28cd998752654635ccd294fe9d)
(br 83
(k 6 11 0xa594c8314a33e6a469a72b2569b0c14c8872655e4b5215284558a60a4c8da568712b6289b60a6490a9523311355655e265212144998a5da454b4513362976132314bb52a468a908a8a8a9924d831d)
(k 8 16 0x1928d11a9109b6491a98a744e890a4d2212bafaa28312d85a36931ccfe2569d28a919a848506398f6914684d912cd26a66963a29bd106513b6a290a45861369d06e2891b498e63d88361a458a13a892669c889a2a42915da9420a35a6c2ba0c876183352148b0d4a29435b0c3d91aba8af135da845da0a378bb88ab26984788795a84ac92b6183c8b255274ed54434d154a91628a512baba66a10c5a294a4ca7461976699da919a92f44c76a222754b1b17e20dae899c74b09644cf622a48c4d4f514b75b08edcd5b8f91e7193554626bb0b63d93fa7a3a3268b2b468c51d41ed42cf0691e5da67a3446b243099267a6536af0f24493242d2224410b98a653a3c87948a958a28aa5475764b450c85150a52a9a6916195b2664be96316b67b0a5628a12466a69cac4ca6d5ea3)))
(br 139
(br 91
(k 7 11 0x6090a9b2849c842a6c932968a4fd21137399b99421582668a59c842a6466a942dabe41a6e8a1b2a526495a849ba9852942bb4ad5b18266a6e6e732b63f9153c90a4983eb0460932854d94a4fd33106a4c853910f1550b8c3348d21c39a154a2e69bcf442afc3cac5324f4cd485362c46ccf5215091d3349b49c6c998fe6c87f0d88d9fcd93983791f46d15154495723f4519a5fccc7f366729d)
(br 87
(k 7 13 0xd368ca5a36835cc5155f2c945479459aa325158b5b1323990620e963d846a0c73adb5ca295b3d9335ac5157e37d6d771f119ad94b56cf613b3514bb3c9c554921bece8d28577130891f4a1314f62751b4187d284e6145b3aaf1f69cac4c8478e6c90f6b1266b689a569b)
(k 8 14 0x274444c3489394ea1c8f2168d8f647d3769a4c8992230cd34491e971924562257c4716dae4cc752d7372632b69a6c93895b8cd54a51b419264b84eb5cc34d89ca428a93a9b11e859a69758a8414948d1521859454e5210f691469214e66a25c9b588831ec9b6284b9b33912e3cc8446d1ecd1f219b45a4a6a46e429161a9435a168d91f41866ad66b4ad1b398912428a9e452c6c4db058620c971229326da6ad1113b5221fd213642ca628f98a912154a1ac8f14b3144c4392647c7c47927375693528aa514b3149c93a73134e9972a65b1bc2d8de73d6c2d8df1309271cdd360de30eb69b47c26d864e663372ea4debe2bc4d42bb)))
(br 129
(br 71
(k 6 11 0x162529ce439cc9328cad91d46ce7b3933a792146e6e1bc878fb0ccf151388fe46936cd0915888e8f69aa449d5295e1bd46c5)
(br 78
(k 6 12 0x1474f3dd391f27907f4987f39ac4892364d63288885cd63e2362a910c68c91a6b91f52936c90b16b936c1126588b12bd4acd1453548d5791f46d4ac5)
(k 8 14 0x990ed4892e3b53649ac4578c558a847686b26d1f49ab44649b6097e2931d4ed8aa718a3f9361fc91328c518a3fafce6a507b20d2230c90abd421216ba3e935889dc855a4e43092242c854a47c62a3339122509632125697a7e9dc554627f5b18b2b1229c8b160d3d36d52b64d852afc9729c9b8d852a0cc31ae9728c9b6ad4c56891578ad28caf276a7b5851ac4af9f8b17391d1232119a48c7d4a19a48ac498a568fab48fa949dabc95a7685a9c4ad8a66a6ce61daad1263dd5fb5a7eb112242891328bf39a96362c52114647d5a31562314d72fb1f52a44856ad14528f52b4a10ca39a952e2c457cc58da942c54256b4d2646c445194856256b4d364651f26266a7711518b111b98a44609929b2954f37)))
(br 91
(k 7 11 0x28a8d2bc52a8c95a367f13228c7d508a34f4874854a6127e4dd5393a36555352965a2c43ea8482ab4a59086ba943ea86727907d4d926568934484490e4d9cd4a0f29b2951acd15b4ae4226e6e335218d9c6948a5a2a143e90a4651f26e6997f1b39937177a3624851338cb4e9e214f51af454491b47e729d)
(br 86
(k 7 13 0x8dcad370c39b861cdd2b29ece6b1355f92e1746f294938d941123216a921336524ed1b1275b9b8cd2ed3b1f24285a4e17957523216a84b9bc5d986a52a2938d9352375149e6e948a7c7c49c6d3b3111b9693790a8446eb62ec8d9ac5330e1fc8d5f9cf5b8f88db0e6e24c96aec8ea3698a6e9e8f)
(k 8 13 0x9925a1b642a112150932910fe1cd461fe422259a0c29b20c891aa7f3c9391c69dccd1b2363cc8522a513a47d229082aa466a2461648447d2671a451a46d2b3f8859e48910b52a4448a6495a169d51890a944e94a9153afc1e4488f3352354a46d3a0e68d49d9a236a16782248393a944d54a9126a4864ea16188ca7490d1592af07923691112e3048ce5aa8da531f1220f9cea72629b5288f38d1b4a5421271b4450b091578da99c7d3abb0ea264c924e8a0fb550ba64ab249d164219446e16a515faa94b21111486be93ce4f228c9724c94921399371f46b8da6c4451baf8a393a3d9a46c8db347aab24994b21132ac90b4994b45488cd11152cb48da33452368fce53ab1))))))
(br 129
(br 49
(br 83
(k 7 12 0x16753c8ca433750c398a58693a9b8734349d4dc772b0c54690e4c83b4ace651d1f4dc53498c909997b15071b0b3a3f1d488b56b84ea0d4b0b18a23c871f63a46d334ed376b8c17a9ac52a324851a5899e2bd1d2958a26487609ec499374c94f4dd9239c8321b376287308d5be570d10e9d4dd7e9b)
(br 81
(k 6 12 0x1ec295ee9b92e3e4f24ad32294cd44afc8f8913d66e6b08e3d890cde76d721662d3752c7623285a24912c4d68f17e3dc9721e563dc8739e9e5649ac85114366e9b)
(k 8 16 0x8310e1ad1ec324c8691e0f2489d5aa30c8691ebf4c926126bf43a6c18643a257e1ecc321c996ba5c4b8bf47d2b43936265ea9d145276769598a3e84cc46d15929d25c958ca86a364ea450610e914786094f35d22931828d26690b245f992994dabc4986ac2d2e25cd62649d85acee8a9ba4c439ea9d5f93f12f3709721c4490ebf2be7647521174c9248ead50b69b86b4c52f1b15e4c57e732629d4d85d164891c47d25a9ea3a751123e8ea25cab15136cd06726f1b6195e67a448f89b5f9aa66a751eb107f25c194391d8a693087959cd7e1cc1db0c7b4784ad9233d22af13185a56bf12b5fa5d061124356d1c8f727886ad497274ca3153195afc3c93a4bb0d36a51379889721c93358932fc439266b8f89728a7aa9ed546c9d4193622457d0c8dc7c2250e73d3c61cdd1ead)))
(br 54
(br 71
(k 7 13 0x1e4892ac8ea6444b544393a5691a21c8e9aa9b4c8992b49d44922bf0754484da169aad4af4c87921caf28d3a15e7923e6b11aa3509471bd3556b0c448fa1edea618f530d5acf0918ea222aca346b344d9b233d22c5)
(br 83
(k 6 12 0x2c44893247d3158afc26e3a2371d3b511499353b5114390b464c08f2aaa6d322371d4ec652227558b04515624648d57b242c63a7ab3c5891a4988693a739067b578934d839ac48d33d22c5)
(br 65
(k 6 11 0x970f68d9364b88d1e4894e89a9da88b1462a7522af15ea112b26d5e2357ea30de499354650b26d0ead04dc74f54c5822244ea457e6484da1cf719d9aab)
(k 8 15 0x3e97c669fc61a1c970be3f92ea312625d0b5188728c7d2b4a1558b128c559468919aa10c343ab4d71f07aa649d3f84eb4c734382db0c358b6734b88dabc48a749891b8eac47aa628fab5261230b1233523b1927e9596b2e9da49a6a8d5593f39c9d922f74dc9751afc21d324b8870a2be42b90f3b5fa4c388ca125129758844876931cc3e9ed5e13a9750888b14a589d9dc6430cc5489433551b5c3c932449171fc5f1bc3ca1da621c9c90d5aa64498d735a62b10ed3d4d735aaa86a629d5f8871d4d91e41acd74356a51a6451a74358fa1d662b10dea12b5862bc870875895a57cec2b4d68697c4c9315595e56962491da9aa22a16091d4448d2caa2a92448f2b1668d524c509468d15e0f7694448d338e73fac58a9b))))
(k 7 13 0x4884ea6a71089419270b1068d52885a9485a329d265462954ebf1125088fa329d5183a93a7152b0c4893a4c8916988f275459a89d8c89128ca5264c933ccd46abc4e891275ea2768a52ac429e428ba3a85a6a2247d23cf510a4cc74cd3f88915e9910a4ca4632b5)))
(br 134
(br 54
(k 8 15 0x184ed1d4491264d65b614441245d1c62a90a344d55e4e91a7908ea4cf20d29b13643869a4a52a7428710791a55e9b09b34aad1a4a4694eb044988724dda8891d7c86bc2c5f9ae61a6cd33a915648af28d9a17657a6c5789b2363aab0ab8ea9d8220a8a9a44513947e8a8aa353a8925a136bf30e2a5d49ad142489b9c8f3592b2a2c756a2acbf30d3a1314da3aab061235114dabc57a9d829911abe8be3a88da288d8a888a4c8d2ed365193151515538bf28d9a2249b09b4e489524d288abc348a2889565250ea76085794ec14c8990d23c9f24ca34619d53a912ce9f8a3958a353c8aa435961826586b511abb0d2619924c89146abc2355ec1898e31874f1872b1869b9886795649c443fb259aa1)
(k 7 10 0x2849925a5a9e4850a528d12cd0fe468cd3c9424c8a5335129d0af4c53a28a8d42d4a284a56196a5d99a912865152d4e851cb426d5eb523466a74f21468ead44d946cd19a9690aa527512274850c3a2a3ab54c853ad4af2ed2263))
(br 54
(br 102
(k 6 8 0x164479267915e51a244794655a345f9469113188838aad37498b54489126cfab117e50d271fcd641855cc46b4d855c9c9b1fd1ead)
(k 8 13 0xa112290a5a4b68ab103911c71558a735d0e4852d514a2c6418d3a50cd4a2a355ec911f1ac874e92249c47a3f3557848a24a1145a3ab22ea229b588959acd71428f26d4649d1b11dba8a3196ca9acb43f94648c855ac309d4494213aad2846b8f8939ee8ba842e8fe21db221e5aad0e246a751e1b2509624ed0c8bd6c43d3d36274a13254ebb08eaeaaa893a2ac49aab6422caa2ac49996945099a2ac4ad48842e3f3f15398c6c23e374512611a51cd63e8bce47aa8a47e6b2d4eafc428b25149cd951d15626d2623d0e4535430eaa8e9d5121124799e6f07f619d4355367b2b63f8a7679ce4ecaf6aa1c7aa3a933c88923a619a6aaa869b272889f56226c258de8888a2feca2ebd426e3685a334509b619a626b2d5157f1d4c89b1065793655136aaa6b590f64c926f51f542b5))
(br 49
(br 72
(k 7 12 0x2bc519395159eb10ea82a8a26c8f5183aa3c7d578b4d44cd26b3346d2156815e8dd24ad9da428f19a82a428352b0c0f6f5474af6793928ab152c47a1c8f95f216199a29c8f69ad4738d6718e3449362954ebb)
(br 76
(k 6 10 0x15ec31862de722dcbf969e4478d64197e23f2b46d6e9d214449364394620e9610f3f2524e91e23d0f2d4e57e10b456a88f20da6b5)
(br 68
(k 7 13 0x4292eb729ca2a8ccd047a18d63e91e0ca3ea1d4e19a438e4d51d52e1947d2148e944d51d546b51ea9c8f5969394456a26d1f0b68f11e9366ac43991e30e368ba3e38c6523cba6a8e24e432cb447ad62242a9425c8329c47a18732fca720e3e354cd30c87358d93348547ab44197f38cbf4dc43d9cd642d17a18ad479395b50553452cb63e1ce69adcfa9d)
(k 8 14 0x2c9f48511e5388329cb22dcbb34a948d19a2ece2ad0691c5869d25a1a6424286c9d47106b28d365790e52a155a24ea2c84cd17656a151a4c54327e8d93f49d1bc88c42bd063ebdc2c8651f4a2309cc42e8a3dccd998ff4f4eb244990e35c5dcc5434d8fa355062ed4e29c358fa9b126835a87f0a398a6c43a9c8f8c35294e5f96a830fe5196a7d4e8bb2fd1a4c48d9aaa528c971652d56735a8646c9d9888d28c96a763f2b1311ad3620c871fd3a2fd1a4f0d64e9463352e47d4a650a54b8a5419214391aa7569e43891a3a95a0e69b24cfa4cd2753d1f50d1e1ce9721c8d1a6930facd10e4acbf2b4a74b9272d071195363ece4f21e44784223cba8888f26e727d1361251e755a87f26cad13666992699f428cbf328491c49e3da3d3ab1))))
(br 149
(k 7 13 0x1ec7328cab28aa6a86e310e2c52e30d56334911a6c3519ac518cd55a5a10ec3324cf719f49694d4d52d718c335a84119a2a3a9aabce72729fceece4d51d4b63e2444b8fe9d26662bf13a2752e294995b8c3324cd55861a9496a849d11acd5784653157a3e73a5a9d2657e2644cdb4429331d23b354b4449b24cd156a8311d2450e0731934c8d5794aa7)
(br 139
(k 6 11 0x2c44b9e4858b53590b2f8e29113a4e5229923e6ba84358bb71857d157e4e457d15ae89145295ae719f46189ca757e5b91f2fd6a83048ac4acad4a56192e4650b2357e578912bd768f)
(br 159
(k 7 12 0xe335c325c67d0d62ddae33cc92edc68915b2ad6e2bd1d264e22ad1a9b91d978699c448a8a8d2de3610ea585afc2fd562456234d6a5d91f11a69c6d2757a3c216a528d7e112c9122bf558ab14725d7f1b578732bd2753d6a83)
(br 169
(k 8 12 0xfe8909744b8c448b73eb5c1cc5f1c5224c896c7d12bf11d4464e545752752d8fa368f0731ed4a6ba3aa71121f485a25c62c4b76b89717c4c9c4859a65ba257e35d1d5388ec9c5dc7d0b46d1e270e393a5e29e664ec47aec388cd3faac388fe7b8f84399b27888b12d4998e8831a68f29e362445b976a5156cd858ec42d22468914c8fa23abf38d121cc87538bf4f4e31ea8fa2273df44b63e8ea228dd24449c65f1e51e30c85afc85ad5064f)
(br 39
(k 8 13 0x2873b11e6ba9ea1d2c444a3b8d43479434194f3305adf529559294e8aace5ab1f1772f0ba2448e1c6471325dd38a5334915a927a78d7244cd44c2c3f96ea39123e90649c87176f747c6c20ca735e3257e3a88a16253214cc235aa94ce63e29e5e1ae71a2461a0c2759266a3ca79384996ea3afc831627ba4e8f29e377b2164991b47d0b468914c8792145da1d4e1acbf14a4eb8ca716ed74489338cd7236a73e85ac651d4453747c2aeeeaf90f271131b24f0b4781c556c90e352b0c3394e2363e85afc8ca3e8ead50767)
(k 8 12 0x4451f2e6358b76b86b0879391dc6892e633c4891c2f718b76b9f4232698e2918d8b74451f9c89122642bf0bb8ca3a8fa161ec6b50c558f685b8e4e2ec6b176e356e368f11b859a6a713b908b79c95f859214e65e3dcd729e66224d713a830cda79aea1a3c5ba9c3c946e3938832d28896e7bafc5f9ee93a3c4894aa78d84ed5f1f2eaa895f2f07113ab78fce4b49464766ef711e418d534d6a6499a5dccc294a3618cd5791d42d195a843a3d762acbb42d6f270f6499324dcb729c4191e538d45390e4bca8c3464489c4b734ed2364918888323ca793c6ece3b))))))))))))))))))

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x1000c400000000000000000000000000, 0x1e7210000000000000000000000000000) ∧
    ClosedState 0 238 (0x1001000c000000000000000000000000000, 0x81e7210400000000000000000000000000) ∧
    ClosedState 0 238 (0x100000050004000000010000000000000000000, 0x100a1119144111100000000000000000000) ∧
    ClosedState 0 238 (0x50004000000100000000000000000000, 0x100000101010100a1118140010000000000000000000000) :=
  ⟨(br 162
(br 132
(br 146
(k 7 14 0x83aa4a52f4a398442d524d2468dcc47baf77104a206b3610d121771584c22c2a926e3432481216a1a44a5234c228661136f3a11a21a298a447112869524710e371346b29d1572f4a9b89a3290b750eb251ca1bdc4ec2cd110b1aeceaa90ba191e71b88aa89438d66c289)
(br 155
(k 7 10 0x12b48cb0a625fd2c599a64dcbc2dd5252c8496a761a73b53d1c9d8bf8b89ddec9f53e42324abc84a4a76bf2935991b8c5593b52992578a315eab5c8a334d7a32455ae45caf642f714b45d214893e4ee1ecf)
(br 131
(k 7 11 0x1472fd4b59c2fd4bb6aa211b512a676554d12aa6bd4687231a32d1a646d3652c9554a8617f2343ea32b1765e8bb2a268a1ece50551286f759d7f2915b51d52d093fbc8a197a48d5eabaa6520775cd5c5cabea321)
(br 149
(k 8 15 0x4ed570892765a57db4949032528544d54a18bdb6965276924ec9da0689aaa44a196e2f552525577694329e91a2e29e8f75143858bdbeae687d9eca594af2f6521c49128e954ecc45797a554c2aab976984a5a654abd3b2f6f622e8dabd0311a5b952bdb6d0455f0a2fb9d0cfabe174261457d571a94c842ee96b4957aa8b714aaa976d350e462f42eedeb3a8eabdcd555a616636422ed572af3b87d8481a924b58d0bb8ba1f65225295b91b4a53638d29a1b445797a556520af4696ea311a5baac5e90ad315e9da924eeaee391864e75611726498630cef5729eab8bb30d0b49147b4947aacec224a95b93f91a8ebd859555cc6bacea3da4b0947aac84554b3ab9aea3c8e062d32f2daaad1e361664a4cf42d5cc3955abcec2cd9e5daf61f51)
(k 7 11 0x54d5d492a6d34bc29cd77b8d32dcaaa8f512a5c72309991893b294d96a9229c48afc91a534f5ec2c5d8bf29d4f85a970f2b6a8967b289ce3d65578b329d7a123791a24aa7551a4c6c4ee469692148849c8d3e2932346d769c8a734c8797d632a65190fb2a4d570bb2162e2ee37494b4a797694af66343)))))
(br 72
(br 135
(k 7 11 0x35cc317abc92b4dd4f5e5da1c4b95e6a209231a2c5cd4450a7649b4e7b2129e9ba5735044e849dc2aaa484d19ece4519a628d054f5574284f946bb5e895b3ca72754214e5d99e7753c8daa24e94a5194e5dafc97cf52731)
(br 130
(k 7 13 0x6045594e5dd441a355155779a749a8abcc0aa2c30af5f9762767238ca799cc448d862755e2bc4daee398bda19336515eabcf49d98c5ca7a869b951b688b8d785d949d5466210bb2adb31344bfd467b2715e4cd3b61a4e2ca4e95559ea2af49cc39b8c3a1c6caa93115f9dd08679c438eaeb9cc6a321)
(br 139
(k 8 13 0x2eca1504d12ce8721671afc4da4e5289b57bdcb8a8268cbc5293b526e268cf44ec77abd572c9122bc57aeca5a48e32d647a74cf11e52dc54226677d0c7b97f2519f37c089dacb2b4de8238c9b2eda3392566889d09d8dd9d2a284275774955caf7b8611573b95e9d5f833d3b4955e5e2ecc331ca12bc33cbbb2af5579ecc4ab8a95e95e6171a38c772fc2ecc37193639bc89b7696725caf0b930da62e5ee57c0cb38af4b98f574ee7b21)
(br 133
(k 8 13 0x30c8f294449ae4ec932f576a3e045a8ed17a8911a5ecf5723b53d275ae46d87711462d48daedee1aeb5c9e7a0f71cd945599e128ef5112a1762cdd4953ba76921554ca9a2fd5629d0f1b4952628c953dc7693b4b4bd3d50893afd7912bb397f6525f5104b266573d5ecc4606aa4ac7b9175717246e62bdd08e31dcbf27f072869fa5f4f176aa9ae39bc850cc5da1c5791032f5433bd73551552ab8f5cd7b31a88a3d9ca3a5c5edcca3c0c6bace34d2f574ee7b21176a384da866258d47779514c65735)
(k 7 12 0x69953254f4136f792a6b1b143bc8617199e11f3750d2b768e315538ccf5ccad43a8869d1e7b211425792726d6a5e89b5d8d7093c09a259e82f7a594724f5959c4e91276d2d0e51d7e294b4dc67a09d99b0cd31aebb13b57d7723167a38a8d9d435dc6e6a2ab5b17b4719f8d176678bd1cde442a064985ce149bde4a3a475557d4451e06abcf64307)))))
(br 90
(br 144
(k 6 10 0x15543c42e56ed09f5560e556572903921e61bc92b949710c4411f6a2b9087985a154495ca5721a494a15360428552aa4176c329467a7639bc92b24e87256a5768859da4990b574b4858bb8cceea281)
(k 8 16 0x439465c95e52dc483b032912fb8c944394a465354e4fa294d24e5124650ad1142bc8bf3deca76cc45f93649d0e2855f4120e28c44afe3210e5fd9d2f87d4468a8228319495391395295e5ce84c24d485cc5397692b25b0b40cc1a8cbf26af725a9aa734bb28ced042850740e8325283190a152ce5121730f1030b21f314d45187d5fc66a241169adaaaa78d1a49a15c4d1a19419592b48d1b42ca8c3e6a17226d52bb51ca8cac21cbfb28872fd2f4ec5cbcaca2953a264b9a8c3e622630b256cf1864d95e43d2c95976bf17648e5687a8e321475fc5d0f9cdd42bcfa21e614281888285a8a8210695c2d031064da9643a5f1725f0f4e542136a34bca092998aa2875493123221e62a09849d90a6190f41d1943d45025d141206324acc0a05518592b2a268c661f59))
(br 84
(br 82
(k 7 12 0x2557743d1b4a497c944953530d8443887cf52a97885cf52f308a34be524de6b511378b89583d0443a049ea5e4a8932872d8584f65abb24e1f3122e48d43838874ed031362790f177684997455c8cabd3e162ab072773d4ae5321)
(br 92
(k 8 15 0x2525dc5c419771b42d0f20e34e168b898aed2b8d8d387a064952d4a5354c69640c93c2d0faca1c42d1743ee2b085e91242cb6a22ed191066b9770b1770f98cf4358ba51d0b2688343cbb3090b12bbd90b2e93e51e9e4d2f62e947a79871a40c51c9b790e38197a61d085d2f4852aa8d31aaaa06a240c4188d4fb8c91a9f0b21683a1ea725a9daee7a1796169eadc1d434acaba773d94c844b50669d7b2249f8b8832ecb3879214d6072f16548c89246832ee1610a409749f48c8987895c2e06a3)
(k 8 14 0x1dca1cec50ea2a0a632d2b2a38debd256b731cc912b5992d4f5315d89dc3e3225a9daecb38b899a564d676bb8393b2632d13d4bc5469f215e8a7c86ae19c44cb54e931232265a48ca8d3e4293aac24d765b9215ea2e1628d3d2ae5e90645c2e06d70ba448ce8da0640c81a571712bb2a9f0b24f1b6491746c931269389ec5e632d256a1a6685935839438dced762731759a6c38d3d4dd4f91a360b371c8c5060a4aa965e55190c6e324ac9f2f44f99e53c9fa385d27e7655646bb838d3324b32b683859d0494cc656bb13619d654e566cf14290bb62e4acb311ebd32606af)))
(br 66
(br 144
(k 8 14 0x174679777b1c74f1ee27b0ea9934ba9ee578a35e9438190326e845ba8650ca1936391344213c6b1844d38de4b08823885d5ed4f0d66b9664119e5d9c71a53c71616e24ac77d5d2d26ea1c0c5397667c3eab5105940d079595745d03207472072b418a76b8a733e1e0c68ccb53b5dcf42ee7a2e3574ee572919e53dc618f0719f2b4dc9a35c8343c7199e3921667936f220687b0dda18f072772b94883cb5034ec41a2e50e0683a1f6718e5996e979ea845d857ae47dd09614c48d769611763dce318ae6a22857355d3b2af1712655d77191770f9eb245c94a2845da949a2e495176a5308b33249da06b9276a5a89da81)
(br 148
(k 7 12 0x46d0745d2727459a0e87a94519361435dbdc87cbca352a2451ad2a8aaa1746f295235d91927b07a3897295b15a519071a8a630b41e564bc98a8e1eb91464d96621cf74bd05a892ba09474ac9f43e629913e1075c9868320f2b1870f3090fc08a352d2f4f6d2a1)
(br 140
(k 7 11 0x2dd0515e9521e77a8ca5946930a348c51caec22dc9b35cb9a88a32e6630b0c22bda24ac5cb26a228d4b98b8c42d4643a9c13a579374b35893a6caf4a881236c9136b94390b2ce4ee570f51aec4a97a5c8d727d0f4c90f648b9206af68853976b90c2a8a66633d)
(k 8 15 0xaf4dd2f06120f99b0b02a8885a8438d45861a264d455f2315f1b26e1770750d37b08a134464d467b27151285272e228f55526a32b859511519e92b2313d5d93e6bc9e0e1764a90ea5c1c95c0e365e555292bc8b4b4cb79e8615a74221d074df02a12045ba4ed1257418b8aa8e3716045cb44326ce978d7bc84c972649a38d1a3959e891cf5674beab5187cb45798629451ae416e5c93c7b172a72f5af270419af6552572649676197628c995ecae162644da742ed4a2ed3657bdc6497682927b3a1c1332b344c24acd14ea552f15556c3592b6b0b2bbdfcc7968599766109995a8e49b2955abcf62e176f71764392b674bc649770b8d8cf5953d12b918d721ca5b2a9e612ae296ca492cabce049ea5e46ece5352f95d461f31))))
(br 144
(k 7 12 0x55453b5d0f21649dc62bd9f8d06baf4af83a57291865bbb4578c7b3835d7a63c2c7f2dd2f3d27a469472ecd4e85514f54ac91435e89fc2f1a41d2b949670fe5ba5e7a29c45aed4a1fc4195651a8ea7106e32572914641bdcfab912e4ed035191a126d74a843cb47bc0c95ced4a81252134539ee614a4fa235925e5032f33b235026d)
(br 150
(k 7 14 0x3150443936d1093a1c9b68912951a24ae820a3b2c2cf73b6629904394781505315c932812b24a877166a50bb83a062ce2e2fd2f25636af22e9b6896b23d293446be05422571746d0f344664622bcc242d25b49c6e26756d24e12ab32520e49d6d8bcae8221cbf2ce5fa54509333d095409424cc2c40933191469eace5fc3e6208730b449927a979a27110e35cee2fcab81a2443919aca06a29d)
(k 8 12 0x40cec4c92346d2540a4c439394a90f4e60a43d46a112b5196703087a55055089da046196e63a84408815f98e5b9dd0f270b387a168390f465262dca313140aecb33b85fa8cb381b5c206629d8b34ed0516e55c2d07508812853b3b90b465262aca32ce069b0819d91742c40d245d9673b3b90b059a66630f499351a33981a944952983947236bb27c43cae3226d1949e2e1ae4ce569cc5d0541d424151b27a98c5ca3a669ec659227c98ce48bcad32af))))))))
(br 156
(br 152
(br 84
(k 6 10 0x1054b487a0b55167146abbde12878e3424872bc9b82d94185325d52d4a95d5350514669c3d0d48d447199e5752d5d9238288735ca587cf43692a30830cf52f2562e49d23828d72961e9d)
(br 76
(k 6 11 0x1a54b55d2ba968c47694428c63939a63f98430cfe4da5a6d09347d7e24d1f618d333cc35797a911659383b8c7273bc7f17ed38b8a334e1e43ca18fe69c8d2782a7438d4747d7e9795186a1eb5)
(k 8 15 0x5f98e9d1464f926bd2d45595b1df5348dc629ebb29eab9991754e5625e91aec91aacc38dc9c9d926595514f57b4311b5694a47d3a22e8fc8d3346d7646c56a7b234cd562d647a74a515a52b0cbb2d43e95a4faf5c67f2caa8a7a695754a8c32fd4a595515a83fc5d1b1270f4eb4c2d457a762e0eeb52b488a1292a76369b03d4b46d848951b55a5295d5d4779362522eed093c4493559465791b4d9d491a3e2be3687d44ba90faecf5224ad5724f0543c3a92457a0a55e2e87944aea7b111064da4a1a92a29caf3ea453ac91222eb174450fb28aea9a87a1a91a890f9e9651222525414459aea7b1125a928b39ec5d0f4eb4417a63a0b7549469d543dc725d4c3650935e98e61a4e3f9367524e4d9a73d4892f24e4d89bd09d451d956a254f71a659cf49ecbc969179ec442de470514669c3d3aa1)))
(br 157
(k 8 15 0x444a39da828ed8bd240b2a4a770290ac2a091b509352669b2b6d31366b94aa98184e9a2b8a46123b4c91666bd1c2fe4e69a962f250ef48e2229eabd56122cc5998729089244a96b966152d755eaabb33e1e60d6f5962f2b236819238289d3b5475962e414adc0c76a8e296cb17928d730dde1515d99f0f40d1795d0c31c91aa8a8d74c2d064e0a3b9a835d1462acb346d56861474116562cc72f51291548912da6156db996d293514697377d7535122246a29a9df55888b318659bbc5d96743166a98b8a123c9325c4ca66b30da2435d4d6ea99aec5d9665351aa1850a766a5450954a8c54966245434cd7661d561f1f)
(br 132
(br 72
(k 7 13 0x1575355d614aed243de468dd5481a46718e3a6aaa40d1b246a6aab51468e39386798e5d9048954c7c105925daca34ca926eab2b05fab31fae89340c2fe3f5db6845e3e71d770a23e71d769215661a2f1faad0c559464bd762958647d262378f47d5e1871f256bb5eaae546930d1eea3a3e3a9494e91b47ee250d2726da325)
(k 8 15 0x34c932bcbd40c3e9754a93a38ced645610eda49249d4c8819056154992254792a455275122aa9915ea9207610e325f854de9a2f49355e1a20b8d5d6aa8930d4481a5a3692d13e551b55a274a22aca70c31cd4653a549d2aaa53085e98663a256113a646a2469444aeea1ea5a2346f51caac8c92414c89594a4ad036ba256130a4ad0321c9b44ac2512568191f2ecc74393616e6d57905522343689ab2aa4b098593411438fa2e496064bd4b256362dcaaa348f9c63e94b4391857c945ba864dcb4a191a4dd5656d113a529654484edb65a2349b11268a94c9aa84eaca8909d5f8b7918a571d741568ba543ca956e2ad1b558f89d4b42254a64d566f11))
(br 167
(k 7 13 0x136a116ad154450a8e9793e911669591f71a671143d0515795a667785aa84c6b445ad05518d854cbd478f93726e9ec84a8a6a51d531f8182ceb64de8ea8a671b40c71a671f888524a192a6f1b82abc43d039588faee66d7222959672fd4b142c7a93052569bc46364f44dcce062449a9419396f112a3038f92b52d1b4f529237332568da971f2568faee1ec3)
(br 107
(k 7 14 0x9d24e5193a53976915642755627566245251231f5dc5c2a2918f94e5dc442bb7354d762ccbbada9652e3f0f0bb8b8bb87d0c8b89188961435170bb8ba1e910b387a842257711b69111762ed6f0f45e4e1430f176224da2ed2311accac54552488a12ea97d8c5d986afa87778b951126912861e2f51743e233324a90a662641fea2c345c3f913478f8b1ab33d22f1f4cd3b03)
(k 8 14 0x46c48c7ca393347c4ed9d2a4a51f5f8cf47e97172664de3691c149ea3f0323e2748fa1ece47d4619f3716f1fa592316f1f9ec444860612b48c35118f84dd5711143059189e91f5551311242919574de56912668f91f4ea861f5909914a4d95ea9a88792d5a21d4894a4b525657936a9509572ae750bda991f6193f810e33a8a560512a131a44b442bd564f91f61d45220da5aabc57b023e94ad127ac093d187573b8d15e92b57a442ce56a1d052112a9e9de2ac9ba18e32756612252cf656a18b96354499d9c77d6c5f9578b9df2b122958ed77d25370c3282cf959c62dcc399c7e222a6a1b4c95923518a169a4447d7651966a50b3999672af1f284b3958bd28686c38789155c9ea6eaf2468da860b27))))))
(br 144
(br 152
(br 158
(k 8 12 0x15596a84cb8a35e851a0e3e9d855a76a56488b324c32dcc750a14508674fca6d463e1477521449d757a2b44797652dcd4b9da446b94753ca7af4a7a6aa1b989b2e4a59689327f7b53e3e1928f26abb176a59daa4554d75089b0caabb2438c9e554d727cf6aba850a5e5712beb8aabbd0a130af3751764d95e85116579a75d48848936e32aacf24631cad96aec71a467f2cd531705da8e855c8bb2cd231764f95a712544d88238a15531914228cc92850a176d70d338942b92955219c519875117a509268b34d230f)
(br 168
(k 8 15 0x10925a186aa852b485a1e49d0eb510e4b676a50ea56843d2e4fa0419ea727c9b409d4ada697f1770faea6a4b4146611c50abd0bd33d0b0f426aab90aa4b55520440a54a542b24a6a5a4395d4d5ae4b53552895136816484d4b49525a715691f2f50917b0f416aaa915543a9a9d95d2d74d5563e10a5ad5491d757a5fc8fd3555848b9d55098d846eeb3b19e930cf498bb5ea3f5d0d35eae6abd54b998624da74d879731521c57a04a312f55b750e3428712b6eb5523e57d360a91)
(k 8 14 0x67a4d572bc548a9ba8d2a464a6f4f72d65b7110a295022f471695354885a9ee91dcce320a87d3d2b54d54508912864ab0896c2eb216a56a048ba842851f4ed6a5c6125ce2e91a68a1236699169111f48c24508b52ecaf48c5ebaed102564aa984712d47d1464f94e27ca79d91929e3e815c86111b0e73253885a479717cf685509595d46e41d47d425790b5ed548f9595e95f4d13b2bd1f6490243d26acd7522565251025095f52d234d0a72bcb5285235d7686d2d52d5657509b84a1f5d13677d5742752962aee328e5ddccbf1d4ed21677a2f6121759928af2943aae48ba1ea121687d665a2b305ba8ab33d3b4645d676af99f0f9a8a9214a5244bd35d7f19f0f10b1771b45d2250bb4286168b8cf879d6bb79)))
(br 172
(br 168
(k 7 11 0x1e4a915221687ab487aa6ba9a9c44290f40c5490b07ae907a6a6ab91053c9520916755b5d4d4e240d4d4d5738510a2f4a92064ece6206f64fa14428af3c95230d02b5a682d6d3b50e64fa9e2e4a92056b9596c6441c99a771f20f3733a5ed0eba1953892aa914a2e4a54296a819689bc3e6b79)
(br 188
(k 8 14 0xefa790f9b90934c5dbde875d14f548952d485508cf4ed032d10965ca5a39094b4f75d92d6bc945d8a96ba1f35067a44b5888e357d0533ca1df4934bd0a57cab102cf968b926eafa86c335d7b552ae92a6a2ecda4286399e4f55d412f4e24b4282a938cd57242cb525a82a15424ec54c245685dcd5726d20a85409343692a428e22154223e4be869bd753548bb45a90a216b926caf286855080fd726d21485a1e3e90b5cad50241d1f4dc69917431a64590357a1325103699169f88b4fd866b95e84d552275)
(br 118
(k 7 11 0x2548520635ca5878af8c88322c6d25485108d717663cec9dc9ce2a91c16a4822b4e247d434dce0b534d4d70a2bca915e954d4579524a83156d36320e2a92b4a5929e443c4d95e43e4e755a881a6a50d37aee15253c8a1d349bd750aa126e8fa9a9a93747d4d4d73a2846726d1140e4a91)
(br 58
(k 8 15 0x1815ca443c8b928522550b9489b427d2b818d385a32b516a3bc5ab4f3a2b495204c910ab98ccb47784a94279214916b83c90a48c1c2856a3e9230b23ecaa9f0f618a147c9588b34e868fc0c8f92242c450f5c842cd33ca549184d5413cf24a9424890b050aa42d3b2bcc3969b1ba895204c984883a1eb942840c7c6192d4ed1f5ca4f0b1870324e5cc3d6a23ea12e5234d0a1dcca1d7d37b8883ae4a1c087916477ae48fa869be9471ce94741c77d3c81d0d371df1fc2d7435c7353c9f8c985828c920441ebe851ae41511579e434ce26948d1c72a3ea4509aa821204a1324229022bcad1091f509e5092469a4dd1f53c3be9e8fe16bb8d05eae5221e509de903424da5a8a7abcd71fc9b3bcc92065a1230743ca98d73260684c9481a1287e16ba828d31af07414489ae5cc3eaba1)
(k 6 9 0x42cef0af549731932a53d9e779334fc26e5677d06f621667cad37afd545e881469430514f3dd7b2048d548a92e4c9428c32ccf34d)))))
(br 147
(br 158
(k 7 12 0x8c91a4dab4aba54c915e4daa4579522ccf2a115243d4215ea92ea3250a9519287a84d39508b26c8d13e7121ea1549571771928e649af0b1af1743d0ab9276ab8854cd4255e0e17653ceca1879578ba9430e3e57eae51d730ad478f25d94b3b2e71f2ea42abb57859335d46ba76bd2bc859c7732ff578b891aec5293e50b0c5e942d30ee4297a50a8e1e91)
(k 8 14 0x137c6a536112351142bad045a83aabc6494b3b2871a1da7bda4a9df6832511f4094f47e2253d434de464dd4323f416491fa38a3c953753ca9a82a3c7f1a2bd1f2d4bd0e3c8a4ac9d0850d0c5d4af61c7c87cddda43d4f2830747e522b4a92e44890f41d739d1dea1a6f611478fe46a35d2a22e71f858d74a4bfd460e47d3753e1f351754ccaf2f51fa391f6484591a40aa4649525e883b3c7f509e45c8fac0a14a39924acc9398bdbd8af2f69e6106f206d64ad4f47e8e649d71a2178b5d5332845d533619571f232af29e95d5dda1e4c92a4649f483c2455d1fc8a445797a21e83a17918f92babae6a253d1f50e534d))
(br 157
(br 158
(k 8 12 0x26c972f46ba54c92845d95e40d174daa426caf5496b4452350895324a11264ad3657aa4d39511e3c88b1e5515d8ab27c698bf85a8cbaabe99ab5860c72b6be3de670b2ea99c5d034d85fc0d1757a44104574ccaf1ee2eea2579150a45c2bcbe1c55b472eb35177235496b2ec91ad6479765f246ad48ae41e5865f91742cbf325ee44464c2c47eeb0f498b39536ba870b15259a870f09b2ce871715f1f5d842c2c48c3d4ea5)
(br 154
(k 6 13 0x5a5610a1618c92ed3623ea9254a16be047d13681a1e911472bc63b5d524890f508ad2549b35ca12a492a3e91d486b91f5d97cad5c90b40d4b7911f87ca49b8a52ea9995e912e63f51)
(br 166
(k 7 13 0xa12444cf1e811423e9228487797cad5cd1c8cb246497b34e8e1af4f1f59528eb98c92556c85d3dde2a439a9f193be3e5ac85a074795e3428491618c36b84af0ea98ef4ac569b28e95922c335f162568fe44cac66ea998ca8fb1957bb44ad431931fca92b3231f4888fdacc92568fd1d7351)
(k 8 15 0xa12b450b5c8cabc35cad8c8b59ba8695a6ca1c2453d572b68eb5992b92f2a52574107115e97a145db6eafa66815c92b2bd7952d44569928497256d793b54a1b4b5152ed09fa58ef3de9e3de8e3deb6a9e345d93ea3de6c22e257d5bc0e34af8a557de683250c6e14a1dd6c2176935ae8224447d2375a8c1485a1e828a93bc62cafa3b4d5f172bcac3519b86b9377b57cd33bca39938d102a38afaec7379928c88b9b8d1d231c65db2461a6e2ed4771bb4246753b7163beea4dcefafde4c5992719df51a18b9e2c6d5d476a52a9282ada8eef1926458576882d1ef343122c28d73254743d7263547c88bb29547bcd463f5d))))
(br 167
(br 97
(k 8 15 0x2b4953249a8554d4f24d56aa119e810815a845a4ce3508a6a54a68f25aa84d3951365e95a4a93518d4a4aa9a9e485ad42aa15422b4a1255022849564e045e871a3f55535354a894a4ce33b5427d057e167f15e8faecc65588f88fa4e0e859e652a514252955342752aa50e5a9ade5295456a25c9f26cda46d3f544714b55d09b2e89e43cf48cd350ab9071c6a0a9aa9a0af0e8cf24c735517667cd6f24d54d76891ccd3715e3c877499790e92331c9338d5541142c483a5cd34ea47d574444dc0ccb8f22849b4983f9e46722d3f56c2c2b616459a70f9e95740d1f294a0a479515aca863529c477a6e8faba42d1f43e7a9ade4aea6a56ae6a291)
(br 87
(k 7 12 0x1534fd370aa976b7a5c7d2f0c95591fa3a6e2a2ab26e5f032a681a5ed315a5daaa57ccf558aa976e334d6e4952d4fea6544aacdca6c665e0f645b3c69a1ca8a3269a4cb7a3c6c27e8ea98ad9ec9b2a2ab818a8c1d1f46e222dcc98289ad1e333311114767c0eaa505555465a40e9b2b0abaaa8e959da22c7b538a93249aa45264d483cf52b4657723)
(br 107
(k 7 12 0x1772f2aa5454d9a95f4d54d51e7b731228f9422dd7a2ab29abd0c9a91f2e75d5ee7b531358588fa4ea6a3c0c16e93859362af515596641d1f5dccc598ed085255522fd2293559551525c9233d465772325a3dca3aeeaa40e9b2b)
(k 8 18 0xd238ce64dab44a6aaa5042d46aaa6a54458f2368b729ab34a95f18e8752a042acea7691fc6957646a2c92baa6871aecab176559c74319307494aacad0e0bb2ccab8fd552d4954a4daa49292f4deba0e35123f8d5e6aaa6a44c698dc0947bc98d5e529b4979644d3ae79d10a54e34c8e56a240c50c2c42dc642d9e247035ea225465a2e3514a6af2b21e38e22ef067a5dc633d7642464c2d115592f59c7c5ea7f37aa850e34b4871aaac275928bf09fa3a46751de8fca477a6e51e3f51ae840e8677a6e33e3f794a49b9338fd466a1425ea3f473244665a4663f8d10f5b91fa3a6b29a691f21687a8485a462ccbb2f9473250f2ec8a852468589f819478ca1ea921655d0347c562ad4728ecf48cbe2f51f56a467ab9))))
(br 132
(k 8 17 0x155534aaa9aa5cb428f51aad053f13faa85c9ce9a5349fc6c4a6ab532ab4b5b94b534296e346ef7412ab3f54851e06a595d555c74129b2f2ab3fa8c7c4b4bd5d94e544a8b3ac2af35d534bcaa22b653558f8ab24681a4c4a53faac7caaabb57172c8af24a454de6ab2d71d0cb0a82152ed54451d2f3035357ef6919574f8b97bde4afa86a59792e6a2abe1430e0e2a55f61ae827ef35d9689b2dca3a47511564db1683d0c818a996aae29d5ed314e67d7eab3719db8ad22a68fa074334c8594e7199e33e065d467a155eab8e333d872bc67c7d57cf95740d1f6945ae4633e8285cad442b75a33efa29ccf9b8ab33d5fa0a7f8d0b92a63e15e42ae4a9abca6ab2b13f53451eaab08a9a69371a50d6927f6110533e8e50ebe50ea755bc88121679234bd0fa1c51a1dd02b91725ea44eb25)
(k 7 12 0x4bc97cd45d5512f7578fcf449953c8af74b0b9af54d4994d61aa7470c6498499e452a2cba26c5ea4dee5444daa37166c5cd54e6174731265dc1cad9771f45d87431ee8fc0c9aa7a52f4e41d1fbd93d45d0347c55c1ce64f8b92f5ef331299a935aaac217707a185055250a94b9177110938f28e88a1e8bdce7a8ca6f23)))))))
(br 168
(br 90
(br 152
(k 8 14 0x4a52717e49e9e50c9ad3c9daff36bb266108ea294f723e5ec9d3348896afcb2a6b4f5d8f749d334b55b6327e214bd93a662b65b2b29a1d4ad96d1c2fe362fd2d4fd8e99d5446d0e5788125699108b9204a3a56993a84d63691d8c5eaed474ad230d2eab2843a0426e8e99108b917213d2b55d8681256a3a64ea11b43a055b19186a39434cd2b1724ed4b755189d8bb95a8687ac85b9dc47d22932f57e28f4d5548fa4c48af53ba593b2469dd5e5f0f)
(br 157
(k 7 12 0x1dd7281173651366195e10455ca8813e8813b5475c8d1acd34346ba43eab2928650d714ae3230caca5eb9256a58795518ebf52e0f2d0bc9730f58d478fa0e204b92cc8ca3e5a21e9693c3561c5c9df1faac44a397ea591f85975264a352d598798756ca352e2335)
(k 8 15 0x21e26b1b43d9c44972a09024b51f2f61e2a71f8dafc8fa4621cbf8d9294d61f4b11f8ca22878868fb2b47e1642d4312256c6ca1a829acac95a16a34390f10f47177230e328e3e4b53595c2c8795ab75f858e0ea190b54e3ebb2b467aa64b53543722a1cac959191fe3f4723e8897b0fa592d1495da56a3c351f46c4b53595c2dee5254397c9c489114b53561935578a3c6d4321e8dcac6199e49e174b4391146c8fcfd2d2228f94748e5ab9236af16e2de8e85c9d7e15f294b5357b91149caf97d3c2f5572be4ea0849e9a818c83cb442168690586528892b487a16755ca065a42c5cc3e6a27ea3c9d650b98fa9f5d0f243d120eab940cb62359)))
(br 150
(br 78
(k 7 11 0x2228929e6bde444903491039107f4397e4ed478127a3c847a262249da252d2f254793888921eab98471204ab6d1ae18c2d3c9121c48988857c9da20aac349d035910f4c8c243d12408d721687afe5e1126120546112612050e04a4f6e226442710c2893ca944cce38fa3631c295024ca8c51cce163249935c68a1c43a961f31)
(br 84
(k 8 14 0x10b43f1ab895a7110e47d0fc691f56a048c923b187155d41283635292340c97d8d723dc5ed2c6120741c08aba5640d7a71ac9031c6dad710f43a5e14ac0ab25cccd5e40daf4f20685a3648d815b4a0d65ae43c91d5c91abea327b335c88cccd5e27a97c3d0b25f1b52cec2bea34f52fc68a35690b6b82661a4f61683e34213254a15ab92f4c717a63e8486a165757c9921e3f97264c1d0e1fca331d3655d5f271469e9ae4385dc3d4a57aaa10f0f10f0b5690b43d9331)
(br 60
(k 7 11 0x524d11c4c9103c8a928c8e268ab430caf35d2a2bd7a276813455a1a2ad2ae04648bb464579c4d14a9320e2ad15ac92a827d2a56932c313bababc836d09b35c389a2af4a8d108735d3e715e93b216712055b592524c95e4a4872664e41c4c90f0b10f036b835176d7177432ce764f443895aecd72ce76710bb6ba1a898884aaecb30c66b8bb4a966711861fd0f4cd7643d6e893093b2779152502a5)
(k 8 14 0x7bb244a9194c902688ab811ae9385dc9f062af4f35c939aea34394f7b98d1ae9da8d33a596b444889d4c91636b8c958e76a7e5448e76cb923b1d567aa492723f4f176d797ae44097a6490740d0f48c519ee4397c8fa966567a2bd0743d8c43f2b2f5cd644d9a243d9223286a8c85ccd5708351c3d72216a321d4b23287cf4f74ccc49d91112b5dc3c9892b93a770b40d462dca31fd577b82085741cc2b93249918e8121e639c50e42d0343e5ea5))))
(br 84
(br 152
(k 8 15 0x1092ae9db5c4192aa519eaf14ab311f2169a43eba9eae44c8e2bd23e4bc254f50a55c95a468dcec85a368793d38e0a99c7c935d891a3e8daeccf578d729a288e246caa1c50a832468fa3d7a42c87a8f2346d8e9111f48e0a8c8bd0c79fc7c63a673b858a1a4699aec85a46a32ce1e2574d4d636ad12728e57c8e0a4ce3247d3b85852aee1e4d54d8db249fa36638bd9987f23e8db3e912468fa8d5731e12252855d60a2f4b929697e94b0a9e9e897aeca733e56850bda5a7a97d761f55)
(br 154
(k 7 10 0x4a51f2076320657d3d270c9388c740cec1eed791a4e4351fc893bbce0493a7647d0fa794f4eef218e5db5d271266798e4f52b47d773b38a4448843b5c8fcece24bd23bcd64504811c55a2bc8dced0325e51c7d22b9)
(k 8 15 0x564ac88457a3654d4742e3e2bcbd35d5995a44b286354791a3671c7eba09135d125cc7e9a1ee51c8c4ed464edeeb3c7eaa10e4ed4f57c7cb6b23278281af5953e3e4cd5f2b12b2386d04b68aa1a671206b2435955b4a6a1b596b91b4cc81b5d274d96924f57165ca965acccd5e4342150e49d3f519752165f4d5cc64918af9d93b47c85a1c9b2be4e2daacb5cca871acabcc6941468ad43ce242ae6333d136579ae654aa4355515f61226122ab1f23e8d5c8d714a3d161226125c94b4bd4b8d0a5e361a82a9a55274c2615955b4a531a654a542e44b2b2ab6c6483a4e4d94a48dae892ba468ca5550a288c2b9a098d2155d2ae998fef718d86aba2e509aad2caacbcb6c14e329)))
(br 78
(br 154
(k 7 11 0x99abd2346c95a8f1f2ae9fa365cd3f46e3e4cd270b14a6b869cc6ae53d37122ba9062b4b34ccc526132c321c7d10f59132a513320d7628cee2b526918fc3c47eb2a791f4adae4ad1b9dc0ca783ed843ed264e47c7d11f5f946a56067711)
(br 158
(k 6 9 0x12324f5911f49ce20ef1f40d12a4a4487a062a8619c6b31926647c1c52240d3344d648fd3d86044c7cb352c3c52cce77111579391942e660bf28d2f52cec9dd5e1f31)
(k 8 15 0x12657c648dcc43cca4254e20857525502276713cc44a493726f6d58549888478f2b6933c09f5598c90b46e63650a2408b8993650f24c9331e4c240e04fa27e939c6b211f84a045f63e91a487d2643ea12890fa719485542499212891918fa468247d492644ccf653b245fd2f8fa4455e3e47e7e9391f999434cd7b59e1f6524e5fd479997b59e1f7598c148f8a21fda24dca5a5e82c7d2249d4f24f070ef489024bc5fde56d3893b4cd2343c3be777927697db5122c74ba4c7e2217e979c41dd032163e8923f1132305a088926e5b63e7123ed19491b2ff1f0ee498d75fe3f0b094a4eca5652948e3e1dccf28e770f98d744ed863264e409a2206c335d27346b223f09a08abc9d33256af8c3ba906998ad2fd32266bb649230f133b1a562461f1b988c8cc47923e89346534d)))
(br 72
(br 152
(k 8 14 0x14948c5e8c78fcfcb1afe59cf7bd9355373e52d2f21d8f1b2925d57352d9f28e3e5e8852f58f272929d94b5e927332ca48d1f23f9f11b47ec6bfb1eba46e9a2764eccfa3c7cba98e34eaf2346eab0909354d5a518bb30e76718c71773b38e7e7b8c32ee6614653c2ca3b8c5dbdcbacce4655cbd2bc51a671f93c1463a92ab97a57a462bcbd2ee362e557176bd246af95c341238f92b9d97b0b5183fc7ccf61893a6aa329ca555c95a3e48cee8dcec4f94e52a1438a7a4ad464faf57617b3b256a7a7a851dda61dc9f0bb3b906a514a46d8e64a9c9da6697a468dab5270f)
(br 154
(k 8 13 0x88a3f272ee93b5c8fcec8faf35924e47e761c7a247d851a39d5e6b2276a7e4433c5d1f55e713477a3d24e3dccfa78a4b5c8f2930dd6855c353ddaa9a0f78fc9c7b94993aeed71aebca3f3b5674a071b1b5c8fd3c8fd648fcef7a552ae8895e2eca3256bfaae3e47d776b8a9b5c8d8a387a471f9d8d747ca3c34499a70fa78bfa165e61e86c7eb3751de0eebf4bd5921eb921ed12765feb2a7e449dab2a7de5558fa6e207231769fa6658e071f49e7b5d)
(br 134
(k 7 11 0x47c5d9725e907578a9aae3f2b13f5f91b4ce972311faca9e1734f8d830d2b4f9984a9c45190eb927e99a8e8993c445eaae57a362f5572be56256a9aac2ac992be4e3fb0d0b2ae63d1e3f4d26e53e6648d5f54c2f57e7bd1e4f49)
(br 136
(k 8 13 0x1c41f56735e56a7a6eb90e253d375cd943be9e3be924bc579c4b3a5e890acced334bd138515e2b2a5ced2f4493b5cdb487a3646e5e2fe7e99de458e97498fd7451e168194f9fa965d53752e1e4dca7cae362ad9f28c43e569fdd54b9190f46c2e4959d851cee1e8d8c75dd4f9fdd56711b9d92ba7d2e3e3bd1f35d4f97d546ba4629f675565e35c53c8c1873b52c7d2f8786bd654f9f88f9875923f3b0c38fd3c4d92b85b5e673d)
(k 8 12 0x35e56a1d949b9235eca3b1ca3b3eaca5f8d8fd748d849a24b98fd3417257bde46042aed2a7b9c45ca347f8fd546b95e7197640d3361853d5e61c7c4ecc349a8f3750e3650d4f0c334eb2a3e14c6abb6d93c1413bcf98fa5277752163e55c71a0e9bc8cba90b1b2eac699f55d0b1faa89bc6d27127c7ace4def65fd476392fc6c7ebb4909faacad35c469deaf8f82091258e92d714e83a5eaf9188fee4bd15429e3e57d743892315ec9ca885c7cd7aca164f3d)))))
(br 66
(k 7 14 0xa70f243a5ea52f4aaa54c90ea9593e9925638d2b8f91f9192b85885cac85ca485a072312b5b95585c7ef65350dd8a8c408e268932b88993a911648829ef23aa89ba83232ca8fca482a9b2fbd88fa6f05537627f12b4deaaa6895d2d2f948aaa54a517a9998c3c5364e0e2a4d5656978d11c653690e38697d828a0c8ca4a831f1325cca43f8e269cc6aa4c69b57)
(br 42
(k 6 13 0x1f479204c91858f8811c4389728923f9110244e16824ecbd948a52e4bda48ad294bd98d75052925e89352c341471f4ed575c9934d)
(br 60
(k 7 12 0x14b5d5610fa8fa254a34a3d29647e77754ad548fd754d0c7aa8869fc7a3b49591f9dd550dba9650abafcf75d6563de6f554371a49d2f11f9ba5f7b25f8d15a5297ac7aed241c55e5e83d27657d755a224b28afae9c54b29)
(k 8 14 0x14d1123469298a53550954488d4c99228cc71fcaaa64b9208c92262221a89324e26888d17444c44469448689bbb50da4a04a4b441b8d056a0499346aa82a9a868b2c150d1a2408814cd577a2f5110e288da48197aa4a227fd28f49d97a8888d579114588d25f9f27694ded4325337434bdcc546234a5264978fc8fceca4a767744497c0c4ba6e4caf58e5eca4e34a0d55471664bf1a638fca49dc97a4703444bd3f93b2f51187d74266aa98a22a68254c99dd554d29a18f1f2f7234aeab4114a2545c9aea3a56993a89da94c4a56ab31ba8891931114d44973414345553229512888aaa1b834bd05a0a9a252765554d41caacae8286dd71a1f4bd16668a54b2a94248b6878bd3fa647a61)))))))))
(br 150
(br 152
(br 84
(k 7 11 0x85ccc8ba13572ae63a1e2d5577b90baca1caba6626c3fc250f518bb144a14a8e44d90a4a94213652a8d02266abbdc8d9a68726de4878bb4a9462548fa8eea5cc99cad4f7b8a3176f72e2aad2f4228d4117687d34a7a82a6ea4466cea5dc6f2612ae52cd655d0f4393343d2a9d0bb2ccd3ab84dd7cd33be66638a514aa34cc91b1e1655d3331ca38c93b50d5721c99aaea1ae45daaea1a961f3d)
(br 78
(k 7 13 0x55d0f52cf71645293649147810953496752d3d24c4421d4b3dd3d2484a9eca7c08f752e125110f4a97e518a3146958489520cbf33231f022fcc3274250e0ee779eea310b4a9467bccd3618d1721f3b3dca321d4a8117e5790b21257cad0e2054a14499a0536d110b43c878c7322967b9470bc09332d4a343cc2a10d39e8a5146c3858bf28c878c86b90e52afc52a8e1e102bf28e1299)
(br 90
(k 7 11 0x87214a5049136698888723cc256965529792b2185467bd950ab90ea7681d52ebf0ea5d4c2a36184b9844fbb50e3b54a811793b73243da15e47bd94edc0887a8cf730a845f9ee17f653a812986f242dda11f5f9467b9d4594f747d7e95986da1fcab33ced22e86a36f7c485c93676a3ebf21c30a8e3299)
(br 66
(k 8 14 0x42cbc9da7f55cc713200367c08922661209284d94722e418a84993a89976847ecab9294a12329911965c93b2a1b672474b30a8cab98e878ed08133eca86857ae4a1266ce6151ab22ae611d4eda5a1c84892425651c849a648132e498a1346f36752cc24cca355d4b565da951723f84cc8d0d1724394a2ed370b5190d45eaef73223dd91ac8a1266ca43cd128499ba8a12644c9fd5731c31ca3858c78ba3231cc8a343c5197d6322e85a1ea52548ca64924cd174650f0a35c8a35794ad121687a848ca64c33d)
(k 7 12 0xa327cc9554269d443c4ee17b11465fe06ca134751a240e046890399bcab443b022bc9b68a5428c19c089a30c813a8bf31dda232a30d72bd46bf126c32f4c29913eaba1e1d46d0ea55518125025b57138de55a0fe490c21fecad10b30e6a330a052a2ce7bd94ed0727695451a1e61528badb4878d720d461470b47ccf15ef71289b6509b519d46391f51bb53309)))))
(br 160
(k 8 14 0x45d1140ca12ce5fc34b323743286b190345d3a435172470354b5c324a9ae8c717e55c092321d3d2fd7231ca5ad49d246a9b68c3529254f4b496b2b8b92588c9c52d0e55cc79e92a256872d32f2fc256965fb0c54ad25aaaeaf35e1a1fca3ad56916aaf26ac335e065a4c755cb588d3c618a57195f928bf5752b9192381a363bcd313b6d8895b1533d4ae2f3b1024a9232ae63c9d3a57cd342869c951f1572354849d3b073be2216a54c8c57d0a225525acae1a0d748d536d24b5f4d607592da35e9ea496d34ece40ce314bb6add278f8b7152afb8c5d93ed386854c7cbfad70d2daa4da4818b70d7b6a4ea98fa8e5630c8fb3ea30e369206c71c68691f3df3aa4d5e8709)
(br 80
(br 78
(k 7 12 0x28c3bcf2a78799d9a469a76a7e0451a969ea9e9ddb41a781444320d631604ab592665188bab4c94ae769b111a793328e76af27658d4fd0b224eda16475229f0242d17b693340d07322b8c3eb228caad70c783a1e2a8b6e6f4226da25656d8890b45f0327)
(k 8 15 0x14b2673d21e88a8c1d6164b916155475921f4f15a5193652cec518a34394a31c7f28d37271461fd7a1de4d94693216891fd8e5996ed71c638eae2dcef4d66651abc86aa681a36a1a5618487252889e6962232b51867c2c40cd74b256a323e42ced95a1c7b86242ed2b9ac8871ee97abc97ae69e47c8ba16889d50f2b2596d32b15e28d0e4dab459a7e4e1eea5c1c8ba233728e4f95b251ee51a5f4310e7b91151cae76b527a6069e43d2b27e7620eb4e85814a4b99382a95645c2c498fe44c0dae2368bcecd720f274d91b55ca7a773357aa4a48c3949811ae3115ea9186939ae19ac9915e442cf3490623ca769395f5909b30cd7279a7812a86396e890f33d14e3fa1c64bdc43e4e6ba772f5288d93d4bd9e71da426a529eaa46b885cf6b258d2f9ddc41ae7f43d0e29e6b9fd337b947814457285))
(br 64
(br 136
(k 6 10 0x21ca31462ac243aa14a7ab2064315c8a327e4eb50c34393616495a6e6b2ce129d07f2ee122cd3a978f218c95ced4629e4f91259256aa91d0d23d0ea50696189b93859cad378494a95)
(br 192
(k 8 15 0x117153030e645c9952c8c29d0e529832fd4b38e8652d4792c2c4a93752b4c3a8a32e83aa8caa29a43a8d0f548bf0878fa8c51d2cda428bf3de9e0d33696a8910a75acae4a995b1eca3a9b8d5a50f5f8692952a1dd46224ed22f7918f19a595b2fc86a4a9ba8c51a1e9528651d2e121d49d1ec4eb4eb22b2a5a1cbf2569ec32caa6850f72b2a243b9d49db696d8c885a8ebf2a7671924fa8ef7b483696a890aa8494a9d192eda495b54c67abea6c2d230ea4eb4eb3272861532584853b2445e3292aec20a123a93aad1129f4d89f1468f23292a6e6b5545f947432cd8618d36a1e5aafc2fd5924b8d36a1e5aa1cf712392a6ea35c90715a4fc95434dd4b3b)
(k 7 12 0x214308615a56a42d3c8594da18389349db490b5b44ed7eb21342aa24a1a7693091362945192a5298452a76d227489a482250e67abea6c2cb3112e348eb327155b293a136795a7224249b296f227479426b33b)))
(br 136
(br 68
(k 7 13 0x61a5e9e9acbf1366b8855c94aa31862757e17252a14b527547812b23a90b26f81aa97a4a89ea5e1d546b925451a950a21f5d28e8689b35d6476d556a1646b4e924869559da9e23cc3528a55b64e1b5ae61276acaceaa91e438b50d647b0c8691f274d8956b8e31649dd550d176d7529e4698d75b44a94b552ab712aab39af599586b23cbd29435ace47a764a5566f09)
(k 8 14 0x52a142949b9da1211e8793a74aa8d649d1e9505bcf6b28494f4ec93a76a7e541db3b49d3657d656a35c418714dd54c8829424ed38d942cce2611064dace1c589aa9673d529554646ba121c838a32bb33cc3652e2564b24ad57aabb41472757a124d9d430cd7b68d70d2c3ac9174ed4b3d4a919344711644d93b52d37849ac349864ad364ed4a84acc57ada34a128f4e9e44f4f242827e762cde48493d39aca4f933a7d9c48c9f9da4ea7a3d3a0794244b651d434a74294f33d4ab2403213651a1ca7a0c92755a9630926644d924d73d072424213a86ba76499ea8c164710c86bc2c6ba9ccf24a1287195ac95957431d8b3284cbd0ab9))
(br 104
(br 157
(k 7 14 0x14689264b52c697a1493abe126732e6870928e5a90a8489a9936723d4393a1c5a5574cd7655a068ba367788f2ce4e4651b9aabca196a1124c9cc714e8551c50aa50722791b45eda5389eda4a34cd922168ba1c935d8819466b22f5550cb395852c5d3e9b)
(k 8 15 0x2baaad1d4b5354928ea5c952b2169196952656b71269293771a067f12f92a6e95a6c215722ad4a2e491a96ee254b9296c62d681a8ca9a54e64ad03438f740c51cad3743246275254ae16b6889276be2565db2248f028910343d12b52ca9eb02b4a1573591564584dd8ce6496a61724394b1f15b2509b29d0b3d5195311ec913d85a2ead2a6a5d1dc6a194d12a50d0e2950b6914b51d122ac44a8e3e38ece59d648fa8659d265612aaf1124ea6ca58d943604a1967491675991c9c449325a8874294956440d2b36da48da4695ad44be329accd575792b46d2393891c9c81a576d24695d7cbcd0e134f))
(k 8 12 0x1992d2652f5570c354e9652e069590fa1db42e485274c229435966a1db4f2294b9b4895286bf4bc63d2daf6310f31d69b3892c2d2b4b90f13b6931e862fd2f9b9652176955cc79f907434b691f41d0b4bacf57a5c24275523b56b3272a5a55731d0f848a3da4a3ad7574cd0f5c89bd5c4e952c7b692546c5f92a97c3d4b3b04de64851e485a1e42dae9daa42b4b73b896a9c2512276a92a695294b9768bd4ec99a1e43e76a910b9d9695ca167a0c69d9e49d9ae84a253b59)))))))
(br 90
(br 180
(k 7 14 0xbf28c8890e5fa7e81d2ca592b4a52544497c655e4a42861612c95195cd3c1655cc2e4a8ca23590d1a689120485a944ce175992a521a31923294a570b286aa94268c6e6a237554d6233b050deeb28e3adc5ca0c6d07176286570b92895c1c959430b9a8a3b454128652147a6b443ea06325249f2ecb2a6b2b51e2327)
(br 174
(br 152
(k 7 14 0x13e48976754a44d8a9afc5fc9d3f4cc47e7f7148853a6c49d0e5fa455a186811270eb3f5f88749d3f97a44a95d8935ad23122ed4a6ab0b09f2ed4a5793650d674382453a94c6d272eb3f5f89fdc45ea4e9fd8d5597c5c4f8b90ea815d893a3687176b8cbc8d93f46d76bf48aab11186488a3132bf1d6ca2852706924a9452d0e07585aec9aa4f1f5f8bb97a453a2764ea374b4be530f)
(k 8 14 0x14f0d193d6444ac2508d0a252349504a58afa78a1a04a164445d03277034914252a8f715867617e97a94d113a8128561938998912864f0b40eb32515999a7e5649faec9f51e4e176a3aaa49093a76a55671aaa9e45f93f4ceca53c47e1677ced27448bb51d3a91a49274ee83112964be9e1eed0ac2792a64e9d849665a249d3ba0ca4ac8912a6764ec48d6561505da26ea7ab2c3223272b2b091f88ced3a1a33b21e81d64a7c44acd06ca3465335))
(k 8 14 0x95a4f5917948d241129186891aa89fa3755a0c440d19fc36b20b92a67f6da0893b44256612a6da24e612a57341a6c64585415f92ba58bf4bc5fa96c327eafa7876e842e4a5a4ac36520e95a3e9d9390b40c93c3eb230ca53229128446ef2d121f611224ec467735088d2ee2ac85dd2c57d1ca594b66491a39d74251ef251caf99f0f23646e7e30c9187de49fa36564bf28e1f6510b47e7e42e4e222918d8a52965fa5e9187a766a2bc87c7d3b08fa463693a660a148c6c57c9d338ba32142c3093569429187a742e48da5e9187de442e662fe3628c48afe1f65a6848c2c9b1ee99a1e3ae86ab31)))
(br 84
(br 174
(k 8 17 0x64561142b08a10da5e95a1c90250e4571b293b584498c756e76acac28121252a4ec09594bee291285125e48958449eb2a10a5b8ac2714ec949b91fa79ae9d93f10b6ba4f572173b2f6c235c4f9ae35f4241ec327216b890fc0ced4329092ceec217329495422e32548cf4b09222e542284d7302b09433b858912861f3511f949a68d94b28d2f91851a5e999ee9fc8dae14771c7d294d50593884a671f137435075597b23ac8bda871f0bb4f48783ca5059dd0421e8dd2cd61433355dee42d0f5190b2470943c49d0fb3ab2872168b9369b99e2af0942c56977171cbdeca1ac85a1f2f2168ba1e874e8b92ecaaadcaa8e34393b51d9cab9462f616868a387d2c85aaa87cbe5215e4e9a67bccd274fc2851f2f64e9f92799c2c459465997669c3e7b31)
(br 180
(k 7 13 0x45cbb21e4953d10a5e9436399c2c9fadb2b13d4d61703232465255cd644a63654d2f92a322528cccd032332b6b9290baacc949585d5664a874f481cbd734f0a15643894291171585daacae48ba36a592971285619e90f1c4a19492b46ca113a489438123287d866a4151746e833b119578950b50e5297249535389254d50218dc0c95354884ec944ecd4b6885e34855cca5424d49ea53174168327)
(k 8 16 0x2be1ab2a9aaa8ab95742d5486aab6138ca43face1fc64d5e9640d46979555647b94b3c8c71fd0e97d84e227f0324c6394659cec2a95559559368abd653b8140836a2463b1b65554636ca634ac9b5137148c944fd4b8f95e2db1f0b98fd0eca214bd55c71a473f1438fa5e616534b2971b8692923e94d5c8fa5691cfd1baa8bb1768713b2d922ab8e2af50d37828325c7270b94898f1b23729a6d04828b6c1446ee3252aeba8812444d42d36f21366497293a7e911fc559a7571223faae34c9fc2ce3b3a1c7b8b72cece951eeaba4e9fa8c6793f419664d83b9c6a79a4af26c722877353cc305b2853c9b82d94b2c954d0b731cda28d5742d5652286abd9487aaf4d0feabc953b31)))
(br 132
(br 160
(k 8 17 0x2571714d97c6c9489fc7d2f818ab4a4a3afe5666e83d750d1467bac69fd564652c5da1b2f48d374a636435559592b25e9492f5d54b98c6d376d1378da563de5e94886c6caacad1a4a52f3fd7c555298392346e62244aed1c9f9b8af3b42fd2251a375595b4c45cd3a991fa58f713f51c7e562544edec9b9fcc70fe51e5ea5ae447e8e8118ebdabec98d842a244dd12949a627529b6d742256555a535591adc4ea9228ca5b0e3e2455e2cf2b4c451a36a5a771fb29674c48da771f1ef37ae89dc7d37829633243b95ee334c9b8ad3263f3ba6c9cb28bb2ce3e4997a819470bbaea4ea5c7cf71865cbb5220bb6063f5d11f4a57f1b2065ed8c6b992bfae295d2ef648cbdaa65992b93a971f40d4623681172911c6d224e8d9271fc7c8da4c47d22bd40d8e24e8fd742dd278fa536513b918934ec8594d56af43)
(br 166
(k 8 13 0x10d13b252769b89d93a1a2b4bca924dd3bac8f29d92881c96c2812868b89d8da1a25f0b34cae8835253b4392a440eb5d5949ba7e46d0ba3e344990b3c8a1e04a1e76b29d9291b09a44e356522e8f92f8da4e9da4a52d1192409573b4754888fa76ed0754893228e64a547b654a74a24e87254b1a4f050c92dec6f72c72f1da94d2d574283aa53ad2b4bd129d2a64519795f90b1d4ed978eda5a46ba24f1f4ec8ba3e8dde4aba4e49cb78f8958dd96ea34451868d9d7e7b91b97a969114621f652774f2369dd9d7e7ba5e27cf7a5eb438d024c849c2ce330d23050d1246168da553b31)
(br 148
(k 8 11 0x1052ae9dd745c94a55d3bce90b5513224d3a13b4352d942cd4a4e8a704aa527512595052ae57d553218dabd557220f5d10b5513f2d9079dabc929074deba26eafb6885a4caf216ab572769fa876538d8455e4a2af25b4885c7d5713685ceeba4ad3b52c4293b43b283b95e6d2968509242a9424ab6aad110a5b43ad7555569555293a1c41466daa82aadeba7d2baa510f2eeba52eaa855c871435a5274428716944ad6d7424e0b6514b859a64dd553331)
(br 152
(br 78
(k 7 12 0x17152455c95408932bd22095914cdb493b22b394355dee24e7b29c49ed6a1a455782d9491a76286a7c2d3bb391fa589dc2d1f979577b8b6aaed109b9790b47ce35f89dc2d1fa5a445f8a238a644a08453aae5115738a6491a1e15f7b43e362fd278fa47235d2ca6494948849f3e3399e4da472234419ebb8596593a864da444b25)
(br 178
(k 8 14 0x49d4328693936d12ae28c912057e49d57b3ae44892368a5448af486aaa59cf7417122bc3a38a6459d725e92a4176210e4ad9d053df7a3d14a5253f4ed1150d2241532292a1e7c9fd9cf712a4cc147ba521eab8abd552a519634fd611465c96f4355dee204610412557657986912f49982a145e93251a1eab94f50c87cef3e35d0f21ebf28ece55def5d123a386897a912ae93a660a48d4353c5f9ee51ceebb75)
(k 8 11 0x2f4af1224a8a3a976d4cc15250a3204ad23eaba44155224c896da2941c54a40ae44fa6497a9651a46ba28c81254cca4499132488d31ee944c8da48d76aaed20a2f50d526ea103051574884aedb681366d69522135034921761928a19ad4b2be9dafc85a1ea315f54ef6abbdc6490228d6752d22edaede4828b92450d414aa414da55c4893305baa4a42ca190b27cbc42e9687216a32f651aaef7ae891254993b47f26eaa75)))
(br 164
(br 72
(k 8 13 0x27697d74ae9435694b2511fa191b9dd5492aab1123647eaad114393a562fe5cd0d278fada42d27125cfad263d0d71345110e86b174851f447eaa82a5485af45186a4352aa51438fa4a95a4ed127e4ac447365236839278f92750cbd055aeb1aa5928ad82885c7d1b494295a72baa92f4dcc6b4b2534abad550db883e91e5e85552c94a594a2ed2b55888c71565394b0b25e7f26ca3a4b2768a248f91b24ea1c7f22888d71fc5d9868dc9c9da569791b93a6c30cbb9da5697c2c5da3e818e349d0e4a237432871f25e9bdc60a9d)
(k 8 13 0x2aa4feca95021b6aba2ee4a9d05592879216aa5955d16e31c4227ca3254e86d14f5d5e85193f4def6abd552a892ba13ea336847c955d2a94a5555d5b4553e8c6d755546852d12b2d550ab902e74a36b1a89594469120e48d3ca764a2944f9065da2493d94429122ecf29dae9650da428874a98d2154a89aab443690a4371a5745185ba1d4a5501d55525569326d4489dc8cb6c9dda14f3b1ef37091eb6bb6d414828f3254e8a30d7519b48525e3c9462ecb731d0ea52ca1e64a9d2aa958884349b8d26e829051ae599e64a9d17591a5e95bb493d96c215a52aca47d3a27cbb44d7444aca15b594ec9444d55a281))
(br 170
(k 6 10 0x911b448d7456cf7af9539b981a38afb170b2bebda6cd39de34309722b3814089b2fd5952d2379143635a25283e911409b58d5cd940f35d528d2e05710e230d85722455a89)
(br 172
(k 8 13 0x2b4bd1a22bcd28897a9102ecd25eb452240e8455c4d674f216e109a2798895744493aaf6109a3b926d140847d7661964a186a3e90bb8893ced4368e751148835aecbf5c4811a24d1436894342ee39d17e18cf31138a744444da869d1d5222878140de462c9b05293ad1c8b02b0c9cd39d86d2069d0da4eb4581a1d941d5765f8915e888ae2248f248d754a50d275c449a3e712055a0d18fa068123e81903b297134a44345718f9c449e762ee5e9bc453a89)
(k 8 13 0x14b4bcce97aa34449791a5e94b4bd72388b988902444bd489d451da1ce8b4e75a228ed1c081ecf27121634a46e217eb3cec81cbe229d17ad0afa51c1546dd6a0702296afd1e224bc85a86d110b979c511b8a241eeb79f8b8cae8e14a5771234ef2274a55a5a391604a393669dc6762063e8ea5297b5d20649a74d084ee46d2d110560cf7ae91f24d3b7131381a1d9459cd756cf752e5e9b8f79f89f07d4eacb8b13669de4679ef672ce76146abbdc9dc2e8f61))))))))
(br 152
(k 7 14 0x8fafc3b99f2f1768748c6c17e4da44772169228e3e50c9c5198f3f4cc14663a461618f635fe4e9986b21cbf8dc44b38772be4e9f92759d0e49d3f979577b8c924e919ec5c28d4a28dae2ed6d29d5724850b0cd7297324f52f1768d98669a1c24d7656a8c56d7624e7a28c8dcd5278fafd230f)
(k 8 14 0x3ca842931f49f22b8a448d8a3c7e4f410bf938a3c9dde4cc4ed76bec9e3e16d5fcc951e4f1fa0891a66c30c38790b99cee7b111ee9fa3648d034cd1b23650e7f4f21688a0759619034fc49c6c569665dccc34e668da7ec32be4fdde51da6af0a1a04715d9174f91b48a967656499e049ea7e99a447ba669fa0499a7e716b90723e3bc2d1b14b8113bc0a3e604ee812b2d0947c0a8414a7785a36d13023e94b6128e27cfa28cbf4bc28cbf44e05221c497e44389e54a51c9facc464f2522248c8fd3c5063e91d658620f2347d0f6b86babd1f2848fc2c50c3c8fc464e21e8dda487d6487a8485a065e50224b0342d438121687b4493a476124e8d851c3e3f119dcd4b48f22bcd74eee226b8132a65742d2a6a7921f6d0a341431c095443cf27d508a1a0852c9da329)))))))))),
    (br 141
(br 167
(br 170
(k 8 13 0x51c719daa3871926af295b20e5a3cad376d28eb2d7ca68b930e828685d50e5d6ced91b22e291aead6630b16224572de87a968cf3650a5a85ccb5398685797243cbcab136cf17eb5b0e561c6266133b2c6af095489b242a163fb0c90af66396ab98fd449c855a5f411873f4e63e484bf2e2c32cc59cbd5f16b53958bddbd0b5966216abf28e5b74257abf219badc91aa626e9fa12579379db66f2276d9484aea765cad6165a52db28c7324bd4fc55c24af2ee9b8e363cec31d225aae6a2ef)
(br 178
(k 8 18 0x21c9312e9ba96cf1665dadc558a8a33331762c4e952cc62c4e955b36cf19b71a66b7af874b0e4ba6ecdb3c59e32a88bf93b0c58ace364b55fadc99a6e93a389b5b51954464976b7232a8b0eee24ccf2c681aaed621ab73bd691332ed6f5fa9e9c2bacd2bab53666217731938cd99c2c729516c522504308923ccb55d5456a4b5376387d23d676c8b199a2424fb116eb52325bb1c93b6662244bb3248fb96825466e1568c96f5f19b0b23a5cd466773167a4a9a48d7354e4e54dde5345fd056e47ce959ea33f)
(br 114
(k 6 9 0x5bccd4728218f4756edb2d2722769d2c51f13b19a495f6842459b7909b489d29d2c6635d2f259c42e66cd2fd3a4dd634d)
(br 90
(k 8 14 0x52457d2266ce466973512624c4ef9c8b95e4959df61a8c7490a625c5765c55f526c6a395f9cd749396e77a332d1228e9726690b57d273bcaa58e334d2a226266ce551ba9695465a2eb395844aaf25ca5677d463a2445bc74b933451d7b5babe85a4e77954ba99b19a694d4855133616331bfaec8fd1c989df39aeed413b31ae9335463a434ef47c91476c60bfb8b36a4aa290d752d5351d5d90d4b4add36579528e9ba829c95196890a25793669a5fd6323f474e6bb85)
(br 194
(k 7 11 0x8e95486b340e244d44f26c99b2d272335d2b3a435d1b26692754656244d9778cd8f95d4b54b750ef4de5a2e4c92864248495a1ece4b5d214e67de4859d4d9122aea5b5166a14525398e97526ecda689b544b70fe6cbbc97cde5a95)
(k 8 15 0x15124d6f0af33672336a30d2e29c93331ea290d74b0a624acefa8c744856f588d94857e47d2b4659b4d10d5b5365a4c79396f56dde8ccb4a8ade4985fabcc3335491b33112266d461a166869df514c63a1369127509216af9ded948442d2299b369a2b634a3b69365214ce5a950cda69518e848b343366690d7466d34a8c752629ad9486de4849098f4d5056996a145442cea2ef4c63a2bf313beba4acadbbe5aa50c74ce5a276a24eca8c74af6c8c92c6425454d668a8c74935bc99cb50a13b510efa899b1d1b30d192b199a90d34324bd5ced2908c96c94d546672d4a95143464976a495fa899a90d74545929590d5dcb54b95))))))
(br 157
(br 155
(k 7 9 0x34e8e67d2428ee53663b6d052db68e326a32d2d2a58b6dec67986cb2d2b0ad68e0ea48d1c57b26a33523a33465cd4476d2a8ad68e4d59247cb69a74772d34a591f29d7e1c76931e5a17f7914e58d1d1f7294747d6a12655a342c6f2a3a6c59d62a597f356c8b52c24d97e750d92d57e2949571a4471ad25258e6cb26a355)
(k 8 16 0x5ab4c5565e9b16a364baad57113671d8d2231c48a5ca7649770b1dec398bbb8d9538d9b3dbc6c8d95f9964d4b32fee6718ed366cf791a657d373328293939778c2dcea20485224eaed474e54a72d76da51cbb2cf271ca938e546db4b6ae7513be9a2fd871a22657e952ac334b9a6aa62eea3739a8b50b9ba9334d17f410bf46db45abbc2bc995fcd4a5a5e16630ed7475fd46ab1f1c657616999512a254716cb266a8dcc99a8f677492750472d2c85adb4d1ca2e56a46aa35517e546ab358f8b312faea72e316b0b25e55a4e2ad8f5177d245465a1cb4923e395692d6cf479a8336ceb52d2b8951336c6911225d56abb3269b19))
(br 142
(br 164
(k 6 10 0x5ba5ee52cab7ce42973749c5bcfeca2bed326c8499b2b38edecf0e95871a16267e359a0b75399e58cde728485297a4dd62e52569bad6d347296b399a1f45ad546696ab3958bb2725aac5df51)
(br 152
(k 5 9 0x4ccd30b6b66df4b179595b259e67530bf4b5756cacb550b79b85ceeab3d956f5e6be2addf4d)
(k 8 14 0x2654d2973954466d844c8a7668a75a82fed34728e76d4d4b9ca9a38d6952d73a8d9c2cf6d96a6a5b496da467a6b651a69ad868e9f9475846ccd6a62cc3e9678b5cc6696a96ae6b4d9c66a9616f4bc58cf2dee62e6cf0d19a2cc73266a75ad84b3a8f6da89473167d16b0d28eb32caa394e589c767a6cac9aa7ea893f4d56a2d54b2d216ea70c23eac6425a521488b733e12484bf2c5b20d9c8967bd5a56b470d92d68f4d106818a3ad5a628eb761cfe575526a25a9adb469e6a9cda4b3d949ad868e1ca9a939b2db561a58a71625c97ae328eb7b3c17ae333e42b48c363cb4a399f0917a5a65e2de961d57e0ab33c91bc9547529562d928e5e65a2c579586d2b5aa86c9c6bf06caac9330f06b3ac4b69a74b126a38b56c94b67b369b37)))
(br 147
(br 166
(k 8 14 0x29caf26c95b4c71b0e69b0cd6a7e47aac33d66246c65d5352d68e1d5652d5355d9ca26c8354c6796eb3122d32c28cb0cf22147525b754d45da8eb53950f4b1865dac6648c9b2a6a729693956a1867f1925ea44ca8cf2f52298ad6ea2ac76a561e45914291b19cac334461b26ce950c36c8b316661b64e39c95330ce3648a9b24a9aad7616ee334c5ab0cb3a38b338cbb51dcabf09d394fe4d5656c834ceb651395fcd44e53a9517e8bb952213661cc43a9f457662915aac46cace0856cd95511674795858b0c61aa6ab11ab38f8b58c8d330e6ecd)
(br 154
(k 7 11 0x28ea8d842ce8e9c94b546c75b0d938d92b1d9c39cea30d0e56d9e17ec34c8d1176bf55c7c488a5b64cd648b55d95b72cc40b5adaecd9a995b59696176d8a44c2ac2d95a42e4e653ad6a25ecd91366996653ad68f2b28e4e967b28912fd6233d9a66cbf362cd8ab5fdd5ca2eed22fc66d945fa745fac672176d8a445cd229cad414eb527523690bf48992c7a8d242d6a218763489ca26ce330d9337)
(k 8 15 0x51d53bace4a3947b499a5d673490b93357d28ebeed56a51d39c292b19b3951eeb51139528bad452a5053912b5176db414abb3955325747b68a3cae822574714795d4ed20d95a6569ba946cad2952729bb6acaad6a32d292335b15aea24e458acf517695f54ca59475fd045599a588679f59b2fe96b38bf52d678499b6c4bfd2858a44b519b9b6c455afeeb490b15def6638a55ace5ca0feb496ab3285671925da8f0d4c463a8ea8c644e4c9a8cde5b6509ca9442d9459e92e53f93147c22692e530a72a14989313be928fa94b38b92648fa957f65638b9ac664d2452e143354b652623363e97e9d5f692e5075b294a525cbb13365270a8b8752957ec74888fd044eaf244962428e32c54ab2d26f60d2a74b1a4a945f96365b48e5344a9acea70a52c576bf15b67acca8bbc729764e55659c7d6b5d)))
(br 102
(k 8 14 0x15d5353a529633310b5384a94ad926f334db248f94d998a5d754db89352ea9aa6d9291039536b79993353857e9b33588b2a9ab7296a6cd5b257d3f52d495359f2b26633ef64cda6254a52d45a94a4ad956f3911faea9b0926eada165363e42d1f26e97dc5224b53550553534b7ab6cf2cf511535596661c7e56534b294badb3c468b15bc7cb2d467221636deca4a6e8fb1c8c9360ed8d95a449aa72a89a35be569b94d8fb668f6d272a489ba8e9ce16a22174152499a5751272a4b96ca51ca0aa6a5a8f750d933e96a9a8f99296a9a8f8130aa4ce44df0a5cef231e92b0d466a54d4b2829caa30d2a3192734914b8c9a2b9c7eba56d4754c958c99bd4498a562cb519bb648ca6ec71519594741ad65a16e65d7c2629b32cb316f65546beb3cad192725a98e4648d4897399c7e9b63)
(br 132
(k 8 16 0xa8cac5093a9512a4e495d24b3cc5cb6512fa0a7e2fe72295672fd4b988c72971f3be935d27e14ea114eb914e6ca966e28e9fae4a11b2a59592b4fc98a7295a1ece2be438914c95f2ed0b47d473093fbc88723e992aea225767b28a72ed3747d12a55f9492a277a449ba57212576926e98b66960fe908ea7922477a444c57661b646ca6461a846c8eab2aa2c93452b5517916f559f8c79c9674e6922ce952bebf1b34b988c312abf52e6f4d)
(br 152
(br 156
(k 7 12 0x17512b552565fad4599562fd76a512b2fc55256aa5a855d54952d55eef0769565894355266b54898625ea5bb4b114ebb4cd4ad312a2d495578b113a6ccbc639b34b2fd4ab712f52d6a529752ea5ab46ae95db5d54e5ad86ca96b396d34e5e5fd54679c66cdd4e5b78719b2b1255752feca57c5ba56669b)
(k 8 14 0x368a563a66c90a563a66bb0a5a9b753a8bf528c92ee6a9129258c56e969faee6a11948dc433e9658d8c77a2eafaee9a56d0b47c268ea589e45ccbf85936d089b3a85f9370b47d6291aa85cba442e962337519f35b1a4426c9226cc33c89adcc53c649b2fd22bb04d986bb3c8b126b7311f58afc9b48d56bab514a6396a2961929b7497f5fa08951633331c9594b5dad69a596a60ff9f26eb531eab2d1622dd2a52d3a2927f0fe63b8c4396f1f4cd4a2568cb3c2ccb169abee34cd22162cf38c4b54d4a95f58ccd36e516e9a8952d4b717664cd55e15f352c48525464a0cb396e5053f53cac4aaed362972d0bbb7cd54a5d5651374d065d2d4dba8a6ac4baa9733354896758d7b4fcb6d2cc8923a595f54ecf81191b3cb4b5a8257e9a5ed5f9fdd6aad9))
(k 7 9 0x9aad52d19eb6841ad63ea3d44a8a5a26a9cc7eea9528e4e63e16e8ca6a7919272a566f4b02656f398f949545473a451d6e8ca6b4b9bac4546665365651e6e2dd519c8c1a1c85a6485aac2e50e50d366b67))))))))
(br 156
(br 154
(k 7 15 0x4aca596d95a7613a58b0cd71874f4ee6614b5b4754f34256d62a88639432d4ecedc70718e95c0c6191e32d8e4e8b32eca7b0d562ecc30af6caa20358e25558b34b5beadeab13328d9a334af5997619a51a1a7d2fd6f61a76561415569f2b2da51ad230eaab9d8dc62ac6194b731b26194b551c6c71867186393ac338c6baeee76f9dc7c56e4e49d2f6990718eb7c7e76186e31225aaac50a7656ef)
(br 170
(k 8 16 0x41d031c7171de5bc7c34d57230ed4f5a62843f92ab12d5de48d6f5916e4f85bd945bcf438d1f44a7a595cb7d23e91ed5420559c4a13aa448d11f9eaa29564838d4451aaed32344de3eb72569183c9c489525da48d4e4ad7614b71ade3e492a247d6fb552c247184f54ae39182acbc4a96a14e9bb8cab57987231423aaa628475254b555cadde4bc3bd572b40d362ac2651f52b8c295c69b98e55c8d6e2c4a12de9e85a588bb50a44e517b3f8e3488abab95727b179187f2455781a944897667ad5a7311c6156b7187512a2ef9595181d3ca8a0e5adde8b907c58e5be8ef9b8952961a3b40d955a5656ef41ea612a72df45591f531df3714ac79189baa6d981b5ca4b06ad8efa882beef1f2eeb1aaf5b544c1ab6a8b4c98a5e9b7185abbca594b4bce38f9df5163877b06ed56ea73b)
(br 90
(k 8 17 0x11d33495a6e2fa5fcc5374ae2e4760e40c9dc1ebe9b2c64e9365289d434c753c55c1d370ab83a6d865995914dbea753754c436a654d3abb2cc4c90d54d7dc88b3344bb2f4e653aae5654cc79d9314de47270cf95a92434ab2766230d319b8ab4aca3cde0649d1d83b4c83a3ec291f869274c89b98f273c88f59ce747c999a70d2763f9cf854490d59ce747e93512661769d2acbf187378b8bb1572b8f88eabb1f91adc9ba4e97a962bb5b52c9ba9298aae464c49d54d375952d958adaa2b7aacadaa35331e76ef)
(br 178
(br 82
(k 7 12 0x8bb8d3340c424d75f98e5d99b2311f4492ba498523f6d38d444de064b51d4ad3383898b8c2ce629d2ac98cde2ed32669592b839314ac4e9a569abf338ba6c9b89f266ab8392b73a3e38d2b5262f2713139e461c7311ae98cdcaca1298cf62e0f2e34dc99b1c5da763eb7)
(k 8 14 0x539461c53152556c911d49f5238895ade6268a64939a22ea36c7592890fa59a3e2476d6683ea8cb6afccd9391f5253d8485594e5bcf49eaeaa33349189b95a06bf98a748f96606d27d22891c5ae25b6d9384aeda93d24d127a716690719b494f466c7e3a1ed5b4ac4ce2e9b1a69fa5a26d3aab98ac4545324c44dd5338b346d5889b2b2a59467d509091278f9c4a10a39591250db4334bf93d24b9a6e91a3e81cc53ae514d3964e264b18e84ae4e69aa383053aace34cd5393d9c3954359c292b47d1d2472716f95b36da4ad1f4742cd0769b367a266565c72720693a6c2fe4695bbe62751764ad332daafc0c98891b6abf174d8b69132b1ae66a47370ff1f13749a88a9aad1f2a7170ab8fa2f3322f232ce9ba56a49478fb8e4e0bb7195648d7729cbb4ec7c4cd5671c5d6e49d1f2beb58d7a9cac4ec8dde95))
(br 82
(br 114
(k 6 7 0x751335126e2db1f24a249bb62b114e5d851b8c8f4dd632d26627699b1ce38f89b0f238a744cca371ac6635d)
(br 210
(k 7 11 0x13141c8ba0ea4a628f25683a7498a0e4f53113ba8c7c9ea129093b07c5aac48d4b4ce7aa48a8ced3317352ea25be2e3e49cb798b1c9585bc7d492468fcc63a51d314ae5a4c45cea25bc7eba47430cff5111748e62d30c38ba6c91a3eb79eb8c939ae47d078e86bb0ac4d246bd446b9224ae126cd649d9e90936498a765b372665a55d76aa2448aebb452e3f5124e69aba894892b4ccc34c53b0d)
(k 8 14 0x47d491c699cdc2dd512a9512b284924a8e671a544d34aca8ccd9b3d2a238e562c4d99b8d319b519ecb42de2e13bc5aac5b8b9d467699b1ca3aa25bb8e3e176ab13ba8b1d53146e383d74136699d551224f234d5148c34b388f38cc78fa6223e83db5da23c48edea9aac3ca9e98a12e3131afaa25bb1e7a2cf0711e4cd236392771c7d31ae8a8a4e5bc7d311b22ac91a66c70fe9396ee38fa635d1632d2a647c48a9d5652d0316f33638c31365bcc50971cf4ca23cc72ce50899b1c5bb8e3e5ce922c4d998d7463a5698cb454d1e4cc97e2d5355848f13317189b2128d2dd8f3d168b14ac8eabb310bb5598e26cd32ddc73dcc91f0a896f2318f3316ee38f93347e635d25698cb4618b798cf53b75)))
(br 114
(k 7 14 0x15111e8fa6e5ea24a89129928ea8a6e98a3eb1045d6e93936e325647eb6a5cdc3353199ab6ab54d62264b1071caedac2a26a249c99c7c9d96d61ab266cac81a3f314ed3441d4f4de8e41d23b79a12242f6daacac6b64ad37a8cb44cd5b44aa24e8c727699a74e38f88fa745eeb699ac6635d)
(br 74
(k 8 17 0x11f5242ee3ec8a9298d344daa25bcf4a5c752d093ccd4b40e9a8edf445d1f48db251a4299dbc939de49efa243234cede8f08f286b6a792d5365617a68c74c8d363ea48324d13c9231d4267ae30b1a4448c75093367aa4d4c93aa649d2fada962a3071224c94266c7e5624e5bc5d1f99c3499a7622e9b266b76191f33ebdb8c51ced234ce4e4ccd19899a9d1c6a9afa4266e2c5513aad92a953506ea5459a20648b52acb5c48ec6a7ab2c32e70926654646cd9e8de9548fa46b4dd4cd8e838d4638eaeb49e4cd13693b665b85)
(k 7 12 0x12b1518f8efa7abc324e22c512435422568faac55b8d5e38c63e05672568fac50e143074dc9c688d15889b245331d0af23a4caba91778872be4e156b10c73c922a12069922e81a7537311a21466118e792e6a0a969118e51e64638b5422848d64c248f8a32cd315052224f1f4c8d323e98c8d3a47cae9a36f54d62cd))))))))
(br 144
(br 158
(br 167
(k 7 12 0x1ae9b0c7af92257d3e6bccc57d714f9aea3aab371c699c1cef0d7556a2296e35bc7c498bf5c947555c606ba8e5bdeee6aaa4c45a7ebfa9c2c858b37796e38d2a4b4cd57477a165ba149b95671a570a28448ac450a143bcb7639723bd0b2dd56a505f24d5630dc695ba8ab38cb12e55f42cb5a96ef2deab23)
(br 157
(k 8 14 0x2f4b121248a84488d347976b912211a6d0be63a457223cbb3bd1748d9234c9b5090b22f734b45cc8d62234b12f4b91e4489728f23e5caee4b751925c94215ec93345ca870a32463ae4a1baa14859362c5de2168f16265117b9a47832ceea0bbc5aac50b8c77cdf0a9513754da62fd1a51d3626c5cb4e2e1765d51b518f8c318655c8d2b47dde5cccb17f8b2be62d8eab10ab92ea4aeae4997f5317f6185a9415e9f9babe858a3dce3f35)
(k 8 14 0x122bd1764891ab90da5e91aa117a2457253542122bd28e8fae4c9ba9d45c942324a3a3eb9286ea2569bae485a870a8509f174912344685f31d2275216855c88d2162ccab27da6752168550d5438ccb42d925e90b2dd42951a651d3f8588fae4b5aa6ab95a9452d47859a645d330c7a384dd7e670b2bea38b9ad8b95dc8daf772563252a2a72b2b72326e8f95b4de462a6ab95a945591e9ba55356b8c924442d924893e2ae56a54d59b6d0a7558d3a5893a9855d55de0bdbaa14479de73a943bd1ebc9ae59a545c94a1845292b7958d56462ce59aaaab2a62c6bf232beabccc7198e5cd1e071d)))
(br 143
(k 8 15 0x5a55338cd71c74f24ebd9df3b058b8ccba393b2e6a9c2cef2dd764cdaf5912b52895dd6836d17254d76599334ed565a5c628c5d972a129c4fe566b9735daacbaac6165045d4e59391b3bb68acad47293bbadb4639c785a89471732b28ee34cd6e21575192952d5df4d14b9db0e4ed163bcb7578af6150a4ed7f5c547ba85bf2a51eeb4132ca899254576b8a8e45cb9d06ea57cec5e6a33352863973475ad745c95654d776b8395ae66d4eda15753172b7dce9e53e6653dc61776f1865dd4ce30ab5bcbf63aa671da4a8cde773528eadaa62fccb9fa6e2deb954e5654ca9cadae141619ae4fd730b256ef25671adeb21ae5cd4ca9b8c5cadea9cac97d2e9f55)
(br 155
(k 8 14 0xd753d273bc28f1728f0769917af96e77d64538c6a95b2679c7410c396b47778e710a4a94b073beb31d0a52d50341da65b8e377883a6ca9a0683b4cb73bed20a79daf2a541cefa8cb419f2d4752a23a35d513c9271df5150522ed2064752dd2b654b6d1172f55f5456215eb95648397b91c744092e779365b8bd2e6a34f71877c8c619af036c91767d541625c942e3839de1ae2a2b0cee8eb11479da9cafb660735)
(br 149
(k 8 15 0x5d94e6687d2cd6a41cef58c742cd625096b2519a5a8d730d434d25eaf8b33a90e5096a58d546369a76aa256666b78a72eccf2a2ed29e9fc2c8eab2a7ccc4eea252e67611414fd33859578185896ac328d2377dbcbe494a8ab34d5545899e5dd2c92a9a2eccfaad0473925aca3b33be8ef5bcadc94a7d565eab2be2d6769987da685f96aa519ab129ab7409252d4a7aae5f5f55618681266ab83855c9dcf530c32bcf25547d4492213e7d59c3be3a61d559251c4a9f5672ccac8afa7d556215f2d53461d5542e30a52d6c22d6b22a28529444aa2b5968cf38d8131b61564b38fa891762a691acac64a24a912a23bcea35d12852a244ad69a4fd6d27f59186545c6a9d3ca7a8e539477195167c0ca78d739d7651d5b16b515395171963230a738cea29ce3a889158bbeaab9)
(br 167
(k 7 12 0xa5cd493d042e6a22e55338e6a38cb9a0d1c49c5ad46ba2ad7352e6aa6ccc5561699cfc9a95baf88b29497c2423ec22c6a64cd56d7296b09c622d56c311258ae6165ec555633557e0e584b954c2be66bb2ccc338e4f2528e9f8e3ad8e3a58a5b0c599c72f9d979585592a2accb496db45296b5d25e2ae829fd5646ef)
(k 8 15 0x2bb334fc35ea2bc93f4cd63350e32a671d064e1a6659c735a59355068e52e7e2bb275666767296a895924d567197224eaccce9a5d4b5ae8ab296b954ce31c66bddd6d9ad6ca6a9651d5935e829a94b9fd5440d079994d172a99ae5397f4151c55a9651ea6d30d753953839cf33192245625cb8e4e1715361693a5f474fe125849b28ecb1565caa65cec2a71625cb8c28ebebf0b9c08f255d1e5854b5b166698d34dc5c64869d5dae2bf5b4fc0c558c323cabb08932ccc3639c6ef9d897d2c5c616978e393d1c71aa651d8654dae33ce31c6da9d4aa91e895cd04c59c6b0aa626e2e35e06294b12d5df3b20e41e8e42ee2284b17289b41d036bcceb325))))))
(br 153
(br 168
(br 143
(k 8 14 0x4e8ab9517a64c74b9186255562ad6665b3452e1a2cd8e2bcb971a6e1ae911231d2e4a5d899c6695b4eeea4bce733d7614f2b14ebb5594f5992f52dc6166cd4bcb2d2ca22e495aace313597a96b333e6c619ae9da9e53d3bde8af1575767ab3a5e91ca96716a58dd70253c55c9c97b5c9ea6b3b528b332a67a9a93a9e9daac6554db1a76a7b2d9b8515665855dcece276c3276b324693a9e9daaccb669653969657535979f41664f596cd196c3b1953135bfa7ec79d86ba76ab19ac7a79532ea8694ac71354887329d6aab8ea4c5e45ced56a33abcd3d73ba8cfb28b9d8cbcae77129e5c6e6d7ae9752d4b9e169a334669ae3370a952c6bb995d792ba0ae69ba967b59)
(br 115
(k 6 10 0x13d0b995a6e2967aadd642ce56b8a8f4f0c32e6b2a7c1c2e463b88ea475332326e479b12b7852b6a7d656727)
(k 8 16 0x49d592ce5d5658ca92244cd9eb5ca4a7acb2e6be973146ab9a97d5a69a28cb0972cdb297d5cd5f1ae2a7854f56166d5ec62acb954eb32b2caa4935958b52749552c5a93f5c986cd868ab2e67b4f2329694b17233ec42aeae2aee6ad8cfb38d7396a7851566193e6b992729f64e31d6154e762945c54a3a5675a92aa9e144de5a2d6baa6e54e5149c199b65b197151c5cd942aecaae9639ec8c5d95661c9c2e57655cb69e14ac719ab92c695a8e72a749ed4eb3070c32ae4e5654f968b0ab6a7d2ca7cf49b85991ea52567b5991b8c96965254b0cacd89273d8e86bcf54956e764d4e523a9a8e9336ca7d1ca9aacbb127a95a5f85063d7565b8a8e8ea4c31ca6c5a469ecb69e38cabdcd6720f4f56c5c9c72b14a728abb2a9b371ae4a8d752cf6b303)))
(br 102
(br 133
(k 7 12 0x58458e5aa0ac30d147506c64d6762df2dacc64a0935506a655d5fa69412d34d9385caa72d2fab0d36b32b04e9734754e5aa68acaa72d57454e5aa6cad4e122b5254a56594d1565bd94a56bcc4c292627507ae92bc0ab25d4b296b5d989272eb31a6d3c5caa631f0a53d26614a5c68c758553ae8b913e6bb1c6bd4e5b3d)
(k 8 14 0x58458d642c6b22c6d32d13a3a90a5ad74ba92b3d25ea39ca5793a51e329b14e498ab2e5624ea9295a7b3513a53e565667a1635953e6f5f1572727a274b1aeabe32dcf230ab4696e15661a6c245a65ba4eb367848acc122b38ca6c5295e55b4c4d966b7498294954890d1d4afa4f65254a54facc3966e396b69b18657d2710a3add4952956616673235372b4e9371cb591cb652335d0d75666e4dcb954e574d0d7b294b3d58c5c96aba9e9361865353d67d8c5894b5969832ec2a9cec6589d61d3e6a56461cd461d364f072b28686bdd67a2c7752d4e5ae88e9922bc9d95aacc313a72acd6e264a5d353b13a27586ab18667a7655ace4e2bc9d2b65bc7d55a76c31634fcaf558e549b2c5793a72ace6b1f))
(br 108
(k 8 13 0x35e7aa51474beea4e93baf92b83a6c30e9a5358359d2f20eb2aba8ea9b59b1965494a514ba6a821375ad36b3812b2136b5a6a836916a92d755e0c98f9cf2529658947acd353b2729629576294d7bd9311866bd662e2ac9898656daf7b22f5f918518b1aca5f632bc4fa764eb72c2868b15649db2c2ea96d4d62d79293f51cacb5e6213ab11754a95d58cc4ac93158d369e4c56712b590ab61a62a325aa6ac6570b14f29f2b858d74ad3d819732eab3a5f695063f35)
(br 90
(br 180
(k 6 12 0x42c92c65351378cd645663240d1f26cb757d3c85883c95366990347e6b3b09aa32c3488c2ab28ba449b2957645ce74f8b0aa79104fa0e9d6197a7329e56a3c9c5d5272deb29a9ce137254ae071d)
(br 174
(k 7 12 0xb94344fcb4af2debe98ee5131b1a9e42d2547eb3990fa466621771fac9592068bcc53652432e624ed5f9287463a1a554d54a21b4727d5e7913f54dd2518a5146b926c7491f588745c937194d57656459a8cb14fa8f812628ca3e47d594c53b04da333163a1aa99e6964351947e5e49d35133191774b57dd247ca714e8fdbc8fa637d54d6291)
(k 8 15 0x29ebb4ac4a9a531474a392753e5698a3aaf1952a91798a3a9b23a9aa94a684dd366247e3a42ca6a6a932329adbd85a78c2d344ec96b3991864d97249469a4eafb4b4d7492b56c4ed764fdbc9de14932568fd654609d93a6ac326d2a564beaa74d23f3558e044e91e262b9a974d4d48fc758631c98c5c98c2d074d8638ab2547463cd54a7905d294bd5f493d9449dce8fd6485937319294f4c61a262a094b254b1bec9d5f34c53e630ba68e78e8be93b8ca831f29e9dc2e6a91122b0a621e575666b251d2753cb1a9e52cb16957593d242564f410f2489274671a2bc9b1d258a474b31b2891585655663a49cb742c143318ba6c939365babc5993669abe85a469a162bca82911619de94a7e666ae514fb289f1247915e5cc5eb24dd076982e6b31739ebe565235b8cb1869da6ca52e61653d1d4ee6b2d)))
(br 78
(br 150
(k 6 12 0x324d32dd352326996e146a74ae169aae42ea7928d0a929034a907698accae1653e6ac30c3b292a818bb34d35838a7176619732b85a6c42cf218cc34c53b518d342d624ee6aa5)
(k 8 13 0x64cc451b0c98a6cb9262605722e5274c5221927928cb14d9d49393d28d8630d310d651c9d365c828cb14890b64cc41f54658c9cca13685cc41f54658c9ceb6515eb189b2ecaf2e2a6b0eb21870b34e7624473e6c4f9927d2c6a3d664e40d0b98c9492a7a8f9d24ec8d1c49d93bd291b492773d1c68f89d976b326c3a27cbb38cc4f249c8f8d342e4a9eced315189dc953d17648cc51f58a9423eb1a7a4e49d1f9dcd4599625783ec2d174d94a26cafa78950f25892b2712a58d3c146915a632ae8319e4a32c64a4ad37a6d65861f56156434e92a0d744a8d348ab34d147359d84a9631740d1f1628b89b81a3f5d23e3ac94aca068fd3662e5))
(br 150
(k 8 13 0x1812bc85b5c9b0fa125122257a26ea9d65695896950c949e835ccab9264a1518af9947558d948c9365ba169514258cd44a93238d6226c6bc5d23af8a52bf235b8951ae9b30c4f45654f3163a1aa5858c32966a7906bc1d035e932649720e34dc0d23af8a129430eb26bc1d2369959079255c7235b851ae4accac17a5ba8d72a717255ea6ac8b99792ad785a142b2895e8af29651a6d424c4a996f595892b4dd4ae5)
(k 8 12 0xa32bca72baa4a9a89234a6a545653148848cc5598e85596691262acde450531489d42bd2289ae95952e9abd0fa5a479aca620aa3ea62615a55e167274d52249c6b16e599e4a34da84226921d66249c93b4b4912a51cc6ca5663a1d54b4bca39aa942de9a9aaba4ad2347e3a23f5d2a73524e54e1669a6b49489492be9dcd54a2f4c334d5f42c38d3792a3bbb24e69a175326eb7ac8a9d649b246d32dc5762e73d7e62b1)))))))
(br 147
(br 157
(br 169
(k 7 13 0x12d5750745cae9cb790c32eef2d914e52576ed1c64ac5dd25df511c62ecd7778b55345ac95498bd6cb3ab617ec92ece535e4a0ed5897aa326c2fac6ab142bb146bf0a3b38fa26d42b5959512d6930b14628dc64745fcac4ab24e535d8638c59d638e9926bb0ca096b2b55858b0cab5984a96274e14b4a82bf5645fd2d771f)
(k 8 17 0x2a32b46451c951f2462b1a62ecd342d46919665f217494bc8ca3e979854295d9289d5294d5748fd456ab9166545478c90b3b69230cab156a32ce3e2ec85a8cb348f16c711e276f22763e6150a6152a11f4ed75414b51d23f255295b5247d22f672851f7289d3966a544e51af478abac52f566f259c9411f09544e5bc94259d24a88e5ae947acc7cdb9497789b2ae2e59d6c509672bd395d564478fab3c1c5a62e2ece583d6c72aa3191b2aeaa272c7c59acf2bda8ada8256ed25a69b2d282a6b64cd94963592a3d748fa564294d4ad4457522536f64bd8eabb9716e32a2297510cd5296a72d26ba1b2c2a54e52b6b5a69075242d4fa5fdcd5f9a8bcb64978d9559af0b2326bd1cb98b5b4d6e4b6115b618d91b3511b35b7799d2845ed56ef48dc62ac2d6ce35f0a9ab0e3f37))
(br 145
(k 8 14 0x66d24669b359175a3d4451ea209ba454a4ad45db6d06cb8eb251d3fa8c74254a5a3871db471d66621cb4b28ea9d6551ad86c9c7595469f2d1da77a165053771886a9451b2452d2a5197e66aaca0a629fa1ca597e66a672a56c8c9df412a3374ff0615b2ee8f31465498b9311cb49546bf6519a53d0746485cc4769c6a3a16ea274d299b49544a7a92ef41cadb4abacc54a27cd751caf962c92b23bd4666a148ca627510d38e9253e62a5b284e932e341cadcc5ca42c3bd074f923632b6a7a0ebb394ada9e77d1d6b5d)
(br 105
(k 8 13 0x28f5b087a3cac54576bbad6978bda3d2c5d93a589474387b21e5e21cb155d4c56ca5aa751558b5ab65aea32b256b3d2d9f0714b336ca4b455b34968c336a76d21ca4ec950d13b490cd4d69aa48e9a3caeae2f42165a5453a4fd415353566cac3a951336574727d46334274cdcd94467163591627d10e86aca44afd2227cbb2b2a6aa32b2562fc1f4bf439232bbea7444a0e2c495df5314354e47aac33656a39224aea2b91caa395f2dcb12f49914eab95d4d6b0b296a9853549b2cad9e504b1d35537189d2e4b1b8ca0a4a2d662a4d4e8f17)
(br 113
(k 8 14 0x192b1d2d2b56d7713a6255e84963ae8a3254bf56e5a526a22caadcb495d44b1d758753162aca9656d7e3232d2975d2975161d1c545561329b25aa8aaea625aa8aae964b551adcbc5a68e33d7717747b1872abac7b3cac86360d7e5659e28c835b87d2fd5d61d1e9612abf045a569653576c3256256962f54d5dadc14589215b2596a2aba9c7c5dd5f2beaba59352eec357eb630ea70712d54572255865e86c87d2feba9d2caa0aa72d545925052f0d998a5f63488bd4951f728bd30c61ace950a1619735913a48ac45365a6caa2a30f245946364a34e922bf958bf0bfd3a6497a96bd17b31e96b4d342457f5fa3c2c5f8b353541526be2fcb2d3549ab8366cb41b39674bc955254d17558898deeb347b192d1625f8d9acd1d49ad9695cd4117e4a9634d526a717)
(br 133
(br 81
(k 7 11 0x23ea741c4da0e9127ea0a7ca5a7eb19638faec9a95d495355f853d9ca8aa75b96b245f94d2f55fadd1c96ab2a3a9a51d35a892d0fa5fdf53a17a619f55909930d3abfb087499a2d4bdd7a0c3365ac28fb8725b5f176122994094d2653abfa985969a9ab34b513f868fa4fd35b3965294b5989432d5c85313e3a87d489acb1aa65f2ce5352d9f8372dc87b188136531a9a0c9f986a9afd572b)
(br 97
(k 7 13 0x2ea52ec652d699fad451d6b5117ea3aa2a5cb44c8b74f94acd19e4c44193e7d2fd0e61c5da0d4b2fe9a142875349986a74a595152e6a4c54b526b252e9a29f3127ea48b598d64b6872a1cbf92931aed049fa565d6634d0a1338952c4fac297f35beaac5f67e4ea12969572fab5a8ae466a96c7141c289d394cd3e925536b2274959fd7f61)
(br 169
(k 7 11 0x1854b559306a684ecaebebf12d589765b98e18e9d5fa2c1faee4b53f5054b3a8b72c50e2ec96a94ed2c6be2c4b7a68b12d45aa0c734ca6ca58c7ac8bb2f4b54a8a53453f1925c96a631925aa0d9a35d2b2ed7e1f55924a98cb562ab)
(k 8 14 0xb12e4b521ab091f4e8b55caec5c98e8b095225ae4ac5ad3d364c495262b12632f5386b1be3eab2c25c93a25eb398c64cfc526f65dcad562ed61274ab2e5364b4b95f561458b52ec9d1595dd842d53645ae447c40cacb2a6a5296b3166931978cd364bd4392b4c51f4aaaec629452a74b95847294b3189ec7872dec53a3f6352ece54549958852d53eab2d216eae435228b0abb48ab275b2296ab2e5222e49d2ad6a9bb9a0c545622f52a26a98d3d512bf495d8952c5162ceadd25511926b9cb4f4d86f08e37a2c2c6be37a6c539363592b4c51f5885ea9d0e2d4c92f50d16b3147d2aabb18ab22c9b1164d8871368fa5557632c22569e2d692a8dcd0673))))
(br 89
(k 7 12 0x52d4756c5ad44a38bfa589129495acb646caec6c8e548ac452e9aa0866d359e1b25dd2d49ad89533cbb584254bf6c976b091a9d163532e68f1728ea59354353a12a4296b7d558cd5c8b129a4c97ab739c58aaea71f)
(br 93
(k 7 12 0x22f0d3a4a10b976a3e566a24344a90f5952ce9418e9156b139d8c57c5457e6cb9ce647cef39d077312a45d3a2b296a2e951368f8b55b62f4b8692d425515c98556517b0b0c6798630d4777835d5667dac5cd1e3ea329a28556534bd2b2a59625faae3e1b3850ee4dcb4559b35911f39906bf7395b0835fd1e2f53)
(k 8 13 0x13a67c3476a8e7d17331284a9962ef19a14a4c942832456a5cd412a2a6c34438b12869a4ca06a616a72d353529b531065fc353a2a2b55cc7cab94d274b958537c194d4d541b58ed2c4d9a9c1c5c8a3a0c9b6794d585536cc5c6454661883738c38b90719a4aa0ca3ad84ac35313bd17131739df5b6c95945c3faae51cb4d90e653ad5da2c46194ecf135b5aa6ef0d933e1ae7a893516b7d2e44d5465f586546e64c535b1dac4aae6297835aec62fb6322d4b618891f5813443ecfc9fe3c41dad46cf0732fd8636506e71414249da89356c9654354f669512bc9d5ad4e3eab))))))))
(br 159
(br 145
(k 8 16 0x14f9edd466d74e50acd763ea3ad4366068cd7ca492b19a61b2ec62c29eb34c319ab9ac866ad557a7c2c3349d19a85256ea729755756a245573644e9564dc9d518d72acbbbd955ab8aaaac99639556cc7ca7ab2e73893d5544c9626497a2f4871bc935d99636485254baa946cd55571f14f5d94665b9d1a5646c843ddcb93356aabd3e17510ee3354e4ed2b5f996545ae9bb4c5d92b5c495a6445a56a30b5a7ae25eaec5fa966693a295b22bd6aab8f869a2c9eaacbb8b959171ac8b9b1caca72fc57555ab96b4f85adc4acab28e3e8593ba38529596b94f57a76ab175aaab26ba8db231c55ad46ba8e5a4f4d756461d3d3bae8d314e5b98eab35c9ba7b591a655cec618d92d4c755d3ea2ef)
(br 133
(br 152
(k 8 12 0x9ed94bd9222fd4663d546389a94a9116e53a8c53b1d3b5d2aa674990a79599677f0c2e6ea52ec546146a72fccb63cb4bd8589d49531abdd9449962a54d5463037b085b294b8d488bf29c52b2d8ecd09dac8bb277479a98d2c6aa132509629b10e55b12554aaa514b439465fae65a2eab2963354b59a1368c9a2a7d8c274c748dc448d548f8b15fa9ebbaead426d462d45ad94becd53a51c9728d034784d9b57119627ece87136972dd5624c65936a330d8e2cb91566a6d9)
(k 8 17 0x18eb7aa7552a76505dad6c6176b5a7ade1cb4d5953d097b1a9f0d5bd3a52c8f2858e5544bd8c2d50e832ecb2b2556c32aaa593b17ec3a0aa29ea9457682a894f39547a68c951e7acd17e21475b294a28d53a88832ec5da44a7d456a2d59ab90b954cc3a78b955569b18cb189575575b0b1ab96b4f1064ca9ec32c33b3025aae6333529a1475ad645ad3ca0aa2cd86861bb4545870d0aca9f0d6199b4d4f53a29e555695456a6c8b0d35cac32a239551b297d5869a9eb34aa9559ec25562749ec24b2b345669aaa94fa88b2aa34d66ad5732b18631d9a5656319a5cc640c977996c32e6c70db385cc36aa5bcb9464a38b9b1c36b62b2c32ce508c386a74aa8abb0d092aecdc58c386aac2954629555ab9635aae656146b919b5314a5c98666b1e7b2d27a2949b9d8c72fccb2cf0d21b5b4ac63cf59a4eccd425732f))
(br 149
(k 8 13 0x51c3651a365375f0b9a389d2e4ab67b4c59555c68a733c9d6c54633ed24f555ab961157556cd4455861aec559775f4d861d1da60b55897653aac5aae455c249ed653ba8c1c5192a728c3274b92ae53aad6a5a557364b4aae5ac644253b55dcc61a766797355a8ea229f0d2e4b194673aacbb5bc7c2756e27687698a3424b556c96cf55116241946d91476b2c669cec9ecbd56147092d5511131f13b55972bb2c4ac959a3ad69da7586ef)
(k 8 13 0x14754d1709bb0d6a7299330d53a8c7c65ab612acd5767aa386ca344bdb29baf8a74f455e9ecf1ae274ab988bf30c9d2c6aaaae7a9bb666a135555565caa73d4652fa8c0ca893629d37558b1659314f6d658d59ad8d8a44b55a41db639bc5c8ec1cefa589eaa2a3c0c4c68e9ec5c545df2fa9b4c1a6a735d1e53d5616b6f5c935b0aa654461ae4a8b1c9ad855383858b0c5dcbdde2ec67a6cd38b85abbc389df511b2a797e2b769556a73515331e6a31d53a8b2c5cd562e78b639514d6de54535a9aee3f3b))))
(br 150
(br 145
(k 8 16 0x14f2074717266cf45c887a58d9196a5b1e9ee32da19ac91729f30ee25d45a96335d4a2e56359af90717f3113a5ccad324bcbf5e85cd644c97b474bd57a0861b8c8497266986bfa58ab6340f2a5264a16b9726185cb5d9ac71726199aa39ec2c589324e84f9af3d13b4713d529624ee34fe173475a9075196f43553262aca76e3abb4c2bc57aacb36c8851e49d1868e9af8d364fe30c8b2de619673b14a599874b2ad8e2ccab14f473650b5a92b56c539b34115e5c9874b172619af3d51bbc5bd57b692badaaa51d4b868c71fc6396aefa7847966224ab2e5536ba946ca542ace352973559ed44439325e91654cb938eb638d761866b95f571dea33644ead6562ccbf3bc6195ee3a5871cc471a1b5b1866bc942d68f2ba0aa21b263aaee3a7871b1a7f13a55b645c956a331e7ab7)
(br 133
(br 165
(k 7 11 0x172a30c3bab1cd955d2f1624c5735f14a5c96d4f49dac76766c1c9884f96b31528bd2ee1217a9f324bb5c84cdbc649076755d86ef186334c3868c91370d1463faaee35c84da7cc9396df5b0cd3a906a0abeaa9314253b6493142576bf)
(br 151
(k 6 11 0x639564ea9453a6cb91726bd054719a2adae54573192c69aa822e347669730d0a535ccd6395728ce31aec75584ec946ba14a5555733d)
(br 163
(k 8 12 0x2c8bdc8dcc17f3b2766ccc54a4d845e455d61b8c5f94d61892b0c2d5362654b3117f09336de9d1325289358dae21c992f58630cb715fb1ad59b0d146274a12d6b229d9a28d7e142e31c661e2caaa06abdcc71dacb39c6c5d8e7ac71325e841a65362f458a3c25e7a5fb1dae2dcbb2f6122629ea645b96b7166d4c5889d564bb93643c249ab35465656aab96f40c324755189736e7c9eab25899b572f877acea32fc35ca1c3aaf3d3358e5954d564adb1a3358e3356b811466698b54e7b09546c6b9)
(k 8 13 0x2e49edb461972a6a7b59135b7bbc4c42feb2b92ceac97ed717e5a8b55cb36822e4ab0ff8d2b29899aa39e8cd16ab9a6d7c54ec654d6b2ceaa9af89545599e8d733559a6d5cb398b63972146a52e5c617f6f1ae5bd3f677796340ca315967d9351a0669e2c31c63a8cd95293628d72e32b36f0aab1ca39e99a18f5535eea5a49729cc939503066a8d963956b87b3d4ebe0c93952b529722c50930cb9d3b8c518be498c92c50930dc663849425515ce2c8c8e395dbc59ca135e5659cd79ed4eaf3b))))
(br 119
(k 8 13 0x2c6aba6f5b52c6384fabd7a5c8acb8d3d275862aea5aacb95dcecac93755eb6136bb176d3a9a96274d913ee30af294b9ab9b25aaee7717156a994f151a7a149d5c8639b2a52e452b251d27c53ea6bb9d93b56c55ab65dd4d4b69cbca99a6518a9a8ca99fcb555851895ce9f41fca352cc41fca3529574a8855cd54a5ab251a85c629417a972d52a35d5351aadb2294a328435ebe2fe2e9daac5084dadce635d5629503531515aae57610f4710e4fcec5bae42f4d3438bb5bd4c54c5ad652a5f9634ed534c5559eaad4e30cb94ec519252d7167d095ab8fe6c9462ed6b313a461a853b2b)
(br 139
(k 8 15 0x2c65cb8c1875b53547b48bbab98e2ed6b3b07f2d569a3859d1eae38e9b2b18630d3b5c8b166d2c669ae3b45d96335d672b0bf849595cb8cff5f183589324e92b1da71d4d4b14a6b98684e34fe33ced13aa9d1ed2594ed13a5cd1d6a13b3d4ec5c95686d2c59d4c9da1227572e3abb4c4c9253949da626b9d5624e94b54c559863b53d59cace3076b4ea6a5899294b1276564bdc78d3f8ed0b39d986e32debbb4897b8ca5c6471d7d8e4ecb12ed6a9b1629e8d94f5563656955d66275763b5474f49b9665fd2d53699572af315649bd8c619565d937531865cd6dc6b7)
(k 8 14 0x9ea2c9f59c5cd6c4f6b73718e6597617a5893aaf2e5c62d414abb639c671a893732cbb09757d37b1b8d3609d51aaee39acec31d962ceaac74b94dca88c79acedc659da74b146b189d32cbb2ac7fa8853d44618c351db5361565cac49d29cbb9a8285729b93acf176a895f9eaac4f6d6a3b0da72b27a57d4fb789753dc627a2171a7f28c76ad5722de71b1a7f28cb54e96b52c9d2d251b8c1ff1a5196ab916a26aa35a5c61fc4f986a30beb7ad5732ba395f26c4a9625f94f23ede3b55155da4a38e3afaa24da6aa309fb7ad44d955a8a6ac754e7639c4da4c9f03fb36d235d46142c69fc6694b691ce4f926a32b652ad68eb11265594b4f89fa389f146abaf8aba9b8c4fabea8bb427d8d3f865d1cd727d8e35c9f51cf66e15e5c9daa3866da4a331ea3372aa31ca34fcf65f03)))))
(br 132
(br 168
(k 8 17 0xb954c8d0a5aaa6e0e77cecbe955aba9e54dc632d7f58d55a58cb9b979334bf5cd4b534baa82526975d17352d7664ac73d2f25c9af5074e27a64aad8e9bd56771f156a48c0dd49541cefb0895396da2c34752cbaa9666d26ca176b9176ab36247ede2a7976b4bbc2a14226b232e5daace3ba8ab54ce3c2a54858225577352e3e59a967a254852de3e8bf5bfb21224c902bf52e921870b47d123bc77b8ec228ca4afd4b17f3d559070ed5fbbe6ea504a94a7155a6e234ab4dec2c931aab94753c9ed5e1626ea316f3d52dde5be3eb9aacac55d7e669651c65cd568e2cd55a595d0ab38d2a294b934d7f55a09554ac63c7c72aea396ba13264972bf52eaa8d34e760b93b4e3364325c66ce0d7f559bc8c5e5498f8d37788ea54e5b68b7d042ccd758f0a850bb33499325564ea54b3a3e59a967a5bd534f469bbebb2f)
(br 165
(k 8 12 0x23e38e573d5349ec7447d2b9ea9a47d4d5663a7511f4ae7aa6a3a256b1cf54d4772a95195696624dc5bc7cbaa932b9e93d8ea944c6ba4c69ae517271a9e2ed475f90742d3633cbb42da6142b3cad231475fc2ebe27b0b257235b8a6a769ec2c5dc7d2f1432b77c948e9631c6b73be3e48e8251d571f49e9df1f2829ea4aa122e69936b30d32de8292d9e576511f859a6778910a32454aabbb4558529330b47b666254c77b8c6199e8baa6ab146b29da34d12b99591f33c5a74aed16ed99b93147c6266f171175c956a9cae7b55)
(br 171
(k 8 12 0x4ad2314995a6e91b8c9d95320c1ecab5fb8ca3302c395bbc4aedaaf9ca1c75f9292b5b4918bf95d7eaa8d08b1b271aae4627aa4a8f1f0a55567aa4c5c4f5c638d4661bbe56b727a439664ac995f9235b83c90ea576855cad2f15595c5c95c1d9e2e4bf3bd0748d4ed3064e144bace93564be927552e6a3c967a055aa789c2ab33d0c3acd2656554aacae760b931e92acc94a4d7431f0aac92e274c7b3cf65f0b)
(br 174
(k 7 13 0x15315546db4b741ca98a7dcd5585a4b3d29e4d9a62ecbf17ebd41c5fc0ebe42dde2ed6950471aa7552ceacbbe3e91cec2ab17336a6554b748e9e5554f26c48b4c5fa82ef19a5fa475f9dcc424a52cf5475258e5253d53d562eca53953a59d4f8195b51d492bf4f918bb39450616699df612b76f9d93d4c6a72f)
(k 8 13 0x45d410b9aaa833b4acafa824966e9d94123f3bba92bb3a8c59523a08919da624dd3b277755191db3a548e93ba6b3445d4a68a46b9abe614e54946894a5192b559b8872a6a30ed294d1a4d554d9d8a545d2359683591615664b2f2062073b9895f51d379286bec585565034dc4ec1cb785cd7d376b8ab2e6aaef9595f34c5c8a54e95b53d5955c2c5c95695a7669bbe5e564acdcd555b4acae69b991566aaef1c695ade3f3d17d38d53b2b1a4ea8e56d5340d2b9b85257e34a9dacc94518a55fa3a2fd793b693550cb53d2585959779a74d9d94da08acc74ac98d5e49da4c965f69)))))
(br 168
(k 8 14 0x16530683aceab93d1027f3659a2e5ae52d672ceab961a6a7acd35eda1d2bad34539b22ace3b4abf3514aa0abf3d1ca6cd567655c35ef66caaf352caed1cab4aae52db355a78b916276d94559c74d12a2ccd752cf6b32b09759d9e738e32e68e52ccda4859aaaab9e8b9257479a8aaa969ea44a799e53b349eaaad99dc74a59559b955a085753aed2bab1366762bea7dd4d2b2a42cb16693a6ca946ca546cd567b23156336c2244d93b6da2acabae49db949db66aa2af4f9a94f4ece9a48769b255ce53669f554d66e0c72cd4b3b156af2aa9aae44d94ad91729d137b38d959b367b2f)
(br 174
(k 7 10 0x15726cd31c6b7d7c4f9b33d0b294ab10b34fa8e9d3667b232a68c936b38b8ac6aac2d19a7923466af311365c93d6684dcc5494f5c6277251a64dcc53db3866c2d5f2aaa3a6e9f2f28e56d319d96338cb1aaaa3d3e5f35)
(k 8 14 0xc932c9daf50b29e97a76cf137b2a6aa6d1c4d54da392b67849af67f25ea3b1c31eea32a9152e367acd19a6b92b8593b29c8ea62b10d6aaa62ab25eb6abeb34d93d5551a4ed3713155aaa59cbe6ad928e365474d92f4eced36547af891a5f4f51e168c90b56c9bb64ada6f479aad4a7a622f6762fcbd187475889146449cd59e8589ab3d4742c2c68e85b94679da85da56a4d54d1462971a635633d27a4be6acf42d9a42c26297a57753c895db55fb19314bd2b4e95f42d169b13baaa34c0aea4bef24751e1fc9b59969aacd5b34b23213b9acc54a5bd1d30d9e11ec3859611876f54e8e26b5b42cb28a78ea9b471ae4aece264d1a6895dbc9345d6203242e6442e143993ea5c6cf59a4ac95d949ad6ced0b995d1c5665623e9f0b5a89bb34d72570b2aa8d0fe3891e59aaa58c8b6bcd5b357))))))))))),
    (br 86
(br 78
(k 8 13 0x2ace39ea4ec328ecf28e91b1ccc8afa89c4619ae811264e5495d48f95ebccf57e1a4af21d8e4e54909693dd48f891c7ef33d61c146c6da9694b49d515c4f21a4812062d24e579027528247d1397a477dba8525033cdf4caafb75d2ad4247031cc713a88dabd1f40efa1ae3120482a4692204579ae44f323124682123bedc6732514e799ee2450e49d5e42d1343c9392f1f21eb76b881b5c81abd8e1cca98ab54c639ec0c338e336ede27b035fc9d865253b12e9d9265455f1347cb392f0f12e1e575b19e687c6d9f35)
(br 90
(k 7 13 0x208f39518e4bd475059f7d17530d237909e31c9b2be0612457de64e1b6cf0cf248cfcce34821b689b0d0275236c4947be81e85a4a964811e463934679d72a38cca8eacfaa8c718646d5e3ab3e6b5124a9a8c321d0329)
(k 8 17 0xbf0f24e60abc87f02dcd6eaaaada3128696a043489a7390318867c0d02791026d0ce5f86720867409991244d10b34904813ce34368e3793a854dc65394b25edb050fe5394a47d1b19e791b4eb750cf3ad5481b6244ca9c7ede5fcd6a2104811026d0de30e46409e49c979b797f052de36e5a5f8bf82d5484a720c4a1a5a81248e329cf2a512381a765bcbf8fcd67a2fd3d5f49da0aa52ba1e8da3cc9446e768fcd652c704a82af21866797e4b4bf30c96a6acf209e4678cf3397e1eebf30ccf20924248e3793a87bc6ce323671b0cb71577183bc0d2d53b1caa92a9ab3ea233c8f07bc4d2349d7e67b8c5faaa8294a9a88f99d2d2099938b1e7a16e61949bea7b0524687a3638a9412ebf8dc944ae1e8dcd652af)))
(br 90
(br 148
(k 7 12 0x4f0a52787a5949c5281d4da14348ea136f71372f28d0a13fa54d64e25136528cf19f4b5749e31ccf42935939e4938856999e5d24e8f8a7acc8f24ebf1269b87873c251f0fe4ec3c8fc2d3e2fc9b9594443d7e51927438b352887a4d3b39d3621c7390a9b10a6518643934f234c87134ba43c8726d2a610654392b27c8323cf22e873b0d2a81)
(br 78
(k 8 14 0x44ec6cf34c69a7c328c734cee8ca9f0f4ad392e244d3e194639a67753d1987a5775062250774895e6198e699e4a5a4e818c32bc872885109327a7293a0640cfe13c3bc9d391353bc0c5a5908b43c9e9c92d47e4e1e6066548830cca931227721c114c321cca7930afca6a6a33cef19f273dcb22952740c621650217f4b19f2717e69a94699cc49a3ec3206248ca26a1eea12830cc26510e4d3ca0c40d0f9a90f1893943ca22e29f087858bf89a07471a681c3eea1a64d186578c42694461984f28f)
(br 168
(k 7 14 0x23c9acdcab296428c2b1913a393ec71ce4d94b184974895ebf25691a36d51366a8d5236d349ccc2fdce2fdef1f1066aa6a47cd59c91b44eaa30e97c4c89c7d19a38b32969c8af4bafe56e323646e1221eaac6c87a8f194891f4649557859a6e43cec5fc7caf89b3c9592b21f73498cf31e76244b727cc712243b3e3e12243afd2b26e5b0b)
(br 48
(k 8 16 0x51d3338c59c7d0b2267317e8ca1c38cbf2ea447ba669b085c4cdb61922438679a67738d1959885a3ec321c1ee3d1d4ee27a457e34d3317ef721e48c2d364113625b752eb71488bf0f28f2169ba38859dcd88f734f02a4a5a9339c8587a72651068790e42d3634c679a775175224d10d41a7287a5426d069c8f747e1e2fd7517522226c329467a448323e528b30746548afc3ca3c7ba6cebb50911a661cae3686a3234e6643c8711e5fa32916784890ecf31c8d8e740d225290ebf8f8a518e5591e489365290e490b24aa049698e67c36178d11f5f936207354184dbdc4890e4dc2d3318f1f8788710e8f21e89a3ebf26e8e21c21d7e4dd1c4388dbdd334dc3c4a1cc9b21c73a4443d1e4d2e91b51c4dc3d2b79)
(k 8 13 0xf733c7199f991064dc245f9e413eab3921ea389baa9372aab30823d1743a0955708c523107723d9e3dc8f6a8e3226f747d7e910d54fa1eaa9063551e811462bcc30ee0ea448323d9e10481639990f4291647ba3e43586664794e54a4d9040931b2170d20a457f8d18e354cf31d6630c61b3cc74183cc0d395f8c715e0e8832093c63a145f9865058f031883bb3cd527247d2e38e06bf0cf5993940d7e16647b3cba1d08f6791f23f035f995222aa87b3cd531c6194a8323d03b518e128ba31db12c9b119e5d3223d0e86797423d9e40c1d26d7e6548de430d66418af2266db0c6233d2226c579363108f67a474231cd330c6d99e69a4495a1c71a1642d8e3dda69b0db618d34d90e48a0c4885d28a3f1a44caf2169b0898ba9b189441dd4f4659e5d45d69a46f24d)))))
(br 78
(br 91
(k 7 11 0x9c9e457cf46504510cd449e3e1cd3949c14848f29cc944f505495668504a0866a2bc93c7c6ba4e0a216251ae9cc164a35c791866bc1471c950a1e4690e693a7247916592566ba154a310bf19c6bd24ee0cea7428bf33cc30eed78f90f2cc8f44d09135495053b96647b5d26534850caa54965a6112b8fa5a4988790fa4a3e49526d73b88547d2d538a5414fa81)
(br 95
(br 56
(k 7 11 0x24ab32950935ca592349672164b34b830d2d3925eae9314549672272594b84ddc75793abc4f893b0c3aabca59e8d754571536160eb354959f0328e91857923759a94b25cbea8f276a86b9873532848c0d2725e0a4e4819af6f1ad4a4e64b1f1223094b25d276a88f95185dbc6b216d352945052a53290b47e4b2d)
(br 48
(k 7 11 0x122931272d47c92c0c3ba06ab12681a8c968755289347e6a4b46190f1f1d424c8f3aa96ea24d1f14b031ab2d9e881a8ca78296443877a9487a486b9862b34c9294a55d5c7ba1695a1f494986b887a6dd4799ee779a6a54965a1eea5414a79ee91cd43cc963e4ad0f14a30d4f4f0a36b90e474e443c8e0665)
(k 8 13 0x544b32b18689c3c9f23ed711349a3e11f6ab5ca515d2c43d5e96a3e18641d1c9f35c67d6b35ede4fcaf02294f32728a49d4a44e0a92ce429c9aa472761941147356b89acf49ac7d5e34d4b03092328fa2940e995052c9494b51f25aa49268f93e96514a5415259c83c8db3bd24a29aa52a4b2d0fa294b2af28e52a6b1f9389aa4a75049829f438d1f82a4a650348ca16cf54a2943e9260a5981a4449a3e26a92a4d1fa58a3a6b1f28a9aa0a92abe4e2471f514579270520b259c8baa7a651469e9c61bd2324e3f0510e578312c90548cd41293932c960651)))
(k 8 16 0x1031943c9dd4f4f51911ba2a4b0912624e8a47c879d66a92a4440e7a8cc4c9aa0a21ea723d4a40e261dd034b5aed30a587891a96722069327b0b6b847e266989e519b6771136ba0c9f23e9ece5561848120638e8e8791f494619ca950953b1c4f849a4745495353c93526a4f9ae7a21e931233548e0a47c9ac0c49a471912e4fcae264b5b610347c3c87a3e4191ed712642bbd4a4b5032466da1c48896939032571f30c1448e7642e5a48d198193b4ae3f3d538d72073d11f5284fc7e6a91c144f63e81c4d5646447e7a2165648e32a751b0c97a1e273234ac51a7b0f14e4f56647c9c799c6466071f6188521e4fc9c49c0c8294aa2a4b39166479442967238e4e47e06716389ab8d1f085a2a4a9aacc38922771b648a9d9eaf)))
(br 82
(br 99
(k 7 11 0x85e054b21485a3f0311e5790b6257e40d4e750ae2fcea8586d9a72918659c2c42d6647c7d266347525f5108569ca48592f9d9373d53c3c89a524bd2743d03538969a4458fe3c92e9340c9e8ee4da161644c4994f0b40e3ed723e328e2c6aa248c92bdc7ba9d1f3a8e3246a747e7b39)
(k 8 14 0x21e81cf4e325af71ae81c2c7790b2529ea4e1e1271f42d4638c81c7c8fd4471a3f3d127208e32957b0c81893bdce320693c7cea07a128f35d49e5223e81dbc7124e81a467a4f52947c49a16f74b8f738c4b95e4887c85d4c40c32a4e167b9c6610a49e4974995f2920642e5b3d698af2a32d39c818e740cc22cceae31c649879a4e5a81c2c2cd2235479246a21fc630e3388c63fdbc8d8dc2c966319acc31f15e73a06354ab8f8d3188ab96cf446d0f21f494995e2467b984798fca546bf0791fcc242d866b92e292850c23490b2d6995eb7))
(k 8 14 0x8293b9ec3cab276246a742e5a14e3ec3cef498a71f481226679de9348e3ea312d30a7a3f93e3dc9f4b884a26619ae424c34ad29a4a4c1f89ea44de9189149c7c0ea9135cc20ea104ca9135c9ba8a7b2d51afc899364b51f51acc42d26216935547ba3e831237b9238fce55610acf3dc5f8fa9351887a72a34143aa521cea30913d85b5c8da169b075a8a7a815392d47d3ec70730df3918e851865f99e311c467a44a39c68f9476191f638931c74767e8448de4ea49c9731cc3082b889f1b475c088dd35350ca123d0fa3aa6aa6a8a1d48dae8278e781574620f4a24925e2ce8aa6a165210f3e8ea27d743de56970eb392cc9f89387a3ec32528f9eec710e979eecfa88415b118aa2106727519e1d4622892448e7248ea2246b3188a2851866791a42a467aaf))))),
    (br 176
(br 158
(br 92
(br 84
(k 4 6 0x3946ba14718da559cec50856b9eed5)
(k 8 14 0x12349c93a46c3113af9e6a6ccc81aca6ba2617cc793c5c2947a72b1b2512361a66ae86d2762e1552535455a14a51e9475371aaa8c4277378b861c3d1328b179598f18663daca59389d2149d9ceb2ea42e8f64627cc331e6f48c9da4c7b8ba1ea964a1b48523442b54a50851b47ac6e6433b127640d179391748e8a45c89a2ea28f7aba675f37885a072548c7bc5c49c4d1e494d72467bc9c99aae81c4cfe2474525653c9c69933abc4e7e45c5d26622f4e7314d938a74ce5694a2f7b3dc819ce1e992aac8e1e6105d3dc9dc4e660fe8795ed322ed795852c5d4314b890f741ce36294b652cb4d93885314b2b1a1ea965234d1342c59bdce792c24b5a1243d13619b126b6f354a6d0e4e35434caf5393a7ba92295272b14e4ecde2e294c54d65244c49c2c1e993174a4859928d2266e5298ba9489cd64b69))
(br 82
(br 139
(k 7 14 0x9bb4c99a7e855bcbb0c2aea4b3914b699392ee524e6576d13373aae34e9234ab5a8f2b2bf331cf23dc8bb2bcd92662ee4695b9d57ca8bb5acb729673cac52da659cdc839ee73c8ecb451ee698699ee812ae5639e6e5cd956d56594c243daae698f72ee563dcbb91857b666e55d6599c4c3f98e7295e5d8bb799ee4ad2373c9c5d4e53dc6b92ad38791e246d33dc69ecc69254d74f8d734d5f3b)
(k 8 13 0x1570b4ec40a6653881355861765b967094ccc38982ccc342b4c970aba1aee172b1ee799862ecc3d88f743c61c4d07b78c76a887ced47a1c9caea1e2175d9da4e4ed2741c9da4f0f5390b1ae4ac3d861a6b783fb4cdb49c3c2cda65d98eb2bdcafa6f0784ca487a26938af9d90b41ed643c5d98f2720e87ced4e2da53b1c87aec33abc9db4d862770742e672313763d5f858f789879c1469a47071770b1af1320a25cbb858ab838d789e6c9aa4623c9f2be77b133849de673c1491a67071476ba0e7b8c75dc4ede4150b18e55c1c63c4d2725))
(br 162
(br 178
(k 7 11 0xb30b38b8872bd4e5fd0f51c73b253961c9c43c2dcbb87c2e1243d4e32cd339e2e43d172ac32e1f8339cb361cac49937b58cb27ec33dcd35ba763069dc3d3f57e1733117898a7438a74cd5e415172ace72cd8723)
(br 196
(k 6 10 0x59b2ce721ed30af187778b91729c57c24c196673b0e7638c8d3568f2b07bace2e35caf5391713a539c6d561c9c4ee122eca92d273e945ded442648213272a46c94898793655e364cb39c87acd8723)
(k 8 14 0x10b92a475f18627caf84a6613f9b24cc992cec739924e5094f94e39d5227d665b8f74dc8f31d5f17133af927a38cb40e46d518e7393b5ad47958a730e4e40e470524e919239c913aa91364a342062e06a62c5e4a45c54c94953485d9665bc5c2ece36196f132a95f2d71710357c8cbacedaa45c1ced9354958bea45ba8f39226c94688b9872b0b78b94e61c9c61c8e0bb931e39d9239d0342ed611639d4eaf1553255e61dac554c9578b339d877791873dfc6b9936f125848f249db254a7cc7859b0e4634db6424a964c3cb58a9366466d992af9d873c5d3713f6dd7f6b89f87c9c2dc216b97664c943655e12cb361c8ebf95)))
(br 182
(k 8 13 0x42cf334c69c2459c4d3b18629ca6aa6c3878c9a5d032ee165a489a775710f6bd2cb29ab398bcac57d6b2176521671d3612324b3216c71564faec79ade2e45c6d9c70921caf53857d94d5255051aa4aa0a40f9e2f117b292a6aa0a631174a9ae81a5c4e8c23c92a6a8a78291762d3587272867b92b574a71ae18a814ab0e1e30c55e129749cbb1aa62d76163144e58a6a92ad749e2f2922e45ca7938a71a657c5e7624e4b2cc8bb9d8723)
(br 132
(k 8 14 0x31ce716ed30ab30c93d0ad63dd9252462d95575b9652aeb2c2c21f9960cd3b2d353b89ccc5bd436d8b3618e72b685d973230cc739c54adea1b6ce30e76498e27caf6198a4fc186b9b2bb1cec920a2052ac332a38ecac53d8afe5589296c8d96ae1530b41cdb38c9dbdd4f270d29d58a204ab38c409c65dba91a52d636360a2aebf95f531926d96f5f5acb7cef2a276a3a2f052168bb145b992e5d68d6b94cc953c6c149fa9755317121b69d204e32ac618c45d8811a56e649fc6d9532ac878fe57a75ae71e0c30eadc3c7f27d021468138cab3a8c34eacecb2b12654a8e9d8d713adb34e264edee3ddce23c49d4e7b98f5f18e9ba7e172513a3c8811e88dd4957c69370b7659b70f49caec2e0a2569dc1d0b928d2d7d3716f0f13e5bc2d1762895cfd272576f16f24d6b3ab53bd0db2ccea6290a4ece6cb29)
(k 8 12 0x15724b995d55d0e791a4a42d256bd8c99a2e92881a4c625ccc7ae631d897340d57308f738cf230cb715792a2e998e48d6cc4cc1a5669883a2ec335cc22bcf24953345c4f8e48d6ccec6298e5b85b984793670630c8593c39cc8d938cc50debb24a61a2eb7959352deaf27117bb85da6caf22c57a9c5bc9f6bc5e4e45c91d8cb788f43cc72bdaa4ae2f27618bb2ba95a2f6915e569e4aeaa676274bb1575b8af648955dccc639768b08b2bd765ec82d95394eb0e260c34e92e2557663c9c8ba4b1318a6194e44d6e4b89b1eed70f73a8aa4ac4d7629d8e610c24594e92889adcc72269da4e8d6a836c9c36ced8a35c5b9772744d2aa9036b153a30c89add5e49cc322ca7639e72a69))))))
(br 146
(br 162
(k 8 14 0x12316f24d8a48d376c9133b16e19d6f629136c8af44d7c16ed929e8e364f791a168710e1ce26292b739def1714e5d95f9988bb1579225ee44cf76cee43091252d136caf20c3a5b64895e70a2beb739c364e677d2cdb44c422f2f72bf0baa8db217132164ad7662d2d938910a6cb42ba8add7d2322f3b1e4369045b950519b7475d9231133b998e51aec985a34654f235d67438cb7ba26684c215e691066b9e58abc8834ac85aed123dc871e5b906284e85895e47b9474388589b643c86242a2442216db1de6bc4d9244c44dee3cee672a5)
(br 92
(k 7 12 0x49c83a52a38d330cc785879ca47998663c2e96871ce256d758d274ee0e81a16a30d21ca520babb308bb429994245ed4f2a90b8d0853b050f3a39354ee1630cd399c4c529ce28f2753d6e4ed8e1669f0fa4ea4ca56b8f345d3b2aca7adca7a4da6f7)
(br 82
(k 8 12 0x1092531b42c94a167d129849ae4de76931de61a7631e4e24db619661b64b51ae93b1cf34b11b41e965391751c63d2cdb628d752cdb9494b36e16872369fa4e42c629275718b9928e9ca9d8e31d2e5e5474a55e42495b5ca3c9c59a2e49ced770526e9c8bba3a7e4155f2be9e25cbb938d30bbaba7eab18e5da2f5b9d862966639770b10649c1daef708f205ae4e5a64e48698f4756d764ee1634cabb1ccb13b63976d77b835ccf9b5bc7d24e6713)
(br 202
(k 8 15 0xc31566ba0636eae93ced332af351af371861ef4f22e85d8dae4acd3206adb0caf1ee83a168bb5e7642cade0c578f71e4a36b90e27ea352d872b665579393f4ed792765dd6c9dc2c13f3babbdc8598334e7733899544f9de1cf53998e72aaa9985abaac3dd5f5b9d8cb664619972b32757246a79f8ef59d4b18e65b5a4f9cef7197059bc248997632dee1ef3b6283d1b419c7a75081368d4826645dc24ad002cca1255332849b45b9764b984a9d6885b0c4e95ec53c8c31ee94abc971639da96bb829a49b89f9d885b6d13186a31e66635cc32b73b4cca5ace82cfdb215ecb2dc6bb1dee22e5b98ed71b245ed23cb0e527d)
(br 62
(k 7 9 0x276af156c31ee2c74b85a2ed7192639872735a3aaca55e16998ab27cb77bc4c828af9d87bb4c69aaec789a4e2bcab34c36eaec713a94addae2749cb6493cccadd1c559af2961e0489885d5c51a9d8e4cc95a726bca50b658d929c6d99663c2d922ada709)
(br 192
(br 52
(k 7 9 0xa924caf44c44d56739135bb5c898355b93b44d6ad311330913468a5ca6d2cb1de9b8afa78af34c9d6b85d4146beb5291b7659d8b5a2ea3df56593b1425e0a24e2644d052a8bb25c7a4a56a5fd274153ac3)
(k 8 16 0xc336d6b1ce61d1c7b9cf231ca189122ccc29310b147d6e24d2abb293a92351c3bca6fa4e53b51eca2149d829446b8c71a875288d736965ba86d82a047ba4e73a6e18e73a1f0e26f474a5ae1bc8f2bcc339eb65d0bb6b98e69a34186c518b654150a314da4a4e52b430eca8296526a52852d461b150218a65ad66f2d68148c65cd46bb6c43b9c416c653e160f4b543b0c899ae1bcef61a4cea21d4f16e6190eaf08361ca621cc3ada066b9bcba1d499a178d1af29469048295e4393b6b905618cb212c51467ba26d7146c31966293551dae1dea328f276193f06105a3e0f32276cb15e49d0ec50af948ab5d98a49ca344c875bb5c62a52415754eb0e56272a3df535051c8d864f926750756193e4997489a35a644c82abc7395e27cb789a4e8710e27dee89b5ca597d8992782b0eae55))
(k 8 15 0x73d1d233623dd0b54b0b5f061e0d5fa38f791a168713f91aac85ab61779b24e8f05185af95651d0e27cef0c3a397f186476f113558c3a3a466728e91a4cea42c6b8c6325753ae0cadcec539ee85a1cba51c6d9ae69ccd0b46842d56adcecb79274782e8439cf791899aae7660d0520a439fc9bb5e8e35c6bcde17ad28e28f2b246a79f857f1ed932ce72c7739b8e71057ba16ab1b6695852e91a82d6e778928e9f8e7a58e7438bb7b841408abef5a5105912885a8da5115a8130a408a22dd6828926db126a321628cce28ade3dca349d7424db67be94ea20487176930d26badc6bb9c6ba7cba1965dbdce7256ef828d734d1b291de24685d3c55dcf539992721d05a392b51e9239c6924e839ceab56e763dd991de6bcac7bafe51a4ea736f579f94b25693bbce710e4e966f70b35dc4e7365)))))))
(br 156
(br 148
(k 7 13 0x26f0f41482acb071870d0b52be762d48726e4e4dd0745dae48ca7a4f0d1670f45d87810ada9ea1a6f05c2895c14828bac534ab5be83ab16ba35ca5bbd173dc439467bc1c51d0ecb09109658e363883adcc76b92b4344166ab2e04a5ef5867d053e569bc3d0d6d8d57bdb445c7bc266e0d56bc3c7bc251795887a4edb27693bde1a2bb0518e5b976f7163b7a8649b6e0ea5)
(br 145
(k 7 13 0x57d3f414ef0ab274e38490922eaf2968a38cd956d872b061d7d172aecabe861c154ba2865a1cc915e61a7676b1967414f793c1c3defa1eeaf2968a40e4f370a36389d5b9661868716b371869d71917574275a6c36c8ab574366df1713a25a6ac32d57713)
(k 8 14 0x13b594177658494b534dc54d3bb28d99aa7462a66d5186a98b5a9ef79dc34a78b730dc653cc36c93b14b535d8618eb472ac7b8f735f06ab89d2cda73b99c4cae8f79da0a1e7134168e14752a135d2138528f45d095d29ca294abb3dc778a783ed46496eb58bba794e51c89ccd866056a9d14e61a8a44d4ad99a9094d5330a59aabef71aa84a1b47be8e736cef4dc2ed865ac4d071767ba8e9d85dd0d1382c26cb27082d16562d7139b8a52dd7d35abed2cbbc4e6644c82c9ca594565cde8e5ad3b1b2629aa4ee0ca2a7689ccc5dc9dee13a59c4c3dd5630cb74e9ab2b1de5f57389c9c2ce8a18e5996ed989cdecb17)))
(br 148
(br 130
(k 7 11 0x24ea70f26cb0c9f965a5a8e5b421a196d9bc249aa8e58d4b9595752dde29ccdb0ab6c266e29ec326f6d256a5a6f653a92733649df4a5a6f6525649e6f6dd489d2155b8127ea5a8e30c63bbe9e17265c2457d3caba7ea79b8a728f4f83e343d923426da2beae3dd3f2bd4e2ec752ae1d4c22bcd73687d3550b810af529e41d54a3eb660e48ddf5d)
(br 165
(k 6 10 0x18e5dc9d3b13b53f063d9a6c324e9da924251730e9eef1ae79ac74303169ed72b61655d4d5961e53e2f370b534ba92b6fa3dcd72faefb28d730cb943484a1a8ddf69e1af7d536c72b)
(br 179
(k 8 14 0x4fc79a57232938727ea4c3c87a2f3712b4de1e4ae361e4a983cd4db94955e4f7d24ec2afb0d1eea4a6e30e564ad3785a3630cb5838c3286a9e161a49c6b95a7bccc36cad99d4d3b50c87cdeca4aca1d8d472b6fb81039db74f4ed3f9593f83a6e59595be96349e9a2949da9ea3e144ce9e9fe561b8d1865a8b52b58dbe8b94269a30d2786da47ba925253b26ac296af716aa31566ba1e0e1e5858690f2770b45e6f5d)
(k 8 15 0x3549ba870935c86933287277796395b0c2e51e57cec95a6e86a168d84dc9d3b35c6a98a4a8a1d3d274ed0a36b0c579363143ca55876d208d531c2748b85a1ed7086ad64e9b25686a36af0953090f42d1bb490b3cb0cd20c793a6c87a36af25631e1683b5cb48f286a8628caf25e56c33e885a7eb1b0c87b5c50d7622d3f46d6a5795b2726e9587986a0e8dced4a51d3b0b7315df4f1762ee66a3c3442ec743165839657789fb14956bcae12db12b9fa8e2baa59b85adb565a1985177651aa5dabc31d4a6aae69e2e46a883aed4a690ad51d8e29576295739d16a95176ab9d8bb938b32e52b4246a93752c3c5dc1daef7))))
(br 134
(k 8 17 0x294dcdd56513b30e2f3314a6e6ea51daa1764298b095b4a5b2c9c2082a57c99cec3e904792a8d94a89dcac4bacf27147230811f5b22ccc2449544488910821d2aaa8512748db230a5410a4a8a47d6cee49193b1b3839589593e24ba19664c4ca321c850cb6ca551a3dc7912b4cda9d09849592bd08421859289529092e6a5cac61c9c28d8657ccc51a97230b6859661865bcad0e2bd1330c721e4414082128a14208f224699aecc218e5da14422ed92a5b2d1449c622a5120a55db0c93ad4c260444d27187027524e226bb30a96ca30c30f027510e61a55b20c34a8c35a9a46196a30d1349cea7d0c35192a30d0e1864f0e41ce652b34e26554ecd4a292a55a6a45c8b9174ec4e661452eecea5b0caf44e564d56752c645865d9929d29642ece2daa2b0c9b6db1444e1e266db44ebe4ad47a5d964f4d)
(br 154
(br 145
(k 6 11 0x6d92a82d3d450c9ad9ef3b1865cd0c9d905a7a86ef13b4d8d934cb5528f7579733714fabac6172a753c6db0e8b2b1760f3719ef5d3e8bb5ac5d9b35d458bb1ed2b34d8618ef72ed6b13)
(br 147
(k 7 11 0x30cd982d3c9f0db42d3ab29b30f0af61c6ca39b28dbbc36e163661f3715fa789d61864973331b24eb0c7229e27a2ca7a8ea6ccc5d93a6cb0c7b976b5c188b28ea6ccc5dd3cb51b2c33d8a6cccb29b34f2d45bcd51f53a6cb0e57131867189528e66325ee19d855bc5aaa57707)
(k 8 12 0x61bbc3bcd73debe32c4ee069a3dd579909d6d8c30b74495b476b8bb30ccb838c32d5de324b732def831865c9ae30c61b78f7366ba41cef13b0f5d8a527d2ed31866f4a52e47222cb530ca6ccf0630cf6176c369899e0cc3b18c30612ad4a5c8f71a4ab40f6a176da956a544d74c194e69dae7660c4b97657972a7306558b350ebf33183416f2294af44d74a1a26c3a2c6c44e665ec7561830d2a6d9ef0f29e9994e4d9721b70f61c2c51e6659e9e5a8b553d87134e90b44c57a2661e048da274508187a1630e26a56c899a8b1328b0b10b2a5a93e95f4ef0244d4aa2c3ecb2b)))
(br 162
(k 8 12 0x77d94c4a9a3651359e2f370f24a9ee176a336e3629b992964bade4ed76d329ab2e0e27332ce59cf722f0bb588722ec1e268e4dc85c3c9ba1ea5234629124e9b3950efc19b7899d90b13b3b277730e55ba8f4bb2cac9b8b72e489aecaa28cf736c7bef50a3652a3251a1e43654b750d952a572a3157936595234bc98aa5c490720e324bb89a1483a565bd4b2ee26a5b2c8c5e5652758ea38cb6c872a1eb921ecb3247b8c3b2cee3610bb5a8ebb1768909728e167186d21577651476b972618c35d8bb51c61c2d929d14f29c7bc5d6e1fc9f2bd7645d86d9958d743c4e9b61e4a361cad471665bbdc0c8c2bb0e75b98e5d83ccad86d9939795945e489719eeaf0cb859eea310b64a7441d8e4ad86d90e330ccb95aee4705)
(k 6 10 0x2cb073bc6dccc8795aa3cdc999679bc5cb6afaa6887a8eef41ecb272ded28add6aea60d47016b170a72a0ba1b685d9869d6344fe168bb16fa276db27f0524e9fbdca995349cb98bd2ecb2b))))))))
(br 192
(br 156
(br 130
(k 7 10 0xa3afb1718ebe8c75f53b251ee719131d742c69256c92545d8b55191899478b89be164f4d1373273a45c9bc8ca7aab136c91313361c8ca7c5d494e89d59d2b53e53452463de2e56c71a521a4c94ecad37c289da66ab31c3bb5651d2c3b98b5bd37bf8bb93d5d4756e4b65)
(br 74
(k 8 13 0x17d1ae4ce27550e3c39ee72d1496a138d21aa290dd0b1251c47c5c5d266fa49daa22f4516493a2e55176699854a47c61c5d2729e8b933aa86986c4e9ac528a499451f53e30d325f491d154a294cb46b649b9c64d6d22bc91426aa36c30f426ccd4c586862d554dcc861245aa7518753e0e53cc387a2e424a7a570f45eda52c83a12dba6861cac35e57171ef07a2ca491917cea9218686c4e9a226c335cd39a8a2b0cd734c2668be7549a2df535288c3394ea44daa9d)
(br 214
(k 7 13 0x10ebfa6eadc1c55a6f2b0b193b0745e760b5949c74b55e138522ec891386b3b6914f0d589a974730a7195aa794f3b8f93b958a3c253b30c8998638e77b5226849869d91826f0f6d946b5356536d1ae84a76c697d6c90d45d3b49276848d74269615b619af296d9652d29ba76274d)
(br 46
(k 8 14 0x30d091a6435e6425c681869b5cc342696872122532b4de1e8187323cc1aae53b1c9b95729d8eb524aa934e0edb21226d2718f0916e63d3c9d90793a12532122ce4e3dc3862abc9b42527192638a962e1cd22cc9bc3c3154a57c3507a2863ced090d39de2565ad9aef727661a8a11e5396b871aea2c94619af338396b1af332d495b0e1e22c71cb4af818af23ca59ee36cf752f0e531a6649875b252d784a8cada3e7b9c64ee662c643966c723e4a3156918b4dc88d0e1d5b26b455a54d8694d4ec6b84db14d99bc5c38e8ea6c9c9dcac71c8edb13)
(br 200
(k 6 10 0x1fc9daa6ab234d52776d0a592a5a354a5b6ca4afa26a78e344ad29490d5a53b3531a629b2a4adb7d21e2c6c335e96434ada670f6d8c1b8d3356e274d)
(br 18
(k 8 12 0xa51970921e8198ec31e64b98e878e3818d74244b98e87a06c3a5a1c3be4e9984cbbd2b48e1248d6518a5dd6d4712e5357663ca60e81894aeca931c4de5291a2c5dcb61edb1555f48d10b6584927425362db3b49c8ba0e86d154a4250f6bbdc43c879390f6b8851b4639d499234a6b26121cf0d4250343c4acad8f92b87e0c77a1edb23e87d2d86a312b84986a78f78b8db4ed179997d5bcb2965abb1cb4a742751b459293b45d5309d9aa2f695146953b4d86969147928d9c4a35351475cd6fa2ad37dce96b23f3b2cabe9aa8b8c738cd593d1c5a8fa0d58a16f1f49d2b4ed3431cd53a8d544b1a4ec8edb13)
(k 8 13 0x1930930c31e3e29e5241d0d6c909719472dcc92958a14b3b252a7a4ad71c70918a71b0e968716a3266681a1e4ee1a5f471d948d8492338c31e3e3fc1c739e70d40ca2b3ab6a1b0fc185ba4664c2481a1ec3a5a8c4ad378794f25325838a6ca4e320ec720e91aae1231496a56e32d2a6ca45b9df3386b6c9d9ae5393b99a9e2acc7276a72774f15733839270a5a7a673b869234cc86a954f2cb3b177278b862d557d2aa8d0ea6290b6584bdca9a2e54d17d08c5b682d436d2685695151a514c698b6d6a8639ab4733a86d4cc69b323be89dc24c34cc4996f1728e9da2f6d18f25b296b53d3347ce3156618da56b666a266b6d9499ada86b169b13)))))))
(br 148
(br 130
(k 8 13 0x2d653b5c5cb3b4f276a7ac6c30f7b1957ce861d8f4b25266a59ae46d3352e9e5fc7b1ae61caec78529f7d0278c30fb18d753eaf6d0539935aedb3b4d63e35c53e15334d46bd1e0e3cc9f51cd714f8529e939af7928e35ea642e9f6d9b8af30c578af79a8eb198524d773b20ed7a494f2969db5c8395f2bcf6c1b336392d7430f0e3fab6a986b9871fcd757d3e6e21c3beb7232aea7963adb6d6b9d9331af371861af93c2cae97650d7bc8d71af79a789d5e6ce2ee9253dde1770f42c6b9879d2d6618c3a7db65745)
(br 74
(k 7 13 0x13716a62cac7527687a2ea522ed543449f3b7d16a3a94a6a86993752e14a194b95356d32d18641e4f3503a94a4cb0e6a3df0a1862a94b356cd248492724ec335e9658caf35c8da0f2728686c25b74d0af30e56524f724f6783835e57673de2e2cf070d730d6d676d254cae1f45)
(br 109
(k 8 14 0xa992ba1877cae97652c63be564ae96a3da55d10b4d1091770f46e9eaf286a3883e1d5bb189d29234d1baead39d2365260f8756e9ec31659584ecad3785a0e5246294b2b18b3787b5c84a3629b334d61a2cf35838bb18aef1aa6b9865dc1e921127193a53b1c54ac64eb166e434b19af0746e8727306539a69a90746e4a2a70721f2b25669e1431cc53492bc39563cd2badc3483a3725b2853e6e95c3d1bb688dc9443ac7071e6b1c3434e1f37ae91b2da69a570f25653c1e933b25635d2b8382764ad74ae162dc850d3adacf0752461cae1f45)
(br 81
(k 7 10 0x50d4d1aa51d8b272664aec62b64ec313383b5c6b91e57a1f3b5149386ae1c6ae74ab9d9ae4ae8af716361933525439390f6b9871cf5b2acd79d90720f2b43e8b671de719ae3bd0f118f335cf66996530d4535e574b)
(k 8 16 0x54cb2d0d472ca1265b9e6d33557232cd557d3cb6a9216a5b1973718f0b2779234c65977c9298abb1cd517252936d3c393742d491ab695b73a54d4955ced270c72e66e9596584a3e2acd332cbb8393b87b5c4957f5d907a3a1e16e5990f5c936d321e4d95ecb958a793f2b18e659770709995c3daf45286a386aae465abe9e14369ad469956c7156cb9da4e51c5b9972b2570fa28c732c95acdae2fb434ed47286a38d5b6cb448e764ae87651ae938d749ecb350d79d8c34ecd7a3d7435d9d5f66a61e4b4928e878d343e5745b3a1c699962ecd358d8613d571ee4e18e6918eab9d92ba2895d9461c7f5cd3cd9b0e55ced2721e2e657451769ba1287b5dee3bce328e879ae19661d3ce311e0c6b996365867b28e5690943daf571090c7a793b176bb4c34d6584a8a34d864250f6bcad0f4b)))))
(br 180
(br 146
(k 7 12 0x3cc27d4f7b94689a64a7a575f28653e6f6506ca1e961a7457b94351627170c5364ba3dca344c628bac8a071e52ca344ed618e5cbdd1328d2660d5b6d8f7184d9256c552895a956b1729328cc2d2c49ad71318adbb2cec51a2641da124f7929765276164ed271a7137b8e724cb732cc309330c61a04822e9547ba95b335)
(k 8 12 0x1c6659678da2f3718ac2c9c57eda306c5becac1b337216214c5b2cae9a5fc9f1b26294ac943c64cdc1b31730d4fa9aca42e9b2ba2c342bd3b5393720f3b44ed61ef13ae94344d8635c719eeb3cec71ae656861dccad3dc4e3e44c991aea2a9c3a91352eca44db242d134eb0cb5958d961c525865ac344eacb85047d86539f46aad53ab2e448fa0e187af3d97338cad41f0641d4f7993cd46a8c9354993088fb0cea42d1f4e88d8639d64ee31c65dd1caf95f308d713f273ac2c5da8e1ae3fd7c8f85a75b62b4b516ac6af24d22e8496a4d6f2294b5b2984a1a6ea39179d91f6b8c9938cae3486d969e7526a6aa75ee3128fd1d3529ed6b2b8d22eca9279ade4c4b2a45daa2168fb0cb59aa76cf2d))
(br 164
(br 146
(k 8 12 0x3cd0514627dee5152b6da0b5f17759d0e49dee82c5c21e9659d835182ea04937b92b34d5b4cdb62c69d3144cf168dadfa182905175c7a0446a0a9320b6b29682a94adb6f12256610c38d18e8905a40a1ad929e95b175b3b20a29ec51b6c38d88d41461df53a14f7b92b82b149d5c95711b6da9cd363d1ca5967999ae1b7579385cc9ef224e49d43618b46194a815f4a7c35b249c5b98ed7156408d2c32e53b35)
(br 150
(k 7 10 0x59d5f938d723f4f4275a21293b6e9b792d638d33a9a6a4252724e84a8c95c19095e416a1aa2985b649cd77be843568e626a636e9b8d189ba8ba9d45a28a10ec393e0c93aac8fd7e6a24f751a66ba5493a16dba688fb0cd749daa9d)
(k 8 15 0xef20f172a6306a3a6c7c7783bd8a2b5867b196618c33de0ca7a9e3e8bcec6298e8596638cad658cb60d4b2fb678d8cb1af4b59e2f372daa6afb270cb408b96293a5ad3b0ba51e0b6dd093b57c9da8f75105afa8f6dd6885294e5684afe3461a7455e8e42ed616f697068bdd4abc16a652ebec5becac45e6e45e660d78b94f85b643de2e85a7657452666189929d3330e8a16f6cc3c6c93b0b9589929c7bccc5c93a43eeac1ace28daec3186276673b18e4cd3abcace3649d4a9ef4f8f9871ef3330ea7855c1d0b99a7461b6457dc53d8b530d2257f0657d4f7993cd47bade858c5354719eeb3a975531eb5dd63e54c6dd344ed457b92b172c6a7c7e665351747e6e5ad4528ac3186a7c7e6a21f450c55291ba53546db4a6aaeb8915f64df4274c56dd342ed3a6ccd64f0d)))
(br 188
(br 150
(k 6 11 0x15f45c6be84a5a869bdb48f861a4f23a1a6e2be8bc2527a38f7a7d94c194a6a88bdaf2a53d434decb451ae12a7bc7e9e9396753e8b35127c189bc9e963bd8352d2a2869bc9db74d)
(k 8 13 0x9b5cd4f1b3071c6664aa9eca78395b5554f77ccc31ce543cc98d96b19365938a7274a7b662e16d5ad577299da3b1ccb29ec991cdc69855b4e0e2dc71b0c5bb6dde28f7341dae57cab7b8a1d7469d2d4f30c3be9e3266f45918719ef5d2646d957331659ba86266cf45286c38d8775cce32e6719ecb9a44b3a26c32c628d053deba99b5c8987b29e0a35dee4cd2b4f8f8aed154752ca995383d9c2e5993db0648863d7e9a2568f1f0e3b2aa6a58e3a6cdc838db3df321eec93644ab5cc33d8c727cb918663c1f06324c32e5223bd3753d3e4f3504495b5fa19274dcc72e68e186ad4ccaf9af37aa84495b431075c92763d1d37b287b9df4b51ca3947b1b0ca5b5c5c98663a8f279a891ddd6b167dc91a52d1e8b25))
(k 8 13 0x2ce7bcdd4330655d0e82d1ca19679bd7c699ee49a8e1de83aaf1e56db73b03be0b2ba58aae1c692aaab1cec5d6e764ec2edcf23a198f59cd32ae69e5d070d75c8db30d3b2ba3d943150b2acb1c3461cab56d4e69b1c62ae67646d0d1128d2946be844498bad089afd96862bf0b48d4759d4b1af059bd74878dba58c194f1f49e7612ad90db42d949d99a6f4d1323dd926d8b3ced77e489348cdbc88614a8db72495c68dae451247ce342c71d1ca38bb8dc494f13b3b2bf4351ca1a8e18f47b3a1c658cb35dee51d0b38d0f4b0bb38d339d92b53c77d0ea6a3b6c6190d3093a2a49d928ab434e342877a868fd4d6aa3b294b1b53a9849d12352d472d4eba128e30e9630636ebf435ad96da1b6852544aa966dd569b2d))))))
(br 200
(br 148
(br 182
(k 8 16 0x2a60a7bc7d0d1532b2de416c7432d6a796a5af4b3b15b9d8efa78d758e872d2566cca536e8650c2970a629ab2fa7830e1f2b2174f14b1f9dda454d8606db1cd9b7a4e4ba669ebc8d92a60a0d74ba4e792f2a7da61649c9fb5e2e36d6b1278597654e1e43ce3b1b1430cda176553a95b0517662a0a289322ecb72a4ba9584cf4be96a52a86296b656d4f2b785628c52d4a5d294f434a7c5dab390419eb0a0fa5cb5f4a29ec524eb5356d249cc335e734d)
(br 92
(k 6 10 0x95a14b520a5d1eea5a9431485296cb3d0bad2a5ac6a9a5367aa926a4ec71a5687a58b3c1d1f50d2b5185a94a6acb54d978a57b88573445eca9ade452c267b69)
(br 62
(k 7 11 0x286a5c2b2b2d0a56189dcac6dd3c85a6d972521e4ad0b6ba4f355e44ed436385a9d5961b3a512b6a96a0c49d2d4eb69ca93b4d54b2769fa972b3bd0dd485ad2c5ab6c65bdd4b650a5c28d76346da96ca09782e1452d95b34914f49d864adae47c93e94b1a4ea7da72b4d)
(br 82
(k 8 12 0x264b54970abe8c2afa9927ac6c95b349034ec7099ede4b1a4e7b9259e887b1c61abc4eea635e7ad331b2512e57b4b950c393ad4f23dd4b20e0ba9987cf5b20934b6769f8efa1b6cc38fe55bdc879a595d2c225761b75b8789fe959995cf613652c652cc3a789732abb2d6769384ad5e61d3d272ca96d8e2e0d53169f3d26b2b47e1e16b278686d8f4429546d97436cef2e8aa31c7a569e4718e35fd8d5d8f7b193d8793d4944395ce327f0d9595a5931a568bb34c61a5caa429c61369)
(k 8 13 0x4d95e45c85a2f9b6b94f8793b53e5630d3b296bb306abc9ec76916332a952972537a5cf4ac59e8829b4369129d20a4ad0e852d427cabb589f9193d5bc31cbb6bd0c6b9772d6d96f16b4b25c6da0abb499d4126c334cea1358a21ed34289f43d2b5aa64439362969b21f0e52c9ee64a1e947529725415ae16a5db6eb65db284f9576b27ab786bd9686177652d65adb0e65969656d4b53d7635d2e931a65a98a16842c972a34c2cceb2531485256b5b2a6412e5de364a4958dd294329eadcf45b96b4bc28b72b6db10e4996ea352eca5d0d392a36d309)))))
(br 156
(br 182
(k 7 11 0x31ce36143ab949d18a4ec349e8b1c8d8a4eb54c69b2629ca31ce3434ba395994354a274f7206e322f3d6aee4d29cacc92f6a8e5435b24bd234eeb46c8729471f9789d91df497a96276264bd4b44f2e4ed4b44f562276b53c89b8f06186a7c7d27ad8c738cd52667b4d)
(br 82
(k 7 15 0x4b49e98b85434d51c61c7892c7a1325120ea38aac3cb1c31d7753246e39e8e51c67d18ea99c6596c8ab0b2c71ef5338c39556639c7ad18e4f513a99c7a10e3898e344cd76a4ccf7246e3156639c7ad11335cc8c4b1491cf5aa13b2ab149298ba16261b5d1c64be3e1c4979e58a4bdb2364c5a4df49292d495b2684d2b0b2f9e98a44dad22f3d49535da9aa3161b69)
(k 8 14 0xc36ad357d12a829aa0d1054d55671a1a6ad741dd273a93ab5153437429aafa2748fcec92d8ca993a71d3e93bd1233f9564a87bd4cc738e0a35c952e8894f51a2a67523505e295b38cb598ea79c71f2b68fb153dc4985a48d723e89314c790ec68876291f2353b49be847f6ac5494e5153daa4a72e85890e33a8e3ccc1472eb4628a264df447cea47d129ea36bb0911f38d1238c8f9c6553a8c738d0d6c90da484ec7c3ab5a9a9aaf7226e3b48275ab1f3bc2676361a4f0dd48699927520a8952471d76127d)))
(br 180
(br 154
(k 7 11 0xd31a7251865ae84859138f9169292b5aa7460e4f7909d9d91f3dce39397338da15e471a747191f4eef6267d23e14ec72ecb2ad64e50db51c779286a5abeadcf43a8fa408d33c9ca4ad6b658988fcf4898b585d9676a523e4f565276265953d2764e4f45aa7676b9)
(br 146
(k 7 13 0x55486d745d234a9abe47cf79d82d434ba1051ba129689943629768f855993b527676674a9ed59927617651893a9a11748d21765849f426cadaea5a34c53881a9cd3c5b1e7a18b5d25e85cf7121562ed1fa9c4ca5a267b91ea988555c5c1fe7a4d87926d73c5b32b7aa655c2d0db2a948f9ee4ee165e4753e91f42d3b849432173b53e5a4ec8f9ef174350b09d9da17091ee8f94b859f6cb95)
(k 8 13 0x24e30e5624e95d2cf75c8594ed9425e95c4c8fa16b2c9e9b0d14e5bcb9848316df090b75290b38d7299898a511f6f2da52aacd514aa6b0a536aa6aae62e31ce335462ce3bab0a2e5ab891766490a6291718e5dc2d4a14a6ac2d175cd94719aa152c5355734d9388f274b2aace30d72be5e9da9b6d09d7285d535656294d395555950ab910b4bc97ced8e1ae64b1cb2dbd5662c9ddbd724bdc6a58f91729438d6fb594d619992cb6f8bae4b2ade4e8d35c90b71c26573d24e8489edae2e35c699b709312cad3e5e4fc56d4a5ca869fc2eca38db563453f2ad90ea6aa749fd96a62161a6f78bcacb2bbc858e384973071c6b7ada132848b4d552885354b2a95733d9d90b5e438f2a7d2e69b2d)))
(br 164
(br 132
(k 8 14 0x15d554aedacaa95d16a1a4eb6c8693a9313d169721a8db1c686a1c952aa94c7af2b18954be3e718718b452ae67a5d0bb929caaaa34968b918a4f4c516972a5c28e502d2e47a494aaa5236bba130abaaaa12272e86ba18e72dbc48a5d5d12faeb0ba1169726153b0525a0b64a23c9d2e4c738d1bc28c5123052945ae0a2d2e6bbad2362aea61bc5db59254ad276d8369446b9756e0faab257535296b24c42adc8290a5d295725ac62b6ca545c99d4e1a5ac9310b95adc36c936185914576754ed9424eaba9a162ecd78b8a5aeca5b5c8fb946c98b752175d2168de365e45e7e17665a24c6917bad9446a76577d)
(k 8 13 0x5e53d4348d90d9aa0abec945a93f49c5593a86d8e4ba512755a3636cc5aace33567a3661b5d1636ba4e30cd5a7cb4649564e9c66a8b59a86196ad59692f47d1722e61d8c649ab2786ea48b91723c8ba3eab275636b8648b49d2a64955671cf4494b54ecd4dcaab0d9d91713b254b447d3b35a7ef445ed64ed27c796586a5a13b0d09ac693b2d0d5bc96bd890f45ebb3d48ae46ba6a4950d6d857cf4ba306551760a24eab54ce32a6559c62d5f4d516349ecb0d4889dc148729e9dcbc2345d1545a22f3b49d6540cf453e5ea9cb5b227697a4ec738cd522ea9cb42d5022b453902beb5d8f2527735434f2a51652761a47c5593b251724ecb45949d3b9370d488a7ace7bef4a50e5a7a4f2d1370d6c89d494b293b35434f27d))
(br 188
(br 150
(k 6 11 0x53c3a9aa0e49918e719d4d5cab43551c653e461ab6b29f778b94f97cf4848bb30e4e52d9959c93cfe163dc6a9733d8bd9449d1fa7cd42e69e2e64f4d)
(br 154
(k 7 11 0xa6c4d2717332d1f898d5a7dd41aad7898c33264f5d15249ca9d2e5493913a7abad297338db327b9f5dc97d3cada9e9ec9f3254ae43db06538fabeb6a42c7d1749e9a6552d4938673223c15626ab35522a5)
(k 8 16 0x35cc308d1d4e516965cc8b2b0d3b09105394d5b68d9ca9545d8d56496b3249361a442a8b73250a6aae448854e86c738ca9dbc5a425726aa94a685bf2ab1aeea7d4d4d8f85ad6f899aeab2ca89aeeb98bccc52cb6d762e4c891295b361c35522576da45cd552abc2ea0a43ae69e53d6361c8c8b932264a745dae4cc89d8d57a78d74cd0b36cd384cbc5d9092959214ad710bb28c9a6e65721af1750c53aa435e2e54e9d996396b5dccad7ede4bd4d71c9c9396327f275289b2b54b4fe121ae9127ed2e54a5a8648d5f9fc26aa26d732b441ea7332a6ca95352cfeca2bec75bc6d95f839ce85d4cb7aa64eb2a550c95bd56a993a9118eb7aa631ca1d4c48dbc5a6b565cca967b25)))
(k 8 15 0x18b3f1ee85a969fd54b1aba4ae963252341435db27b8b1e0d8bb15767f6523ea7ab69388fd4ce3a58c54959529448c16ba47eaa2a5a75bc55e564fe4a9798e4951f53122368aa1b48d28aac3f95695a4ee31695356c23f5338e969fd9555da8d738d3b42c34eaea5a7f2b10a52c9caeadb2f5c88f87595a4b654ecf445d0fa9a9eab85acead9153bbad73daa84acf6da4fd4b2d654f6a4ecf48596f1a90b12c94b5156869724ea14a5a7e9ea1a5ca96cb2d))))))
(br 156
(br 132
(k 8 17 0x20a4e93b5246d96e5d98664a1432576552472516e61a5441e969b92f4a61ea5a2e14a9882b1c8f132e314aab2a78f16b9ee94b6246b7aa6ab27ac738ec61576f27a7bd4cceb8d0e54ce315682c94a9a2e82e173256c71d0ca99c73d15b63957251c6a1ab79dda8c358cb344d2b28723a293d494e5186b527a92b249e8c7929d53b65296a994b54e4a51f3a4dc89d9d852ae52c968a5952b22f4b185938f78bd4e937d137adb2e3dd361ef5750ee63dd5a1ef2547d3750f0a05b43a48bb08946bdc295ee5d8b4295657b98bb52b729ce843c957d234184555291334d1a34cea2586845da75326eb9c4d439e88fa648fa95c75d)
(br 82
(k 8 12 0x12987a3e52d054bcaeacab4cf62e45ec6d72fa20edb3dd05ae8f7b290f45ed243c63c5c8b9ab4922f6922f659ec9c6391f559c622f0747caead325da95d948315ee1a72f36c69bdc835d86cec2d537b291726eb9d74aeda76a50d535a6fa11220d761a2a77d31e648e3732e75d33aaeafa2b76a86da64a45c97a2ea9d74355378baa7659ec4c9998650d492cab4cac615b262cdc39d37ae937b2903b4cf62e2673d1a6948d3265ab2b22f378785d9ef1730d332bab4cf626224575695d9861a2d33d166f70874defb07434bec4e4b45)
(br 162
(k 8 14 0x192bb2ac8ba1eb322e92886e0c7b4ad361eebb48c9c8193349e0e1de73cad074dc7b9cf3d8b89bc5caeacb3329c998786297495869895a48d5f64aaf17d9284392b4b4bd051aa82933b2cf62e45ca716f332661ed72deada66314e32cb172fb33ce88ba676522f6911b5d9e95d8688d246a3df64b13226c28d92ec94b6ca4aab0513b138387b2458334d3619db2ccc57b65299590d13b137190f14e71e256909d24ca787a26d5414264b339e468bd967ac3)
(k 8 14 0x45d0d25686a6c638d531d0e1ed2b4dc9c5ab1a5ac55b6a6a93b17b29b53550dae9634dc871c50d2ab9dbec4c45ad62dcbb9994e394953562ed70af34c86e3cb652cd744c53c9d0e5f55d0f4e240d0db19654f53ac30a745ccb2cc3553d44eaabeb0cc2226ab38d0d226cb2cc6aa1ac3ae886ced2744d6a9118e69a4e59d4b414c1a9682cec82c9d862ab176b9f49da4ec68c34ed27b2927be8d56743a8f79ac949da4e2ac64a76262aea1c146c9c699c4f3b651ae9d86abdd1f364e38988f9c713b4b1b5523eb4b1245d274ea1b493e8869ab552c6215059d90535627652c689df523bd))))
(br 148
(br 162
(br 30
(k 7 14 0x6dd2487ad3671ae5a6c62edc74316787a4643e9652d49c48a5356d25a523296db2b0b713e628e6bb2a61236ca72a4b76b909579720b72a1a64bb5d2b2ec7bc24a1a5b070af6bc5c2bd965d8c99e5a661c3d4a42d231af171970f6acf45d9ae5c95e5a72a35cc2b135f5a54b25)
(k 8 13 0x6ada482acea1de4414d595db42660a9a861e255d3c9b3491692ec9443db643d695f469aaf79616ce58c839c6bb20ed7a190f35c77b669256d6712a6ada4bed24579ae52d86849526ce142e4d78b8554161261db65616e5c8b7628b742c24a705b9521254c14b4b567a1b3895e421577690b9a3969958f736efe36cf76bdf4b49b76baff9592884176db22eb596f5eebac2afb490e358f5eab9a767839bd186613649196359e97850cbb7df4be8bb91db6561ae30d770b1870f1771722ec291761d6bc4843d1752b5eba792f2176a5974308baa5c2905b6c267ba9))
(br 158
(k 8 15 0x49c2965b8512d25b63665ae295999399349c93b276324e34e97bd15fa58e75cccbb1e9458d4b2d8482e91b092e55379024cf230b0d171aa69ca887a2ed33cc61d8c60ca76390f69867578ab30cb30cebb30cec5d95e8bc9d4a49c83d8d721c70531485a947ba160bb85a94cf9b10f30669954879846952e1462832e1ed32ec9752a4c2ed4752c5e1254d7452dee2ecba34d1a2bc2d0e333a8641d0f499d58a2ec92b4b8d21650c5dc95ef0913baea1224d870f21293c5d4a24a529aa3d24a6ae357369053a3e85a94c35ae7612e5da5a2c6c72ec62b4ebb0b0a5314a956c315a70b54ebabcc3c34eba96c5dae55d892176b33696a8654de487a0ac345e4e1875718e54977631760a8b19770a82a54699b647d2771b16136d)
(k 8 12 0x18d4b4c69af6334a4971ac2cec96b1abe8b92970a14b855f4f26cc9c38e4e6d595849275f52dbc8d54357dce87bd5d4332b4b14b6bddc8d8adaba973b92da4aba8ea9a964dc3c9b3499395314a59d8a82d1c9bd2e125e55352cc4953bccdd072a70d30a828a53c8a56cd26c60d3528a562cdc60ca7ad897d6e3e29c85b4e6f8528e51cd71a6f3528d75cc94ca91a2ecd30c72bcd312c254b0d0b52ecd324e793654a29573499dd748fa5651d579b884b8c84dcc84cacada1a76414adcec2d4a59dc34698d7a38f736ea635eaf37ae93b16a6acdc30d6a6ad0e5a16b9dad45292b851863ac14b5a2e294c335d27ae9e462b0a5ad5d82b66936d)))
(br 164
(br 132
(br 178
(k 7 12 0xef244d34ccb4943cfc9c99c94d6cac99871cad33a9a16394bb34e774b24e1724eb144c902854965634e66f724e2ece59dd9c2e51b1d49917281958752464b052fe3df16a99c61565caa717998e32a663a04a9ae63e38e4e1a6c754e4b3d)
(br 190
(k 6 9 0x6d91769cbca38cb28ee38fa2f371562ae368f94735e2f3319b28f6fd29ca4bf0a8bc9c7292fc68bb22ea9b2d12268c34e869e6c4c94a9732c16d3252ea47bb4b8d3958b2b)
(k 8 14 0x38cc59ee9447d4ae50d74ac169024e9d4569ca8dd2881176869725d2944ea371acec94429b2314d91e9a9de88ba5f3d256d9e2897b64c522f3d528d96a4e546d144153a5cb3a4dd250a54da0f2fa28e323e93e6c9326669c5e7a675452beb5e965b792169d98a3165e6d8b5ded6321f451a68108730ae67a18a5518452a4a62eb45a46d2f306439328bcb42d8d78590f250b7519275798e306634ecadc5d773d2e96b56d5717272dbc38e96b58bbb1ec420e960b8518a1ca61224c53c94b1de73cbcdb1291f49ca3c5e7a4bc8dc94c5d68c6a052526e86b1416b94ea0b4551f4c50e30b4eb791039d8291f46d272cc69adc40a1abb2e51b5d30a117d2b14e53a897a1a5ce94b51765c92f6292f4ad2b451765c96a352108b4b96286ca052b852e91746d3d2bf2b4be0b6d)))
(br 162
(k 8 16 0x30c998d95f56d596571715eafa5f1b1ee4bd76596670f087a66f26156599877c9d873521e43e5e5e53330cc2c3c6ac1e4e32cd330c69cac9f063a95a6d707a6113a35d2b578615653ca95a631097b4caf275ae34e565dda461a4448ad2c98bcf44ccc38da1e2dc5d9ee8518695176b6af29796d5a5799ea949e9eed58bcb44d864c5e7a2ee0e27b17266f22e4791ee912b6d9c494b61c42dafb72bf9b22f7fc291b136c2a570b10a3953b07be872923071ae5c9230b4690b4ccc52ed6721699cbcdb048aecaf34e2e2ee0f3d52c944cddead8d3b390f0d9aa89987e5dcd2ce65ea5365b46dd951262452d960e2ed274b5c70d)
(br 147
(k 7 13 0xea9d2049110b6da940945d3094b4bcf7b4922b91875e54a2457230cd533a2470ab2a97622e57d596d252c3eb6cf7decd426ab91f45da956d3087ba6d7341ce3b49b22e4bb1b6c3355223552b0d16e5a8db52d861b6a5929855b452ada252549dbc8f78bcb48b98545d7225a8be2d8e45c8be2daa41dc661d5d4ce6f3d)
(k 8 12 0x6da972d23e60e57350e738d538fcf4a592fab94b998dead32543d1f9a8a9c94a9c7c34ebab4c5e7a4949b9ab1f43d17968638935c9aa9baa695cf49ecb6c652d034ad2f297171033563e8786ad2e2f2db6b5c9982d2669d4898557569236815290529434e97652d2c5275725b499b0cb2ae44956a2557669a9431a5d5c8db5296d59762310eaae955b696d1b685296ca910fab6b661a1ef4b30c8da97871b67ba976523e528b9d2e15699a8aea672f18ea9c94295022baa5e145a52d335cc7c1a737aea9699c5e7b3b))))
(br 180
(br 158
(br 139
(k 7 15 0x1651a6a50b724d7621e30d3ebb3dd02126bb4781548540956bb16ee52bc4b50255b4d4a1872b49ecb452da84a761773b27703969452beaba965e14b6ba964a2aebb27481a9e4ec70851a657c94ba2ece524a93a5ec725ed35292b49d25b2ae449b5a126d331d4ab294b8f8959e62be76d32770f277035393b370fe49d4e1a745154694e9eed5)
(k 8 12 0x276a2c3c9dc7c7b9b671c9c35e3e968c59391f20f2753de497897c1e4e2e63e24ea723e93a66176b13b53a265b4529733b0c54cc4e3e634c92bd873dc57a64c395e7ba9e4f5d21e2074538c2968a7199cd550e4e1770f16585a0f27968c738ca1ae63ec310f3de7625cbb858e32cb0b1573b8f8596169de6c9dd0e4e13ba2b179b6c4ae92e5da4c8fd0e5e17652d144292752d965b0925e8594334c46c2c69ced8e24e6e34caf25e206a734e76c720684cdd4a14b2f4d4ab92fc5e6c8995731c69cde76930c71e90b64d0d7213e57cec83a26324e585d7c234a5afcbe8b25))
(br 150
(k 7 13 0x1454ed09095d1d765944c9849d8590918684af32771b6c4dd478482be564da0e71dbc8b956bba296d5545dc96762dc529366baee4ef724e38e1242484d4e8651c959c753a2871cad07496769add4529439389b2bca59d883c95ae36c4db4e132f)
(k 8 14 0x20f2f1174da0e71cdcb793b2ad76132d95f6db2b15b59c87b529b38d07938db34c97a2e9b41e6e12a42b064cb646285b95234a510a52d96570d16a8794b1c64dae6a52e45a98763133458d8a9d8e3e2977328f1f4dd07938b530cd49f489a5644d3b8fe541856589a76b9aa868d9593b0c93ad61b3526e26cad9d856d0c72cee121ee415c913157ca92b5cceeaa45c9595b434dc29cd3b99092e60e56927426573bb2893bdd1f27693aaf9514b8992b52d579392b9da9430aca4eae66a22669b6503276978d3cba6c819de52dee5bd53858afadcac57ede2eeb64ee167bc1e8b25)))
(br 188
(br 150
(k 6 9 0x2a4d922e92a94a1a7a4f68ac30d5aa9179e93db190f16b9ea5f17a291715a31e7b1fb6b5cab94a9aada45cdb192f728775b28ab14ac74dce32a67b2714a38d45b291f4deda31d3738e7b09)
(br 158
(br 132
(k 6 12 0x9b9c657cbad8c414a508d77a251d57216899c75dcc88d295731f2a6ab917187538f96557e27332ca42ed631e2e31ce3a3c9c416ca4debe42d13a989350e8f25216998ab6d97355da72f)
(k 8 14 0xc363b549d24e30f7a2774b9513a34eb1a4f75ca954619272fe97b5cc3169572ad146a8394e8f722ce524697a745a24f1723ec32adb499ada47ec648d2f4968a19cd31a6551348b9b49d898c917473afeafa3f654d64eb925e5dcc3177138f85cc4d374cd2f8b869c4d4592871aecc730a8bb964ea510a6489d1c861b1505214ba30d4523ea189d8bdb45a24c1c9953ab0ca2a34aa2152724ec922e93d1c2e716a99c6bb18e42b94d352845e4e8510a3d554414c516d14aa96349f2aa2954414c51683d2b4ab6d127428752b4aaa5cc872c4c30e46b5c9c0c23d396263964ea50a5b5e3e9796593db4878a51e9cb45d88c422f775b5ae26e97c5caba0725a2838e5f3317659c5c69c944e9c649b0e2626ec92e4c393a442be468b87bc5c6dcce264bd1f26e97a67176b86d9c6a74cc63c5e4ea9))
(k 8 14 0x5fc83ab6a1ccca1a0f2f073c5d4a2468745cba4acdc4d912998d738e5e3648918e3653644e5c97a46e39b88938e8609f91a2f3719661cccb5c9c73cbe0f051434ce2628f7524430922b99394b2be82cdc35d3656d0e1244c51e67091124db0ab9973a19539997f9bc9eca44eaa112c90e436a64439328d10760d0e1dc89296b3a5f078b8d94c97451d2fa588d9188daadd68b2511f67eea41ce31c78b13671e7d7250c5be8ea1c6d331b248d2d4a55547414a5dd75229775ca955594a9adea5a66d7bb8cb936b99c6b51aa69a64a3ccc99a1e51e3ed7286c3b1831364b9173651ae246de47f0a54dd4b2aeb4b0b9928c738e3f479389b38c55b2a4ca0b070772272e7189983d9c91a1f4320a48d27538d94ccde8b35)))
(k 8 12 0xadb0b3b20e56cdca58c3d4d4b9dd94ce8a55f70a2950d67495ceeb6336a595732efb2bb68b7df50d1b2be94b851b282afb6d9b8b7d6d7f14b8592d142ee4a615b224a615285a9d6da5153b24b4bb2cb4bb917b594a45c5b2b6b3a1c62b24719d496a4ea51c68f8ce499528dba9832aea5b14a290295297ad14ba99c67298a7502d2e6ae4be8b05b68cda2e4dd267510a38cea4cc146da26928938fa4ea512654b36b3a36ba327572be4fd2c6bb167195338eba42cc92ceaf1f316639c7271c623f532ace34291f52cb452f16a9c96cb3d)))))))))⟩

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := by
  intro c hr hb h110 h127 h112 h125 hneg h
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x10200c000000000000000000000000000, 0xe1210000000000000000000000000000) := bundle0
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, true), (128, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x1000c400000000000000000000000000, 0x1e7210000000000000000000000000000) := bundle1.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, true), (106, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x1001000c000000000000000000000000000, 0x81e7210400000000000000000000000000) := bundle1.2.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, false), (124, true), (106, false), (135, false), (136, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x100000050004000000010000000000000000000, 0x100a1119144111100000000000000000000) := bundle1.2.2.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, true), (98, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x50004000000100000000000000000000, 0x100000101010100a1118140010000000000000000000000) := bundle1.2.2.2
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, true), (160, false), (184, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1.H4 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H3_R1_H4.result
