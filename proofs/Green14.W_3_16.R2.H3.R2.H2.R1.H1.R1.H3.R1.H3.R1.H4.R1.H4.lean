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
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4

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
    ClosedState 0 238 (0x2010040c001000000000000000000000000, 0x10e7210002000000000000000000000000) ∧
    ClosedState 0 238 (0x10040c000040000000000000000000000, 0x10010e7210001000000000000000000000000) :=
  ⟨(br 79
(br 72
(k 6 11 0x2bcdc3b966732748f135ac93558ba49aa62276b2416d20eb7541545be8734349d49a5e690d5194909cd3645d051d51e790755095e8928aae89b5a89b578acccd0f2a73f4bd6699)
(k 8 14 0x216a11dc8f1424b51ebb11e3ba4c3b87b9e95a1335f103ac933374b656b3096cad6681a0c93a06968a11ac8323e4223c8336a2c45d574de66908471dd4f4de4e14281da55326e65c9c5a1424dd6f330f32113550a23276a93321a7732d0309998c452d328b9a8486d5c2661b1107745eaf2110b1ac7f26f3350a2327117030c64d6524ccb4e626e93c350324f3512d9ba4f5342c16d375093745c5d1e9b26e26e938cf362f6adcd51d21a9aca70652ccb22cc64dd57499ce4a54d40c7396f35b58cb2ec5b9429b27a5151a3bc85030775dcfcb38ef278b8a2c353540c3566b274fd2d97abc1ad9634d034595b1aa7f1ad362233f25b354ad767394b08f4d977274fd038b88f2233f11e8693b2713b2d858bb26e5e87))
(br 84
(k 7 12 0x22cd325a4994f9daec8d93a4690ab72525b90d2262e38c428c54f252459c6899d93727f1b4a49fa6ae397abc8ea429489da5e859ac69a5c3592e459a97554494c848eaeaa8d5443a53452a8b721c994298a7d0f620a7b21d6242d324850d22eb32bd269b)
(br 89
(k 7 13 0x8b8f6b11369328a9ea3448536b71361cc9b5896e4d51ae90932dcee958af9e8b12421cc8f2762e8d1ec188ba65a4c39936b7349354c51d74d6426cf6243171367b4683b9f49b92f3ba2e9b4989726a8da5a9d2424693a50a6c4da567d5bca44d8a8e9c424f45ba6c762ba81a564ed2f2de6b3343eb224c3eade7e99)
(k 8 13 0x4dac41ec9b9789322e9b9dabcad09321d360c3352343da6d5e26424d769d132a11264d846d165eaf869b42bcbb9a9a61ec934d89b5b8bb57cd32dc2dcfa5091e9b908cb2ec24e6a8d34cb79f83da3caf10e3daec3d8c623d0e9b93843afccb26c3d90eaf8188d28b274fc3d90f2f1c65d8e32ed3a4c81296b334850f4dadc5f84dc3c7f5b8a15da4e1a770b15d92e57903444ad2bcc649c658ba39c850e49cf62c4ad2fcaf7385dd4c1ce4317498970e6871ece708957c0c18aaf2b4a126e423167f17142569772b9d82b67e93a5abb8592113a4b9f44b932872bc0f2852264287a6d6e8b)))),
    (br 156
(br 82
(k 7 13 0x5447488bcc4f222479589314ca6c989172ce7643d1ba2d0c8ba3eb7094b0cee6393f2713b2ecab5152d9396ecc9649392249d323c94f22e94931a3df4dc93294db74a5a493a8759093e7581b1df49892b4ce4f6dda86393f27aa881a2499a2c341dc12868ca2c92721d3d24f2f28d1245d3b0e511206992ca1ca22195326118e513c83916481a244fa0649e2e7958d2419d6323f1ba291b93897b3e76a9)
(br 152
(k 7 13 0x6989986c0c589321635f33c7c8da8692a9997861d7ccfa994326d032cc81966959dc6caaa8a664b24f462ac6ba869031dd2a11b58ba4749225b93e1dc9f589e44a97e574959e86d2550dac91b97a65360e93c96234d329b25691439534cd49136cb4edae1973327ea2c6c6296f3b27a58d0d5f1713251e4e4ed476996f1f)
(br 162
(k 7 11 0x8da3e9110343a1e8f94986a24b10d38b8a98d8b361ceca194947ccb19667ba9754e83b9971769a37271172ce3e45d96236a92ce76d7107938a3c0cb38f95d1369396ef9434b38d8a4cf52f2fc8708749cb73ba249ea5e43a444cd033b8d350cb79e94393ac62eaf)
(br 172
(k 6 10 0x2530f16e9a8cf2ad29a1c7c50c81d3e3e8babc1f29acae1a39e1e4cd2b8f8cb21c65a6caf8bc9c4a966889032ce1e2569b2be2f3b15352d969d93b878cb2ce3ed7)
(k 8 12 0x435125891f57d3c7491758895449532715338c9daacec83a3e17665ac49f8bb5c34ce332d360d5b2aaa9b9d91f3a488a8e9da24b16188bced4f21b27578999969dc5d0f2771f6b90424e9dbe4f21644f9c43566a795889b1ae795483092758be49dc0ca9448c71125890327d5f4f236224b1618cb4d95f2715e4d84d9de2e8189b54cec2c62e639524fb5c5a47c4bd1258d3c8d9864dc9c2cd8640ca91dcb34dcec4488dbe43ba64f2af20db446e06838cf8f91f21a9aee5812bb11a78aea1a4ad334ac4486b2ce70cf619962c5571f9391f0ee45d2a4fc9c8da3240e2240c958fd3d5e2ae7710dae9334ac4427cb38babca3a5e8bc7dae4bc8ba1fad50445da64bd375523e3b96765256819f23e581aaa544a9174ad6274d7445ede6aaa73524e6baa67691)))))
(br 150
(br 152
(k 6 11 0x93a965fa1ca5092b1312a124e26cba42ad2bc9e421d2aae88dd7cf227e95a548fa7562e92168fd2449d5e31d0e2ad1b24e8db1d36475132171bc484de646112a793889b62863c2c63c6ea299)
(br 82
(k 6 10 0x444850f243a067ca24b1166a10f2a895f21cab4ee1621471a183c90ec727e4e810cba888196609a482cd7e89d44b242c611e55140a6447d029b89921d3b47a5247527639535253f6b88923d9ea9)
(br 162
(k 7 15 0x27c4cacc4094231d12c318e4f8215527ca52812c48920e338cf4193e998e8bb2ac42932f931c95a7e4e4fc41c0c97a7e26870ab9aa7e2658e44d3e0f69959b5c584e9156851c5521c56213574cec8710b29508a916ec7449130c78792785a27731a66b21e83d1d1b4ca6c5093249c4cc6df25993eaf)
(k 8 19 0x952749731902f931d032cc679464e93f272aaa4aa34f26a95a0659cec8196627ce7132064ae9e9d91b4a64e46d2989a1ca7a262a49f93874be5032a4b39da6c599524fb5c40c9f3c90344abc43927444a9a52e93c92b524f91e56226cd7548952c29eaaae913baa9242dd8e549c51230cd723e93aac61865a569b30e4ec715ee31354c9129d20e044f96652cbf28c9aa5663c64a1ac3494a45d9065193e7908f7ca06b118e81a2586156a918e59a64896b8bb292959438191f612869594381b1c1c562549111c512ab0ee81943638a995c6c6393f294394323c40c9f3cac447956a90d66b91e89052b98d640e8e4ae36994d8b123681a249ba528da655f1d))))
(br 168
(br 141
(k 7 13 0x12f11e871642750e772549792a2cf274bd3143a049784d9dd0e4aa64244a588955596628e9e4659112852b2b10ea5887408873a4ee4c52b0d0912951d8891d4c452a3b1124eca21c49cbd96c714a5592625e917c8cf51d3b4bd32226918cacc508979271d14b41b28439ae52cfe76a9)
(k 8 15 0x7921a992a4254a98ea442a63aa52768ca57070af21da6629ae4ae1a4bd354352b4a89bb3c93598a155c409c73b54c4c4c9528885fa949b2aec39586bb1cd58c95f2644c941afcac5161697a773f12f3a532ac953358991983ccc658ab30ccb8e8c32accb4ce2221ca4a6443887a493281132409573ba763550af90794895f21cab408e34fc71a7532c712b43986639ae9f0794c50239d225093295136488c7528ab6baa6162223b90a8119e55b1c99a7c2a953489538ea542ae7650aa60e21c992049fa562be6a9f27e54e6a4c53586a54ab9cea989c9c39eb2a2a262cd3d446762949dc4e662765144f952915091353dcf352a6b2aab112773d9385268aaccd454a933d9785510a49db5590ee49a46330f))
(br 162
(br 159
(k 8 15 0xba58de4892caabb02b4d64e9054c6d17699464be8608a851c4b3aea97a0446ee632ebeaaa6432ca34c95a6aa244c9aab18e9593a4892829aa86a989a1c97a7a7492f4f48bd664e4d459d66262c581113415a47cd663a911d23a6c6a7a269d881354c73988131eee3a54e5dcc733d29548bb2aca35b88131c3888185b2c89b3e8620cbb18ecb2aca393a949d90e5b93b8ba0e4ee2627aab286870ab54ade36d72869a98a40e1a4d5277c90343431597173b93e24566af)
(br 141
(k 7 14 0x10f034344d95e97898d2c50cbd0e58be4b89034ad0d31c3b966a11c4b1a08712c66231cb39eba4308dccbc97c76f24bc899631d4f6c210374962a5c2c868cb7ccbe62991364395e8fa77291425c5612264bd271d506ca21d13296062963e1699ec5c62c0e76a9)
(k 8 16 0x1c48127a506569ba24598aac751744d360f96399f1d44d0e6190b57c98d0d4a294c31524d27bb9153492ad8c1134ccc49ec7522263174d8abace774dd476192b43b4c8692f4c62650d358fa2e9d26a988992263a4d62e4d5438fabc8fae25662e45ebe32d4947cce45cb9c4d0725f1fb192b4a44ca531347d3a2769b276912e665a7713091b5c2c30efea1c7da613f3543427e262de7a3165e5f93d58c5c2dd32589231d1671f57ccc5e5495665e4ec12299ac9531325e8f942d79a92b2932f9e8e31c661d8c30eaed31429d94c3c899c630ccba19795654929232d49869494f871d262e39df267ba84893643aa421eae87a269f15f748e24750b0d0e64889f285474389f4dc5da65d4d3216838ad8bd253b0ad8bb2c63c7c27f0ebab9ca14e90d2269f2969da864d99655c5d5f27)))
(br 174
(br 152
(k 8 16 0xe91a69921c3cac64eb0c3a6b27c9374cac613e993c91120c994ea4489a564446598b4313b578ba6ca1abc5b98ab691345ebe30c4c9424de269b13b5fd4355d118ba3e916988fb0c2862e8fb5c7ca6c8f8d388a453a2ab6b50ec62929da7a88aaea1c5d1f57ccc63a1a89a3e2c7494f62e22ed30954da565fe9f63186489364ca3e89a2e9d2be224dc3c8c743523594a48698b693e6d61371722e9d22eafab854ee6564e9bead317a1c9cb5a865a5592b2993a44c9d28789834e22569e444ef21cf5f4dd4baca64a5be45593e3153258ba5222b29ec5c9dc4d5e27b176bcfca590a568c7bc95f2c44d90e2b4853c9634b7c879276910a238aac63a2e2ccc72222d48a4c1dc9d7ca2e95ac5d22163898ab6893992962969b35cafcc8c7bc8c71366d15e95749e44ecb144d4bc59aa1dc8131d0e9ea453244ce918f4b4f6531b)
(br 172
(k 7 13 0x73cac5ae6b1f4a4a1b5c2cc9f9ac4c9aa533b06195f358f8a0e15134ee57032228ca522ad49465358f93d1c7354a6269d89f2cc8fb1cbaa86abcd5ae40c6ba77172329ac7d5f330b116250a1cd74e8f9b19175789ea2494a7aa12562be6a992c70243471a6f1922f29137b589b21cafabaff354f4f22275323f3718e7cd049bc653d48929b4c9c5a49ea44af93867a774127699cd495cf6262969dc5daf3f)
(k 8 14 0x891c48113d4496240840d2589e49248191b2be9e898408c5af99232446524a461d1d5f15f93d8d4f35d3ba49e44d92743aa4114939299dbe4f24f5624f5191d29eca51226cd754886d248c8c7938c395cf454a327ccd483811414673a4f5190f25491329c08a0a3294a246ba046227a58a24d0a5279206924cc67d7e35ece89899a369f9e463a25d329094be463ba4f240832e053235d533513f9a929a4c6474a928c892224b1b4953411682a62627cf92a64f412831911b4ae762a64f3d22693cd4836d099a3e63a1b6910ef912b9d82d204b193aa410ec793c668244d0313b2596131ceea9ccc5855389cfc5e541a9a6f279a86b92b58712993024eec2e9162a928240d3f58da449d3258c667a91)))
(br 180
(br 159
(k 7 13 0x1596343ccc5494a46ba32ac93327699c6c899af1f11b5493e63c9e821e4e9526622955994db43146996244b56920b7baaa6821e4a9226522c4bfa9e9bdd6b31d0a5a5f1da48a4cbd593a66212754a9559a0d9451d0b2dd27314f21568735cc49255249cb74490d0d33162234cb1225ab1da492f1e497d245fa9ee998d548e852aa71229531b893142d474bd1d58903244a12c4e92b4d5aca533d)
(k 8 13 0x4c421e62d32629e93dba8c550d5e27643cc5a74b08ecee9215f2fa093b4be7a3a5b5293652935598d8ca0a5231a79214d5988acc654120f292ff31b68852b5291f253d37bad65418e826e5dba8896aac31d112b0ca455d13749ab31aa975122d31a65babcc72ea57c0d499eccc54d3a2db4120e8f94a8eca5f24656547421ec65553ac723a52aa6922955923b55147ba9aaaad246356d50923318694314371996792925253d3cdd42ece33cd8c4f8e64890e27d36d32aa9d2764d95665abe2f27165528f92770322658d4eda8e94f51d271aab0cec9dacb3719733aa91d29652595552a642887818b18b9115c58e794a6622da2c5222cca952a63172da489432a54a98c0e7b1b))
(br 158
(k 7 12 0x10b40c6bb033f10bb8ac31b244a512a27e8dc748da1ed7b8e242563a16495c4a244cd1b6ba9e93ba452b02b0a824fd1bc4b5255ca16b91b89a4ea910f9a8d743d278b9815c4d515e6be667f1913f43dae4dcd522f7d1528ba964f49)
(br 160
(k 6 10 0x102f993db51d0f9408f944942232898e893be549529842c67e4494a163034feb3991ae27e8da1cd78e91319f2752aa447d657c8a995a6a54e363e47557c4a962ab998b6a6b193e48e9ae89aa67e91)
(k 8 14 0x161604c0ac2a9181586669fbe49be2454e4e54d474be7f7914357cf2958d7064992c450d124ce048198e2652a7c9e4919985ba24b16043595aa39e485a467e3e458933810991e52f21e1a45d0b38d2a9193d64938915b6662456d9fc6454ebe9b8872bcc3a588eb0eae53c9796b42e3f592c6a5c4cd78794f5c452d4f8c953810e9a1a8ea9d8487a86156a3a5aa7599994b2669129eaf142748d55850e2852257c4c8fa0e89b5e7e04cc4ea6911c6a9db51d0569ab537c84ed4d3254d5381099868c3a9a6e29e9fc3433e1f534dd223e4991f24cd4f035993cd421e1e4cd2b466c61573343cafa792f2da88a6a8cccd3f6b8a5554438a5a8699cbd4754eda54f0238c4cb2d81acc34719816a899868ab30cd7a9a6f354664f49)))))))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x10000c000000000000000000000000000, 0xe7610000000000000000000000000000) ∧
    ClosedState 0 238 (0x100000050004002000401000000000000000000, 0x100a1119140151110000000000000000000) :=
  ⟨(br 115
(br 133
(br 72
(br 152
(k 8 14 0xab1ad1320ca98becb1968fa9c498d6898bb4191d4451f539948f899b1d0d659455388344ca7cb9dc4b94e418e91e521106872c57620cc727c60a9d162548714b2114eb155cac659162c48b898b132c95a4e88a9aab9993f22e06176a51634ceeaa6a22ab29d0621a772aca7132b52c5260f284a94a92129951afc90a562fe064cd09be881afede40c81a8699c845faad1e223552674d2235da9895dad432434da28810a6d4e4295a2daa2ecb9a06a6afe1b4f18e5392b32d5629c42532a95f89f24d76354995a89aaaab51572127e535174558a6c5f9766092728ccf32ca899e65d4d02255032125d9828b55845afcc1479aa0c193a7e81d94519164d91cb514a4cb2d8ead)
(br 147
(k 8 13 0xad5fa2c47aac16d63438fe3bb2c65a56ad85f23e9e9b0ab8fa9e21d962ecab1363bcac558775dd3ca096288b2ea66308fa09352962dd15414d8ad31c9f45c4c4da9e8f83cd65212c5961629b47c5dd3c564b143b2ec623e459dc8f1622c4b5a7a6c21c79aca4258b2ea622e267313e2fd7623c47d851155ccc479161cc56a050d11a9d5d8994d860df499d448b0bf2ed036117f1155a0c8484eb2d5610252c7ccb5683bc7d762948d2124e916ab2ff3b14a4e9d4aaa3e6895286a657e48562a3)
(k 8 14 0x5fcd4286a6d3ca6afcad9fc7cac9b227d52748b1a08bf86cac549d23a4a99f95995c849aa8228b358b94195845b54ab41454cd45fd16422829acac3166a525ab214dcec9da56534a6d4cac9d254d2c67a9b4f1464d8bf45cec5668b2b9084ea7c8f1174e98e5f93e9317ea399c4c5fa6a11651936bf9d8b51cd43152831b2a295122d52a318ea29825a8c754a4c5a90d559aa638e92fe8b2b14b3b18e5a943354c760aa253e8b359f89b32c8314fb38ea2ff269318e2ac755fa8c294a9459435d8b54d9472948155cac3cab25453f22d53350a3a38a99a88b528cb40cee420e9a2b2c5a5115291a4faec2a68a638a76aa4c222a6d3d7e56a8cb3abe4469e2d4ce53c5ad0d4d4467e44582ab99c74639825d8935f8c12ec40a8e52c76762ec51afc5654a26cbf6acfe4309)))
(br 82
(br 132
(k 7 11 0x145286ab146a1ceca48c7525415167f1f17e28d438e8bb2dcbfa28ab147639574d28ec99e8acd5455d3455cf4aca9b459fc84292a38e94922e9fa9272d06aa274ab9ec9cb2a82b5a86364a15245d96e5fa5463956a9a697326d4f2ca31e82a6afeaa31d4524eab9ecc4584ab287458e8d159d3f40eca2acad2dcbb27ea3afe9a59d3f1534940e832d)
(br 152
(k 8 12 0x63a1a29240a65534365a790d23c9427499220486a665a17ee9264c9a2a1450d2b44d3625a73a996b53543286651366296e73a291e22d56d922e86899638991e5024fad482aee74a864c8bfa69410d2a09c4a0d3495a828513626d6a65a658e19c2fac65527b2d1924cd4458a2d1e5953550421d43a2ba49d99e439c467a14994099d20a8b90e712828514196aa2992434d8693d2429aeac96a7a82a6aa0e44bbb2274e2481dfc99a5b4d13d65d0d56a9)
(br 157
(k 7 12 0x2431350c4e8e527e8b3316a5391e731453985faa5022072d479aa49d2d4ea6c29c9f409aa2437313e4ad4ce62a32113b2da18bf27ca799aec29d074091e6a896c3cb3a3e20656316e72125ad93989f29e0689a2c93a5a4d59d2555b25b53408a92d45fa04649ce8a2d4ad2fd6322d2d4792d4e9216aa8c486665196e28c852757e5d8e941c96d0d6aab)
(br 147
(k 8 15 0x25664eb621a5b21c8f4469e9b10e4fb2c43e9e3b91e3a5118fa2c47ac288aac5151e5153e2dc47dd4a2d7cc528a994d89f45c4c8f88f658991423a8663db2c3a9332b30ea292b4f4d8a7a6c8f44d1f458b1aa6cb26d567304caa4858688b314b73985d916792a502478bb4e86cd851155a0c4793e2fd765851155ccc3e9620d53ba6e9e56c45b16ada3c838f88290e4c9575119e439577d43c75658854849d27e9693aab25a9921a909d57e16f454343a90f3548626a3)
(k 8 14 0xc7a89165ba24449027908f2ad124ad028511e55b649e88f2ac55cad3590921286c716ea3a6aab9f8a8a7eab99aa43c855cd4a1cae420f4438ea5340c4d94eab9f8ab99ad4329024ad43cc89328f1623ede13281b09991b228d538b2876f585572d0b7a1d4da996fa194da5a569e8c7214b539421d526495447aa64eb644f93628299519168119e438e54352b4ca5cad9689f167639aa9329a4ca8e6713072c5d1d0e919eea2a51651d4fa89cb219a94147454c1caca8f4d50c8ba3b3523ec1864953611934fa194360d55415465555fa9c867e13f5496b1d9e8acacb3d1524cb9443957212c6a1cfc4595703958b531458b2d4316abf1026c9525ac742fe9a4c8bf55cac3952651c4e66161549b2cf2ac6795628d331d0bf28d322b4a93650e29d9e55d04bc89f10e5fa0547549926cd944ba8e87af2b49216cd365b45)))))
(br 77
(br 152
(k 8 13 0xc913264dac81d0d4d053c9f42b252a1e5621ed2b50c841e5621e542434889265bd754554532b50852b5928e8958890f2573f13f274cb6495a2e4a61e28ea7a577510247a1a8b10264d46422ad53175a2a1a2658e94c4c40a5255a0c58932a39392929ead94f56d7e653a4ada9f41252a71072b9faa454d4523d9249d325155594840a54996ac24254ad6491d548a0a3aa923aad40863cad5b28d1352c64cf454a068691340e56bf4c9452ad632d)
(br 147
(k 8 16 0xab47b16b9afd2b16b4f21a7494965cbf5cd962239795847e4c47a2eb60be2050d355164391f752426ca1f614469e145aaa92b9b2c515d23ecac26a95514abba92143ec288d3cc75305497e6d13a54dd45d6a6aaa9ec59a9552867a18ac723c9d2bb29a0822d323f5748d3225f96a5696f75192639965bd5caf93361a2c4c5b881234b52c4ab658909aa81234a9a7c4cad4a98ea4cadc62ac450aae5613f5313ab1099a989934a8ab712ab52ae9e7308d21e5620487a78c931552568992b7295b8a9274e91295493ac55f8bf2dd568327e45890d4d3f31d7f6595d434b1cd48b0c7ae8c79aa1a770872fcb7d3b1663cfc436dac18ca74d4eb622c43dd4a2a7a6d20c86a66262fc8704e7721b5b2a7450753ba569ea3)
(br 157
(k 7 11 0x3445aa7c64aa436632153458bcd41cd3a1cb5751e8a2acbf818689925bd8e7f2b0a384847afe071d072cac9f45e8629cbf8189a9b445a7e72b155f526a62fcabade2662c4a96b1d1b465a874951c848e8a5a428123c3aa759241c90a97579a889b14995ba8f2d)
(k 8 17 0x2b4c926ad9146c988324cbe28d16a8aa44f6861ad354a52651ad454956198ab29cbe5d45a9e6fa3a8435b8a9a88b55cce62a454957835cd065f47527eb7544b6a529ae4d73498b551c849aa7a5f83aad69e31cbf314b595c0c5f8b52545ba8e86157212fe56254a32fe8e50cbfa5cb4aba9a53e6a958e551441e96a9850dbd9f52e9f350d6aa91e50cf4aba9e9ecae4252d2b062a7e96546a695d7c4f90d1f48f316a61929fa5a575796c4c5591e17e6494254cfe42204732748f475410d6aa8fa47a665a1ac4c9f4569565fa3c2deaea118e5d8bb508d15bd0e5309))))
(br 67
(k 8 14 0x32c9328c5889f458bf49845ac5472113e5895a2fc56a7d161325895acb2fd262d4ad1a2b151cb429cab3989a902aba19062a4a7499460b5ac9459ad8c2d596558cbb58cb2ae6b430a7b59679a8ab2b4a9c985ad65114d6c6930a2a9d6aa39f84794ec1055d0d4f47ad44590652ca5d3d26bf8191f55c9327ea5c445a92a2ac51a3d5a13e8154cd422ca36394bb08a59dd6928e8b6b96c749498254942379293551d2537d4088d35451c7496a3b41b591d484559825d97f29ac856b2c53b0465aec53afd27092224093a4f8c727c40ad54227d621431320d5a2349529e8f9961029aa749f95d4c274ee7308d4ea0d7617e63895afea6631cc6393f1345911196732c288a0d562c42c4a6ad8b1899dc830ad639628f142569213ca12205114eb2d4727)
(br 132
(k 7 16 0x4091ea92849d17645a34549422dd324a53a450c94f4bf44d524c8bf4693a6514b4855653b546a9d494a824c8abba89f40c2e97e89aa68a6aa144ea82468b74cb9413a9322d6e24d7e29c835da544f89d5d91313e835b88332d561164f93f47c8b4ab044a9ca4faed4e7309f20c8b28d521d29314645c4c835b88eb2c4ea0d761ac83146cb23d56324cb12ac11ca3994641aed4e7d)
(k 8 13 0x56532b5132509628f20e4494511e358eec70ee9f5a89f5888f9aca7a3e775ba4c4f84c93aa9a7620eae8fcb5275b8284a647a7d628b1424c93a344d55a92139562a31b2a289596874aac81a9d820e94168699b2c7492aab22c4689e3c9d28292a83156469024ca8d5227cb72ac3ca4c0cd2688944d5242225075192a81146755a8c94d4a12d48f25a999629f08fcb56e2dca125a755a89f58a4c20ca92c48fcb5275b862aa43465ab14fa2c9d8ea5492109968cb5275b92158a8e267d))))))
(br 153
(br 97
(br 129
(k 8 15 0x13756d2b0d7130b9d2caca8b5b8b88153d1d3a9455654fa689d41caad3d5b9d90723c47afd2b319134851d0eb71296516b71729eadcec95aace252cbf56d2b3fcd49b953398793952d408ad9aca79ed3b478a7ad67b56d4b14b3b26aa3cad3ac52222ce1e90a3a5854525ea78b387a229d4e5539a84eacca12bd8a23aad2acff511465155e5844e53345b584caccaf25e5631d4553c4cd66b625a8f13dbea74b0a73459d92b0d695afc4e8391c5224bacc359668f55c6451553398a52cca592c519ad1e394a9d45022cc4b1421bd666b29e9aa8f2b4e9731ac4bacca2a9e8ecad568d)
(br 131
(k 7 10 0x544a289d1b4e22b4c73509aa749131c6462a32465517c9dca8a3258c790975889aaad7e9d8b95953e42810918c94550c4eb162e157599088d314a2d0e56274ab29eacd84464f9308c13b8f92954646d1495d4e6a95)
(br 135
(k 7 11 0x2747f25c930a5a8c93639ac4d52a52d8f130be5b8bb3f92f2b1467c8f94ad1740b2ca196e2532b2254231ccb286bb26aa6a532b5689d0f28152a0c8b863dacd6294f628ab7aab4f2873d18e892b6963e5179da3c4a481659139da9626a9d252a2b2c9ccee325696731c8f13a47b2ca6cec47d2e7a28a146a673113254f6255064ba74516eab0935a1a044e6ceafca656b3)
(br 143
(k 8 16 0x72b14ad8d665a7656cd5431f24a92b5994b4ac4a92b59ef46e49c82a2b59358b39daaa2cede9d0ca4494d568939dc893d8a09d51753449ceeb99128ca9e7bad8ad222a795b7145ca8a874d5d8388ff5129e4cb0727a589552d2114db9a96ade9cc1d9d4f95b1c65a76a588baed5b52c9a8998ecaeea4ed41566721771953c8b966ad23b2ba189aa5695256b33949ab1e9b451ca5b8e52cc599cac5276b7b682ee0a4cdac5097775939055353b9a87c98fbd145a0a5aa5945214eea3530b331cf61ac775d91731ca1aceb62ccc550d51a5cdc276569429128a9aad45a90ea2135489acb3608465274ac443a92aa2aaa8aa04a50954bcbfb996f54eb251cd53a204a50b151cd65aab)
(br 147
(k 8 18 0x12a72afc25513508aba1a0ccb1061ca7c9ed320ee8127a835087b2ad2a46acca8953ba92907540c5c50c4494c4eba525418a839694bb44cc99f250c5d15a2a7a1d5173e63a512ae3dab68999356e8656d435999628665967af1787b9b8a12949baec40acca33b92b52ccb2ad7e37226a1ab62c2abcac958d3a5f5957d6665d6cabab6c1d0c5855f95a8626a9d2c28131d29ad8bf5e132b744c569325091ab332cee5144e93155a8b2b08d728ab4a5675b5f832e2e63d6c729f263d0d1e5ec8ecac4ae8294a3ac72222ad2ba0a528eace6e6b14652d1e27b1d9b92b1474b63aa628e5250c5fcdc5fd3d57212be55a52252e52c294cd62654d2f51c72d062a4d63a1dcadafc9c9933d28654eb67527aa18bd54659455f8b354eb73b)
(br 137
(k 8 15 0x183290ad608f28f09715e5224ca515a9ecd49a8de45d574192f2b4e9554ed21092a89619d93b8bacf3547acc9b89928e5224ca52c48ca2a88a6a9114a894e894aae8bd6c51b2c3148d359974b1355794a7b47b9451a568b9ca4ac8b9966e242728ba4d56a6b14a509ed1e394ada9628cf69da9e5acd4649632b4ea54515554e85aa744e9225aacca893a50a566a277614a64208f9aab447ac4a52529da8dca2529d1dc4a53ab70ad2955f45d572254f4e922831215b9fcab86e90a5e568120a4d4eaa68e555d1720a94d9eb615ab3a9f3554696171b5951c1d9d3755c41d3e56c7)
(k 8 12 0x2961eeb6bf0d72b29659996276e60eeb3252a2a76bfad8a2a3b4b2b2a2d6e6e17e4aa7656c519627a9d5986b9588f2758a125672851d58d45afa349d96656483658bf2c2cbb989da8ab3276bfad8d7d9d57161b3aafbd28a8e9ae57350b355ab65daae4d6928e9494f6b218ab3caccb2b27ca92c0d6c59d7e58d8539a29455cc4eafccb56e77190b3b9556578493e4a159c2752a9e92f2b2524098f5b0ba9a89d4094aab41855b94275564ba05965ec5d224b50aca3aad35d2ccb15a44aad1e2b7191061c48d4991ead15d5172ab491b2b2c2a2cf56743)))))))
(br 87
(br 93
(k 6 11 0x14d4a494a2b4509f9a9928acec4d543398a914a50accf99c86b4acb34f84acae3a50e622fcb39dc5c5f83d8e68d26e9f598ab4a50727)
(br 85
(k 5 8 0x8f58b4450d1e41b0441a8a9da3a98afc50e4e6a982838e92dd0623aa7d9ce94c57f2b)
(k 8 16 0xe545c4dd4383a7c8b93e396f67b0ae479aa3949f3d935314d74b1524f9ca354b6254d145ce535d6c8c8e244d8a3144ba58899aeb61ac5f41c8f29cf635483a7c4f9275b089b253a2b7136a94f3051e7b14d6a8c93153b2b41c0c55c47d2d5b2d8445aa94a6e9f15b6aa4cd626ad120aa0cdc9ab543588daea0b292328f3d92b52c9908d39cdc259134dcf68f297298e89aafd3d16c68a7a6b4ac9e97e3588d4f69657d43ad8c550e571717b3d93da58d595c74585391176098a5fdacf626529958f94a6b71915f3da56adc568a5446ad0ca99891956c9a93531c5c1beb23566a3554b139d86c8dea3a22990c5354f62da344dda26aa94948c13466e9f93acc4a4d63da767289539464a7e6a4ee42354bf56d4b26b3b1aa7b8184cb444d62693b5566a3)))
(br 82
(br 85
(k 7 12 0x59cbc3f96e54d044bd07a991a51cd4a184ea34e59a8b1e353f54c5c469525f9aa2d4b71fc8d29e2faa63e27aa92362e31c54afe071d2863f96e4849ec74a8c7d5331176598b6aa49c9cb358b872a349e97ea8a7e96aa4b79085daa45da34b78ecec9e9aa5f8bf3991e4189d2a69aa4271234a0a6a8eaa5962431d12b3523a90cf6562fc5fa0d7727)
(br 93
(k 7 14 0x50436495ab7734b66a2de834d0ca4bd4d6393b0513a72ac658c82a74e5b388119c40d8ce54fd427cc5c9a96a42aa24ad174ea5b0f20aa696359cf98bc741cccb82951a69433162e4b61f3123ead8bac7c63d6ea626b513968a485539b9354e8cb2fabf2228ea1e512b69bc16be50d313e44ec3ca18bc9c3952d1968a4b5531ca96d15026a91f1671749d3b3b)
(br 81
(k 7 11 0x49c6ac4c4146392e261dd674b1329a9ca90a0613b0526475599eca2a3a9893144d1d548a9a189d5151d9a91d468752664ecb1a24857e648b19ee96a3c5fa055223f394f5214751a44d6e1aa3653b134b4479ab214766a32e4f3b)
(br 89
(k 8 14 0xbf314d51aa2dd6c6398a6a881354b6354c53dd2c4d4a9234ee4167a56b2c9ea5a27e6b2b152a198a2366a32d174ad2d878d52fcc518a2dd6c9ed2d2b08d3ba569e95acb8995b32d4b4ae3f450d589a6e8faf61ef8b5dc3dc4e9631d45659454dcc7356571d1aaa196e17e95a458a24d3727a8f20553312b6828ea4aebe4bd4526a65d6c4dcee4fd2caf9332bb58a2a7b2bc186ad6ca2cac418ee4fb2ea631cd527a9d13d4ec144e98e629aa5fa641e58e9b93a753dc9c9f90a5aaa62a7514fd2d4094554d634b51e1a33d4e5274b493c5c62a7a5f93568c4d1f4e89ca75ab3b)
(k 7 13 0x2fc8e97b56d4b31c828f62da7e269309f2d429a4473a289729c2456256a7d02263132628ea269727d8e1550525c34a7c4f882c7d1345ee24b7169ed145393f3b13f274e93b4d4c549c5fa3a486762fe63710a99ca42729a44d64e9dd6c8e89d82a2e44ede4293e44c739dd151ecb)))))
(br 72
(br 142
(k 7 13 0x204ee31cc24acf993a222051a1a34520468a3d3eb304098eb340cf6a5a4c52d7ea317e2a48d8b88d2a53b8f8c72fcc19385f98e6ad4453d7f3f13536b0606152c72d44d69674a42c124e388fe46952bf95aac4c93e47d1749c54b1c49ea27b92760df556132c723ca8a06c21a43fa047ca7e60a64558e640a343e62e9327e8acb1351533f305564d4f99393f3062ebb)
(br 152
(k 6 13 0x2accb0ada7677126bf4ad6653d965db144ad825893e27d962c49f5d899518f717ee52e6416b2c155c9c7c90f44d326ad445365644d5aa7d0c2ed138287ba64b1a68aba868124d1f44e82a9)
(k 8 13 0x4eb04c52fc40a6e2835d456561a35928cb64dc5ac45471056297e813da644787323d825fac413b5b13b2b3b94347a6e26a9d6093768a7c729194e9354456109d2c6b3192b5825d54352d2f485a2234a9634a4939ada3e9bd657e4453552d21242d135488a6ac11414d5668fafe56ab2c64d57558cf220cbf2349f112d515479a889527d821ecb123e205065faac8b9f28d1669f4eaec9ca2a4555551562274a3121408eaab152b111558a4251a7e6a47c7527c8aa643aac67b93ab1a09411573507f558751fd324f91b5d88b2c24e72a235918a5f9119b9354453a40a344798a5fac44453a11f5b4ec4d53a9bcad8a68a7d662754d4449da82a6a22990775991eb108ca3c8159952275629f658b52a482a22a58ae56c68d2c629ed3a40accbf0a63b9669f1024d56131d3a2c54d2668acb498b32c42b676cb1329dafd4713)))
(br 142
(k 7 14 0x88a6425d1a9513249adc6896e9f126b516aa3103498d12c23b9a2346f67b0d54a91a254f74c93f2b31689aee93d2cabae66892d58ec33b598d531d462d4478b540d84c71465396b4565868acc54a3e8ba4ecb2427492b2b558c74d52b1264a9564fa77172ea60c9d767d)
(k 8 16 0x16e19c772dd325092a2d53e4f4bf3446a96eb08d59e97e68dacf609da0a64a0cdd171278b94145d299bd8c4e6b2a88c5a0d9c58682a6d7c53517b59293dd5e562b319314d512abf12e4c93ed19dacc2dd3e3da4c3456e5a8bf3d8c91eed512fcdafe76a32d63da76444972651a0fe935a8a2a047f2648f24d6224cb35089a9a29098f6b24d3b51b2c0d1ad8f6b70adca56a9f49827592a92d4253355aa4ca7a3c4153b1ec5354a7d962345ba4c9713aa2a6e9f28a5ad5955cf655cb5d1539ad95955e771918e235962a48d6893b8c9dc3d877ada969d88d1047765d848ba5252e6a57d574de9b2b5989dadca5a76b116a5bb544a966a5b1c13f35b59269db2d467d))))))
(br 149
(br 97
(br 131
(k 8 15 0x1214752d1334515e252774b895438912eca12bc658eea545b145a94a4b9222752954e3e2744ac3d2db3889ab29d3e840a1c40c4c9ba52a9ceca0aa69ba53595094513a56c3c5693a91318a2c3c74a3e2ad43394b4e2514c94e52913b5962cd4368359767317652a741b4918aa42ab459454a4733b8732ad2a22d035150f485028d0c5a28b5486520de2f90e8b25c56a4443aed0231444c8745902a116a529767d4e90355a6c55a8a274ab5152a484a2cb50343)
(br 143
(br 165
(k 6 10 0x14ab2b1210f830fe43aaefe2e74154c3b941439455fe0ca9a8acfbac9c52966a98514868a9493ac52e2a697d4e84c9c45295a7f639394b5215595d506a7510fe3248133d0e2cd2f43)
(k 8 14 0x1755a45dd44b9ad64a6b69d90d31e9f392a29da9f211ca484a7ce516232b6aa36754d4f3991931490db5515dd14544c5a797f5368b2d0c7a89310bf86a5263d3e7231e5a4a6424844ee6a50efa4ed4a7329ea3a76ad8c5c1947b9a2ca1a76bba2e1cb4919558b54ea1a16ab4a747490e5fc34c74a672544749637f29a9db942946e288be94a5ba2ce52ce7739a294d4354526b5396d8c5094a4c8a3a768aa6b7d4e8bf484459354edf5564753551ce91325053543d652163855c449aa8ea0dac67a8ea495da0dd45dd0ea656d4f1839da8f7f13243942399777550e8b27129486b2107592d4a126a22eb2ad4394d2a6a2cd52159ca9a8a4d61a4d53b594a8b329aa9a742cc979dd14438993f92e1cc9759ca5630f))
(br 135
(k 8 13 0x1968b25c5295a83276ac93b49d59be8a5d8502638b7868a6d5d4b949ac2ce92a5a86103352b2a6a64a5639515361a4d42453645a050da98b1a969125c52a2e8a2b4b594b3c2989712e37a2ccf5995f52c31eb2730f6b714db5abea5945b3a2ca2a525a8c1508814a55a8735867a2ca2a5297658571325b9295095a6b41e0c275291028b359964a4814d91325c4aa6d6a1029b20d4a1326b20d6e28aa9a04a1a7498ca55a7f1622355a4a47b5084759c5f2ce2fa1c4ed4549d2a7b4e840a52a12944a5024694a9d4188b5452d0819da526384ea528691d4f438ffaf1314350e4328a1ae8698a1a22c815097d36bb)
(br 129
(k 8 15 0x505114750d48420513475663e89bc4d1150875534cf21e1a4dd1147421d6a4893b0d3894731cd4afaae2acfa16212287569ac772fece50458d144ed7cacb2eadcdcadd5caca4258d1d67192cea7a8e16681b086cd35972775b167479b93b534990fc53706735768a13b39acc5094a8b25d3ac5031c9d56a1cab359374344cd14a8a32ab10dafa5fab28a9bd6d7e1ac9714a56a2cee7f15a5286b1fce629473a28a12961a1ac4592eb3558972ad0217c509acada8eb34ea344369e274ab31e5e0fc8d9b863d658313a4ef072f14b1f91b3755cd6435370922f8eaa893b2f13acbd5cfe434a2a1b4f55c8aa2286cdeb65150d2fa4868a2661b9121a5593a8d132a7a76a2d768e9b)
(br 147
(br 155
(k 6 10 0x2b2cf22a8695396a6459942ab1454f6b2436a6f92be54d9e55cd44a8772ff762af425bc74564b18ca3a60ccf90cec65ccf5994341)
(br 169
(k 7 12 0x2c6cf106bb56c5150e5050659e0c2ed06398fe2f346c4a42b4a82a58cf12287106c74842e1fc5f9711628a63862a84ae8bc190d57c56a1ca2c5d3b5d8bb3f88b162bbad9dcc188bada8ebf0992ae2222e262fd114d54786a434f)
(k 8 13 0x1624d94a4cb14969b290ba4458995aacca7d0c529324d6a24d69e2b2995fc5add4b2ab361a5959a188aafb5f60ccf14b5aa668f0d08cd0cc5a0a2a4ee6a9e89eaccaca96c550ec25654710e8bcd61a9d2426bd975fcada8ebf5992150915486624f51947521a18952fe4a90f4b28ebf4861a6bd7f2fc7d296a3c3451e9f43b0aac4d9925954a14facd24b2d2e221811f5674b0c1bead7438e850ba5135653d21b4b9a84d9677f53e8e21d4b2c6a18b3a5c5ca1c751328719a0b1c8c8a597fa1d662e53d6b45cab33e6a265572c2bad2d4f32ebfa9f438e9596e4b9ab2ab33c31516bda9783a394f51d4ba085ad7677073204eead99ea3dccaeb0a5f8e917f9f51ec29c8812ac732eeff8350e7745)))
(k 8 14 0x18b1117667cd49aa9aa515f46936a196a2349b50d4a2c4a59a9294dc9d62d644d98b314ec5093a319353f9592b35f09d5994286db51a2b35f157ac9936d292accd536276812769d23b3762c544a4b140860c64c5162b1aaea5d0eb24a5599a89952862a87590ba9e97e58a96725b49bb162b452cea795fc191551521cb89dd3d67ad8afe0d5bc387f56eae243672b74f2ce1dcaf25e9e59d4f15e7c4e88721ab6484ff57d59354753b26eaba9e2af594a5cb4504ed9cc57294f56e1a59d3755d664a4992958f3925321bd94f57c9babf9f1579ca4216641b14b7c195c5eeceaf92d4851713a94d5f566b2aeb3a9e4a4c755c74a1b4f9ca2a18f6753d5796d6c2af315688158857ca32d4854a7f458b6a6d512caa6b14b3a9f3526a4d5cb4519eadcb494c869713))))))
(br 85
(br 82
(k 7 14 0x20c5fc0c25b3550ca242a0f1f1f2a3c84a9966a1c5c4868aaf2a259945418a2a44d917ea92d60611a91364b5286a99f8469370328707908b350e5b1d2069fa5a4e63e47d0390859ce62f3b23a2ce420febf31e062a63e8bcc41023e91a9b0bfc88b2469ed6632c5f93665d8c219ee2363eb312a90d4ce64849521e86274853645f90a911fc8ec850727)
(br 87
(k 6 12 0x2fc9396e9a89aafec67322226d19ac90726e8e5666b03252564960d6aea626d244d988888b068e24f7328a6cd666a5ba0c9aa8e8b9472de4e45d3649d064760f43)
(br 147
(k 8 19 0x23e1fd7e658bf32ec6732b260a323891a2045f98e8518268a36f61d4851c48da59594fcbf344b618e609ef4b25460afd213d8951445892b3b48516344c715c60bdc3191b1f3997f65c68cdd3eb31151453b4856623ebf31ce63f93f532b24091d3e6424751f2cd2a3954558d0c98a6a8a9ca42881585397b854c744e9a2814aa42830f9a186b8f9963045717cc727d66418a1d2c59907212563a7d0aca147d122222bf2dc9f4296352cf613abf31cd12dc9f408fb9128217e2fd2e2215188a6a8bd2ee63dec75d0b74ea356621a5097c9f0ce2393eb310d973dc7f3989d4c47d285062cd3128e9507f27e228bac521a993d2548cac6869b11f0feb1aa6bf142cb3985d1824763e659375919681a18284279323f631cc60aed0687)
(k 8 15 0x17f0341d1716359906565194d68aa5885254b5102acd146d356060c719232a19c43aa34a99f8711fc609328d8a83f9536b51d59206420b74d6feb4a2246b043f96eb51ee908974aaa4fa2cc8318758d514b58e3556a4357f0341d174d87f58c9fabe29c7fb38c73ea1b032d6aca6a40d0c489528343c74548a9438b9ab335206265067f099a89599aa867123a90a7ea94888ad8cb3151a397f0328a9cc5d3731))))
(br 101
(br 137
(k 8 14 0x2756256a2c529213eacc5495a59a5c2844c9224eac4a92b516244469f47b077b3aa6ab9cc52aa654c7b19d028b599452742d533294d84c94a2951b672a74f4bbdc5992e234c5528a7a9aa9234fa53d2f57d361514592f672a74f7b854a2c97abeb315a54966972be0c408f62c2a9a0450ca50d214914d852a0421d02852453e192a92b440ad52ecf1164b93e6383da044314c396524093a0325ec74d9225154d5ac633e8a12c4e626c4ca5c9f22c318e7ab3dc4db3ea67f)
(k 8 12 0x1427328a94d0d5328a22f45408998689963858d8c63d0c94bdca1aa7174dcc44ed475889d33c39ac459a7e6a435611335388a8257cf71fc8358c9da8343162a597e90d4d3616a5895a2048fa74c75313a509cc2053a4f94256a0d4343c9c94945408b5868b521ab9a9ce60faa92b49f418731324fa04c71f5662429e90f27a1c7445e8a28a63a1a8b26c9f9388eaa48d23b632d6a989954cee10a993d93f272a64eced6631c87a3f451274e98e8683f534872668b7318a4ee6a5151a1336b1ed3b93acc4d4c5a2a622cc8baecf747e4f533986397c6725ca727c4b8c74394e7323a9391f9d94e4face8624493891a28ae244cb0d2a6122bb3168a7315287a42315228111726487a2a7506a5))
(br 93
(br 161
(k 7 11 0x45c86a44a7abc83a4296c7443a8220d6352d7f8bc9c2968a2947cd6450a33419391729ea0adab297d3e551acc9e3b8315e2050e21e9b41d3e21d4e57c8ed348713683c5ce653c6aa2f3125b1d2828bc9d0622f274c51d59dac4f94e598c1183614e86498c4319227db2ae9cc64a7452a3a81a289b14c732428123a4da0e53a7cb36aa533b10e4da9e4849145e6226d2145d1f9d84da1cd7c5d414ee4f53)
(br 169
(k 8 13 0x10d484a0c7d1728a5aa421ab4d33c878fa2e4e53629af745d23310a89cd2925a81275174d89ca5a7330eb325a7bc8490a8b1f45d4b3b09ac4521af85fd162e2428b27e7622e4ed17398c6772fc3993eb320d2212b1126a96aba879358aa435f10f4354b9aa82cf1315892a0deb34c57f1722a8ba433b4d9754444e9aa609dc4eafc868fa98a6c5894a4e860a749f3b9cc4087d528c74d95a18a3f2b4c14ea0d0f27)
(br 65
(k 7 14 0x4742a4a543c9c86902578f745e629398c8ba0e18e8733e4f6b22e83a4e47527d39152fa8ca2a72d152d49f16639ecaf9694f4e54c45494b274399e5151d0ad8bf35475414389ecd54167c9ed621a872bd3149cc64c51d09d43c9cf77311721e8ba968a18a3ed3c52cfca6d9d0745e3a2931128aa4a7b1718e5ae8b1d18f4193e0c4091d4691722f1d4c44349d8bc9d4ab3)
(br 89
(k 7 12 0x136cf2b243d51af98cf92d65cd1543ebf352328fd04afab6a5b66506c71726aa08b12969b8b9355794d18a4e6d627cf71752d149a8acc652143cb1c5d3645d5e43c4ec7c9cc5d4b3b1221aa94ac46aa0494a7d365ac8b9ed3b52cc42b8e64089f2347b18c63d7c399aa40cee4e2ea566d6afaaeb1c9d158b89da963f1d)
(k 8 15 0x29c102f741d4e5a47f2d64e8718a49e1a28b1798a6c21b695ecda6ca8aaf26e6a9314093a86a4459e3a47531b88af10747e8b1d4c69a3e5355051d4c6be49c4851943d3626e3a5791f4754b451224854a4091f43d2a62cc559d314fb5449e428c9458ea1f611194764f379d83e53b5293b2713b1f09d93a3a579ac06a6090a9d13b4658a9f93a3a4ed27529dc8ea6a8c8fea743896c748e96b86bdc4ed4b1f0e5a293b4c67317019a6cbfaf91d13b7d584d59d8778b89aa74a513a5894a7743c9ec673)))))
(br 89
(br 82
(k 8 15 0xcf29a4cc0ca6a6b0f14767947a6c8446952b194d264e71f0c57b855364ad27e731728e25b0d47d1122286a3f355059e2be6793f35504ea4447d4c8bf4d53d0c57b92a5f963458bc9c57d3f2ba8e5385f9cc817b95f1d49993a3e15246e0d4729c399025fbdc3a87d4cc9d1fb59675368249e2f1d25e49d17b196b9bace506a6af93e18a731a2812829aa75ee1d448e24488b645945212b85491a7720c9f077354814288154a6d9e33d171b24094463e2422d8e8513a9fadc4c4b49a98a5fd1502152811394892154b149ca8ebf8681447545cf25f867b311f3b85b51d5b4d9176b22e22e3f5323e7b639ab312268b93754c4347c62a9ce6293214e5aa28e8f94f1d4d489a432d408adc4d1747d3b3b)
(br 87
(k 7 13 0x37a548b0eb0d4a426d42304a13a89b274a13db543953638a324ee4e4751949e8e47454c4d1714151d1d6a91d9ba1a4ec9cde4652788a64265aa51d35949474d61a51d7e26e949d58221a4ea444ea52e962a34ad87b1f4d626406c58d1284994e66e1ad454dce635473948c5344d524f3786893b453a9f)
(br 77
(k 8 15 0x8bd5c8ba5e566bf8318a4348135529af83dca6ae8b93997d6ca0a522fcc58b929abbdc638469ab59252814450a242814888154b3ca986310299232431335b0d5aeb3e221598ad24446bb394f4589f2acd162e12b5d15f3996b54d5faec4caea8b1728a28b833dccfaec6682153add7c5147d2c6b7170952f8de4fb3e6a2649d204d513a6ae2c3a87b4c96ec722a88a422657f53a3c9c9ba526897e4e5216a89d4a4d122ebf12193b542e89727cc54090f062726898a8d2dc6888b9ad7e814a422c978a9914ea725ab56b64dc45d4c9a903293559e4de8f3b1322148b2a59e5f8e628aa9b3cbf408812dc88902ada8e996381cd62e52d44c962a9948a12045aa65ab3116e28e996389927c433dce62536d2fcc734502265ab1d)
(br 72
(k 7 14 0x41916810bf9a8a188a3452e22a091128a8a945ec8e488e946d28f57aca6433d02204ee304bf39ac4a089d9a937679824d5a29f13e58941282b1c688d27d4d2c458d04aa2229f10238941938c58ca64a6a6a88a346297eb1acc4c2649fa98a0b3cbf17e67d4d02204996395931cbf1329f86cc40e73731c5ac3441a3e49ca94657e639a2814c8732050d468a74dcd143468a053f1d)
(k 8 14 0x25c8d142810de40a2c4a93aaf87bab8c7346a64bd174ec93d4d5fc195c9ba5e8ba760ee3f27cc3adece50559af8a6a838312cb0a6e8bcec2de7757d59ac4d4d1316ce234812dc4b92c7bb19414a535566a645d29abbdca68b64589dd342de775711b4b09bceeb257e9b8335921144aca9aa9e0cae20c770ac5b22c2d8f62f2524c89f2c48d0f92927217ebca5dfc77d3881639ac1eefe178ee57ad9354a5ee10a7b20c9f67854902951528d22693a7614456214d63da645aa7e3a7d)))))
(br 77
(br 129
(k 7 11 0x265aab51214dd45588f728a9bd1d5b46b14435379094756e8ac915e54898a444890aaf21aa910d54a958a2924ca72d55aa7c50c4e9f457c35316488e93263034d163b8310d8e94a989ec1cc81a29219b93b3b62a9c8ea8a53d4506920e8b1d2ae359452754e456b73b629d21fd4f514b4831a9ca546c761a2654598afccda5e4bf0628ea5a28ab84392e5e3d9fc569ad478e9471ee62c7)
(k 8 14 0x2a9027f14a4c93eb51325a98e64aa44c96a67899274a964abc11b4f55dee22eb6b718e5799349d3e2775752cb5abf83359733649ad74638a92d53e4316e639aeb62749bd749ba34a784fceeae737b8b1252a92959e132a9132a5252b1162529529f3fb1433d623556a3dd6e63833c7f94aa457ac4b529455d8356cd67badd8a2dc6aad61a7d1024eaa6948814a59e28b154b521275924d4b72d4a963ba41ab577b8b722f4554d293544f95ec910294afc22ed6a9b1eb6152c7099204735292958afcfe2944bd8e4ee52a9252b11aa94abd9f311521928b2a55e106af272b513294952c5152c94f8811b44f902832644f932b518aa5102a9638628ee4f9026b3dd6ea1))
(k 7 11 0x48952649829f4c48693e2055214e9156c74276c553a944e4da51e4215d222d26d2449dab3219b86d28f212461a344358a953b24326a29aafca3a3a4fd4757676c5a2abc6397e4f89f0c52fe8a86a9e3a51443922c7988c504ccc4fe539aa4e95b29e8abf5286494b0d242a2b549d12f7b9456794553e2c539cd5e83)))))))
(br 157
(br 97
(br 139
(k 8 13 0xa12b4569454cc74728c5469334d29272a3b411432ff274655649cb2ac4f918b0515e8d47a6e4dc93a868caac6ad163c943466c684a3cbb591f250d27a0a3a4654349c5a95b1dbe8a9ade7495b1524e8a9cb4128af923250d5b93a66b2812428e84edb5364e58a25c8f234c526e865fd4328b5b93a94a28e6284bb408a52bd1e5051547d2f2b7274eb242ed1f4e84d95a555644daac9ca76de2b71552d219b96f56d7327359b08a130450fb6b11831929660d245fb645dab6c915a2bd6367a3e5d891364c1add668b35)
(br 129
(k 7 13 0x4dd46a2cd49a94a9b28ac528a4096f4ecbc23ea69bcc49791a25f59628ab93a55dbcaba8eadcdc4e6b7535166b1513a839314784e91f6f51d365992d4c69f0f2ae40ace234c55449b5844daad53a78acd852f55d8351e6f2130e55eda51c81b088d4d49b5596751e8b1d12d4789ad853a59d4f558c95644d9674715e5189d4dabf5b9b8bdcdc59887672cec5a2659b3c9b8b3b3d1cb3a929a936afd6e8b19)
(br 144
(k 7 11 0x5894a0ba5a9ad2a45a3d2915750cb6d86de59d4f36f57c19594a59e81059d4d0232d4f948cb53c59d0d1f0f2a2a195d9b97353cbfa99192fe8a9495155c7c8f8a2a7a5d99f6115e47d836b177579b8b0d1459c755d4f68727)
(k 8 14 0x6f5ac1be524ed645156281294459964a5370f137515715255d458a8d14ee516ce54543a9c7c26ccb458ee22c77a488b1deba30667cdd43bdaa72715ba2aa628a6c9468b54e3e54d452762627561515538785196b1343e5a4755b2fca2aa71f938916acb3dbd5b196205370f49ca9acf1f72cd44a63e5ec94a8a8b25296d4e1e5ec4797e4da2c94ac2a29dd5393be49493a4b54522a96d7d379a92d4bcaca6b6f33d5ba98a4d15532a7091f250e931919ea39f29ac764e2449752c5ad39939dc9cafc478b745ab49ba52a2c663e60c96dbd4747c5167a8c9cc276268fca4aca967ca9247ea68128621a8e8fa3e1eb3))))
(br 93
(br 81
(k 6 10 0x9b29c26e433718b526122865bd254a4d63b1f23a1dd364fd1f52c1c192772cd368492f4b54b0f27e3b9f228a94a6e771973f548774a83baa6cb4f86f11a52afc6a9dc3e93d52a7d6727)
(br 161
(k 7 12 0x6ac3d1f49c9a9cb0710f41c84a3aa72acaf31dec4760e4b61e5fc55e433732e4e9f11d83d9c8492f21297a5aa7878cb9394f8fd4c4e60e65839903452744395ed554d374dc5c314d54d8a557847233374f8abd84abc653d8b82f94e81274d587a3eb3)
(k 8 15 0x31643371358ec1c4589d22cee9f921658bf3945ae2a8ecd66f2726b0f1ca31642275f31f24e1b5452d5ca47df268c9ba6e2e1969bc9c849231f1cb071371731d8c8aa12659194249d2b29a94a4e91940d144850258b56e610252ab2566e7212435d15923aa5b0d248aa3ab1915476e7359b8a4c6509ad89ad854513acb1aa4092f4ed9c9aac26a8b54bd354ed6c9aa33378b98b161409354e9ab731026ad6e1e053cdd024ea442a527a48bf62a951d8facc87a2e32e1217c771bc9f4890f45d362629123e65c244de4e8ba6cc647c8f90f53e2c9b8c58fdcc62d1f93b2c65a6e87a2e9b3992f56c426c2659579b909adc9cb6a4f1729a97c7d6753)))
(br 101
(br 169
(k 7 14 0x72a4257e6a55d4f3df060bc570e6a7abe17ebd770ee17acede2d4b30e659dec4d6cea7a5ea31674b67c4c2aef6a59835bccf90a631741c4855152e264fc54a6aa498b215297b1535150e131f316a195535f7350d9e8fab727)
(br 161
(k 7 13 0x4e5270a34f9664d6268f9354edbc96a4e44d1749d1e2f64f94a84c3d1715a5ac4ca3c9d036123e51d612937d93aac9a8c190a5e8fa4f2909f2ceae28d61b38a32ce1e5ecb3978a5464ad14a8c95ab38f84653dc3a1eab9cc8f89b27f077b2c256e4e2e4857b2b3495764f45)
(k 8 13 0x8ca5e83a4eab26a9d21e93d1487947838878f893c7c93b94f939d8c5899252a2e45c48aa49f9a96f21e295225a8f747efb354e8e54842a6425acd652464b8abab3b445a939535623154b2110282a9aac94ae514db6ae6b39ee5fd4d8f99f35a28d10fae51632119e57edf35b0c4c8e9215ed362ad290ab528fa48db489a5e2963f7b549612745696b450a98fa0eaba897923d1f8c85154b1f14b0f2523dd1fa291927d3b139a8c9d152907d296929fa6aa9161c9ae72128e4d6b69f93a8c40961466b22c4cf9aa1215f9aac3131a2b0c74fa235352c451d1f93aac44e328f26a9d22656d1f93a0522155734153d2423465a2da82d8489a4e77344ada2a048ba4e45d273b91749e7a8f1136892744d173b853cbd2d4d67a9d24256a2e93aad4ab3)))
(br 137
(br 81
(k 8 13 0x11a4f94b6f56d1f11f52ad4aba2a22a7d358777b89d20529ada3eb123e20529adadc489153c89b7b8a522b35969512a43e8e652cd56a54c39cdc368ae4fa044dca48f5993514b454a55ecf13a5889d579521ac3bd9d4347da214aaf908a91cc9b2944fabe6ac916e298ee4d92f819675750354d662dc4f54558c66421b49094f9ca8a515398aabd1d9ab542a53547aaa9880e63d8beae97acc90aa69aa3c4d9529acc6de575534d6b611a4ca4425a963ebf)
(br 89
(k 8 15 0xb7232c526a9d14155da262ca4812da8a881564b7aba82d52524e85d6a8d5345022042dce66a9026b13a409aa2869bd5d8a9b14a409826296e8b2194354c688a572aa72f2aaaea86a9c5c4b897358a9314b74585291c72decb73dd5caf83252b5951466b25649f2beb19a8d910221a2ca528a9491e2c49f9ba86566cf19629530af3714a9d2b29aca4474862ba05a21a2a98ba40d643dadb35295aa23c3b121529ec3781fa6c3b398f6586be978bd7f6f0ee3d92d4244296b452b29ad4ce66aa521e52d42551478794249a94b2d2829ad4502cf1aa40a524b4afcd60635484a046898a6a90d03d591716f5d25aa8a2f35c992d165a2cd484ca44d53a949ab3945d6c679aa5b943123a11b4a8a651d68840a4447916a5568d9a449ca957f1f)
(k 7 14 0xa956c6494a324a5dbabc2988f6091962a7c629a23788d344d59a81ae429aa2ca1b44adaa5921374a5525aafa22cb52be2ac511657952c90b53ea86d14f9032635326a8b8c5aa93545d1e98bdc989168baa75b5f87d2bb4326e4dc62d5f062be8b27def211eeadcd56e0a190aa42536d60ce95055248ac445cb9cd55252b149a93e8babd9e9b)))
(br 85
(k 6 9 0x9b4d49ac5c6a9a22c535608a526c6b5bca75fc8450d6a5997d51d3560826cbb7d204a54d57f1d162598aca6a6b2de572cea75f8af4758319)
(k 8 15 0x8f11e9f26ea28c13151eaf13aa991d83919b3862c85199ba9c24291988a928aa78e89bc849ad155ebf08aa335b20ea7a6e8b0994751e3dd029baa4a56293547490b556a27b3509d23e9e1e93745ab6c5344c9578103532769ea19219bb1454c9da789da19219bb254e55d37117485625aa0e2d66e6b23a9bbdc4b5029aa324dc81909458ea9c56662272b13966a4d62e8cd6d7e9b2de23a4e902a93148ed7c8e94757c66ce2bc455199aa5a9b25b5fad89d2b25893a40d84629a34512129509476aea0b56864d49ac545f9a3210bf4d89f57c666eb30a523566484af2956220e53d1452962475668f6784dac4469369aacc4da6ab56a857a9c8ca3a1e49d589523448b57a6d922353514fa8ada9ac7448899578d5264b323d371904db24952a51a52c857ea3))))))
(br 161
(br 97
(br 131
(k 5 6 0x389174d9b45d9566325a8b9372ae422ad0f2cf2d9aa5412b2d9aa2e14a9b2ec5aaae4281)
(br 147
(k 8 17 0x32c8eaec94a5f4b11e41a966592123b0d31e3cb9a9e4a5024a894a0482a56424a52f51d410752de52a08edca0ec55a9e83136a59568f7cdec5582375ebbab610647aaf2687b942ea5456d1ef9ac9921f23ab9495528cb17655a0c9b0acab5225a8f28f40c5c1424ea0d762526b2eeb62828ea3e9618c409ac832dcad8c635a3c53d76ada1c544f91d55a5a917529fd360fe43a6ca38ba21d028355b1c5093a56a9e4a4c710994adc23a9e8710e2447947b3c47d1c64ca08bf2e478bb9b9fd3623d37176ad0e5425365de5c20d7761ad99747d4f26cbd9468f55890a04a8b9597530e623d964f4cbada961d47d2048d2329e9cc56a329ea3e8327a8ca3d560fa671bccf2a694956476d74707d3391e37d6d36b3)
(br 143
(k 6 11 0x2ecab22e63d2c31d535d9374853955dccb5945ad89d2c57655c64395126587f4d4b72a663967bb4665a59459b2cb5a2a1e31cb39cab45d8ab29745c7841aac41aed8e5bcab10f41aeea74f)
(br 135
(k 7 13 0x4d52d1394b6c28f22e9d12db0c349793d8b8ad53f36c5d14b398e2c2a7d9d976b0f9565356392d4090545d1e25f5323297b1c2755a5296b1732882c84484a39acb459cbc67c5eda13b17ab8b12b4b511eb30819a932c711f1748a6c2746d206a6204c64d52f63a2e21a7ca947c94a8141aec9a9595366231ccb2c256ace5f4b)
(k 8 12 0x6ad6f25f7b18ea3193a796fb589aa53212533925e94c26f69b14a868e5253214093d59b2c97a52a28a396a735b21a2064257c4f59dca584ad4f5662ef295358f4b14d4f51d4a959b29ca4deaa2c62ce972f137314dd4a26c264b194ab494a6f1926297cf4274974da9646561c99194f6ce1769b50c268a4f455f562d6f69b063e5d36b0ae631e7b4b19e23c833faacab936bb909ab55d7b356b190d28af931ef69b1ab5eeb29a94aab163425451435994886dccad9a8a52eeb9b07599bd2c3e4a14daee7317)))))
(br 101
(br 147
(k 8 19 0x1412fa416ca14761a0e3c598e77710f2f1674708f21e2e21d3fb318e8685f50dbfa9f8f4bc6f51728b2f5a486ddefac9dec2ed2eb22a44cad443ab494a8ab140917475416489b13291a398c4fc9f94a1a4a52f47456d668a2cb8f11d40df4c92fa82a5e8ed6448d1cc64344f45d3f252a3a7ca394ac70de6c4d9464f90e1635932458a044d92347318a327c8710fab2ef4b22eaed6f663310fac8a1b2afa594a2d665e2ec8f5ec74ace0a31e8e5f63aa0dacb997344905a78a35694132456a84ea45d47137055072632498a430509b90cbc90d1d41be85154a438ad4dc1541a8d4c8490e528872949e5f54713643a0482a94ca23a813335920a8e8caa5d7882a6c872b2a507f4094aa3c76da2a32f089aca94b116a528eb1d48867c5c40a8f5d54c52d2682ab)
(k 8 16 0x4b4908c787cbc9e8d126cad2cb3d9789b2b66b171024169e56c7c9ea7253cad15a54937179491fa09592caa2ca48bd04c913658c9b53d52a597c249e8c7a7a5e1cccf3dc23d362ad4b3d10e4894a4dab62f31067ba98264d671d61228af964c759f92918e59cb452da252d5a28e9f3f8fc74a788129a8ba9496a5297a9e24632c509945d2e23f121f50298b255227299234691cca525e9114a0fb972bf6768d841473548c6452cf5662b3614653d2a42267aa1608e94a51d29e439224da64516c24bd124be9e8125e4d68aa55a8b0a7aa927d170b5a2b444c6735319eb8abe8b945a6a5321589451099493a45d024d53e63a1c31e629b1354c5029118e40a955b13))
(br 137
(br 165
(k 8 13 0xbea8a3c318c93898a6b11e35b3c1d55143cb6478a8abcd69f0d6c71a221ea8aa4a5628a9648a925c9111754b244a55252b159e0662f8eaa8a4c679a33515268b255e2a2a90ea50a52b5336b58e95bc4dd9eb79acc6ad63a6c505295a929504d5282d158857c754115f3564831ad6ad63a8c27522a0aae6798e6a86399c6399e87a3c6798e5fdd9374a4c13544094ac756929354c1282c7b092913c354c7b3db48ea6a9112757505a22944e98e6adb5575067ab3)
(br 173
(k 7 12 0x24497abef681a4c13d5709eabc65613e961465221bc6aa4d5eb31195996a588b32c52225e9357a8c544a514ab51229f0eaa8abd2614a54b24af2c4b5518af244552a48d15e48ab494982639aa2391f6115e48c653d5996c9e8a15f66218b2d21331a08c52dd3918a5bcc60a515394b66a49d3916f2d426520b38495396ebc96e5e5e9b)
(br 77
(br 181
(k 7 15 0x4e5315f496cbcc3adebcae28babf351a25b98b054742d4a18b98f8315e5a8a92bc9f6289f6496e25f0f544b7639946a98e24cd63f9174d52f6798725ed0c9f067b97d19eb2a7b3519f2f475050689f45d5316ec732db4408e65895e629356392164ba49a8878e46d2858a6a8af2d5a24758e911a29a92d86aa741)
(k 8 14 0x7f25e82a529325e8baa6cf3dc685695dce6d5b267b95d93e0c3f92643d394b55167897c9f067b88ba9b354151d3072f06db42a49f2bd8a5a86b6496e1ac9363994a9945275296289d6491d4d58ee9153678b56a9a24d58e9112743d9e33d6f3deee0eacf3de2e9787f0f272b3c49d39679ee33cf7e5ddd174bc9649d374bc93a6e9ca5ecf18e259fc94bdf3653c329233724247521a7a1f8f12990ddc2d4ea2946398ab5be943170b784a1f2f498d124e9cb1c84a7290a4c8ea5f6f12f5064e50672cf3df064bc4e4f24d5caa8b3c5a98e27d8a7f5bea77b))
(k 6 11 0x64abc45c3898b035790343d3e638639cd6e93122a095a28367544b72ced12b6c210291506325b5419eacc5b8d15896a16ed1464fa2c522344c92dd5ea3))))
(k 8 13 0x21b2f126b794e7baa2a59572115b2d09b56c4c94a41966ab638ad29d924bd83091924644d44dcbd5721a79210c990cd4a58cf5593717a2abc4f6b6a592f45c4352654eb6a5b1c52e428bb25361359089b8bb1cc155cc429d26244af5994629c6396653a4c23cc7a394f9b0c79e88bdf65f7b4d84f95e8f29c4f58e62a6c10e8f67a9aa3096bbac657936b3a588312d689aab5121689aab30c251e7a598930c251a0506c7147b68714648d4891953b05571d))))
(br 165
(br 137
(br 160
(k 7 13 0x25b6d10d9690994a624b531127293fd7c67ae2af95331f124f63a625398f8c7988a1204c994aa431e5a28b299cb1429ec754e5b5120ea7abe575517b86adcc4ea1a6ad9e725c4cf434c754e5b3527aa29115644d89d61b1cd1ae854dd49d0fe67b1cd59a88b0bd6327c2a4b13159e9b19ea330c25b61679ee8facea727)
(br 142
(k 7 12 0x2cd5519254cd4abcc49a8a52fcb3153ab4593d28cb5252a9c38b32a5824dd3128a6a89347cd55ea8c8486a522ce7a9b8b5305515166af718a5495f5b536a89458196d136c55458e545a24dd4531e6b2d)
(br 148
(k 8 14 0x49c6194657cd498a6cd38aac513651926a9262848d52e2b4e9ca36368a414d5ac95d34e51b1b453292d88857cd4a928aacb16739914628d8f57d1626d6626d3e2a4c59c9274b62231464aa69a2c3271424ecd44e9929b17ec512640992a9e28e53428fc84d0a0a4ecd4d125b1115262ce7327b1a11332757cc56185ae855f2645ab15364d464c855ee9082394f7425323255e16797153cbb567f22ebbd6e4e204c9549454c5554dc5174ebbab34f28a98ab2bf6293d1ca86cc6bf57)
(br 154
(k 8 15 0xe55d55d13ad91b28694d4e9aaf719256eb34505569f2e536debbab2434599869d356ce2fc5b6fab7a745fb1cd5b990d274d531eab3914615f6b18ea2dd62e2cca31b26b1467f2b35b8293d1fc599875baf8c52bd5f3a5111d2649537567c9c544b5305d20c13c9d2c7ac945649755ad4d18fa70c732cc94da7a5697e551374d997732eaa35495f33c7ba1b716ccc45b491498639ac4d9fca298e932ceacad76f8b959186354f387395512bd9e2a4e918ec12b2d5b88bfd4cacb56be28aa9a3cc7122d5a6c84549b2545370fa52b1d535159e302a8c356f54ebe324a914aa2b66e23a69b2d)
(k 7 10 0xaaab690d64ac9aa17ec52a63f3928a909895494514aacce58b371622a5926a8c993a6f3d1732fc9b98a7a3151f137319c95318a4da64cf18aa8dc54d126adac2b79975bea75f96c44b2aa647ccf2f75bac9459b9279e84db14a99c9672e62bca94dc3460aa254672a2d4e6305)))))
(br 101
(br 97
(k 6 10 0x121234c528b350ee5f835a8eb30a33fa8f0dbf8bdc345868b170f64591e3baceb6a7c9c628b39390d484b325b53a8c7c9a9354e8f9204b3949274bec20cb7326c97d861a59d172ce8b0f)
(k 8 14 0x87cbc83c852d2f64694f62c7c1f65267d6353e5e3f92922e87cbd364bea3091632ce5e3153526b7721c9b18a9aaeeb38b8c55444698aa8a4ca32ce3f1d23a28cc5544bf2b63e14f54a6a62a9456a9e9125e4342955b3b91ea7b1d2618cc751a6e1f3121a4d5494371e9f8876384f945bfa3f6b2c29e9323aa2e7b0f6ab1563d9613444c9de3a7d2828e99e15ab0dfd5baf95b8b8548a761242d12b5569114152c256626c871fc43956c9aef970febf08727d763f8c967a8e6309b21c7782a2e5589b19f9713e772fcc773156244c71f1224793eb9a128facea641482a2c55a3c414cfb58c65cea69b13255a4467932559f48f93e63a1a90a1d4727))
(k 7 11 0x63ab35b0afadd1431535618a931535a2cdc65c77619115f8c34266e26cc3a7cbc628a6cbe124bc97d3c9ba5e4de6b455794559cbf2b2a2cdc2fe5f4f61c8453d8615f4f514c38694590cb42fd6a295b260ada4b4cf2654d628a6b156d4b61a17e5569f2f908814348f29cada6e1f3127a204d52ac30d362a53555afc2ad7e0eb0d55531132c54dd3e5e295555053515773152a0d9e2e2cec5a1aab3567f1d)))
(br 129
(br 173
(k 7 14 0x504b0d1d3f166a39455794717e9eacf41283596189b58d592ea566c25d559a6d162f3710eb8abe21d5fa98b7d3d472bf376193f4dd5e1f457f5e8f2e6acb15474dd3f8c89fa6f458bcd459e829a8bcaa25a951638cf53547350b19aaa34143e9e21f45a3a7e42484935535874f5166f2d2a69f93744ca3a7f6d5489bc455916d88d4d4d136a7d1d8a31d4554d4f51c86cfc446e2a68bf5662f379aaa331)
(br 85
(k 8 13 0x5b553311625a98254519234a9a6d874705f4695228e5f4d91d28a47545afa3458d53b6911afa6ca914f355f88d23a98d44a911d46acc46a9ece60c46a4ca726aa88a95471631cbf30ef69ba7cbc9795e528b99559ea5a9aafc2a6ceb32d4a89529ab063a152bf306633f2b26a8d520459b1e8222e4d643455294f14a9ad1458b44b53055e534a3d8c8ba3290d154f0ae545190da40a6c8f3fe2cb7a8e84947a2ab39b61860b577354ca95466337)
(br 77
(k 8 14 0x4fcc18f72f14d57e6a2cd9729ab7e0c519fcafa4e5f131739f898a4c7f2a2a6dbc98aa35357c4385e5bf063f94f7397afca9a7f0714d9aa2e535519794d45ca8cbc90a2ea51aa28d92afa28c945d2f8485f92d17dbc478a33e9fc46a4c8ca43476188bd8c528a55f8a36494761dcc6258a9aaa35398cdca9a9e4c67e1fca72cc57951151b1906c5539ef4f978849874f282a6d1490a2f5926296a325762e30cfe7b94f632129887f61dccd59314994f539be2ca7a8e356422de57d4d565263568e30e1f4f14d90d4d179a8a7c646195f219c94d1674151c30e3335192a995f54e6b21155be9426197d2861260ca6dbe8b179b8a2986bf13aa88a8dbcd654c2fb2e5fd853d49812a1ec328cbf3fc4c1cca8eaca8a3626272a8c553d5361245c649cc8d29e8b3717e618ad578c57b9793a4c5a394d4551d53d3e5f7b)
(k 8 14 0x26ab311a41926579462e7353141de268d5988d31441dcd7e53cbcb391d539455fa0f3f14e2bc84a4c47b0e0f4720e5390745eae083b3abca327ab093d1dee64f561b3acc2becea79799757d775053d4e54743c678a320d4f2fa78a3183091174852635546af2948ba5ec1b2e4f58365d265061253517a28b3b1a9ec39b8b30af30e0f4715e51961151b0d9c61dcd6615f6753cbc4194620586a38a2b3c41a9e5e87d3ed67b282989314b6a6a789eb0caf4b53129a5949f6296527ebe54c5c57d5161be430649b0caf8c953419b9374b5319f9394d5312825be6a187354c61f4f020e87caa9b3589a2f531454363a436633f13d27b2183d1ed68b))))
(br 173
(br 77
(br 151
(k 7 10 0xaaab24b4598ee97a0896a52c7a7859ce69b0d18e5995518f5193867a9ac72ce722a2c72ce5b352131711732a2a748c718eb7158755f50f544b65d48aa7509546f620ac73552925b6d21a651064cc5467a454753)
(k 8 15 0x505451ef31139bd9312f7458693dae951889594f4bdabb4594931554b3284ac97bbe94255c6518e9145d162e394370c9b5b363d944748e9949ac6492254a7cb5905acce46295eaf8c727f3672d4458cf41ece99488f33cc986891639ab559ac9c4464e968e93445ba5aa0c348694562b96525dd5f21a7731e1b36b30c367ba2c5e46d4789cc55275092d5dd2986896a4fa1748935cd5962b1c8a99b938b596a7e6b4f30e5d72a82a0e3a6be1176b45c489d252ab288ce461d5515174e550e13ec72fcd12aa4fb160aaf8e55459f35938e941d4527aa2c3d27167099495f0cf9aa0a74a22295594467327988b0a9b292de93c444596e21d2933e4eafcd65b53))
(br 69
(k 7 12 0x4d45fc7c5fc9f9ad3c4566a96a5269d6b8f9359392c7b1622c50e2fd223ed4c4793a0c1a2c9e2e54d452749aab3292628172881154988d67128493a32a3294a7a4eb76396116e772245291e41d3e1ac30639dcbfa98c725b0d21a772fe9e2dc5b9dc6b162bf8fa4c4a5112b252a7b171ca3e89158cd64e31cad122bf14a48b463e2beb7a4ec312da696272a94689f493a6a2fcad98a46a6b3)
(k 8 13 0x12931c5295a58a050d25e5750d93a32468c92d4b10814365ea51f49154841a0e57924a9a5f671d4ba9068395f519aa8c96a529a848cd448d4452aa48d8faae45d29545394f43e963359381f4af37a8c469863e9227711a9797acc8488cacc8fb392d315191aa8d3a93541d4f122c3af71f1032fa883eca52f87a4c2848f6389d23caf72a2e1fcb52c4af2d8a2a7b2715f2fbd9351f49126a3e92257cbcae83eb1c9f9ac9d46115426f687d9c2def6519dd1714638aa24696f1f4989aebc9a95a54541535a36726a5b891469dc72929446ba2b53d9a87d26a913bc9c5153d93c5c5b8916895b1f599ac988af2fe5e8f89adec5ee6a9fa79675ec409274acd45794ae514593c5d861525b9dc1de5e8fb44689274a95249d3f3523ee55183453a4093994cbc4a5ca4f62e9ac9c5f95168c7d667b)))
(br 77
(br 101
(k 7 16 0x60d3d50490ce53110e4c9ee6788f26aa0bdc478e67faf941abc9c7290553511ae94518a67dbc63a4cf79a88123cc72be62ca51d90d3cbe9353aaa22a44c5028691e429225f5f475252a126b516792106e63d8c378ee2b16a734990725a90d7c2672e67c9cff5314518f411534d868d131ea655d2714d3ca124ece5458b88aa5b6f1fc5498e8aa1e96a4e6b2f)
(br 205
(br 151
(k 7 12 0x2bd3294937a2d64b9adea2a6f5519e27509515154b5274f2724e68a87d3443ca1a2a9ea695153d4d68dc45a97e5b87d6895516a5bba4a7a6ea112da7a6ec5638932ab6f342ac9755473a96b3d67530b365d372fca68bc6bb78c73f846c54c8cb50f49cd4276aa2a49da6a4e84824ea57d2868b17)
(k 8 13 0x155544a8d7c41d4d948b5ae721186d193e4a54d17dbc3a54d318eef79a849cd4c7d365a53430ea2ded2628b639a983acca4d9a33119cd3c2dd05aaab25768aa892d34494b952128b17c188f4344fb1424afa5bd144e50964f5ec1d349ad44ca33cf716a2def66316e770a96796349acc2bc7fc9af639a7caaa8b173d9352ab1d8a93144468a0aa6cd51d2fa50a9a426ab1748cdc93b0e24f9d9ba5aa292d4c45ce1e8390fafcd443e5257e6a2fb79454c49b89198c5caca1e50ca59e20e43d07e9b2f350ea194e987943294988f2853125a43e6b6d0bf238fa4c51e36481629949ac544866e446629aa44ff53))
(br 181
(br 151
(k 7 12 0x115a0a8a5049ca8abf4dd4f638a91a26aad449adcee20a8ed14abab33909333f6b4159c3433d2a68952254d12a6f6455394b467a0a4929e7d6396f24c57b3d673520a26505178fa58862c1487265713f971b78a2a73630fb754252d16662d459f530c555d599ca121cc8da28aaaaf39516fa153394254317)
(k 8 14 0x18a90ce4a2cc4445874d6aa4d6a29e935a095120a8bd153d0d59ad06be11e6b2ba8ba22a09feaf2717168a1a344a2c363a1172d1cb398897b465313449cc342a4fe67a335d8295f33d0524e7bd053d5554d9a88b284b7ac70928aaac84aeaaa514a9464c5b7ac7398bcdc095a0cb61a445ca4f6421dc82a9ac721e9f12a8c97d28551a2b3c4382fb8a9a4e59f6f29a3b94d45bde6b4f20a43a625465a909218b8b521290a5ac713ec526290882933275467296afcaba1ec325a45fa69305098b059390d1f4a1142c59b96d2462e83e5cfe515310a92f91e87a9e9ba0f35050afb6393a12a8a5b412125153d248eabe943176791119ea6cd6df53))
(br 151
(k 7 11 0x266b33911549d3caba2a5667341093398afdcd61c891b4521ea2a734d2822368aa694d3231543ee2d129a93a8a55d6f9cc5c598c7345899c88d8aa1eb788aa1e9c9dc975459e284c53fd4c286ea4eaa2b787f938cf53d535be725d5395654d5461f35)
(k 8 14 0x3968b290a19ec84ac97d285268c8d590ce49c867cd6829e8cf4f494d04ba88b2dec345af83d8c7619feaf272724e7062526ac8527253452ab3d2134114594a428cb06bbce59e28a45551bb959afcd5ee1879ca8b2928a8c9615de2b354743566a8ec85274f135598ee499ee4d6e6ab92934494b9521c1888c9d210bf94bdc90e0c8ea536faf864cd51d2ab2714b3923b21bb8a6aaa52ce4b7d15218bcdc94a6a27225509a0a8b27484c392aa298725545939753955190cd487943296788797184a8b2921e9babe94cd412a79395519ac85265f493295092bf3526a1f4a1cb99f271aa5366b212da4deae32909a0ca4ff53)))))
(br 69
(br 101
(k 7 14 0x2aa98a822367a27c6f29673572824d5417b8afad63d9fec65046b1feaf272529ca6296a7a28c9edec83d14c79a9355853d5bc7f131223cbcfa4ebdc7c18c872f84e4bbdc9aade3f9ee8fedc2617bafca511152a8d0457f0ebdcd6fe4d49ac7c2b50e488fa7fb18910fa7f4fd4c949671f51f688c5476425ed532a6d5a4c41cc5b5dbc58f1eb5aa71f2d6bfbde6a07952b158f4f)
(br 181
(k 8 17 0x26b3709f2dcc79ba3e6b18e7718a86a628fafc57d179a8b78ea0a18a913a539ac9612feaa4567a1ece92469a42539a089aa22a0cdca09ef5f938d15051149c9ca7b17ab94149e3e45c9ba2e935bcf7122a0c7ea6b33065355dcb890e0c7fc9aae25b35b7a3e5750d4d5115064e5fd0f07720f2e570435666b6f0ee5fa4c9ca5aa0c7e9e18b310874f60aa6cd496c449a96686d06a6c311f4151120aa6cd6a64164e464752229926b4d0af8aa8a9cc166e43c274dd414f41fa1e5f90647a54419264d6de7bd14b3c669ea3)
(k 8 13 0x30cb34c5410fe469533d0b7359ee59d2149921618c52a62e2fcb72a551d386b2fc359ee49acc72b0ebf372a31f14165c6bababe51c9c41d3e5b8b75f8bf09daf41d4624287c7c932527f6195f67d272c39710d96a42933dd675306ae3e9e9b84853e63cdd1f3587d31cee554c547d7e5051d4a5211eeb1aafa72435f2824f6be57cd67bc9d1f24224c90e5d6f2b9ee4463f5359890d3c90a0f5326eaf90da7941514b7316a7831539adbc5be6e55e4e6b1219ba9e4d521a9a4c9ba4e2c4ada99fd8623f4f24fa724e4887f618c33ed4d477b)))
(br 101
(br 167
(k 7 10 0x44462ca45a90e5ed671dd2e464a951cbc4faa6236ce3ea3ed1102465225095359c8ec7c519f5a220aa6a9491548935bd3f352ce4f88fb7ac2286a61435f316524a63b2114654d2e545194d41c47d62e5d2625a97b151924297d47062d4ad15293152991525658aa58f852cd6dec7)
(br 169
(k 8 13 0x11ea524483b148d16647c9c93a5e83cd4ac9119c8b327d5f2a6829e8c32be919a9244e64e6291a5ecb531e6a283272349ca5b35d49d42e72f4c58a3dccf5154193abe485393a490b266b7d1412836d549395cd0762896b365d70eb1a1c1dd072b59e6d9a92d486bf67127253355691215335839352a67aa12625f4a2dad65534c927b599789cab27499287336d594ca14f66a2db2d888b6cb4b6c9c54cd68351)
(k 8 13 0x2c24d6aaa8a7a576825454526b3d26b41afc9c9ea9aa294d516f651551346e2515410a15498b4d86840d84c707b49a3e9d5166a26b6358559554849594d672a2a5b4d159bdae29ad46de5853d27b55504b8a6b5122e9a9174d49287955be9424d6a345b58a0aaa5152da6cd432456db4c5a2a34b2ac24e52da6889aa92da0aa43468a102d1b089115a870c549a958f51b397312e5f96673135434ee21a9a9dc9759d8ca896fa297f7bafcbcaaa62a088d9e8b5c667213a94d9cb3b450d0c5a28a99cc5c3d8e6378815652eb3151b397ec79794111e3feac82a52a0e5e4f57)))
(br 61
(k 8 17 0x1ca3589ca132f53d0647abc9084e4d521278d6418eeb71211dc8f9b89aa0c8fa7a7c3955e5a8554154abf2828ea525166a2ab354a6422829ed7c67d8d579386897f378f8a0a9abf2ced12a2a6a8ae509db3abe28acf296df3597acc8aa8a9c9299094d45c9ccd4a6aa2e5979414de4e16a52b96ae2a30d25321a7b0ca8a9ab38f7b194dcd93923b21bbaae4d5294e45fddc53529a2e3e9e2c735938b72a52734493cd45f986e597a8c5f95e678b7b38bf3b8bf2be2e2f6abcdd4f4f8506337b1555353dbe8ea50dbc3599ea6aaaa0e4c96a127b99f631a25fc7c5066e33ebf27141514e634502515555061a3453b2f1314dd7e2bb3768839c5e7b575987726a909114d5419390d3965ea7dec8c8b53be4d8623ebf59c9f0752457e4d4e548586772325496eaba4e344cf97acd476b)
(k 7 12 0x8f59c49d5a5bb1c5b9dc31d39425213dd579b85799f7b2324696c7397a3e9304696f612b4aeab2a6a83194f66e4852d27aa099e7bc9ebe1dc68a32234ef9308da2a822bea37b27a739789ca82d12629bab49bcf6aeb304ecd42be6ab79b863966cf232a899e3adc4598c33bc1468a665ea3)))))))))))))
(br 124
(br 142
(br 143
(br 153
(k 7 13 0x55a96b2aaadcaaab3434d45a449d5775aca9aaab34a68a7ded43aaa6aa90c349cb750eb22a4b7aa8d99aad450d35559862ad6f2d18629cb9d9d034fc81966aadf433656448cd555a30d16f772065d9032cefb2f4ed5616e5d5572b1562dd86ad13b55b46a61a22455aab29653d572f15a68d4d8f51)
(k 8 13 0x2a32f4c44a552a8cb433d533f0c393a7e0b740cb4d992a3f97630ccf59c9ea694821ea751296a4c9c5bed62dd6b5d54da9cb45cc2bd635ba8ed73f55cac54e4e54e5a4b5765995552c55841a4ccf2aea72d6585da96c72ad3715751d3756a9f5312a529225459a2b4995a9b32761d0c5d8ab54ea2252a9b2c5cd6f55a52a9aee7e2a6ab252a9aeca1a52a9b0e4f3b04a96b3f234a925b430d95a6d697d444bea37d17e64a0e2354e1935197a2e61dbd5625f5108797aa42b65f4315735638bdaa496cd4caaea9ad444b55155d0ea703))
(br 129
(br 162
(k 8 14 0x152451529513e409b24654358952b52be8b8a99d90ea50a9229595a55550d2a2454a712564844a94352b3459b8abb8b12ce86a914a9138ec4195524486911630a254a2a52a2a6a92056a50d351a29512a5893552a046a2c4892a2a1a42a50b31f8b3bb8c92ce86a938dd4638915995e2bc65accc7528b314643b1d5220454b3c54a9454a7d6a4accb20c9b28695aa44da56af64a142556211535295b231c296e2bc9a45f98f5320d5218e6191b7156265061d44e23f952a5488b325ac74289b34c350914d9a64f0d3aaa875314a48936835aa6452d620ca8d0de4990295669432cc2292a00e842fc92389326913e5593283548419364495ec9166007425ac8f34906a94295f4bd2b4ccb19a66794743132b9abf355ad84b998b2ce561a35157ece1194a91acd192852c641aa6c234d7ba78c914ec72a6b12ce874d)
(br 90
(k 8 12 0x12b29ea5a8f2d29f3328e4b6924ceb319099a3a6253d4795855aa72d2a6a3cc67e09f53aaea3d3d2b9db4c4c93e56579554d644561214fa30cc7132d35b6624ed475992d29f334c47347a6c5294b2675516244b023cd66ea21c7f26db21e4b0b4e4231c7d26c498c7a3a1c1a90a4ca965b431565690a124ad2a76929e54cc7a1d965a2b49921450e5b6509256db66223ca527c4958469a1496a66aaa916210e8f3c95261c8354d322c4ad11e21d576f31d53968c758448ab64229ea1d4db335)
(br 84
(k 7 11 0x554649624c926951924ca1432a9427643aa335216c24d485296a6811625994e2151a8f0de40926648229b53d21e6a32c43b24bf2654a2fc4d90ec92953524d2a204a533c4d90ec92cd0aab25a27eaa24296d0c55cce6a21ca8a5a995284c9569b1f490a44a521d0ac7)
(br 150
(k 7 11 0x2c51b478ad31643a54a1a9556294896385198f43a9b342a73558832d9431d53a191f35568754c9350fe51ad3655552a6d19e5f89b1867f0c34dda6361d4952b49938d1b478a1a6ab12b4afb0ea626aad26426536a5639e426caf2cd2a4c96550d5f18e81528c78e245924679e4890fe6499663a055a85)
(k 8 14 0x2144891e950b3b188fa58958ca6c5551a48b4c2452b4be922a663dd5699e975ac981aad7c8d98ea9999185564cf0343155469534ed2f5b45295a59d7d3610a4f54aad2aa26c8d52aac4dace860da30eea9916661a9436887baab66ad92aa4a8956489b1b4478ab0e27d369233526a48a556226cbaa14950f21974323cda48cd55a554aaa345690a9b2b2aad0c639573552c842acb330d4a4d44da943d634528eb752153229423d4a9a90a87568ab0e2204a52c240a155a345125e4388f240ec4d14add44487f28d574cd2b950b350d56147739896952e77650ba3890a2248db0d559a3249510a9aab40d6ea3890a4d55aa59081c5564798ea51562cf739896b9dd94429115e54a689335514a56cd52351)))))
(br 141
(br 90
(br 91
(k 6 12 0x1f4b6a56af0850de43abd2a2bc8749932d32869594abb0872c53251c4ccdd2624c774ab0c5394341aac688b997e9bb0e271a263cbc8ba54f212a63a149797f1144911589329b)
(k 8 15 0x2c48f0de1dc8540a8e951a21333ed845d4456209c953ca4cc4893ba8cf30c932ae2242a44a8a5a54491a2a641f4569329121d2628a55c5cc34ec43963535283d2568e0838ba7ea9a4d4769d0c17695618b32ed4a30cb34c857a0cb3558ab11ec312a4cacc52aecc618658a54a2a4488a94aa2c44aaac9969c9c14c953c91144911488d112688a243aa45560eeba974a191e24d84a9c45621dc589a25d0f244c44448c73ca154a51495cb4b89562fcc797db441d2f499454be8e99d4c318ee4aa0d329b1225290eb089733cb12942a91733cde932e8bda6d2734d51888ab0875da950a112c32ad5a0f24ae348912a36a6ca5111a88cba2a444d9a6874c9fc244de2ce8e4984997465a154a24c4927649d85624ec492155624c6597ea51a68728a43a4532a9))
(br 84
(k 8 16 0x31c53b24324a56c90a968c931cc75308529d9221d8f4312f64ccc4ca0c95a9e53aa62dd062152d4ee8699aec3189b64847ccd624c89945e5e1235350d9ecb13619cc7658d5aeec92946598ea617681294214ca21656c92de8629498b64af0ca528af4acb426d92854188f26c64abc648572254acb286a8cb53b99aac528fa488ab1225fb192d4d8854b64e2655e2ecbf264b133cab9dacca38a2cec8725562205565452d4c8a7cb56ed30cb34eaa29e56d3551828a791505a292a0eeb319a64aac999b23faecc7529312cc3bd3d071a73729e9ba0e3f0cb22642a2a8e9b8cf54d8e83d0c4c71e3894b2926e41a9d364dd0715cab1a68f5790d20c8f0d347d3d0729d0e1625d994550b34ca142ad9663a952293)
(br 72
(k 7 12 0x5d46d3a90a992b4aaa62a51a65d531606aa27e8d34d8da48c4931446eac6a6c8d2ead3a6b342beaa334ada6c8443975554956888718667acca7668952155a11e98a863fa4f750e242a22bc87168933550ab98a4e9dd954b51126538935994d33da221cd14c88d2d23a499a4c9c2ed0a388af5e4d1bab6221d33511764ed87435284995f7514a24d79524aae92f34d2656345)
(br 66
(k 7 12 0x12131c8b4dadc41cd6638faab2bc598815b8b72bd928d1332244da056e4844cd214dadc38a4e21d36ab64a54558a2b647920566136ab6495150c8d2bcb36588b286cb2622ce8a40b65761e4891564f60c4d9ec3fa9d8ea509b5b95659843d152d32d4a992662f69b50cb7908ab1fc52d0d271432ccf244902b79682556e7919a81226a24c4546ca4913643995b2ad)
(br 144
(k 7 14 0x15e9b15eb71565b94564a3418675baab4286cdb08cda68af097abec255aa835a4c9729c9b57c4dd0c7d0cacda292d1dcaf3aac42dcd23b8691de762c4ad0e6cd498892b4498fab157a54556865baa20ba38a24813082edd444ab5b215e9db0c98a86bb17e63accf2a5)
(k 8 13 0x12b4953498d544ae357526295a5f5104c70355bd9b424d4ac7175195c0aea95a685894a24d2b81aa93b24c732229711a56912afa8ccc15f2726cb712e49cb7579c54a3627115f4d31a37913614683992e652ea38ac2a558859cecaf286a8a4d2b452a22acc9468b72ad052863f8fa46d54458fe1f55f4503d5d46d579d53210f4562498dd498887206ab1124e4d8c33fa654a2eb31544b29d43ca9226662a556b64a29335141c4cda2994999d56226d4349c408b73c8c71fceb65569450f2369d53222c972bc2dd2f33165938af49d36a18d1699b430aba932aaade663fad2794a8499364ccbc56932870e6408a89c68a22c97638b750e66cd151cc8ca40ad254543998952c4bb166bf324fe2a2a1e8d0713355639e54b2d))))))
(br 139
(br 90
(k 7 14 0x1372f2932b4ec9dd5c5ba5297a77451751e4d3a1a969dc84515b24ecee256b32ec418fa4db4d0a57c9c9d89da6ca90e352ab3436595350ca1d2caaceda632d0750d773f2aaa295955531196499b25dba8bb0e64dae657a766caac4dadc6997663a7d0a55457d15322af5956869b2caf2ab574eec333)
(br 162
(k 7 11 0xb48b1297627112b5292b755342c4a5a1943ab95e50e772111a23575529274cb644a8bb2bd921a46117689176c92565da054a4ca142fc4aacca1a9450ef2b115e38b46ea2ae4995f75217622fcb334495a86b1a6832926b1295329113d27b75a1a764eda613d46597434ee7e1672b27657b4e4e16267162d32ab3f2c6d90b3b3a6e95abc59cee66a9)
(k 8 16 0xb169d2caca9a564a6aaea1d570209169b2c619a7572beea5d5631565896ed326eafb4ccc5892215aab2c4a565cfc4ad3b599492bd3b5598727048ac4cdaa8ad4288d1169fd0d4a14a71234a5a869b34c5895ab0a6e558cb30c66b4ea699a97734993352c2b59743ab93752d5e53561214a1a54a59dc84a691a48932287753a927b289110e48ab4994285b9214fe87751225d67a9887723d028526ea188f50e7aa4a62ad29298a654ad91ee97a525567e5d48b0bb52cfe864853712642d4d4369855aecd39d9279594d4f45a448b66ea852c231c9daae7aa52549f97349aae5785cef3756059a2dcd3b4d5666a9)))
(br 131
(k 8 12 0x9fd1c6793fafa8e4fd9627eab51da74b13749d3f718aaac4ab0935896a61d1c9fcdd2769d4c9f9574fe52b089328e8a5453fa9826d472d54458d145166a4dad5c6514b5544a2cd4b1a6ca9b56679c727619512d56116b2912d5496a2d6a2ab1525a8e952d15773b1565896a54d8e16796ced762d5a61b327136559679d96f2eed6a38b12b4992949a22c9b498a56ccb5874315661896b0c94aec42952ab748d316a64aac90b0cfa5152930ca2a52bb1834194661aa6abb38bb30c57e5a9d8c942aae872b)
(br 153
(k 7 13 0xb11627b0b13dcec415525f4de6857d408b5ac8912349b2aa9e93dafaa2a9528912a45495a6d4f66aab12220536152aba8896aaaab52e6a2ad478ca4c5889329626e5e55e8e9f5995924ca78ed6754d3f1b249a5ab34ad56cd09dac52627f5f29f532a6934b53b5589dad53ed3126719460ca3daa4e34ad56c9136559921f5a6b7)
(k 8 15 0xee59d14a29b33f49d3728a948c956535c1885254a5166df95c4fec693937a714a3e9366f19a64a7c96a92137734b50a57aded616e9ad153f0b36595ea4d445d87320567579784348338d4f43b2c5ab4cb5ace8f2b1925d961938c99b93769951122cf14a3eadca8a4e21549488d932d2d52949214cb3eaac988d32acfa8795d4c2aea638ca4b4e4e2ec67956b989fe0d2629f8f5cec6204ab5988758c54b5ea6cb1265d992e3978b338cb5a8e2d6a6d39bd2c2c2abad5a654d7353ca8992e31aeb9953a7aee5e16ad3161b3aee4e19669956e94c467969659927d17655d9e573b)))))))
(br 97
(br 143
(br 91
(k 8 13 0x22c94c84b1931ada8f2d08343a524cc9c729024a9471335b4593150498a835ba99372f94126fa30de9bd6cee2734f2529cd8c4aab6486a73112b274196d1ed4159c6c8ca6a4154d3d9534154d45d761bca9a0cbba2f734deb653e37332522744392754533539689cd6499d3e1a13a4cb948d94fa9a1a95242d5a686cd64a9b06872a74d21a55c874ea65299acac272cd2b52bb691923699a72ad4aec654d414a64e2564496b2149c95ccc8bce6b225d7314d4a64266a0a22eb28335e9f43)
(br 161
(k 8 14 0x4a5392529cc1ca0a737329b2b24299a724b53927373b6b5c27ada74aae959355356b51e1e4a63699852d95472ab294d6736315d0b356cb549a9899116cfa3965948a51cb6514b050a34896b66adb5da0c9c8d8c5d355d9095d9395d556733b0b53666a2a663a6e7911265a2d5190889465412322d6835d4364e1aa5ad7486cd4a0ae683d56721e55120aa6a6a9d99d6432697bb897a389767865ab4b52ed0e6ace549f1e5ad0b4ec9da1ccf15b47236bee3d162acc1b3c67dac45ad7476384ba1d5751cab90ea3a0ccb959753944b94144c6d0f173a398e2adaf2d28294c9ea74f)
(br 140
(k 6 9 0xb6cec5d6b333292a0aa24dd295ad9494899a3cb44a527a3a829b85ad64acd06675d1222559a9693b90d3496a4231d3781a569da6735)
(br 147
(k 8 13 0x992ac56cc4ae96596d2c6796722d0e3552998d3cacaca396534951c21ee62aefa94d04a9a8e31d532a6772989527445a94a12bc762932954d47ad9315253915da9953a5d04ad92d577064ca53474185093277282a3ab5671b28e13255afc5589952a0c50acea62ea83ad443b064c9cc21c9960ea69d272a8b54be8b5a9aae6a28f1b16ad51759687372d4eca544a78b594b83acce54b51e1b2b2822a35316b379a8e5b29470eec79661437359f6a94b5459c6c506d68dcdcc4a228dd4ebb3b2a298855dd6822e628e82d520aa0d4c5452155df66a4142b6a2544afa0aac99156adddca095650697832b7534eeba544a4a9f3554e1b33)
(k 8 15 0x2baa696b4b51caaa9a25c8f3c8b5b19165753b4f0a7b9693294ac8d9314a69690cec18f314ee374114b6b8b39af4b51ec656d4b51e632d045a1e9ea395b1ab4f51e429685353b4f2aea7973a9dac17e7323ea6cb26e564712396f858993fd6c32ea69baae0610e25b534bd8c87a5a5accf9cd3c6ca7359958e513b5d4845cede18dab399d83ba5656d8cbbd3c1e6eab195e2b53b594ee67352ae5cca3ab54f9890d959219da822cc4355e55966485aa9512ac91953a89155a0a9da943c9aa415b29914182939506ba96ab4505314e6ba868a596a74e25052b2ae639af6b09bd3559506068d8ad53e67770ee4df0a5f96329637947315655a0c996d5e575315a4aee22b52b4c8ada6d1cfe4b4bbab2a7c845694d6bac62ae9e276b3032ce98a9eaccacb1a9eaccccb7aa69bcee6b51)))))
(br 141
(br 147
(k 8 20 0x306a5ace51ca5334d23bd253b2d22acb3638b498e75b288f0feb1265ca1dcab2bc364e342cbb1fcf23a5124ad629b17e58a7498a64ada856a165989653ead498931a8af2a4b64988fa7f0fac0da52a07f4ae244a9625f8dd074ed4b2d2ca50ed29882fed2b0d4c5fd1e724b44ab642459b652bea22ea6ad4d6517f47a4c3456d4353e724eea2294b7a0c14ce89b748a5ba8a8ad49d4c98e12a9d334296a72d15f8b839ad4cda9a5277a48256ce6697f3914941d2b610b743a65b216a87139505224ec1428e91296b5b2a8253e0a951395a93ab15094116f292534757874967611676719343526774528211ead2649d07f224b14d93a4cad5699692917e6696365122b4d04b29ab47a497b5a49116e2ce8eb516ea3d155e59d3750e7628674ace8716aa2ac44ec15435d)
(br 157
(k 8 15 0x1dd4aa3d1541097838ee5554944ac256b2c5290e12aa52b51e51d26e322eafa0e24cabb3a8ebf131aeaaaa6d3c7196183a8e25d0751e9e2ab1751caac1ca3d3c82a4337bd90f06d266ef4f1262ed4a2fed707129aaa9f47b68c925c40993771770751d37afa6ca7ad6649554c4b89574fbba6e5b45ac453948545a3d4462ece26cc7a056b1365fd1e9e046931dc5794255a3c9b9bb4ca694f1363bcdce33e8955954d20e9bd1505479bb28ab4e2c57976e34dc4994d5168ebf1455a511c59c68fb3865d1ca389348a83370a2db491a3d9d671928a2bb055545dd152653d0759ca2a0483ace6fc7847c2c5da6cbf921b4aa7a10e3a2e3d4a2d4a6ab4b32968e232a2e0ce95059343)
(br 152
(k 8 14 0x56d63ba8e32fecf452a6a1d7459d2b4d2863352a56d7e74d042fece2fc485065597e9b2deb699d54b589b2b66615b4da1a970f292579966c8999c69b34ca9adc3b95b5f83bd6d36659c607d387154474a425fa6c16aaad6cbbb3a42b716ed31d9213a45f95b672421dd626697e286b734ecf4d15e65ca4669d341378ad1b21deb665a6ce3077b390ea5afe175f13650555242aad7d895b8bf1269b69aa204392e93a9ad6d32d62fea6b75471a57ccb23c888ef671028892668d03bb911b3a1c9099a5456a4ea5c6c8ee50622b785d3caaaee3a567b28b7889c1af834d7e56d9d4ba6a8337)
(br 162
(k 8 16 0x2ee60d17b286c94257c16be4650da38c1afccd19b65366822bcd9a6cdc59a92555b2658d940d0726f2110f52ad75528ea6db49ba9e24303364cbbb921aeded361bd6b2b65369e9ba4c5095f47698d932c6c9975f31e4997652d944d89383a9f53a184ea84b4943a9b6460ea74926eaf5bce4284af4e850aecaf2d2a9a75b2364a12bd222a7492164db648cabd2a41d55524cb2bd9a525d213aa12bccb58ccc2deca28739486a653d3741e825acb73269a2dc699668f2b06d274cb16eafc08a7abe58ad4cdb28a513a99356932928257d535052932a52e74e257cb3d945b8b7b69a6a1d4d4151eea51da528f6d2cb5f16b5150dd215e8714a951295a9b24eafc4eac53228459d4b4a97e58a74cd12ad93969b2d)
(br 167
(br 133
(k 4 6 0x29329149aea1aaaa9b33)
(br 68
(k 7 14 0x96e2481d54819b3211115065a9095594a5663c4a7777733ef635e8f2846ca5a81d5451e5ae92ab0dafa6ca390526f4151cfe12ab52acbb4dd4424482ebd1e1647d23ecf190ba40d49285025054d54d262c4a12be8ed32222c8954161a3e895aa942b719a528b6294d22ce45cb5262acd32dd421fc712ddb259c5aa1d9743)
(k 8 15 0xa9d7c5b56a52ca49ca82a8b3cbe8cf54d293a8b1245ca4a5ab5d252a9a830525aa8937a4a830d19e51ebe57e729b8b8d1d5399939a083fb2e53550af4a9221368ca3d43555622dab712ad350865d0d5b4d1394a71232e42aa8812538941d551d286942aaa723a65295db5365ac819428110641d369ba4c2d5365f9074769831a0caad7c94a72bf1559ca669b2ce86cad375b9112ab41191bfad267d1ea20fb79257678ce9c9baca2932d2be24d6b6996f39a992d5954994965434af9a6a8cb49ca6f55a08c9192bda6cafaf6c4adc2dc81daebebdb12d34669b8d)))
(k 8 13 0x54e86a08755c431d7c5a9628733e8f2d0d2a5947ad941a1ce4a9955a38cba1ca450e5a86a9b2b14383a1e41caed9d5b50e8e16e8ba0f4121e83acf4d95949554556be41d77576f69b28f512be39569a3d0caf95b50e8eb79c850d6aaa94352cb4a5a9aa1d945bad6a3d2652524a8a930d1d258cb42459a7494358d74a1a0a50d9a58d348ba1eafd56660b75251982d94a49494660b5f2caaac4486abb471d25557e5755566d066f63))))))
(br 129
(br 140
(k 8 13 0x1964dccd2b1593cb5a4ed5fc0cdc4ec9bf0cc626702b589bafc952cde42756227546d70a2ccd1209da2ccd2d4a92d5f8779b94719c8710e4bafc2668a77959af67091558795a8631e546276a5cdcee6b94715c6721cb39de562ac3cad4a34d9f448b0228b47b585653b2b8b52b4b139cdc96a04c727a72935388fe45d3b2d5369d3cacc2b73752c878adcdd21aed1caf93255cce8a296adcdc9eccc9bcd6b2584ab1352c95b24ce73709357aa228cb38793539d16762b4992449bac44deb665ebc57e6e96a678b35cc5d9e9e8f)
(br 144
(k 8 11 0x33dd4479e52d17e95a2c23cf29691627295dd495a6e8b28b2daf9fc2bcab4a945122955889babcab509312b6a3cdd5513bca93b3baa7452a72d5ab4c4cee64ceb632d4b11e6b9974717e6bcec57cce9e2b7834ed5f2ae6f350792a6cd156c94a83fba4488f2710f248b554a2455b51122569074e54a1e52d5a8751fc930f2b51b43a8fe49a45aa45ca7e444e56a5894f4c49156d742b56a52c3d1e14255122aaaea753543ca54a5408d35449bcb5569b)
(k 8 13 0x2ad3b16a6b89d1ac8b5fd2c69d7ca28ab6993d4e6be9b0adb94ada750b4d84dd149ed66bf3329e364b52775d9a9376994726b4f4dd361535157ed309ba8ae51e49ea76f654eda4dda69b8bcc4a783fa949d16ad3147359b94f29e9d31c9da8ea7d1460d5134e77371164dd4e1f2d29e51da65ad6d1a73b27b5953ea253d3b51d36564989665153750cd47f16a5093ed32769b8795f29e9710eaf94da7d9cb0a8a6ad1c28ae92866a9ed5e172b)))
(br 135
(br 149
(k 8 13 0x395434c47d12240acc26d4a27d5a205673b04cb0667d9c9dace6a4e459d467a395614dd53a6c4429499a28b39b9352953a868b32755388840d4d37099a2aa69ba750d34cb44d49aa9b614e93512b595361a1324ea0c9b21a2953a29502b3a98b74d66ed92865996794851a6aa8d9c58d0d312ce8a86b2c6c9294dc51c344ee6a9d9c89d435379694d9090d16f3726b0716eb32a62de1a834a9212ea6a8b152d329cad4b597694a74b597652a468aa1)
(br 157
(k 8 14 0xd52ab4525250935595555a88f5689324f611264dca49f7b09d479294d92e51dab2ecd5977af28e5ddb45f8452b51e35d0e4be0c6aa8a91d198c2729d6b9965168611f4312269a6e6f171374a47292345588932fccb24f4328e67b6f3741d46274a126d7623c1ee7447c64955688bd0c45e865542ca1a0e47c9c278ca9b52a2c4b52a4b494a5a9d5448e5249329849c646aadea2d0cb4a7a88d3c4b4d645cdd1e5152914b374d92965a7cb9a9262d739eaaa5557e525298395134c69a4ccf9b896cd55f34e9e23c9b45c4dd1e6bcb527a1d4c4e945409aa467164d499c9efe1cc8162c48d2448aae999b8992334957e86b3)
(br 153
(k 7 11 0xe534e7b591974558c32d365684ad353d88cc44d53d6c899a48bb364baac669a44b520a3aa75432727a1d448a652612299a499719163658e558cd3a4ca435ed61534a947751a6cd4f5362cc9f6593153d772d)
(k 8 14 0x292525635fc9c4ea8a4b6ce51597472c2a29aa516329e84ec466258545938a132c5ad26534f2e641af6274b12851611f4f5d894a4d1126f2d28537530b72b5064651e294a293a830a7aae93398a151a3e16364a9cb4a49260e32149d437b1623664293a336b14a4192d47c2d165644ca9a1948693cd32693d34cb493b645359a58a7a2064242e2e4de329327a2445365a6ca3c81909378b8cf93a85360c745a846994f3c916930ad98c5c33e6aa4c646c90d54d4327086d3c67d166a515272bf4fa9945a6cb57653c4666a9cd850d27a8ba3296d1597431295296224cd9253495f850ca448cc69e2c28f435452329aca5961aa5a89336463ead1672aa3211459aa6f1916b50c9e874b))))
(br 131
(br 147
(br 161
(k 6 11 0x54ea256d16514d33b0a5a282eecea4a9652a0cb49c96b1b4912d49da2a7a4153b2735316b41aea5aa11535170e21ee628e6ed9)
(k 8 17 0x53c96cf496d24b0d04b9a921b469a44b527542265b22ce9ea665b4511e43abeab8a2dee9e1dcc722d9d5e4c1aee4b6bf67ad8b3cf6c6e313a5a850cf5c6143391469d15b2aece4fabeb526a8119b6b14666a72a59485a9dd7b22ca88adad95167a7e6e4d4b4aa33d1325ad76c22ecb533466a2c6c93950a74749332d1599a94aaf2b351a2cec558aea8549ad8b55744a96345718e333c4e9596ad16516a35b9dd4c4dd53ac89cd66fa286ea0af2853b3913b51282b59a83add4d52724893b35153ad9568cad6ba55cacd24d94ee7a54c4a53aa14ecd91354a6d6295519dabe8b3326ea993b21c99a2959484a2ba4fa3542ae7b6154c5053267a76a9d16ce13b394f52d10b54d5659d3d9d90e4cd15432b))
(k 8 15 0x51d3728e142abb4e6f530369228b34e8a55cabcdeb25cd57a782c4ad45d5d73499b3430d3302a12bccb1a6a1dcd37a2caca2a7a4d9a6a189551488a76575355155e515269d0a3334b1a2ad4416ba9ea6a2b29add499a2a46320cb36557ba957698cba893557d645a6b2a3aa6a6d3e422d4b1b345199a9d948a6a6b59169b7a8e8bd1657331679a94a2c449a8ccda1a660a5b38fa508a5a1d165638c9d09b38e76a7aacc726a69cde221355692a790a2ced47b393b53d45478892c4fa12b6727cc7a1ad428e6a4dd2aa2a763216252d0d471ae95db4998c722cbb2ae874f13557d4da1a574590cb4a992b4ed362775951c9ea945da4e8626d3588855da75314f69937334ac1a77d4d4a5a28d3515355cd57ac8bba78ada2cbb26d266cd0e4339))
(br 139
(br 144
(k 7 15 0x26e625554d4c4a1ce6b252c5ad0e8acb1c62958ea9a6e1230b4649b658459a7454c6ae9310636943137332b64cd3655ba89ca6f5907531d3723c814dcc5273c82ac9c569c44890636a6d1626d3769a84266a399eea284b5254a53c89ca94a1a169545b64af26ed08da534f214b452874d728396864de2c6d4589b2fd376992734d5f3b)
(br 156
(k 8 14 0x364ae8b3aecaba98ab9991127ab2a8b5937ad193ea5959619dc9c2855f49ea66586ba84cb57c50c9e6632c4ea86564ad6d49e769b13d88945ac8a1275ae136b14ad4b4ed7e2acaccacbdd4cb1949a28a1acd2e6ed31365d93712650a929b2ee664dc99a6c8b1aebba98a9ab30d09daccf4254d5b1ab34d1b25095f4595adc5b94b12abb0ad2eeb2a394a912d49d5088334d3722c5a4cf9bd2c69906a5aed262c65514a8b16e52a75b25654729676126529c499a6d9743)
(k 8 14 0x28657cdca1cc46595f2b024cb1aead457b34d90cb2bd57a6aba55eaae598895292cd414a18d5416935d2d27299b5519a6cd36c655d431d498b9457686abc14abac33d554729b2256229ed36b209dbda6d1934e7658cd3119a49b25789b46597750d94a963610b0ae2acdd56334e9218f9edd5636c9974319657a774da2ccc52d69364bab369214a5bd060a28294ad4d9336ca287412c2be8b5b29ab4928f29282a9a8731ae850a74cd0a5b0b667a296a9acf49256af26695987394d35de777f2764ad5e274af6cd849d93b5fa5659d5c4899a14a912d542275b29dd0e8b27)))
(br 147
(k 8 17 0x1210ec9dd6d162753e4789d56d0648652a5132b72c2255129eaac57c6f4788f55ac4a4a624b67a4c54918f3db9b2e0bba72d5b7142303755ae5ac7063cb53bc887e5ac7923eba94a2c639022d61a479564b6529fada6c59c87254a5a5ab2588514d23bd2447cb6ea162acacf492775b4f6fe3649db093b2f2b3d25614f6aee31624c92a3651256879508872f6b1916ab718d5133453b9115855714256b3c2942fd7b2e3bacf5b41840d149d3550d266ab4dcac5a8cd57662a08912d5694cea223d11ab8912745aabaa8ad3110955156a489de922449d485426249913b616cd3c439564c89d262a0a8a996c88f294a3255112229d28a91366921b3614467652d475244e916e34a426529b5d165abf)
(k 8 13 0x2744eeae26686a6ca446573aba8f2b073116a136686366961cb43586761ab4325650ee6a110e39a56cb262a5a56d916fa1935b0a9b3ba78871d4cf0f245ca53d10653e5253e7b4b1ae5459671cecaca32b9a7a3569b2bab89edc55f1b250d34719aaa2cee8f2131e64ad61759e95b214354a59e562957f9d94363ca1a94c928a6b98f6ba589d2c6e31465a899b6aeeb1c34b6a82c72ef45a39632ea4cd14659ae71cec63d1c516866bd2c296c64e94d294bba2caeaf2d25a59d9618f2da18979589dd9cc727c94b2c466b2b1d0c94ab32bab88cd0ccb28b2ba389d1565ec9fb0c846aac2a2c649da9227eaf29169a6cae9f33))))))))
(br 87
(br 141
(br 152
(k 7 13 0x4ec4193b2ae222ad3b3794f49b4c558cf2aefa4dc25c5ed60ea4aac49926eab8889da5f3745ca74988b64a6c0cf2c48a6f24cc9a289328ac9428934a82ee8a86cbcaac5d3b52aa451682949458b945978732e68334d57270bb0ee25506d3958b14852f71a6e25f4f4dc909dc8b25536b7)
(br 147
(k 7 10 0x4b497c34489b2bb0d64daaca29b22fc5fd8d56176b73245ad8d3673147678bf33d0e5252d57459d4f97d156ee322e2d491889172ad3b3796929e95d168e28b2b4dd6ed30e334c9b5b8b723f6b4bc97a2f7323f6355a0c254dea38b5515aa28a6f445320f72f45d4ab3)
(br 162
(br 91
(k 7 11 0x2437b32a4bd29b491b6710633cfa6317357c83979dc4a9629488357e5e90cfc51f364192e55897a2f67434a15d91751da72b1213b9052c52f485c73726e4def23b84c89e95a548b266773e93f53c96cdca3d6eaa25499869429b)
(k 8 16 0x26f8d2253f4ecbc9d2aa8e340d42cf1572f09b5593246c5c679415a55f8b919525679d88d2a551978bbabe9f8e32ce6ecf13383a6eab15269c5c5491b2fb595f26ecf0d35599e4cc5c46aa254cbefa6f2fe46899234d1284b558caac0c468deb310e3791aa899a5096ad367869a44bf2ccb56a871a1c34d7f6909569a32cf17e66a35634717e6a8992459e5a4cfb696d4693b17e9bc5cb491b4733da626e58b342547655b3cbb54899354a3a7696a5e2ce42cfa887d23d470bf2ecb3b3a9690cec52cfa59b3e3293103156cb4b65e5fd69a3a765844857e66ce4d5122b08bb2fe726a90b5f1226cd451a32c56ce31f91a94afc97a2e9daed52a50d122c45d7d3658575534852675f54846ceccf8c89d0fa42aa490a36a2c9))
(k 8 13 0x4bcd92aa6d1368c96eb527e5569b2125a10eab9ca82554da2dd6a2dc9312e9ba2eab99d8c83a6e3dd5b2ed33af94d554c91c71113fb5b1e93678e334c25c83819c61548969a1c818bf4d8d569a4e8e103aadb410a66a36aa96d45190f655886ded0349a6c4a94a4296740eaaa99792b2ec4b87d4990ee31dc55a5618d2b4fdc6833161f6aa24d33869429b5bd3ca4a82242a551cc9a88d948490d46da19a9351cc9b286ad7ca78b5416da4debe9b292a7a6ed3137a08c990d44a094142aa6ba126b12acc920a8512149a8e88a549ca33651479ca42d5a68b53646f47d5b4cdb5891364b588866a34a952ce45ee722956b444c9a8891336bb411336696a4cd5329aa864c856914fcaa546cd944d9658cad45b5365493369d5454a965b3b))))
(br 129
(k 8 14 0x9aced4f11e4e94f55893276ab27e6f2d11a4d99a1d2aacd4aaa349ba7cbc9a9474bd37310d599a6e2cf2b4cca7a8b5f5593f678d52f26b9669f26e99a4c9aa5687a382aed2a8acb2d1474d2a296a673d4d452d3dda8c941d5fcf9075352e2b2b3a7a9317d63a3d16771914519a8ca34ad9458cabe9b192a9999631af590b5a5abb3b126bd952699595053db0941a68a99cd166e26ca9978a91375591e9b98c5c9791e53daa9b897d3d3155c7c34cbf9d88716a9f24e9e25f4f2ba56e6a9ecedaa4bd5d4f497abf5504fd8676afcd66e29a21d3725e5f4f17f3b2a24d9a64de6b315589321d17276ab478accac5a91e6aa6e13e43b8cd595d1c4e66f172be356fea6a72334b53194b57ed62c51e4e54b3b0e33572e4d6d657eaa57d514d4a952cbe8b21)
(br 143
(k 6 9 0x12943428d562ce5235494d8c485aa94a4cb35dcec4bd3b5cd764d52d25a2fee6730d66ca6283558b5a5e9daad46355672b22e26b1926aa923d0d6596b2eeab45d2f1396aced764ed6733)
(br 139
(k 8 14 0xa2acc9ba42485ae292b2cdcc7aaf21a28d793b4c334b5a28b127c21556b76b8d11563badca2ad66e1d4852946691f5913d2b5522c537312c29e8c92c53616146d9d5baf8912249f264b1698d723e33456588d26c4c5454cb4c5d561a2c64a28d7a5936adc9d6616363564a49b2564932960e59996add144f5aeadc9c9e93656cc5773314523c47aa4a2c66665984da4c8ca4f33127b3ab6b35d8aeb124e53ad71ab73034666cb5584facd3a51cbf6ad9c516433769cec2ac5ab4cb34ec598b569cc672535630e5a6852aacd59ecc666050ccd573d2630d93839906434d94c5776319265977330b12fd3d378679626b25eb2129b3ab2da9ad3125d6ea3b4ca394a37927acace8b2b)
(k 8 14 0x12752c94a5b332c651966504a2d654dc195716f45978cb2ce8f2b25e9b8cb2ee7614f15246d9d56cb2ce6628eb9a6f4528f2d16e54d36572129659c7d2ce561669f2dc65aae671929626a32e83452435909f5dc9e66083358fa50c9e56159adc9c718d39bd2c112379376b1428328e4e515aa94cad9e242a7d6c8c8cb34e434b13f334ae8e38d374ac5194558c4fccd761a2ab27a88a6aacb3dc72712d678732aca2964d76597358c9313f335dc667707)))))
(br 82
(br 157
(br 154
(k 7 12 0x12d5152b0bb42c8715a9f95858a8c4cafe5b0f0a35d8538d74da56bb2fcb5858bb87c9cc09b24aea29c88f38cab1945da04b6a765b111b254cd54dea2356731f1965d89cafcbbd090f40ebe32cc92ee6721)
(br 150
(k 8 16 0x11b1665dc3c56c84479562d4ca2d4ab2fcbb409a54e88f1959d1c632a53892e84eafc4eaecab388659a2b52ed0a2d451afd324a43ca055b0b0bf32cb325ebb87854eaa98db440cb3aaa6e98d463617671214ad9093135c88a5e56d7c6bccc95c1c9985a6c55a8a54d67948ab9af53177454de1e16a55966cd2c5678d86597671214ad90d0c204979498913a4a5372771271214994e61e615454a46ce24712149916b398d88d99a2cd7e5d9c48590aa45192b55966156c9222bf7189f2ad0b444a2c3d7650e3727)
(br 158
(k 7 10 0x1371769d354a29371769d3561f2b0e587a8b291362eccd516165a5452636d26698c2d5225745a1c5c4cea311146718c92fd56598c39ee72d146bd44d95dc9c65976216bf2e6a5aec859eecbc59534dd45d08a9a870b3dd03af8ab3566721)
(br 162
(k 8 17 0x2c25461f2f04b952cb55962344cd59842d224b93a93152e32cd7e214a1d85771b059d85772716797a6e38a4c9d2cb2167299a5a952bf2cc6ab8c74967612a3378d871967614de4e1d250c2e57412868785d97e59d7cb6af69b147b68bfbdaa4d0acb438d8b52fc59a66a4a1e838bf35636bb93ce45245b55f4d9535550e361ae6aaecb53344eafe1618581554b1d6d2b87ca432cbb329129588191b512a50b5f8a5ba487971566e6a5d84d51582ce1ea5d84a5a6ee92b339354822c3055cd37173659aa5d95f6ed093750ebf21)
(k 8 16 0x2b559584a48a9b4ca45864e54aa339127b4a7246ea3412a22ec599768de2c59d7ec22a65233454e342ae3751a09511572198db42a5438d91b63551a082fd6b1b9c91b42c5fc3e536509b5a9030bb4896b1b47ea22ec2ee36ab26697d4c8bb8c5997e4fd7631a7299a5ac6d5626697d7d43a991771ed457d438dd843ca864db56723343a56b3251135636444d54de3f511b5584d58da3f39a0854e042ed338d8e354ce48dd442c4c92ee9e2be4cc6d375f8a942dc7b509b72aa281356622156121643d1f42f4ae518b8d90b99da45a89b2a61e132a98fce65355)))))
(br 152
(br 141
(br 170
(k 7 14 0xc73542ed9653aa25496e0bf2f54d3347ca7544a929dcc54864962cb192ab19653aee165bd3c4852f6396e5d93325ec72ecd55990b11f5b62c8ba5f73658ab2de6e14f0b216ab266b72232fa7a6c1570316a8794e94a4c40d53a7ac6838592fa88c7132b320481a553645cab5496ebf06c8d9afaa29b1b2a997853cbc97a7ea7afcb152e162fd6ee3)
(k 8 17 0x153091afa829baac5f98eb70935f98e25e9b08748c2d96284cb365762fd5f5cc65d2d375596e1dc4cb6503122a125e55a16cb1af418cbcd92e5590bb9a1e9ba96371767196642d961dd1821d7e63993032becb136a11539cb66421534bee6531765b9dc5b8832ef323de82324f626481539d29b25e8bcac0ee93974f79790ee342d1432c32ebe75153446be872661654c88a82632a685a1c995b8b2b3521266954445b95242d04569365fc2d572d19a96a72a88f759d4b4bf463349d2a7124e551b792d1334509166d950b0d))
(br 129
(k 7 13 0x12f18e4e9c6a993d5565e21e90a6ee2752861662e90a9ca6cbfa28e35eca98bfbda6c5fc2eaa15256b1cbf9ec5c8fae2a98cb26e5e32cc7242bf0ad5fe561625e9b25f0b50e2e8715a4f4870f243cbca363896a8b0b2732f45d7e9914e439554d63e4d62251442d375518e5fcf62e5452d5553d4d642ab)
(br 149
(k 6 11 0x12f51c43957210cb5ad3e14ecb252bb97c3c2fcea32c5f997a757d0e485330b54cebf2d55896afcd54ca530b0a9aae5a49d0f9ac7c3642ef46b793f399e8b31977d5068b17)
(k 8 14 0x554cd36497d44544b5366c6546a60eebf17e9b51c9c4cacaa494229c7354ca393d14aaaa24456566a8a6ccfc518c7354ab2ab1f498bad15556c93f22d432117e1ae5fa6c8b17e459d6be2fca0aa7951165dd7d0e2dc49946bf4c95f5d51150d572d2a258d4753e8a5067e18e479569327f5328e422653f47e5a063a4e5e4fc3d1fa582b53d90a5b0b1458594f4fa5f0f0bb2ccb12ae7a55d3f4e55b17a1b2c28b270ea2fd0e55cb61616a6ccfd272862c4bf41541555379f9757288593d145db46b78bb2dd7baa8c72aabbb189ea7e87398bb8c324ad956274f74dacc162e32873d548ab5cc58d7c9ed0d36cb0b1a29579e89baaaee2e27a56d6d4b1ae45c9363a6c4da8e4fb2c4f89d8baee1e5f52d5563e0a34f53647d0c5d89b4f556d70ee223734da9e2ae7a56b2caaa8eaca524b472a8a9e1733))))
(br 162
(br 144
(k 8 14 0x2ac9ea5e8714642863a1d27571169fa844bd3fba8ab27ebb2dec2d90872aeea2ad0b2d1761cee64993f51ea651d465cd4f4f49ad84b988710b2d7bcbc97c3cc798f4dac2365579ec5e862c2e543d07a5b2c85a5e54cb0d0c2ad5351e7257e7f812a653e5f7365853e8659b1cc910b639937311a4db2d424dc51e7e97d84afae697dd4559662a59628717287534bcb55dce5b2334318351c50e55dd432cc9baa165b1b13e4bc325525896b831625a97f5f3185fce42fe7a9cdd4f722e2e324a72367ba5ab52c4978ce8daa296afd0e4d4669c46698e64a1448b545a97f3955c0c81881cbee2354b75646ad1c429432f43881cbd5652ca155e532b)
(br 134
(k 7 14 0xa4a669bc5c24cab65942a490b5eca1042d84b0d9f3a57ee6cb08530ad257c8d48d265e10a4ca6c5f922b39b85f99b491225a952cb9cc6c3348b96a4f9de9255d0a50c9c2a455a74e2143b8abe63146ab1528742820ad4852a5332d10ab88855589b28442d95578b841196570b565942834384890a53b2d332b)
(br 139
(k 8 13 0x584c7b2c8d93a38e7f4955cad9422bf551375b1c7436584cd0cb7a4ccc5856650aaf270b7a4cdc56db256cf73359616765aaf5597a4e594b3286564bd7b365659bd045489faae49aa49d388b56a897a1ca1bdc2cc8f40912cd428851ee5f985812a533291c665a065255740cacac281ed4aa8290b2ac5f956cb40d2e4de8e4cd2f2d2baa1450d7659d845ba65b33d08b599563657640ca152450dec95db53646c5fc0d331377b20695db51a55c9bb65031336592681dec95db5521ae4ad66d90b36cd245aa856e364a11c659abea9a5699d264e292aba4ca116635c832cd76d940c245762acb32a60a176b543933668b558b2e8739)
(br 141
(k 8 14 0x17b20a9488596d0d51136b6aa238ccb29cbf43d1c286c7885c0b2c5d97f4919a5fd96522ec5d9d25899b29506662c52910a8717e9996c2c2c9d2598471f465ba4a10b53e8cb74ef46e12d5fb8c9b10ecb2cf46414874a4992d2264cd365364692d3650354db4659b25c65a17f395c60642c9ba4d7c659b2a4a5b51aa896a52b5196a90de49acc82a5229d0ebb42cbcbd9055ce867b933838d50750719a85939299f89ba0e42aab4124f29b584cd975541caacb474a0e4ceab4110aaaa7f29af9330bfb2a9250ca45fcb6162ce4d97e65a569b8dc9ca5296e8c5face40d2da7a6f551666592b4de8294a5a8597aac6c942176364b2a1d24a10e84ca8250cb39cb64b3a86decb4a11b84bd539cb645a99a6cd24ba9332daa94f4dd272854918e5d942a4a5b2f25a6a976f70d571a1caaa8659b350ab7)
(k 8 13 0x42a5a6cabe55ca18292d364a12150e4b4a125e85558bf2d53225e6c92d408e91f52eab0bb2c5966a97e8717e999595710a6a95433666958cd32e861332d978b52dcb1aba5c749323350a8194c2c29cd72fe162669b598a1a75762a33352d4357ca1a96632659628c8b2ccbb938bae0c8533a5a6ea42d7cad9162fe165da1c2fe165992f65a665a29697aaf0b1965997733948874a49927c5dadc948cb4ccbe570f)))))
(br 147
(br 141
(k 7 13 0x599b250d0450ce4b6a3e508c6adb11a886ace551336930d272a488594a1b650b12fe9242e8e26dbd12b892156e2dcbf18ea717e53aec3e9429b13242ace5e15250ce49910d1f48f286a62fec6a18a1598dd07215572d)
(k 8 16 0x2d45388729c7629ee64daec8b2226ca3e42aaca0a528b88baecb745888d3d5b41d3625b813947d5589aa1a96aecb99368b0d99aa5aab31d4c86a524e8812753618d3f059b389e25b6731a2f7316a42d8c9f89d2d66a96d4d5624264aec9099a68add168320e8f90747d564851653d074d9cc214a656cee43cab479064d52d4f60e0839696c524a61ed06775f823cb63bd6d074da8c5b93e4d89f1d48716a995195f10d356164fa1d175d88557c9927d1759862485486a71f41c968a39aa7b0b27b1755cac47d665d8b0ce447e23515261a364a32cca49b2afa0a94aec3dd1fdea0e90aae6a117485665db646ca8455a2f499eccc9694216a6ccd4de8a329c47aff46c4cb450cf4344c9968a19ea161628cab838a4ce565142275b217655b64a942cf62ee3))
(br 107
(k 8 12 0x49c3d1712d55aa246c7c53e3e2061e4fd39252bbab33d8bd0c1aa4ecf65e2752f9aa521566ad54aaca472aea26c93bb8a9dd6da1aa91accd450996abcf64220d5314eabd0c436e64194752ea61c499a1db4266521fd57868894e9576396c2c1275351e6a27b378b9394f4afcd64227c8f4dc9d96c0ca4a72a89495044cd465a26456e3eab4a66a43ca1c5c486e64bc2e7a12655b2c96a52539625b91755c2c8fa2ebbb18cb1358f92985aac47d56bba794357d0b2dd412bf390d98bcf490cd6b333)
(br 172
(k 6 9 0x2733d4dc6590b889438b89cc5eaa86cbc4ce829cc7c22eb354d3722e85aae7a86cac9988b4e485d86ab21)
(br 167
(k 7 12 0x15b2568e93286b71d32f2368f90f46d3328695a1e8e4f91f97b2c21e8e243559793f032a69989794c99dc49ca5e87b99555971a2ab539f8a9a5f1b41ca1c7d9647d21818a9a7f2d95aac10ab0d56422573fa09652675594a7b0b)
(k 8 14 0x21f2f4b443c7c4e62e8f92f87d0c3171fa0a7a9493f554abcf642434a9a1b832a6c198c86aa75f073206a64ea1a8708fd955b290e2ab96c2c978872aca9c3d119693d90c0c2dcaba08aad065e90897a83559c9559497720e97a6ca1a1c3a8b743956d906a9cad4a1c3d2196c6c1174ea5255acc55d0e7a2751b216ab969614453986cac9c9499488dadb4122f39828b2d049fa6729524c2ce61a0d92d63647d1799ce49b8bf4dcb38bd045263699ca6aa5dc934bcb721b7118f5df0651d0b4989b50e5e750a7a1aaa978b343d6f5f21a8da5650d9681a1c4296556a732916a998a1cbc95cfe1610b538f8851fcb581aae5a4a41977197a5a94c3c59c467b63))))))))
(br 72
(br 152
(br 88
(k 8 14 0x25444676a72220f8a69b22243d1b9dacc46d450b34dbc94dae95d10346ebb65093a6d14ca4cd0b29a7d8287d3a9555156acd21687a36236a72cc8f8194f26ccd5744ace4b588895a9c9b22c3aacc8d94585b8cee0e681aaca32ce3ecf21e8da3e4e4b51663f8892f45c871369aaae060fe54a4f174bc4d5455aa9e459c70b3b89ba8b1743d1b4d4a2c2c208ca9b49afc42d1746e92236779d95d8f845c8f26ebab5888ab51469c6d26bb0fa5368a485459a97d335394844ca222375fbe95f50ecb5d12f8da4287a2f4528b355a844499aead411f1743d1b4dce4eacb)
(br 76
(k 8 13 0x2144d94e19d1b54b1c9a996ad0a9aea72a888bcfc8fa288faa449ab451a06959a69d9a8ad1269d6a8d338e0a40ca728ceabf0e2939364ea0a04d40a8e49aa50ab314b4384db4ccb748a9a82afc2c88cec0ff651d4f2479119fc5d7e25f0f0d387d4443e228fd766a43c7b88f4fd7e97c5c2fd2633c65cbf166a88f43c6e8a1a6bf43d1147c5f849a22bf26f162fc9b6a834d26bf23d0f1baa88735488926bf1ee3cb2e1ab5)
(br 79
(k 7 13 0xeb17216818499424ec2d03538851549f9a487a4e8154b1c8b9ee22d0b3dd175490d2430b12b173dd42222a74eaec22e90c0c90ccd369ea5622ee34dcab435422ed3ab305a27288d7449c3555be871a571724f0b136a7a570fb28879266a23d3722e85b8cba1245d117b28ba8529e95c450231c71b3cea43c4dc5daab5)
(br 106
(k 7 12 0x28cab10e55926ad2ae8f893c0893b591124e7e47a74444872054e5193647c8d9dc93127212bb3956917272aec6d3b2929d9dc9cc443b93b45eba9cc7c8f8f78da4d3abb15a4ea6652d2f21ca12b636c72b29caa22be56e2e9dafc9d92655853a05a68723669aa321ae8ab34d3b05ba8cae6a55ca121443a4287a4e8a17e718aba7c2c46d0e50956d3277352368ba6eaab5)
(br 85
(k 8 15 0x18c8db1c95acca2d3446ecaa6b941bd7e954143e8a31bca2a1a36a4d0aa920a51ab237a224a8cb31cfaa10631bc92388daad0fa26c1bafcca46d0321acb27ab35350a4a85190e852554247c2562e8da4e9a98c4a8652566b0b12a9b568638bb32cd4e52553a10e90d750d55469551ae9114e61a26eab7d19685a368f88746c964995588d9481a3f355a9441bd355f98e4a8da1966f24d0a508e54e49ac855a1359fafc32a0ac72ed3a69222368fa1263fafcca23c95acc47d350a2fd2a828729f4749944d96685548a6a14954149396d8db948dd4440e6aaec855a39434a55054e91f124556ca85093b3487486ba9aab4a7a57115aa041269b8da061271b40d2b5f8635550327b330c72b5991b23765236e555596196b31369eb1d4227ebf133858e58da06c74e95510ecb1034d91fa7b1c9cb3d6a75)
(k 7 11 0x24e36a9049c6d369ea56175474d457d0a8124d5224c24e367550acc4986540942bb17646ce3438cb14671c1466aa290d34909cb351655350a729039ad75024dc5350a50dcb1b49ab432d0e4d52625c4ae9e23c97719ec32a4c47a1cba29f551952077d5690a88d744ad0b4511f42d5a88cd50238ceab5))))))
(br 107
(k 8 14 0x23e69d2d4311f65cec4bd3d90a4f0b06f278753690242d8e59ccc4286f24cd223335468e914d3a4ca35394479668540aa48f90b6388d2157659a8485a3224e2e4ce3e9d04e63e9d5db5441ca165881b1d4e31d5240c3c9424ec5d669f04be2e8faad965f9669927654cee88a065161628b034cd6622f3b12149c0c49c2d7e1d427f3590d4c90a3c534994ce328b93927f4d90d159613b5d13aaece44d505256a72112f6589c9dccb9d9170ca7ba7f2149d1576b1)
(br 147
(br 88
(k 6 10 0xa31ccb3166d32ec208daa4932bf15acd0e95d9665259a2655726b495f9dc2ca72d2519ae9534de6b111565999a5f95d4d5771f)
(br 76
(k 6 10 0x28c56b8d1b1a6354757183b9b2a2c2cab4bd46bf21e8fa0a34cc7728d93a84fb450ab32ba9a885cd53b55cee42d652375d436228f90ab5)
(br 79
(k 6 10 0x14f14e4dcac35676959cca2a1695a8c25f4535677431a62a6a24eccc26ca785b1c95a6e45d364ed2b398bb4ae8634c8ba76bb2ae66b509d4dd0d87895aac95d14a4c362eb3)
(k 8 18 0x1c6a91c6ad1c6959655754528636b308fcd6a65763608142a76a92868abb08710b21ae82ea72a124285a28b328abb9aad4509b246e762163e33442d2456cec5d98ea13644860a86c7c4ed493662e83a3e4bac8ad47cd9284aea7a31eca82a14509b231d0a5107338d7e414855d98e691d4de1531f1241ca90d75059d84ee0b414863ead085b348728c8d1d519486ba2368a2b60a5261a854089bcec9596663a842fce256a762d65631e671f9a81d56a2d692274206fa3aad6a30d11b598e54e9420a23a902cd21d6b5d1a65d96a50cd622ab26a9c885a2881222ab28c9b4a93b1dca0a7290c7d5a524479dd11135a8a731f4e89ad9c8f0b74921a479dc4d53b11073559471f5f83b90b5151455ccca1c6d8e17655937110d343d04a8c842ae922aea30d276999a64d91f55cd4508ee42d156ad5))))
(br 102
(br 88
(k 6 12 0x11b4bc46eca6511b65a3e7523647ebab51334e6ba2cc8f59447d569baa62363675a6c445aa0b190499f69a2d6ba4e54daac84444eb3d0998d6ea605192b321a689322e34e428d9948b8a98dad67345)
(br 79
(k 6 9 0x40c5449d819030d71741d96ab0674158ea90954bc9593b99c652181847c65214ae1e214954156d12f24d0a4ad153b8bacc8193b999338ca5e9094743656b5)
(br 103
(k 6 13 0x40c24d4f1b24281849ac7374852f4ec9d9dd198d9174dd1b28a8195acc4861626c40acc9ca428ca4e3620656ad2729088dce6aa174854e68ab5)
(k 8 15 0x8d1467510a6c92181d148ca2e466376328a9ba373b0e558e669ba561ef494ec4a96b038c82d4635119cf78f8854e43eabb4d90869ccd2f4ac97a563dd07a4a7681c643a90b1f2570d2072125d643e8ae308fe6c90723d0a3648547c56a5f3b288549a71b47c32c8f99a5e9da3f190fe30c84d258d3b2776b23e8ca43593a9bc0934d214ad2570b08f4287f56c5c5690b1fa083aa161a47d3b095a690a611fc429d642812168189b2ce669b81c6aa59a8741434468ca1bd3f3a8755ace6360e2a695a42d044ccea5ace63e4bd4d0d2ad26ea1a3e3e86359a143491a3a9c6324bca69964de771b145658bf4de771710b0329aaac7e429326e2373b2cea4a3e9d917b1a9f334e6ba237515245654f5ace61a27e8ba36e506323cca2cc823e9d459a1485a569a594852567b11))))
(k 7 14 0x2ccbb2d62cd27411561dcf716aa749ce4a7aaaa6c44a2a16698ab5ad4550511aaa86166d342e662d469952bf9bc5c5f8b18d93d99885d166b1910f446a26c8559ab55416722871743e8b2f0fa2ecb5a19457494245d672b1aad088bd648dd1c5696ba1158bb368ad4bebe3566721)))))
(br 107
(br 129
(k 7 12 0x27c8594d21e322762e47d174c89f1214fd7c49d348ca433b28e9da1c2429ba2c5d92a9116419174c946bf0a2c5d324851913b174facc8b92619a54c8454c6424d53172428b9ce8a48490d4c99a2e2766390d150213659c5c4aa6a9319a9f9b8a922eb28ea46517a2b34bf4789cc5ca2a6b1947d3ab1)
(br 153
(k 8 14 0x43c9763a9c8b9172d9174192945d5387adc5b99ab12766394e12688a5acd588d9132852756e9b0a9b18a9a89454644ac9d3a96962252aacbc669274b1433d4858e0d6a184f672aa509b2a4c5c93d4d6eab077a6a7a968ea28f2da29291d6aa51d4f2ce4faa75715385ab70f14985957175bb4c4f93522f456494e085549432146465d295565e4869f0b25a94a430713154aea2a450a15a65567f1710aaaa6b1f5592d102478eb5518154cd4464baa7f175487f22e6566d1562cb2422ae32136b727693878a2b4c69a83750a94dab62a51955a77632b646556a593627e769d8b93b1dd198facc45d0294885514814a54243d1f23f174e87911240a75aa22293a544ac5c5493a50c1c4b4d2aca631f5592d2749ca5a20e0490a724ed649393b549494ed3a5ce5b4528a4acc562bb)
(br 157
(k 7 11 0x8b49ca9cb457d1649aa45493a54cab28a9366ac45588b24e96aaea649afc14e872a69387898c15555161627cab26e938b887a4e85a2eb15fb4c45e8a25b0b41c4e5531713fa9a8651c7d56514811e4a311741e8a43d1f9aaa562cb09f5bd4732e2e8facc2053a11240a7447d262248f379029aaa4a7a7a83a855609dae88f96a725510490d6447ea694cc48ba5a9088bce53a24c815ad3554d1562bb)
(br 161
(k 7 10 0x45adea70f1665d90a52cab2dcb2aed264e6931724228a9387854d574f8f8b143d4b23e549625dcfc58ce41678f5967ab0a33458bb2c4f65e9aa621765ba8495045aae9e98aa447d5749996b19092f4d494a5ee50b74a951548e558c868a29c64aacbb1924f553659535dac4a2a5255ade5b0b)
(br 165
(k 7 11 0x30247a4296aacbf1aabb24296858c8486a8b2db99454b6c6930a8c85274b5562ec44a4d635324297a1e54ca9aae3e15293153532ce2ecb2429b95f54c9f9384994296ac4509274b562bb85927143214de2ed3)
(k 8 12 0x157094a74a8aa66a98d3c0bb4ed5d5149cbc55d354c69ea389309394b965f4527a4bc50dcd06699570e5a294f988a99a9479edccd349c842759226c8b5b94e588b15d8bb2ac6c9cec622ca915745adcbf156bb1165489b22d6e2ad7e5ddcc55d8d0613357524a113a55aecbf29250ac5a727126ab84fdb54520c64eda5ce8a932ce3190d5152641d8e5e2ec8314558b4c5893d55d8e4e24ca2d8cd3a3cb42ad479082dee72116213abb22d6f2d87849c3e6e28aa48c694aecab93850aecbd911525365257648596b1264a289390aae2e15294cd445e53450d91531f9aa62284cb55e7a4d53da3c846a96e4c8a4aed621426ccd5311b341525572719a2ad7e274ab58899334952c64e2c45b96299a3cb61753))))))
(br 77
(br 152
(br 129
(k 7 14 0x4d44ea9ca6a7643a2ea911754afc4dd46538a36483dced17698874bd17658a7c2d3b45d2f5fac41625f9d29fd4c2fcdaa4ced2f8d92f4de222ef4f4bd379093716ad326ec70c23a962cb28ac912abf8baac97a564ec4296a4b1dd3d908958893734ccb3243cb1e2e9f2362d4858b88da2eb56991146d176390b4ed2f16a54c5d7e99)
(br 139
(k 8 16 0x354992b4a92d44e53a12acd162b5274ee15a793255d13264d14b542d244ce427b9622c4f7a18c92428da176d1eeb69ba5618ee518f3919269c8469ad6e6236959a65db94a94e4b5b29452d539a4a84534a9a7f558d8b3998c72fe16132bf698cf324d31a781508c72cc74d6d372fce318e5d97f0b1375a9765fb4eca26669b355d133451a739a4a4c4aa7256d534ad33254a1728e5254d54e8bf34d334ad6b111564f842aad262159210abb12121c8f42aad424c9394147515266d15624e47521449b955a222aea8ab126686a722a63ba4d11ae92fa2a656acb11b574aace6f623c9d4de1e15a50b9495356422e255ab75d1caaea73555a8cb166d342e673b)
(br 141
(br 91
(k 7 12 0x20496a9a8528a9d0874a4f2b507b24cf2515554094f57d0b0c34121e4b6665ac46ea952ee4cebef7133554b5ad92da299e5d992b12a619b493668a3669a52511366ab2f153968834cd2620d5f2573350c8459843a7526bf)
(k 8 15 0xb6d35291c66992c506ea204c9446be6316238f1e7b16233521a6895a0a524de976b065df4659428128aaab26bea49335315a57d3f49c9729d926a88725c9fa9d27588bf4cc2c9f8994447bd052963c9bdad9e48469aee8731c54a42a710e6394f3fa9a4c15369a7e87a4cc9196a19c77743867ddd2e24d6b32458e9cd4a826cddd4e24dee2c45a97e599ec59a4e6f3b1326a85899349292a136464b2e8a1626aa4cc9a6858e8c525114cb1d3f12688accadd4eab2f106286fa6353f1429b9bed610e42cb634cb459a153b15a58b2c54a42a1408a729ec71ca54e5a2d6bb2725f3788869aef5329c67b1cf710e53cfc54e9eadcbc97cdd2636474aea5093749d2a852a688a4e9d12a42aa592ab))
(k 8 15 0x97a8f2b2b69da5699c846385b93ecd2fe5613bb1946a1cbc53a4c4cd4e9f6594709f9bceda616f2b094dad5f5bccd3b5dc3ca299a28cadd749d334d98895f9585aaa32f0a195d148f16e9d16349947298796b2b7112c6a4ab72b2caa6a569dc3c5ad3f4ed2b66a7a5fa975f146888b9afe1a5165747968ab2b4b51569513e6a8a7559b44a9525a8d52ad42831aa638c7b98c9a9d7e424852914ea3b2c6a96e16a6ad7d4e3568f2b14ea38cd3556f4f99945274ab16ad5153b98b1a0ca395afc41ac623c4ce4c6aa5363518e9446a75b1564e88b398d9b196b446a699d3c4b6ea88b8e4f0b))))
(br 147
(br 141
(k 8 13 0xb79cb64a12529c89dce45896f494a5cb650b73b85a95264d950a0b3d0a056b51cc99d96116e8526459d04a38b35bce5b22eca7a6f811ca95a6f410bab5a8e5bce45b93a5a9532950d14af8e2429794c89526485b2969508b514555932d91765aa8672596a20a7719672f2e6ada875351d65a4c34948cd3de8a192851de920b559d05398894950d379d831cfab6ce5414a4829ee749634550d745d9664a8b35086f5ad475687f19ab514774aeb45588d134cbf25ec74c854ed66f10ac78a1b5a0459943115583fad2b2a149512a42d159210671aa70d0e6419f4a9d0ca12cd6f2d)
(k 8 14 0x5bb8caca8f2b13e5596f330b742c645f9b22ed432113e07f40b3cb727e5628e87264444a158b3c9493b9b873215665aa7da654ca9cac4fccc3250e11c8767853d15294fced770f1761535090a96ab4b1718bb95867aee7621f3b4cd3e2a6d313ba19432b55c1caea7aa187b3a6b62b6514d554e873b5d89daecb5121a585a93ad59daa61333ba1accbf699450ee42d2511145a4921ada7aa115bae9595a541a29593267b3b718a1a1a50aec214a14ee8ab32764f50a2a542ab95c5c56d46998e6525c60e75b17f49bc8adced49749512a2267612668ad9165a2a52850cd106bf28e562acb7adcb41e4892656a4ed261a18ea91524298eab1aab509971a563669eb722296ac4fa2b63fab4b12d4ab2b616d57534cc2c6b6a34793d1599ec1c515654d59228d8e6ad6c679ab4f1766acad430b))
(br 157
(br 139
(k 7 13 0x2cc2d8da41d5b99aac5fb944deba9d1339e8b699b6957682a9282b50d55d97e59a669b8a9978d34acad967338c8bb1535523ca12ce822ecbf2cc4cac2a99ed145aeaa166d3b08d0b1e9351e861c659b4e665ee5e2b3652b34595ce4238d63e966748a92acad2fcb52ec56415454f42d6ba1c539a2a7a2bd085096a6ad745896a5d97e6ad14a2cf4da56e6721)
(br 141
(k 7 15 0xa1b347ba0ebb12f9bacc7ba0e2c3454844a8f7a2e3d0217e87352344e25fe847ba0f8f4995519e7d1a653b356d26f45a393f334d12fc7b166cf4bed62d49512b5588ac4196a9589474dd660dea3d14d35a8932cd7e9920e1c4d92fcb30cb839ef8f4081f4daa4d3d2f29cf741c59cdd26b5a22ab1664857651d11555455ab54266cda086ca66955565a355a157d33908a1a9c53cdc5fd1e8ac9)
(k 8 15 0x18725c53933d0a0453a4ca2cd48392e53a8f2b1435545a966cd2fca8cf68a17f771dc9730ea7a9a6e56c5d95a59b3c5a966991669f948bb41c970faa74de5621c9712bc3a9d3797c3c2d4a396a8a998659772d1763e91f338385896a7d13b4317669a3c4bace1e4dc6899a5fde43556a7d16b4316a5fa3ca1ace0719156718aaa9ea634e6e4d54d62c7d16a8f13787ace3216a7d3a4b3286564f55597c440af1617e5ab4cbb36abe29c7d3a47492e1f4e9539b55f0daafa67771ab47859a157d33334b30a751da6b526ebf8185ad645a904a28fa2d6b26d1625ae855f1625accdef21)))
(br 167
(k 7 16 0x97a571143c26643a05564b54564c6c429ca4f72aa2c8424d3320d6e8391b7ba1e819214a6164bc5363687cb5214a6f25945bd15d27d151968b79c83e9d31b1270b156a6c0e4246d0b9484aa16b787d54364cb41ca2c0e4240e323244095364aac969b249b3c62e5a515b2b78d89f1538dade1f4306494356962cf27eab8d8ab81a3c152c9133b890eb722242953b9953c6a7eab8d83badc9334e1e4ce170d)
(br 172
(k 6 11 0x40d1916aa2a0a9e888a7a7960488da5398bccc22eb39e90b45e8a22eab09539567375169a45d0f86cac1d27ba2eb39993f4ce164f6072f26695823cb5a2ac59643d0b49a0721)
(br 162
(k 8 12 0x8d1b2288e245d3754a4c5a93a344714a9bc32a0a72885414e54e9214692a8121659b3c6396a59a7c4b6b6167499b8d92a72da184b66ead8a7a1c6e6625b1b9589326640cb4d985adc24e86ad92f4dc399529312b2d1374ce864dd56858d9434de061dd031435ba148dcfe56c92362a64deca4e6931b42d2629a388a4e2d559c9f44f62e7bd0c8da3d964ad3d16b2181975242329ca710fa4085bd0d7923cca72d365ab1)
(k 8 13 0x26e978a98ba4c689b2389bc4a8c238c444bd378d88725e1640d118ba0412a46acc96ab6362b61695b3c8da5a81926bc896d95053e92b598cb16a93a19394f52daaac450c87c6d03969039785594f1b998e91f54343656c912d4a539ad95f167499b8b5366862872f4a48385849a23173dca09559bab629e871b42e6610a2671743e226cd340e6b387cf48da1f2d95adc858b53663619f43878b12dcab4b67219696c6c96c2e524b53d4e446d0b499b296cfe4217e2d50359dcc5561619651e5b558dd6c6c99681d0e5e50d0d2cc224b13ad94a1966e52d6576d)))))))
(br 67
(br 147
(br 81
(k 7 11 0x1730ef5b50ca726b1f0531635b3b8d52c4ab4790622c8359d4e2d4bb83c2c9d8b12ae0e214a1a1b4c3b9164ee0e25268d4c7731ca2ac616e323e2b47d232a709985a0cb60ad6a99b0b19b3b3b8a72b50a0b769e046a9e455cfd432b)
(br 85
(k 7 12 0x1072c70b4ac47d0b9d91f41c9fa9e362fd6323e838a153d4e56730a95f9a24459a2a4b513c64cfd1731e364b51147ca195a0c30653a82c919a81a98835b8515931b9d896d4d3b95d0caf95f54e0e2152b53cf741c40c6d4e0a942ad51ed312b5ba428c88b29241aa695adcb1858a13645b992858b95322e0ee3)
(k 8 15 0xb118e631cca18a12568510a50912d5539431063bcad3e112a7088c2d4728e8b9ad6a53a657e54ca4a5b1b15328a73b3873a7916129a2d9c50a5b4f8da9c42885538855494546d321dd574452d2153a29d814fd432b0a2c6d4e41d0d6e1dc9f099256929d9479693526622bf0a1a2a52444a18da9d62d30b18590b45e56356762771f276a709d234ee53caea6131afcad1b13e95a3e47cee2757e53cec4e89d3b93b46d1e102d53254f530b54e92a53d8ce612ab1162548b12dd3a4fcad0713e8f1122cf5329f1b4ad6e4fa9da64ac4ab3cc9418b745ca9b4ca9cac23ca7408a76488394f45accee86bb14e2745153a54b2576132ad2a58e0a4d9c8f4c53ad512a5694e995f9431458bcac1ee2f5b09596969ae9812ed29a2c6c2869241945505330b5b92d13b111765b94e1aef23e8bb47a627728562e3)))
(k 8 15 0x9f2c446ec662e3e5389f8ee8141839a9d6293041c2d1b236a750c43d1baf906236932b5b8a71524aadc931029f5a8948938da9d62d315a5399223ea929cc949845a9c935885a98e8322d3f031474454e4791b4648ba5f4314536c2d26206a1ac53ecb28683858c1da62b41dd06b720e9f13f65a3e36a0eb18590732c5b94558c2e5625698a76ad3249f11ea2ac606a31199da8626297851c7c8fd652620d6e4bd3188cfc4086d15c8349c844088349a232d85846c5d076988d14ed317e539cc34ca9464da1c4a92ba929323e5391e83d0c4696e2789d6394f9fa0e362232d4bc2a57f3109a47aab2125a23e9aaac7e062c4688e258d64b70a91b89a9fb24269415355f4bc54cee7e4b5a294a0656ab))
(br 88
(br 162
(k 7 13 0x47a24478da3e90245102b51214989334477478cb8288923dca32cb3099a4d976b197970ca82b4465a3f62711121a969286a938dd442d819da5e9394711e9fced598c89327ecb1ca8da7f3b9092728e9dc867b6124253e6226303ab9074ce762ac45112e596859e2d75167334988d20451893398fe6525f0565d34a491b498b31dc939d850d26a3c5c23526a3c6d9739)
(k 8 15 0x126459e4889394a54e47a34812429ca24a493b94a72536635d1164989323ce223d0244cb4be8499e489a6cf4b688fb4a724a5314e6ba0eeb323c89a686f9e9314e4479568d869da539a9cb44e56f55a36a9d344e556b0aa73dba9d4535318fa921671f166519de76116479bc8d91f4725298a05964a49f899d36765369f21121a6cc48dce5270511e498da3890246d1247d1b4448da9294a6246e735d12624c8f3e89dda5024e5134d2073d329394c60a46caf9fc698fe38d0c8dc9ceb6508dc86c24c62246e721029325c8f3124911f112373996ad48ba4245ca7d2c8fcec8bd0d9650c94a42d322e8face66204c4a9ab0ca453a3eab858539568d25c8b1568f03bb2cb323caa53dca2425d585395aa4e3755))
(br 79
(k 8 14 0x1034acbaacaaa88172a0a5ad6442d034e91743d03548b72cd1a2056b45145596569ecc432c599974522f3199883a6e4b81ddc25ea1a9e164dd3f4be0645c5a9570342d454c6665d53d4345adb4255665ad146487740cc656730934454e4ce566590b15acb87a0e18ea9116ad222ab102b581d3c45e9628ca785852cab8bace6634ca322eb32168baae572712b32d561572b26f03252cb56853c3d1714f0b26f034ad6a1e54932d2b24f33233031334ec5d673b)
(br 100
(k 8 15 0xa712e224952354e4f52d2055a50c835483da9e068b15a144754153b53846a9ca981a4ca296e53c712de868ca4e29f4349d5a214d95153a23e83d4d4324c96926835495324ca99261ae871f41c24c734a93aa710a3992d4e91649a0e1628b1916e38d45432a42b54f0b998a928a9d23e539068b25aa2aaa95818a91cc3645bccd2a428a720e8a9d0e62f9514649d2b54e215064867e8b0c6c0a7e40a8a2ca491ec713a90742a5e56ab0959693f5d46d20ecead93b59d4e545312149525b655563e4f52d838a720e864c545055a8a5a9f8dc4492c559cc3bcee0613b2d4f49dd150323e83aae56a3)
(br 91
(k 8 14 0x2b70f26f1721f431064fd26888ab5365a20c39a2ca0897232839fa8c968ab20e7e938f8410a32aea611aab28e7e45a0e861a420e52a91e449a3e5165a8953c2c4ea3e1e54d4152953a8620d16514a9a869893754d43a297c6ca8a287452fd8c5153a469cc4ac9d664c53759449d2a4ecb51128a9398b5c69f496989511ad9106a904add5498f97e41a05571b11747d661eeb33d894ba51f3dd1734eb610a4ac5d1f5584469ea1a9e1615b4de82b314eab096d056650d4f4515b311a74f8dccc468772152a11a409dc409fd3a4b4854b91724e39c2d1628b1b21e4b1454e91a7313a4a89d11a732050a45e8b6310d10a814a91a57d174ec9d662151912db1971a7a4f1b1b242a5b0b095888b3428a2d8d27a4c5c4a8b2d4e5a2169b1f5593f4b439c3d1f1194b67e2161e8fd8c55c9d472b)
(br 85
(k 8 14 0x10b216ad2548d1261bc938589d3f89d0de95938934442cb2d1ad90933a824cea6956859185454e845e9a9cd15554689322237984569a52ad125693a86748935f86c92a429d5054e93d4b43a92a82b455a1469f955416b24b0da5f966934451a71119479064593f4689512d47d2e4792a7d11e4a9c46d12a3910747cb34b91e458bf4a9a4de1b48292a710e447906691668d49aa43e8da5354532823cca7117e3ed360a7292149c49214a4aa249d31ae88f96c456a1c47f42c9ba4ea324e3fa3c859263fa2d5a3a4e509e3d9a7051266c9d49591f4ad0756a153a45d0742c59b4c9597e569c4a288528e5a2ccbf86c9d2a4852b4a4972aaa2a0a5f23c7f2aa53471a28718292abf0718290a4aacd1a81)
(k 7 11 0x932762065d2066f2051649911222751198d9bc932c21fc8395a052a11ea9092478e67912b179068146acc2568129d2a2548dacc59907034792e2244b65681518a9a8b0313769a868cc6d26b508140d1e41881a568151859c6d26ad))))))))))))))
(br 123
(br 106
(br 151
(k 8 13 0x2769b2948123a9509b4392149a9c4ad023b92aa30a5246624ee3a9f2564ae4252d5b4ac7786893c851d4a8774dd3eaf15e0963191fa5abd064982c4a562cad3b518b50de4dd3e4dd26af10ea34dc0c2dd5e538a740d0640d262728a96b0d2929db445097324d5e4154553677210e641cad034dc6c6096a1d6369585aa6c9a91a5a48d4d9b606112b733d2a38c4da6b2b4faac15b939de92525574289f5788fb44a19435ec33b9943af89b33ca2a7e6e55c85179d862d4c908c53bd24a1afaa09430cee69b9573b095a29468e8ab4889552c7c4d91a6293129686a0a6ea5a149890d718e62ad0652e86af959211225a9a290e3d172da62aa32b54e36bb)
(br 154
(br 156
(k 7 16 0x2a619f2b5785da448fa754b4523f4f13330e4b97eaf19e9b10357a66a52a88d6af4e4552147d473b276d721a16e958fa432724299a4e8bd7c206af2ed2247d574ed049d95644c9ded4d66948ba77124b96daed5451533898af2853313a60d145fcee2f4b)
(br 148
(k 6 10 0x89a7c578d75ad439daae324a1344aba7e6e296ab211174f95f5564207f35e268ba7cd15a9174ed7416a60a7e268ba4227ca1c5e9745)
(br 164
(k 6 10 0x17e5da45571234114648aaf372aea08af35e6ebaad4bdaae9b89f277032ac93b8cabaef02bab048ba4e244c18e92745ebe1765a9831da589f2accf9bd143456a5144fcc51d60989204792652351)
(k 8 13 0x28450d5728d5e8d11a528e344c81d7d372a8459f41fd0e952b457a34db2111f24d034a94246b0428c7f55e2a277130ab57c5ca1aaea0a6f1fa291349d829d24254e2a2978120ea1db6ba19eafa7921302b6d74606428aa6c8f96150e42af0b590a9676454b55463a294ababaaf89f9bea59915e43c54c127592790da3c93b45c3e91f36a4c69a069f2ad8247445e64a2b0481a571511f819a751489172771f23e8bd7457c54c14e9154ad1d47c26cee40c5c48a2aa8c34438774f5274ed3648a7d6a9926650d332870219f4381933ab89f267131434699f2149e764851f23e9312149e769f09327e775313e86aac3c945545224ad6acf9b99924575095a65234509d2d7335d546820da1e56b21aa93349d0d4769759))))
(br 148
(k 8 14 0x8923556c12d49ca645389da5c8757820d6f134994349d7621b134ac95d942de275752453d438da273b4d93b2ec4de771351b4426d0e4990d6782b51abb34c509c6286569b8b9dc15d9d926795895a529422b499848a11b4689124cc245293250a168a2850912b58932509e6722af2b143174ea2c5b8af1f4a55a89ba6c87699810a59dc93afaa65bd5c5ad94305398688b26e42a109baf93d68cee2634d432dc55a6e5626ca51219daae8529226ca59d9dcaf09b89a4d769f)
(br 139
(k 8 14 0x4ec7f234284854a88540adc2156e5aa7c5794323d3e2ddc6830b54188710e815b93b52c204ee41cad3e2571d4bb4c2fdc62fe068b12b4753113a52a16ae48423d0e205232718f5f523312571da48b5087244b6a5a7c42a7443ab4a59d893c4cb18a52dc8d41cac4191f43578b727695a3448b4c9dd0e3ebb13e0b73b112852856e4ed760b742d5c37abc478ee45902a12d64096e52cee2608f4c677135f871c9c9da92849333116e40d3f33ad884c8533085a494246d5f2714257cc46992e2dcb523840adccf2f84725d1f3ba1877214a4a724cabca10b757aae9d88150c4c9d942d3143a495eab8d32fe76bb95a6c9d9223e84723d0e5289f2555b4d85b93646a548b5f899abc988fb4913a9c9164fceca195a3eab)
(k 8 14 0x47d334ec4d947272730d27c2b6a19438f89f9baec489434db4e7626caf9986bd3d451ae2548122c774dcee372109d9e46d5891b44c2e92652ced2221249cc564cecaf55ca98b78dd252a46d335255714e5193626d264389b44d6f3b408a492a45aac4290245adccf23747868a3cf426d573318228d8a698a517e5aa4c8728e52aad373b81828d8a4d927146c526c40a8ed343cec51a1a136b1459454ab3c4589da928fa564e51da64daac60a125050a5244aced022d6a6ced5752516b7958a9c4c93a273b277332670d266a4aae49d3316f139dcfc18b61556763067a1829b316670307d31531a4869d4d47ab9475784d96ec59f567081a49924cb15319dcad3f1d)))))
(br 103
(br 148
(br 141
(k 6 9 0xee95aec90a5668a6c83a269329268a2e95d8c2957f65a2683a575308b579265d88b5ec4bc5d2b4dd0c52d53898ab958a9d7e86b3)
(k 8 15 0x5554128aa0d7ca0d8c3d936afcdcb1af6181bda6cbb2cecbafaee0ee9bb5d3cb58285525bcb57649d5f25d9641d3769d4c25b535d84990a50e052d4d8a2c5c97d7c9790e4d9174bd5e8322e97a5d961429690a49a6da7431438b94353e5e1fc2bf1ec0909b2dec57a5a848d14299b4515e50da4206323f96b50e8aa0ad6265253f4249fa929aa6c8769d2c54e6ea19076594515d52d399aaa44d9715166a9f11a5489f4db9416a9765873205265b54151936d189827e6b132433769cec296421668334eae2c4a53a42bcae55d7fc78cd52ab45aa6466d368a515351064ba94ab9c8a1b944ed9a72d142ec9b28cde4192e55a945854ab5b48a516eb69a7451a73f4e68213b52e24529529b34d359b94555e322c6cd1a71d0a934f1ea9c4c5995269c2457c66972b))
(br 151
(k 8 15 0x51420d8b56f2ea7aac20d31868834c6a62437d5468b432a64c5269b82d9272bc73cb85e2bcef7323a2b66337162668b1506635b598516d6559319b9274c6b6b3196a7a6e934dc6c62abe11ca2e5f164f43151a54abf7359857c6d152a250c869e0a8abe8a98b2d4ba1c0c15246a4ca9a8d436591b26ebb4dcec419436597352d7613626cb7730af81996234a5b484d97c77b994f336828319697868a30a541a96bb2964188325936b3408bb26cb9a96b38d82951b4355e4dac6b39b9512d652df45b53586d0519135b18b320d369debc20d379708d4dcdc4d90341d3d572b)
(br 130
(k 6 11 0x1072714593d2c428a1c5d27a9a96d30a99674528650d674193859aa7270a1acd9a2cd5e56d4352d154f9c886a6c5dd8d4324c516be2931da3ace6e287175ed5d2a71d53ca9d167b1b)
(br 142
(br 141
(k 7 11 0x434bb24286a6c4b91e1ac8f55852962cb23d170312e479364349540d56435175dd8c22d9245d4a5b9cc4594f41c8f5587732c8f5dd4ca9a961224daa59607647956a9839214369e9ba4c1cc9b9ea6e66c3991e632ac6ca5b53529534dd265b84d95eb1cde8eb3)
(k 8 15 0x53cb35599747196a7cfc4d91e197755368a585454369e2e6bb21a9b1775f9bc4c4a93ec58bbb38fa6294f51c58d6760e8aa3dcc60e7e2d68aa3da4579974186846aecaca1ab351e6e29ecb2cc9fac6a7a0c599069b06b28c8357834efe83e448d4d8832969f470afb1c5d572b14f9f94f177376982cce68689747b2ca8ac2a6aee2659c7d314ab97325d970d167370cbb1a9eab95d4c9ab1657d274d6ce3e98a24ecb34c6ca5aa2ac220f35a9c4d1e2cd4f15249d66cb135598b3c18b3a3aa72b29ed3558b334c8997669d4d479bd2c1a5a12dd5712b4d20e73a28bb29a34ec31315245b2cb0aa74f478a6b2c9b14954d5254e6a59d5395c1d5628c9b2ac9a926a3b4c909c11bca39aaee6f3b))
(k 8 13 0x13146c24ea73b10649d2c8693f4ec5ad4d9a9034ba293b52c83276bb24d1e32c932eea71328e9f96158ca2d6cadcfe2661c8334ea62832711356e8b35a58a9a977356e36b3050cfc47d2d3b898a152c39c6d3bada6c93a760b1c3acf134ed1e32cbb34e1a4d54d26aa6a7c5de6aa6a344654b9a94aa6d9498a32aaa96b1a284ed4a93a62cb122bba98912bc499768f296b314a335311233ba0a9a9b8dd0ca6ae6536d24e68232cbb34c32e830da28a1a6ca5ace360b628549698a99a345a5846a4506b308348aec599a64184f1a4b720eba5850d46e862b4854351b46a6d021376354c48891b394a2587fb1936b30fa4894a58d5e4da0d572b)))))
(br 130
(br 82
(k 8 15 0x5596e4ed7f174744bc9da5ed126aa98fa3a1573310f272d29ca8b2f8689315354aac43927430f64988143842aa5573b9086888d3149b3b9024749e937311072754ccc4593655d214e5521cd539398a4cc939acec55aa649d1d41945365274b18a5155e2055a4e54558d0e2ecb0a18b893a6b4528249d0d9623f4514257a3ecd23e57afc8f95ec52a64f4f649956cb99acc4188b3192f378834385156ed14345fc5dc611a54b2d260af318f71724e9ea3e50adcb18a1d8cafa2a3a9359849a76d143450e7721126508bf9dc5d362fcb728eb38c6a99170d0a96597e5bc845f9371715a9e936b355c6c8ba3a514e3a582f942a8cbce3a18589025093a428649848590d14918d91b47c2068a9cc5c8fa2f3528a51cfc6293611a629cea6584ada189b4991f13f3751c8676bb)
(br 91
(k 6 9 0x4ed1b0b30ad59aae664cc9391b4523e4194eab8db3429e768da1c5163627b1b9d9768f906af0adaee7610a49942b3998a11439db44278c62662e811274750a9524e365215263ab310a6ca2e369b)
(br 85
(k 8 16 0x35ea7cbca3a5f372635b26219b1f11f59997171414d6ea6590b2769d4c4665e9b9925d8a9c9d1f15259aa72f2a7176591f1968fc5da74b22e3954945c73b19215ec6351c4dc5d0645ca7abca89531d498569825fdac65a049324e6bd1d66334a91ae66d445468a9c9ca54a2e59c9ea71b15258917a49b25088f47cd922f4915246e2c9623ec623d1f364a1938a9a78e61968faa44fac4a11531d3e82b2a0d251f24e325895acd0e68ea6293afc6c942c14892946d2f11e4292650c5c6c8c133543271524fd216c9271d14232e8f314d846b94a3a5e4c62ea917eb5a5ee311d53d524ac6d5f331922bd7e4d4a9c9c90a044e62ea4890a2e9accd5e2bd1d3e921127174daa59626d17484a99265b55199aa6362a651c9c57cd448aa57613954b34c12eda73b)
(k 8 15 0x1a51d8b87b97abc8b92f47552539f45395a870ad4fa3ae32869da66a30a1ced5e2bc50c54a8e772743aec9a9ca1c6910ee9b909a21f445976912bc458e34d8468ee9b23a8f65850e769b2bc45a45766f0fa578bb48871d1d35196814d98c998e332cb3a3a6a244658ee50a6d027b8b871a6c71a8c51aec598e326a634dc5c29d965997626dc67b9785dc7c909a656d435dc9d1b17622d9638cbb648e39a8cb40c5c34596325c60be8f9ae6f16d4b5dcbc2428b659494eda7474391f46cd74c51d26e2cd1d2be374715e4cd3f8e9531163d936e398c5c68992659452451d2be3623ab399cbc474af2fdc651917484a9659352a49c95a9b5d9554c5432871f1373369ced264c51d24ed309ca87276988f26d773b1a659ccd3eb1))))
(br 91
(br 142
(k 7 12 0x10b2b266a9a771f08326cbf95aac24d2a4fb8c1ed0a9d9c6459261028524d371312723e6ca934509b4096326ce7579592b2ac9b9986ca0626b31562048b4d845b654924d671b09f6098abb102215355487d4a8730854aa1c9d9022152a7d7192d12d216a68bcac95a3e1a54f3b5d8bb13b909b29315ea3898499565da042ac93438ab24cfa9522e36c9)
(k 8 16 0x7515e27cab452263ad543e952409164fa144852d516262ad5f3513e4093b3e8835ad3b1ec9d9cc9d9f6125fc9dc249dc4d0e1f43d8e73b2aa85276bf529650974263e5050a44d432b2d67b23e42a2c133458990f3b6988347c9db8c25cbf5acf62fd162fe771346d2621ca51c641cac95a1252afc69c7d5621ca52761f5871bd5f29c4c21caf95a3e32481236266b1535059249cabc4d1a44d0252a0d7650c94a832b1412c6562b7412c529999458db341eeb628285286561cc7d45c4c28b6555d0a5092b8fa95662c44a93e8d1664a93e9911b579490ec4c9244c91a7328a814292617c471cc8146e76d1049ace661128524e3689b34599768db148d855cad1b44d0a46d269dafd3717))
(br 148
(k 8 14 0x152af2328714384961474b793e8499b4d4f55212f2ac8554d353d9084fd0cab90a4ca9ac293fd2aa65aa50faae99a2648d849823a83eaa49f3450a42451aa52d52d948b90a4854a28c90a94689d490a164e58d131d260a9b334eeda2af094b48dd7432cab99a3721af90d276d1524659775317717a1d546594b5d91b52c46a4f1316343458bb2ad02156a3c654395913292e34fd2b4f850d4b4d4b4a1c242955a50d5e8568827e275f1fc2951a3fd0ca1c9e434513e2a49dae93b2ac89a7e5a276a338c9daa6cb2ac3e94abb9084cd13a695a9d13ec14868b35)
(br 139
(k 8 15 0x145484b114a2350ead0fa52aa444d5a548a952a5c0ae37a955258a3c4648d5688b58890a95529319a15c932c4e612e7310a8f91b81a0c9352afc344e64788d434bed148f3b90d46cde206774389d2768f40c95a767311f433188da866328a8dc0d0623c899cc31a0c86a8b43141a2c0d1614135a7645c4d26af12b276a92c5c62a4b119741c0d16276e30a99d92145c4d269f1c62aa85256950fe15f314ee6690a955225ea110f494ec20d5240b2d1b1965f887295072b9388ea56c2a14caa4e9ed1495a563224e872bca59aaac514c59d92b4f542046a74de4fc4c89d8c89a4c8d91f4357824d431309389883a1abce61bc9f24ca2c245593f1d2c6a1926af3e8718af5251fbe8af5251f458b6d554152e774511f4a9272362b690deaf90655c84609529095e8ed5d0e13a27d0b454854abb)
(k 8 13 0x8d5442eebe43933350bb46f06a690e4caa4579461973346d27470af28e0614695958af2c4a528e422eca3548408bb4acad0326a2548162a4f21102a94388d2a32128a908bb4acd440a36a949cec4ed2e5d8a52bd460a34d1533b1c651a64f6102cb12ae30a54a952bb152a3438951965da36a949cbc485164ac4298d2a2949512b279a8810fa632568b12f95a6a958c842c65352068b10e8c88533527466569aa549ac34e21328ca6a6d4341948543a048b3f87d2369d98b4f66620e56a50fa1f4ca52cd4486364fe661f4838187d95a1443a768d8a34865699a5552ab2669d8ab8394e4bd3b16b4bd3b3592f4194eab9589891ead2c5c622c71d2c5ad16a5a5753060cd4a94993751cee262a7130ab536a697cac18b379088138d372ae562a77357d4b2ae7e514a39aced769f)))))))
(br 116
(br 100
(br 144
(br 139
(k 7 13 0x54d3761c544ddd411f7b1cd86439373522a4ee6a9f2762ab538589389adc93a764d55a12f135ba8461a2622e6e4788b8dabc11ec32bd1622c9f4dd1b1ccf22bcbf42a944a9823083e94b0b1fc9da6d0aab)
(k 8 15 0x62d74a993f3d175316ba0d7a99749de568a27e7a5b53d4fd31aadc44ed274c6ba9e931aa8ad19445a3651d5fa8b34569123292a6d1164ab068b7d0fa1ae81a995352d554786d3057352e8a55cd4a4845d249355ebe5259e2048f9d845a15560932bd87431572b8384a88742a6c27cee49adc46abc3290a4a91aa312a5d5619a849cd50b26cb7a2ab4434f242a9626093858fe4d91a62a2ca1b1c56a0455a929d8a72ad26958dc742557b4d98a555358594324d5367cbc52957285454d493a158e284750ca5095b454d4c511d4da150230c30e60d5e8a528a1d14a54d4c5a5852a8493afaab0b286af90aaa94a62c6c499470f2aa9b93721ed628487a9957af86bb0c879d926224ad2356e296afd1535556171345845a7e6d1e49ab0452a96aaa1495c1d0f28a1f66a6294a2049742c4d3f29))
(br 150
(k 8 13 0x314ae92a9b136b394b16f33ae89b49cb7a9b1c6395d458854f84daecb12dc4daad2b2b05bb1c9f89a073f15f49d2b0d04cdb4da0fa953ccd443eda156956684a93e26d8f1347d1b67cbc8da3e4cc83cad1308b4da4e59e871b6385263689a6cb749c5d91b4d94655cac369613c982146c32ae0e8fcd52a26c4db1d2b0f260cd431cab95c1d3f1d09d1d6aa42943614c2d4d3f5268a183139a83ad5450cd61a26b1343d3f29)
(br 162
(k 7 12 0x44c8db1c9f18e4f8af67cbc4a98e27cc789a371d13f9588dcac57cfd498e8cf2271d9792b94b3416f1346e1a44d8e40c2dcaf9335993c34caafa52cae164ae529d13313a4492b2786a7e2551f9a93f24f354ae160da890daad18e7d0ee8fa563a4ac8da26c794b049791d4a6160875695f54543559771b25f13638cf44d1f15649d1649d0f4fc2c4fcbd29958ad4c60685)
(br 78
(k 7 13 0x524958a589d348dcf48d93d4c61694d5444e9a9494d5566231c9f4ae7ac12aa9ba368fa52444a0a2294a1494d559a46d5e2229ec5c88c0c62cae76444aaca4b4d0482aab3d93826d758ba548bb1426681e557d8bd56635d081a6c57936cb1334d8feab8b93113f3d9783b92763916575495552a9b88c5422c99a5f0331c9f8889ecae1751)
(br 138
(k 8 14 0x4d51b1494dccc44e6a9526aa1a769f26ea99562648963855c0d161a44dcc4a8b352a19b2b4fc4445835ccd4327a98c6ca1a2ca4ac698ab32b26f3b619330f2814348f40ca4a7a98c6d364348f54d96334714d49aa56256669b2dc7f55c5cb6867b36aa9e8cda88ad0a72af6295266623056933eb32f19626cab4089db0cab32ca9a6e55cad16204852aa890da42a658e4fd4918655c5cac99d596932b227354a92b1971726e63a569ac4d3f1d)
(k 8 12 0x2248d04dc5c4dc34ee4fd3e28c7f45a94a6a7a7511142e8298a5246cab8e863c6c55cae7a85127a893f2eb1724ea8c46822fb1759662595498695145d2fa68bacfd2732abacce3a95036deca8a86c78d8abc75632bc9da931b5466645d499391d4be7f5529a604aad765216246d5449d3e85093a4a4e5554d99a7e958e83aab4aaaba852aa85a0a46e3a959892743c9f1dc4fcfc27d0b2b236c79e9174fc63aaf271424752b3327e45d2b47e6642d0747e4f5d23e85d466ac1))))))
(br 88
(br 142
(k 8 16 0x811578ba2c8b8bacde6a102313ea548da26b323e8988b53c9f22e8fa267322e4f9966e167498d86f24d351c461ab68a4450227c8d865321cd1727c399028b3e9b4619566782e9268b2062e4d430cbb9a9f52a4f82769f9974724e924ac6d135989dc2c61a164fcd44a89527d9e292b4a56172b2ce8a911865b93f46d271572b4587323c525871b44d6645d494d49ba364d51fb110b3991e7d4a93f49d3ec112a5993b33c49d436199e2ecc39aa5489a7c8daccda4acb360cb436865294958baa6958cb2dd534ae662051b4de4e54cab15e67a171b4de7e46d8223f3f5241a681294b7938d328d339aa56664959fc2ca493b2bd1f9389b9571f2871346e7ecfa290726f1f46e5aa9)
(br 133
(br 84
(k 7 10 0x52435d13a28d744eaa4fe0a20745a6cc4aeaea24e87206d7a29035248735e625355512bc891b2cd154b4105551676989456b93149d0e4888dd054b3d24e2442a122499dc9a29692131a9d74899574ed4993d15025742fe4f454795735)
(br 78
(k 6 9 0x9b24daeb72669388744da6bb24e948d32fccba08c1576631713f45e4e9f0b5255459894b0309598a9a9e8b7294551c68b2b)
(k 8 15 0x44c27b1b23e95d158623e49d1626970ab23d8118945b483ba6c8f2494549d9e4a5455b9fc5163e9592b4d94a4fd3389a8ca2a564793b4d94a46ca29cc811868f9394589a2ca48abc4e5e4bd355052923e3e44c9b9584d8730cb034554c8f9393b09b23c93b12220ce65699987f4cc9ea52a0d163621e7ebb141ae93f9a9592967a55d3b4f4b4d0535a293123655cf5350d72963e8d9411ccab95d16060ab9ea6b0311ea99418d9de2e34d3f4f8b4cc498d544fd2b316d298d14a2cd52ab508b27ebaa6855cec44ca53f4ae8a2daacd744593e4ad166a11e9524e9f1368b98853cec8dc0c95a626ba4e9f1368b9eb04a693354cab23e6a9e882cf45591f35608aacc4accf42aa479575da9cd56a276c34fd592634d2928192a26ca4a549d9969f93a2654c9da04ab207614c5492937d95cd68a91)))
(br 136
(br 150
(k 7 13 0x22c3118d3f946d8b325521e155463fe0444ceb6d1024a8a33acc4b68951d6621470322c952ac546b48a2e8873a883cd503b689f255353e881d4d37989b48192a2064a95702254fa27c9598ad481a7e2fe569d)
(br 78
(k 6 8 0x26c4dcc4aac4c4fc9c8baaa5a88d1169b13f278ab2c22a4aeba9b9d848b4cb7266878978da069b9886f2dd2f22e95a1e4ebf)
(br 90
(k 6 10 0x4fc8dd5448cd44c4e2449235d129aa931aea6a24c46d36d74bc8d9fcef1726209131d262a2629b57eba57e7a4dc8f2ac8aaba919ac0c2de2643d13699769f127479159ba364d9265597695)
(k 8 13 0x1292aaa69546d2b21d6620ab54d3731282a6d647a36da42a8da4c54db48aba6735cc864aa88da56ba6955d348a68822aa34a69d6da23c811d4aea56625554d666b2492ba566d215d2ae549aa956dd8895d3702312768f8c557e5e95a4e1868fa273310255aa72ba6847934a5194752a606f3499a379523655aa64ad766252d57574a9c9caecfcb0aa7339aa442e9024a85fa6cea9a831a493b2631baa845b0c53e63372ba4cd31a49319e96d4c6ab1b2aaac84998a04da5545563622d1e191556188f438812ab1b23d36490976195e54d1b23d36312a9352cccb2ec1569b98a5e314cb2fe6b031372acc69f9772b156b0aa69bccc40e9e9faa64ec8d26ca9c9c5dd7e9226c5598665c5c1d5364ed1ab3aa88d9ec6d2315))))
(br 139
(k 8 16 0x28f5304cc935fced371b27698aac60c4c4cc489525b266779d92650acc4f5354c582294814e89ea6a9cced3149d52cb13723d5e55d2e1b5574584794b414d53d55d1f24cfe4f45d1318d91e9316147a529bcd4aca7693a63476085591e9bb9441555b0a6f5d15399a4e8d89360cc49a91b4cd2772cf44dd2616f3ba4e8f9ace5222b249a8f3912949a8f5d0ee4c52b5507f818a53bcf49b92999a4e395612ad299ccd56a4d48113d5968eace040e68e9a8ab4dcba4098caf8c54d66e8f26e47a8e4085590353acd562ac313b4d95625c205164ba6caf8a9314d482ab254e9a9ace44c53bb292baca6b154889ccec8d93b9f905536733111f2754b3c9392b4a537578aaa669ccdc9cca4816184e52b4d94a9d2a5662d4a949d3f1375a9524ece626b7)
(k 8 15 0x43c294af24d864cd319da5f130f6559861027716ece2ca4a9bd47206ba30caeced2650c6c2f6b4b033b4be8a988bb30e8250e531f226204a5236939d893a86c32ee3e5093b14249c3c4d95b1359d4c2ee3e2ec3792650d4ac38d92f1399d8a5a2c6d660a2abca59dc6d1f54d24245865da4e4dca11369491e26c734dee6af32c99cee262774528aa9ccc5158248a542de4ea98fcd41528715eab8d93b4bca2a6eb78989d9465dadcab8fcfc5263693861d163e4d53f46c9ad0c9ad4e2a46c5794a43c7d522bc54a6b1f4891b2770f18645976287454fd46514a59cc7c4490226b452269f226b336cb652515392a73f2a69f9532d29295c3c5995354c6c2ad2a54c7e5ecf)))))
(br 91
(br 133
(br 162
(k 7 14 0x44ca0c9ca6889284a222471ac8cf2acd21ca54c7c8f9429dcad27a0a9427d3a44d525850943531263652568fa1b591530552830d3b728a99fc7c619b250a772b23e9fa5727a092114252b946ba2652aa66a810ad274aac8502458b53049d4fca44aa0a348d9424a9528a5314ad0fabba8653aa5031d2a23092b1861227db21dd0d2549f5a89f4ad0d4e90f21ca51f55299)
(br 78
(k 6 12 0x9d99a2573baeca53113127b2ba0c245762282851b34a529b2b4bd294c682aacfc5a929506ae4a57643c7f4587344d3651c9c13d3617f0d3b931252e524f0d40852d055235d0529a62c452b33)
(k 8 14 0x95a949924ee51419fb348ea930913b528c52966a5263b210bb28cee49aa42a33552451d1e4e242a6a925263b6919b5512f66d067e524a8a9253e9b7329b6923a9aa9b551534199c341a5114d9262c8d729c9e3b852c850f4589ac850f4fc4cc9d3e292a3c9caaa833f4ce1a4ad3143c46a3a2eaaedcd559ac84a095d3966a45c998ec9c8ea62424a9366823653baacfc548c5396d287aab3340d4c9d91727d9a5a982ae8a52b4aeb34b53064e282aab96669f89ea0d1d5242967aaec3c50926a4d5643291558b8a59586c942a52ab1d14aaacd529908a526311475055546c92b2fd465ad067e0a52b59a81254285434197e95aa666ab)))
(br 139
(br 137
(k 7 10 0x28499ad67b2228b2672b26f3b12a4098b458a6aaf3395921ada76c31339595a4ad3b3bacc4c9371ec31e6e4ba2d3b9c84ba6eb5ab67b4ee665ad5b4ee4293041a858e60c9356eae2b73f5a9299087312650b1e669b)
(k 8 14 0xa4aa71d564a493252963a0c245665252ce463aa7270a52643da5493a844aa5e5620cd72feb64a50d20537330d68f9ae20cd74588aa7293a668395840a8440a5286a4d374308b58502365692d5094866f3b1161ee6633d1f17e8f916b59eea654c5095f3727299ca45494281141aca6293a765654cb496a87a433727e8796aaba669d9db4c9daa699865224ad8f84ac744ca8252c249dce4ac89ed0553988af8ecce56ab15b34e8627439b0e761ec4a9ae22298a754aab09db989d6b893a1a6c6b8cdb194154e62336b254e4f5b1394e93f34d3555cee661cc256669cd8d2724f3b13e4a932a0c2458d578a90d93a722649528666c3222b484ec44994a61e275815ad29ab9111dca199a6c4353d84a725485fcf50d4ea9656b3))
(br 137
(k 8 12 0x97d145d8c14dccc5165f39176275364588bb3894ddd6baeb1c2cdb254856d162a31c54983454a66653d2f9ccd4b2a824f9362ed5baf850aec57a6e5e4bd619dcfc8a8f249d31548a12949aa4c2658e4aa6c4c893b2a5a9dace5e25a7994b3c9a893a98aba76772bc9390875204999695721b5f4bd3b9989b31c4bd764da773f828952572d09b4ee9f211762bd369dcfd9f1d12b4c99a27c955a9314bd3a18ea998a951163ca64a118e3a932b50ea5998e95a765a26c812569aa5495936b314f4bd36c7998992952d10d4d94a46b34a6a0a4a94a62aaa9d12a4fad67f11)
(k 7 12 0x4ed4abb257290a12b58e2d697aecab5794a30e8628ac32ec9515e52aa6770513bb1a7e132a9153056993f50d3b2869db3d7650c68ca1dbcd3a9a5ea3cad3b61c7453c46da44c9a65dc9d3f958d32a697aecab9989d284b530cbb22c959dc444ae522933b0bb4dcce0a54d2b13b56cd729456ea69b9989513a8d2b298a4e9da6c9ea9656b309b95aee230f))))
(br 85
(br 133
(br 69
(k 6 11 0x91204294a16ba0e0ed5b47890c5d0741b0c1948953c90d7dae4853f8394e43aec516b237a6a49b046b9218382fa046f276934d62e538c32230324d0ebf)
(br 84
(k 7 11 0x5153122e95cf43e9765f8bf2ed024251a4cd349da630527e9da669893b262bf2d62e10e8123484a7a5a97e5da965653d3b35c46b34878fd046b895a96764fe63351a6848a3ced3d4c636295474d66651d359f9094cca3cfd355f9352948387d2150e815d905235831d)
(k 8 16 0x1451114a4e9a46196a991865d89da95115aa244a53523676c111244452cd5224c93a6197622291276895a88d6093c3a88d1d582186a5449054d4d8a4284a94d24c91495912619766691124cbb4e93b24d6a609649a8a720e5e1374714a8725e5617ea50c3338c32bd1c32cc32fd4a469619ac5c90a3ea725cc7030e555485468a311e53a144854e91529322568550894a1a8b94c81d3c8ba529b2068ba24a6a8b2b4e91d234a288590a12a512284a648ba1a9d5f88d12172a1220d22a50c28490948a64a161842c8451922c3117a0a5245e3acd568852b4a12757681081a089347e3a23c7319a9720ea36189128443ab49d5d8712245d2656a9505065697b344dcc46693560c767e27653d0e4bcae064c4469332b476122051d0de40ca450cd6429f)))
(br 130
(k 7 14 0x27eb325e276e54369e14abf3067e277474bc59cfeda9b166a7a7ed313b5998f512768693f59d0c57a9e53d3328b2f4dc52a8f3f8e8a4a7f474dc879daa4998a1cecc7276a98da528ec1c34e7630e864bd3716f16ed26c8c148cee364dd2f4ee964753b34e7e58d594eca1cc6724d44ad6432cc72fcc154c744d9529a8af2cda73b0d34d849adacb34d52a1cc667171164cd35638d34d52a14b334fd531f)
(br 103
(k 7 12 0x6f11e4b94ea50b39ba9e9314a848a4a7eb331e7b4728e498a74754a26eb34ad3fa0cbc3f8c725ca74dc4429d4a2055a50ca465a6e26ca9ad95b34ea6166d326acba588d19659aa53526e76236ad58461a773d23661a6c9ca0c989399db2e862a44d963a1c6ca18a12b66b1526b3995c5c4e6b29d8a98ea223348594c1c4a92fa8845902a51c4d3a18919a88122d1a25b1d4bd531f)
(k 8 14 0x1552542d6924ce7a98a9a990e5468cd364e540d0440d49234fe4d838936752247fa1a944094b291a6b693313352f2e52aab73266d7b18a1c55219895d52d395bc4e6e6aad842d48f8aa9690cde762869dabf15122609b33311a52ce6b3350d34c53b9593328f3ba789b4d5519798754cd3143359b8a7a6ca7a775134e3634c448fe9b22a99cd62e26b154cd2d8395d2a29ac55338fc444589b639435992a14a8d14b434d4a3a66cb28e99cecaf8b82b6872d4ee0e34d3528a8aa5a99d0e3f1d))))
(br 82
(br 130
(br 84
(k 7 11 0x65d4c812929fa753746c11f1747d1b65abc3148db3cee4d94122e8db2e7ab30395061a474b8a8345283270cb3b8d91b4ee6e43d3a26a98c2c3b8ca4d9132f27ca2ced02bb11f9786f21d178d95129345858bb26cb328e76bf)
(k 8 14 0x2bc44d1b65acc40aae3fa3628e7e49e66bb1493f9221fc98a7a91939691e49da4666c324e5a491999815a676bf13349d86579414f4a0a7b5313687a6749598b39f9334fe6ad926686933478bb9b9352268dacdb223cd94284fe2699cdc899668f46c999765fc3522236b34353b5108fb2d5e59889205761fd8115e518fe7126485a368fa25864ed7e24e4fcd4b36c82057f0d0cf8dacd0a26abb2365991f868999ab0c46e1a59afd222cc46d66bf06340922bb4ed1444e8aaba66524fe15e5fa5ca31fce24a46915e7d448cb236bb5084ac5d3f525356c82550ddc8e4510ca39a1a6913e46d0f59ca4f222f494d45fc35b148838acca4b148dafc97aed3b39))
(br 103
(br 148
(k 8 12 0x46d3f6644fecaa6887c9e7b811865691b599e421e3fe34f2c0b34ca94222d124089dcf49ea9aaaa24aa9c49da05ca47caf44ca4a3e5095f272924991357c749aa7b3b3c93d5550b211024496657b321cc8f15e7115e892064223c5526489176579c70216721217812846195e890c3314b390a059a0b390a050b451363f8a32ecb32bd3b3887f286afec47d44886a82892859a2ecb323ea346c8794673434f339)
(k 8 15 0x4848f434a6a829ad151b13554ce62aa9ad4ca0a6b454092186a36bb28a25731a6a7a2ee6aad121a69214ae8a13f54d166ac528a868a74787323e0e15f3b28a9bcfe2621a9b91ea92563e05f4ed7649aa425d3790a1a26e568b27e07647d7d3b9b94e2447f2a74593a8eb31494ee4248a56371d1494c5418d93753535909434d6724d64e1228f141aac6c9092737628935690d1271b579555349d95b8ddb44ae3aa0c9c8da6e86d0c9ccd5671710f9d89ac4d0f1764ac7c2452a5055265a28aacc459d1454cf459857195524ac7425e7aa2d063628a90a5c7f256a198649abc8da8695acc47d0b2d90687aee1a2268fb0c2bf1d50636b321e8da3ebb9b846d214b8f23f922c310e3f9274d87943d2124506bb2568793b8994550636b340cbc86a6e8788f435379f8b3256d927acd5463711))
(br 142
(k 7 12 0x9baa62565686cccbac9c9e8ee40966958812ce662cd534de4ed91b246d2345057d15122bce228a7d1164fa24ba9174595551636816c93b41d170ee4995f290ee2bd4f224af1b2164ee36730ee813c9456248128aa4b1240de523212764de862bc40d0d3b8387f2cc8b2549b12a4d8fe23d1b5f1763f9372712a4094759d0e364843f92aa2d252b8592b4363f09)
(k 8 14 0x2929dc844ee4335206a4a6a0fee51549aa450247c5ce434d23e93a6493cece7452769aa264d63e4868ab0a3c98a7a2d2e5a0c6c4ae824ce9a66895d05355a895d353548c349e8b555c7f938799999a664a5abf814d52ba28aba76a4897af949a5957526aae52aa40c6c2b8e64f9027913b668f28b90ca48da6e98a5250e722668fd2c4d98aa1d4c1cc8f90d84a1cdc90ca69a50473262811599ca8298a3c5fa0eb088bafa87370797295752642595579cca6aa42d430b272a9341149a0aa67303fa5d361551a85a4e8f4dc6064e28727909279cca67a49ce51b29dc847293b9093b9c8e52d491b0a3c1e4b59cca42d6964ee43379a87f0ff092d2999493fb349cad4a6a6a9186c5ca98c51b25acd66e364e55444d97112299536a30d4d459cf6662a30d1515a9b3550ee459673d8d8a89b3350fe5aaa26cd564f11))))
(br 103
(br 86
(k 8 14 0x9bcbc51e5e42c89a172faca642a53208f8d88593a7f5d535020cd2a6baa693f1532ba2a061623f454b48d2a29692ba2a665f4129ea2a3e30d4f18745978af30e6e236c0aaea12831f2369babe4e45d3f54d4b2a74342e63051212ce8a254b30b38dd148f31c4aa8b7d378c31434d98659c6e8e52423e26112958dc848d91f17498912649fdc549256b31d15e53d372969dcfe3a4b48151425d3695977534de5e12254c760e4be3e2049da3c9fcde2e123451274fd2140aee17350f2449594c87940995968a1a248d26481a690f42c999e8c0ab2992048d196ca27c932346556596a050a605315653982839a6c8f31c9f2cc8516682a84498aa2290a8ea0a8915e2ce5a99166428b33082ecc3368c242db64281a294528b214e44ccb66b29)
(br 84
(k 7 12 0x5553526a2552621086a4d361bc7b3e893438e463afa46d269adc48e86f24d36488c73150e23c37926a2a6eaf0de7d11e46d8e8722c149389b53e624c50b4bc98c5c85b3462a0a97a1e820aa42e8b274ed310c7899f442d8a4ad8e8727e28cb393a466a8126a4d44c537418b83290b0923685a2644f0e46d13a98af8fd1489a3e8dcb63a44c9b24c4dace5e9926a6591649886a36af245668d)
(br 80
(k 7 13 0x11524f0526a82ca490c2ca725222294c9c94cac97a22949de2644d2b1134d8ee95c34958ee812869acdd298b89b24426c9351e5f410694d93d48c4421537298dacc3e85d455220fe85937131221bc9f4dc9e0a0ba42a6c42e6ac320a4b5159a9f5022425153596a6c851f652bb2229a92f8f9394d446cad438b91147d1722f0d9b848c4636133454d50521652af)
(k 8 14 0x4d95e539a4968e28e94e751294d88753a044dcb2aab2957895c3d1324289c7489cbc428ea8ac5d6606d214e23ca6e8dabc47a2626c938d84dca54d87acc478d240a9d8a8d034cdd1b5788ba6c7726a40cad6642d4e2ba9ea9a46e3ab30694be22a766a448894e24d11093506368d5791143d1722e9b08dc9d518891140cad6624e8ba6c27f1b88cac475118d89b22e16a70ea46a8c9ba36af62a54859354ad8a1478da2e9b1dc63a5251e3640cac8787751e364f4c0a6e4e1d49538b65664fd3531c8dacd4e4fd434ad452273722e4ac6d5e99))))
(br 142
(k 8 13 0x63642848599e62a242a323689acd9a8d11a3a88dacd0228c97a261d636b366a4414475489154d444d1eb346b044f83b92681234c551845a368d5791b2369b4ad669511b44d6623f355792b43535518899458dacca362a64a1943a9a9241d0b217574ec204ef2d0774a8c74a48145c7c4cabe565a4849837528e49ab3158b93b24e24e871b28646c4d6624c579271525aa6a928a896a06ea9507724da540d164254d5f0e62451aa1cdcbab0455d2657937206772109148502245334511347d024ccb66aad)
(br 130
(k 8 13 0x869124aa7c8b8a2a62952366aaf0758ba364a91b45d1ab31664dd1b1e459c552a11e9bcd48dacd22c526a4f92746d660f32751848acd8a991414f4aca529eb064e254b31599a8c794a7ac19991f15f271671b21a565339a899cd4da2b3274ab068a08da8cd41665d1a6b3454f45267a88c6c4d43ac9c3aa6d8e4a967334893320e4dc8f89a54b345c27c99a566a59a2f2723647a6c8d8a8a8a862534f4be6b1326a56535136c72ce272709b49d8e59c6c49a6a4deb3179ca8424e529b88d2bc934792f4cd27859275aca29bc938f89bd253b10e938d87f4cc8fa931b63849c6d6611e9bd649b91e938b97554489a76a1c54a9a533323e4c92947d82284998a94958559265234520e8bce66aad)
(br 136
(k 8 13 0x5949eaa315166455469108f4555e599462674d5549b9664d93e690739ba368d1668148b142299a42c63a6e621ca4f9e4fa5647d448b321a9b27d2208322e8f31d361f53e7926a912ead4a89134ec48a1caaa2b179388f46e1626a2a8fa7122a912e83891b51276438af8bc9d0b66883a3c488ba34863534e641d1f37204b2a5a246ab1b62a54454955993557895518938835909f69a1657496a564e575274566b3115545692ae8c754d379a9514d61a915a8819dc952529f1574592e46d22b304f994739ba52a362a644f4498ba55564868ba7d5a85d1553508793a16954885196a81a0f3507d9aa4e95969351328bc9c47a369b2362aa1)
(k 8 14 0x22a86d249bcf5311029b93d478a1868d9395334d18a5a8ad729276c866a549f28412acda686323dcaad4083168e49abc23d9ab308f72ab51b411665655a4cd3b0aa6bab34b09f6b9334eeb361478a5a3e49ad4958b34da8450a3ead204989225995a99639752eb274545091b39868add749895d9dc545867721122aca434b9bcd4182b5284ad3a91b485b3469322db399a85095a7511e8d2972726eaacceb215a509d4869425693e59a3499a38cd48503291465088fb955a485335850d052d1f212769093b48d155a50a066a28c84aba47a36ad4680e6a0a9735a2a364d61ab5135a2a8423ec22071f26b27102a0cae8a8dab41ce8a86a8d324d47515a8d15a8113b2d53d4d55a5193550c9c45d21569431b296aaccc4ac9f5088927d5a0614d5ca5b4a5cd642ad4089a93eb54cd16530b))))))))))
(br 114
(br 133
(br 88
(br 137
(k 8 13 0xc54ad434d457d4dab9433d5542651f2866a97a7b2726a2baa6aab572af3b9493b2529aa4ca14453a4451f332a65564254e6a9ecfc4cb025ad1124d9a52957052d9d1247164535124ad54a17196124f292c36d252a5408a525d2735ea647c4b87fc09a56d2951f2d12da697125b4d4494d25ea6cb53b08fc5abe62d5e5233a60ca4b0dc496a534d18b355492d2846f25a50cd461a4d3224ca1ac33b11e71a525f5739ed5eb345)
(br 147
(k 8 13 0xa99c7354b48909138c48d4c4b6f3459a96d514aba768fa4682990bccd4a2abb419d9418fa5aa928eaf897a46aa1c7531864bd61399c74519e8f1869d08f555224b4a1a2aae6a4bc316a4d8db4a50a59aaaa2357d4feba9112252aa6834927a4b557446aa6054529692156d75384398652d25557195509b3bd24888ef57a78d718655a3c45d867193ba9a6eb613a52932c38fca4aa953514aec441ce524e91e30dc677a489d1c68f4444e91e719deae4ac88a9d075e44e956a9b5cc50f248b4aa2b03559d8992b54359)
(br 82
(k 7 11 0x4a5414f444db494a7b4f1294ce7b5916e518449cd295395550d1f6888b28d9e1cd773b040c86b2948398fe9b25244a2ca3678735dd145b9262668127576d71361cc594a88144899ab24b6926929299ca41feae48a251ec3)
(br 97
(k 8 13 0x9712f4869e9ea5443a8a9492d4455640a24a790224c9794929a29dc4b4d6a19214b52a4453b2af2928b2d44b8c4a489aaa924850345e7a555c62531757c90d1eb6485553169e1418da5234cec45cb48ba4e869b087aba2ea38892544095a4a9dece51529629494b6872b1125692d504ee1dc4ca24a7ab652176952245358b290c6aaa529926b49a287353c954ec7c90921498ee22e93242999deae8193388856cd5418f98135d6d1124cd165a8f)
(k 8 14 0x4acbcb04c5b3c11d9f5516e4b5295395741cd629da25d86967d0ca11028d92b50e52c5142171536d32d3c92d4f44ee3f4154854ed34d5548f953450ea0eb69a6cb53d449112675747c50e5a56eba586aa2bf7d9ececaa933ab95d5563e88d3c4d88d4495a6091f25a62abf57a6d165218aa2ced33242a2a829ecac958ab53cbc5553d9d93dabca6b2cd1334e932509554a89ea831b4a450a0473539354a49ea6b214b52e4852d12d9da9699ca53e4b5211524bca44a69288a5a28e88c6ca1a67299db049691194b343989d99add3626496a66a29cca2aa68123c8fa743c9121cf022dcd24f5211132d29f3366871304995368a29c7b55eb32949850b35564f44d53d34adaacccc1746d254d24d6b3212c69db02b6cb42a512a489da6b21ac8713054d94d1576d7)))))
(br 91
(br 77
(k 7 14 0x424a4a673b21b27085828d2127290e655d65211270546b0455c6b8ad294b634cec4e9dd112084eca49556521628934b506485432222ae76abd3d2b99a049590949c55d0993a569525687ac89da5b4314ad716b559e88524e0a25a95ced0951a64485ae146994ce764143990699cf521938a348612a1)
(br 107
(k 7 11 0x2549f12a14d19176499dd3a1dd6a29e3bca47952a043487f3b8a29dc1ccee9d698950734e94a77215165584ec3d3349a645854f94a9a29c83a092d3350e2952a10e832ac9993587a4e5e212a2a64a59eaa48289794e9e20abb5149d3b9535149d2ae7aa1)
(k 8 13 0x8b0d63ba4ca30452048d54a0c2af292354141d0c4a51a4a495608f2252a0a3552a7159a68a9a0933183590a39fa674f1834528b3b94cac95aa6999061cc7708b39c7ca2a56a78a6284e6a725629d7655a0cba88da4906564aba8b5550532e343c9c2534510727107430be45d0625f2d12b273bc7c4f495349274cd2d3bcad322b4569ac4c9dc348be264ef2b38c4c9c6958934b6868340b0c8fa7e9784ace350d5a538a141a06820a1d155a4ea044bc8346902a994893dad554fc50a9e29e5e5264f5925f4d12f28e82aaca533090b533e760fa7393a8a618619f50d28416c4739986e33b84cb0ca304aa6586519de3e2ac84a4e990d293a1281344a1b341d532c34190911659284812654ea5)))
(br 85
(br 147
(k 8 16 0x1291054c897a64bb59159a290925e9925ea9a09414fd4594a044f60a264a9a0d1caca422a5594167a1a499424a9a08992b652a518254cd24f52f4ca524f553352529a82552244b0cbb52897a5246d654725f3525e9090ea565d244d99a344c152c2c8d3591032929689438afa974908330ce3a4a82a8d944ccd448d565e2bb49554a49124cd452b1116a35c9b619762ec4db04d2132828bb59152a2a5290a05472c24c95aa527a90cd5962548712a256cea5a5f554d6233b0914853352a8e4a5214095a5d8a998c569cc94a22a4ccd8e564a8c45828527a4c93d2b4995288518e9910eada08ad524a90d6994be6a52d2f2546397660a82a8d649910e8988a842a5115288119a43a9652264a9a094b4be6b2d)
(br 132
(k 6 9 0x25e95a642865e50e574108329e5e50d49142a1d14a09433d95847aaa29e874d90a9427502449524c9654293f4bc5dd95265de7729)
(br 107
(k 7 12 0x4f4c32ecb54a4a78912ecb5418e661cbc5253b28449c5e5e4666a12699536534509d90a8952943211354a65e296429e863977734994229529a492f25622295554a4c32ec88ad67733045a95122945aa6552445432d)
(k 8 15 0x4454128a97a669088d29a97c44b3591334b622a0c6499a9aa0aa4468aca9e851268d608a2a229d2b5021bc814b49354ca4349524b4812a65225297a7aa910e9ea429127490a8ccd129448814b4a124d4e1ce0e204a14db1c4cad4bba2a9427502489525088d4452960929569334844cd3294a9caa8faa1a24a1051b2e86ad112b52ed4a4843ed54a7a8e8bd0c43a8450ab4484fa28b05a1882cfd42c1182b54dcec51c81cd5114685291a24d244451b1909a3194a479a5221741cd1c99a0696cd48da66a4a7681a5aa54453240d1114d4454a4e933486b26915a4ec649928a88a5a2b49b9dca50246d214cca39974922e71a5645d373b14b034b49792da3c4512c3))))
(br 97
(br 81
(k 7 13 0x875693b0544429b2d4451f63a8e52ceea52662e851828ea4683a9dd4a9111a276ac9223ccd4246334110e3bca55a4d5412b3295a875225131128f26c208ae999dd4a44ccb26d3a8114721ce23e91251cd629687a74a52f88fa56c5294ee4a53699)
(br 82
(k 8 14 0xa0a5aac9a44cc9e5eeae9584fc4e5e09e209c54d2b642444ad66ca44ae2623c9e2ab415152b0929a254838895a7913a4794d2b4714440db692d4f5590f256ca5051c95915b2911f0512d8f91f4d27711ab83395a8b21a9b21a2763e8395a242ea2226695d052129aa0cf42ea2256d64d21dc952422b60a33d2a69a49114853512a56d24f211f3d0e647c850d27711448a191f3d2c3490ba56d642931f97d349791f4ad061291256969274adc625759a28a3d054d8d83b8fa970e68313a4993e5e22c9d28a22c9796a66612229aab35124e99a4413e53098984d6f24d65247e92610abd153d93a538113b93d44094753ba460a126771c4a4a5a26a94b8d13aa929205ae4a45b1a493a19298fa0ca1929205ae9b12b949f4f20b6499848fc24732ae49d2b4b67a4ae128b29288873969e52a99)
(br 93
(k 6 9 0x21cd246a3c1950d23d1a4aa6c9f09d828ad2751a276228913e27d6a53d43252a0c7d5a1373b44443c7d3a81)
(k 8 14 0x488872549344944506da24c49a8f4112bb5a965ad43898a5d265f35a2824e5e9ed0452d134be8b354890d0da4d4f2190da4480b4508f2ea46b299071a666a2668256652751598894528a991e4a2d666a29e95d14a2c644ca2359a09115144cd6652812b224d592861de3f494891f23d1250c9b24c8f127051265ad5924e0a899486b5054d23f05145a0a9a5d0ba1ad43658ee9dd64ac887a0d1c1c6949aece4b6864b47740d1e29f0544d2f8fcd445c774788f46d298fa4d3214b44c90a1e8a17447a1d22464f251497a453227623d9c49a774323eb33508c936ce18e939cc4ca335d8fa8647d043f8f24e94347d9a5361250d134bc9ac8490a1c4db368a59447a87574eeb329408e34ac498e34a4ca39883409ac608e640a36206531f11f8baae2051ba3d0c398f21dd033fa3d1aad))))
(k 8 13 0x424a2aa6418e72731c4d8de1bd354c89aa5313252a0c9d02a90a2a06524c8a147d438989493e51c4c9b9d88727c9b938a0a04448a326d0329668631cc285024ca6ca363ab44ec79564a940887245594c93f8894521c7d9487311e4fa444f9968793ad4253453e8ad2a50e1cc5693e54a1e4e5048f91e549428d84840a6aa911aa14daec49ce649d164d8cb11e659cc830a1a191e9b0f223d12a35689721c8f1c6631c6730992268a8310e4b88126489a28899da8d6a4351b0c6899464351b1d8390e24f39a2486a36a908728cde21c7354ca32da960f25b2d4a341a057652447e8a1cc9b93a6479102515332908b9391f898a2d0d964a59aad1353c8d29494219e732049d448baa9b4549d3b54aee0aa5)))))
(br 136
(br 88
(br 68
(k 8 12 0xbb2bc9997e9ba564ee3ec31292a8a1349294ceb248c4c9bada43d8644c6baa887ccc416764e6f6b6c6dae266b6b0caf2b69baab1347889b3d429b0eeac9175548f4d93322e9b57dae2ab3726c99d7e267f0aeaaad32ab5fac9675551fb69394a48995f5912b4be9246e736d2a87952a342965a594aae047193355db4aeaab590fe5aa9672574ae9a49693faee04aaabb59071d55659c8f2a5948a5244ac922bea535518655c5448a3e87d769327)
(br 76
(k 8 12 0x12d2ae28d571293a5ace41293b2911b2ac9d9ca920c31d913b99466bce483d245b6d16d9992747d339aa824dcab46e5a2bc6d24e6b9fc9b93b57136579ae1bd7335edb339c88ae3435e66abce4c12ba57762608f3951ae8fa0f6da48abd94abd34a7a93a56341d6ca2af1353e9a276bb81226b2a92aee565269252579174bdae11e23d371743d8638ca4a2aaeaab0f41e4e16aabce55d554998c3abd3627592368fa665d68247d174ce6a4155d1ae93a2735cc91b11b4dcec62d3c8db5caa91e8fa0e34d15575558dc9e924ad4145495d36b291)
(br 148
(k 8 14 0x693052f24f5b12771d4c2948da4abf4b15dad8bf53d873b1367189b6187f2348f24d673326aa689baecac55da662854ebea7e04cd2965a2bccf4bc3d9a6aba7e4e55ca7ddca7e0d3b24ca5a9eaba769f4be67130f236e9998aa4e54d253d7b10f5eeca6d15faea5b33668a7a770f153969b4a39ff02524afd74afd346994f559895f4b54d0793d94f5552c6c9c8acb148fa5a7e9a844f5e650c59bace98b4c71aa68da668795ba59ec5f93662cacb3ab757a69334fd0f57d4bae93111b3db06a555eab1724ea9a96262bf1774f8d95517e5994f5d9d94d576571f)
(br 164
(br 60
(k 7 10 0x398bf4e91ec324e9aabee312771a6e49d3ad312b4d9534ada64bd1a30ca59ac0c93c1c1cea64785fb0cbb4ec7c61a76678a3a5e8db693111b3baf89c8e65aceda65b499b345a93b310eea55b97b2764399e911fc52ad64f1b)
(k 8 15 0x23cc51c6aaafaa6a0a952363f9164a93a6d2363991e104b58c69fb35593685f1cc7721d5926a344788f15441469314a83f12c27c6f6b1346298d3f2368f489946b9276191553559468468ff5f2ab274d5574897441d6d4695d2849d0cb6d1074693acd24ce44d4da414a6b15274d49a18b6b18d3f26a8f328ba5088f0abb58c69f91ecd0ab6b99a9388e2e96b4fe9e915651a18a93a453121f594a931565272bc619a6910ee47b353a2376d2dd2712335529645964e53535628aa2cc9b36822c9a9b4d4ba4fcc50e69b2368f328459b4c50db694e54246d5f2368a91baec9c16e365788f45b14b74a89895e93afc0d69b2cd1f31ad65d91ec316647b353a2754a69))
(br 172
(k 7 10 0x26ea7c3c71a6ea99e448d043691a23d413483aad49245cd12d4f33911e55973a9a829cc549da9e5594f71933a988bcae820ab95c5c57a67139cd7449d0f98a2a454f20d35ac4e73550919fa7230d6156cae93e9d94f61c4e6626f331a70326f131a6afc3e6257d3953ce30d39ba74ab586574d)
(br 156
(br 60
(k 7 11 0x8d9c7551474d0b6274feab9a40d3692eb7b137338d91349cc3718c3186694edb41d6ca46cafd4c9da687f13b574cc8a2bf4d1d49dae88babf655acc45badaaf88da4e469b47191e5bbd8e34dc234929dab88f274fe41411a9d4dda65babf4d2e6afd7666cd137398b54ce364cca37185aafd3aa5)
(br 52
(k 7 11 0x2ec47abc4da745b913b98de8b1364dd8a1c63da4c8f11e52a2ef65b26e93a6a35d31284754d93a6d09b9b8978d91e11e552266d5089b3a844ee637b0ccd4e88f2754a7f15e4b9164791f41d039b8bf30ccd1a6371b47f4ed5c30d3a44d5e17e9d1569f3f8bb2752a2744dc6cab4989330c9f2ad1f33)
(k 8 13 0x18a9523451a74aa8752369a552f69991e44c414e9576d1164391e28c8f3886d5087f4e96d4154d1575d46b34699339391b45d6f310e323c732d89d99946a50d749e6e89a564790e13b133f965166cb98a5b91bbdabf4d2275d4683fa669b29c45b8c46a3c3a8413351aab13623c215cca31683a91b4d66a76da0bfa9d944a93b4d13a458343883fa6cea4e9142ac8fb2aaab51539396eafd76624903d8fe9710e3fa6c9338899c6d3720eab469654b44b8e349834b2aaa4557496a9aaea54a1988a12f699a3450b8c3344146aaeda39)))
(k 8 13 0x29f152db5d10343c6996f3fb28ab5bc97acf3754e2a13a47dbcab2bf53aecc42be30d8b1b9b93753e66694b73156d8f94f644393156d95d3438b2ec4867cc58a14b1b5b8d76049fb3454e2731296be654479d4a5b6cb493b2ab699534859c9d224cd4a31683ced3523f3f069abecdae93bc6cce9a12771adb3524ea7a6e8daa765316af9332bf1bba8d3c6d342ba6638ebf5d988ae96e3fd7c8ddb44d98652cd48dc9e5a595155748ba8f6d27ea5a8e62d33a9b4c2b90599adc4feca65565aed7c4fda65b8918ad548fa7e2dd0757e6e244cd16130e268fa376d16ea5998b757d6d95d34b6854e631360c979fcb7afcb6d279)))))))
(br 91
(k 8 16 0x282a3c9d5b24e18e5ad654d187579ccac93927958cd69d4c9f9394fed254c4cb8eae5acec9d93609b5fa6e9d294991069bb05864ad3b6992f2be9ba55764ec50d044aa35534bd573312a254b54d93b5289b254b50e39dad23f882a6cab99a35822944687f5293a5a8b5083aaa9ab691aa5b49e41ed2b29d4a5a89b29d3b29465022da348fac326cd725e4392aa54c82cceed72949b50c6c5997620499618b32ecd3a98a52bc2951549d0253d274cb0e5614229ca124da49fa8caead676254a312651b34274a340932c32bcb4a929c932a599c7cad89d4d8a52a69b95857314c11369927613a8126537330aeca44d14a69409332b6189d264a16982654ab308340932c32ea52529828d1262815fa6e370f)
(br 97
(br 68
(k 8 14 0x11722e9f1194691345e4eaf10e21e2e21e06ab2729688f2aca4a564e44d0fa89594c843ea3591f502b515546893d24b791786a373946499206da43d0320aa6d9c93d5493a070d13219ac83589b86aac2366636abc8f91ebb3488c94499204452a28cc14fa49ca4a9ad34646948a7443d03b4a7225f0343d1f3f92b5253923e95d451a252a89ec96db5574ad3623e47f4a1f106bb14ca4db52b244b2a0a96d5e4ea5)
(br 64
(k 7 15 0xa3094aaca366a34952641072d5745b1dc933e95d4d5224dd5dac8aea6a650918caa3594c89aa4e1dc938c9f55994848c65274d4f2b50634a515253271328cc0c8cc6d561e48c8f2cb24d6a1e44d24c4a9a57615c871964dc3d1f44d469d11a246b22c85f947359486ba6c96c9c94cd4f226c4d96c3f9dd32a5)
(br 76
(k 7 12 0x11918c44cda4a8fa9b1c630a348c9379391aaf25eab12e2b287a3e89cdd0d4a546c526ecc9355567210e3cd2d132332f48841554699b4209e42ea46b2b51c62275d4d632958aaa1a9aa45595a8874152f24e03c4c8bd655e22e8dcbd561c47d51a744aeae43d1f3f851aae711fe6a12a0fe943892b3fd5e4e12a612267f24d36a5)
(k 8 13 0x11b124511e48c8a4c9d1928a54718e64651e44c9f5d8bb24d5e49d1b40d568d09b34cc5a089b34c5995ec5a689d3145d1054ea3446a6aa513a3f98a698c12d4ba3149d469246684aaccaf6289da0ab32acaf4e94a69a487f314d3174a515620cb34ea34a69a6878ba1651a4913398a9a15ec534c9b8194d89a1e69ac8b327ca33048d9593491a9d11e8d91b5a9836518245d054e84ce2e8daac9f10347d1ba0a74d22669d46d743491b358c82369298a9a535824a89a9a48d4eacca3292698bab524e9aa94f291))))
(k 8 14 0x12f48b14288d22862626e8d834cdd2789a853627c931d4499a44554d34b149912b1b495348793aa8522b324e449224c893c4d421134fceaa1224998685a4a3246ca4ed3e97c4e6e94abc9388946c44cdcaf0d29b50aec3a881284893d8814f8a89ec9f3984a4faaca632f1ec509329f4386997687938994a5375792744d3108198d744cd5497cd522b52364a494a04911ae9da4e895f8d10a1264f72f226932269f5992926465a255e0fe79169348f294a044d8fe93a25761123fd44122631c47f59881225772713149d3b5d895c4d669b09f4e5493c8575052f4ca533567a944ee661a75393893a7e1b5699ccec69d2c9396756e7698cce2e46499db4aaa522867327094d4e4f4f18d36ad23052299cee364ad3b25e3369e9da630314b93a629dc5c528391b444a85221427b12b414dc6d9eab))))
(br 139
(br 91
(br 85
(k 6 11 0x264a93049592b99abc26e3699a4c9e93625656a11764994548446919409526096c54982852095e25f452d53235c9b2fe673b)
(br 93
(k 7 10 0xa5286932868da5620cc5b2a84163454ce56af11930caf296662b68614a8395c7c61c83adaa647e6647e862bc3b95ec395d5c6285798b4554c39ac2a98554cdc79b2d8d0904af315333791f50d2b698d346446ed25aa8b8b143a2a42af3166f3b)
(k 8 13 0x1331aeb59175328a515538f9335f8af2666f3b040d04b12359a51d0e265412c441a355f2b0f62855795a7614150cad3b276adc9d0e16a4e9eca10f68502bc593299ced4a262a2a4ea124e21676d10832650acf27698b0536e31a6304994d898a6d2624ed324c20d339ea429b5084ccd13da94870d7c5a664cb4c8b24ca19264df4262a664ca6e771b27a909414f5a7a291f48535266afda4f238c73ac8398d23bcecaa8e33ca4caf47e7255d1f9481c536b1162951333b9068d6086b93626cb64dcef3b276419ae4da4caf2b620caf1de569dc7d324cc4a6376555c77135264f24cc995284ca4c77aacec2128aa66691de569dc7d02c3)))
(br 97
(br 64
(k 8 14 0x535294d53a4caaca2a525652946682252970f248a666ab506a26c8d4d69a484cd38932a526a46913358a52b3290d422cb5949ae8618c7110e9b98ab421ca525d6a5685755594a6b4b0bb99a9741133486534d2b689a5745ab9dc0914ccd56a44c22ccb596526b253310fe8f5689a9e48907998a6a94d943ca5244d5d629309956519a08536b23cac4a5989412af59536663165e2c4ad2944dd6a56957191625596a52d64ac95a5594a999ac0c3169a2b4b526a534adacac4f226aad2d498a6ab189844ac44d596ab26ab5aa9592434d212aca3341233355d89b49c27cae4cd0c4ccd54b3b1194d5295a88d232a1d05354a55a51d431e490a249aa4329589434d54b1f)
(br 76
(k 8 16 0x47e8a48ab418c8f56d0450d5b4d0795a95a1dcadab9374bcab8186b5789b06d1d56a56b2c7740c9ba52af1c8a0ad5571c6399573b0cb55c0cbb591812535924497d15965160624545566768f84ea6e26e8b034ed1f5892f0fa4dced035588fdb41da4447843452ae9dd655a1f48fab48f57cd44dab66b82eac4ad40c2b5c65b9d8358f243ad43c90ead65847ab63e4ad1f23d5f47135a2819ac9354892944d6d56462a6ac089aad49d9c9834524562109a1a3f2923d5a44c8f57a4c47c8293ba0a52711fe8638c9d2669ca0610ae66b9c46b9fe6a1128f12923eae772bd3b9387724d034ed36a5)
(br 88
(k 8 13 0x55877da943a2cec47c0c55879718e6514d23baae8195e3923e23c9ba8a691e6b22b361276e315a4693b459c8af47e533513118a9aa3e6e6b8631e5550f234a065d4d67623d5e273454a63f472524cd1e50d5e4d6065e456d64b6a4e9aa87399d9438fa944853638c59ac87338ca1943a9a36719a42fa764588fa9a3671966721369d23d1b38cf213938d0c479c68d26d1228662d65352bc718c589a6638e875747e5293)
(k 8 12 0x950eb2913e498acc155b3509351e5228e49d7d43a689f28aacab447abcab9aa3447c8f5693b2beb211ead498930ab92eb22bcada39268da687555c2b51aaf15e8fd1c56a4e520bf595599c9392af29afa349dabe121acce6da9b15e23c398e706b69294cd1fab93b95d0c23cf695aae23d5e4e6772752a248f93b2beb21128cab4af4995909d8c8f2759a881aac4eabc1e5133587944e868fab51a11f0311f568fe1a505504e34315a5649dacaaad061256541bcc9ca6a428d0adaccd54a91))))
(br 103
(br 82
(k 7 13 0x1832629155d2b5044eeae4ee8295a6c9ea62535419c83c9529ccc5211632b4d89dc840e4b1a6a82acce51b6d20e57847e5ecb40c9c9968f95f2ba28bb24248b2c9b8982b15c3c99954af24ac9baca737520caf98971535412bd791214dd645aab2a0ce6774316a5d8ad2acbb4285720c99509134ad5e565419dc9ca58919fa424a4a92668a5652915ea998a4e5e5594e67735)
(k 8 14 0x5498b292349908920499568a2a524eeb2995a84fced62849cc12a50aec40a52b5899f424c23d03411272956856a04a955850b8c9f23c71a068b2ad62cd11e1414d64e98b2d5632cc55493524e995a856cc55715645ced1f58a444c90a4a59a4c5964d489ca45050294932ad548a14ed5638d2b10744e86106626295531454a73312d8c54c4ef3b0894088b71a3695a26a158836906a115958a6b3b5da6c20ccba19632734320e562a49524489234b1282a6a64ad89b20ccba1a56ab11a5887d47c9cd0d3273a2947565351371326abb1365d96355cae6e28e449528d2661a126a922444a34a3a6ab125626c9389a6652af))
(br 82
(k 7 11 0x3dafc852853b11256847a24995782766293a0c47abd52cb17e639c60e6ad2a5964ee36931392655a5891b4ed7e9b1414d88924d524e51a2a5274d69626b339d84f11b6d5068649c66a4ca11965fcee36262509359dccd3f17f3971aac9887f26c65d0ed24ec3ca84a9a26b22bd3b55c13c796598ea12c6722773346d270d2a0ce421eaebeace5348526b399dafd52bb)
(k 8 13 0x153334e52f35ca5947a98acd6d47a189b99c9c54cc46692765a148ca72549ae98a4c668a1b2c5048f4d977339382a597431533398a8432e86286bb24e5052fa2a62cb99abc112509b4b7a8eadd1450c844c5364c55557ccd962629b6093313654c6ce35f8872bd773b0e34d8439173b5d8449173b285561429b2ac2869bced36bbb58d327650aace3a389911aa9143a2ce66a55d1f2d2792249da3ea94084f956cd0bba2abc4ed76d72a65d9392fdc7311329f9434d67299c4d26b1)))))
(br 130
(br 143
(k 8 14 0x8dab424e3650acc56953130ad89a1c46d135696691296a1abc4a86f4d4935682366f5688d4ed241bc934d55a24d354ec65220de9d129b589d23cde49ab5122bc49a748c891b5a6a49ab532c32264895e46caf236910e256a9b136789daed0e50d3528cbb979432da938abab6866f0e6a7cd5861773b4bc61c6c4ca744c5a69a8bba19535315a4cca526b128a58d662ccbb6ba4e0fa996192f30c5dabe6646cd72bcc3a194535ca2abca32666bacc4395ebb29e60932c39dadc6793b5185693345153411325d1524cc34939cc97a771325e9dccd662a4cf51c9a9532f1262fcf64d52743ced96127530a9a2cbcb713b3b5d9291e43ca44a8a8693a242923955cee24d5a44a6586a5)
(br 141
(br 80
(k 7 12 0x2ccad1439cc4c26d761366f59c9c46a4e4d94e27289a4e9b67976b12864e51a16246a833921c934ed3628e97a773993a941fe8628e1fd4b3993860a64892862964f394d840c9d3b54aac26dae9d8bb26e4eb7)
(br 157
(k 8 13 0x7716cde26c5ba39027b0349bc815da1c29d9a4da4c2c4bb2b58f378ad176d62876749b0c22c45df4deb59022fc99ace8e5ac6f0b34cd825fd1c812d9472059619b6b2d248a4299d1c8142883a6d26ab18625d3626c721829bd2a7a438d730ca7a6cee11aa08f69b428a7a86c30faa1a6d26b7139a2921506da29d412436d57d3643c5b2156e1565bccc5f96d0f24552273452464e1c649976c329242adc48aae86a5)
(k 8 12 0x6f12e54b3c4c95237844c9e8e13254c9d02ab14549d9e2a65e224a2a66a95589943a9410327558489ae66aac66adeca850ab9994f9c8cf3354a89897aac4be8a89a94c36592f4e5130b743d4f94a5ec3b2a4c234b7978b730e666b89baac94b3cb7129af8af96e779bb0c2c68e5bb5ec633c49ac4b735c50d5a25ead48857cde772be97a4cb75885d24cb74cb0c9792f1867715a4c9a4cbafa968a5b4679625bb3423d62488b5d9d12c31625bb5e9f49)))
(br 137
(k 8 13 0x1294e4711e48691e8d1269506f4e94323d5a8915a2b49d9d9264648957a4494a8a9d95e28caf24d3a0ee5d16647a87594d4aba4d5a9912a20444abc949314a6b28510248912935689b2143b92e43a0e9326aaf54854ab29ccc426cde2ccaf2b6b29a903274bd42cf1861124f5b47b4f98310e4f2e76d2e67b97897a6373498bb25ecb5089f099c9d32c305b28e8a998a12a57613a39dccf72f578bb0bb4fd4c999224e5332a7294cb0c5ed5330caf3d8c31eeb623465aa5772fab8b4d15392724d68b29054afe7f3120e18735b3aaf339da945da5e2bf452be999bca56184d9526f0f64393f3529a56a04a50de4ce6a2a50215d335296c26ca9379392a66a2a49b52929409de7626693df497dac4ce529c92f54cd4388a39ca955e0f650d5fabca457d3fa9cc4b3aaf3311aa1a6a305532f499392ec9cb3d42b1)
(k 8 13 0x4dd290ada1a973149c4ea8aa194926e66b7049d6d35484ada87274c67609348cc5c626c9199ac43d94994856d2d43658bf9d9494ec49a764fb2e66a515a90a5e1bca54d5624492f4c899a2499a659654c98a5f4325297d2d334985f9976f0d265e0d3313a939db0c2c66651c164d7659773b15ecf8c8af1426b93357aac7197699ac4a5908a51412ce4fcee6626ca54ec5399e99d2ea6ab0af21556d31335593e2c4a59daee4f07))))
(br 148
(br 141
(k 8 12 0x1692d93d4be8a24c978793d4bcfea928647a2452d2f44d5244a349ea5e899995052b5494913d2b29d12a508f568975492b528972965e28a87aa4b5262ad0f2a5a58a1a964226c5baa4ab29443d52ad66a04368691debe6287330c872963e2fa52a5c4d94aa72dd2751e762dd4730c870d23ba6ca5a4ac42d50e424a53c8a9126ad2d4a589981424bbaa661d14aa91ea1a967a2266918689d1562187451f493a965e99)
(k 8 15 0x1270f693145548ad4084d9a63ddac814d5621f4ad93649d153226c4d93d4b2d12b53c871dece53ca2d7c5aa8b4b9392b2574f2fb2f4bb2c468a94ad4a4d4a55886f2bf35294934cabca1921bd96ba5a5ea78996bcd3c3aee554b594b2d26a9ec866f3b1455365e9b865d1d374bd13b18b3d1d2f4dd13ad89b22c4dab6429271326ed3a996326c61a623bd244b94ecb29aa4a16565856b535ab1339d1138110a49d94619272949b30d97572629599661d26962ccd31a6bbb0f1313659a275b2feadb2c5996e136b330eaf2b9dc3c56e9aa78bb1ecd3a9927315192d6a9c4ca6957a3aa6d3a59554d429eba9aaab6b4bc4493230cae34ce7399d93b294af332329a713065d4d5a31e9ec3a189928e40966cd132af0814cb0c516869aa96571f))
(k 8 16 0x12b0a3a2b2c86c0c54a8a50e7a256a9989514ad6d9cc4c5996d4ac915484caccbb5b91a244a793c6c5496ea1c7c95a7665a06235278988c8fe46b0d0324e8c98a46c4d335915296a2a2a493986991669398666a345b4b746a4e25552a58d9192a486a6ea2a3457986991514696e54a86a58fd04aca924ad5150cfe47d6e22455a55520a952c6c2a54b1fa088499a61c6c868bb2dcc554543a2909a9a6f1f2129f89bc2559a28a5565379cc4c86a130f4682ce1261c6c84a72acc4c5bc7d334d0a32ccc3878b32acc321c91166a58d96b272a52044493254dc44e54b4d26ea2d66262873716ea1d14b8a9b538fac45268aaca62938cb4ad4a2ecad977651329c952b9a84af13f40897a98a94e68acb28a514a5b597654cc7adcb6262944bc4d158193729254d14a4d4e3f35))))))
(br 133
(br 97
(br 149
(k 7 11 0x59d3128455d0c9eabb5f51c254a59ea8b5702554b35535b216343a496753c8312a8b12a58a5c45881569628750c3c284ee51e1a1ac7d434a14a98e2aca5524772aea145c9c22c50c3d19a29aa4a4b15a83ca852b211574f825d4b5f14b57d5852d7d2714b5739852a550db1893aacad12ab121256a95172d)
(br 154
(k 7 10 0x3655d2aea3a2c5694a5ab1ca2a5e8ca544e93d5aa7c2858e4583ca852a43450a556a204c71425594a956c88b142a5aab0d31c50542954ec9c5a9969d9422d49332ca1cc8b51b2a132d3bc185696375306da163751265098ec112924d5a8b2b351abc8445847ab4a5292a16386c8ad3c9836516252942732d52a58d5b52d2f51e1a4ed3f2d)
(br 134
(k 6 9 0x14a5096b2f182488935269ea3c84a58a54a4bacbe922eb59a2863917991165a94252a444098e45db68f27149b390e5b86392ea54a6be29529939412968f2d)
(k 8 14 0x52ac6a2ceca1cc4516af292622fe7697852963311455acbc4896b3b3b931458972aa47afca4cf52f4ac6c4093e5368e28a9f97a530f2624eca1aaa3a26c40a92a52c448a84ee1dc52a85163645a9dc26682a14ac9c4a52f49d4212f1b43d264bc849118dcc452eca88aaf2929a535459797f5a4cf4f6865153155e9625d5ba3cb4509414f467d2d1e439735bc9ece4a53116a5cd6f27ae92928b2f0d95449d5154a1dd6a2cf735bc9c4a54d52cb692c709ed252d4a93e2dc4aaacb512a45ac44f95641c8350ebc9e1dc9f2b6a5b1c93a2c31a2e3b9026393e3916a5b9564fc189dc142056220652b516282863ab4c19493ba6d1458aeaa6d56da20aa128ea7a7a97a4c9394d97a7b490a14a93f3b488a2a52a688b6aa0aad2d42dae64193d4badc4a90228e6d5d54945ac6af21))))
(br 91
(br 82
(k 7 11 0x1e5452a23cb642a89dcd541a88f2a92744f6565553d938a14ee525266309129a2a9a5267a3663a276a93660a4d49ac9d311b31daa8d95253b286833f0f24e96a4b8d13986f22e86afc973d8d1254a941c6c4c5024a9524ad534fc2b1463d95ca6a53494758e2151316b1d2530923b3b689675553125444c357f2d)
(br 77
(k 7 15 0xb521493a129d93b2386ca5baf3790655cfc4296b1709fa5b1d42686868588c4453ed4c4c92f55c8e42496ae73115bcdc9cb64c441524a3c752ec721a8b8892c4a12b64216c4c70e4725d8e812121bcab8e893a134922e17e7e93c749935896c9e1a23b3b4b5113ea542664e4c65e212994748e4ec93d4d5b15b54e4e8b909abdcc56e4f9b2d8849b279274b5378472428ba85067707720c8620ce69f)
(k 8 14 0xee4fd144f9d44fa1427a7e63afe49ef23b83f236ce274b20b6932ae8650a54ab89dd5d4f9084c9dcd31bc9713e2d4ee839f8c7106811de4e242811324e9dc3ab1c1168a3a90a9f849ccab945a789a9072f968d328a6f20e4e28c519bc4c9464fb4cba8ae4ca5c24296d5c93b38bea7a0e7e28f3b1b33f46c588a74a8752ae8f2d12b278e854d15551524e9331310a7928c95a4e4765a95849f4ba90620e5a4ed4f18f4746c63cb63a1274354ca49333b2535723a469322a683472a695d3e122644a5414693258aa49089d8b883a98a948656810fa20e26216aa951321ccde1eee6c70b1ba85d2256513b0da48a292b55505328e8a9419de4e87)))
(br 88
(br 82
(k 7 10 0x2ea2238964452aa8127aa693166aa445ca9988d1205498e929524a99e9594c5279aad4c286597f49255224d5494e89f5a9350ee3e9756117f4d2369f9c553452565a9034acf24e89aa525d2829a935949c489a7698d35532d)
(br 72
(k 7 12 0x254a29458dced2f4c412640c6e765748128b499883ba54819389597c5c9893f97a7c22c955f89f658b50d29527e7627ab5255458184a897592766f127a4a0e8ea04ee2b2414d23ccc4ac8d23c9131d29a43c4d272112f28b31a692f05ab2e8f27a0aa40ef216a9414753d5a92a40ca1ced575268b2b)
(br 67
(k 6 11 0xc12564bd295060a40d174ae8a486aacd28aaa94f27d3731252448f25159a22c956095f1964fd1e5b1d126ab95796c4c4e9173b921409a753c734589d4a95327)
(k 8 13 0xa7a4f675e5434c44ed3190890a5f579fc144b52e49ad4142774986b50d052d512286a940d1a4151745252ac85dc4896976ea25b214fec21d69b55098c853f8296a22e8a34521aa9594d425d3e4acb44f9472149e26732768e89fb089f8991d49e921473b27ea3c7490a2e9fc9f1616b2d45c9f25aaba9321152519564f9aeaa4b4538d623cec3049790a8a5196b1da19294852d46c1dc9f5ac751311626b4554c9d1e0db2113f3b44d275088116a3066aa2c0c8b20a9a88b555352e8a725d27a78cb5aaa422e2e22d4e9f98a6c277612434d4a5318296a2a47729e39a7c82a2e8a0ea5d12d41e4361536aa2ae88ca52d20e4d62e1deae4d52153cec909538b8ee4854f310aaa62a99aa43274d93113f8392babcb44f94624f1628cdb210ee379464591f27898969e4464792e8e2b514e36916132a74ab063a7d))))
(br 85
(br 147
(k 8 14 0x88932910b5a5a4266a6c469124893a8714a274ea9a8754d5821ac8f569922449b2956ad114a3aa6a1ac8f569925a92f28c872fcc92d61a2448710ed1959295d49f93abf4bc5fa1e2e192854d448ad6428127e5193a4295a5543191b0d23d7e204995aa54848954d898afcb525a9ea62c9529450bf47a62a52d682262c9204a59481747129a7a43a946096a9b9aaa41f4a514b4942a2241d11508a32b4c12fe5a8b)
(br 150
(k 7 11 0x62d0729c971474bd8c27d0a41d033b08e9025fa3c244854564a524a6122563a7d23a8728e4b84729c3367e9741cbe13ad1204952a6762fd0ea525e9e91d444ce43831911a9d1c9ecfd2e243472433f4bd4e27e0e9b)
(k 8 16 0x1455445a96723d4360cf44d94b35087276a2aa3476695122c9d52cac52a772f13d0c18ed2d455468e51d4d50caec4443cae9e5154b5465f3128e8b9a24f95550e7a1f4526baa2a7b43286562872b98895d7c68d3e53090952f9592ab4712e93a79814a4d3305519d8a2aa6a1945a389891e9751e9e69848c9235294245ac74fa11e94b0484afd0e4ad3123505069a3ab2499031d488b55d4a7a8f090b5a3a0f5116a9a90d369a254b0537210895a86f0b59dd1c812429323aa0ab2a1a5f31489054752958c45c976c97719d6351c9729d265f23a95a534f20aaaac29791da6a0f3b668bb97d634ec53e86a6a5c49902a713bbfa9b478484f52fa2a42c9204932424893a6096b594d45363a4be322b6a5e64a5a46434726a5264294a5c3354b9dc1c484fa86a62a74d9431525acbd352629ea6b1d1075496b290954bcad4b3f)))
(br 82
(k 8 15 0x1d5290ea949313ccb44a9330927442891a88299e48596891a2a12cf11b4fe8b050799690a5244a4ba4a50b2d4d82ecb549252853193146d3f828cf45d0527627c6b610f63f9454b4fa45d05ba8634153bc4974989274c6a28482c9dc7b1fc7da2a64a888f20e8a515573ba06499459d93b23729969c49d89dcf7128288dd152d94a1592a925a22a929a90225e95a5a95277494d484a5aa492d4aa6a408d44ee9240a6a47a184890a96b1d1e4d481508c722c9f4d496a0662ad12d2c92d86a6a07b42d152da489d98e06165355249dc0d0d28b173b92d4252a20c9495c4785b418fe632767b5493b40d2b5444ad15aa2932f4a45268a9ea522a6771b2933f82afcac89aa52a92e91d4d4a91e529224e227a448f3594745a54b9fa362049796ca50a4c845d0d5f94e519dc4c6d2a8a05aab5)
(br 106
(k 6 11 0x10e2c91ea1898a4e878682864e98a1d1642442a231d49d2aa70ea3d9324e890a4490a6a4a6568753afc21c9d91d81926915fab43e8379267709998a3a8148936b5)
(br 103
(k 8 13 0x11d49d452228ea4e95264912844a896a5ca290b09348974244bc4cfa415352149f07da292a429a44b9ec3292a42a653610a9b27c98a4e7b14998c141c54da290b29264506aa8290a8124f3563aa42a4c7a290a25ca7a769f112751bc5352d51a059a5149891f1312a50d1240b34e662c2065a4b63a9dd0c4093e9aa8442a7649e5a8f0ea4c899548c749ca74093f314d842a048ea4ec714140b350e10f1d2648d20a8148ab41069f25c54a5341408409331339929474fa0eb1d2828ea6522b5)
(br 62
(k 6 9 0x31c4b83ba64810ca6318e7b4d93b2770921e41a6ca59064d5054bc4d3ea90654d4754589acec991d47b4a8952853149c4ac251d639054a53b12b0925a4d5219da6d52a7)
(k 8 15 0x8b25446a0c459264f52ead126a10892748d3aa0a94a76286989d49323a82a055a54a8c2e90620d1328698d3ca1a6250912408f33b56a7c5550d4a93a44942284951e4894994f4ed3e50c5d4451a27486a248d28686a54eaa727a5061a3598e25d5a5088ea5a2867aad4f89f8cb452be9da54754154e1d44fa1429e7a8ea5427c955694257d174ed522554f45849a428b096384f52e47b1c8993b84a8c259461fe7a27b458488f286269f5684ab0424e8698ab43a8ca3052b09539cc0d24c4ea4c50250c96a3c32a833131b1c37a8c52e7e97aae4868e22e2e4b60e9f56893a63650c63d9743dc3486a62cb0f6a3107a590687a7d520fe398ea1d4764486327c8f4323a1ee4f0d152408811ed3a305094ccc54e9b)))))))))
(br 139
(br 91
(br 82
(k 8 13 0x9fd64556634913d3c93a4c53b8d87746c9d9391d4f67f692622164e50676a922644d2fb18a1a77354f4f24e8a6cbc874f6360f24ecd420e364ecf64e13e41aee7ed92929392f5253bb19274e82c56a4e88954d243b96aa126e1cc8d97a7a43b644ca924e96a6c94154cee3644cbf276b52749daa489b667f452925d55f0fe5d1e626345135650e5253b5f8772852a59ca14c4aba77272575f50e7b0917695899276222a45a9dd11a485f99ea911ba2a6ab59d85d92e3f9e41e4d533cee4fad54208321ec65510e9ec6c9d4fdb339)
(br 77
(br 59
(k 7 11 0x23486a54a112a20eae1ce8a19c419ce42194419ce6609a309f50d4c4a12db048491b12b092af152da661a29906222a9286a868a07941506a190a14aba8a99a74a48b1474f20a47994a3212f989e51b15798b0532b5)
(k 8 14 0x11542463a74c1115a196698c848aaae274c1a29499082fa5cab999092729f89ba5612bb0fa68966c112ab52dcec418794cb8e1e45e44d214172e25efe2266e485372344b8fa790e67b59927455090f321408b510963976794fa8460899a28995a884a4eb312198a129f205422374548420cbf2742497a422fa6f31a48a4a664cb448e8d7974b52d8cf558999ba542da6690a044266e9f9d897a43af05b20c7bd78bc93dfc2393b4ccb64cd2e4197eae8516a46e42af88519c8717c6090a5adccb624285274b55582f17d06524a116d2111da18fa98942b59ba4c1333149e2a2cc868613ea558224ec727357102435395990d4accd3b11))
(br 67
(k 8 13 0x1dcd9274aca623b89dd65025153b4ac542752a1e4ef392b69dc849dac620c99ab88390c4c8a93b61aa6274956a898a0682468b5d5e5246c4a90b2b2af3b4cc244c89d265024d5520d3492aa89a85112152a2a50610a95286216564ad569d9ac50a76ad95653bf88521a952057e2c6a3c6caaa924ccecab2f885254234e64a50a3ca849a92a42aa444825a29b29d3bc9c8a8ee265b22550a2645d89942a54811de762433b12a3bc6d271d)
(br 62
(k 8 13 0x3646caaf392af212ae93841a84d99ccac2993e41883198a12749f258771fc83a9aec509b2284d99c840a74a92564e28493909ec4ff16050e3c713db4c97999333b12a4e8772043ca7c9d0ee88a557612b111dc4b9069ba865628ad955c41c9c4ac54baa6624d0721ad91112a3ba8498a4e3646d8b24e8aa8a994ce76c30b525c996c85aa546ca649fa7e7616b3b277214544a9631b49c743d976684999d8f2234a9286423164863a4ccec9307f4ca8495d5d2b09)
(br 97
(k 8 12 0x15726f631433313a50d4c0ee952d877af8952b4a9a664f8f6a19b81e4ee40a841e5429541aec4b9324f91512b3949e222cd434c4d9446921ac9f254ee1cc224f75f127d78f68325c26672516673750cac4e84a9a45a92a77a48958889712a7b11a4a9825a8f277508af9076728aaaaceafcdc4ba6f431664ad1d271b163509321ed3a254d92c6775a8772558216a4ecc4a4d16362fc409664ad8c9a97e9ed149a92ec0a67598a84a9ec7f05b5092a77236639021e5425692a8393825e6641a8441a4cba98357115aca8b4990d6c508a14b9266044b9267928b55598732aa89a5c90a4d020992db044994950ad4ee1e499a729d1459bc253f3b)
(k 7 12 0x2144ee8b1315a468a1c2952a4cf427c89428a4cee8b2113aa289d264812a50abf3168e93226565428c7486924992bab88d264c950a5450aae27e72908c1364a155c50ce44c93a50c9e5628450a7c9d5d8a13d8811427727e76474516562b49d5d8f69dc4c235a2274b22648dae93ba4cf42053abf12650c861273))))))
(br 88
(br 136
(k 8 12 0x1352629b49cc329446a4e46c3988d4bccc4dce60a2829cd754d2baa6d949cc14ea1e48d49d4acd2ba576268c9134c5362cc9515314cab4596626d2b55938792324d91b050da409d4a566a44989752969a9e82969268d34524d193d5455d8655e4f359c9395649ca0acd26b3b099999359cc4d311496a8532ad5baaa6a4ac9eba9d13b49daa3a9494a8752567a2569a46caea924ac9eaa44d3b49c81a4eabcc66ac1)
(br 97
(k 7 12 0x52a6b3b2849ca4c649452e9214e66a529350aa69a489ace49d26b215087113590a35268b2728d891484d227493a6ab55089b90e47c6d0f117212d487a75269511a87a669389ad753a23c5b284935a9351d49514249ad6428109b5a9222933560840a6e3612625eda9b267191379dcd64224d1909757d8223ca15556b359c84aa8a5d3249ca425acd45aa0461495525359ca964e77)
(br 130
(k 8 13 0x2629b136469424e526204a524ce62862dcec4094a7728446a4d2e4c53714b3945b349882ec974dced319093b4c513296727913ba3898a834d1c5021c46cd475ae773949893272205353baa69ecec27ce2a693224e73314d9334e6262369fd349d9c4a2a2698a773952aa499a724ec49d159a54c9caa69ea6e6228465aae50ccd39899611c49ace54a9d18f9894a204a53b877ab94715da4a3254a04a59d93927cab15ad32fd2691)
(k 8 12 0xb544c52d144c5273bd5c90a8a29535166aa9de4e1029a8a59392f485367798d243b8a6c850217481a384d9dd3d49e6a4e54b3b089a7d6aa11263e9274387722d3628aab668772ae8b1163e927439b4cd24e799093126b273341de4f5d2ae818e621c932ad964d5194fd153a13653541c693149d133367f451213b926a292b5524e4f5274dcd4262771c498e3438cfe8aa554b244f8a14b91649d41465554784f91f133988f11f13474fa25c8b08b3bb34458a14b99a4d67279055a29453292a4ee6aa94d8731e48789a96d0f9c85b25d0f4de8aa92d54a53423cee4a9164c4d51974db59bc9babaaa8ea5a8774ad64658b55549c9746f9dd1c8ca4298a9a4c6aa8124e46a9522cf))))
(br 97
(br 161
(k 8 17 0xa2a245654712b3595a36adaccc088b2752a6344692b594789d44aac8e8bba089523e6ab50b31fc8db890220b454e53d4a88f4e66aa5316ad88f26e3695895244993056641494db5412b3154ad5627c87a6e9b2ad7629acd4e54a514ab2d45593ea514a95102c09053c94ab3040d648955a3db34908b21c9795963424415214b90fdb27a669b2426ae210bbab954479762d32bc092bab939426cb595cce222c8f21c408e2ab93875264a51b44c94a8b1353392eb30bb3c93745a129f242814d90933c4593e4099c40a3c4f92a8746a8432e3ca52ad0a2aaa95164249d13aad2129ca953e294b540b2c25c9b2435b2cb1b5981be5c8f4a55a12f255329b5a84ac6c2566f091373952a4c26ee6294b54ba6e55855a3d552eca54087914a5dc249d4f84beac176b240a6a529cc939059cd8c82897b6a2aa0c6d673b)
(br 154
(k 8 15 0x256addd426d425992b5a95ac115b4ee4e1f6664ee729d12a9797f6328ea0a0a87a425067221c60a64a522c43a74aba1ea09c64e254bf1f4b38c92b2cf131833b3188ad6c82a5f634d84eccc9caceb7aaf2b15757d5593a322bf274dd6cb38799797f63356b19833be08ec136285777511d4db045da7666183671f4b3226a19585d49d6c92160d14525065fabeaac9eb61025289743d37b3a552f1425994b052fec64dd6326e5fa76765504fb2c4e5429b0774d957274766624e99a72ab157b397f7bb18b1ccc6cabb27486b64e43b966c158e7773242aea7227279365164acb7aaf3328b5bba8794e42ad315093952b644994206c836c9559cad6c62baa2cac9dc546c8ad50a77270b311e9f6cccc49db250ce53a58c50a92abccc8aa66a2d6c509a35bebe8ca6f2b4ed8359)
(br 140
(k 5 8 0x4d93abb1334e9162752a40aac49894d7502b51565249b998779592728b33ad849e047923e76b3)
(br 147
(k 8 14 0x14a8b0b5a0a04564c98a9679e8c9a288b20597491664e8812555623d4ad913a2749b255661824eb5515554955595552c442a6c9ab647418e64588322d9e136b31568127a90a268b33841b1c528e24d8aa8b0f28111a95478569568b2049543a84419592056a26d5f5cc94a0c88a82358f2234814aaec40ad542264b9abe9b46d2b599492931d0a1c28b32869223d2b3d23645d14424f243549255095152229339668a4c6d6b55529dc4391e2935d2931d19650d55022842d51ea53b87316d730ae47aac3bafd673b)
(k 8 14 0x81272a514195a5e9bd6495ab68d8a5204c9564d3492728d92b1ac8b14abba4aae770aa2d4b33d9169323a95a1e5651d4be2a1432b28b2f16640cee3646c3b9676310259a766655449993459092b09f50cdc95c542866e5165f1b27a94a5f0f142abccebe8d266a38a9a6ebb8884e66290d4c9ea43472ea444da4ccdc14b115ccee5d53e40ccd4220c87d4d471423ea63374988157487ca4a9929adc86ae16a5d9dc90a0484a7e764c5212435b2365dac72f26248626adac757262aca7b4714a65963276ae48452c44cb1de9219c89a62356ea790f282a5f632751b50ccc9093a4152fb18978dceeda46c3589e22d3e27a3ca27294cd1e4b90ea1302b99394ceae46e927707799b2c4c537bd9378da4ebe9b)))))
(br 103
(br 90
(k 6 10 0x428ad1c6828113f49e2673093a27594c88aa068210a499974349d198ea442066a948912263a7d252a08794f52fa19454e66a2ae4ea5)
(br 84
(k 7 12 0x8f254a289ed1612692764b91e459f44792645a94bb97343d374f9291169fc8527a9a8227e5b58d1b97a6c939454c5274ed419f93f65aac4aa062054226293a6c8f429095153144d26c7139b1a1214b3fa284d86948c1482a6a812649ca869aa966293893a95414d676b310a2059a4154524c82a7c9913144e0a9aa053641522ad)
(k 8 15 0x24c9f1432ab2742502a524e9521252a64a0a5246a86236125291b27715515094e521242d30ff434d53625e90e5c3debc8494b6793a848890a19c794fd3e465264a91d49da249d052354250c87c9d4a9111a408a53f927264814584a94a812650a2828e99c8b23aa0cfcd1222a1295221fc972c693a2c2553693a15924fc9721596ab12e4f8915993b26ea1157639374fcc48f23a55d3b2a8a124294a3a852733b3c97356d474bd3b8ddb42153b59b4d3644ca5244d326d1a2844b91e8928294a0446e7627cc73241e62a81266625163a9b276515218e8b331c829aa8198a449fa8a9ca96860b39d91d429429b0812550aab16950485a4942aba768f939434ed214e66aad)))
(br 106
(k 8 15 0x14328421e2a14a93a168a848a190aac3b92e1a3271432110f3d2632f55b0449c4e53a52cc62213e5595b1d12a558954f52f4e95b2715b31091a2893a86919ca96925141ed3a5694b271394e94a56a7f31ab821c9f23e1c4e95a4fb4c19d364fcdc4faae76bb093d5d3b25697a768926b39439494ed5a4ec4464e46a4445a1d56277271353b92b4503fd249593a6b3952afc1bd474c9029092a204e6474fa4ed312548e93593a633d15a4a93350c852f4d8955153952acc2053e1426b23a790f62853f13143212d69acbd361372f0a12053f133e89b50c3b90a509bca49754729281489492934511d4a53d3cda4819429dce54ab5)
(br 100
(br 85
(k 7 12 0xa2c84bf23254a4e952eeb1955514955484793e958c87110d3fa846ca929da3c8aa8295a56862048b2564ecd2421fe3a1fd192a612174cb4348993a1c5150947442c9eda42527474ca959f422e0650e1228297aa67e276a922c9593a9449ccd19a27d0b450a99fc8442c249db68438ce8520a5288f1ad0b9909f2528142db49e0d297aa48125433a129f3284e90a4ba0435a1a9510942a7e2a28a9d2a6829b)
(br 93
(k 7 10 0x9da7c9d2842346f849134f93a73116508de4f89dd155584a3a7d031a6a5150f46c9d3a08593d5c86d253b54a1c5250232d49445162769d284ee277091e48793b9ba1498a76a94f953263494441dcde9bcecc626b4548420e4e98d5c23e4e98d2511047c38df3b43a6c9393f9a93149d3b548a14ee125854d2369faa49dc24ba93ba6a7421c8d49cb22fe9254a168aa5)
(k 8 13 0x49ccb26c22cae1370314a4dd24c61cc8943849d0d0320449d3526e3a4f513a092744d1a8b65865887458a4aae73958a51c677430d21e54a22d0e89a344bd0a35885498a11ad313fa6c4d94b354fab44391321d1a23e4e11e879a81dd3a42d150952afc26cc64bc632566b4350e282c88c497c352622c34c2447a9414b134583bd4d414d98c4da4d962766342431a9422cba86a1d7e4ac4f68aaac249891695a9445a1c3e94a35a561249bc85171328a28b21849295cc834de2623d370f247a6f5332e47a6f692129f9dc3bcf6629b1365292e4fee69bced3ea9)))
(k 8 13 0xa2953311134c5522fcbbb18cd2a4f226cb32fcbb4eccc5059a52537292526db2f4f68a50e771b0a1a6abb6c89b50d9a334a4cc53b54cfc5d95f4d89bd153113b5d97f7b5493b9a898a76bba1ce44ec56b4c8b9088d2b45f9a76328654a76662c7374bd3b23254afcad9f89dd0c9d2b4b5a8e49aa4a19c899a729faa4a18b32b5a6919888d13f22cd35997e5da44871f63a111216622a4859db4c509529ca3256b345489daa4ce4eb2d362749d936a1a6b3917e5dcfd4aab)))))))
(br 136
(br 135
(k 7 12 0x11a4da9414a4aa0495a4566cf25eaca9eb109aa56a529246a32526a226d2b52e6ab3b185b551a9acc5355da891b2bac89f26ac74ae9ec31622b687a3863a2c439329508f4cacd864d4afcad4b56d9f270aeace4e27d47698c122a52acd5d40d362ba9d30452b666b31)
(br 131
(k 7 12 0xc19daacaf0a52565ab112d4e676af9a6468b133c9daa6ab93b44508276a355cf2b12865a16d1f4f2b10c33ea84a59c8c354d4f09f30cab99aae2ed473b49d3a133619269560cd44f893a849ca6693a9586c7)
(br 141
(k 8 13 0x10e49a9c40c95438af2cd26d519aa7895649aaa529295ac426e9e21c999389bad68b24e9595893a7493a843f93693a958e2932f59b0c63927bd83c90b6931e5a12a4c962529e450b367215ea18a850cac4be92aea56b348b3c5884eac4bb688d157429ebe5466e2c4c393d25673b19e33eda19eafa78d38e8d52c463922cf9384999ed119eb39d8a129493cac294d5a4a56b314ac761d1c0756ca655e1f536528a52be939dc49d3a818686b2727d0a51aece3e9432b07f4cd82429274ec352a292c321aa4a6c4ea956623a950afd3d4786931ae931a4a6c4c51dafa8e20c97a7a1c9593a1e43ca2529968a49e49d9ca958eb7)
(k 8 15 0x1372f4ec9f33c434c7a89674de6ac32b6a9abe54e6e1fcd913ea331e9e31c27ebea9caeaeb712a256561e49d9aac4688c76184d65ab130c9aced3e4d4c79782761a50acf4f55cb393e15e52cad5b2a2bdab69b8689d136c14ad7c9aab62a3354dcbc60a6b3b5bccc54d6e14b559a89fa889f16ec73466e59c67a5cc726d512566892b2ed8e2753eb7a78b71aa5bcacc716ed1abce49a9aa588af18f2912b4aa1c4aa6586555535448107d4db4420d36c70faac9394b4f221d5f4e90a955b8b11e43cce4853349167c9c4c44dced4e4bd3b5f897a671d4c44dced5618248c7457d3c2bcab6097e26e97a6ca559cedaa0da5191948abca3a5e9daacaba7697acd9e136b29d4a50d3234ea4a855ccd579ab044c6ba9d13b9ace426ed212a9b4d66626f3551cb56303))))
(br 148
(br 141
(k 8 14 0x1496a992931264ba0a57c97414c99da5a50caf29692b71214b52e2956a2b4af42b3c4991997a0a14b2d5258627eaed94aecb44b54b49679652ba499424b94b2d121415364394b495bb1c5a8cf969a226c85163552d6428129295a4224cc3a38a727e95a94af67a2c968c7ae8b155457a14b5908af286565554521c9b2bca5a4897d14b527aa59f826caa9fd14524ab5512f3e9368529295a7ea56485696264b3449a5e89a769b1265babc13345a4a7ea582aa4379264ae8e516aa204995a83dd1c93264814292f2b54a277474bc7b15e8494a4da4daa334979269da6caf152a582837abe4ba6c54a7296a956e4844b4b5af94597a8f494ad86b3)
(br 131
(k 7 12 0x1824296ad53245a90acf19ea3aa624c56d5358b3ca9aaca194924ea6a3b0d162ac5896acf30d032116a2a699ada9b0b1aa9aa30e8a5ad0e4225a9c9e457ad66a2ecd5276c99fa7c3253e50c2848f50d3626eb6ad2d59e24cb5cb482d5ca9a66a1d2586c729249a8eaa8811f56a428af9a94731d494d54a126b12aca5828b0a9a60a0b550aa438fa854d46689f25d4796a9592a9)
(br 135
(k 8 14 0x2becd4c44e4f245a943ca42c31491b490a2c81508a5968b6a6aafd4d264252d12696b0c22d094b6dabda6b534f92d5256153462ea6add5e8e25b65294469214da4eafd165ec92962ccb5429394248b28b636593728a9adac9a94b3953493893d4d66868a995a6b65116cb508c328b631174b15a589665ad6c594b566a8a9398753ab981484b1a4e61a635d2c669d169258ccb2c634c69a6a9b22ea76b0a5639662cd5a5a92758d6e5acf12613e8524eae116c329542d5)
(k 7 12 0x121152334a99cc1427d3b548d14d9452156e9989aa864e5ac93d4cb8aa6d14346095ab094f4ded6a6cd65a29e93d149bcd642c91573b95f4bd652be9ba5e49d5c60a133b688a124d162d5092af212ae9ba5f394fb54296a9d15a22b4b72be9e9b9554de424d4d32dcb3a1a9ad7c86aa663cbc4d8d3a5cde5a2bd2d32d3b18754cbd379c8cb4bca9ce64ecf))))
(br 151
(br 106
(k 8 13 0x2651924e4850d5b94a4fd0d4852648543730a2ace7e86d942a37159da290cec2a295909275e56724f556896d2735f16b278684ea94a0a6c60b0d674914562cfa2af3f54ef22bc9cd953b55ece284aca72af5949c90e49d5e1a5149ace52a55cab96b3f16b33044ade7e9ad14b6a329ace53f1322a55d4721d3628a8d10e9baf91d15f219a8b1305474de8610e556cea3c7453ed23268b1b1365255f21a8c0c818c346d4b56d264c446b0c9ca9527508a54c4c3296adc9eaf0f)
(br 103
(br 141
(k 7 12 0x5cd2d4ec14f650a752cb58e31cee505654b5670d25a9c88db688731ebe18f4ba8c0c969969dc8498a1a56c5be8cee51e064752751449d4f3121a50a634f638812b69324ea55acb751d674915f52eca65931a4cac538ee2385b98e7729ebe31c3be5c64a9ee6126a71de973f)
(k 8 13 0x61d754b49ea9b630f2b1d64969635452d52d145468a26569226c62caaba84cb526b2c3096d9559ada9727192524ce26ccb4ac26eeb5b1759aaab4b3c9354aec655d652ca9a99349a8cc454a825891a5447d06b4c55a58a1e3a09351e8646aa31d488a8cc495c3446a6b1d528715448d4d495c3446a6b1511a58a6b2157c0ca995e13557d9cee2bd0e4e49aa1b652ee546cf0319258a832d32c64ece9b96e7bb58b2a144e53fb2a849babccb958286a72d15e4d49ad4e5b6b24e43b2d3626aa9ce53f1632be729fd94b38f649cb74dcb6b64ad5340c5bcfe7713))
(br 142
(k 7 11 0x10f512be38cd42655a559fc439328d0935398e2668e2b4c12c50e9b1454b50e27c95346763069a2b4c14cc4c4c84d96fab13769236be31c9ea54d1a88c793c6c2b4a4a656e214cd2454a58967434c754c3656f3f89c1416a9b294998690d4ad2a264a54b4930c62dd27b3a9b49638792beb3962a6d24a4a65662670d12a4fcd496b1e26c3)
(k 8 13 0x4cb468aa7abc2a59ac90b36695eb129e1a3674353f17dd0b062a4b3136c7b6aa22756f49a282dd5259d253f9da94284ee4a8a2d256628aa7d9d21594a7d258ec32c60d14d596ab91b5449da4a968a5456d18f63618539769b30c9aac42761a9a95150d5ba4a96630f28ac5b3a5b5192ae65d44a88b6add51a2b46ce0af52aa4abd7c998a0aa533a2a72b786843d9cc714ad928a9ca4c295b265a84a2a72af9a91518f4526b39a9854a7c63a94b3aaeb10fa5295e20d764dab69dade7f13))))
(br 142
(br 137
(k 8 13 0x91264b3a6247ab4ac9224490d25532b50ee6892d4aac416b77a59835de9e9b88f4c4b3a6eaf2c496aec6aad6be9f0a324ca7a1c23d5a5da7d922428726a9327e57a7daa24d3529496a42b111ead2329aad59f3b13e82935415622d4b16789da6c21d269dcd5ab5308725c99c344b6cf35af8c7242a5a5aa9cd66e5452b2cf3531d0da7b0c869359d92d95aa6282a6d9c810fa4ad214d6ceaaa5496a7cc717b90a5b539b93b2a67d2670d2661834d30ccf96a776712a4f92d63d569e2cb7726e5da568da9b5f29eaaa36a6ceca6d4e7eb7)
(br 131
(k 8 14 0x12127ea527eab2869688d9d92d12db3a973b4dda24b53b4dd3e122af2b4b52b2b1908b5286ad638b12666acf096a3d435696226a87a38d14d676304a191ead2c526135a1a7e28e7703153216428110a38936955584dd1ca5cdca594b29cb14d8855592d2ad77430da6c93551ced3ec9060d0d3f9a85acd49adcd264d4a1ad6ab27e9ad1d5e143afaaca19625ab3c49e87531825ad1e9252c21d5e2c557032553520626e7e9aa7e76d50cf26e9edac67a6e9ed1e86a98b1aa727127436392d5153b54e6ac3)
(br 141
(k 8 14 0x4c6bf492c65454d9f8b1af8a4cdefa6f1321374325a8f4c55a58b24a2846d24954896a1fc9b96a94988ad2d4c7a78c7485319f8b34866e932425284da04a51a6389369321daa13721345921dca5b442d5a29fa429524e4866eb367cec24c875285294e58a1c2c53d1c686468a74da4d9221c4da4daa0c7a1ab44a91228ad122c9548932af24296ac44894958932b32924cad59f470b52968e51e669884c55a5887f52a2c122a52874757a565649c51d5e96cac50e6e2973b57e4ea3d256614a49cef4929250ecf2d24d8e4eca1cdc162974de874790b0c2364226caf2967a589675550d3b90d08d56c85020774d9ac52d0c969f43ea872b0d2578d6bc8b3d1e86aa83091b4f2d4fb211270d4a8909f49ea429b2be93a8ec359899294932ce82a7b6527b4910e59d214acb58eb7)
(k 8 14 0x14e4baea434b3b0a9aaf29a87306a3d3c63a8e53ecf5f14bac8cbbbaa65152d15a8731ebe335214b463d468f430d35392e59d79556c234e9a5468650ca5ddcb0a876751ebe2d4b1a7cec51d59699598c8ada8a6a4d519ba8d3a698757d7754e873f13e59cc74ac63cd68612e9f998979d95f0b15dd9e33c43aaea631d2b4d6bf434cc4d54e4d5434389b4bcee9e2ce86a62872ce98d3c28e5b431373326228d56589833ba384b9c44ba6ccf15a58a7cb48aacee8a51a4e7ec926658cab27e5659e763b92b4ed0e2a69da5d679f867aa65dd679da5c306862ab7759e7687a78c10fab54d45aa6aa18c1a89c4599825ab4c27e6612f7f50d4f9da6e8ed5))))
(br 154
(k 8 13 0x51ce451c55211378a939163458c94f4de42af294ac8a3a76af30e322b2c3908d12564f070b527d21a59212af2b5084ad0ea19394b0f09bad53e26e9f27225582c316260add5e10e5bd4d3f4dc9fa97192a6b995f2113f31498c11a42dd824eb245a9829919e21ef24c9e4bba4e5bce5421152d66e83abc26da2c12baa2a729d09f33ecebb95f5bcfe771313b579862849da6c9dabe2a2974514258b0e4213e5995352e42c34c61e1f56723c1e53e2dd2aa116723e7e9cc642558630c54ced3e4ec9da845d936af5bccc54cc62705)
(k 8 12 0x9f9471533b30e664fe7319050aaea6a3893564a2a9f4757846ad6a6aa733286a9cdd872126e2b3432a73761a662b216264a6e8f2198c3c63a7e9c90d4fc2967f3b30c508adcfd0daf90d31ed62aea6cfe76b79994b2cec72729ba1b5305dd5ea69d93b498a94e59e2ec54ced6f3f98c4c53cafa4ca495f6b2967258cb295fa4d14aad3e6e296a7a6e52666c728a9985ad45afd266eb3485864dc9bb0c5095e31e72242c3294af9b89ba42af2967f4514a255862a55f4f5b9394cd6d0cf2dd5e52d14528b757d3e8e4f42956f450b1325265bd745b8933244990ea52dd5230ca52dc4dd865bd7d4759d24325522cc5794aa95bcfc648b757887354c928650966b74d848a554f61c86771b))))))))))))),
    (k 7 12 0xf311f3195642de76b19c31957032fe47c57b8ea6519ca1de6baec3f94e49c7d0b0ee5d9cae31cd4446e3e47dc62d6e347d5e518ef35ca75d9d43b9054854e28ea714ee324dca29c9342da651984558bba991342daa1aebb1465dc2e8a47cbb24eaf71cf440c49c4d0b6b92d14e5fc0c719e6af93893abc937786a903b7cf46b94f3351c3488f819270b8794717f2735c47a9e3e9d)⟩

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H4 := by
  intro c hr hb h110 h127 h112 h125 hneg h
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x2010040c001000000000000000000000000, 0x10e7210002000000000000000000000000) := bundle0.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, true), (97, false), (132, false), (137, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x10040c000040000000000000000000000, 0x10010e7210001000000000000000000000000) := bundle0.2
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, false), (144, false), (132, false), (90, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x10000c000000000000000000000000000, 0xe7610000000000000000000000000000) := bundle1.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x100000050004002000401000000000000000000, 0x100a1119140151110000000000000000000) := bundle1.2
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, true), (90, false), (82, true), (97, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H4 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4.result
