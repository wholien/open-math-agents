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
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1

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
    ClosedState 0 238 (0x10040c003000000000000000000000000, 0xe7210000000000000000000000000000) ∧
    ClosedState 0 238 (0x100000440004000000000000000000000000000, 0xb1118000000000000000000000000000) ∧
    ClosedState 0 238 (0x440004100000000000000000000000000, 0x1000000b1118000000000000000000000000000) ∧
    ClosedState 0 238 (0x10000000440004000000000000000000000000000, 0x1000000b1118100000000000000000000000000) :=
  ⟨(br 79
(k 7 13 0xa2c9c94cccb30ea25b4594a9b210af93850b2465ca66696cd450a2296cac23d26a4875848cb21aa14464e0b58698f6926b5952666284892765b0b22651d57998509964d9674755d4f959134ae5e4d50d26a97c4d119bc0c508569ae2619450a0649c353653c4bcad062534b26f2b598a4a1a9aa849340d112132d47c3c81885a67274a4a2cb51d9a92d3a567252a150e5707)
(br 89
(k 7 13 0x15990a3b3526a9b24288a3a8d13b7493b536729493b9b896d7d5121a95ade5e4853d4bcb1a3c6c4790d2768f5a46aa8b592364d52b99a5b29af90d4d65e077bd96b6126c81ab484cf4accae6e08d6ac8496d4d2babc4ca292b26a909a6b24ee12485095153b9c84ace245a1b5f25a4e67735949454d6930f0ee5b89d9dc9cab52b9a8a398eabab45bcae871f)
(k 8 15 0x42c43ad44a4630846720c96a24915aa6c2d50e2d65e82a743e92d44512ab0892769226a9123e3ead15a44d0f47ca9a368f9dc50913270928d1225753d46b54568af5091a2846a6acd45795a750a123cf2b08ee51450c9d124dc16420ab36a3a21e0e4a6922dccb452223b92150b54afa765591f252a187a5a41c56c7e73351d6568b0ee4f556578a12a285dd4ea21c439dc53d1f0b0da51d37318ee9b5a831156579b48f95ed513685ad6ca544579568d06d575495a9569baa9b5156c709b559595251e23eb14bd134edbc4b51e4bef2aad8460cea44ebe44e76a69575308f5e4c916b5990a3f379ac0c57844ad44bd6e9d23eab638b510352d0e82a42ab12223c8946abc9a96a26c8982a84da06f21d3695a8488a444e66aa2a0a8d0d66a8ca82a251611a4493523522af0faa2a6a5a88d82a84ef0d))),
    (br 88
(br 76
(br 74
(k 6 12 0x2fcc32dc5390347d7e6896ea92068990324dd64d887ca586c11eea99aa24d1f94956d31863888b344c33a8691035f9a2619d49234448d7e6898669924511e639368b75487340c3d0e4819d582af)
(br 104
(k 8 14 0xf71344f579579d466af26d07d2346dbc864268819eeaf3a86991c7348c57bdcda2f639a4655dee6d0f7518da5b555669f48d0ce642e49a468069647195657934413e8ea13475248578f7519f47b9d47a40d7b53cf71ccbd8e6ab354db690af3a84b8ae4d0b226a8acc9f48d1d59a091a7d0f579f4751e8a592e81b8c7b9cc51c6f238e63be46ab354db5115e5396d23f45228eaa592e2bd7b53e060a13e91b4554ce628c71abe6e2bd1e790d22bf0243c55bbcf7276f33e92744d1aa9)
(br 154
(k 7 12 0x3dcef13ea31d6ab13e959deaf2dc1472353dde2b52b81b0c4ac6729e95dbd43779ee26d2b75b04bd8ad43d2ba7a46578a92bdc62ae4ae069d246af7784fc44af759eebf3227ba9e9188fa9c95922af15abda9e91afe061ef2b12e5fc0d164ec48c7d662bd5317e9d15e48e9ea08af92b8c3b8d22571f2ccfaab14e7593657ca53ed3)
(k 8 15 0x2d6859d73f13a48cac4467e39cf71274e53a94ade568b2563b8913e8ea44434cc39cd5d3a46bbc3ae7e3adde1233395a7c49a467588793d4adde4ba75862ccc31d58229d9a23ead1f48d2ae439de4b93e9d69c0c499ce4d94e494fa50860b549d2aca10b753cf74e57e3553650a2e562fc6097e6f2dd110de8896eef1825f92938d6f2b4f89328450a233f223532223dd2650cad665f52530c87a3ed30de49afcc181891a72bf26ca12665393395a7c888d3a991f28656b31394d8b329cb2156a72729b26848db473d54fa25e94a6ecd50bbf326d30229cd22dc2cb049b83d9495622675b8cb238afcda15ebf4e8579574715f6b2dc5b92b5585495e0410cf7c08d2c515e51cb773a3e48e06bf3e8af15e53dac6f256b7206bf30495a064ad9a60e051aa9))))
(br 84
(br 52
(br 82
(k 6 12 0x1ce9fa16378c23eccd410fb250ce145459c7032671f478e2cf09f459364ad5e26d7ec5125b1925be8f215e4fccc5f93e57d3d4195892a3c812169d4de42216458df4f0fb255066acb)
(k 8 16 0x156af3ac1c902378ab29d273f09b99a9ea094f2b15e4dc0c26d962bc9727c911dc4bafc5f8c237a6e661965fccc659be82304bb1224dafc2fd36cb9285fa1e9b688af1de75b14bf15ed121e4993ecb539b453d1619e5f8ef43d769b11e37abe66206bf2bccfa09132bc87976208e29b92a742fce633e7233e4665857b2c48d9e65a2e9e246bf24281b2cbb2264d95ecf998cb197471966f24d35a0867a6c659de81a1eaf19713689450ae6acdc95a6b2923d4e9515e3cca647ce23d9351bd2347892c9cf724681a570f07637bac95a6a91a4a37abc95c4d9612c395ac6f14e65a0495c8d8a1414962657c0c4ce8eb5cfd9e1164db8c4f916ab06f4d499c8d364d52357a3da27d))
(br 192
(br 146
(k 6 10 0x26691abc9318255cec555794e68eafa77212830310367894d3cbf26d9614f87aaf7140cabaadc73524e898672bcdad1)
(k 8 16 0x12b48c93a6f13153958c532da75cca37197e54e7b1f2470b1365fa570f2765793e67a4e9b865a072785d042771f44d237197e4da7a56cadaaf9914722b2e49de4c393a57ce60647ea652c5f9c74d08b550afa9de45f9c6536faaace64244d0f1370b13a3dd5628dc7a92a6afce52995ccc678cb40894a058a47d2119f234a8eb4e8cf15ecb2fd1aa092b24e95c2c95c3c40d9e65c7c67c8cde4dce3123033bd2b27b791c6aaa1f394a666207732070b11e6f094cd6c61ef2b2f923758f74d8711055ecb1c6a9a6ea290294b348fa46cf2aa2069ac53ed3c26e949852a1eecd252612051a38d372569aca44d99c94bdc91abcfa26ec12bcdaa71374da2610f130ce7bb351a1de8790e6699c24dc6af36877aac87a16e308a7319a899649d85aa296d53545bc8f7b4984fad1))
(br 206
(k 8 18 0x10f719d6a72bcab1ce53e8f6b1bc9badc22a04579ce8f947b58de21f794a66a5bafc42d0f739532ea99cfe3e51d132460640d5ecf0eb44c89a6e6a43d1f8188b3ac9b2be4227c9b95b2c57ad65ba6a4786f114e618556d1206c6a42b4a829c9194aeea6a4594e68a312d0c7d0b26f0f486aa514aac850b758238e67724c67b2d39898cf1ce51c6f8fafd220721491445939929446599e7957a349290e256cb3e82d204611e443d967d4d860c0d3b32dd60396599e7d57a74bd8bf399962bc1c55e48a2c57a3e81996679f69e2347d28eafa761c6fa3557db8ea5794a467ce6661366119e7d539691230b19713a08399f5a29519e65837afc55e3ecf08b95b2e9e47d995d4bab324ed798fa276d2165e51f42ea694d1539999455b4a2a6b132530ba08c6dc4bcaeb411de55e069fda49fce64aa5)
(k 8 18 0x4a553634999a2a9a9646529a7df4d49212de6ae2519a7919a5dd525199333715e4fa4ecd492a6a206959a319496eb4124687a3e0e4292287a40881254da0b4450f4e258c8b304b22174129cb5aff330b24a8dad1cc91547ca7c2f121d695274a5948c4d3d332570b29e53a6723466ea1f4710cf9194129e6a72aa61b49568dcc91a2633e1e6f206a9c2ef22537114a5923291bed14a29c638d2f494ee2759e72b22484d11b49dbab1a1f4a74cc8aa2741347321a26d1a2951dea9a6a2ace3689f4a7a829dc4d54a2aaa2977d2fb450c23ed56665f54531355a7a4b39))))
(br 156
(br 146
(k 5 8 0x7338c4f966ab13eaa9ee3ce4e81c84156efa3899a2691b3cbf3bea771)
(br 83
(k 7 11 0xa32be470321e91cac87cfcbc8fa1147d95a065ae7e4bd1948d15b89645590e5993e38cab77a06185554f67e6d11e2ae562bcd3818ab4de7e9516157c4eec2134a1afd0d3f27e69d2efa3dc678e7999337bae48f1eeab15e488ea50b8e9a1a65791475873a2d4632da661aac8455622e5)
(br 97
(k 7 12 0x27eb309dbc8faef077a7667030a1779664ce06145ab95eef12691c0cb322dc47195638cab9e88893a55bbcb3cc9032cee26d103a291e4fd5616e93bbc24d0e9392f034ea5452d434fefa1de451f6aa13a55ccd6f38e9b212462748d31253f02b0986aa49c93c4c71c469a48e8ae5)
(k 8 15 0x4f45e6faaa873bbd3f22b2b40cb3991de73a7e4ae1f711de818ef40ef22bceb22937354b25a52b13b0334a54454e3be8e3a6aab2114749d3739d7e67b944550fb88d31aa47bad2a2bcb79c74d55642728bf4f487dc43ae223acb233cd2950e3a6aab213951625443d2a62493e06434d243553ed3c0fa9f959de13abf33e061de59e64da1ee9f2a6b30bb2bd9f03142ab95722bbee22cea1a96a98f7af95f52c73a0753bcdf43089d22891294cd2c8bf33cd22e7a57157233cad9de4f966f7b8861c69775fd73bed34918f72bee74996e1871a2bc73986fb55908aa8aba68af798ab4dd2775c8457a76ef18a2ac77d4d7e2bd9f034a93d27a15f2344e9abf34c33e4689dc551555cb33))))
(br 148
(br 114
(k 6 9 0x3acb0aa34f2c236b23a8b0ca70c34995e16e24ce6a7b0ca78f861a4c61abe474527634e9e24caf4ed4e53c3bb0c9da9e3e17e679a74f30e473d)
(br 154
(k 7 12 0x43ce342ceb1de17283598cd32c77b4cbf4f8cb13ed315e9350c95bac3acc260aa2bf458cd2fccf19e611666599e7919f513ed3c32c7b34d6660c7b1975709b3cb4d3f2523e7392b48c95d3dde13a6092f0f4ad6629eef39d0b3ad2ac3276a390f4a94b127234ed661ee52dde4aa1d0b1eeb395865aa259284c13ac3cb4d3ea7)
(br 149
(k 8 13 0x5054e999876d14f3d0a730ed37d11942dce5f94b2ee3e25d152ee1e246af55d1f2ae4e965de4548b19a8a9f5411833310e85a9d3e23e65da465a3ece9427930567710f21768a92479368c3124792c899e3ca9abe87275de14b332bea74f96b5047bccd679916e116b088bb8df545a790ba091550473d1477db66613f0b21cb353a044594e16e34a2d06628ef998d325cbb1de9d61899aec975297d514dcb0ca2ccc59a9dd6604388d332caa36da49d0bb45924a0b055e95)
(k 8 12 0xbf9776d49461af292df493cf443eae57a3e2851f2cdc44794e3b9c65fa7a18699db479a1f455f53d36e64698ea28cd3798d314669bcd06504a74cd254f8d3879253dc92a7d76811d6698af799334f8d3879335da544cef6a793b24f7b3de8e56d3b52e1e5c4699bc7d26f412daa8ccc699d6a70af28c97719a7254fcfc4f84ad2d5b4ee1e4cd765053324771222919b49987b92a044598699a56a624ca1444a0a6624ca147d1136e64739428fdc4a094e69a047593a69a567eb3))))
(br 140
(br 104
(k 7 13 0x4843a92a7bda55112a3bcf7b4aa255136819035f96e779ee612264d9b44f9ee970da24c9b27cfa4ab4c38e3e2e53723dde32c3c8fa46a4deecd1ee2b5021e67b8e3afa671f445034ecfa6e511368308aa4d6e51146a8c1a4f74d93e4aa423dc950f46d106d20827d1d6a20ce419344193e7d083719b4479d4f2af)
(br 74
(k 8 14 0x9148481d445452181d84a88b33bef33d0c260aa216461a46fab0d142ece66a8554e8c51ef3344c53bad0212e4eccd4130ce22b43d156354887d123411e65b6561f57623d233313a388fac32564895aa71c86988f609d647d3b030eb48a576f121799459589d3acf748c54a087d2566199986bb1488b0cb459863043d24465a776e57048cdcae3ac972ece62ed1e6a8c34eccc4e9226d0cb398612451e6a8450e53a832cee45b54d60ad2488c10458eb99b69334ed4dbeac291148eb30cd29856908bcca9abea44b311266618a7368aa22ca72744594e6db48bb25c4b977030a73391eef3089729a9d14e45954b69b6421bd3329c8b116cf34c81b141a9233ab0d2269)
(br 64
(k 7 13 0x48c91996cf39c65adcaf8cba9923ba87327e2a9e90370575a286a996698eb26d8399484658616adc6da2064b8ef5dee44f9de4da8ccc7794d95a66354eb378fa5d54d9088fa8cd53148faaed3206cbb8d3c659224ac871ce9126d8222b211ee872cc81ad6a7d35a6166f351c629832b4b91f32d03122a3bbd3f1a665cad46a72c2ba8efa6903176ef30873acc45c0cd33152222a7bdd54d6b58341)
(br 54
(k 7 11 0x184ad1c44e922538e44994e38d225909fb888b3bf325c48b53c90a9efa27c53bbe8a9e9347786718aa32b5221f4e21f4a714eb30b3378fa53bbc725b475a1c39b34399c64ea44b3b9169b693fbaa7a0b248a7cefccc4448d7e1ecbb778bf40cef197214588fafc90b2d3e69)
(k 8 13 0x7711ab327c47dde2348aa7606610afe66fa1a67d1d6da274d23bc8b26653a7c9a7911f40efa9eda4479579997b3de825397b48cf7091719aa4ecad161e64cec7534fc719aa4ecad6626e73126e30e665a468f246246c34cdde22d9e9d8187d2447594a2747d48ccc9592375a9d3e2cc9f08b127033084d3c87b28d22e31ce7794fb4899a9e26b34973c8b79c70348a3c27eae2d2a52463e19e4fa445f99e611e60665a74d5b896439a462fcaf658a1a7e39ea77d5d46e466936fb513323def2aba965c57934db6661dc47ce749ce665a468b2f691bbc53772ceacd865858d24775312c68ef27c9a3bc9f34d369e1bca524c5fc8c719dca39e6489aa5ed233ddc648cf747956ef11a3c8b215f2329493488a534a2c79a56b30f23488f53d3348a7d4f21)))))
(br 92
(br 180
(k 8 15 0xb72bcbf6445f95e9ddec939cc24c9a569435d45757cd5286ba8aeaf9aa4d049c7deead4084723e2bd3b7799e9f11f7199e939ccaba3e5785da8e76f73e881a777b1cc9dbdd1ad122a8fb2247d3bbd84d4f2cd4f9ee2047ba35a24bd0f49ca5c7ef26449d94b8fdec628c5334f2528fa73b5a9c68a0647dca397224eef623e49a768b2cce540ce6c310b95a4e8f90320657cac57e34654699593e56dd4a38e7a998d656d7559095542d0f13e34d662be071fb88ad11f1359a56a048199a28da6579f4155a65159a8d688618f24094a4ec7dcb4f0bb459664f9434fc9faaf53b89819a99d604973063da8c2aaed022b42a8f73ca35a325)
(br 188
(k 7 12 0xbf4f5532da9ec0c9193d8f8b3a98a3a46790e24e9844cc833c8574cc8330966077109a2df1f56855334008aa66e044998434d46579e4fa444cd0a395b1f699e51ad12a6a1a9651e4a1a253b2b47216cad7d252977db08abd0c91d2c2fcad9998668d4edb2124e7387348d76184791a2a7b348d2761e5ec40d0687d3e8e345251d6a74f88b3449f56cd46191f698f230cd3528bf53c2fe3ec318669ccd3ae5)
(br 204
(k 8 13 0x644c598a57abf7b1c6759ca9f2bef724e81c8c8f8ef1aaaf2dcbf2390b47ce647e4647d912068fdec4ad1659a06729cc81c8d4f6b206909cac8881e8cafaa79524e9791ef621e8b39472a07a3116599cb6b3985be8c8fdae46c3145268b7c7d11568a189acd0f2ad40855a569f1022a8041e94d2c8d32112740d46479e4fa0e6d31540ca42cd46b447789d2467ba34521cc9fca89d1664fa069119e699e4fa27c3e91ab340c8a2bf474fca3a7ea9df48f8bb579de54d5f48d3e59d54af8ad296a76d23e2edde1f53e47d674d90851865211a6791aa9107d6a8f5021a6a5122619a69d728ad0329088f2a8af34cf27d235a333)
(br 220
(k 8 16 0x5bc81d153f2d6a7a4a5720692a0c4e84ebbc4ec0cc2334f244c81c8d23330ef274c23bc5159b2b09fa39a551647033c91422ed644c4aea71f2072399881c8d1fa78a2a7f6b0ef3b9034d8b34fd03718f795ccf8243ccf2dcb0a7a49e9b4f05720e7e93a9f5a4fe4a8113330ea650d4f55c5797f539296b5f4b895b25b0899ad6a7d1c5f6e2c0d4c5095f23aa96755c58da738d6f54f0255553c68a5beccc47d161cd2353dacd291f4ad2316fa3a57871a6691de7fc09736071b4f166c3a6c84c089a3c8610ae419e55a093308f36d093309bd3c8af90d542ae939870290d34fa0d32ba667946b4429d6b2b945d096b3450630c69ccd4a23ec30bbaaccd3ae5)
(k 8 13 0x5ec7348c91a9c42e568789ec0e474f24622e56598a9a2e076b49440cc229eb59359d3c9145d606598b3163c594bba90657a2ed63ad752bcc320659dad4e1de8b19e572e224415b18bf95dd459a0c8f99e9eabe9e53d5b58d7158439d22b327e4b351452688199c669a76f5683d10e47a76558f7499842eaafc7d114ec835192b579e4fa1455554d8fa7a7b99a7946b446988f9842d1a64d488459a54a0e6246471f1874f23e34e9eb5a2d3ae5)))))
(br 60
(br 180
(k 8 18 0xeb19624e7332d4f6b22661d6b66b44759112237dd69a272d3cb79272527e344a753e8e9d853926cd2be5e15153d5f0342c97c3c579871f12e24d5e45987130a71269f668c34b90357c949a26c8b25c40c9733abcd25d4831a2af1065191f6995f2f24a8fa273b23e898d192d7f3a25e8fd2ca1a8ea7aab0f2063993ea7d5e22e315eb58cb61a9e2be4a126d112675d3d25408e73dc3eb3c68abce7532261cb4f30e3e1265b9f4136e25918634cd447ebe2bea6d1226e5398a7a2c24d36529d6a723e65b45034519a57911166729cccb61888b34af5390315ed128e5bc84e5a78b889f9ab34a316e97126af92a3c33cfa49c9729eef12e39b958632e4a9d)
(k 8 12 0x32c531ca772b457b446995e28c88a3ed3a5862a8cd30a741a1eaf8192547cb8b33032cc8fb4447d43356691f43c8790fbde9c8fd3c9f3dd2ee319a719992c8b3a9859c3c61a06ad24a53a7e6a2b49f9091f3dc2be474515f3754da2304c334dca7309f818f727dde3bc30f33032c8a325c87abda22cc9f3448795ac31872513ea79a8b694ea3304971e6af908c318675ab48d72a3c929254cda6243336784bacd031268fb95869d))
(k 8 14 0x11f49c3ba3e5f9cc90a06cb19656d7671927b68cfba89eafc71a7aaf206cf89865c9e163be2b411ca818ab38ef64ac85c848fa1ee521e43d7e8b40ce640d96c312a4793e49d0b43d3613f6322e26618f74b8c32ec7f22dca0e6951f5a623c551b4819357b9d4478f7369f55ed110f30ca56988b75875a0475608e323d5ea70ef40e2a8792b40e3e1aabe9533562b2b3bd03d683a8faaf6889f634759c639d5f4eec3750afa390b47ed75590840d5e61c7d0f72d3c2b4de4989d5284f9bc4fa4ca5b88bb4085dc0cef1965fa7e6a26a752b5a325))))))))
(br 84
(br 148
(br 146
(k 8 16 0x34a6d98f4f87d8c27d536d9df3326a779b757266508ebab90f57a3f3f296ab871ae64dd2d3f0fa26663ae4cd2c89f42c7b8112f1dee64cdc65f937790abd8e1e3be661b69f9fdc74a5bd3f15b99e045f937792669fb0371ce856d2c97aee4fcfc3bc57b3f02d2ccefb4926626e1ec895310a2bc6238b8c3daae539dcbf26ef24cc6dc3ee223e65d2d6f23e87d5f3a43c3be7665d2d57ca86d9df3358d4bbed6471aaea5a16979670cf719b73f0bdacecb55caf6dd3e1f6925e33e1741)
(br 154
(k 7 13 0x3acdb16e52bdc6598e93274659b6cf1d66d9ee6049f92326d5f7111fabd65c632d3a15e5cbcd470e240a7d9e7d1962bcf76697e3cd4727d9e8b1b6678b736ccf3e875aee85adcbf0f38fa4617e8d5de1e85b3d176b06697e8719a65a4dce256cd1725d2056e6d8cd3046598e812853e1748d15e3111a612059ea70ab3d8d28593e31c2963ebf3047a294cd2c8bf3355a99)
(br 158
(k 8 14 0x15edb32c77861729b632c56b8d895e6db090af6dad62576d84a2c3ae4e36cc785d0438d0b2ad8e29495aad7e0f58a9913f4adaa678816da9c6d93e66473558e513e729cef214e9f2add62db0922ca75c8e7212ab36ccf57871c254119e65a2c6297e99528c465a8233c85dad41458cb1976d84840b1cbf4c8cf1ce678c448d9e8153a1475a161b74b071ac6ab2de576d8490ba087199ee531cef24e91a16dba78b3c3c77a7cad18e6098b2b4c8e536d2b53e041a52abc8b25684fa12dba78db4590ba093f36d4ea1)
(br 190
(k 8 14 0x3bd2b4ecc8b133f50cb79331ce8fdbe9e36c6dc2e8639c6588173b6c8fbbcc7a58999435fe9ee714f73abca7c7e7f71142328da4a9de22c99b388fafccf31e7e0cb84a67631cf5f2fe97d3ee239cc7216799c73f1965095edb568bf14ac7142cd11f36cc75299acb2cd148798e47caf9f9de42db62dc9d95f3f3bc85b6c85dad1610fa7caccb1b667abc6db0eb5cec9590e6695f1f5392b2d73b14fc695aaf14f71c7d336918e779b636d163ad3b2bcbda7ea1b3adb276ef998e723f7723e9f4c85b99f3f31cdb53d642f75b64d7f9989de1d335386796e4c917774bed65fca3a785199f4f8f96b0c59fd3c7593652cce1749)
(br 162
(br 192
(k 7 12 0xef524778bb6da564acbb43d712b7322beef5270e8b1e647ee256a74328cf4a8621946d209420de5b246871323794433cb6228c4711e8a7c8ca7c7ee243c411c4a156abc264da4a8ca14f0f42d1fb88f336d5ac128238ccfa791f43d4ee5)
(br 180
(k 5 8 0x10f19e4c895c2e8242d4ee724e87abc87a4e85b2c79996718e34c94f1f)
(k 8 15 0x1672ceef5245d98e3bcc736cce3bf3e1debb43ed65915e59d8e43e923d18e2dc61286922bcc1285b6ad21e8f91f14ebf15ecf1885696657b3ce229d82e50ef95853ad72b4be2a52d332ff4f256a725e6adae1e1266d957435cd4919a4db2e1636cc733cef918e333c95b2c3cccbabd3c778f35c95ea78fdc4ad8f31ca6130456a86a6396f614f9328231ccba794ee32c632e9e53c3c32e1e8fa2c4598b22ca72e74f878651b49529442e9f952f3bd23fb50af54679aa6594a22ca285116b5a8236d4ea1b88879336b1e6878b785d3cb593f30a9ca1a4e240f7895dcd5878f349c4fc3d2399877a4c5f98e47d9654ca30287a56b8c779b6bb246cf84863a4c2e651afcc71e95ae34c90928691e1c91dacb5a675f0d539e56354e79fd6c719e636ef2439676753a836d)))
(k 8 17 0x2b4458e732c99d5d3655d532df4f57dc42e8da2d69b2bee23acb92c89b2bcb956da443d0bb88b2568af188c74fd0b59057b6ea67784aeaf335aca5a8ea712b43eae97ad74fb8843ed68b256a70855f98e99b488b29c5d15e75a34951766598e6918e85ace346d832e929da7e69c492319ef33aea649c71cfeee43daa136ef15ecf0b727ddf2b1df270af36de64fdee0def73bca3060d5d677b9df474fe5719149acabe4ed49c9afe5dcd5b5c3c55db677c8e6651d43524529362bd8d24781669aa3dc936098b33091afcb731dc631d260f58b6b4c8a1cacc74fc95a3e87d257926e93a7f6b2ee73867abc9b6a93f204c12853f335385ed676d8e31df3395d1c71a4eb1a6e39cc0b1b575fd6b99d4c27cab2ddc62bca16d9d73f13e739aa55d0e12326bfbdd8d15f274fc7ba7e9392b1d78db1c26836d))))))
(br 158
(br 80
(k 6 9 0x3548ad0473a2c6a8af34a833329c9f9276d93e5047590e815b9272569fc7d570913f99a1239cb75393a0a74ce56267719fb551a4fcc742ae4579895e5aa6d956d1)
(br 66
(k 7 10 0x13253b1c1c491558995296ebf2a681b2c354cf0f76a99e6f998cf19e71205162569fb5481a7ecf27e6393f67a044fd9e9153ae45594a5b8ef54d3f679534ad97090b9b8a821737107b5cd64ba23c87ae4c738cd238ca238d0f22d1a22644d9eaf04b7baecb331c57936cb6a909226aba768702ec7ee255d3bacae47792f71abd6ed1)
(br 192
(k 8 14 0x1534cd4f29c812642cf47b5a77a12f39529e53dc4a59d699a7655e274106f2474f22c77a573329dd650493a654f29d0e2acd54d8b8a833329c9957b0431c9d93bc7dbdde5edcab3a562dac4a9b1f4aea7091de42d9e16e48d9e8ba7833cae41a06125c4206cf39cae4198a811a54e1de95d35a12728cdc666b90b96791f5590f6a95749c2fcaf34a8399465224c840d0f133423df1641a66b93328ca442acd309468d5126ab08b34a1ecf4a8c595e999a4db2dd5a2dc77aacdad1)
(br 24
(k 8 14 0x1a5969dc24eb244b58c733a06af176a6aaabc88d398c7515d618b0f38c99a1253a7c8494e8d5c846933034bc97c552b43d2757b9c29cd14886f22ca73455e344565a33310f5990b71a9c3d9031ec713293a62a2d720ca38d1b4d0932348b34de612cf03791653abd822bcaca45a22044e6e254d3fac94fb4994688714793e2bd225d0d164595ac8a722ee2b4a3572d5116759332655e266eb0de45932af17e918c86798a2e91b335c88f22c9f2b28ca449905d578aca325d48a545ca35a223ee322c728e5b6d3422e4e8fd5438c8b34de612ab19649d8e23e69bc8678de30ccd0922d72a5)
(k 8 15 0x36ccb18a5f9765bd452acd537855afcc333038902c7378e71ee4eaaca530d0427d8a65933505762ad7e8b0e2a7a82628c52751f5fa645d8c240922a704cb1c2be67456d90b1bc8b26475ccd5626457ccd4f29daac132a15e659cf95cc89319f6b36f12394a9b1d89a6857996db15a47d8acf1c647d16abb685594a6119e6598a36d8e71306f30914505d57b8c8f12a46b1d9e2ec21d5e5d235aa116cf42c5793e5f9332bd9e5d0fe859c65d9b44890e84a3556d10cf1032059f4f45857b3c57aacad1aa55a35a22ecbf057a2e069f9a2cf1ce7baae6638c8ca3ee721640b3d4eb9)))))
(br 78
(br 96
(k 7 11 0x267232664594f211755054599c644f9565bc942ac9f5f96e4cdd7131b6778a6ceccb285d617f55514d51764faacd30912650a3e44c95bae7636cab81a1c5c5595bae421e7790e43d266921e77a05b6425254cd564edaa9b)
(br 140
(k 8 14 0xdf33a9933a7a8640e7e2066926429d5e65a07719c88123e99b4893a2c60daf6c521cea873317e9929eb37d266b5a9e5c481266d233c4ca34998c5264a7cda7c4fce599ad63ce9f7727ed5ac93f4ac67c0e83751c6779d633ca5213d1289324090920499d08e36d467de467dd6834513220499d484fc254f504a7b88ab176cf25612c655d93f710cb33976388a740ea43defab8af33918e59348c72ae81a3ebf11653b2d0a3ac53abca7ae4634d)
(br 92
(k 7 13 0x12362a7c3d9263787d194790de3911669228a70b6858f72505942a2d1a12637ccc468ca37c9449c2481a2ca247c43c0c3d90997a4cc21bc81a2c24d163e8de6938b3c15d27848e39288d184579459e1171f5fadc4591f2fcc5998659286f22c7198a5fccca49ee2798a6397f2518839212998b41c994c210fb887bac9f428c253318e5fc94e2a5)
(br 144
(k 8 13 0x16e5fccc5ba2cc18c73dc944adaa4fa9c818a775a1c1cc878f95732e4a17636d6b57d5395df69233b816c4e8944639233990e811b1349039523eab91f65dc6aa156830ee5f9c6bb27e9b090b733ee21eeb22ac63b6ccf348a7424691b5aa4cc41c95094684f96e37ccc5b99e37c9492a9a2ec8327eab09288693545d99663a35420de84b3c37b5442596679a4e2af0c72fdb6127aac253329daa1a481425335592342c57bccbb67a6c84a66a78af1170332842d3e9cd3c63a6f063cc770ef4fd3c9b3d9532067996539ab86f4248b4ce56a5)
(k 8 13 0xab9971343c6399f231df1f0cf8fe2454e26918ef8fde415e65c8ca99de9fc7ee232c719df1fa2897c3c6a94a5593367c7e937d2469385120596144615f92b53c9b12b5d936f711fa4a7ee3246eb6a90b21ea39df13142a39ef230bf26d9657c9db62bc85c7ca0c4ca998e6dc8d9e132a08efb8c4c7ba6f23256419764fc7c7b9df2755d5433d5315e50b6c6d957a9942c791871b1cbf33e261c6c732c2cdc6b9a9ecf29263afe3e1974f196b3afc65a6e4f4d0e331d536d953678bb27d56625799c8a117ee89449914a81a48ab1b6559a48d0b72291a5298433ca52de1e9c9062fd3e510d2529c454d965da06e325)))))
(br 98
(br 140
(k 7 10 0x2e2b48c431eb25bcc7b89a45c44cda46253d79123592feb5a5f7134e54afa5e266d21f682c095f4bc97a776913ebb9b60a29f2467f5918e9592b9fd04d375133a3a862076315fa1cce9e47e7e50c81d1d3f20697d3c40cc3799c88f9a4810d227d021a48145d3c34902a725e54e069da3e99b48264a29f2eca1937a794e4ca46b37d04fdc481a794ea083ea0c9f2453253d4128253b1c33e9e53c0cd34d)
(br 132
(k 8 15 0x654a312633936b7a3c24e694f9264cb1c77a4e1369f2ed8f5325ea0a925c549be97129291b6941264311264c90e69526aad515528f810ba3e92a31526e25247227d2b14327a088b11e4ad6d4a8fa24e8b32aec85a268fa4e19ad64da0c7ba166724e9b8ce4da7cd223e831df2b23e9f4caac34a82a498127e692e3395264a47d3921749bea94a393f5261e2827d12611465289a48f99624ccb2891f32cd2a09c53e1a54929223cd2651f522cf)
(br 96
(k 7 16 0x5f440932c4d554129e0e22faad3353d1624c9f53a824c82fe8e670674dcac4dc3c958875fa7c8a27c9321c9994e9b36853a3c6d8bf4cd4155a2c1be6653a7c40d3b4da2699329a440893204992e92a27c81504ca504d50e2534d2409144f902650e295d48b5a9e92ae492a82afb489f29e93266f2310d2a78699993753a824a8559266936a8424d3242e56205412664e1336b1273353e3e18e9bb6e4b81)
(k 8 11 0x2bc579770f21691b3c40d3f3292748c9fdccee49d234d8e727d6b95a9c529494fee61171f44d237193f4d8a3d5485dc42ae3f4d4e413f4d8fa1e85d2657330936794a33c4f9f4a53b9530d33f15652d25c633cab29537251de5791f23e877393e2bcb36a8651f4819ee85c9422e072712222d3ea3c7d236789ca56b32aecf256c752d3ccaa4abc939aa84963e5ae162ace335492ce6677116b1ab4f29e9aaa8a7496d281c0899a4a5114a91266928a514e67d35551065d93f25d496d1f46d2952281a48bb19c538e29f1026d2554321))))
(br 138
(br 96
(k 7 12 0x6a54120499077abccb2ed36692262655e310ab348bba0a84a0ae25045793771ea862132af18e5da6cd26505a328db40ab44599a0de4dcbb459955e5c845abcb93483bccb34a2c6150a342ecf7284b724c79a655e4393695)
(br 92
(k 7 12 0x26cbb8793981a16cf0a251cd52acd2d1085b3cd219f695250210acf1bc679f6b34f0d5246b220685b3d0211ad520685b3cd2a715e16ead1422dd168d28949408a9a8ecf348a98ab9f8592b47d234d25b555a48caa350acf3544f9565bafeb333)
(br 104
(k 7 10 0xa9abc23d5e872649b9de9315e5d97e9f2164383e90ee38983bb8d5eb707d21e2625f0f2ec2ee269f578bb10a2e8fa9f18f0f4d8af15e6948b3c4590e292a7ea444d0a36dc55e1749d9b4428db714d8d4a92bb48b545792227edb8985d1a49981857aec9120c9f7794758d3f22e16ab)
(k 8 15 0xcf32cd51162dd3f22d9a19c5fa2d224d871926cd32cbf136cf116d557ccc719265b9aa1228b67d3c23cc70a15793648b56e235491ac8cb31c4d922cf348c740a9c4caf251c36d3d95636e25048b2642f8cb7b8f245bac3ba76759f44593e499715644fdd545468ad4cb34126f319c9f2e9715a431ccb590ada08c7356b3751ab955151a17532af0359748d29d7e2046f22ca76788d5da446214448a042bd8e99091408b4afc3f94ec74c9f4488c740932adce87d29c8b29e2e29f2b68253b1c5791633cc7a094ebb09f4d8a722d5ecb3488b2dca78934c94ec70de2acba44d6ebf11653b2d0b19))))
(br 48
(br 198
(k 8 15 0x1c491264395195a502395224ce045f98226d761dca7208bf242bb30448df4811a833a7ecf2ad72690e23594e2045c9a51e1cccd3ad164c8c47395625c875ba841bd9e39d265b81e88acf2dc33edaa0c6433c8b6940932ad15631d26a08b7072313c8a2126db126cf2ac5d98263c6429d41238cfa7da5022fcc14c9946385dcdcc74996e1cc5da3c67b1d0e2eccf42d5642d32953129caf2a0843b44c1b4867a1260d0569ba963424c112481041c24e6758c4688ab209a471892a1a6893d048118e5d99e425c7895a539aaa345daeabe8e524465aee9a16ee31b695aee72a09794e484e045f98e699094d4e54f22c2eed29cc94a3a129c8975fccd72a5)
(br 188
(br 76
(k 4 6 0x14e8fb1cbf2dc2c87ac1)
(br 160
(k 5 7 0x2ad13494658cf29c65aee8a10e4db94adbaa9b19)
(br 52
(k 8 14 0x56b3ca721e719ee8f94ebf15a87b1c53b046a86dc249b44d263ac5fc4d1a4248b5585fccd0922d4a31d1f156f724cbea1ecf12646a9f4e3b23e7ba1e2eca6bdd1f6388faac8d2957e4cd753134d2deb1df59e24c8d53dcc5f9569990922d335da3e2e4a52548d2b59e539bc2fe1e799762ecda2acdb33cfa5295a38c528f4d2b3b712b7061e65ddc49e24c8d21ccf53c2c11aab2957e2e41aa947d234ad6798325)
(k 8 13 0x4d4a6afb3914a6a8f446b94ad08d50925a4892a34a53573a294a1272b6e741389093226b70de49883559c4ca21d2a3695342c6f494a10b98fa4b490b72acfa668c4ba344c128aa49434d243354951a19681c8ca2c7c5f73b19485255294511aa12db9d6adc4baa8a9a8bb32cb9c4ba22fcb93cc84a6645aec46a0c4248ba288d22f4b0f496e2464819437d26645933499c67bd344999f259c843a546d1e919334b926d5a51))))
(k 8 15 0x6ad2d435043554149a3e5dcd55059650db447ece32eda1bd0b23e7399631b8d1439cd5b88e55b571189425ec7396f5d91f41a1f712f6e5c0d348f8f239cca52d453694a14b9d285222049956df451446e8c1224cd50a8a2a34d550987ce94d2f7458499d0254e52c67a174517355b5932a0e2421268cbe1e19e55db448df485ad653a66b903eae4cd5b97d2e4916797155b463e244bbdb45d97e19e6da055b7d1225f47240d5643492e25c57221204933810b99994e84dc69a1ab33264a724f09be8b594f21aace4b9b26b5903a09aa15b41ba8379468b0dee5a296d4ed45be872dd57d1ab81282b8afac0dcc507026f0a94130e728e52b6eb452ee40e82979ab6d0ef5aca7b8d344bd5b7d189413034515fbba5e2b6826adb4b1df73b19)))
(k 8 14 0xcd494929bcb911f43d25a488d14a652573a32c32b3cd542c243788d126cf336662354e1c640de6673de4a2ae65c8d131ce529565359f1f1536794a6dc941c71fa48bf778bf6d97739c8d7295ba10af679962548d5f89315a8d639a612310da4d4fa21caf3dd3232caf08a792549a91fa2a34d523e99ce8e332c2fa4c89926f30ad43d5edb147679c62fd2799a168faac8991f5c9a90f55ed53488d1264cbcc8f9ca77adc89a46db25e77a4e2be468faac62212578bb3cc7a516e23ccb7569cb1f07b21a4b4448d5e174339ca8d898ab938d55c97112a469a642a11266d8ca2acda194329a4790d26d2283112e4aa84ba156d1504a08a11a69a1a68b3333a2b4d3091565bc951a0da469a44b91aced65416a90f3cd32c1)))))))
(br 76
(br 104
(br 168
(k 7 13 0x938fa2a4fe16c754c81d142b58e22d3b57b8c8588f515ee7784558f4f95b63554a592f4771adc3f9262ccb7719190d653c8ca9c951e2dd02db0c11665b97ea39b981246cd40e8a2fea6f31e61f5de498f33bd4e15f1f71869c7cef55477d1e2a19ab70ad81b1e16ab23e6394648d0f579234d82fcda32a8c91abd22d5)
(br 158
(k 8 13 0x36c3ccab53bbc2ad4f03166f7332a98bfa29b621e9da9c5154e7314e8f61895a7e8511ea2b0d135b91f2dd56d311a47da64eca17ba5c8a90f53a16ac877a9ce3b7850cad265bc7bd645a656935b9aa2264dc0d56c709f9eef31c65b9565d5c87f24ca7618792d2851b50e4eca14d85f9868535522a31de818ef36cd53a8758f88ca5ea2b0cd52ac42addc6246e336d030ea48bbd26354db53859b6c6daddeeaf)
(br 58
(k 7 11 0x8f9038ab0cc6a2a911375b8db30d5a1e6bf2dd56cd12238d9a7ba5c0e667558218eee322b03618e3899691e536c723e89915558939355a62687c54a76d8ab36e061571154c8795543c92489dc13eab8f8d587da5c61825bb6ca9acdeeaf)
(k 8 15 0x49c30d7263956671646dd1c8311f719ee85a7c911e663dde38ef6819234443c9231fbe89f2469b59302aca9b4117249d5624d8e9284fa9f1f3defb691de8182ec0d4e245133bd26858a727e45b1c972569dabdc61eead1ee328e647abcc10937ba4eb32fdb63bcdb42c6d8b985bdc0ba8992c8395842cad3e5691f42eaae35b89109355db745303412174913b5192e43d5f696a869c4c6397f031224193eef42d57151352dcdb3561e1b7354bc36d0b3f90b35d8d7f4f85b9b6559b45799495568e32167196e6d9ab0f21620d566d9ab471031ef27519a61f48d4b85b9565d2359af30db5ecf7cc8f2ad1c84fa9f1f42c3cd72639aaf728e569452dcd5878b910a9b21de6a71e656a4c9b79))))
(br 154
(br 92
(k 8 15 0xb30b33da5e2ce169310b29f256b88b3bda64946327cef5fa74e312f18d7e4bdde305664fa9c38c7f8a90324e6bad2212b456c4493af29484fc7d3bb49c53a4f52b27a959a43fa3429e7a5d11f2c86b8588720c77539958212689bbc95c0c40d16778eb0158e650c745ab45d3089d9269d0599de4f9953b1f10f22f32a683192f03accf4beaea47e92acc5522c33020b2468c53a1fc2d86288a749251d3d42c8d2525d0594e94e656090b4f5290fabca528a8c481b48d33ac30d0b95a2c1945d61a5eef30adc6086530846cf6aa4889f56aac1645d18e6530895916ef2cc3eb02248c30328a47d2748d25c08c73bcb3b48853aa5)
(br 96
(k 8 13 0x1035cd430b4543991e9311581a22599469d151a295123e53de66e28c56522b329d3a143515656b09357943791664fa9e52f310f10349c7c95c2c4fa57156391f45463c2d1e47e8a24d1f28cb9887c0cc79e90b47e56a74e8b48afa2ab26727a95dac23f4f5cf0242c9350d4449a6e52c321622249dbd3a274f724d8e23f514549da291f29d159b8b5a7b795645393a2113e46a165ac50d45867594adc618c3028f71e8f7489732b2a1cf4bf13a3fd8d3e454bf4f4b9a7a5f9d4538f42bccaaca45e64f5755f5694a44dde68e47c3ce7aa7aa92929cb7a86c350656ab)
(k 7 11 0xb72bc5b9d51f156e31565ba4c5a4792453ea72d243dc638e3e4548fde53d53887a3f6994ab438ca724d8e15ee324ca766a84499755a5c62454ea516e2aca56383123e7323e9f24fc11c693a5e8fdcd3f14ea3618616056924493903bd8c4699b68191d4f06249ed248a7d7e9d)))
(br 74
(br 96
(k 8 14 0xeb42c6a9872b16b9593627f731576d9872bb79672273d26c62caf027314e18ea7948dbbc9370db42dae759d4811e58b2709b62895a84a32bd264dd4f031134396f5654324d86186751ac935ac39a2c4fcad5e40d114dc54be933a6aaa31ca6bbd2b23e5165673c08af216c3085ca5ae439866110b4f9aeaaa5673b79291de6d98f792fac593885a268710bb7a8649b0c39889b1c8f3a8ca23cf2af1269b8a847d0f499b673b1c2bdb624d868f81f544991e409b12fc85bac398db4ae968a8e781a4d8e47c8fe0489a568c9798fd2cb4b0262c9daa5e48fa5693e0449a221ee61c08b736d9d4458193db430edb1530249ed2a8df653ad1e630c61d4d8e45457dec49d665195f536d8f322685dbc61c54cea234b15f279f89e893df53d9491e63a9cf717ec514361845936af99c55de09361ad6c71868f4de07c1)
(k 8 14 0x29a6196dd09d4184519643ba564d98675b6ca41844d9cd3963d448f94e698d33ad1657ab447d0b0da5b9669329d8e246a70da459469361a8425687a723ca4e7aa291330cbf578615183d1e4a6985a6a50e6938b32acb7aa9139e8208e2309cc7f1e5a64e52734ceb459291aa6151b1430cbf31d4e1a65fabc53b1d5a18529544308f37d14e8fd354a2a2a0b1ca3628c7252d306153926d509234ca3308f2a512b27d8e18546c5d68f324d1f0a3308f2c50c23ca945798eade0c64156598e2116692494730b1449c7d150f2a7638931431529d5e0e2ab0d755984a127a308c74993d8fa954711))
(br 164
(br 92
(k 8 14 0x4ac7790b34cc363a071f18f2516631d035a47b8a2a795a4d0a52dd47639863e40cc723e4d888c70b7639864b790d35993318f0b958cd2daaa8f4918890331cb321299986e3061519a639cb7638bddad336686548cac639a666922084cd246faa6d3e3e1a6772048b27c48accc792b148896e43d1142ed62d34f4cd6ba3831246b247d0f4cc9f13f2b122b3186c7b685f9565bccc779565bdac42922c3aa830d675fa2c54164348c72ccef2ca14b6a4a3d08142867025f56d3bc30d0a42d2552b1cc3292062ccab9aeef31d260c491ac9395d54d0a3552462223ec71aeb3266ef1864693e85a5e6b90f42ed642d11184ee6290ba3cad6e08b719af2b3bd0310f35d478f8baa9aa2c7d0b95a4a2116681ce54a9d)
(k 8 14 0x53436cc37d0eb6d24a21671b1e3f51061df4dcd554d8f8c725ebf92a748592f87863aaa25edb0b958c72cc2adc69597f55256b5a8e97dd42adc60c250aacb79597f6d8fb1443ef2306adcad3a17e9d9989d8f96f4ccb7a67bd696520313a902cd18e612749162937256c72846d98e5091f52de48192f13e97cdcab518e3698a3c0c4bcad8ec50e38793e166564ad0f5295e7588fb0cc52fd229dba8bf31c612668fde49598e4ad1f56943152d661adeb1a6729063924613a861332948c47a28d22c5b68615f487a3f791c6a3a3e9d163818c3878918fb169a2fba10495f48169b146d92f47d5625ee31c71f61a76ab11))
(br 64
(br 214
(k 7 13 0x12b2cc5687d24d564ad4ec7093669ae69adc6696e14e673ac93638915a52962c442b58e294ab1224ea9d8a35c63d9cef1c694adaa0a9b2b5bc641c81c9465bb5ceb0e8b2084a6ea46043a2c9d48a29a452062c9d53a23c9b08a6a8a4da25d03454539ef195a475ca4cac122a9491566519b5a125ad099e87bd6d5715a528c70f4c1328fa42d3c94a7b0923e8598a38cd59ea2b6bb48ef18248b14779869ab9)
(br 204
(k 7 11 0x334b72d653b1cb585994b6b24852ea53a48b141246d2758e2947d1b49d35cd35b894adc1d52995ab59b0923eab9ce81859d4d0318e455b6819dc6b92265b9881d053302a32c267a20c5bb148f9ce4552681acc6b90e75a9e564449340d36c129aacad25bccd09591583552458a3bcc740c195833315652c267a4cc40ef639dae2ab9)
(k 8 12 0x47d4e3ace75689749d3a19c7d52b1c9593f4ad5acd13a528ef4ad9a4ada66badc35d6e2a29e8934ec254163852984d4a745994a9162c645b84ec258e62c444adae4392b759363ac9b09b7989baa89b87d64758934dca6665149e93d6b89d4f6aa87d6485a3f6925e85ca6d64643a89b8d0cb3d1a55f6d2b6a8b2909a5a4b29d84849a6e4ac129ab483bcbb69534639de81e84c22448cab2556d36b0d3aaa32acccd2562861304a9e04296adc256bbea4b6956463d16525ec9f3dc5bcce2ab9)))
(br 54
(br 204
(k 7 11 0x7d1657d66ca53d27a23e49d553a5109bda8958c73a95b6d94825d26c79ea84910c7b689fc56ea2cc69b6c9eb1c8aa7a31126512455a454accf57508b5b966d322a088a2c74e86694763db57550c440f6dabe8f729e7a54ef21e67bc7d114e8b99dc651566dcf448afc9e97d9493b2b0b997f6d94af29ec9ede1dc652a33d33eb5cac9ea6ce636cef1815b57d94cad9ac1)
(k 8 15 0x30329544a89f453964715d438df4245666852995ab431edad50ab66875184b6ca53d6390b29c94a4d86a13025a6fa9d0ab4a44ad0373956af668ab23f7d15637dac2bddf4736c6da06935f853b6c276566ba4d8e604276563109b959856f190db31eda5e6ea2fb7918f3d2d3153026067a2877db4ca55a505695d4d32d2bab1d3a1249eca5431113a10e771ad7e3dc81a4d662074735d0f479361fca8a7aa735248a745231cd52eabea74b230288aeabea7440d2bc0a22a732843d2b40d26c72acbe8a724f02a8ca542c1))
(k 8 16 0x2a6c73bd032e656b1a4d10a4ad261cc95a163e1063e91a42bcc85a96069d14a2158640da62069348cf32953a39c45c0d473d127150d39e89a8a99a207596b4a50f329607394e944266d328e7a27b2347c9320649bcd3a9109a31ca39ea2aa119a1aa5095b6d948850c4a13a82946250b1cd328e7a24d1f23e55d1f49944914ec24bcab21d579a6afaba845b8e3e20663a1491538c728c1894a8524526284ad14ecd8a875bcca510e48b6c4f9164f5de49d0f6d853c9d0f25f3d45606c32b25a6fa8a941bab4c4596e529b6c74ec442f210353cad0b9eae454d459eaa28a9ccba4dc49ab2759ae3487340d1518892c708b9e8ee5fa3c39a2ad53a89313f5998e779ad536571f23e1ce7a8ac449593d4ade66dc0d3a39d030691cdce753dc3ce3e888f336e069d27e27e5663888cf4f339e06a70a7619035cc54cac1)))))))
(br 80
(br 92
(br 114
(k 3 6 0x1ca7aa527c52b5cc1)
(br 154
(k 6 9 0x24c639f4529568b2524e85313f3d13b2b6b8ab6688f63a9c5cd6126ef22ccc79493b2518e57d49084639de254e8819844fcf4ba13e81916bb31c92a751a116612529eb1d4ac3)
(br 164
(k 7 14 0x484408d22e94ac50ef2e892a42bb5298461c543c8c3292744a5155993e63a0640d5b35c94a2ab318f373bdcc31d4e8484fb14d599890aecc727586e32528a93a455292746aa2ed640c4e89d3e88b30a078713bb118e4edad860c2c535487b0e66276132b23e9092f2237d53452c958a43d0b30230df463c96520ef3491ac34e85ad679da8f758ad3c94a2a27487a17714e43a40a429b)
(k 8 15 0x29a71934719e65ba75150aeaf90631d034fd4e8490399cf42e830e5671e349a1ee5da94c22947994831d3f7188d95b0cb74e839cae41abec309f9f98e15c8381a9c52a2c8193f339e85d234c50c346a745153f618a599cf43098a9ea4a2753d469aa4f49eb1d4bb916138d4f778619565d296062958f7904fcacef14ac7c0826a345d608f32925e18ac34ce2629d3330e4692ce463710d5aa89da68c32ac9f1847793ec52da92de41c58ad52f223ec32dd3a8d18e18576a5b889f2346114a92aea26edb791614e51b150639bc9348d869d34c8431e7a8a98a0d562a2ed61d63cb16660ee4d9564a1e52118a315163ed3c18a42428f2a7077aec793358b33497724f61231c99a4a792123ceb65281))))
(br 156
(k 8 12 0x1493945153d3692a7289d4f4d69b47ba7a95397125111e2adae2bcad2ad96294ab638539b5492558627aab2aa955258a6919914ea7dc54912f4fee24ac54525cf33be8c5274718c7538c34e9645d94e62a54999c6276e2e5a686193ae34542758684b146462a95396aa31dad1e46d9661a48d63de5551765b99911653dc58e5910363a567b110e3636aa1c6c3496fab094dc4899d3461df5250a7be89da6a4a5918e628ba529e6e22b432e662754e2764abb176579274eb0c618f71e49d53b1cd321)
(br 148
(k 8 14 0x10a4b885334a234db57d193b6961e48dbc0cf459d8e778cb35d6e4acef5586baccab0fa4eaedb6810ad5f68a9eada4f5455f430d5e5192e2dcb256db4da15b7d0d732cea3371a56db5039905d984793a8b24af325e599a28b730c9f1d6c7256a9a7eb309d40b6e7a9518699b922c33d0b236d0258d33d69a54adb612294b89b4459a5bed249eafa8aa5414ac329f4a5c77b353084e95ecb334c714ac33cc4415e8a93455468ba24aeb2bcc318e77a345d1c94127abeea41876d348f2750c734ab45b5255f4d22c33d46eb44951a21e9b2bcc322c95a7ca5893308e6c73494b334f3713685458661504b6c2430cc27910e24c9f398925d2c295a7a29c9318471a2b5463a7e07371a29458aa352a1b76f50c4da4c49a2c27c93368254e856aec9d24d1a545791a4793ab0ca8c94558f227cab2e8ef31c9f34a9e6ac1)
(br 164
(k 8 15 0x17931492afa2dac349712390adbc98a4e89d22a4ef347d497a25114f379163ea4a812fa356f213b7d071df4d5bc892b0d3b891c8baa9a92a744ef44a2335151ae9d4096430c72624ba18ac7528c72dac5409e4baada15ec32fac7bc8bb0c2a991ac34e9a42e8af204d5a890f1ab1fbc81dd36b72acd58a91f18e559ab15348c73948a9a436cb757974813cb445d56d8a98a4e82b5869d3084e90357b152218515186309229d2c93369499a3e71de41fc48aeeeaaaadb1510f10f3791d4f6190f65a742bc9d6186750cd545a66c5248baa6abeb8c71e845bc549d3cc4471a4a47c28986da186fa1ca569a4512da929111a45a4cd4bbe9d46391e4dbc97d2fa5f49a812fa51a894132cd712b5d996db1762ed8e65aac87a3e65b0d3a09bc8d549b8d288a837514f8f90b95a237d0a288a8234db58b09)
(br 132
(br 82
(k 6 12 0xe50af658bb0c425c932c8d2551e58e619d45399636d762ac6194469908bb5152a61242c518e409a91549116463a07320ce49b1dcb3d)
(br 85
(k 7 12 0x9114e6d85a611a24a904689ca2116d535ca6892b112ead69ca49c93c2d134ad0436cc29e842a08c71b4d1256228d0ea9e889d05114aa424f49e8849ec45a25d23e27a4e518555d90a2467baeccb4e8cb2ec3997693b1e7a8108d3acc7909ca30cc732d2a2b4e5bc8c71766395ed11225797663c8448a54e53a8bb0c25da4ec712ac332d3a31cdb0963dcff2b18e61cfce59e89312c7f27a25a558a69)
(br 97
(k 7 10 0xe32b4429d43a92242cf4468ea9d0e33a834b1e7a6287327b2725d3a5049789d6b9449ea3439f024b9a75a6d23e9faa6a28ef6390b47b443a91a216d70ea628594ef44a2234ad5e431d26919d4a6a74d32118e0d2c751419dc865a463a8d29d176c7b584851e63946a295)
(br 91
(k 8 14 0x1574dc49a3c298fee31a24bdca210b26894d7292b1112b6396677863e649d2c9ca2748f4ad041f4a624c879792b3f83eaed274a885b1e6e5453da281f4aea09fd457187349c3a92abb2bc85479ad16435cf697b949f9de4f54595a543da1697c853a5126e478e526caf7187349cd1121278f695aec85b5ca21c6d1394425554d4f6221b495a0a344fe6e515c648477a7eaf25d1e256825d09749d8e154855d8e54ad966b82ae344298e5192ed12a2534eae526895aec9728c339d64ad26c79e8bb216a0b2ca39139ea168fb5d3a81)
(k 7 14 0xf724d45121b7926c7069444ea8f35a2c92a90a7438c9d3dad613b2b38d4643d1e43ee649e223dd0f9daec7b9ae9398a23d8ea70932353a7189d1d53d40acc2f321468c723cea29cbba89279e8bb4eabc1a45db128d146427295550502bc847b04cb10b90a4ea0aaec73a8bb304ad308cb334c1adaabb1ea223f534fe7ae7)))))
(k 7 10 0x1b46387323ca623cc79e95a750539ce6a5d06d2558632c9e9c6a74ccea1265912653cd4ba4f54b111b615ac72bd86304a32bcba1868f394c71b6af3ab44b08e33171231cc5b898911e71dc4ba372b8b1d4a15e56b2c4eb0c52b1cd321))))))
(br 104
(br 72
(br 164
(k 7 12 0x59bdc5f9565995f1f43d25186579e42ecafbec245595a1865fdf6121865d5c98436f121c98939455606af2e9555d51f6a91f4948facd0221e5ae3e43d1fdcdf61230cf35107d50cbf35576668a19aa49aec4f91f6199eaf348c33c885b557315)
(br 172
(k 8 12 0x2bcab8f33dc51d4bc5a9ee38f8a5b12bfc7c8fa0481a3e69be90355c7192755eceb8a071fa687bced5747c90a4e89a3eaf1e4719561a51e1dd7f33efa40c64eb8d2de2bea6718af188c3268b32b4499748d1664f91a3113e4091a850caa053e6d9864d2c871e3440dd5951566199e33d1f4089f1b667d4cc33adf6335120615eef43e2617e2d0ba46ae6325bcb955c6aabe4e15ecf13b23572c32324ccaf5caac578b20c4855cb563f3d)
(k 8 14 0x11f49afc46b0c55aae9d91355d1f4ed5e30c9daccaba86a6abf42750c38faae578bb498c22bd572a7715349b8d10f3bcc32ce76ab8bb30c7197e61b54ab8f81caec851d491a3e87b555f5113e2bd9e2bd1f55cf40aeef33c5393651b0c61a4cba24daa2277131247ee25c51a1c8cf40d3430c9333cba61c6823ea72fd86126f34f83dabd9e47d3b24eaf559745c49a2e8aa30d0a8d2e2408a32bf7221712d59e8b0893c4b562ab9024edaa6ee4721348f95f3d456e215715a0853aac47d7659b3c2ecb3a88939e8ab8aa7d0218450cbf24d7657cf4156cf30d5f153494d10351141c0ae33d4688f97e9f1c6a723eb31c647abc9d8f38f869498ef57aaceb19)))
(br 74
(br 132
(k 7 11 0x514c0d34539ee858bb20ce5a68dba2e845596e6de34498833969aa28ab2dcdbc68db1df4510672d36f2391ee858db42e9a36d0b1de6de36aa7529a3c96d63742515551e71210eb723ecb16e55b1d035128a6391e6185da048f6d84994eef42d573d)
(k 8 14 0x23e85aaca72b41cd778d09f2b6266195f3d0cf42cf724897309555f53d5e4da752262ed36618619566d2155f150da9086d3a820799578c48fda67b591764999e2ecc72dcfa1564f94f274389f445574ed1314e67bccdb14655c0d8610456a7a3548f3a88f8a944154cad8a4214f033bcf79e87b9246d3a89f1b4858a9a55e0ef5d9ee81144638f724ad2690b74098e39956610779ef375d95e751ee81c5537190b71e6468a2a30cf9ea2aa8a7c93ade43d0b63a8aa7618b716e418dac7146539cd362d3154f426f154f59e499a44566e4794433cb79b8db479d55e7910f5e4eaa8a2a48515348b73c90f45485a1e492a6a284fc2d8e7961875455513dc27e6e63c3d5f49))
(br 86
(br 168
(k 6 8 0xa18b27523419a57a3cea4251909740cf287468e44293f126cf2ae121269b8c88726ccda4a041d48166873898c754c42a0461a34f244e3359)
(br 158
(k 7 12 0x38c9b0e340d86870b5936e31d59e5babc27e2636d5e27c34ae240b3cb73cda451e8aa998e55c640fe97a8b2b59d3f5b8b7d9c85cfd5367957090d208e5757d331844919e694284bda663adccf2ad0216ed31e66389a3c86233d5f15d332c8d2853051ab92c60afa9c7eae47cf79991f9f91f2bc6dd5e4f59)
(br 138
(k 6 10 0x9b91e7946449936478af6d8db4f84b9e42ee8649a159e559a44f9464784dbde325c8af26cb9a49445577226c5b956b9a48691e4b9b4a3281)
(k 8 13 0x23ec4ae236cd2289e4b48cd30569aca82812d32519e0d4a21450a334b4a144940df4619566786d92467c2436edea19e6d24dcab8c890a14189651911f669134b8c36390f3dc8fa26e3579e6b27516f24d6e678b733c7909334a15728c91f2a67328ecb28f4fb4984234f240855d03b90cf428ab4091b090494289b2891f4947bcbd024251b490f7b6a8b193085118457897334afac9e42be6e55c6438cf730903093ae84a28851b4a226c9721c6d34891bdd0f0f3754d51a25c21d1e510db34893289b430d093ca347230cdb09b4791651072248d2289b467859498a211ec324cd285034cd586465754d5368d30961297490f2909835925e8fda49790b938e331d3787db4625a1566428c9598fdd4248b2304af3ccd4eb79))))
(br 92
(br 158
(k 7 13 0x2dc49b0447d3b5ba8caf0f75d9463dcb334c0f4554f956bb0e36a91f4ed6e55a8cba8107ba8c971eeaf6a88742ce324c34cbb539465d35469618970bb34abd9e276d088497c4428ca78f8b79e62257dc4b4d64d50936983fa3297c7d3b5195e5d1e629c79a8cae4bebe3550b99a056e8508fa229da7c40aac855d83c936c313b1e48142a964992eb72ada633cb727d8e10334aed0b3dc5da167bccd828d)
(br 138
(k 6 10 0xa32bcaa89f23c922c9145b986578551253e5113e69222348af334a2790cf3ddaa12ed5106b708eab03d6a96e55a7cca2aab7032156d29f0ef4faacfa810a730ccf108b7889aa33cc3348cf2dd0285)
(br 188
(k 7 12 0x7299a9315e3cd568f0d243cf36aa5c288d21a68a33e6a1269a4d0d5518479265d1a5566110e0e6b7335266342539536266a73dc4dc2ccf228cd288d23345d14469309e4678cfd091347ee229ca3147712e9716a8931aaa734947266b4bcc3cee34553453936499473ce9a5d0b2a2a9ad526a14222590ce692a94d12e59428931a58225cc1334728d)
(k 8 14 0x4b9561ed0b49994499745192ed50b730d466684b94645329e4478afa671f1e7494ed033dd461ccf73552e7d0c351867a6ca3b88c333c8599e61dc48a19c9333d0228daa8510e33d26288d25646095d33468a32cc932dccf0f3aca32c142440d574eeb2a1927694096f3354b11f2bee212e574ccafac914a599a511a45bd4b12e653c89f2a8b72ad9a8112630ccf1648a24ccf40a16fa304d32bc25c57a1c8a34994304ba811a63dd828d19e2b9599995e85a68cd1a45114e519742a64753cca0f685adccf2ea040d34f1465d618811756e67a14c38d))))
(k 7 11 0x2dcdb1139e9a43289a24c871cc55e34ea2ae7b0909ea2b274250e24d371919a2dc5944cea3344d99a4da8834a329b0d3139ed642329f25cb213e49acc61a9cf24648ca6c27ee3619b6a72acc214e5914e790a22c8e443d4e4d95661bc9554643338dac9641cab279292aca06a230c55a6c30cea5667a9f13dac8a32cef27909330af22ac9f3a8ab9ec2425c9b184815d9267bc65828d)))))
(br 96
(br 60
(br 146
(k 6 9 0x28c85ab48d0eb5391a48862a4c8d5c87f29d5ae70751fe1653926c30e747c7724d023dc90a4d1ab7)
(k 8 13 0x49a7cba98a57b9c2b4af7b98a2b616db1ee1358ab71a6779ce32eb24a48f2e447895949d62a2b31f32c3acee162168f1cc81a1646ae49122ace88d88a5526c32b2565432b2a19d62a39c819346985875add8a36ce71ce85adc3b9962dd674f30d268b0b726a2230c535b9a898b371ce3bcaf6d98753ac971444750e547a3446ab6f226cb8971a2a344d89749d5e9515ead948e70612e873b150b2292b4851ab711a85926c35cccc47e16978b92b485916659d68121e6688f2e4873ad02488af4aa4dce1d44f4bab92441ec9387a2226a919272931cea95619454dd2906d15c8394a6f4f5e533075569224a4754ab0c0ea8aa06ea5e54faf881a04da53d0627ab93349199b9d3e18515194c5047d1972a4c9a5d06123273455263acee2e4eb7389f48c751b622811864da556ea7))
(br 92
(br 78
(k 6 12 0x6f29d3311f43d1699a4c57d333491f57d330c48d0aeafa6645b895f0aeaf984094458fe652b89dc2d1547eeaaf9a41c92257cd238a366a23449a3e6990b0c2c8b8cd4c20c5354851ab7)
(k 8 16 0x136c502b15d5f328610aeafca4af8af3d2e8739fc6725d8a3548fadc9487325d8a9eb9e9e1569726c4f5292e89719d8a930e63fa1ed6a711f24c6b21d8a2dcd5b58b73569e8b05d5b8c2585715b54594a7b0909b4653d4f9154f5aa27a9f13ea7035b153d4a53e49acdce1595163295a7ae723e9dbdd561d69f3bc8f894a7dcf2b22b21252e55bccc53c7726c3b93645628c794c945c559bc9359493330cd227cab2529eb9d02ad0c518b4f243334f9334553d558268cac573840a429ea2a656a824c9f408fea723e85b0d0906f998ab538e54d58684cf4ba9132a14a9abc96743c8b9e86191666d152594893216495ee712283f926c322a94a2c27e53259a8949999ec245c67a8aa533327a2dd4f4ce2a94a2c5998f254086f424c322c26de41a51661c56428d))
(br 148
(br 78
(k 7 11 0x209d427cd2ad0a72b4d224d11beeb42acc3354823083955cbec4492c7cda47ccb196eb23e65b0c637109330838cf5aa062888e44945424df4ea950eb5589ea8b0922c93d0533127256d8ef12f3bced1124d1f5ba04445b636d6b458ab2de4a2ad4e47c87a4e8fb2c930d2889598f996211968fdc44449332e1e79ab58735)
(br 86
(k 7 13 0x411243f88224cc29507f24893126871c9c427a9f24ae2104711252a18e5192647b0ca749423d86929266a7512b4a84972838b0d2533a5bc67c09266a8d1b643847b6d9a494322ae1227c41a66ab2165db6c928112e4790b4d8c36383fa0463a566d0c35394b6b57d92cd53e30d414cdca69)
(br 74
(k 8 13 0x49c9f2cc5bb5c8726c6292636cd538abc515aa3ac9b5b9194988724cc22dc75b9d02a708a6a91a16f6b24a2c579458a89b85d045993e1cf6f4ec469164912e8a9c55e27cd515e49add37331335387348ccb51933208e22485d924710ea308e219dc88742cb72f2b1a16a333a888528c904491c6d614e611c4bef5581a8936c30e727cc3188db27cc3b4895a4edb08195adcc3c08ef54ef213f3bf8260511b8974579661c53e452de36e4e5d8411c449c092b5cf72889d42edb624d6e81b68d56a44ae960adc68b09)
(k 8 14 0x24aa321275a9c4949b5991132c7b9773b51b6c4d94e36cf359a4c49576424bb0f72ec9384acc84a9dce504438eb24e87a7a82a74cde69f0a749533758f747d9a13e6d36d3313e639de8384849bdcef4daac22c97669ae43925424d721ede1dd3b445d64cd25ac8136570949adc24f028894130f32a2a4a2bec32bc39a963099b4513f2515f1522a1841c8c581a29144f96651525639b6e22dc8b1565bc948aa165d926c39a81c5265dd15ca3cc41a66ab1063b91e4dadd028d))))
(br 172
(br 52
(k 8 11 0x9b24aab0ef31d3f62a7a26e2aa70e5328ea27caf26661aac9fa6aa79e877a9c2fd3e4d95e6d629210c35594f358aa44484e2488ea0e24d2429a9d6f24cca713e63b0e7a27cc78aab490921aab62a09413a836ccc55a2c11ebb9a89b36b0e7a23e87a973511661c84e5bc823cab9aa42c31568b8aa342fd3e5389f31d5a2fcd727e9f31cef368a71df3321e639de3bcc78fb0c77c96e22ec4f98ead29d02137330bf3bd572506d4cd564fa9c8fb0e4224c5694122d76db13e6397631d4ec334aceaea6daae6a9d)
(k 8 13 0x14f2e6a789b5111653c553d0d52668f9d6f2354ccb4b119eaa230ca9a3cc78aa5492a8230cbcaa2951c48a494f322ae740ab422ae74089f12153c55aa9111561a6a30e4229ec30eeb792935a085736d331ae799b661e751123e9985736d33dc91588a543b91f40c77dca2265229574453b29f1f14e776a89303bb5ceb21e4adb11653b546badd029d05ddad1626eb7dd56d15a4edf45beeab68ad276fa6f15e2ca2e661229f122e75385da349123e9d6182372a9125453a042293dca967825e55113714f6f9988dbc8c7a8dd440cf5cb19))
(br 140
(k 8 13 0x14d234bea9a9d164a2ada6d2662f34d5b6121271f6189153a54488a7a2b943a87bd354528a7ba2bb922a10e052a2ed153dc4112a729851a21275235221d4911649e9b4dca553b8911a4886d4e8abcf453db4618c753d352b110819d53a4887bdd43a97546eb4da1757ba349ea45ca354a998e6ade4c0ac31514e308597562a4ed1424cc75875b6d176629ef4d4ad043156626d6e584953944f5155d93a629be8216e308deeb1264f95637a445ba6e661844989f5d91f24f6a7517649cf45589b5ba76120593ac54bb156c516e9d0b32ca4d1647c50499a7a2926e5979a7c9325e3be82ab23e49adc9592b75a1224d224ad0343b9d4e81)
(br 180
(k 8 13 0x1853d222a0a7a36b71aa9d4ad24a4871abca7a8d1963b8a7a7ac242d1f1265b93490883558f75b8bb6d9d71a283990ebb0b03ad9ea0455d264847724e7630e3e2ad9688a7427b0918b2555843b153d5387be348fde48fcf49b0ea2ee7a9f1ee8fabd1a242751848fde48fcf55a44cc32be45222b78e63bd7627c30a96c7b893d5f75a6d0ef5d8beeb4da24c9fcc9645d95a1deab1e69f53a044993e4955642d1f61cd42ee76499968fc853a69)
(br 78
(k 6 9 0x75aac7b9df1f1864cdb64ccbb75c442acb736d02554779b74d4a97d16e6db12bed36433b0b76b895a42b72adee24af71770f6da4c5994649d1f61956cb)
(k 8 14 0x28cbb126e70bab70ca6119624ca712653cacee23ea311eb716e73a9e9e32d57b0831db6a31ce9f11eb711e65aac55a9f1a7509f29dce2666dcacaacfd5658455974c09b56f3d2e2909213886139d0218f53486f213e6916455a067aad08a2ec4badc2eee2e7408bb25e422b445204c22ac5d8839958445312b888f34c843ba9eb084136ed4ea535450c245061a29b521bc9992c266702819ea3427c9336d0252c6d1b68129e57aae8fc8423e8f908db40e34ea1b455a067a2429f242db62a4451d7e568efa28db3569a26eb71b629ddf793092130cb736c47902c4a83550bbdcdb4b8e046d8c79591fa7ac24455331c888a73be5d61b68db16fb8b134f5869bb5111a6de4ea18f414445b581739115ba067a3ac446569fdb451b6c6391e9badd8a95))))))))
(br 92
(br 146
(br 78
(k 8 14 0x1c703234819a4818e47195a512449f857a3f3f638ac845d4d2f49a46cf27e99b0c91a7c388c22ec6b9468b18a960771031ac9031e43116e61b89031c88b0de49a7cd21bc933cc49b0c18add1a42c4fbcccaafab8a730352c842dd8e598bb4f85d9c6a527c43aeacf1864f94f6795c5390e3d88d4f94a838188fb8ceb1596798703ab91f27f031d7571664f9643ccc327d06afd544fab4914984fb5c6bade762dd5f3502291b03188b587249c0ca24890f3dc4f98f0b2b22466a22d2703678599394f94485a356e13f0f13e38cb30b2e2184ccb02314e73a27d39bec0d4b49)
(k 8 13 0xad48c288e27710f4be92a98bb71ac2b328e9a88d29692c7372106cdb4949d0881156692951621c5f9762edce67a4c48d7651a945693619d634fcd33b90245aae061369314ecf0b2909025e66a5f579a4a944b93651d0f4e54ab763984638a23c95313f3f0f252b1c6227c1253e450455b9e4910f238a964213e53ae67728eac96fbad3c439860ba28accc75b9e434afaa513e91a48b9d4cb993654dc7552a76128631e9e2ecc7aa9712c755b0ee431cf234d6470676b5aa613ec72eeaab8da41eeb3669d61dce326d761f4a563d2502c513f408d34fd5f20caf9a8a5a488fcfc9fa053510f35cf24cf03495983aee33f102c70c33ccd4102c7c08c73cd253f29))
(br 153
(br 114
(k 7 11 0xb70f7559571e7495bddc9ea52e71265e53d4a5575313a94a7c5b8b72aeeea9b4c556762e2a5a695310a489711a50930d371a0d221ea31cdb5451711a4c34dbc8aba76e316e930e31850a34d4a56522a72ee7a17e4fd5c2154b8fa76b723e52a9c81c9d3a5c652c3)
(br 164
(k 8 14 0x1ceef30f032ea59879294acdd4a9db6422cd0315a4d1863f791474ec2fcfabc848bcd0fd8b3359ba94716bc89b1bad66aa2acd530cb72d6a9a76732a6a3a769fb6c544fae6a79471164fd36562dc51b0cf233c9f355224ac4fcf73cc8b4fb34eb34c22c674faed0247cd328d4ac510f598ef27cc0aceda30c4f967454450b18581beca471a1e7b95381a1643c87a3e9755c4fa9d865dcc342c9f13e5121e9593e8d5b91f23e87a174d23e95979184b2186e3755154a9d)
(br 64
(k 7 10 0x14d1de610efacc54b6ab32929aaa879acb1439dde0bb73bbd3f4f829e7a62c7ce75985db1607710d313e28d66d59e8d58a8e73bceb34c7913e9162e645559a42ce712e51b5433cb7669a78d3086796f591a7558a8eb34c4893ecd2ed8b21)
(br 184
(k 8 14 0x3dd0f1e71f16e09d5b94ec3355538f84e94a4db0cd554eae2571947dceef15e738bb8f8848f3292129c94a48b143c9233d1e65f9869d958971d76f3367e9f13d4663e738f7176e7958b5b9ea632648a14975bccd9facc4993e6189f2acc32e84f9869d348679869d4682b94e9d529791473d056a72694f84bb0d1a0c2bf30d4a9d2c8a30f2cd19eaf08b42d9e55c9761a748b031ce2951681879114391a461d357514a61c697347c792b4a52a76dbc8e747c911e4a5628cf30c9f19e6193e690e36798615e215ba3481a953b21)
(k 8 12 0xad3ad151034291e56a74206296567a23481a953a2362b591ce5989d818e41869d28c8b818a9c0d3f4f95359c4428cd33c89f2ccef11a4993e52c0d3a511119e88d4ea442b48a6a94a31b4d5549a234d58a88d2953a1ce6ad346e6ab032aaa6acc722eccd30c3c90a245aa40d5509b756551b15166269638ade41c8f25289f294e248b14618b723e81b0d1a5357d52a76b214a612ea186db7915e4fc5440d9e40c8b6194a2fcc34fa74d321)))))
(br 167
(br 164
(k 8 13 0x638c3819ca42d03268c7394c31f2b3212c643d0ba591fab866bcce31e63cdaf61c3c34d670ba290f4fd451bca2a2c69b0c61606fb291a66b91f42ca242d1a23e87b8d0b528e342ca3a2290c0d9e4850f2071f11659c2c46a45869d045987038f90b60d4731c75b8cd528f6f958d32446bd664243d1f13f43d869ca7430a94458c281246fa2eaacc85572570fa6b140d3b596fc5c09b9b491f5645b99e61e066a216b7216cf0a334d0234d1a48b54b58d79d9b1acb0eeb15)
(br 114
(k 6 10 0x43b9c24789349034eea67392b4ee5ea51ce34d23246e397adc48d8e9f2465389dc3d23948d339c53bcd6b0af038f9574ec4b9169da9622d4bb5c7dc6c3)
(br 154
(k 8 13 0x639e4c3a2c3cd3e638c333e0633c34b0f7a1ae77b0ccfd5a743bd867599a51cfc4e9c62753f34d4e33d163bcb319e8b31d8633cc3a2c3cd9e1a4a561a744f95a87cfcaf8b20640c934ee16719814459e38c79c7d15ac88b3bcb322ab1afe9f11f619cf0f13ad751c8fab6f37513e5998e27cc72ccde14a9d34c73cfd4e25c73b1cb3618b71c6c30d381b3d168323e739616065252eb35f12235d3e7386f22d6e26c81a2d9eaf)
(br 144
(k 7 12 0xaf2dcc316ea39aeb0ab3951572dccf63426b16d22d62d779e292b35f2b69349035bcb7b02c5276e213f712ee73d1cad276d7acdd4ac96e6198f2dd4716e61dacb5e548196e7398759c6881b3c8fb0d3a6346048a6adc438923590d3b4ab28162d546198b20d7530852e34b8e05194e4c6d658a2ae5be3f71186695653b4d)
(br 64
(k 7 13 0x1039e91f40efa4f4194ad94a2b7d419296553daf8ef636ea143228537d38d5362da4c69752458d62d84abd34638e7a2884e2c83534848c375c693f3bd0331e7a08b228fb6911f43d2e6112e459e4913358b71)
(k 8 14 0x87b1c45c0c22e567791f6388b818ef222c713a45c0caf8b13f59a561a58e81a0c48a22b4969246b22df1f43f1b751de6389d95d7c445572bc629394ea7c2458a4eace562169f23e85ace7e13b1113b2b4bd237792f43c77c8c8896e739872b6384f94aa70af1448d678d328d4a8b23eba91f42cae62b0e063116960461c68c0b0e5225e85b3cc0a72c34e8c740d5a18457862288c38d1872911140d1f61a7473b14f227cef07938862b331c91a3f790693ca72c0903308c0c8d0f47c629da298329c42e7eb33bc458c561c0c8794b91b1e7a31c4e98b2ba68afadc91a22cf23ec32d2c0cf45a5813e9693cb16aa45))))))
(br 97
(br 164
(k 7 12 0x528732143c69c459cd4a28cbb1f12f9092f879bd69c9f0e64fab4e32fe3f7910f71897a7e21cae160e64fcacbf10a5b8f6e32565febe3e1af1f235229d0615292b184baa9a651a53a47cf235522c52564aeae5acb5d2c45967434ee1e31d911c65f9cc9f8f95f4eca2adb6b9fc541a53a528f20c70213a529844faf642ee247ef27921e95e068a0c722ce6bd93e79606fa18e610e643ef64f9e6db29)
(br 154
(k 8 14 0xc08f29d1252117e23d4a295166111a2fd26479163109d4b979639c42ea441de9340cc2388713e87d13e653c8519e4654619ea44ba2b4790e243d1fc5a74d249da10e43ccf424cc2188973cca44da562d70fc590324f429d5295c24d3b47d112347189f48e3e694e95b58d4b13b4d50ef218e3993e698add42748b1989339cce27cb322d9e39d361763333c9bd192922cbd91f91b1c94aced64bc97a4d1f39ef28316f5649a67ad61c71f4988acad2f48c7731695b2ac3ad71fab9297389f4a438a4248d66775f)
(br 144
(k 7 15 0x2e94a9da876d10a3e94a6349a39d8a4ed3439e735505720c9ce850a2e9aa5284fd261e48a46e349a2876dbc91f234a54e8e72969fc7d8b712aa557422147d314a55f55550d3fb88e48a98a47d034e846c54a694a46a7462274c53891926c8d355235915a5d5395289a5d6f25646f24e2a47c8aa3e57277751759dd7d3a69)
(br 114
(k 7 13 0x3142d5d032473b13b2772f87a4ea724e9189dc4d2748e7abb042c3c9ecbc9ccfeae4fd2f9db8c9d93b4e8bb9e8144f2428fab708e244ba144393993b4f8d2930931fdde55dc7232698b12283dc82cc9f28d0f238194d14bd391c9e97479a067329677a0723b5c7c6f6d6aca46274ad2892313f5f20cd22d71f4ed4a2471f23e9339e8b29)
(k 8 14 0x5345718e4fa0c454f20f37523f5f2223bd2623e065720d3a5109a22c5757c839e87d2362a2b3752af5f0853494a5720d3a3115f20e7a2353a9113f888c78f8a7819ce246c72cd3f40c8f9ce52e1e445874256b9fe2cae1848f95981a229dba85ae971f2535739ebe27c46b1d0644c9ec7d2f23f232cc5d92247d3a274bb4f888c3c42976a5c7d1659cac4e92b458eb4f88fa75673f1ce24c8b274852b9454feea27b1f55ce7af84ea346941b1c5398e7393fba8a50d252a74ae55cb4d2d5362c0c6227f1140c4b98f1f39c0ce45b1c45c0d0a3e90b5e473b433d1843eca4f21e43911e328fa512066110a314e95c1853a2cc91c0cf2c516623e9ec4d231cf2b63a0c167458faae73d7c8b71)))))
(br 83
(br 181
(k 8 14 0x13f21769116639a46796e529ce790d2ac92327f1fb896494a162b4bf8f8b73562b4909d7793d276062958f3515652b944291a52b1a2958a216a54e8e51358d45452a74b239c5d234a53c97919f1508b67a74d32113b9ca462c93b31949485351645594a638187b42c85a9469355164bc97c8c49c2c85b3d8e39c39a72a5175ca612723c8cf39cd5229756044fe7a4ece44ee64b22b5990a5399e539a49810e6799ac4422cad2159e7385918472cf4ba6aa4447e1622cabb4ce50c590a9a859aca310b569365363249e7a47c89293153b40c9ec7c459ca358b73c946312ae8fa0647bd862c8475acd0331ce5398cf232c6985291cb3d1a6c52e9294f463b164681)
(br 188
(k 7 11 0x11f81dc48198e94a3e8ad248fa4ee53024a6d214ac7334f33510a5293a4697113b592c8c53c83d1351519e9d348dc8e49adc452eee859cf590cf4e9a4632120647d2f48ca5a730331ee22ccc728f03a494b49e6b11206296b6dc4459a64228f0331e920ba7918ea52766a39dca61)
(br 132
(k 6 11 0x4ad3f052d157d6349db8964294c26293b2112239d4ae517d5298a4ed245d95a6b88b959ca7798e0ca528ba61c692b4fd6d16745948cf31e7a81)
(k 8 17 0x18e9f8d21c95d5f10f19b5752c9ece6566390f47d0b9f93d27607712525f4c5274ad2fe3e1a62b491273ca2a206a54e8799ecd4428f21e4ba52b943c91a19e109a62a2dc81a4685b3c8590318a953a2747962c8453716276be4fc536aea5e04334c7a58eb9f9e40867b39b899913e7929b39a486693b811e66b11116639238183c8ba6a94b7113a392be69908c52750f14a5595a5fc7d15a4852e457b174afc8e6a39c428f245175ca6122a9e831394591ca6119f3d2e88a96549485aa910ae536325551f43e920ac5b93e5710b238572e9871a09f6b98e5728a9ad7c87d26523acc721642cd62390f9111f2ba92af9767598f7b18e9f13bbaabea4bde2a31c9f99e28d6e42ce3529ce5727e8faae9d9cf5f9e8f713b4b9744592e639841547d6a91e33a44639e58a81))))
(br 69
(k 8 13 0x6ba1e57a350b11a1452648d0e40d0b5f9664d92340d5ecf2268590b25e1e4ed237790b28e85dec85e45396b84699c90a159ea518a4fdae57903679295faac898eb3d92922ab88b2a4945212051a28e9fd2616b7102a493f59971205499592742e42d51a64864685852522c528b296a8311844e94442b542ca9290a344989b2b58d3096d516522b67a815b84acef3950a45204c54f4409cb29558932162067a5c652d331485b3d4b09)
(k 8 14 0x1238d4f4444a248a745594a294b20af95aac8a25e5163f5316e5594b2b15e62cfd6652d431df5318a4ecac3ae524e98b3f4f85191e4f9f49d0c5194f233d3a144713e914bca524ea34959794a49d2ca958f7109d0736dd098d5e4b6aaac516e52a76e3210852756e1f4915589f3bce72ae9d857ea64fb8d3b43d2673b1c428ef43d26d352b9438eaa14493678552aecd5b8e752d755356d1cec71ce48bbc5db943295a0aeef394ba52e34c26b4c5906d6da49fdc41f4ad639435985757c4b98e834fdb431ee272d16525b463d84c5907812ae41abf6913e0f58f990c771976e59ea0415d5b29452b1efa216b72aeda5ccbf2148d29485934639ca61bc97313f2b16e792e2bea949162851234cf1c685a953b49)))))))
(br 132
(k 8 13 0xaa9495554d6da42619d461d449092ac68955d8952424ae35861b6bb11ec33a89c9a6b312aa4aec9092aa4b0ca4afea2189635cb511cb619ea9429d9e6185297ee514b211ca4aa438d3082ac72e548472842a5206a217e67b94b39eab420449dc5278f8a74e5278895e24d1147c43caf2789347d1139dbca4a223692b3915e8fc9d7e35c878a492b0f2790f30dbc889268fd2c444459a4b24ace48fc9d8636cef27c9da3e36cef8897164692590eb959de2bdb6950409dc69a493b5252608fb7bdce33bd5e38e3f215da74718a547889a3e9f6a8d51de45966c312b4fdaa49ca234a7cda13b2bd3e51354a59083d90edb0d2c30496a847a6e31444a234a7ca54a8295c66aa6f751b6679ab6d08f529aa14a8f54cd54dc6227cd536df692c5)
(k 8 15 0x19e4a9022067aa527aad0b347847aed022c37d4f4da28d2ac5061b894f58541ba961be8cf4acb3a6a744e98a1769d4f4c50c5528a4ce9f462899a7cc33553b95b889d18a811e46d27a3bc4fafc81b0cb32b53a59cc8ad35434b151517ddeb4a0c4aa0cac3288f22c8d2e56e2207956957d537329d4a822caf679865fa75cb590d518aa5148fa0c2a52e2294c23ea74b231462ab37d554da33c6927aa52b42cab2beaaad50a69a479d88c29d4ace4529aa309555b44deeab6b34d58a8bf2facf17652933678e361c3ceb0cf38d8630ccfa7bbc71c7d3a0a54e8d523d763544799499ec541579a4a797534a2cf336d5f666294d5619258b49))))))))),
    (br 132
(br 109
(k 8 15 0x31a222a14494752eba6345fa26ab2b1c628eab77d0c2767514754e669dd96b319226a194315f3f14f3b8cd342669fabd3b234958cd44a18af32c658a12cc2dd7767b2c4ca8d3c7bd0e6650e761873b0a124d66579c6a3a6645c4891a50bdd475dd9471976b4a2657450a3bdcb2c5e3222f4554dde9f91b9d87d284286dabe9d4258c251a2250c7d11a85a87428915530cbf22eb3488812ad4245d0f42d536595d24499121855122449b051a1148d2aca3aaf5319649956a98e4611532aeb2895485da048f2ad432514e87843d1f6f2ac276bb3262e2ce274554c67a7f1b99889234c914754f32a91eea19289d942bb13b53c6c4eca15d94eab93859bdc5dd1424d66538b35d8b3a98a75a549a2a04a392653c6c2bd226054954b8c49ca1943175d9c653aae573d)
(br 103
(br 72
(k 7 11 0x59d539bc94a8acaabcf42cd1747e6e23ebb9ed24598b354946125abc8d130d31b57b8c26db216753b2aae4dd5e47d37a29573648dabca8c7e7a554b308159cf48ba5f3716b99c7e930f24628a5266eb399bdc30ca48a38faee6624c9ec7e26ef)
(br 86
(k 7 10 0x47e6697d14978479a48d9bd24a2a9226e8cd671a4d08fe868a28b37496aa25e1a48d9bde69261073a4955267495d92e52555579d4998a9c6d4b2a654eb333878a59571f46dc67b8aaab31f09b54d5c549774985cf48f90a3dd262358624d3632c934395f51)
(k 8 13 0x8a651b257974156bb2ea042acafa2a927d1764994e4b95e85089a7c9b5d92e1745157a24878aa3c90a8d1534bd474fe4a24d474fd2fa4877ccd2fa289788d43ce59bd2499a5f451c94d08daa88db2c947193787d149b88dd08cb42ecb493084523446d179bd252121ec8a4a10f3966f49517423910a1aa7b2148d19447d179be86929094471a7e999378b889ccd23a2a422364b594484990e479a44392671224998e563c93d887b29c59126439070244e6452512b90e64b926438872261ea39b40d31f5261e5d8934fa346491a38cd254d1b23ce3c493344d6f54d1b38f323bce3a29895ca167aa9)))
(br 85
(k 8 16 0x27a8d9471f0a39ec9c2a4a39e8c72a4a3a4cdc286bb9793d514a2dc44fd763e4aca9cf44ae929ec5c29e7695a7b4724aa4a7b2f85b4c28c8b4393f4449da052e48eae524ad13fa4ae68e2aa95d5c4fcde49a5c50d2bb7aae870bbbd8a1ae6ae9fd1d5e1d4a4a8a9ecacad5b92115ca38a39dd25331435d953aaa8eaf23e3f95e2b67eb79bb8c1cc75594899da9213eb29132b34cbd93e52512b2cee8e55457d0e7a1439dcbea250c4692a4892e2dc97c5904b2aa2284eb7513d4dd27a9a5611686af097a19654f657490d3a18752b49127e26594754f6567f1a624626293651d44596f3d95a4ca495e898916985bd25454f656898f82bc779b92e2b5726196f1f09ed55435c98628c975bcadc60c38fa4e97cec93a5f4313daa94724e8650c9321e3e2dc7b50cad4eef)
(br 106
(k 7 11 0x54d2450d76585559589da56bb32e6e574b29124ee3e9baeccba28bb23f370bb32d122e4a9b2cae92f713647d4608951c7d2e2155e12e39872a8abc8f94347e6ebb09b5b95ea34a8b28e4a29844ae92895491f112a8d142ecc38fd2522e3)
(br 100
(k 7 10 0x2a4a34845d9460e64dcdd5354cf42454e0c78fc4d262148124292a8aa10ca594fa42aa49e8909f4753d90a286619073b0f64fccd1e915dbbc2471a2ccea28491a88b2d6448d46322caa92469a2fc549534dd42cb1534be56b312f488ea4ac85a450abb9e8a332c42942073655453d48aee8af7)
(br 97
(k 8 13 0x11f2929591b9ea2e2e48f97c2ca88b7445599e93d17248c7e9229e8b0f32c63972117b1a9b3b4cd434788d5ac6f5668a12a28c9f46922bb3f84291ab9266439334ee9a8f0de46d154e4f45091ea98a727d721359f5468b1f0395c8b729e8a55ea73349bbc2bf5550ca19584992eb911e4988731d1aad0bb1d52b579235686f25d3e950975793e9112b2993d34895abcbb4a869a2a863e2af435445965699d24a996588933accf499a4745878952b4a13bc91ad6acc3c3b96e4bc7e7ee3)
(br 119
(k 7 10 0x14b4dc8fccc1d4894f51a2e47d21cf64f53e1f5550faa9286cb2b097e0c90a9a7b29e762bc7d5849eb1c9e9124f6c74528e9ecde5613e26d1b372ca97d1666bb266958e3448c75842a6ca97d15761f4a147d2713)
(br 113
(k 8 15 0x4956b4eca2c8c4fa57332324a827eaea5abe7f464959e8a6e645c9ed57998448b9b2d245acfe4acf6562a4ad2543d93e5115a9e87b9992395a368b1f27a21e5629f2b4cdee25545292a2cac57cf63f4715d2a6462cb2b4cdee62d492bc396644ba972b55e3f3f15a4aaf64aca799a7e1425692b1f0b921cff5f53cf62f2b3d7c5ed33224f6abc7c56c4c99c8d1a1ed572671315e99c8d3e4942b27f2563e95d261737)
(k 8 14 0x9b94c3a9027f2929eab40ba7f398faa910e95276929499588552c7321e7a514a2cac569462b4e64395f3d4961e25c9f13e8d2b49589b4c1b2b2d253f51d3d9593f919255253d9d84d9748c9f41096546485d254db88a326cba850ba1c8a28912e113254f61627c931068559a35722929ecad2324a9ecec519668c90b2ce7a42c97aca9eace92b92ca51d3b4fe4a1672b167279ed850224699c951929699cf51e246d9173651028907d23572639494088d8793e56853cec44cad771f32aa3a7e99c6497ad6a3a9632e7699cf68af7)))))))))
(br 168
(br 102
(br 68
(k 7 10 0xef24af74faec5193223d3ebf1424dd253bc9d90b075d8f757b6c8f89ab29611e73746c8fd151a2b697c6c47de7454cadc8a8f73ce8a38c8f28abb09f8facf6328af3372b2d571224b65107909535163e4db485badaa7cdd33504b9a3f3512f8d8f354d478fd16f2b1)
(br 76
(k 8 14 0xd92f36353cb1c6cb19e66cc8c4ecaf69923132c6428f35fd1358f122c72fb4c9424caf3bd5340d1e8faf31908f8c963bcaaa27c4dd3f6351cc4d544b150d358d4f8f97989a4647c8fa864ff1aad2a6c5933bca868fd1c47af28fa87638c963286b4d1d558adf49796ba196750eb289897d8d1b44e8244c91d8e2b990755692f5044988f2290b254556e8123e8989dc7d132871b26697d4d5a44c832448fb2a1bd73566feb48f73baa6adb18b3a3f1922640e3f79a391f20723aa86b4ec8b2ac2dcbf9bc6d2344de745)
(k 8 14 0xad10335247450815692246c940e4591c423c72389592c9d55a156149d5222e2611b65920c6da446d8f75bd1c3dd711d4b29f468569c45bcb27528e8d1f423c8311f4727d453e8778b28f3a91a310b220ce20b35d13f453e8ea4d58c6432e8e4189f4d5412dea19346d4087bc6491a3f453e8ea0e45893e12eb16268a9a9645895671113a2a051a11f40cd440d141550242c95423cc47de69f2ad22d904b8e5592b2815692545481508b329c811d5223ccc727c3cd2e4d8754fadc4fa9d1a5fd6344ca5adea9a7ea1da4bcad33545428f1fbc91f48db3450ad18841b8c4f95c7326c656279)))
(br 87
(br 162
(k 8 13 0x30cb7b8b12ac9e4292b75d8cf41a1e892b4c111f43d2f7189183a065591b48d1343c87c1cf75b8a3bdd0f6da645c589564f28c842a450f4cb544891232c9191250aec659773710a56cf491c65ee48c9bc6d0f09167c4db64bd334dd190ab6799663c7e0648d19055a25771f77b243c85528443e5e99a464fd0354e3e8922a20e067921e9919319368b7b02731128cc5444a326caec4651fa390f9bc0cfa41cf71c47d20699206891064fc652ab1)
(br 157
(k 7 13 0xc9193852d28c8f76c9936f1b264d0cd50c9569422846aa8675589412c4c92a899504b120db4649416c899326928ce0423e919471d6329f43c55b95322248ad24d950855cd519648790f369364c913e649ab19589f4265c6525196d8d923e61d2519265566a8ef2866db0e97bdd92912329e85dc64fa26b234851e59923a1985485194f63f59)
(k 8 14 0x11b48d412369195d4561f351de38d0a41eba5dccd4311b71a1e81cbc7197677a6a0cfb3c1c71c96669f90f48e8638c71cd42eea6559c7334fc4b977438fd645049ab25125052a508c9255621ca99464255b264957024dc4fd334dece59c6455e5f3d25f41b6836d3e992244494727ce54c98164cd4449b34113248d37324790b563193e8db33c454cf2ec64d9206779b69b897b3e36c92652225492a6a912656f5f492a6a39d4c99a3e4895a4cb8c9ab1ca9a7aa0a6b37acc4c58ad264a326c9412c4c944919325474bc6cd04449423546a9d5622d28241b685bdb2b11416ca928c9056dc088d8f66da648926aa0a8440e6e46d37168c9465aa4d6c2b13e8c91ee83b3cdb0a0c6db7371b68f132e313d6491b47e92d5488c738c59cdc91b56b34f)))
(br 137
(br 72
(k 6 11 0x1d4558b326cab67b643e945a1ace2fd6719176799864d919304c32fd3e1253aa25195595a13f1f43d6759182598ab5fa645596633cc35191f2062ae3ecf41ca2bbd76c9)
(br 62
(k 6 11 0x10a499b25163eb718e72aac49acc2dd026c851add323ca544f879a2439a6519519034ec9326aa2a257617f190cf2fd77456cac41d4e5448f26ca842c4c1a857663827d623bd42bb31e8a2c632c9)
(k 8 15 0x285191e4c9282395328c9938123238cc79ea836d23e559c75927a50a8623479a64b1bc899a696664d145d9ca3ca322adb26485892ad918e99033adea128c956c99255c09372833323323b682655b1f4cc5dc654107b34e3f350f22cd326099325ac8c10958c8c1256b26ca04599123c9b28d10f5ba6424d6e3659e3657eb117663b268a730a1448956c9924648ca644aa3264957022ae596323667a38e832f0b38cc8eda48c13f323daaf1f04f1ee3f3523e59a6aa0a8ea1c96b259d350d9508bba18cf59c8c2ae066c8d3ab869acd439dcbc4c9b26489aad38b26575bc864c546493c7b55e7b1fa2a1c40e5e08e67566ce4dd0f33e862648aa836d19233a865518e879df455093b40d669b)))
(br 157
(k 7 14 0x4bd192325264291bbc3e91e525424552f48eab072de6a842e928ca64b13270219671c544a962d33e89a92749464c94886ce2479a649fac4539dec9a29354849faa68cae6add153dacc7c83a1e2eddf431ee97a8648c87c6c5b98f210c963cbe6e31e32293210d647c64aa91e50c8dde9b)
(k 8 14 0x13d50d4124a3667aa19e4c946477a82132a49931f3be6a364a49925599e04a6899325499a919a0877a0ebb2338199995a19f49990355e5f6d19e778cf43cef3391f23eef43d0e4ce0e9125ea1ad24d5416ca32649355045053563ef4a0a33953e8639c66acf5412be6a9c733c09231c72fb686ddbc47e326ca9264c6cd538d234f23641c54e0f1b998a7c6e5e5f4264bfbc899a4cd4b192f8d93fada66b71329320677b263e2c458c646da069914354e0e81b646db2647450cb8393f50c6acf53528745918e33557d50c56cfc3255640d8e718c131cbb6acf42accb2ee7a40cbb998ab56e7f4516f5596f639c65e6a6a2cd63e2db9923ea1a7f7d908ab38d5318556ea671ccd412a671d0c91a822ace3998e3a1e664b59)))))
(br 160
(br 87
(br 68
(k 8 15 0x9338ca29263dd1343aec3d8ce5dcac95a267ba7c2a5492ea444bd075d9964549ea2aef32e4e11740d76659ac1ec1fc8b2ea7d52489f44dc9aa4aef34d77431de71996a189895142692668aab12a508c10baa1b687519c6ca9e9da4ea113e49c9f19cbaa93e933ac99a0aabb214952a495a645d906959168ab7145bc927257450de38d6e49c4f323dd1529f7990889a76a299a6b0e3b699b4312f41dc67b9f4a3a3ed208a7d54ac481907aa897947c5947b3c4cd641c6da0f131c74fa188727cb1244facf)
(br 84
(k 8 14 0x3dc67c5cacc94498e35d99f132428da4e20e261c713b28e45b893ab4bb27c5daaccf3482de4e9daec4ce4e4de26a7a769f16e833e9032b483127b3a0e8c96555d195566ebb1b68ba0e77a7e8a44d450d6cf19eab3552315038cfa328db073dd6e41d9ed91de898b735676a794f11e50e044a91336aaccf34856c6c8dced4f166a1c4eda40cef1aa59ced4f28659c4d22664d5accf40a86a394e21bcb7554669acb699b433691349d214bc394fc71adc6f11b4fdc6dacd4fab1)
(k 8 16 0x89cd4669c4679c68d91e7d214679ee4d4728c46d3a91350e2a2376d9ea548aa7a6d94367ab45142098134cf4124713e8678c46d349d424f99484d213e69a2c552a10a6b50c8f126558671ed9e7508f6d91555975221d431d1b3591ba191e695688f1365193e191a47524e89a8a9519a36c85631915a0e45d4884f5b641d9ead27a9519e2693749d1749513b28ab38e7a9134d648c9154f4d22669e99e6d9a55a1566d9a5425953d56446e7a8acec46e7a8ad3d2349107aa8d6a191e38cf73e889956679a4838ce47ac52a25ee32accf48897c4cf71622367d5bc1d42d91a646451d2b244fa35943132af2520e97c6dc653c930c1aa9d4718ea9f19918945b4ab4779c6918a91b34c4ad6f076c8e52b471cac2463647b6cd553846e5ee31a7070951b4d26689f3ebbc3bcd3a39cb0358848c6c4f922db2cdee99)))
(br 102
(k 8 13 0x2ec5493eb3044a4d76ef13e4cafc509664dd254ad195d8958a189aecad778f729e4e4dc5dd162edb2668aa4e5162e244995f897c0cef63b0c8586da9e2e455331970b266f35f82657e4dd2597c0d8eab26e8c8f740982568959df552167b9f48d9ac9b9de8f4c8ad21616647cdde6d915642d8ea2a6f651df155489bd5446d1a549f4a29ac8f44adc5384fc99224a99bbcd6e4bd354cd2128725464a1a3d37205de2a68ba372b23743236b0c94538a9599773713749f32a2c65eeb1)
(br 97
(k 8 13 0x7d1763aa2a9ea5433d075d98ead304a29451d47d588a730483ac52a1072ae0493a2f6d18e8d9f41f4952160f4550892afc83dac399c6934d522d91791f434a3c9ed9d434a8a1dacdb28a71a4d22236639a5452455a4fd072ace32db5316f4558c6485955699b272883b6471a169eda6da20ed925ce530449a6ac7348ab216c728ce520ed93e8db1c66aa4d354892b46449eaa95c1e8a990c79e9076c8e390855aa6a2c5d3f28aa9a7aa1a26ef176aa8a3b1c1e663666a2c73d156639c765083a3cab38d22d992d649991934cc73662e4ac5bcce0e594d99f91727aef1b3079d9074fcaac5eb25953d454508e348b669f49)
(br 137
(br 72
(k 5 9 0x8b98f1e655d8dde1551b67aec27cab2f8923a9161d48b49686bf16540d9eb3)
(k 8 15 0x13e79aa4992c47799e4f8e233e9a8589f4ccafcd6f26b0955d8b72ecb12b4b256d33267795346393f0b35d9c3bc9744871a2b451a55253cc725db2a126a2fcaa15abbac9334dedb431b669acc34c79c6d6e3656611926492752ba34933153652a13ed3126225194faec38ccf3cd6e17cb722ddea3588c733251a2426ee332cf35bb65424dce331c55a6e638c74dd6e32d03365c65099c71a2a6c96251d2b3cd131b041b64a15b9664d5633f13e5588d5b8b758a2d527d1764f91536499112699466cac445aa4fa2dc6399e6b176549f6ce664a33049918ed92a5421e6bf33e8617e4fa6467aa5669b09f5d9466383e8d659aec8599ec728c33cbf5d9462accf63e1c4548954899285b375338639b295284aa31cbf3bd1633cc728cd99f8cb11279996bb1e6d928b1560897d14c71624aaada687))
(k 8 14 0xdb09f5d88124d62f725eb710b5b956c70b15d847c6666ef11a29d2a5155a58856aecc131ed227a8127a952b6b242d3d455571764554e58cec53a8433e7a58c0d522c47298251a9d322acb725c538f75892abb0da1555951582a320650aa5122ac5b94ef30b733e6f0b14359bdd076c8ad2ccacadcaa8d62ee86a716e4adaaa292b496c24ee6ef70b15dbbc5598e104695664a95899b649922455aa66f0b18f03115548ad51b6d3608121cab9429f6d881b6cf3559aa3650367aec819aa42d6b3655640db6bf14e4f956102852b25650303678a16dacd2327)))))
(br 164
(br 102
(br 97
(k 7 12 0xa2c644cd3e55af26916679232464f22ca4d62a8f07f1d62a9f25e8fa4cd2ad1356c9153c856ccd1f24b652224cd3f4eed641cef9a90349c54d21a51aa10ba3c834c7c3487325b28f340db21e4750deb59269a9a62a91126494755e5c616f451d5798f88dd1479cd5b22dc3647610ae69f9245cec69fe64114f24d4d236d162a99)
(k 8 14 0x59c7c49576ef14659afc24c812f26ccd63e10a2ed02d917e899292b88899a26429f1a656851c7d7e990445c6a3cad33b28871529f0f227ec69d9d4992062a4cc8da2f37bc8912b4b2a845095a49464509594ed4546a2576124850873a9e434a8421e87bfad2456a6a926612c775a5537b937257995162a995789bc552546c92a6f0f26f1759b6c6594747d8e09fd8e8e9793f9d8992855f1f718972bdb654cb2d8d451595163ebf7992b38c9bd1d335648a92fbc91fb2d144fe2b3b83aac085ee3ccf23cd0a236799e485224ba3ccf718565236894550210a6112f3c9d447eca8aa055a3cc7d0c27906544975523cc3ce3e1567d47e569ba4a34c92bccaf651a679a7c69cbd3231cb94448fd1579232610f24c9d428b1f79b64154759aa4218465a2a251ab7))
(br 97
(br 162
(k 8 13 0x38c72831c88e665c7c5d9cb331895c6a69f8b8d4e665a483e848b9668fa37899d8b915a5c942489a4c92666b152a634e2e33e67c7c8fa0f1b176acc5e6a13ea7c7ce397de45f52616691ac99f5b99256d3b9f82ed265bc1d1915a499921dd6f1f1a65657717998ef45c7f166a70b353ccc778fe3bd07538c781c7c8ba1e8faec87a7ee395893324b745d0f97d9416f1f798acc7dc654d594fc5dced2f4ae0ed9077c5e662ce562fc4eefeabd6477a4cc91de3bb3eb78f8b746d1743e5f3d)
(br 157
(k 7 12 0x91539271f42c5cccce3156ada66245c675069aace3488395ca336518e8ba7e87895b1ce31465dc6c63d4e0f152d64996e2a6912e64a234952463212b0f45e6ad918e5b856db4879de8ba445a60477a45aab088f21eb30d2979571f2d2c0d9d733d)
(k 8 15 0x859c654d1722ebb28cd38a883aed0b38eca45db32b21e1c6b7d954d1de5f99e6492753838d33662f331a62de71c7d33496ca173256ccfc779339f95353446cd53ba4428cd94396e63ae63f3d2ae5ba16604b97185c91e872dca5b1e1e4ad337786998e7327e2f352ca264b96c8d5243791674660e1e48ca463e8bd94d9998d99f85ca7e77a2f3327e38cc70adabd4f32245aa1e43c8aa42a44ad5cc7e7a14bb7ac31716f172bb998b9abc7e6b590d342ce395925466664cd4b9792f2c6a5cd6f25955323e31ca3509672b2eeb5cfc6394623da7358a9332d72b4bc38e3e2e657356c8c70b59926dc6ce3488b47190b4791b52d0b38e3e214e531d66b93567b4f)))
(br 92
(br 162
(br 70
(k 6 10 0x811c693176d5176599c6cf26a49902ab15a2ccab95869d953b79adc2dcab6c8ab2dd534ee7a2a4834acbb16f5544c6c27697ade7a44c3c6a8d35b95717342122bb9e89de85b319)
(br 86
(k 6 10 0x2eec49ec8d9ef2f135bb93b4d7124faa71526a45e6e46e5f790f74dd2b8c85bcec5bcac4ed2b37ab3a126695a7f718f8ab8bd94ad9c6bc91b4bece4cd1b4bd1e0f3959c66f4fca35663f3d)
(k 8 16 0x519e48fa2a910f35da2427c2dcc2b29b37156469324f23243268647312ac8b733ca2348b764c7c33c8a648d26b44965455220f62ad465bc7c778a38f9ac6999f432ca8aacd020af40d12491128a8f48ca2e8aa453265055245022acd25ad3bd093bc4a6a0f697e84c219e7bec5355651517669a06625e68d8d38be851245c33de677cd4838ab45ddf2f25e8bcdef22eccf3dd91257151de33e06324b7798f3b8c7c95ae317b2879a7c7b9e6679146785bc7de6816c9f42edee7781a4818fa36930d32cdee8797e9979837914379a4816790f1657992f04e249e88230dc55935479a04879e64ac8fbceca43e5e995b8bb2cccf40c2bd76ef14643d1b5dbcd9285)))
(br 157
(k 7 13 0x3dcef1c659a6424b214ccd95953d5d9669f0b2a7aef13e2162a9ebdd765984c90b155953d63b2456de647d2f718aab8ca6121adc2c8d1a72f439de1a68f2cd1f30eada5f679eadc58d2b51cb711f5da56e38a87bc56ca2dc8fb8cf33be7ad50b74fcaf8fa0e69845e8e8fa25654f5deab)
(k 8 15 0x7d2344d4440651f552468e6428bcdd350cf8397754c9f8f89f778a9bccb3aaa8fb8d039b8d33ce7e0aa42c8479888a945e6a614bdaaeaeb1671d0d352869af264a89216a984fc7d672ccba4282bcba42b3c8fa2eaba183ceaf1f45e6ad91ee1c8f2548919b9378b9334463e47cf714b8fa2f4392d94999334d62e267672ce4a5ac54aac81a66bb42d651a610e59c0ce342d9e5ba34b395d7196ed50f3b58c9458cf5da168535e9f8e3deacaad8fcf497a32594d9928d34192f71867c0cd32229abccfa42c51952679714652b2cb5b5bbccc590fada5629c992dde6d328e799aa2454767b8e3e18e67c6d0326a215b22a57e3649aa6ea95bbcc878b7265e6d347890cdc79897adc9f33e4a9ab649ba668892b4fd3392d94799924c9224088343cf333cc9428f3469ab3d12baf92bb2aa69ac55674f)))
(br 87
(br 162
(k 8 14 0x16b5dc19ebb9bd7c2dccf2aeee58f1250d334fcd44895627efe5dc7b3549f3b8772454641d1b47d35b4cec6d9566046de26765c6669ad4c41cefa9850d9f179b91f45d1b9a97b2ac4d97de48ca2e2dd0341c83c6467c5e6e2dcdb4ed531ef191b65bc3d1795a5e156931dec919f59256b78fd945da067791b45cb4946a9cadb645d1b1df1f5589f1ec8ba3f654bd6e45c7193f81c7d9e8919ed9176779562259e2856e6a834aa4349437132447cd24ca450a2367ba1eb7142db4a91b23695b6c21552508f24cadc77b255b3d)
(k 7 13 0x11b32c8dadc1676d246569fa66bc933b2899e05592467ad526638e364fc8d9173d81b3cbcaca1231b9eb6c4788f40dde41d96638d32327b18e9ba7d654bd6e22a9ee249f26f6521f536d97f1dc9fdb49920671a845da441f56d176918ad943a992624c9c0ab248cf5aa1265dc5c2a4a15db8c63c0c7193f8fa7aef2ca8ac1d573b))
(k 5 10 0xd925ea321ecb324859aa64956c725e4992f2b697a8aa12b56e1cc8f31d926aaec8ba1eb3)))))
(br 144
(br 172
(k 8 14 0x222579745ca345ca14144693c961388691c6ea586faad1de7b8e3069bae7471e163e1755e47d4f4dc85aa74381a440d28cb351a15e7915e85079579044792642a322cb355a15e794a830eab1f09b5d9573b0e39ba0e8fabc32afb191e481a3e2ccab1eeaf9db2522071abd22791aa56b27427510b5596e50d866a8a3b34a3906b9468652347d49ccd0bba3906af548af49d2a1fc9342cf71ca792148d2862bcb99b8799aaeabeab49a06966a346690a3692730cb23cab4348f2953ade442d562667bcdd361e63cd571f157034893754c6da4492a6e761a44ce6e9f54c478db2ddc74f23e3d93ea9ced5e3243cc8a40d92444e3b391c7993e27c8a64c7c928c98f9ac1e89f3395e27cfe2ce8fa449a88974719a63dd9247de64456e7d03d974696796e8513e5d9068d5c811e5cc7d3ef306242add9a89)
(br 167
(k 8 14 0x41d0b16e36f1a448b748d632b26e9197997aa763172605271b65bb34819a6b9bc8cf444334b995a4e9dac6d347322b488aabd1248d5351c779ef3bc690b3dcef58b2422592162b926e54e6649cb9a3b270227f535ac71858b8e3e7ba172f1aa97a4e5c99b47b48b92bcdb25ea1b0cd51731128e47e663366eb13023e8d4cbd8631e4e2a59a3bd375cee4a3a5e9be56f355058e2591ae8b9aa90758c5cd1c6190b3bd737515e6199a3bd7355bccd461a4eca8b11627d1636d127a3a869f8b19d9a6d249c57e54cd13f578af9d99b690f75799b894486a9a451e06ab90356e76b113750dc7115c90b07f5793b48972f71b681a4e5ca774764d84b4891648ef41d1233cc930cc4a4581192b93371a254699527d15264e04718e33e9194adb446ae45cac2469193ab35634d)
(br 157
(k 8 14 0xafab7a92a4c962468464a24adac64a2c458e1591a1da4c6ac69598547d254ac2bd63a9548f7244c326c50dee77a06af6484687ddcac4215de27deec90b1d4993811aa1e71f64e457262c7bd9cb31ef2531657a4a3272251f0b1f322324b1c28ef668b11eec95cadb43b4d74648308913ccb727d12b90cdd0b1369327221aa30912b932458db65618dc8ae569a18b90bb38d7248e344692a489d466adac4ad2b18cd3471a4a3de6e59cb31632531a236af45d272da66bbd6343b486144488a2459a4a9b8ef1ee93a2f69a1ac57250d2b494a71e681ac4a3d6ca18af244b956e6ef742d9361)
(br 102
(k 7 12 0xb1ccae44dd7220eb144de4bc9622c55207d235deb15c85896f79625135d3123a8b9332c4c6562625134d20e20eb15e58944d842a73faa93f4be9a38d5349477d0e6b690c74dc58d4eba16244de43496369162b9aa88f31c892e6c2625a11d4892c25c956b1a6c9ccc9434def2b494b50cc4cdeba2248c8eab1a68892869bae6c36d)
(k 8 17 0x2c4184b13269b332574b0bbaaf1f43a0e4962f432d22c69ab0cfc4f99692979a1cd4a3b1a8a8579d4579b47d588a5a8f815687323c3eaad120ab579d5151b689488892c41f7428a87d58b255254d4b50d4726c1c962af15326caf9b98e7926ed0a26f254d3f52c9593657d1ed251c79d5ca3af244c0caf1e7115c85e6beab9811b779a9cdc91a5e5a579a9d0c5498ec3885aecc7b190b60d2c302c95a5aaa996962d6f54d56638f340d7347ae892a3e51edeab2deb931c83a4b53179aacde6a29683a4aa19951f56d3cda44389b15647abcd2b68fa52d228914748891c6885aad372168f44836e5495e049fa876d1f562c91434deae28eb3d0d5e88a6ab9b08911723ae84c0919488aa985112bd738d12247d72890a93e8a9c08ab1f4548fa95b688d5cac69b27)))))
(br 172
(br 136
(k 7 13 0x54d4f24f4750cabb0ab6aeb370e38f947b38e3a1943bc84da64ad3ae344ce8e306862b47915ec19bd9461846ae54f51c5399eefae8a79fac69b95721c38f16af932b918353f165bd32c313b2edde57456d5dc6af8f82af326ab0c176852b5e616ea37190f69ae48793e5d8e356abe673d0af8f9272dcdb4688fb8c93bbc3be46998ef8fa4f9b4f88fa2f332f26cc9eee1c6a1b6499cf5874d)
(br 140
(br 178
(k 8 15 0x1d5325691a3104d95e19569b42084d4f5723e8b90096723432851ee1de4bb948b898f74d8ad58c5bbdce55c8bb395533541b4855d906729a55e234ad15f4535456ae67aa913b8f8bb3dcb7a9d8355e4f6907d5b95e4f5523944f9e6729353d5c8b3a9cab95e8fb3d5a791ee3554e4d93b40c7995b1f5c8ad5785dccc56c7d86c134a2e45dc9d132be6e674d2d9d4347f1e394f7438f76487d28e4df72d2d9c9995e61a4e9d93bc2c7f021767b9c743326cea8650e6e9d9f49da4e6193b57c7fa231a71d0c40d1471cef2245c79a8f6734b8b2c6b315e4ee4e61c7c428d2468799748d1686dc9d1340f0464f4ac295dc4f44a99c645d661751ec58e38fe467a33b456958d1c82eedea9c9d130ca33d56479c6af0bb33ea671b0cea91)
(k 8 14 0x5799ac5b0a2973f4ed47bf93b49ccdad8d5a7c7c40e7e51e662ece39d8cf3dcc5ab6335c71f1666f672764cd3bbe899df55627d779b9aa2349915e9da45c7431334c830cf269264306677d26775568c1468ad24e952344a91ac11e67291a1a52a3355a791cde42bccd5f459a868ff44aee066e4ed3362c9fa776f23e27d7667cdd562643ca54578695d966917189f408c16a9811aa4cb05691c66a9e7422869babccd2669baeb8128ec12a691a4e2be6e79bc9d44cef2a196623eaba1c9b23e919382ee4e9114e9b9d860b548199e5da4699881d8e3f4561871a44ad0ab38d2231d5a2d1524cb5472992312693252256d155e5a48fb0481062790cf1ecc381a4e9113e48aa42a4bad51c654dee8513e488ef3dd768d1ee79b16b3a86267733dc5d9169d96ef38fab5733d))
(br 154
(k 7 13 0x3dce32b73f2e6add4c79d3c719d1206a7851e63ce9a3ce9e1867b60cd3a9de4a9d54488f32a8b3a24992a43cd7255aa6912e87930457a64a92a691328b0aa655a44eb250af2e4a9e14668e35cde5558f8e354e4b430799c6b9409124c861aa6f348952246e34692b3d0bb2cd3e49853bcce355855d3f85a1eb92bd9e43cc18caabc2ce35bcdc718a2b4c57b8d86244a9c3d9e2ed6e25c61adde713)
(br 158
(k 7 13 0x30c5ca9ea39ef5d514b0a8e7bd8c2a5163ced655cfc57ace59a2f3716523556618cf878b948d13799ef272ceb5a9a3cd0f938a1c3c61dc62e2ce273309dae53e3cc57b8d561472ed7279d9c63a6ea9c3d9e2e4af5b855aa663899245c7991224690aaf88599ae44ed225dd15871f0bb449020f5322e5523cc79aac87ac6c348855a4440a64a936834902aeb2ab90b730d72211e661a450b25)
(k 8 13 0x40c5c9c74f1c6559e630cb92bd9f532c6aa927799675b9573b2a68faaa2a655ccecf4713e3cd1e4ed6681a2e33cf3a989f2ac93b3cb7b3cdc4f8b938d86206b397440a155310a93cdd9e54d034dd1749ccf55d0c918c393927a18b396f2718733898b18669876779cccb3c9c55ab73f1c622640dc52216e61ccd3b5d87b6257730c67d4de7910a9a465baee6651e4f792067b8b771927334c379d563e3cc57c8d2744d0359d1722f615566f45)))))
(br 136
(br 166
(k 8 15 0x2ecc118233e4e872769b27e305124c9422e8ca4a90aaf09a58b0c578d9619f4b894f2672726693e4571d8933646ea55d3330c12ab1a399e6cc9f3215550e8f2728f3bb4db43e9821047d4a88fe64bc8c3cc9a4a3937cc9b27d4c92b28f2723f3bb4881abc579f49964e04468fa29d0a1268d2258217e7d234855d83e90ab729cbf518c7156af23ea313b224493e91a42aedde1df3b177136988558c47f02b0cec8f979c095dd8d3dc6b923e14eb128e99aae065e48fa6eb72fde628e6383aac53f1f719b6cd)
(br 170
(k 7 13 0x19f0338cef14b4fd436dc9c38d5f3b27638cefa796da1b0c779c620c692644c902b733cc9428c11e55ab90afc48c9c09815841828d216ba46eae20e97895c92f0c0ced73b9b186cb0c6cabc6c99381236a5a2aae92f47f62304d9c89c96e7025754b47d2fb8842d7581c4ae69f3d1de87a2e8d89b938bcb5269133811f5863653d1c74f27aa3ced27578249639e8d338db3811de7183cac4893ed757335)
(br 154
(k 8 11 0x1895e51238db2951125093224f792c2bcda55a624b0da4b4de52a690894a8b0da4d3a911a3cc691052a4ac54d4b899a6d2648c95a4aea7a576f2b49a533810b14495d4c8892c59252c61d8c64b0ab0cec3bcdb5d94727b49f48fa6e2bd1353e86235b251d2b1c71f161b1a2743b49793235d30ac8da532cd14fce94fc495b54d4fc894b54c719df4fbc9632974f9e94f29f3d60479a8e4f543b1a4e2b6f3a7de4c0e46ba20489235a90fa4960479b0867d3ca794faede4c0981b1981a7cf6e2b9)
(k 8 14 0x23ebce4ce322c57a8422582589425528e4cc59bca865992f45cc750db4166f22663e59e04698925e4aeaa71f71846de51f2cd6e1268518e8d2b516b9171584d22dcc733cefb691f2cf0231c27e3ee322cbc94b8f966b75c9192f2b09a440e5f6d1de55e3f8113fc58854c90699ae587631b252f122cc77d9f022e4c91b264e041668d0d2855c99389ae8c9286b3966b9b0cec597120de44abc8a956f220cdb44c609b2afb89033bdb1304d924699c4c91a5ec31926ce44649b371296d891b4bebb89b68a1db5650ef3c8b7206cf3bd5e14e8f9e58e1e685235b23cd837921e79e247191f638ef578811e685235b23cd83715c86394660ae4519829d8cf99a3ec323e38d1e59abf034f))))
(br 166
(br 72
(k 7 11 0x559136793d619a46da8a89a0444d63c6a7ac91c63cdb22569fa77a9c6a7a1748d1b2750938fe34366466dd953de898d22e89a76a2d953de0e249d85599e816c87bcfd3bc6864c9c65e4e49ec74324eabcbd3bb28c5db67b9122644c8d91eaf236c3a799b71)
(br 102
(k 6 10 0x156e31eeb116e819c6d91c695a0c50c11514b93e90a246c32ac7badcdb46aec468188f28d264ea256f7127918de7558a7c40d1f58943b496d49d2fbc8468eab15a579d092b15e34d6e55cbee347)
(br 162
(k 7 12 0x21569624899860cf409b791624421e43ca64c11326089439d483e90b9164d940c7320d2bb28eafb48c333cd32bcf224c8f26c81a76a33093b2bd520c2a32eca9468a90c52ab134abe8852548dc48afcc83d25769627421e6b92a41c56240a54850810e7522ca3722d904f9925dabe6e1b62befebb38237946f33243dd0e4d90357d1e4f79)
(k 8 13 0x59c4fec6c3081de646264952a78247f632723e2bd1f4f0d92c6d33b27e28f030ca95abc40b664e1b2af30e9e1b3699d9f459eae4f55e38c71a569fa869eb0ec628cbb3bc5dc1c4dd2b50db24f54351e3e47eaef39393f6c57527a366ea2346ca171b890d35d9e7699d8f74f479f44959e63cf63692c64f99249d5779e4450d3faeadf71a7ae49d8f3a78c334e51a7f274ecaba069d969d0aca4edb27d27645e4e8fc589bc4cb4ced4f2deb1aae3653b8d9bc9e9b33fb38812645d19485162408b44ed627d1e6b95993753cbf86f28de664969a3c9ef36d))))
(br 158
(br 72
(k 8 12 0x4093264d74409923248dacd1e264c9c5db438f4a3de8a1d5b91c90264d94b3a3e58d6649d132fc55abc47a3ec3348bf12745d66db23eab23ec34c9132bcb2974779ee852ba1beca7564e04a2a266e4722ed4544c6db0cd230d1316742d159399192c594b53d6619381b38f336d1323f4fae864c7c4c88564a3cb3a285f93b49f6ef3226a291f32702577239b23eb3dfecb8906791b57d0cb389847abc458c9b3ae69f71)
(br 92
(k 7 12 0x2043494f44ee229f710c2608f3651465593f6940860d948fda532549741a47962d1e2bd3b1ac9d95e8fb39652068d9e69dda5718f8a3da571a1ab43da5e2ccbf4c9aa15b1f23d432cd8651c7ba0cad0ae61bcd6e16693a9ef764a144592e608993ce8e4187193c79d5ca74f92522d1318763043450efb4ced761e4a92155a8d)
(k 8 15 0x9f11735de5432cc48d2f1aef2a184115545598ccd75792f2b3903598f347db459aeeb5a7647956638c16ae04729b6779ee3956779d164e8725ea19662ce31ef26b28b4309979a3cb3938b4d9d43162a28aa34a3cb39da6cb1ae2ae8bb3486962c34de4b315a6ab3367b6834a5460a3434a64adc08a331c71a7c4a932e510a46aecc91925bbcc77a7f63a2b0c1e55a5888559cb312a1d53247ca92650b8120827ca29528e4fac4aa12a42d758929f7129e5c6c7792e25c5895a56722661de4d64ed1f6d13e3690a47cab9ac61a3d2a4c86b47c8f56e04d259c832c6a3a7c54962bb1524cb94c91326485f59d3b34ab68aaf)))
(br 162
(br 88
(k 8 15 0xcd5b55d5f44ed7d5b55d1167bd957654c95d953b5187d2359a6116d57449f53653e9655751a5752ad90afb28f338cfa4a95d46aa459d43668cd3687919a6d569a92b52a59c3e8da4a881255b3a1b69a91e4a924e579b4ad1868db2899a4f5f2675324f65ba8af2d6bbf05b10facd2349511f164c93692b7d6543691b65aee643bd8657a2e326a626ccd09f38992afa38bb192af50e4659d173344f992af9b8bb3cc3695ac90af479574793de43ccbca3f4793857a26b730c7bd4c2be3eb3d1c69c5e5663d6b2b6b751c8385dc7cad27ddfa123f6523e77df6776915a4f9e6648a9ae4c32bc2bcfb9d31e438b7b19938b0f238db2b39589f2b52b3267e3346695e790f33e91a4ab666e1e458cde45d6f690f33e91a4ab667789)
(br 188
(k 7 12 0xc972abc326ca3bd2354c5d992b1c5d865dd6b1526095a64d942b4d26a93264d4c6a93264d1d5e51d9b332ee2ef17b58c9246b5992e52d66d992f3a98696246d8a2d0aa446b0479a6456932c9b286d95669264c187253e55a11e681a264d89957d968f271a1264c9b2a8e28681a26264c94dd964e5ad771326090356d951717f5aeca1c9b347578bbd1d9b37)
(br 178
(br 200
(k 7 15 0xaf7be2c324993e8993250a6a91a6190357c7c8bacc7ba2f671ee8b8f71e6d391d0c959025fcf39196e19657bdccf6d8bb15aa715ecf10e57922f764c9c26cb9173134086dcada3382d3e3cd3d9f423049192625182394c8cf47cb3ae6ef3dd93330e38f9de81a2e36cc9a98b3326cf3b)
(k 8 14 0xb3175959871f2b69baeab5f04bfa9e9d96d93859b94c13dc81abe6e62d1f1446da04c99587b9871f20ecbcdcc59668fd3c59db477a71e63dd1795a763cce39b91e1c72b4ed2730ca7a6e64abe3e5d56b599bc6487ba64813e91e3dd663245bc9cc32be3ea308f47cde5b74e23485394729b2a9244ade099d50c912b450d5a51e88910ef26a2ac0ae448973134083907240b97422b5152e6cea87d10fa42e85939922e45d4f674fa62d6353c71a06c32a6af8f94f45d6633a7d1925ba3c245925bc7c7b9b681ace4e32481a2e8f10338d7257c7c609038a8726cace6e192ce9f48f2cc71af6a9a2f1f9de24079a656f1f2cd435c8993555e6194f29eb98cf3dd1524ea5931e6a3a2c8bade4e49c5bc7e7769))
(k 8 17 0x4f90a5692a489a4a395395a644ed3e6aa0442b244ee8e54cc3958f764df4a797fad8913e91e4ad662a72bb3e54bba76204c966d63afe445687d214a915d6078a952b4d2214ad648beae48fa4d0340e6493856aacc327e762b4954093b49d33692deb58c9ada96abac631659caea658ebe34d0341e7789312d49922cf99b697b2ef6730eb3d5f0213240ceed22ac8726ccd13633c9b336ee217127b0952148a64b0c609524ab54c0821206d28d30e846051a48d475ac93277955f4e885b21d37c0aea31e43ac75d5d72a21495bee64938ab9dda4d227c53966cf1363d87d4f91ab712a46aad023cc3e90a4ab0c95a8e79ddc2da7d2a485288b940a7c40aeac0a37420f34f8d2229f4852448f88a951563796e1af162dcfa47a3712d9))))
(k 7 10 0x14759cccae223f5223c9bd9f0269127a9a8e52c9d9aece58c93ac7695c6861e4409748d24e85598409748d1928547ae4899026496723c99207023272249c64d2f1253ee29129eaf9995c68e204852a423cd240a45b20d38114f57a4e61a4459a860e51a2dcc942ae6ca23c46ba2cd2e5635d))))))))))),
    (br 96
(br 132
(br 155
(k 7 12 0x28cb32ec59a6449d0b4ed7665a7c90a2e858c74fd218da4c2af55908f7ae952d51555bd8139a4e668a9a7ee73dceb3bd022eceb32c59b9cefae8eb166f7176ef9089f0af44a3250aed52ab13d958afa3857aa576574aec5d3f485ae73899aeddeb7)
(br 158
(k 8 15 0x153c8d54b1a36abd848daa694e044a5336d96e888b7d85531ee77d2e565b5611df69606c624c695696924f81a3849ad6c32dc4ae366053a949444ae3694a64619616da352a50cb335d670d75bcac73d4c889ceef40eb42dc65aaedb93850c9f021ee7789a7304d6dc9ede0f75bcac7bd9d53222ef4a86da746dc6c2864ec754cb224ee706dc9ec262d5544a32ab2ce778d995add03990c730c63adc7b9deab9588ddbc59a16b1aac8594ec793855bdcef42ca3c6c5f9de63c9e5246d6f2ac5ad8651d6e73b1e5f5d0c746e560f489286523bd55126bb27cad51dce3bd550cf4725299a5e9f2ec7ba1677cad5612657d941851a2ea856ea9)
(k 8 16 0xc54cd471475b94756d3317e57aedb7171262c3292744fb1d4227e762bb29514c7578af6a890d54b32ba4a55251c9390a855626d3b24c5993643a84af5bbdc3352627449946c7508c76188124d475584ed848924d3b136439b66ba856f0b1269d8a957844aceaf22e63a853b6d9861432914244b145cd2669d1c5095e7b97f335bbac3167608962aad5e4a4c72ba90952ab5092939cb7a78e730cad8bb29e8e94aae86ef24e5b65e42cbb3646dc9d2fa38932853b4beb646cd51966cd1667130af95a4e9789f0cd49d8cad998ab54d4524254db454d9497bdc9d9964bdcf5b5d95d2ba54d958a1eeb72ac99b9db259cef1b7ad11b57aa4579cf5d514c0aba54db68f19)))
(br 172
(br 146
(k 7 13 0x36cc32dc2b5ce6196e30cb7cdb5cc08bb366eacedfc9baa6b084c9b3955d59d55917619572bd6f6355456ea656ed25bc85d4463adef715331dce3ad272bd565bd1f2a2b67bde6aa2acc75450b3436f1535dd1eeb210d79b8cd364a9967222a6bb2af6f40cb1adea9c9c6da06af0db2de6ea9b3436ea7134494758cc598a6b8c518a893672ab2d5ec3990bba992755e6e3344faaa8315f470cabb5596ea9)
(br 154
(k 6 8 0x1611b37918eb0cf457c1c4487ba26aa39cef1ef37bcc8499a9e83a87152aa6b97f5560e2bdde2ecd99bc5c938ab2de2e24caf4c9616189faae6713)
(br 144
(k 7 13 0x7ba07951735fea6c598e736df752a6b798f5d1eecedb42a5aa50d5663bbcaa9ae618d529f6f54cd730dceab8c3658939873350d5f071eee68eb13b53bdc8195e6bd1f3a32d0316eaf1ef2735ef20a940ccb7599a2068957ccd5b1ce57bdeaa1d666ab6a8aecc514e24ca748952f7b6866aecf3544739974726653bdc3ce667bdb6bb37)
(k 8 13 0xb0d1ccaacab79aa5858f3d2c34327ea9c1cb39478996783859aacd531e7aa1d747ba8e628efa794742e263dcd5a18af838d50a74f95ac79eaa4a1a0e584c79eb9459d3f5388998a7bd5d3f54845aecc529eba3dc81c2cd910744d7662a168b1ee859b29918e5bd4f2ae069fa9e4e0a95d9b34528e6c8eb35e7b5d4fe2f370cb899d641d8641d13c88af45477c9c559ab13448ef28644e6f8d2ce44d179ba8763286466ceb6d1c9ba86f3ae8f31e6a395b2715b17286cd19a9da4e8ba2a9b18a31507938db2acb78b90750d3d8aabc4d9d62ad4557c4d5224ca2a9c9b276a2abcc32f2aa93b4d95e61c5c838595e66e20f793668aa9c9dcb33))))
(br 162
(br 155
(k 7 12 0x2b49112665a044ad174e922593322c55e95057a34812557653b94246ca4fcef45cb358d746595e4aaba4d46bb3a952b67ba175dc49173bc8b9de951265799735bca24194812573a45ef245d152c5556248a96319ae88caf2a72c5ca625799aa644ed361262b54265ccc85a2f477590b4cc65d1e261de9f3ccad668bb22649d1c2edb622ebb759ce77ccd5ea9091938f32168baddae3ce2627699b9d5ed9)
(br 137
(k 6 9 0xbcb32955744550bc4935256f28915e9d94756cd3691429da6634cc78a9629913b45932ad8b125ebba393b858a11d6af4eccb99aa4156d332e2e2fd17598b72ad8ed9)
(k 8 13 0xb0c6d174ec2f3174c9b246c9b2aa8aa36af54ccc53e2f2f14f6d98f2905bb9666a9986366aa54cc3a7ac32716629d4236c996b93f6199a1b2a135cb3579473650793889266a3a6427c9b334af99a8ea91ae35cafce8b3b0b662e28589224a9186d931e3357e2867ea7e7412ad9aeae36d0c36c9136185cac8a857a24a98bbbc5899a2c752335221af65604ad245024cc6bacf2b2c84af02b0d9c6195e48acc2be6651e4f79093619796a4ad2455f994a8cb24e4babc99a4c799024a922d92ce479ae59a9c2cc5111e614692a35d02bb72907196579b3271962cd5eb29626ccac56d1e2c6afb38bb59cceba16723cb314e59cec9332e66eb2769b11e3acd645566af15aa3b355319)))
(br 72
(br 76
(k 6 11 0x811b4e50da39cca62b125746d395b3910ba1744d27a066185d6b892b9d034464e40c938995d39535c4964164da134491643aa046dae8af0ab9ba36a724dcb19)
(k 8 16 0x9326a88926530da329622acea46cab2e9aa6f093739e649d566aa9c46d279e8ab24eb636c93859274f50744e2a8b15a3293a2b49d588ba14ebb40c73b5c818ee22d255d5cf2744c928de39d1653eb50209d93a26812343794e392245909e29d762bd1139e4e5d62666e64da0de53aacc3126512c449a2a58a34838de458b18b92753a0432964559ce4998a236891656233527539b6ba6346d8ab4989336f7b7514e36c6bd1dceab8db578eb49d74ad9ef4d33b6d90840d119395e89ac42e902db236b0b0d2a45c932669ea8ea772c644991b42d0e4ad0b2be9e9d8879389f15e89a4de6286929ee79c9d13588739ef2744d565bc378ab2edad1113a93125e88959d45d50cd586d9))
(br 102
(k 8 13 0x16f2f35324b6110246af218d92a0571576c2574176da46c849590b9ba4a6d50ca43897566521568b1162311b4a6c851b192525d49bd946db1355cc895ca495c6d532a249c49aa8b71b66f22ca7b6cde4224e92d85532da5459992ca50226eb716e8d06f2dceab103a93e6d4866f892168c8a722e57292a654e8689da6ba54d1b32a65555dccdc555619be25699aa24448622291a2243be5222c64ea216494a494d7492a2695e64da28da9645024dd81455895a49baaa29e4ac8e64819aa644d6a6948859eedb4d4b79b88caad2920689cdc94a6e67a384fe3690cdde62dcf31429f1199baac999ee79c6c8cad35316d4492550ca656112811428c9128d16e4945bccca6464de539b5060a79bb9d5aa9)
(br 52
(br 182
(k 7 11 0xa11bc8b29c99089538499bca756824e432950932d714744485b6e4e24d6b44490b6e769b0a15c450aa436e4e6bd76365762229c498db24d1653ca494a773390abc4a55a50932c3236b098e408d924e97da6bab8893142bb2c55313)
(br 192
(k 8 15 0xc36752511a369ca9925693b3a92da456b3a9286ba9c6d0cb5d3953249d9d1b73d49492a4e8726f1354889a049d33a92da4575355f94e99ec9644c9274cd254e95a31cef0db4cd299ea4bad3689ba748d042368c33a8ba148b232a649eda66a4dd29729374a51b4942b48726caf9ea4b2724e8dd3c8d8bb5596279c4d53791673167ace93592881574e5949132bc4da269d18a6527a9498a5d2b552712568da4a53d5e24adb39c4e9072eaae4e4f59d237a99d9373cc77aae261d55d14e6d3943a8bb354c89da4ea925663af2929b652a1)
(br 212
(k 8 13 0x49472d94628da46d74ae9c48ab5a2048daed84908da72de4574daa11d6898938d749e0f55496423bcdb6b449cafaac84da59495a0e36d2b3bec236c939ed7652126195b75dc4a249596141d13aea9a44c97a771b18a408dbcc9133ccc3aec9e7a5bd9914fb7dc64b6914e589422ab271ccb2ad3ad368af35cc344c83a269be745cd6bccd56ba555ca9926e90a3692a9e2aa92b6d47938af32d038991b1273720640dd68726f132c82d2269d18a6527a62a2a5d2b4e226f174ac55c6caf28e2caae9bc8b6dc9c24d566dcec45c4d42a9)
(k 8 16 0x13518f295a4d685d9a9ca990ba24d2744cda53d130758a24e57a264f913339b4899746aa90da909ca268a91aa3494854cf726b3a4aad24e8992744cd9227694e9695686d2069aa753213b6911346d7e53a67b2591132ca6dcc86de4c9bd9c2acba4ea2e6a59d4f1d66bcde4259c8b274b1e6459056bad13cc9b46c89f234c5c4a535d0ef62d967a51c6b4b1cd521bc963b4bac9da6c2acb1bcc4c9aa42af929355742bd1b21ce820edb939ae49455a2d6789e6459f335d08b939af21aaa249ba429295e18edb24a83a7aab93a763cc2eaae2635a4da262ad5e6d0da2ac84aae25121b48d17532171929b55d48652a115e899122cb794f525948ef44d9d11a62c96d271332b78adba97536856aab991b55dc48451b4811de9bd76522078f51c44cd5b224b990da4096256cd489d76d361))))
(br 182
(k 8 13 0x2bab117641d6235d4e8108996444d0e6b937195850250b6435cb0bac9b409715743ac8543292de49ea6b0a522c31936465ca502126578628885d509bc579262bc62889428b90818a22453549fa4262489da4d9819de75053ca58973969818db57a226c996ba8914264c8b59e322b4a190845a1d0332ca193919143290ad75a1c83a6e7615a2e9c4284de539b4228a12ea255e604a151d5b2369bcce26a92c20debb1aea74089520562162951132c8e58cac28121693a26a16c86194449d2ab11d64d9ae3889b49ec281256a1a1612f2b0a7372569ba9e42a1949791d693ca4d925227d3f3bd03ae9371432990a9c11481ae9851255)
(k 8 15 0x20cd73cdad666ea1b6ba396c281037a8ebb2c55e134b1819268d024abaaf30c6288a546b957499213545d55d423acd716327819ad48495888759b66bc5c22c94a75784aaba88e343d1ae598c893942bb20c22b5c7b8d7add549aa9cae92a61c4883cd561674b1c96d289102b89611e66bac337466ba0c2539ae6195e31134a19e85d8737192ca43ceee13f83d8d86665151cb615a483d564e2aab4c9c50b0cafa79ad3967613ac32c4ab3ce26d911330d3a4a88d3324de6a9d256f22569d2346ba044ad0236eb4e525695c886d26e95a3444d2b9a859cc861169d49eb225d50853b5c5992b53a2629e4e871aa49a6cae9ca40a345d7329d0491c55e23586958c850a335d1ae578a1364c2538588a4d961cf4b8c965381))))))))
(br 88
(br 148
(k 8 15 0x18a9d94227d96eb27e909caaf1669093b77b3450a7695857a7665db64232d664ec65b34eb2863598aaf54945729211422ee76ef1deb3176a9394df6b0599dec52ec5493e59b2dd60fe4f9532b26ea1c8454966f71c647bbd9a4ac90c1cbf3bc83dad862a492bbc47cfcb6c84e557a4c152c520e59a42cb758c593867cdd43494ef1ee77a4c7b921495df6b66a04729de1dec312139676af49c41d8657a4f812a8599533f3bc39d3b7595e4ad8693956da1d66195f2b0af41c57cdedb210a17595eef3e850a324d90b4658657cae8a27f370afa0485e2cfa3dece24d2f4dd662251b2058b2b66adc7288ccae8a097459ca16ecb54c6cb0c55d626eef48444aa4a2cad9a93d1cb8857d5b95bbc57c1c75cde4246d5246d0b4dc93c66ba1ee3dcbf85cad070d94a90254c668a2049daa64a3be7aa5)
(br 108
(br 162
(k 8 12 0x1551025be4459d8457a840e6cd30d6e5fc2c42cb3b684cb9cd332f22132e732d4239ec3170af12ac38b865a94af30e562ed2b4fe4f0720e0e665c5d6e45d5e644a9a6b7926b616792b23d6d5545be449ade493a6b612cd7f133122caaab68519c6bb2dacb5085dc6d2744d1545ec224f3545ef33709f5296554493e6502167615448bde4bcaa3c127e95e652a2fd5345c5dcac67cfd524dc8b89f9fe2c8f0f64792b45d6f671265b881528814aacebb19)
(br 157
(k 5 10 0xb0d7439d6e813228caa44ad2a2a72b4f561ae9cac309ba94a32ddce2dde6bb1eed322e49e56cb)
(k 8 14 0x4ac81cbc92cfd1704aa94b78bc1c2a4815864a4fc8ba856195859bde3245c54c648ba8481d866e26e811ee2055d9bd86dacd05faae5e12a5856654b3c3e922b6afe7e2dcbf33e6e15ecb4fe0e32cd30cf52adb6154d378bc4c9b9a6658e35f88bcac4bee26d25445e56e52a671cd58658446e5771125b094281232a94d59a44ce54fc2a6369fcad3557d3c85895b0c52b2d3a2cc9545c53d9e5f94f0327aa1a0ee52f6b2a9f3f166706aa509134f6f3358d8e72eccf2fccb24a9593f8cdbcaa91e59942a1c6d564fdad19681254b39425bd74aa92335394958f750d6629e06cd216839eea512a408b34f54341dca44d43aedb6c225caf2fc65cac336bab6c649a97954c9507a989aaa779284b59028896f6d20629d66cd09996e51b9d7665a966f27)))
(br 140
(br 162
(k 8 13 0x27c5d4faef45c1ae2f7922eab9cf67196b32d65ba4e34ccb8986f24cb76184f9669d2442cef3395454a592c25851e585662ecaf12e61546f224f7958782091cad8449dde1a43181de7329519648aa234cd532f32123615b52a811c658e662dee30cd32ec659ccd5b0cb5299d59f5232f4347b68bf4ac5f91aef126a396f17b28a3c9c2bdde2bea7330af778898b89d19ea519eaf81ce6f2a925633e6e294b72a67226f5740c9c92254abc51d225bd89d4b9c24c81b594a39e8e2e7a94e56e6b1a66598659c58932049ca94669765f997472dd1e14aa3c0c5292ba38a94e56eaf16ee7b385f9869339c54b2d675d)
(br 102
(k 7 13 0x2ea6d175536c6a7a26536d652a8f71222a3937b391151d1e27e8659d744986152a8ea9097ddc59a6f1316f46e5e16ee732d039bd8d27ae8b79ef5d1b4a9ba8c8903d48c497dc5210b73e8d2a9a6e6451e5616f755b4da0aba3c9ca3cdc59ce6bb61)
(br 82
(k 7 12 0x5ab0ce448aa29c939da9134e92724493a274d22693cf7321231349c61a26938b6ba59272309915b53d488578aa48c4d27cc96db0a54166eaae8958e48d91e40d3a59494a8d355ddc83d6644ee6667a9a9d34c846998a0d32114661275968127692aba226758891f45a5d56dda93a59196711024e987725b432e66eb53d3bce8cf31493a269db2cd2a9)
(br 182
(k 6 10 0x445476d561254deaa281089d1d2211e91c696b2df6230d2fa8dc4498c349e2249e8e40927b0d7475a76188c349b6a49d03212f2598d54a8faa9)
(br 72
(k 7 12 0x15166456d84810d375a7661a4c5956193d1c1d7992c9023692b1113d636a233c619569b91eef1275f9872b45eca4850318ab59bc8124c2071b11a6881dad4724c2d206bba90ada191e408c34985fc4e8e22636903655d623bd)
(k 8 15 0x34c698c62654ce361e6477a07512069d98721226127136c46240ea239ca8ced039090353cebb8913176eb2c9b43ad3b698d55193b3ad766133240aa4235764ed1330d261d693a76bb408a8abd4f15f27a38611024a8c551889541cda64b95d5d818a4d11d886732c5d9a65798631cc89590893a9f4724d5269199bcaa251ee22b4d20c254dc4152eb30cb230ee375494958daa88c2549992a6723bc5ba8f174aee3653eef4237320af4e4a9b2abb272a22fcab3169a664a8a746998a812a6ca206baeb2cb3b19927636275c6c33e94d57477a2a1b49d0c6ca58d3fa683d15e659b6bb9929a3684ed352a0daabaece48aa9aaec843799e6593f62aa4d3a9))))))
(br 136
(k 7 13 0x1f5673154f0a577b3a38eda4ad35b0d0c3354dcc92aae8e356e6b1314d574b2e743adc7559587793e4acbc9a92aae84acbdc6ab54cd58984f966cd2968617651c4caf294cd9bce4b68bf33cc5355222446f22c92556a229f2113589d46f22449ba96721df4316d49d4fa3967ad98b2b0ca94b619ac4ed28916e25e99cad134f58624e13e7d13e699aa74915f98a4dc134a1369259a99)
(k 8 14 0x10720ea7dd4aee7430ccd4994b6d14a6195e6759b252862976a5773a30c492f2ae861a4d35c09a4deaba12673bacc32c871b0cd27d24449ad69a8e24def2cdaa8c349d3b92ce440dc68d881afc45902c506d3eada52b2dd610353196ab133455966299f379392f33c4bdc6a7bbc38d16b48479bc9238d03254accaaaa5545a27c925e55d9c849c4cdd9a675250cd2ad5395856b364b694e6768916e5da56274a5354c59b9262fe0620c9f4ad430939597679cdd962f25bcdc4593a205354d93752b2d5740e4e2869bde471224659e681c9c20c9fbc8cb389134f578712248d26ea507122526a394a2d06d314a5389128166895a875d5d46292b65db465c9676a9)))))
(br 84
(br 148
(br 82
(k 7 11 0x224eb2173b41c4ecb242d124e4a39649f38cdc75a774912b2ec9f75c6477a0e3bd0720f5d0e3798cd1420cbb1029f908b3166411844f8f75d8f4759644fdd7718c94728a66cacbb8ddb41965b9848b7590b46e763acdb31cef9382c9c4634e23bdb9215135d84cf42ed264fd3da499646c208e2eb578b4cac8327d9a224711df815267725)
(br 102
(k 7 11 0x97d24b2ada77d0ca2aca426da5b565c888d2b4426cb910ab8da136d50969644848b78ddb51218190db490d76932b1e659512234ad50a9227cad426da49d0bbccdcc897159692186f23bd495e440da5121ee57aad43250f7719b6658f749c938db7b9df474184cb6c59adcab958c54f8779855b19)
(br 132
(k 7 11 0x4bcf73be576513b42d764f8b9a84b9abc6d8d55bceccb95a8a1ee779aa5596f2bb2e747b9aa3dcef558a1196895b8d52dcefa78e33ae6e2fcc532e876d18a31cb3b3cd6b14e224edb4ad423145918e5f92b1969f5599e7111e62a2463a86ba4bd6349ca9c6eda1debb1df2b17ec8b96cb3d)
(k 8 14 0x5f9195d9a4ae839db7193beca7d5145da376d1654f566215495953d495424f58a284bc91ebf0ab50b1ccb2cac5142464a15d97e658ab142db51d8b95348b75a571292c08cb308c532d0250d9495a322fcc732cc5a4d7462885638c750997253e8419e65da4c811768727c5b99f206368c9e6418f75d904799764f873a1c9f2ac8a32d0231d327db68839de9fc654f142598b38ccae8aeb24a6289f639965d8c52cc62967932ca3b9b241d97670ee739968b26e83a7aa1938b391e50966c71aabb302b6b16769b292b291b49e7a284c592865d0c679ac8f28ec528433cd64798a31543813484656e38943652921c6335d276758e250c94fa24cb71071b46422ca12de3633cb790d3c6598e8d93f8ccec2edb6a396f27b689395d4fe371906b2cca18dcac95c1e8aaf))))
(br 132
(br 158
(k 7 13 0x22f334ac8dc9c8d86d94e7ba16ae46dce23d67256b3a48911c55ebf276499421842bd064f9c4a15593b24c77d2438abd4ac51538ba2639e3645cbb16ead27e6e294db93859a9450ace59ade56cb22e8d8bb2b49f978db3be4e49c50aacc0a92a52ce59942b795b1c39e362ad5732ce72be4e214a5093599495f95e9115e9f16eb3aec7196ead9999359c85ade5ecf)
(br 68
(k 7 12 0x2ee367ba3c5d9f45da4e7bd9caeacac51ee46dc74315b49d762bb478d9ee484b6a429fc6dc609b56d478baecad758bb15d5dc6d2785cdc32dd69f89cb3c57943276dc4c938719f46b50d7e66899aed13678ab54c5dcdd8aef15e2bd765f9aa32caf0e357dd54a1eebb10abf142cb5590b1967d1b6759ef5507d6595f6713a65a856f2b)
(br 78
(k 7 12 0x93739d6908f793995626373717e5d99632c85525aa116f742ce35589bb2cc7254639fcab5bcac99996759c667c4c554811c4a164626394c75263238d1b27293b1c6598ed51ee859c6ab21636cf742cce525192850242ed6b795d9433e66979712164094238b2365958cb62489d666e8cd1439cf745d1b9b8e333e26a4965636334d)
(k 8 15 0x33a44f22410e723d4359eeaa6adb1911b5d9ca50e56a689332edb4911aa12766594f44c5397719478cd14ecba184164471aa9438d19e10a59c8a9225e93a2695d9c33d16348b7469327d19189d546ad0c821268327ce53881748542e56bb32c95b1c31ccb95add4232c85adc85aacd51aa291226a9646a9df4f2aa40923130ce32d064896b44d435d86acacbb0e62f90e51244b39111742e57491c885cac55b2c65a92bf232a4942b70813e8a14693b6454932aecc36517e5bd1e0a39fcad27638ef49ea629cbf8d88d9c5914648591ba3d2438c4fcdd1b38b2246e928c949247335d528658f7338954ec935d90420d96196926127638cce2772b50d064ad374f9c44fb3219c33adaa4974959c69534a855614a4647134a4424e6e9f2cb39678951c53b1c67706d488e2af24daac5))))
(br 144
(br 157
(k 7 10 0x32c7bb1c99a178d13771a66ad8a5266af6599a891758c8a4aec5d96e9f2b66f1525616eaf295966a9374ad2726caf2958e9d232488d536c2855eab232a55d8ef1de9bd8c52aed3e496722aca538d5b42e56c5)
(br 102
(k 7 12 0x1067124448944392369f893388a25e51a529842be871505ba7e6e8d8521c91aa4a2447830d56f21454d628a7a869be55558a949285122d056b3cc233d0b4493726e674fe2a4922a20c9399c9ba2c50cfca4c6d8a81)
(k 8 15 0x1370a19bbdc9d3548d93ab3a868ca564cd479b8e74dc9d22e0639d0316e512f269266a5a4afcc681cbdd1bbca2a25641bdc95d3c9f4eb1c354f34993e56445a367d5b94acb236123372f89d4fece4dd2b458559de9229c45b9c48d252611ea56596d24542c52862fcc79587b93b3313ba9167939b92b177374596e13e9d09da99aa4ce6e9b11e2329da9956639339ba959642d470724499c8b13352a76064dcd52668598a33d8c858d54dd3642d3352a74559159b9aa8bab8cb354c7122b6b15432712b14295cdc5f87d1aca15d94f4738c65ccd3a1f491287598a9374ac52afc5b94acb4488724cab2958a26ea399e4ac39cb7aacde669d2a633cb73de6e14acb33d0a50a248c873cce6e22ca1a1c5495b164e19e1f5c69d0e36599e890cb46e8e71b14759c681c569eaf)))
(br 108
(br 157
(k 6 10 0x2bc23687b5ab2e71963169ecac9f6386f4bc71a7caf5da946297639cf763996ab063996799f4878992b2ce59b2c39ecebb52851597675548f097a34faa2a855e4dc8953d194ad9ab7)
(k 8 14 0x465252173750d072b24968e2ccbb37a6a39d91157192250250a6c0beb3a4aab5f98a5da44629762569bc2d076589d46d3f63a944d85bb9e322cc912ce50a6e6e838cb322c719e5d92b63c1c44889b6917bccdc59d8e838b32ddce71c654b4502cd222dde71b2f250c9e6e1135564473c5c2fd3f5594a5bc6e5642ca4bdca533cb73cc6796e206aa184a1bcad32712240d643ce9250d3e4a2cc48aace312b8db9c2ae56a3c0e32cd16e7b9e6838f320d9a46c8dbce9e4dc79c645dc1e8a3cc495e72723646de74f1c6839e7452885f59d2553c3cd7667d152216e8d1565b97542af033ce485cacbb6385dcbccb17ee35590708d93a3995e52cde564de6a9fb8d6e0c2c894533a3657aec9fa0f3915e9167837acc9fadc67abde713))
(br 102
(k 6 9 0x1471eea3a0cad15b790cb8d15a5fc24d6f63ba927ac92fb8c544aeeaa6867144610d29132827c873494491ccb1411c6b2dcc5329492e88dcccf72b3476e5495291a89)
(br 157
(k 6 9 0xaf0c256d1250cb39e9278a89b2bdaabb165275c65d5598a8b1d9cb39eb1c47a8645566cb139b289336da1266a5ba9752ce95d944fcf70222ebb3ceb2c5)
(br 162
(k 8 12 0x33c5d99e7d15f671c6679447115739ece2951e40ce73e89314acf29c196a59b8a599a4ebbbc8a733c22e2675aeeca6119633d659c95d9b8ef39d5732e4e22d1b7586b1c41df33b393719f3381d955924e27e6f5d57c54678935b95713e6794b035f8529ac8f65852afccb33d5e8908f2cd9e3cc5d96467ab4e59b857b3c59b2ca396e2ed4abf998529846798e712b6999c62cf6a4cce3cee0445d5f659c8bb38e569d)
(br 87
(k 7 14 0x7d50c5112f7196599a7465a249ba7297c545d97e2ecad9ba4a97cf428922c52cea19472dca54e9432ce7a0faa51751220e2a6285f2dd25166629bc9e9128aa2c99288349aa52b3ce22eccf315232707d468d25286941c6b214ce7990632a691136d26f592661a67aa5288cb1e6cf3888aaeccf31523131ee3dca79e8b78a87d2ccb79aa8dd0d9e0de512458b4f)
(k 8 14 0xc227e7a449598a852d25c638d4e2dd5913e95a953abf0c24e9c68aa7ac726e97a2e95847cdc9ba56c72fdee1853d7287d295594eaecb68d254c5bcdd25ac89d4f48952b2c9792f419374bde62953f9c8db24c65a96561323d91ee714e9348b146a8b75f98e2ac99a86bb256b322a6293ba9156639474cd7e67e4c6789f629768b2ddce31c5367aa3aeca71662252251d4acf8186798b812442fe075918a678b75da96ae2dcac89f6291e9b05f2de2e9292b17d252dcc246d16a565c9c22d1b5d93a13ac719ebf2beb389f9ba2e33e8ebb81879afcbb156c710ab7ab8cf2ccbb030a964ac72dd260bbacada2acd2732b2a186947a6c4ae665756da3a959713)))))))))
(br 80
(br 108
(br 91
(k 7 11 0x9bcbc95c6c95a4ee728e4bd3f95c2c95bdc579812a92b2ec833e939529715768b0713b529ae10651b5c9fcee3642d1b2c679a67374f45d93699c1e4ee51ee9fa660d795a6f0b949370813ec1e4e8a90b216a51f64a9f13349e1628d278d9294546b9ce79c9d1b9b91b4567a6047d2964a35cf389acca78730ce23ce71b24e9d1267f12b4f50244ceebb2269dabdae102bb32c5289d8995ec7839254f5ef17)
(br 97
(k 8 12 0xda5255d28ec492dbc92a567d27e49c8b0fab7a86959591342d0763893d3d3f14f2f81dac1672b4f6368987522e818c6ba39c9dc1d0b40c42876922172b22f071038bcf48ba87134a93f24b6f23622c8f2358e6750c19d8e4792f17c8f8dc5cb2a52369293e598d712f071458db9e564ad134960609d978be47b9ccb35d038ba4c4bd4f63a2e57a8642e5660495a442acd7c09d48190b3aa9499928b89744ce0427c8d6ba4489a967b35)
(k 8 15 0x9b40a8e9a8cd5150949aec4252649d6657b1c5794ec509332d665d95ef31c68190b22e4ad37496de6f10b272e7338e738cf67f066cdd3b8ba52928e741e4e9f20e44d1b6b937739c72f5d93745d2f26ee738c4953d44cce1cc8b2e93b44d0ac7045b5ce33dd02cd09f958f79e90ba7b2d6631c8b91b739c6bb1373dd078bb2c515278da27355792744c6593785a27172273f0b2b890ba488dd8493e65294a8991eccb40cad8aa5102799c645d5e4dc57cac4bcaf959139a8af11350e572f15f3d8bb5cf338d7612f2bd2a51d3f2b1165793a295ce7bc5d8a166f749c4793e57c5d9645d2746d3b40c85a071307726d025cd6126e6b2509f4be2e2051b495177b8a51fca2cbc9f4fe167389f5be072b0d74ed278ba2681cf58eab)))
(br 132
(br 158
(k 7 13 0x29c958b38d8b393a74a32bc45d564ad175b88bcad334a42ac7fb7929af8ab4f95f276daec093aec5e6e4dcf7998af3dc4f95e529573795a52362b195ab713a5195eab15ea593b2c27caf8b9ae2555d938b397b0c7b9164f9276d85da3d371375d95eab2762ec516e73857cde365bd5f26e9f2bd1b58e562770b2c72b46e5244cb3292a52acc3186d716395a2ef739e5e1af175be4ec7)
(br 137
(k 7 12 0x21662db4858559865bd558b992da595750535bd544ee77325916e1d4852944bd568da6e31165766658a46d3771d74639262dd3a31dc624edb2aca55da0428c3f91e97aecc228cbb1b4913a8e34e82acaf2765671a9f555b58a95)
(br 155
(k 7 10 0x56b3459b2c5795ac71766592962859ca471b1702ba92933494b2c4ab16c231692a512f2be5642c95a42f70c25da73876399a27caf6583be5671d54296ba46d174ad8438d2a90db48ba7e778f7c3d258aab12e959761cc9f8589f58485db65246d2745c59926a4a670b6588d94f474a449c2dae4a46f29cdaac26115e2e8a26d2758ab7)
(k 8 17 0xa9c5e6697d244a6c2a78bb568f771d0c49d5f1fcef1de8d085378fe77a0477a4c428f69f5d84faeccb5992932c3daecc75795b1df294cc9fb8c6bc2d8632cc3184891ee77ac32913bb0a92c50cb449495858b7525244d154a51c93a2edb176948a32bd8aef22e909296692162849ca5270ce49c857665bdc77b8c5d9c66592f6bc2d5649d171ee8590b3089fa5f0bb296357d6159d812bd3b2bb65948f71c7655153ac70ef94a6685b0cb2aaa2926dcc88758d0bb096d5965226d654eb145790b4ce2e29f0b93b2c3be523ac93a38bb85b5d6f2b))))
(br 136
(k 7 13 0x336c67599ccb19a52985210db35d76668ef62a449eaca8a93730c8aa7ad725699a5eeb27b6d4ed764e9242746baecc548ada18f3d3154a592aa6369a396ca5e5355949bea4fa33abb315222f2691259a2eca738cc552ce489a4e0e647902db12b4be929caac8d902a56b830a94ab2b4af65893a56899de7d2936d2956e12252c858a890a3618a54543494aa76386395ee3454a76698a99)
(br 68
(k 7 13 0xf727495abc9ba532726e95a4e5794b3b1de958b6a59024993715f2b559374a51b2054ad71024692622d3e46d4a1296d9ec71a7c872955e36c9f15ea556b3427d4a27c6da955e276af28d5656b2c938a56589d2bc252813ea8daeb712b26cd749cafb69222bd9a46ccd22c912bd4ac5)
(k 8 17 0x8d154619d6d49ca7d2443f9ae15586489645588f2bdb639cab638db2ad961bc9336d866919a42ce307ddebac604d2d71c6cdaa94f069758e3a7e04a5baadb7919a51c932ddd66b8348b381246ea244591a6bb1514ac528e38cd57589d619ae315222a838d864396e9d4544ea345d3549212655b5c55b2c71b0c6daf24d73ac734871c1c38d3a62cac6b8659aaeb35ef235f1aaecdf521245da443acd7499b65be045b96b2dc922a8cb31cd37907197691aae34a3c944ea2b35de871de5153159a5e4c552ce43be9ea1a6e4df1a2bceb35cadacf071ee5acdb2dd5f3717f28dd66b963d689b2bc3deeeeb2eed73373a35c3abac69137758a36be0483a94cdc4d26ba16e57cbc6d926e715e65976f7176e0b2aa9946d71ee3ddc74329e30cc55749fd7d5b95bbc6d8af5b92f779e6938bb7bcdedb29)))))
(br 108
(br 76
(br 164
(k 7 15 0x29463909b4ac6d718ec30b3166b76b8c79d95e29f2b50d07618c766c6c4bd354ddaea38d30d352acc6685f95f095b4cd294916baac19d4f5296e9ab0e57172da2946bdb617291865799b1516652d6e16e9b2967657863a06410da18a6a916199d085552459b25)
(br 188
(k 5 7 0x51d3966463a2e24ec714b1730a5430b94ca9376689e8c54a514cd186a530959334f3294a335)
(k 8 15 0x10e9bb1c55c5c42acc8b966818c449d0995a0e3f86bb1e5e8126e83ad2aca549baeaaccd4598624a8e334d473cd022cd3750d0772db440e3693a2a4d5032ce26a18bdc2d1b1665b95e5310272c265683d545b96630cc72dcfe294b711356e56729e6aaace5e0ba32b1d5f3d1675558e31cb740c946398a2dca56685b9f4a5337320fa5299a3d6375a2cabaaab9919a48a73ad368b594a9ea0f270914e567132269ea0f17ae85b96b26d6738d861f58f2b4f507728a5204718fa52c452a0253ae642af028499483d141ccc7428ea1d1161f566818c41af175b98a66855b5c53d5424eb35287726c835594f2b63a04699096190b63a869e8c783b9442cd315ec31862bd56bf958c722ec33167a83a54839113e1f49b88b40a6ad78b88dcacaf668718da4ab9c12b2b45d356baad7e1022fd2b2b45d8a89)))
(br 98
(k 8 16 0xb8927ae96485a2693aba23c7ba9a05491112c8d244d02559ce9524e16455a06a6a4a74528e75252240acc9ba0e28e9ca958e24489a05673f049d13b6a7a8c966bab8830c2e9220e9f4091109f3e9093f90651292a51a46bb0249d4a814e852a322acda4e961889a45254a4fcbf46549559849d8a52ae4e89a052a24c19dce79a7c3dd463da952226e8dadc57aac4e95624acd2ecab295029f16d22309558ab38c8152a55132b04793a5790f275989d618591a49d12aa4c6c2546927659638958d99c4a8b3b916642d0765cdc39cc75d966698b334cf6478a7a2c9d65a054a06d274829514a610f6294c288a6e890bb22c9d6b8d793a2666a0556164839ee811967ba2440a756f17)
(br 82
(br 72
(k 7 13 0x40d353942068dd8d4d42d1e770638193e3ba9c8da16718ee45d2b45a0ca48a31ecb646d17b196f45d43a6a16951376bacea194395895524592147b8b889217615266abb11e6783dcac89cd576af236739c65151b8183729c8b2164a9ee43a3ca308f3b882856781754e4593d40d0b29c5da6082812c2a4cd59a28c4594e5d21576b3)
(br 64
(k 8 14 0x9d5353713e34ce344c959ca4f9ac71a168989d4de2e59b3838d13639a72b1a71719669a7cfa3951e4ac9f11b69c5daeb72de4de2e4bc8391653a7c4fd9cd61bccf19e2371737b2cc8882a48c49a89b9bc7f4be2e5be56896b8311244b885cad25b3917af9bc94a4acf29214f174491739cbc4dd2ba292b59e7641e4e9f3e8e729c9bc5c93b944fcac66a2735a1aec20c6bb388ca7ad344c8313f8bd25ae14ecb4792f32e86ab07bd854f9b897e2d5f9e94f3de3246d0342e92116d7418a753c35ede6f1cf3f1464e9364296e1f4a76999b2f14f2dd0b6b9fe5649d3717c9b8cb1ce2e6f1fd2f5d893a4b0345c929092ee570b0fa53bdd3eb3)
(br 68
(k 6 9 0x254ae91b4ac5cae92b2b13b8d9c74922e4589522cc288cd495a929a996ab07b42d2b459114fadc9fa56a4895a2e6a4452aaf)
(br 44
(k 8 15 0x4590345d3e9c93d72a3c40c734590a7711e395035189d206851cd3e174659469d05285459f43b93e45d168328e20cb69f5ca1de2e20c45d3a7d4f90b19d170627d45adc4390620c87398ce4e51623c8324c49906651275264aa2a9a7d4e8531868b9175f20c2eccd4942acc3b87316c4993e458c43d19e4fa14fa24c8b215661bd06bb1a671a0640d174d4b1a16a6cac38e32a1a7ae522e83a273961833a6ee540d350e644e732f20e3bb3c539bd7610e7d23c25c873eb947708db94fa339378ba2d6e6126e31cbb18e9bace062ecc726eb32ddce718bb4f55d1673519e9589c4481a6e4e8851069d19e42eae9ea2d860ba516732f33c8bace3e9bd762daa49f421c7b3eb1c4e9dc3799e8b5b8872ec3e8621d4aa8b1063ea74afa369493d3953aa4a156641)
(k 8 14 0x86db192c35d232b08a6884aa18a549ba7a49ec3350e32bcbb729134d6f2511163b90318975186a2d74e0db462d67c0b833d7283aa7361232494a9254f442c47b38d6a1d866a410ea428cb5594e26c99a156e234b6a149b8b68f11e41d1a42d849ca6641d3d50e4f79129d8d24520ce428cf2f88519cfe97aec71a8695b0c49e0e58d0b5265638e6eb73e83bb5c6b2bab687fb0b22a49f461d0c8233c20a9265aac9e96750e560ff3d6b95d534eac32165191b44d272726728cfe19ca3678a4974a397aed2a23c772568b40c45a075d0a74691ee525683b2220af25395617c519fccf5da545a447dd54d4f6364f62e948bb92d246223c819ca99a6ca7176951ae47a8650f4253c57c5917396eaafd844a94e44d434f5865b9044ad2545ec6a7d266a61)))))
(br 78
(k 8 16 0xe51b632af15925a6a498954d55e1b535539041ad5623d5e2553553c441075bd3d3b17e59975535955bb5c21d6f2716631c8b5bc4cfa146c312744cfab718630c9389ace8a30c49acc398faaf8ae1f66636917a4ade1218689a4d3528a848fa22ed71ae939f42392f093a845b5c938e69ac4ca4c248ab729c8253d3b49d1342622591175b8d28884fadcaf28a2445ca70d620daec75590944c3ec9c699e634cf344e9645d0a1a68dc5ce645e4ed75b88c937464838116e7d2329bd1493d649592e15c83939273e8cb33ce70919e5596e3ccb73e8d720cb72ace7132562ddae79a6d668109f1ae51aad7e4449f24c93a0484916750eabf34d665ac8cb9414c826d16439a9681d244193640d4e8d26a29cb28c9a4ac88f564de1eca3499499a9d58691)
(k 7 11 0x6b0c418d253518c539b45b9465594e8b0538a4da9a9a4891561132b5ba048d9169aa568b823d566d0ab95a2d172e236a929aa7d7e5c44f9b54912b27ec2a4cd5865742e9b4498f32ed2424a8b679568105d1d6c24ad37a4cd56691)))))
(br 76
(br 136
(k 8 12 0x1134bcb324e3ae923ad279aafc7293d3692fa492f49e6ac30a734a12c713dccab229eda2bc8a86153b1c49e6aa48c2bf349554f61214e8a9c6c32929aafd22ad0c334d3d4e8254b395afc97a56c70c797b0dc627ac3166d328e9eb1d4ea5063cdc5798e4fcbdc65249b9c79953827d35bca93378ab34519174e9222d3ad1226459b994086bb6cb331c112a7cadb66bc5c25d4b95a5eef12b66bce9229455902610a530a8d2ac5)
(br 132
(k 8 18 0x17e4bd8f3d18e72c6472cdc5996e1a64594695628ef618816682b58e66a0419aa52de5644e72aad746994695394ee5749a0c563aaca72b4d33b1174e9464f58e13ad75b88ca758657456a059ae70a22ccad1453a2cd22144a191e59eb4da166711449133294b34244b2a5226d5ae8d51c4511846d0e2288ad354c236b4ca34a8c715acd408a193a56b0cb312b4eaddca9306dadcb31665112b46586e52053a30cbf5288dafcab30c8166a141c75a38cf74a438b54a5ae8a52b5ca4a4448e2a5082ad4aabc8b9179ba5e3bcf714e5553a1449162c5c2df655553a5694b0b9590b166e3112b2a7aa72d2a69432ccd7b2981aaa744e8a248b163749)
(k 8 13 0x1a44e9a691091b689294b345b4624f5755b4ce915baada51c08415b4cd2dabaa94c21aebf09d99a2a71b0ccd062c548d240fa52b4d6e13a7d14ea5639812946111b539669162a0453966288c22cca34884d22457d44c512545302a886196e62a7ca235cc329668494e4511c454491184caa2892124619496463a054b5d0615298a44c62b0da60c2a5518a7294ad57a54498af29497acda61c6498612054ea51ae9395e4e5754f54a9d638e312949ab445d2f49e6671a7586e5)))
(br 72
(br 132
(k 8 14 0x45e6e4ecaf89aecc30e69ca4e578930e76f4e457c9d7e2372b4dd1322e95809a49559092a7b2566da8c485b68f5d893cf449c64759af2b44d869d0d333c4194e3dda7430ba42d9d760e353d0d6722624e9f9ea3d863bc95a4ee526f210924dcab274bea89c74313b6715e88a928f5f9911a642d86752749588b248c8d2477c44b33d59a944ec45abe5645e6e4ec932be260f795a26af29ccf0de49b0cea27cb355d3b1771124c49d8667abca211ea71c667abcd22e259484188972ee43490e357a7621737a4d742bcb0aa29518869444b2332c8d76933d52b146789d1c73d61873aec1cd76cf408e327aab22eaba9257b3d1a5145257e618b367cf54aad)
(k 8 14 0x5d4952043ad4440cf47389aa88dacd02caeccf29e7a2ec28902cf29ecaad24e6992724e592557e1649561a7451902705614f5653692ac522a2fcc3b29374559a2fccf5289dab48f4e9173bd8a2b422f7b652ea9d316324549ea94d506a91ebb75a764ad869d248b2ab4c4abaa50bf7594a9d1aec52cd241b6ca6346d296ba574aed973a274c5242adaace44de423ce663bd3d1b65dcde2e13f6797f33899650e5b2a751526e89a32c593d6422d7649d132bc23cd26aaed3a0c28b94ebf0cfa191b6baed4a21c93144a510e4995652afc9389d38d5ecf56889aecaf2958a89))
(br 86
(k 6 11 0x694f57513a66a7e13ab7959de4acefd6a043bec2b4857adeda233173bf8295093c5d966692b3bc83992d227e77ccd2f17e658d75bcaedaba91716f2baad246599e1d4815b8b7baaab21)
(br 98
(k 8 13 0xab2dc8327c691d46d9de28e6425eef45d57595264ad9645c4f94aef19649ade764ac1c5163b8db172565296eef57d742ed261cccd5786526f2915f6d5544f9473a2daef88c840a2f74f8528c51114a5b985164cc7b9ae5f96f2b6d81849755aa72b22f374cd2f77d245d92e44d494eccb51895a26711446d5787bcac5593b170af4446325d56ef9e890947115243686d5babeda24e8b93d4ddeeab0f7439ae57adeaa95)
(k 8 15 0x2dc44e5610a9b8baec5259e5f86d484cf57840a4d6ecd13e7399e3dce71c69bbbe8646459525212926dd754d514fa39c9ba5690b2d49b38814846b50ccb55865a235d2ce951c7490d617d51a1acf2110ad33349fa5690a8d7e4dd0b29216469a0549ce9f4759a666d9c8f5b943675914f5111c54906b1c51124a54576572157a943f93e1446d257494841a5ae4393e955f92744c70502a492b1706bd9555a4cad215d893c4c9fa929f2aa9ea3235e6f17484a48d742a220fb5517e4bd9c55b5d972b5b89f4844f9b4348b728a555e9d))))))))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x1000440004000000000000000000000000000, 0x101000000b1118100000000000000000000000000) ∧
    ClosedState 0 238 (0x440004000000000000000000000000000, 0x101010000b1118100000000000000000000000000) :=
  ⟨(br 84
(br 132
(br 166
(k 7 13 0x4bd43dcc640857648d248caab8d1c615e99a5ebb32471a7c9f8e399d563e55686276c28e3bec7c97bbe92164c95f497dc4dc8d38d8ca74b685dc7d55be8bb25f6d1237dd097d4e9a15649793e38eb36d4294289)
(br 164
(k 8 14 0x9baec5296f2b0ce58d0657d2f5d92256e14528da4895b7d5b45d8832ee8e20ca217656e84510bb2b6fa6930de45b8b7659b66796d5f4ba0f54a46833cac21465296fabb20c52a4472615550ca52df4328489970ab6afba12885d97e2fd22651375f8ad6599a2d1764deaabcdf6b233c3e95acb19619e3d5d994678bb4ad96a540a24679b66a94a13e5d36c2ea970ab68612442ec91c2adba11c86535436923ad30ab6e84a20ba528b4d513e511aa91acb145689dd8d3e2b3374bd7618e6920497e865656579372ace164a0a240a7c97a6e99a964ccbdcbd37cdaec36d9e6a97f470818f94259caefa184be94431e7e958bd9ee4fd1d5f54f8a5f585dc9a427cad99a6e5f585209831eca3591374ad7663a06aa9d)
(br 170
(k 7 14 0xc12eca191fa3a0c39e8ec881dc9b2547d23576569a447e6771bc984dc8a5a6ea3e059211fa3a972b23f4322f3fb887d245d1356b2c50f73bd1f998e33bd259f8144814f976e3a18205764f9939535ec18c953aaf7d18329cc15d93e1c8a3790e339cf639f0639d4f599b8b9b6cc957d2354c64e44c88e25cdc6569d10a42ce70b495216739148d13747efa1453a85ac90289)
(br 172
(k 8 12 0x4dd7d09dc7efb9d16b4fe3e2ec9f2b66e60d950b253dfca349e878515a50d7650f3a42db438e86304bba38ef4950639032a7ce227d2232cdb324fa4a86163ea7cec759c737497021b47930432a4447c32d3b71cdd254f92271dcb14a1a324cc73cec9da66e38f8bb1de71a7cad9b93b1de51dce759c737082c28e38c985674e2bcc7efa2349f5dd8942c71a6f850719da6f7d2179592a744f92627c2d1953a4a97f1976312728dce85aec832b48a2b45d9950215e9f20c9daec408cb754951a14a6daec518a252afc92b3d0a89)
(k 7 13 0x189287712779108dce8e315b8fcef221f4a55ce84739471b7435d90779276c69720e3a1aec53dce57aaf47bc8e49d8a524cb28c94228667dc4a50ee24c8248b243911e4f92648944ca1c4cf29572171cecacbccddaac51478f8c0d1c50d3d4b95895e045ce866e3bd4b53f0a0bd93ea7b8e8f1f1764fcdef21c6a78c9a9cdedb290fa4687219432b23d128979948c6995a9409420cf1094a28e84d0ca50a89)))))
(br 157
(br 146
(k 7 12 0xe3c3ac75d0acabd9a334a5659828915bc4ad238e721f5810faaf26c5d99663a94b9a49531d64d89f54d5ecb28e85a668fb24324ab3daae53b1cc1aca745299236c51f0695922aea945794a48b26929c8b79c70b54c779ee205c66da7eb2c51a9c08a5b48cb38e6a57672b1)
(br 83
(k 7 12 0x13951c2762e97a07492bab9a9e5692f71d0c31477a75aa7388928e64a74c5a49673155b38e9a324b19cc64abab659cc52ce9eb594f9c94331463d3c71dae9a3dce71ce63e1c598db62d3e92172f722c949292c4d24aa5eaf19ac1aecac2474233712c08c94a58925381c28bb3ccc9b695d9a89f18a4eb547bb9eb232475a072b252f3a4cdc176f73bca3a56e75c9226686a92658bcd5f1f)
(br 153
(k 6 8 0x275cf590b373d242bcb3a789d31692ef0af2e477b269a3266a116cd29477abe9222464976c50f357a76b31f)
(k 8 16 0x13f2527bbbc4a6569babc578ab2edde32dee335cf1f1272959251dce51cc96396e24ee73cd3e27c913255e0b157b8e8631c2958e5bcbd5f18a31cce3dec63ca7c2ee522958a588db38ceb44abe5615f290a557b149398a66a24b1778949474ad8a58912a50e351d2b62ae431ec68db34719de79abe3e2ecb757c9f09f7b9ceaf05bbdceb39d5f2b057b24c57b855b35cf1f12b50d49a39437b8bb2ceb62acb38fbbd175d0b1d24a4d1d5b7788c95abb32e3e27d6d2eb35057937758aa8f4917647d3a62d666f1714ab78e72bea65c98e8c87ba84b33166e8f9de4bd2342c668db63863a94cd26caf65cac6691f658f713e9d3158f4725e81ce447d3a2bd8a58b24fa47cef4de2e0f777abc77adc2a72b4ddee73b2ca3b6d174f))))
(br 102
(br 87
(k 7 14 0x12926a5898a44a524a6ba8b1c6778949a489458de1de9f3ccc93eccc5e5191c56244c946493e56c5c12b3266f5350eba4dd3faaa9a4552925262884a1a4db429dc69ca5640cdb4f99226b292255a1cf03162e341d3ca486d62a52174a5675121a5821a51913932a24a24548938d64314c12c471dc8891c48dce84599e53c55292c4d229d4327)
(br 159
(k 6 11 0xf338c9c8894a6b22c4a734955dcb9c31529ac94d55559162772aae7dc8ab34c7ca794f566ae50dce2676353d598fa4ca694d9ca84ac838f0b596262a6b495e758926651d4f7d9484fa058b49)
(br 141
(k 6 14 0x1434d449997551634d12fc5d2423e6599c91b1c65d1d5350eba6e441de6aa41d434ad19a68895e4c54a6936328625f79aa933a68895e4c52567995b29a4db4958b1489925e6aaa6979316934f)
(br 96
(k 6 12 0x19502564e21967992685a24b12672946e7451d3762962949024acb1388b124d1bb91293692946a8424ca78a86b24ca79496269)
(br 69
(k 8 14 0x524e72da4a69f4b257032524a6da48d0ba79295b471a534fa5889818dcb6a9e2058a103372ad62524a1448e729273ccd4b949fc47eb238e9e52d698199c53479d2666246e321733a794921679cceb3570b3479794e5591948fa2a8f2066e5c9565b653271e60d265be83ce9a91a8f334ad397184f97e8fe2d7d5588945d231d7474d66e39c73c9c44d64839cf4fa99596449ba3f795b49592bb6afb4994e1c47d2b559474e5350ab8f9e7334adc626a99c7c33e67071cf2ba99895e4a4c54a494289073afa0eb1312206b2c59b90747d912bb6d256b6d265363)
(k 8 13 0x2dc6796e7f0659576f1fe6e7321673a8c5b979465291cf495186dadce66116232d554d54930979314b122c94488c23248b1720e2dcfe41c73cdd46398db2446da7cada7a2e12661224c52c64a6f22a94a16106ab36d8a4ccab36cf3718db44883b2d03589f44a4c5226b232e4e1476291359928c740d6d49e2e40c449235926f27538659ce4bd2d2726f0325691b1e9e2052923e5099727252c71626496e42cdf4f312aa8a4986f2285124bd0b6292740d632524e63c5ec667))))))
(br 147
(br 80
(k 6 12 0x6a4b91374cda92e53a62e0419663aacd37905ca3451bc98a448ef41d1f94d745cb52448b929ef227579ba929256bb35083a57812e53a629134d14d6a4d231cfa4897339)
(br 66
(k 8 15 0x1f429d5e912e42e742dcad3550f357aae73a0e8fd64aa943ac87b95ebf41c511cde4352c0de4d20e4b4b7269324fa5c8296f28b94f7d07b29e6f551764193e7999223f4750efa29eaa1773350d47cac96b21a47d2e43ee44a794f19a6892d6423e4a439366924a7d2e492a96729d0a7be8591c4b909f29e6e83a3f79ae9331f450d768b1e6a7b6ca433d7233cb710694aac82388b9104912e8b7244a206327cfa3ad0b40cdebf157458decf0fa45b2d4a89)
(br 87
(k 8 19 0x1b69d23d8b354accdc23d565654a14a27cab296b29d2c5292249241caacdc677d17665966559b65f23eb719e739b65ba9e6f1b65b8db3794377c5c23cd25c94a589122958a11262d645e53a692e48a3ccdb37c943249f6289b9ed2b1926d904714e91222471196b1244be31c55bdcef40cf3b3864ccc64c7c2e94a64b14892c64a36cc74dd292c56e7d123a1969a3869aa85c9aa69aca6a2347d588ab35439cf747eb33762959145121df431770747e528b0694ea6e63a52978f36a8f340d9e494d54dcc74a4916d962a7)
(br 115
(k 7 11 0x867b9022fea4b72566d96e19622752491965f2dcfb4f09d9b8ab2529f2349d5c8b32fa2f99c5fbdd220bbaca733713b93139308df7d5284eae49ba956f3326677c5c3569e7789d2ac872463e24499a7c29666bb14a57dee94ce66e5a54d26f5d4e6568b)
(k 8 13 0xf3095a9de68581a59e6abcc67c2d722ec7996c7798e77176559a54a216cf216bf2cd231f1621f56e1f53e33b6d0a783a4a27e6f592f2aa8f7a187bc651e6911e1e48b4f9f5362f29d1844e53a51d3930c944cd4fb38be4ad375b84e9ed574ae4a7d13992c5c4789f2ae95d4d3a9489f53cb34d66e8b52b2c8fab6a7a2e2acb926e4d90e5cdd4a7a2f63338c52c462e74693c855b14559b6892c5821a46d9f4b92ab392b6678875563e9bcd4a7a4a8b8fa0dfc532939c1864a732553eae4e56f4dd4f5929e53d353a564a52e4beaaca68cf92a3f532b68f94f373551703)))))
(br 92
(br 172
(k 8 17 0xb70fa89129455564dd6e851566907b739568d13a21512a50f65686f428250d4854689d2254a10a890de53ca4bacf14a1c8a794a2ac70e72255610ee71e4892e9334dc3ee049ba7f4952b141bd5729c2cc54378e51a4a51542b54a1a3e4694a2957e6391f4d57d1cf852bb4915b6d9482dc8a2ea15121774921449bccb710ad58a832e058a410bf31d3e1bc42a2c7d9491f31e2a4548931c418ce4988342e3e819cec5228c5495171ce8f90a6f1f54a15e9fa7d29224ba27c40c6720cf33290a8b18a8a9bdaa710de47d165387d638ad214d531e2a1ac52d25122ec4cd2571a169189299c8b81a7c8fa4a8362a042e9334694353c81cdf0a276322073747eaa92832a24569c4790e747d033295a810cad50bb2ce6685a068dce865234998f353917294549d34b041bd49204ca524858a91291)
(k 8 13 0x31cc513999a32574a746686574a3a9e5651d394d4a3d566ee711a2eae26e4851c91534a52af0d24a47d216baa68aeca672a11569ca6b031aa2e94a62d63106959e648e8472348c54088b29c8d95e45d7653490ba5295d55535bc8e7126b5a46a3b3ca56283cb3d4d4e48fcd467a34a54e852a0c9118b2b19e52dc4722baaa852cad47a4b15152250214a830fa5295a6114727d396794a9d10b67c54d239caf454578b771967390d595a8e4f95b492564ae936d083a38b6b0349958eb48d3e2ce735d2e2aecd6534f))
(br 87
(br 167
(k 8 16 0x11f324c52929aabb291671c48f2851f4e8cb38e2a27495588bc97958d5464cd55dca8a147c8fca4bcac7026914218b49284de195168b949224c52ba47e93292084aac52934db4a18cb15af747e6613e64ccd354e53781899dcd8155d0391d644cd1f31497ca4b16488cac4b741891a2e8fa6ecb196c525262b1d3e7d0be40ece5b85f2dc27d965b9f66651d1f1627d9291f1d66dd1e2e32c8fc0cb33791b1b72945a9440e6e718cf8d8d58a8cf4496291)
(k 7 14 0x558a116db4ca89d2c7026908d248be7196f5916262a44658925ba942360e1245f284b7958c9244bb9b9bc1a62a628b738d624492b52652135b394271d4c77236667d11a8a9354fe8e51ece8c9073be9254d491535d92256ccc26d7656923479bc5c4dcfe23cd6719264ac9120d8a2947d235622fd12153aecac3bd26528b1aa468d54392658a9c978a5a49831eca79a9374ceb22ac97a958a5651325))
(br 164
(k 7 14 0x1f4912942a73353d173dec63c8bf45c543eadaac94b790813e93fac873a04934891b1e53f22d4ac50512957e2958a29596890e79592b29e6e12cd8a4a7717629e6e95e04d20e469133959333db246396e65a04fa12c7754eb2267832667b4ad4a9d14e2677f6aca3c087728eb25292b58d1b2568b11759296ba29559be8a9ac73313f4f1e641ec68b29edb29)
(k 8 14 0x3156d12599a6f5918e5d9a492a949122e3c8649f5594d49594f4d4e9590a74e96269608bf45c0c4e66627c60cd52f4fd39aaa9e4e53f8c85dccd4f2faa74668645d331eea72664594ef30a77b9169fce4117335f93f22d8a919b94d4e42a6f746cfa45d744cebe949555355da3a9c529295ba8f4f95b9c2fd4f27e6656d4f0faacd566a58e7252d590c752ce6321f4afa8f3328ea715351dcf4f95895b9e86304b39672b16ec92a6b198245bcc5e4d2324fb551161f4a5b1ce4aeaab35117d7ada53d666e2dc5f91ea527e4acb0d20d21ecfa9d454c564860996639a47dbc84adb43692a69244448c9949f6ba22cd49a4911f672314348c93ea769aa1))))))))
(br 88
(br 157
(br 146
(k 6 10 0x56d766842cda662ea5726259254cb938c7b9deab9cd7413f0b38cf71ef5b9a8cd604a51eeb9aeda42e5ce2ddc6315392e479b268e1a4ab305ee3deb761)
(br 140
(k 6 9 0x658d38bafb4722f5b16e799de7191730e8ba9d4fa38a72deb74d30abe95b5f6c21df5ba6ce45cd5b5b666354e323f6b4cd4e156ef619755b69f51)
(br 155
(k 7 11 0x11f15e52b2cb0aa2cd16195b145199a5786d57cc5176af4588aaaf5d5b6d638ce73de9e575515b54f291d6798a57b8cd2bcfa57d1f2bc5b9f6d65862e538ef3de9ec919d1ee1eeaf3e94ac9d0894abc57e14316536dc08c50fa53abc57dac47942629674f45ec23366ab9)
(br 143
(k 7 9 0x528af1eea5aeca4799ee32cf7a8a9ac90712254a30e6aa88ab38ebb690c929e4494771ae6ba19a5c8b957d76d39d2d25c87baad536494f2b75d948b922ea7da47b9e6c9a68529862ed5f290af94aa655b26a36d)
(k 8 16 0x33547324a12baa6ad3672725cacc12f5cd3672c50b951cc9ae8a3d76d39d14262967610ad949c62bce52449f2b5736d18a5d9ee5b9ce3dd29578b739c73a064aabc94b16b9ab6b6bbc55cb72ecab77abe0aba3bbce714262bdd5e8bae83e8cb45bdc25c9f6296e22d5eef16e59996e7a7837d5c3bce397a4eb70ef949c6af16e52b9d8628eafab6b6ae4891eec596f354ab4a58a50966164a12273a2e4ab2d291b8edb5d094b1466a85de7b97d5cd5f73d846056d585723dd6db49934d2d23debace8f739ec33953cac49d5e2bd6b1a665d3ca77b9472e5294e5ce30c69156891767bab6a8b24676d229d4f45ec27b969adae45454ea795161ca418b855c99aae82b68e7bab6b9336c339778d08bbb4ae473ce432ccdb48b5da5729cd3c668d55c8cd948e79ca9c97b0dc743)))))
(br 167
(br 87
(k 8 17 0x8fa32464b9958e39c8964e4ea26d924cd254ad1f38d062e5222d28cd1d2b232c923291083324fa48ce4da33cef031d628dc630ccf3dc9bbad9230c4ba2aeb19e61b8cea41ce73ac67c0c91b8d060d58abac8d97303206e348a2c31555498975ba2e48d0338d1634c88c8c9bc0cf6123949f4a14d9611c4892e4537162e58a7d11661a84649235cd5473a474395bbc246e34590334d3639cd32068fa46e39590723e91b8d96324cb23273a0e6f20e8b45dd69f28e93a7e9784918627d96679a6722949593e3e8a46599e699489f1a4a524494c7d124dc7323cd5276329526e9c9374b8e3458d34d8b7a5d274e656e5)
(br 102
(k 7 12 0x8cb2c3499247d845991f6993fb790355d1139ec2b908b739426595739dde2bab6b9e562576d8fca432e0e32dce47d9f531d67399e27d6361c94b055165cdc8396e67c6cae935a690339ee239ec21cf71574aad3561dc935556f21de8fd749babaa8db65209325da645a7e69126a3ae6d212622e6b792da47ebb292c656e24b5a8e51c932689351cd3694492f4ae72e3)
(br 97
(k 7 14 0x2730309799a16adbac8fb4ca33948ca724790b26b155cd845a5394e881a7481a8ce55cdbc929d681a0f1b0cf8192b7389999e8b2560f530b7738cf32ce78f8ad15a958392b24c51a84e71a75777ca40e6a5ae5394e9394889d3952ee3)
(k 8 14 0xa738cb719262bbd194dc62a84649824bd3f5fc445997f0308b3e8b714a972458a2dc8c92234a9d8213b375fb9c585533049d73a868c933117394d60e2959554c8d28cc12766ecb111b0aaa09f45b2ca734b0254d374a6da2549f284a31965fa74fa0fa60b2c65a46a32da3eacc4ec0d0e27cc93958109d3059623d7e679a49ba536d1922fcb32dd3a32d467d4d8c93949717e273574ad969d196a35296108fc4a25194e523270b3498d5256bf88a0619c8b1cf7546c2cdce8fbdd2e16639d7eeb4887791f4fb8cc90b37791140d1f719ced551875a060ad3320dc6bf23e5853981b3d3a1c6bf7289a9df795548bd0c77b1428ee3aeaaa5b69a5e5299ac7c45d16779ca11c7d314ee2dd358fd5cb09479c8839ac0da6b9))))
(br 147
(br 146
(k 6 9 0x5a4a18b9a395b62569a9d7440eae39cf3a98a3ab753aead3391372ad126496f54ed233cf756e723cc4f966e75cd54859ee32eb63cc95b2e8f61)
(br 83
(k 6 9 0x8928455c0caf2ae334a3658d557c645099657c1c30cbf5c8cd25d5650e526ac7ca6abea38cb408a325caf245aa5354755cac7b9d65555779a0737)
(br 97
(k 6 7 0x1612fc50ab440ce665c7c56e72b0c645095e2bccb45857ce52b0720e465394e89cac34d54d5617e734e5732b)
(k 8 16 0x15356e7e2bccb40e86a594311265cae8f6120f3528e2bd1f5c91f64943b4d348ca565f687390ca99b4368561648cd2cd355c86915e7d334b9b4a73551532fb572fb439c8a9cdd1f1e46556d579574d9226e5353e855a274228702c90ef4ddce579534d63eb90cd658cd6e535508ef5794373ce6aa56d432aeadce4a18892fe3e2af079c8cb55d1f2578164d5455862e6483e05736da6ccca9a96ab93995a868f9798c9753dcc255d4347c3bd732b464de39c799d66a9035fd4d4b1e75710b4497f1f1616494bb48eb5c8f756e732b2c258572294cd585559c8c10f377abed2bcd0caf85f9d7530bfa3d851e54ce6408cd245565a57319459434645bcac5fa3e5b9de40cf33bec63bd1647ca132deebb17522dd69118a65a8c39cef61d1639cb73bec6cd12b739e626eb93552977abcfb5d15e51d9639caf32c5dbbe8717))))
(br 102
(k 8 14 0xef26f1713f4593ee71168ba2245d424dc4fcadcf77139508a141ce7959556658746e6f810b97791f5799e4dd2b5b9374fe0e294c94a4a1ce456e9b19618e7256ef2571f079c7d5e60c914adce4dd6e18aaf95eb9779f48fb0eba26aaeae4a1a6f39143576739d3726057230a4defa5cec55d9cd54aaa86575515566e2bab98fde450efabc8e7ae9851ce4f9de59df6a319998a9c7c8dd0caeaab370b9aea9b198b9956d55511624d75612c29fe242bd036e6a2b09374ff12c9179aaac2b90efa8ac31913571ac2a9da4779e73992d8c41eaa29cc39581a4a153a2f2fa69535542463264a535109f959934d9996b45cb0b32c9173792ba576576914e286a25aec329a195750cc4d4c53d844a66653d44649791f4ad5cd566e39caf2479d1a4a132a59af691b0c47e9a324a1a8dacb8aa33345e7f6d)
(br 97
(k 7 16 0x2728b272952729fc64509395799673d0c94943b792959dce838af39d039794b9fcaca5895b9d57a189aa7f692e52950c739c681cac5ba2f2520671c64459194ac1ce62a6a6ccd354fcaea2b43bd9079191f41d962b6b7a66ef39cad9c71950d2513a719723b93356cbeca4e34582c9f44ce4669294914ac1e7363)
(k 8 15 0x4650722a4b9559ccdc73a0ead8bba183da94910afa9a5250db66e56c616eabcd0e6a26e8915e73ae45095e65b26aa50c4fcac27e56c9a68ade14a1a96b1aa6ade74a9ab68c97d9b8b9296877953439ec62bf37c0d56733316e778da2dcefb189332ca17b8efa88cb519a63bc8ca7c9508995a326d57833bbc44b9d2212e5798248cdc27d7264a732b0e7a9c666616757cac578cb5f8932bd6f3723248e8651cb795bbc9ca3251e56e745d745089cd1d5e4d5396595b8c9552ab151975b1964e55f479bc5c99a06718629ce9332ca12be0e2bd6d8c9472beada97295554d0e7a3d74a6a3294a73339588b2baa5b04a318251b2c9fa4c4ba85032064e52a72abe6ea7))))))
(br 80
(br 146
(br 168
(k 6 10 0x54c5299b7775ac6a7d246248166a248f98a31c8598ad725ec3b1897a8e4f25f831ec4593e9175866ee5895269ec931acab1242d922ed85634c18f653aebb96550309)
(br 68
(k 6 9 0xc519a5855d4e58b8906d27447b35762b4ab65885d845572a66de582691de799555872a3ac8fabcfa0e68daecaf668bb2bd4ac919aa4a1281)
(k 8 16 0x15558595191aaac291216a3ad6c8b02ae947b0c245792653b033914a84972aa85caeec29c984296c22176184857aee721448131240d74348a240d8429509206bab0b245dce71a7526ab08f2a496141c9b2b41dc9b525395d95a5c9842ecc13b8e47534875ddc5cd8ee25271379085b22b8e54c8ae291648c332495936513328184869325720bb30cd216ef7289030913b85b2442d92b9b08859bd3e922c916164ae66a624c490230cd3810bb32d0228c245d88b64a4431d92b9a49790c334ae381244b99ca74205725ad9117248dc5920a30909240b2452ae6ba0ea48eb43ae2479102b909fa3989adb26c238a248b2510595299a5ca04529ad48b24325225299b89a485754b7132672c5)))
(br 131
(br 147
(k 6 10 0x2a73330c97a9c44de44fd43a79864a54f6112336ec22669d5e6ab35133454c5648c955d5394832d4b79624abca5123acc32ed735d0cb998c52757244d3422eba314bb61929538c332e6739)
(br 177
(k 7 13 0x2ba38d767d177171965dccc8b04f9be664562e458c5304c738d2316f1b26e9cb2e9eaf0bb99a2e4591b38ca322ab731e9eb925e9c88dadc5b9725dd74fa2529cd75168bb5c579474f90e22d172b4c16d87d4cd9245d331128b52b34998a6cfd925855d948a1d745d98a4ed35722169d1465ad764aebb2930ead92b332533fa48c54a445c545c93b3338e72c3)
(k 8 14 0x44946c92949f95f4fd4e6391757d1e2ad5e5e475544894a53f7311294972e732c50e2a5d90a9c95d52c8babb39b98aeca445ce5ce30c61946de9f45da4494a944ea52b92a220516cda4ddc538a3324b99b8a9d5456d53d6d2464d36661472b2bb4754e52117339ce04606ba1468b45c8d98e2eeaec3bbb5c538649f4a55b869245825684d52f37916c1146b70de45ab5ae294638a36b95b291d663946c925e64d244cd3b39618d523c9d31ce313a538f631516c315399b2c658e642c8c63c6d5e14e9f35cad14a8911253b249fce4aea9b4966873d7464abb395349493b4909f5bc2d1b09f5bb8d230c7649ae50d339cb0d734f)))
(br 143
(br 68
(k 7 10 0x45a2eab14e8ba9457adc8488daed4a22c9ba5255a7d5ecb045abe76a794d5564ec913b53d5e252a71568b938694a612c104f94a8b57929938e31452984b14498a73cd3e2bd9213ebb15acb29c79abd4acd)
(br 86
(k 6 11 0x5b57514f97a67791565b869619229d18561ca4ab83a992c3426da5b47b55d4a5b4326dac2d5d1566923510695596e3c8cd222c3a48a8c24c349c859ef4f64d543035564a5335)
(br 113
(k 7 14 0x3f92ab72ac84a673b01f56e4fb1d7213b4fadd5f4f1262e4f34f88b06945abc99a7d56cd0974e83b92e2c69d9dc97b5afa5bd241d49d95c244b96e9aca55e26b551d45bcac95a769f638b94a56d25694c244a98e4fced76c3)
(k 8 17 0x322544e66b9ef091ae798ba3cef64f9eec92a239af64f9ef291ce859e68197120440d249db25094a4798d739e168191f220d26497213e12bb206c522e84a9a9fa4cba3bc59b9cd7bd90b40d3e2cdee1176b9155e4c5618c566d2414481a898a4ec241ee7d20661a885d1b62a4dd8a4eb24aea125394b4d54927d8729c2899a6a5e6ba3169ab9176618c377a166b9ef0929abd933535512e93e7bb24b59865e6ba9aca6e6770c98a98a5b435f226598ac9a68459872758d8118440c54c511a9d0c8b032735d3a49d6362b247bc26aa4ecb6b34196c3b1a762de129d04fd8d86848f739e7666b16922daa72fab6b0ca5ada2bcd73347bd8e935d94cac22c9749c51b2e161826a98eb3292314a794b2ca4a52c37393513e524b995a669ab0c15e9d64a92cb09f95a4e9ab1e0616ecb14a5bacdef4f))))
(br 155
(br 83
(k 8 15 0x8ad7d57213511764f903649e75d4d4575d693ce436cf33d8d21ec7b9a712468f77393b49daa1d684d1d291cf151aa7393ef729d8432ca539e0656db6126d539dd6196529b7031396abace71cef72985b9ceeb246db0c9a4a730320d3cb08c2849491eec98a8b93240e7a7c0e8e999ef496285cd8475d253a161525aaeb39cf3948eb9ccac27d761ec8d12659b55d6818c757c94a4e669bc34a06af27db6252eb42451cec99946cd739e67707b39c8d4bc9f5d8a53255e3ccab27d8227d6e891aa6698ee3)
(br 139
(k 6 10 0xc72acb316e574a99ab494e592eb32c648ad5596e2dcdb1b65ba355327e8e31ca52acb736eb6bb0a2409922ad533546b9de9fa395dadb1432e929ca121de739dc9b5c97909f2b6f262d255d4e59b33)
(br 153
(k 6 9 0x8d3549f1665cbdc3ad095d866ca509609662aca32cd72e713e305232ac9f7b86d93e55bde4e304c5335ceaf1ce46a122beeb48d1ba7a4eb7)
(br 132
(k 6 11 0x57d2644bace72564ad237592773aec9d93b5592f75b14498ae348bb28cb33da5e4f8cb7395318e5dc8ca9aaa55ebaa4caccb2baa8a933b558bb32c65977510f695aaf5d52bdc1765798b235b956e3)
(k 8 14 0x13b64d441ed6da8bdc649721726b936f72db51246af5d8f754479498b72bd132919a2add6e31496393b35d275b97315192779ce758a49b657bace7948cb15ec73346aae5c639cc92b4739aa52992af236b97b88924eb7192af2e4818f765a958a4a53932ccd1eec90a56399a64acc7389cbae2a2bdc6b704e4c995bad23455262bdc6325ee4eae4fb4f1d635475b262a204c91d6a5628e7718c92bcc52ccb97b92b48c93a76a7bdc469aac71129cb9c4a5b66a94a38d56225ceafb5894a945d9a4609447b98ac91ee7388977a3c638c75c96660d3c54576628e78a9ef5f17662a2a2e5c67ba7c289153489f14abb949511d7293151564abeba8b)))))
(br 149
(br 68
(k 7 10 0x2bcb72945b8f74545595f29ae9f413955c9d5e4a5d666ccc4988138d3e32cbb2bd4a49d568b15e658b5ced275d96e4a58266a9c608d749d7646c9d2bb295787793e512056e196692bb2920556314cd32d4b09)
(br 98
(k 7 11 0x189444caa23550a35d04db8971444ba5c54a29c8b40ae4a3a7e53ee229f4752f0246c6a97371626ba51d0b2c75bb09474ce9ac9172529926562a50c3272a84cfeda0af77cec3bce7b08a56070b471df4b1df33aeca422c2db68af2eca74899a16ec322c32572a74ccc2102b9337621036d1c68da446395ea53344094ab9ae85778a8894613490b0dc5291164eb25722549d32429daa719d5226687bd754b39)
(br 78
(k 8 19 0x5ac29eefcab02c315e759aea71024fd4b51efb0910b6b98e4edee0937bd1c8b30ca7be8bbbab2453d236190b30d7d5d59230ce72dd1ab914e454f742e9e32b279990b196639825db6cc310ba3adc7795eab848eb444739a48490ba7a66c95cd5426caf30c51b5cb5e24810ee72b24579a75214ed730f024ccbb1ee6bb2522252c32dc5196ec95c85b95681848a71d6c34cc2acd22886badd0309be87bc2453986d7266ebaa8bb07b977a9d6b127d14fa38a730e77811864cd76912e6eb490d2186659a7024893364899b0c3bd8663a928d266c95cd3435d2224e6598e5d9a47197691d48c30d264b5c3499327c0863b0cc924e63a357339)
(br 148
(k 8 15 0x529722971a568f764e143dcef39e8642c9f39e7f6d0ef6495a4fd4b13f47be8ef4fedb092764ed8e4248b77dac2ec93779ae24dcec32768494ac08eb5dee23046d6493b3aefa1cf432de668e74bcfeda2bccd35c57bae2aa7063b24fa4594fb58c918e64e1d6b538adbae6614ec72bc973025ca8cbb6184ef0ea730d33be92f61cab986a75ac39d9b19387ce8e766c619cf8757daf4f4cedb492dac08c9b08efadaa63bce71925bbdc719ce29712b8cbe9e31cbb32ce75c4c3e046a93e13ee33ad8e4248b29dde28dae53dcf610d527d9224ca738cbb32ce7d48c739cd7c0e168e3bc849af9d1ceb9b0385a589f2bcf73be6628c790ebc3a2c6bc6c459362eca36b94f35d72f72be978a79d8e328e9e668a36babc7bd8e935d0c0d3f0a3373a14b855ac6b9cec31812970abea9ec2334a50e7b0ae6bb39)
(k 7 12 0x30ca3984a38f7baada751766691a61851205113a8c3551dea9a9ea19116068f5d0d240911c8b02217b1a6881ae88d354cd2051166509b095d5550930ae453dc629dee39cef3de673916e5d8309a58e6688d205810d240d544688d34903610d73dcc73495540d257210ab9266ab31cc0ae25c581dc94bd4d74559ee3dd8f496485bd3c638ea49976c34cc4ecd264a9e7315)))))
(k 8 13 0x4e4b589cc9d87291868bc244e8c931556948ab4a6e614e9f39c53c8d0317717b0a244e95624e97b0d3394ab4324c319261d853a30c7726ca39ef612065193361dbd724cca3947b08f7aaa9ab91eea3a66c912f6362a7ba8e5549b99ce5aa314f7638575b6315872713b4cd66545872f0c36495a334af4fc8e534f07ba74c59d8a3252b350c545295dceca8a52c33ce5e14f62cee062b4bea7464902a789d4dae44ed36d52da26d3b799ef2999d2415e4fa8f29224b9918d530e5e3dd030f361cbe922969f95f23206858bb8db9c6193b7387d30ca757cbc62bde86e3))))))
(br 96
(br 146
(br 168
(k 6 11 0x20444b3430d929106bb9e6e63846cdcc75c579ae8d730eea50c35dcea9cdf2b59123d519a54d375743350246e56b3b9)
(br 172
(k 8 14 0x2df191c4a5865a9ed79da864ed432eeb64dc6bcedee4ed372769b904711865bae63e32d6f14f4b2ae73a3e65aec65a3e73a5e8e425a91537592261964559867109b30efabac646196eb999a74848e7665721ec7ba7d772feaaa8ee79b8b711ec911eb3aaa4d2feaaa8e64e76de27c42ccac90bbbfa8e666aa8d1d426e81aad3e2ec50d574711b55739a41b68f2ad3e51d55739379239ccb2aaada17031ce818bb40cd240dd687192910a34fa065bae49b17617669559b65bc253a890bb20c4f9061a5764d1267546824cd2ab23e75568659cf471871f1037593654d862dd73334e8750832b4de499a44d2ae57b6ca5aa6bf8b91b645bacafa384f9148daab9cbe8932bc62b744de41c53a1ee4393657a7c75449222e519224a1a1c9336c1d6455caac9d8b999add02c5)
(k 8 12 0x13ab90e72dd7371112669635c573791634499a274895cda42f24d11e599d6121d4c540811502c55c8c8ae2c9424686127531522424469226684fa3612211695c8a1a5636e8fa184a048499a5c8db4ac9fb49a43ad2266b25135d089738c5b88e7a9971af8750d248a742edd6896491b19b530d284bdd5bb488495a27569469a47904f95ee72124d57d93aacd289bc81c8715e6e28d0c34e9126908a44a057355062d5d4f9d8c9a58b48815ccedee146a9926e706984a325caacdcadc32d76c9a38cb40c3df166b96662ceeb761)))
(br 155
(br 83
(k 7 12 0xd73ccb71278fa76ab22e24de649d565be244092b5991b51a067989133447bad094ed5646cf34ad6e4acf31d6a7a129149b9c24dce5596e4ede72f0ab8193345d2b1475ca7703738cb8393b7b94b5dcd749d3b79a7c2aa2ca32c5ac8e7b0aa220e79d652a565092c2694e86293b59555511ee739d679d8522d5)
(br 139
(k 7 10 0x5e48f98a52d532a75b1ae81c7d475dd6475ac62e74254c4ea3ee7ac8c51cf3347d15bcd541766be75555c8a9d6f1251ca99d62acb75ccceb247c51d5b5da3faf456f35d04fd1d5b62865d1c9dd6d7761)
(k 8 15 0x65c549d1cef71b65bb14b6ab68f8bb5d5799a8cb2ed15316c247eaa39c931ae2e68ead881224b994aec1d4956bc543a902c520646dce79c7eba23cb3207152da669225cb169e8b2f239d72274eb26c5dafa5babc49879a7d764eae427ccb1b65ba257640d26cdac8cb2bc5d926cda88be8ea5ba9e75abc245761b69f2dd1222526cd1565b926b9ae8cd324b9176559367582cca3275cebb5c9035797714657b9d9b5917754ce766d444d9d65783cd7655a7cb35c90714657b9d772f35366d74de274c526cb93ac5da06af18a2ecc93ceda1cebb24efacd19abc9925cd544a4893259b511564d844d65295e59a19246b354f5797275d7517330bb3549daadee48dd6266bb276598bb65c7c5dbddce2ecef0bb6a88f2cd56f739ec23ac4ea3657d532cd1b32e3e7ba8ee7aa8bb19255bdc4ad56ef02ad12cb8fa8e7bb9ebb09)))
(br 131
(k 8 15 0x3245cadc1ef595ca4eab1161dd2a275ae4fd3563b0c2e527558d731d86324db24eab266c33bd5c458bb57499d2d4e21c47a7c51956811564b9468d2459a1468b53dae20c0a653aba9aa7e66bb0a745eb2ab266a35c84aa74a761b9c4595d52cbb14b53b9dd614f3ad4ee72acb72ae8fa2d722c7152ed332c6b688ba7c7cb6ac6a7d5ce761a4ca78cd30e66a5855b368ecb23617665a7c6f999338b8b7122ab4594e2869aaeca724d86af)
(br 149
(br 170
(k 6 11 0x16353c46a2515079b8ac2c508a9d14754ceb99873c9ed6275879922a266811e58bb914f49d614eada6695d48b246698651e9e29eb9336d618a44ae6bb69147267537b8cb759df09)
(k 8 14 0x12ea59c45596e890972ee76b90e75cb3b7d27e538b96196f334712e69f6d13b252311a6da5c8a3abc85ab6beaeb3b2fabad5ca5b2e122dce74249d996819cf6b45893d0d4752ca5a8e2ce77091aa5b94773d3c39e7666dad4e2ed0b2871561d842e64e668b92168ba78eb4ec5b9572733473a4e66dac8192e9399b4f5395b42d86224c5274c999d343ad271a6da668b0ca4b09d6120ea94c251a4cd6946450d477b9d651d4b5b987094a8a750d4b4cc578c511116266afb69a42dd1653b345788146d6e52c85d0d57094491b204ab0ea62c248ab2455a252210699ca5151ce37a6645b14629e439d029113329dce2056e892523de2a44a35735d))
(br 140
(k 8 16 0x3cce70b7aedce779e71f09a84d6c73b162dab3b9ede59d5b6aa96a79752b77d33b6da9cccbe94f426765f4bee755799d1c28ee75598b6a87bab775a985f89d739ef33bed0c8f8c37391f57aaf3f1eeada469f8c59d8a7454848e753df68f61102469435e58d61430d1b955f6b22259a13ea71028b30d22247aa0c34899b7d13fac88fe552375dcd443ce769f8f3a19437b88b986b5c7d2f22e61d0d7656ca72c76b53d8a1cebb5ac469ab1724e8bad684a9d4fa3d3444aa262a9ea58c5157794be8e315155e5234be8651ca3891beadeab1871b2fea7ab753062a048dacae6675d)
(br 143
(k 8 18 0xb739c9f9ae6386392ae78d8b769856d67b1a8e64d742ecd3c2d644493b4d9d8c92ac649573b65c249aa7e153ac95db4e74326bab4a9b919dc5c2dabbaa9ee659de349551cf4d0f35d957274891b2acacaf353668f340cef5784f9ee2ecb3738d5779bca6c25733313a425222449d01fd3eb9425024e92a27cab48996e61233b23699c24af33481c9cee2745bae42464e84aac9d99a84c6c4b89f65ca512354b7196e7a78b713ab9334af49d7e32c9327c42e4e9daad5aa72165d90e4692605dae66653a7c937991b1132931d921a679ca479c6d6e1e677ae499c249fa8ea1aba53a6685a07271de51dcf3b55a2c274e61a5294f83a8fe49a3494a5447a365ca44ee12e939a665c2c9aa670314e4eb9e9e2d63ccd7889592e5559a8d72bcde40d267316d9d8691c5569f2074f13a55b2d5ac3)
(k 7 14 0x2d6a3a2e918cb732e68922e97a46ad172bf25ea8a8e1777308d5d9b6890db93afe66e711653c0c618916a899a2e84a7c8d21d7222ca730d231e69aaa3339492730d0945d56af2d68ba12176b1c251215653d1d0348cadc5ec23dee64255b3b02bd576d9ce61c9c61cbd239488d2547b992916a89139cb730d72314a7638c339d57267032dea592e81ced3b4f)))))))
(br 72
(br 132
(br 98
(k 7 11 0x27caf2768fa2221d5e8f15e67216a3057d8457d5549958950ee49a2e7ba7e3e3dc49bac47d3ee39bb5426d761ec8724d662ed27578a32228f926bb2bd3e5111f24d115988fa229f5d91b23d4e30c71d744f99e61a5c4f986bb49d5e75062888a991ef736ea246511ac9b926e31ae89b8a2aca237561692a5)
(br 78
(k 8 13 0x49cccf747c67accc91332791f38e7e4ceaec32e4618cf2d90b1c667c6c5f987333f8e333d5e33cb97b8bf30cb9308999ee8fafc95a3ec32e4e76f14e4589e47ce647d9235d7b153aaab2d3af67348c95a7d865cd2c92859a6e8fdf525ac91116661b9c619b6afaa91fa6c9c71a1642c85d8c77ccc9e24c8f9848fd8dee47e4e0d74be932b1024a93f1f147376a8d733ca4bdc5987721abcaac9c448fa4a87cf6568a69a5491b6af1c71f1df11478ef23e9dac6f72b2aac9c526569bb546d93e35cee4a9667b2b46da3cb635cef2567b13ed52b4719b68f34e4f91291e7c6b847225de1ecd57393c6b99e6a95a47dbc73c9e96bb)
(k 8 13 0x29e9de447792673a23615355512a528855c88111aad2faa5a4a9ba11612e91a30842d4647d112bd1e2bd1153555564bb8d649a130d5a4d24a2e6af1de7bced111de7bc7f1a6454d1ef61da8c34a8a71868f11e23d6665254619c54a7523e3de6e156395f9864947791f55def192176123e9de459234caf0cac930c4dd665392abb236255563ae6ebf528cf15e428c2a52355b511de4fa220db8d91ebf11f55a6e8daed4a2ac67a955a89)))
(br 92
(br 70
(k 6 10 0x116cf30cd4a72d319e69959618a4ac959aaac3951761f481d0d1f579e622cbf3355622ca7678b1916eb61c54494671ed9e21c14e4dc0e668a99c7161839445e69d)
(br 106
(k 8 12 0x13753f0a33385b0e548d9c6759a651d7427cf62912624d4e2bcf74f87b1ee9f519f453eb29cb222d72b41d37b09612d6a7d654916b53eb2a4dd44fd34fa26ea7e1539534522b237a469f21c75b244d93e81ae99455f72d498529fa9c093b53f222bce353c57c1eb29c8a793eaf26e8fa8c538bf41d168b994850ef88902ac88b2beba20511ba9f6924dc58e869fee5490e477a0f5917651a06c31510a778c93b9163bc8b558a6aab1f40cef22d462063ba167261)
(k 8 15 0xa33acf60b439339548583dd3e85a2c6f1852551875a7cce650eb3d8c223c7b449f418e0630d2f266a79edde7295330d0b1ed16224790fa491943d9553e9d18618c77308ef1dd128aa1433c51994ad5388f1ecad8b91619b5dce7ae8cf61555a6ee424de63dd0b1ed56679cf491916155553772536338d3086713e8f628c933c9f0fa19cca2a90aab8aa04ac853d4e298e361d5461a2f61ca8d3186738f6ef0e724d4ee50ab26dca7793cdc9633de925854dc6a04c207d27bbce524a2687d88a7d125d)))
(br 100
(br 146
(k 7 13 0xc4ea59117653ce4c8d5485d84b0a72aab42611a9aa8afb093b5c5912e33955561c692f08b5d926679ecc3d09d47788f3b879aed1f42d161d6ab4fa243d8af4791b51b142bdd635c57bac55b0ec64de9e46475a26b3510898f92f17f0b27c4ce4ec33383aaec8faac3b93eaf3d87722c9f4789f2068b205469d)
(br 62
(k 7 14 0x61d249b29c4cd5e45a3649897d1d4e1757b6463e2cca77b844429aaea48fe4453def61da9d45994e4f93347c3d8cf3746c8f57b147b9de838af8f907b085fa9f1fc887bd3c9b9aa55bbcc297ea7c7c57c1e9217e9f10ab32ac8d95630d1eaf0ba47a9e335109f5d86546c3da3d5e23d4e10b4291e6d22e99a7c75a2d568910b47d564e499a3f032668fc9d5e35c83b0c938ced523d4e3cc491867b23d769d)
(br 174
(k 8 13 0x20e448dd24aa9332f71f33e924cccf2f71fd491fc89d42ecca15f19584a3a3e85904b191f458b38d8a74cccf29f1f578a4ea2676314f1b1e429e8e30e3e45cc329e66af26e341868b5d8671e48b519072aca7cdc83a3d5f151d647d3b22c47d171b518eb194459d48f9b428d173723d1b57b1414e45abc4cca751994739b8af22d56176ef116eb42d1e42d031d68b8da245793746ceb0deaf4ee66216cd4ed4e47ca9a36c56185797e75a3679cdc99bbc779e685c7d1751)
(br 48
(k 6 10 0x3dd0b47c66a4e9dccc23e2e99a2c8fb0c4592730d3a22d36bb08f278c6314bb30cee224c523d16a50ab30c85afd16a319a314c36b8bb23ec39d89bced1147c28d3a45c0e4ea7)
(k 8 14 0x4e559176be8bed8519ac8bb40e924ce7247d19a6a7488919acada20f614669ac517630e0666d441ab4fa88c5aa862ada1ae9dd4d54aa98a8a84d67753592090714fa393b7ba16c529eb79ee85a74a79de83d46c222a62d6481a3e35e77518c8ab2b2a8aaa6f0af37d3c42d53ac90bb091faac5c3687a2a959554d28887b54d0bb588fa3c678b8afa7a2c9399a6b9893493e85a9d13952b2b6aaa2bcb32add69d99a2ac8daec93a76af3786dabc36d5e6fa7847aac4e936bb0752ac8727ca637abc4786eb38b893b3c66afcaf23ea69398caaa9d9d666ccc1128aaacb311534abd1e6ac5c4555f4f4592f42c47d3a9d9ae46d9a5799c7988197a16a311147e4e57a3c2aaaf4451f93a9e0ea43abe76d5538276668a8d7a8c6485cac546930713ea7c7d8629)))))
(k 7 12 0xb694a56d451526e71b14baaaa9d15a3aa2a0b230ce3954e9a447d86790c24dd712958a5773a2b46ab16ab3903e9259a528c20c2a509a3cab4cda8830ab40ce491a6dacd8a8c3565755342eeeaa69f41a4a5619853a2eca518640cbb14abcc2ce46b99a529658b4904fc9d7e5d86baed4a19e512955a1d430a958a89))))
(br 92
(br 64
(br 68
(k 8 13 0xd499349146313141c488add1629cfe47c7d35d2e22ca71ae699f5462dcc916ed31165b8e235cd35199461559555a6ad0699a5114b9465d2288b29e45a8c25e6723cd281b4d4a3d0e7114a71f5ee26d9a3cccf2dc7f0fa736984f96ecd1115bbac2234b1cd035296ed3458b734c5b8b7ae94f4594e84b5c6bb254655097524ba0f4c93e867aec8b28c6994634d765d2289b1cea325cca16e971ce9b628d3252348650f692bb08b6ba8d4a611de759ae295a6e5)
(br 98
(k 7 13 0xa4cac83292672771b053cadce38e3ef710638d3e13f251bca73f89b35c8327ce633b1c26e566b906d30d720da609e9340dd68b06bd4d0b4590b2cd264ac830675596e194b936266731fc8b0de8ba4a4599c39e6692cfd3ecd0bb439162068b558e713b49cbaab1ceb74b9490cf474acbb52873a0d366106720d8e20c49a064adceeb1cef74b9a679)
(br 138
(k 8 15 0xd533c77a0e5b8bb33cde28c9730ccc3dd2e4454616e47d2f42d26a32ec1e8c23cd266795697328615687ba5c7f1e51a1e65596ef742a9c9d92e639d633d67136539466b27eb3554bbaa71fb58eb3dc639ee69b3c35eb24ae92d512642a3eb7a7869c656d4d45982aec461ba8b733edb4916e5197669d56661ed5316e2a8f29f20e3c8c241caad52c6355ee8518e428f28daea2c7b8bb778bb838bb9bc5c399164ec7bb8c8b518acbdd6722ce34b87ba5c59a2c9d91620dc6a32a8a330859a5c9d9c645a8c25c8b53a4c35eba9f798611176b949698f555558a7334612223b81ad1639a7d0b498f4958ee71d556e7d)
(br 148
(k 8 12 0x14f5ac3d91a4fc44e7077d3d439d9cf691cf592b222ed622cc933c6b966c734e9e33c5db4e6749212b591f2c2a75aed239ca1b0b33ac8eb5ac75a7733a4df447d438488341d5fa793b0e7a7ad7434dec24dc719d669d3c85aa76b0cf45a7e69cceb25ec9f10b54d176b0d3538cf458fb4f08b2ed9e69cce936d20e4dd6b53a6647c73d8473a3f59a7cd47b926ab9ce53c41b8d6d8f91139c719cf6d31641d86562db5739e0e33c699eea711e59ccc41cf7bb8f7468eb3dd3e8b08b4988b46d7635cc77b9f6935d)
(k 8 15 0x4ed1123e7183122e44b9a77192d639e9e29f75536324dc3348b4353f0b59073d66668b8a1a6759336d639e9e24d112d2e784d548b871d0d194af1642ccf3debe2870953eeb61192146551163119285146793291a1c65513e3166d74c399d7b93750ca1e1475c956d84839f0b473366ad0f7250ca1e756d0e79de46d255c9d99b1f13b47e5e7b0a1ee7230b3569a5d54d57492da66a49c26e4fb919a26e4f69aa86b8abc5c2435d5652cec69a136d067e6ef6398573ccba7b0eb848857b8a533cae1767199f7b1cc4d974f7770c756a7675895c25af0b10e4d86be155d1eaaae7a48bb38c931c6e724b031c633d5f287712dac2e8561bd8e647d3333ce3a795353f2247db94254b5d066a9f1f32471da722b091f8cd34a792b38cad8f8d0da4a7ee60653ca7da50973d571a61)))))
(br 48
(br 52
(k 8 13 0x2aca726c22576a512b34d7e53a742759221cab9a89d4987bace331245f129699ef3b528a5334bb25c30ece249c69da74c6ef0a55d99a294ad4b8cf2953a0f75d92f3b38ccd7787d2245da946792652a7606770fa46ccf42833a2e53a153626c9718685568a729e918e34a672c339ccf4e847d86378cc8fb1a4e9244d97c4e95f526533b52b1c558a51f485073a48e39ca758613656b0c2face9da969e4d5395362ee50498bf448938a92324e52ab3e891a3c669d672a0c6aa9c9b429531ed0b24e42daecf0be4544b1bd23428ce47b0c3d86b4a50a33a4d3a47ca4a3e8f24681a14679296bbcc428f747d4c5da66948c78f9ec99a3e4ad0747e52c30f64950a47c2d4a8b)
(br 28
(k 8 13 0x9325c25dde25ceed50774b9035192618851b14c2aaab6e854d4a6925d0929ecee46e0640d0e40d1e0ee5f2533b495264ac819de3bb5cf3394394fa2ef54478c4e21dc3ba1c212334ed8e47cd73ba4ccaa514a5392e2c67baec4ce3e30e92a377861a94a71eea363852d8c51c6e0625c1754e55a4c5e692a572a14535350c3a7d258e24c49b0c429267b77971584a7d25ca725351276114f1cd2643d2606276738e54990b6118e1edde72d3429ae26ba0624c8f18cd46b9ca084e5d08ef394bec0d921dd7d94d254a2dc39d3bb08c95c66aa6b1c3d90e0cec31ed26ef0935b8f624ccee5186319555854949893d554943c0c8a9d)
(br 148
(k 8 12 0x30c61a4c4e90a872ac4eb2451b543ea92526da9a9745255d978773d88561a9447d3a26a9d3e90a11f6199e73a7453a148a29c7d214ba12642d5d1f2569ba3f3b039b0ca7b6afaaed254ac71719a873afb2b4dec2174a51339d9af7da4b944dd493b87d2763e30d0b49877aac8a8550a15b42b0ca4b3c872a6858ad61a4c1951211c5d9467bc7c8f42aac8a47c8f91fcd9ec4cd49b6d4c95a3e24e0ec329283a570b5284b976931de9d92e79215aa8b)
(br 184
(k 8 13 0x1270347c28c9b18a28dae849948a11681a8daa24d1f13651c0cba7916e5e5263159228c97212bca4cba7d29eb0a9a9c8c8adb4d2c66bce555d09432c73358453e6697d54a7ce6f213c7b5b5a112e518559222cbb28daa3234d5558d2c29cde4ba8513355d264ad332db4d4d63e394c7739334e4bccd606575255b561273a12669cac37942a948fa0655d0329a9ac7c2a4ac4669a47cef4aeaa325395864a494b7c7e6b4f2c2aa92529f1f9ab5c4ad26eb24a99a8630cb79592bb0a9b0922919584a7ce48fcd54a9d)
(br 100
(k 8 14 0xbb22c45a8c4db1a1dd034b8c73ace54590312681a3e8b519e43b92f1edde20649d4c24dd67b23f0b4588b72a240f6eba48e53bc5d9ae779d86bab6b48efc8d543bf234d177498f94f425251dc8fb946193347cf6ef2168b4983d92643893a9e7b24c87e4d55390cf3d94743927610cf3bcf65294f4990f4981a744588723c935388b1dd2e4e54d13b5da174952847aec3ba5d8a25c3da1662d245592e4d448ef276a49dd1f0ce29cc73dc0c42d6e1351e3da4d3a7d07b91492a96ba176679ef5d4956da48b9a56ab2b4a326eaa33d2f266c33569a5554d23e934ec8d8cf45c0f1a1dc5fb943d96985a2d1255d034e475d24a48919edde54d2f9b94f4ce575525e0c54a47cf72933333c2b4d2725f69242ec3254e837b1c9c96da4a2e2a85)
(k 7 14 0x2466b99a619ce6787bd2491d55395ba14258bf1acde9199e4388b3bd6e89136328cf429e41bd234d58611cc5272d75ba744b94625cfa3bce51351225c9b28d0a5d10a215ca1ec4e9f48720651a158e4ed251af7d5b440dae79d74beb1a92abb3918ab3d3492cd4ee47d034d48f9de7b19ec319f0b45a943c8a728d0ad5))))))
(br 56
(br 106
(k 6 10 0xef1dc9f3dc4f8f74ba2c59936d3071a769f2cc3da2c493e95911ec508b1f46facc548a87dae86b8ff1549d17293c88b1551cde529083b0ad2acc550aaf)
(br 70
(k 7 11 0x194f7bc93515224116ab8a912cd272b0ab28884922ef2448cf18e4bb0cd394a2a792b288af21c8c7948cf8aa1434ccf4ccde13e6f9288327e2e849033cd160929f2062d12b4f9e64189447eaa92a15869d)
(br 46
(k 6 10 0x4f906a309f84ca494b9409731ca34f9558a15655949f48fb1a5e6b2889091f6520b26ba4c8723c83629e42a87a1e49a13e550f62289)
(br 82
(k 7 12 0x85394dca121f72247ccf8c86933c34c2ec23cca79eed721699a7eb227d071871f1575fccc37a4acf9a869cce729d107639a667a662172b41d1f619695761213ad7276c73eca414c6f4b88197d3b495464acbaa9b6728e6ba725f4ecbaac29cc953a68440f7359444925c52909bb5eb2b8a53b93cb14298de89)
(k 8 13 0x1469321c4993ef304ee5729206c542d46c30af4f8e324d16ab2528a89f33cca629e47990e42c9b6199e19e8b3bd0355a14ac911566f2d0849ada3d21652ad03907b42d1677a075907b42d17295590e19471a064b946c54f8af34d9e8909333d1622d3e22c9f1e9ca66837b3cab30d5a0a624d1622cc737b3c79879a1681a2d9e9f0f60ce3312688a5c939bd1631c8b27cfe47b0d3a33c870d74a51542d16ab0ab96c9ca5c9ca466f4e89d94b0d0a13a79a4c83a5671a164ac478f8934d652c309d4a5869f22a94aacfa69)))))
(br 32
(br 78
(k 8 13 0x85a9c35ca7c7cf68b07b45c95090c3a4a22169e422cf64950e89093338e71ce79a4c93a126bb3cf622c52616871ed6e22226b3c6badc87448731112dd9e7b19e7986b63835cbc7b39dde930ce358d75b867679e6445ce874286198c5ba1c779ca53d23639ec3b8e730dde30e06933c9149295a3cd2f3392522cf67388b14e92a1c638ee1ae4b445167b678970feef0b21ad1f31c0c19cfe42b1c26d1148d0a164ce8b61873c5c3bc942c98ec30f63cd0a33a2d266918619e855d9391769ca14b233c31d037392367a150616ec379a34acac2a4867348b793d2740cf226e83d656964495a0e9bd872a1de5f6528594d5263e7b2dc2a88b328d711d1f3499cb091fa6a17622148b9dc44a6aa4a73030f6469121ecd256447d2e6923f7142a2e4aa5)
(k 8 15 0x6f19d64561b8ab2889145c5594452e4d9265d18643926391162595a22de61bc93444aa3ccad24a34469110f6652348a7908b32869569591876164549186691742ad16638c71e68b348bb6d156072b36a88b34d750a0b2569e44dd662ec30f03498fd747990656cd51a24e792fbb10671e91a25cf25b50b9508d2a8b331c973c9615250b5d52ca425cca568831640a55a4b924cd12e579e51a0844992e4d914498e420cf3aeaaa5672a8d18e26d166942c540ce5b8f7620c6ba077a06af4984d4b8c919d3645294f2c512e5291708e8fa9c6290a6f4244b9766323e629ae77778cd11f53bbc34d4e778185515a35cf32dccf429142accf429a434a06222495d87b54d0b75a95161acd7276ad1a45d3248708bd8a95ca89))
(br 136
(br 8
(k 8 15 0xc31cea738ca794f3713a23d0a2748d248a4b0c7d348a34549d3c8699ece72351207a348927d12e4bce71e8a524a24579e429d5e51a14349496494a9d278ad25c7192e478f242a8c349265291a9d2cbbc12645175463245d4b871b151524929454d2528af256569c6a33c83cca45dc551a12475a5c33cba4694a1eaec3ea12a34488312467a24c926aa52f2aa8c31ec8fa49a48d4ea7c2944d3c86f1fc529e53a30ca71bd0a30d1ac725671829e525d294f21343cca4324df154293a38c9b29aa4cad1ab3)
(br 24
(k 8 15 0x9dc5c9dcbc7188d638b3578c92b53a314e351d3c6288d276c21f4a523451dcc4fd84ca28e9e214a52349d5f85299e4f0f68b15e51a7d1219e891929d5681f4a781a36e72b2a7b3d2f71d0c1dc89276ad778c346dce2b48b15a4493a9f2cde611a4493a9f2cc3491a8b71c7c1251a584f222c4f88b20c7f519e445946852ba8d0fe31d4e5da96520c7428af3ca4c3ca7c64549ae8b3b0aaa8d8a88b0b2932958a2bca314f030bb3daa68b0a5519769f448add354929e49d876129f554ecac4f94a13e891e8ab294ad29d0a2148d66845b8c53a67030934291ab357853a148d6385d0e4a5252850c9269e42fcc55b99252a25465545ddd5274ec71d3d3b37)
(k 8 13 0xad9c6a3cbc6395e38cc52254632481a469da7cad4ed3c276e613b6113b7332a9e0bb429469d5f9472be57aeccf315122142ca755a2668db9c4493acf4bdc7430739e652214691e62a146852b44fa2a7922a8d718a522a851668d5d839116492958a1ae62bbc5da7c4f96e52a2d120e73e94738d15a198a59d84314b3bad2453e8e5ae2a62d553b2b10a39d153c99e4acbf2945fa146690a8d2b57622c852b48a9e44f95a55a35c625ca30af24a7c8b2958a53c599cc3c8d297a7d3a0fa8b94eef0f6a9a2c519769f44c7ca78795399e25c8b2948510a8d5d877a5c8b2958a13e459248513e5289f1e867a2d0abb07a42a8d122ecb340ce339c99bcd3b37)))
(br 24
(br 68
(br 52
(k 7 13 0xaf3344e89d3bc0c4bce7538a745ca6378a53e873a9c7d318632288d19b2f39ceeef14e40c85a9caf679260de35d5e75a15562ec47b4c69bad4a8b19e40d1e2995a22caf2a8bb1e8af0cf3ccaa8b66a7c2fcd353cde27cd353cfa236bf34e2ee5)
(k 8 14 0xf48539c4f9deb733c15d5b692a6a6ad777893728e410aa77291640d3e3cd265b8ab2dda629c9f24c8fa16b76bd64779163cce74984593abf3153e22c9f67ca44f8ca27ce51e83bc0c32bbce51c8819de729f4cf12681b4c53d5d2488fc0ccad7ac8698fa3d0cf126d7459547793e6594a941c6af668cd77a0609eef1c8d319a9f15aef0cf03ac8f319a9f94a347288ba4a5314aa70f62b93e8585742c5a3ad4a8b2a845ca6538de9f3944f88524d032b8f68b1531d67b458bb3ac3dc0d3f5d10a1ec9f818a525328779ec51b1477a061e9ca6520619e7b3298a790571ed0b45a067287b77a148a25e4fa16a7127171ca4f9bc9ac9))
(br 78
(br 70
(k 6 10 0xc3103619191991730c929d84fa06691e4839664a8f092259e619449419ec959e64e5272cadcb089c9e79d2c395928b739cf3aa8cf30e9a85)
(k 8 17 0x4945924a39362ca8491964a790f20de45d572a1488b92a141bd6e1beb21ecca1067b159649bd0a0c6c31e6b7083318ae186e51aec71ceef37a141cd26651c8832144985338d875907795eaba3f6f3991fa59434952b9c877b0ccf4289381dc46199f290ee45cc3207254990a1ec6341b24f2450855d8bf4583da2ce73cd3e15b171bd2522c42b9c45bcd26494a71034790a8b14ed7042a2e0671d3c45c9d9e40c41eb294e544f977613cc3258e318e3729167b126ad2f69ca468aa4a52561a6a15866929a35d031a6a32dc53ac91f4ad25b89494d6521bc921f45308b0df255196e590f64932827a72938d339a068f02996c4a2567d1dc9e7b3485313c731e651ce527147033c9612b3796c4d8d345fa0ebe92bb0a921ef7d9cc950aa5))
(br 98
(k 7 11 0x578e60e6d7d090639cc32aa5d35433ee51e390ba4191e1550aa4c5d2cdc42e8d72ec8323c7329083324c35192514640d5e4515e2cd6d2eca440d5e51b252679093948722488b0e44932851a2c338ef51a4cf2a5)
(br 138
(k 7 12 0x9f0e447926d50ab4793e499a41f5266989d94e8b11622d17b08f32dcfa9323d5e790695581a51659abc459de59aecc749859aecc7156af47a145595a3c88199c831d66698e9f2b4790c74f95a59ac89327c34d5e79948c333c47a7c67abcad0cd2149649aacd23bcb32bc728d)
(br 148
(k 8 17 0x2129313e16f3949d5e16ed5325468b10629d09498a7479743bc1a672af31cbb0e6669776d0b2348f7424cd2ecaf779675d0ba34cd52627d062bca71fc61aed1e126a4857a4cf2aeb54559a5167d18630d464791628c2ac67abcd28b072b3ae8a309ba4d92b331c2acd28bb6a1445872116930c7498e4fa2ec4993ec713e478eb31caa8b34819a769320c5b9468b3c991585491776d5750aa511649d8e292c734caf3c8ab11e8fabc1cd9a57a7c1c8f2b309327ca52c8f28bae8c7156cd18e579e66a8d)
(k 8 13 0x729e62dc7b3983dbbcc73955e34855334ba931de348ab2ea3c17d2549893348caa5156228a7accba2acb32bd1e3cc99aac7798eb730c61975465b4bed65611ee51d7463c954a8526e19ebba390663842aec593cdde59a342c86f30c2cce519a7666a4c2994e618de8f1c838c71d65265d30ab0ab264914f230ab08b3710ba378f22cd6419a76248e51a09e9319a852b279126564f228c93429741983915b592495945a36f24d))))))
(br 68
(k 8 14 0xa9a46bb19e5bb4c3488597852c24f6468bb2aca37383ea768547c51b9cc619294cbc690922bd0a7b234e73bbbc679560c6a77787b21ce733cab13aa53bc0c4b93a1e8f2274bf35eb29483c9943d648654686f2dc1e99a5d23451a942e8a31eb24579462bcf72c67b8f5762065d2359a35d034ed643795d3e94f29a482e9242291a9d0f49a19c71a74175763d34a7c6b9e6568f328c7a0ded742a522b43d3cd3e2bc855b99e1e4a98a33da168513a3c90a6513e378f5920f447d9e9d0d75591f0ded71ad9e85348328930321413e671e9a54a8b14d5541e84a35d0b594a45d1a55607a694f85fd5c99a9f4910a12abc77c7d925648513e459a54ae5)
(br 60
(k 8 14 0x9712e518d321b8c4f96e4684fb548d30dc647e166b13e348ba18e7725eaf648c734d1aa718e6988b57b3c4f86b29ccf4b8d50d653b254634d1b1506f48d860ee6f6783e9ca1290a4910a5936292a123e9959240cacd248523e81a924292481a92651a54a1245290a59468b0ad23bcec67abcb8ab31f1aee710e298f651c0c47c6bdbce61aee71dd2e35e4e3be2a1eca381ee4325de535ca81d24728cf325de28c8348d8e81a148a9d0f640d86679ce6a8818ee9726c9d28d9228ea1e84c2af3291aa52dc46152564925419434ddaf5920673a7640e869bd8481aae5c63f552c2aad37725e4619aa28cba52e1452db44193f4ddaf5908b21c9b579464eb24a78c72eabab6ca692c5)
(br 28
(k 8 17 0x1de322258f637b15150c935d794a4ba550f4ee6392972a5c2e99a1e90e41a8c7b8c35e49a424c394a2a135291ca26a52875381996e71de4aeca51551a14154ee4183d1f50e525610ee83d7525428a310e419958aa506396677aec923cd255550a5e4bca14559249a3347798e8594859aae2a8d037a468561885678590773beaa8aa4a7d292655b83b887819f4a48e5aa86fa6a15920f6c910acf10a18cfac3349b916681d24165ce3b8338e749819f43e9a4a487da6a4a855288fb1c79bbc77c0c41a5679acd1a9d)
(br 52
(k 7 13 0x921ea5c8b09637af211f67de4928d12e5798e4599a156cd09f25ca7338f4fa11663d7445db50b2903baacc34b93e38ccf1e633954cd46853a2c918de8d42c545788b818378e68d2768193b40c466ba3e8b08b6488b529867d2568a8fa4da1cce39cc30bba3a6635e1622e2a8fb241ac9b2490b47caaa5136648decf3d84d9ec6789ac0d868756861a46c71863ec0c52986e50bf26d924954a67a2d0a9d)
(br 44
(k 7 12 0x5d2062ab252e51b14738972a9cb291866ac54328832aa9428d3e4388f9cf715b8cf1ceb8adcca20687206832067996e7d64971192b8c95092927988fde443c94a6d26b2b89f54a9d2f20e743a8e52047292c92badc40d92870e6358ae43a953a1ec64a1e2a852b2bc88199cb7123aaa72850838196e40d0b594e88533cd58a8973348a92e56a149aa76528d)
(k 8 17 0x16e27cb730cba2cc9f6a94a40cb30f6776487bb8c71abc3f40cb31a6ae87e7731eb20e357a7d062dc81a7ca54584ad3e5d1ec6f5e48722c9a1568b27c5652e45b562a7d12e458978aa143793533ef21bd79ac89f1ee972b45d92e2ed3e47c8556d662a8d0b7ac881a1c81a0d9239d03528d330c5bb9c6191f4dd6f5915e2ecf33ba3e066359ec8781b245663e738acd253981a94fa23e81d543ea134d08ea7a732516e4399e0df555a53964903ac9143588337a950a106470de41accad8a681d651a9d))))))))))))
(br 68
(br 132
(br 86
(k 7 10 0x49477c452913e779a47523424ccb228bb3aa040f4d224d1125e95d25ae679594a44453a692357e146810f74e9a64b9a596ab13ea8a2242eb21dc85d6529444ea2ec8b34c75255025551ab708d5d869215ee7591f4ae16a5)
(br 78
(k 8 15 0x4192b1f10234a7c1066baaca5146759ee9f4288335ca529c9fb792b48d0b36e4e4bafc6d92e938a9aaca527d9667abc5585195e211453e52b1432e5649cc50a240b2d3e58c93a8daeb70e756d4bb0aa252c85cec9b934a5a7669ac85b884a512fe89446bb5222c596a75a4a94a81276978cfd69a44ce6f59a496126f510e727d539bd646d8ef99a5e2fcd79ba5749be8a50e55115620d64bcafab087b32c85106b2690d222a064a0a35919e1ecdb33ca233cc2692571123e4f99e81aa8aac7c97c669abb)
(k 8 15 0x3bca726c6da4e9f13ebf067554bb4adb64fabc6da4aaa8af18a92b707b4bd0b5b99e24ab684b92465aeaa2211ae41d646b92f42e564ac8318ca44956d10ab2889744bd2918a2275559235bc9db8c719473726e7183dce8e359144b4862676da1d451aeca42ed5e43a468b8af2eddf114fb1450d962dcbf2adce2edee53dde27c579de758cb7baee6e2bc7520c9f0aead31f1f502acaee4a5f452f52b4a4ac8d741f4a240d86563bc953942ed2b458bf7287722d565f66e2117e5791b1de75cdd76510ef8fa175907d50d6714e859df1f5da069209f95aec65b9ceb88811d1f398652acba1cecd36cf627ccf26ef765aec0e6309ed7666afc66abcd223f510d34926e8fd645195e46cab5dd754d17e5791b5dc950aa5)))
(br 102
(k 6 11 0x2b4b72bc29d1622d7e5b8db5799424cad2bd160fa53a7c57a2ccb290d2978db3d87b36c8b948ad2ec8babea673206654cf28c8bd4d171b0f6348f31a5534bc7b1b675a7c628f085a4c775b95a81)
(br 82
(k 8 14 0x2ed5d13a57ccc8b45c4e50357d3c5794645d3ad70af77aa62ee5e8589d23d3f3b13b45ca65389d3787b27c5dc7cef4583d8f2af24e75aec157374ad16a3ae83c8b4458f45b591459572a16d939d6bb28cc22ecaf15c731463da751b23e4a310e68d893aed161555e23cab1ee4f83ec951f9389f75aec779b63b93eaf4e9a43e8de27c390955e0fa7346d765683b93e7d11b5795a1ae5d55a2c5d9de6f10991524530d26f15e1a5565da2c4ea3647c94621d6ab2ecc28509d1ccaf77a9e40cf393879214a36b899cadd711)
(br 172
(k 7 10 0xf313f3b47d5740c42d3b21451c0e4e9b0ab53cde2dcab2b62e42d474ccc55464a2fcad45bac36e4e45d257591f4549ba9e75ddcd2274e514e459546910336d3a429f4f645d254cc92862ab26729266a7a77374f892bcd032668bbac33e06759b74f23f3ba9abc93a068fa163e881a168b1f69e274a9abe2e5dc9f42d4ed7)
(br 62
(k 7 12 0xb72ec9710245c77c943dadd3a19422e928890b6d1167b559252dc94afc4291e3daad3eeb16e27d769d8bf2dc94aee4e9b12e29d3ad71de3bd3e13392b6c33a7c9d84ae516e6d2aa9294d55525d491f4a6da8513e439e442274791962ed4d2f1254e9a44a5166d9ca394db4e9ec8236c3da7c499034f9544f9e4ae9c9aa88f0a6978ff29b6a14a2af)
(k 8 12 0xb72ac51a9e8b94ed70eb9294e8713a26a2242a6c5b90e29c39a2cf645c49a2ea60632522d3eaf0ab2fd3e568bb3ad0e275ae2fcbb4d95511653b5c4e9ae9d9ac8dc7c5391692a3d5e5a55d09f0bb42945d66b92735cebb4d545399e53ca77ba1761ca9a445832a2cc23c845bac45a2e114f2afa4857d4e2209f45baca994f45d3e1bcf2af1885b93e45d3355bac871ca9b039a528b2889345c94a2a93a068b29c62af2a8eb26c93a5253d3b398eb2673b55abc8226c4ed561ee67b5d1f9b845a146d47abcd36d))))))
(br 86
(br 132
(k 6 11 0x10b634ea28f2b1ef3726f854953a4dcef94d843a8ef9484ba97854953b5923e888751871a0eba3cad432a737352c8ccd3b551d63531f8588525def51)
(br 82
(k 6 11 0x1a4790a218c94b0a72c696d61539d09845f525428b224961494f22168b23e9d86225e9ddb692889d44b9e44ceda8530d44d88c728c972da852dac2d24c329)
(br 172
(k 7 16 0xe69ca2a47c829d103295443a90a4088514e810c8751029d1682bd4e9998645d33328310290a9d31a75454d2149a18c38fa7482290a9a4e30b49189026907f348b2409053a4cc8fd553523f8d684ea292511044da0652466a2450da1b42d4e8cd4287523e99a751534841584bad2502275c158494d24f3b109eab8618c4428843ad0a813484bc2c57ccd1f209555d475d0aa325)
(k 8 16 0x7349944492c2a4a2a9a89347d49aa984a89a14a4288b351bea6a0a445986aa6d26629f519295129261aaa14646aab4991a8ac24cd4fa4a0422cc226aaa984ea5550a53d3340847cf61ace6419845913a2c8310fc6ba3e9330892751373ad16578d71ac30964aac7d3a4b9b41be9e9994e8120e044fca4a2c186a7d4529a4ac27521685309495543a90b42d44b22494f08b4fe933329317408a322c75a5c49204618972cac2d89e45a18e611539b98f150528a8c3550eb6118e5792f2920db430819cbf93a76a723ec313ba4ccc9d8c34cf0a4deea1af855d64a0a41cc811ec824505285aa8b8ad2451644ce06b8aea299a88599f251ef37b0ea53a6a519584292c28c985252c38d186526660fe450da290cf7790b6dc94618c7529d3a9191864df5230d8e3ad2e29d3330d5e66d262a69))))
(br 82
(br 164
(k 8 12 0x30c929e433d0b168d71e46b8d6fa32984a399e1964fbad4f4ee664bd074ae1640cd729e458ef9de148dadf255f63e9d1764e892a74b21de8b116a32ec3be764eeeaa6a74c246d370ee77a74f2c513bc28c7b68eb4ecca1a8eb3bd8a5f5852fb6d276c2ada7d30b2512f4ee6e63d74b2306aeafab6bacd728f4f2bac1adb3b2885766eaf13bc2afa9d25e9db1cf3510c33c841144fa4bc32cfac33082bcc73c88b30e1461cb20fac330e06ba0a35d186fa1e43a90a3cd74429f4638c37790b45986db29)
(br 176
(k 7 11 0x181214692866b9843d90424b7208479428d24dd514a4a993f47b989d33cc50ea62d1c9593720ca702af272545474e60e51e4a13e9d1af299591741c84a9e331a479a0e7b27e6ecb0fa84a4a51cf724a95c2d3a14710ee5816286393f073bc4fcde526e485a8d5c42cc2252628d74ecaca993f37c089d1e485987723dd0b4287ba16751ee85a74d33b246a785d98aef958ef3ce6f11)
(br 140
(k 7 10 0x1b9214a6ce484a7246d395674275181248513a845924ca194aece54d30b14428d228fb9214693083b9a4821a48506732c7b34906b2536729d20652d5d8482118661b1975536760b27d057a993b3d93b4fd8661dc84e9645d93a7d0844e9ee5d9850b51)
(k 8 13 0x13a7d2143a93a27435428c43a93b1107da8a221f50a510c732849b1cfa535354e894a4a7d429846553a1e44ee54628d23cd746220cc52bb2b0c5ac8c5aecdd07e089aa5261ec8c6aa2c720e8f2a3370f22573b4cc53cdeba444fa22d81215d930ca6da53cc2aa29a98e42d1e14f510fb4d4ec7c53d859493b2b12642b2aaec1f2232d03085c164449cc34ecd42eca7a898b5d0c329d3a62d664a5913a2baeb11f50ed33b18b59e089bcd453c31cad64aeb14acabb29d4861314d498e6a66f5d18b5906066f5de0b5329b68639852907b49b621ecc7ae9d463935949f454d7da691f41e6a9ca77220ea70422c7d65b53594e53a6908b3a98a565394e8c64a41))))
(br 78
(br 132
(k 7 14 0x592963dcef9d95b276f79bd844dd334b93723f435d91fa5d647789baed4bead4435d6746537b0aa24dc99c66b37d1337784f906a9a4651d1c5c7263a9174352cb5aa733958f73ae6f55352c890b6e485a890bb092747eb3250f78f813ebb30e76ef3de334d)
(br 172
(k 8 13 0x1943d8ca7d0fa850c4c2a4a3cc8b1ec329f485109a43489b3ea049ba3e45d0747f3a4dc9340d1faa85b9e41dd961dcce1dcf669928b9c1c6b9871f2ee6acdc328f21ed024ef3a18830d4e671567b34c9752410f340d4e7588fa6ea76b91f2670761861adca31866ba9e4a5912648d5eab89da07432af4f778b5a9d17246819d74f9b8aba770b277472fac2d6e4b6113b578a9ccd25758baa9b4f495ae54d8749196137570fa4f29d15338af0c79399e3ba9cf60a52524aa69f49230cb224e8aabca9ad650d8630e66bb2dca3289150de53a4aaf24ad70a734b0c623acd724e6ba6d0319)
(br 52
(k 8 12 0x5a417c8b4ef0a2eeea92d2492aea9cc644e569aab0a2c9070f753cdc85caec22eb618c855baca794e4ee66af27247e7699b0e938124a9993361893ccd155784dced275d861d3caa8cb1ee6aa6c9cb0a6aa6ced4e2ac47abcc330ad71af554d44799653d346224a9722c5fa14aa9ae35a6c539e629daa27d9624eab24eaf186bb3d9554950a7d108939f49b2eca740ea407b209d799aa9715a42d32753c823acb355d48a72decf24a95c2c53bdec395)
(br 62
(k 8 15 0x5a4592565a5518f82cee64b911994ac7b75969618c36b9379d8d73aeaa25c9bc0cbbba91f0c240ee5a192d24baa725d6a3190f65a73a5362230cd749cbb1866ba9cb2524af10ea73c9074dd252965da06428a44383b935113d9045d8c349cd75b8c3206d7539641cc8549d6e539e44212b5dbac2edd69da6c27d972740ea453e6e5fc7718661186e5a49495c6721872b4ed39b48c326f4f4ceaa4dc53e6e9dd849b8c399b1349ba8a7c1cb8ad31f29f379a863d3c99c1c7ba672b1866ba7693c7e9b8132229f91b88759644448240ea416772d4e46aa1648fe46a216e5c57653964d4906d229ed71ee85d54a7dd429cf7a7cdc53a9f0728e85b7242c96c395)
(k 7 12 0x2aab49043d9265450a4084d4c240da493b535520e444286b5b94621d4e590a23bc8b1d677308510a249428b729d03611398b894a969ca6a26e67636188fa9caf30e9e186592ce4ddae4dd8b614664e0592054ed72bc4185953b0c9b9d86ba7693c5c45e4e9da9c5794f4f15e1acc54dccc3d8e6418ef41d1f3691f3ab0c8381)))))
(k 0 0 0x0))))))))))),
    (br 156
(br 88
(br 162
(br 140
(k 8 12 0x4cca714f2b2c317196b329abe964342c8d9c8f2cefa3bca9ec591bc9b9b089994e50d877d1474de0655ddf7958732952fa48d8f324b9ee477df6a63dc77d6e9a2ccefaf88d15e39ccb668cf3dd1a310e645d566e5c66d20640d5e34d9695d8947b0d742262e675de29d2b26653bbc3e93b17b296b29c2ecde44c5ed23bd2bbe917306bbc8d4d22f6929f7d2c657d772222fc553433ce381a5629ddf7d22a9eda473d7762a9)
(br 108
(k 7 11 0x7129489a3495a264f62f5d22a8ba0e9513b8986f8baa44de2e5291a3dc30e2ee54a899c4d1754869c4e6b810fa45ce25c95d508a1a275dc896741c81a2f3750ef20f744ebb2baae8445e560e65ccae0e41d178994341ef244c2960e818a573c5d159edc41a67bc5ce54a87ba0723137d0c5eba22eb2caee21cf2b19e93c4e6b61)
(br 100
(k 7 11 0x33e47430cb878add764632d154ce2e57517ce8ae9de75c5cadc8eaa2cd0f48d6556ec32b22e2c347a79865c581103394f6c1de55599c4c22f79554a3d86ba44d177287d14a7154cdc104e2449424e95a3ad4b3d)
(k 8 16 0x93bbd034ac39cde2ac5c45ef2aaafaa6e44a695bbcad24acbcd0f4244c778d389d3d2bc08a3c5ca71a74f1432ce2a679c6c3b0cd450f3a45eaa234a59e93750d2b4f48a50e6a19e4ee6713247432b60c4b3285ee99cac52cf72243d13256308d2448e748954699d68d0d238c6acd29444cfa1a679469174ad9a45d89034ac52c5c95914a3cd6c35d0e25288b4cc89a07174e899a8f171334e94b23698276671716f2361b94b3899c4e9e53e0e48e8648ccf22ef720e45e5689ccf2248d2bb0824ca52de665acb729657172570f2065095f239edc42be1e939a9284d487d44ec453a6643d87919589f0c0e6495adbbca908b255872b83877df491a4e55ec571a1877c8c778a559c3e7b29))))
(br 157
(br 84
(k 6 9 0x6a4912521f5c655b34a6abaa50c93e9222ac7d25e8c9568d6694d5749152ec44e95671e8454d965d965948559c59381)
(br 114
(k 5 6 0xc31136189d64e0430e4650e2e56ae489a0ea1ac2a5)
(br 174
(k 7 11 0x11145c2e5de54c7bae4d58785792a2e4a34fbdc7b94e5bbbe462acc9594d98bcac40d1e3355614a55ec6523bd03649170ab4f96681d843495681ec573250e32ad9a27d032ccad9eeef38d7238d4b431b22bcb70976993357bbd7313)
(br 74
(k 6 9 0x535552abb15846caa2466d25346ada555587527d22e4a47bb665689a0f811b220f4d58632911c632d1e41e52a5)
(br 154
(k 6 11 0x55d5356c89a0e30e87850abb79eeadc948395b89b234d0ab999eeadd555106919669aad3e59a063bcb340d8643d13a78ad9565cbbcb340ed634cf73662f61)
(k 8 16 0x8cda591445512a6a7943b2856df589aa8e33669a55456c626cd372245c69bbc77d348b9df55d083e98b4d88859ca5a127e7bd96c2b929aaab2253555d094d8894d64438e9b1113ba1544fa364d5274ad29b1134ea41de2e68591584ab94e8f38dde2c27d2c2794f851584711e48d59b3489a0e2cd03929531b264aacadca4206b9584fa59a765781064da76288aa2225224a4d524469d48e3166ab668d932459a5729c09b494aaa36519a68a5335555362227cb345d03c0aa2592d2a88bb0faa1966d309f3e966d90f2444fad55c83bc5c584fa9f3bc38acd9a534a7a9b910fba15475259cd48e2a6aa2b0e2d9d0fa38acf025a51111359e05512c8a18cd59da57d1b2b0a33650b3b0c94dbad))))))
(br 147
(br 176
(k 7 13 0xc322f6514755c953d27b990b751db2668eb48d472dcb2a524adb38127ecd22e14b595b5ac1733d81e0d7d91852bdea645cef17303a38ef94d7439eb640ceb899de95a0f3514a296321f4799ee9120e7be047ba95b2950556497241d4ae5)
(br 192
(k 7 12 0x56d692c67ba9e5be6e316b62a6abcdc62aaea9cacc3d6eca44ca9cad07b4e1456d4f2a7832a6a6acb57898ccaaf5320677d34d3947659b9353960f791b26496b15272b24a52deaea7ab63968f3d05bcad5316f994d4e55c935395b25e438aa47599e6c9ef3513ae564d5454a6a4d57325)
(br 208
(k 7 13 0x24a9aaacd526e6aea451e06778b7958891668d1de95a4a1b32b229f43bd5ec5ae86172892aecd919ea39f483a4a9d9aae44ac77a575d1ce75cd5724ad56cd0d9d4864c0d2b1ce51d5eef0ebaacd57240d35324aeaab1144a4445c92a7b2b395355c93a3966ea5)
(br 216
(k 7 13 0x5dcdc254c5a6923366baab4a488a52d5135b48d5aa9293544524aa9b2847cdcab4a4d5d49f4918551e4d98892b45d6e39d03444d90746286f117112dcfa468c6ba72ae44f96677a522a7174d51e4ad4f50d531de95d757213e54cad3555b34738ef578892fd6f679b2b2a7a1039b9ccaa99aab354da1f48d549114aa6a911ee6c83dd9753479032a4953966e4f65239572a5)
(k 8 14 0x193551aa94ea4bea465b8b748d992c9ca5f4abc8cc91cab7ae8e71775b4a4cf9aae4adaae4ccf7579ce575555f5b2912a66145bd75355ca522575d4d43e8e2a955b341ef5ddc9926c95b1976f4783eb6572948494fa316e53aa5156619962ddd67983b8db0315e538eb8ba2c799d6952069fa7cadace321b48b2548ba7e9f2cab31d679c4e8653cb4a6a466cad49f44d55d3d8afab94eb9245de2ad4d594bb17255b6428f0a4ab16562deade14b594f6514a598a5729df799b8bc9323eea46ca6aaeae4ada46ab11)))))
(br 167
(br 102
(k 6 11 0xa9a6e71b9c7989221dc64ad1544d195ca6eef1c69b852b9d374be5641d134be6a3ae7e9f11e2e48fa9a6f171c638db243d17508e38890f45d3765acc32c65a3ea66066e7197925687e4652a9)
(br 92
(k 8 14 0x8babc95b9d03364bea9b9112b94a9b8112b5792b519b3111b2a9a2ea3d849592b40d17c8895b64a388964616564bd2b89a2e45c69cae4a2753d5342ce5e95c4c59a66536570f29a97a571716645e57251888be0c535253e91aa722e6c95e81b4c8bd5c8b8c56164a0e2c5be90f45d914669b2b22dc457942819b240c7b3ad2b1892b1bcb73248a44ca9c6497a5717c892524b0f1671332292cac75a5717b891751ec258d3f2c69fb641f5aa52a8c256453e91aaf88d74aa913bcb1261cd3535551c75dc89131c755537024ac95c3d171c6579462cda725b889f142ef25703206b3b0cd451e2ee5)
(k 8 14 0x584478cba99aa719f48ba224ad938119e599c669a4441d3a9b9c6a52520e3c2b14cf22e9ab2e22b09795a5514d52512a9a95355266818e34dcd54a56195ea4fa45c81e2c929163ddec92a6f6b26a8bb2c648649f6ceaa942324a962caf024d4819a67b1c68b1c72b4889a9378bb2c948a19289d4a4fb2b52abcd4862caf0232c5f996a8ac33717e65a3cd58c88f32c5bb56224d4a926e34836abca93ee049ba944797e59a4592eb0d34ad4ac08d348839e562ce67810e67d2965244561226d49f499a0e8be041ed2b59a944a966914e82278345491a9ac3033951e0b395a4a89b643be5697c45c6c3)))
(br 117
(br 192
(k 6 8 0x91b0d6b27a2e4c98aa225ac81a6b4789ccc5c58a4dcb8cacfa34cc34694a4f6222673d4ac5795272cdd9317)
(k 8 15 0xc34f45799743206658b9d0aa3370d399937b5c542cca12be564acb39e9a19b857cad3d3433764c5c4f8ef45eca54561ab93f3bd178189b9c6479329127fa92bab911ea55789ba94cd65c6497a7e3bd2f4fe563be864fd2f9ec4461a869e8cb2be6e30d3350c95a6697cf6220bf2be6f0326661cac57bbc55ac261903b5cfe324bc9bdad338a9650a12cd732b41c2bce72857252cf48ab42b0cde2f77246b593d1732b2571111e718b35c916334b94cc66ba40c5ccad2341d8616695c64c8ae315446662cc22d8a585662dcb36acacb2ac247c1cd0ac3378bd8c13e59ae45b97e8bae8b9294ab859ae6cac50b75ca6a9bd1e2e4441cb2f4ded638d47aea2eb94c857ae53713ed50bf2bd726acbc2bc9f8baac575115c5734714a284af5cade6713))
(br 137
(br 92
(k 8 15 0x256618af4c8af99bbc1175777c5c33caf358fa479162bcc70326692a7c69acc818ab9433340c9299a50c5cee266ef0a177c5d1619f334953e3656634cb3903629672b1de3b93f5722dc48ba0624cd940f221035fa2cb327e220cd4c8fb5704517e77a64999f6cabea9b11256998d38be07324ad6b45c50a0634e2e95ccc50c96e25921e0fa778b893284af0453e9dc8ca5699a2c5089988965de24c3e91b1119f472960640d3f2c6334c557bbc95bcccf4f91140d675d059b24bf9993340d86444af6788b2ccd928f03206af699032569f71cd48b8c39994a55d5ae5)
(k 8 15 0x2a4d340c51a4c4f9163692a54abc2a69aaeea45ad478185591f5d1b447a54a9578b3314c349a445b9261df5d1de6d2a55e65b343488b97f032c87323d2a4dc65a7552a527aa38af998bf4593222e4baac8ba748f61953117695445e4da28dad0da3ce64b365554a8cd4fa15445d8628cfa59266692568ba6e99c08468da1a52b192ba5f99e2ee2e592ba4d4fa89488b325e67a7d9a38c8f2753752c4436a6a5d81ca56454d53a45d5226ac345c619de67ccf0222e619b4b0cd4a9488679e68f4dd9a0823ea754ac90e53a9174cd2a45d374e9332a7172a88f554c1aae69de433d3a479649ad84aa89ad555dd895b51f0257535b0ea4d20e647d4c54b8c4de56495658be04fa1c6a966875154459663692a54c6445cdaae953911174d51e555254e96459a6a23e2f61488ab9228f0822c8a93ea7499cdd4ad9))
(k 7 13 0xbbace5b8a34f65e5ec91584e32acaa94262a86b995bbcf312f9e93f928b995c0c999ce8ca4a2e561a1c5c5c92912a9d2e65650c52993535bd618bc1c8387bcd441e4b3f4f84de4a99bdcf3599333cd2341d5224d572328f15d8cae5de1073b8ad5d966b91768f167372ae2ecd)))))))
(br 80
(br 108
(br 162
(k 7 13 0x50c8bc1c61c4c254a99ba877d09d235cb650f7ae9073df121af2b41eca8ad24899c63960f790e340e468a8c389d5432d0338c326baf7918e735d072babccf62e8a8a9d8caf394a989e442bd5230ca54a9139a89ea6f1744dcb8120e5947be453d958e30af9ecad4391873e45074f62a41c839af911af3d89dc44a91a5288d294728e79aee4724ad23b899361)
(br 82
(k 7 12 0x12f0b29ac949ec5c618b79ef2b8b89f22ec392d8c15e9fb0c9f2de56524594d64a2cccb8bd3c91a862c2c72e4b0c8d1795949164b0cd64b3b1032cc622c90748dca9a9294ac9c3a912188b240c9fae5615f445e5e95a673db887b4bc5d98e5c5735d0f65c65f3d729611c6ceac37d2c33d4a8b991295b5d0338e6b13)
(k 8 15 0xc36252931235e525d0f6739266194420ec3368e53a9492eb241766a72a648ba52b89a15c529469894a5712e88b9b535394a249d1354cc327d9255099dcaf2a486b98e3253a71d974230cd7117b1a2765b883b944990c495a896526e92aaa4ad17b294499254b2b942e91aa9c08af35cc326529d49f42ad6635d766289f4cd2b48d3545c8b8b24aa6b81073a961a446b8a9799ee16464b13492565f6277125689cd455aa4ba17659a7c9306d63a52c3288c31175598e94cad3711755c4d1a0c35392b559b461cd532cd13a20f3b5752922771394fa53c5bc4cb89644fd6e55aa455a064ee1e92d2444ec657a7f352e9032a4aea27350b29ae241ee83c5ec6a789ab0cab2de277115d2c9529aca51ab9)))
(br 92
(br 114
(k 5 7 0xc2b29f49e9177ba14799ee9d0fa2473d528a52650ac714793a26d7)
(br 154
(k 7 10 0x29c5d9c64cc8b5389929742611de838c74fcaf538c37190722d6315618952af5dca42a98158451264fa645a10efa4a278122683de461d851b151ae1c51358441e568ba2c99c0cc71794966641d2594a358651d1515330d2f77ccc3eca5929d)
(br 84
(k 5 7 0x24c9f234f3093334baab11ab72668b92345d4e1ef3d45529469714a50ad5)
(br 44
(k 7 13 0x1154299a9908f334aa30d3a690c26689d34a538522e8a8c52764b4913d4693a28824b1c971345d2347ba14cd4ca53912caa694d18f659e955595430f22a9233d14663cdf0a2124ccac9e98a4ecbc5bcce9209b651c6295773d27b29aec443ad6353e5697a6605be154995d3c95a5f458783ae7b2b2c666cce2e58c9ea8745918bb0c395a2f3d16f338989f8c7b1b0c9f0bab70a76392e5da964b71)
(k 8 12 0x43d2524a8d3549ea945d93a7ba1e3562a9294462a1e2162a29cf73164a99266176613149d4f62e4ed4587a4ac91ee529aa3345199b914c8bb354cd2884d214a527b916489ea7cef13e3556677d86535d20e9e89ed1462d3e562574597883a7b3318a4e8b7b28eb9ecae2e58c9ea874591861a2f3d1872309d61a9f2f0b77798671cce2613a551c4235ee4e9444e90ac91926196e5d09ecad8e58d135da964b7114595a5e3229ecce2630e462eccd2762e1a434b14144c23888bac29edc511349540c2e33dd32850818d2bb31e7a10ac794a96ba5949d18a9e8c94ec3c77a1f2f0c76294e276c9295764cd864f6071706930aca2de6e99c56921d)))))
(br 148
(k 8 15 0x13d1519a935597527d3344dd2a9e8f31ae951d7851af3daea6aa506bcaec231e7a5e49ee06ca514c0d97323069594ec70d2c50d24cb0f0a222c0e64c8965c09831eca750d37a8e14b21f4a56754f21f3d24a9b8e33ae7ba1137c2d44598d7959de4f46196f2b0e8b730cdb61ae89bd4430c9f174559a4a5958ab2de6f610dce75a11ae77d86562dc71aae6f5d1b6718bb32dee4bdd73d27ac8d152b090af31d4a66a8a2140e50aa52f2cd5144ad4aa299a616a2b88c6ba26f8516195a6f5d5947b9d73d2ca4f54f4df0a1667b29ec3208ab810ab84909b2aba7d2ca5e6bacd27b45368ef41c45945779667b1df770db839e6604cd515dec3302a28f73e94a9f9ab2411b5dd0857743093e93d14fbee4457dc68a2c63269f25684bcafaa2e459a127a7c1cce965c2caccc94eb2cdc4ae12a794f3d0c531cba46c9702a9)
(br 132
(br 76
(k 6 11 0x1230c23aaca9ecad8e10a3e8eba1544c2a7a6d64bdc958c391b8c6186d6492b48d8ea714a45d2fa48a52c88b28d2ac5)
(br 100
(k 7 11 0x17d267452c36522e93a6697cf462a66a7a864ce6e2f3174be7b851264cd3d5953a4f54fad11e9b8b32dcab29c9bb14da28b3d27b91544635d26e6d9de4bd33498ef4e94ee533ac282eb1e7a274c512b49def3dc88b2cad3724e95cf702a9)
(k 8 14 0x1170c431ce34df0a6d2faa2aa4595ad368c738eba729d4548c772a348ba1e0aa1a876ba72a942c952394ea2a4e5468c2964e552e248ba4e27cab6598e2dcab628959b6638b24aaec63a9c63a751a25ec327c6198e6d09f5d8c75396438c92952e88f31c8798ee339d4b1111e5395e738639b46399695559b51254a184c50da4aa7499a5f3d6189f13d95b1c4789d3daeca718e6599aaf39c6b89515e6d62853c9d23638c7246af6599aab0c2628c732e7aa513a45e9231457cf4da4f52ac3c091735b5d15e32ccd31d5615ec5619b495b09a46688f234935d8bb638a92cdce31c93aece74f8cb35c99a578f12b6592b639ae571ef275b857b2c4ad767bb1ccd5288f24c49d1345e7a4ae669d13f95b8d8651)))
(br 136
(k 8 15 0x19126e71e1438cdb651564e9c7351ae64861275861d469628bb2ccc52c8bb0d23ab152a2ee6a910afb28c7186af1688b22aafbe8af2ec9211730ec645aec970c33693d4552a9aabcaa7289dabd27117131b195a7a89b0d3a45cd712b8a8d59e93ac313a3a9aac548855aeccb1c6c3354fba91715f58d24f650c734932c5958c589927544c2afb7911a29d3e4c965499bb346282dd5663aecc589897c4c97cadc653d2730a49ef34d9b8c717663d241d6a7639643c8611e76a24a567aa5)
(k 8 14 0x12b48cc2a7b1722a30e2f4910aa91554f62e55599276466d156369714ecd499844ecae52a742b8935a89f49a93343e562c6c3266eb4ee4651c6a93e61a269dccc24cc527626a79af3d8b93d0c7349222a9b46b9034e9ab491ae83a27358a862d94a3a2f3d3237d14e1b58a1a47d4e92b9eaa47b93a53b947ba8f3593e04938b19ee45d6c8bd1c91d45762ad379993b1569bc9d4e08b95b1c3cd5328e56ab2a3378ab3413b2b50c2249d95a5f0f48d377b8ad2269bde5651ca2af22891b62dcaf30dde7ba7666302b0cde8e40c6a98eeb35651b5c6bc4c2bf49c0cde2a176af30d1343c9993750e4693bdc638892e90a56bacb8a92aeb5e7b451ae4798e18f17a4889aac8f1ee9eb1d4515647a6ea2d7492d246209991a2ef713e7bccca7728bb3de6aa5))))))
(br 72
(br 84
(k 8 14 0x30842b13b11867a5d27a8d27a3094416d6321d76678a4aecc22eca4b3e7a2958b090c54cc646ab1a4cd5b5bcd5628d50a51746233cf742d5ca6a8b735267a354618ab245d8a571846ae48f2ad9e41d2b738b938c92aadeed92ca1925dd9632174d55c8e71c639f0e8b19e799c7630ab5f9922572759bdc4adce7999eaf6c84cc6447917465499b9aac96286798b651135159ed918a1750a559b1185aab90936d99e0524cabcf78b8c5b594e3ae9ec99ee045251e4f515559136a877cf68a27b4519f136c91722d3f44ccd176a788b8999a3354f44ede8f22675b8c4557e5d8bb33e2666aae322341bca724aab9e8ab309748bb55721761cd9433cd557926a4b161371)
(br 132
(k 8 14 0x2e49ee159d55463d579e8e771ab79127a1d53d5298b611666d9df512a223d91494ea0f64fa3c9a595725454a5686ad94599de4fabc22d5e5293f5730b1162dc42b53a9ea6e2cc3dd658bbbe5e4f4619769d2c2b8b16563bc9f12652ace4a22461cf4d52568ba94c2912a8ab46a9172d917b19669bb14634915a5293e599d6314ad295760a562a7cb336d465f53d2cb494e85244d4edf5ad6245293a511cec2abb59c88222e35289f6ab141deaeb2897c3d17a491773a229db884dd66a52b49da8964126468eab313e598af6dafc6b8e7999136792b71b0d3a36c9f28cab15eb316699a4ccf15e51a9c24f65136c220a329d6491727c4f9464dd66c90e3579d458511579a58a2655a6d0f75f844cad760e44f986751a58a176d527cab15ec34e83093ac35683ad1e9b9c6c514ec318a539eebf2761755e88aed4a95)
(br 92
(br 154
(k 6 10 0x990c99985d1559e33ec288a241675b6789327c5c64a8d26441f02b8a22c99991740c9fa3a7446892acc5864a9f2eb64c09111446126692646b220f59146c315)
(br 44
(k 8 13 0x126ab8b1d66073d1aac50ca268e72892546a7459a2ea6aaa24b03093619cf17ace144553245d3d2751528d242e84e9f55d2887b9473d1233289ac5275320fa269aac52758518a134859ed76b391266be8a6f3479a667a2668d08d175b28a98a7d734799ce99c283548d8a98a4e9f4739e699a496522648eb228f133d366bb110fa2ca7d2695a1ce79a4c8727d3a29cf333c4fb644d029494ce38a751a1f5252e844656a327dab71)
(br 164
(k 7 12 0x39c79a7c56b3c37a221bdb2194ad9e89d8ab0c2b41a92d47289250976b1bd47b8915276228d18a3162e144758ebb2c462ad509f2ce7a40c43ee228acdb25d1558a93a53c75d355562aca0693d316ba92b248a93a34c491358a274c5c889d3162299186978c5274ae9332f88911584c5186d92746b9126c93bcd27a88ac35d2662e30ccf3548d0ca88a662a1444eb24328ba9e93b811666493a62dc64a09)
(k 8 17 0x652b42567b2aa7459c5d9ee67a2d0f9e87b4e89f40db28d18a5953ac914eb291713ea79e8ab30ca7a7d036c9748b895d3d131558ad513a62887a345d256d59e88d175b23144ad5e45ca78185d136233d11a2eb679a0d2668b89f2344f97489d9495d34b0d15b239c47c5d3a4ad655358a7d13e1953d275860f69d21592154c56a9111663314d6c89a4ea2d0f468a42cd86679034f9920f6550e73da342ab253a13e5562c944c8654659db28328aaaab5512235b231bb11c7a12068b9de4f967999e89ed64acb54195b2268d59e9449909a55c859e98ac9c88a3b5428cb39e946c2144c959441d17a191e6b9673d19a3291727d0346b6464b16e35d))))
(br 108
(br 74
(k 6 9 0x27c2bc5323c7b6191767883a2e3eb0cea9d1175d8559c65b2faa2d348bd8d8649d130b2328a42cd7566a5)
(k 8 14 0x539562254b030abc88a5b0c5c23cab8b8e32ae569f04dbe8a52acca2968ab0acc55a8a1568b8b91335ca581907564cd2228aa2ed70f6a5a574f5153e564cd35c99a5e95d3c8bc4d4559dc41af0327c9dace4a1945da3c325869d166ab8b8e38a89d22e45d8645d9b632aabeaa2b0cecbe88ba74e3b8d3c8bd14634909d53861a7499558ab29c778b835c8f55c5d1649cc338caf29cbb0714c8bf30d3aab4f8938ca39cdc7baac8f1e67b8ba3a8a2cd3144993e3aa7414a92194e2648d73032744d7e99599b42cd3e62822e8f20d1622e8f4fb0cc528a60551444526055192acd4a0a34592b29ca32953ec32cd3a5911e2cc9f5585fa7cb0acd3a2c34513e3dcd359aac618d359a765645c8b12f558d3478c34eace2735))
(br 100
(br 154
(k 6 10 0x55e456128a5176a33cf7b08ab88a245d9664792555d44a29562ac8f89a0f152e2888ef33cf745418dde6d93e11c89031847d49483a4b514451222eef41c6bc96922b6bb3dec29d)
(br 54
(k 8 12 0x2651722cc8ac245e92d522a2ee6e2268a651762ee2e6da3c8b87b819b64cd1730d769d2664c87bc5c9930dde3bc8a9ef174ad1612799afc99a0e06ab1861ef2b458a1afc61b5e06a3186559763546930db62acbb30e2e1265717669459271a52f0ab95b0e06a718a22d76559273ad7e13aab11ebb8b8a8a7abb316ba33c6d9d6bfa7838b1586334bb53a7c19c8b545118c8e229d17b0849d4d2f27d45329114ec88a0737514e658499a2e53c651e3dd56b3)
(k 8 16 0x2752f13a3be5f1128e7b8d73ae7a15e8f3558a302994ec5cc08c22aa59e0533151668b93b558d74ec942ad9d3888aaac57a3c6ba76320e21349dc8a33cd068478855593a2777b191c45215e8f09fc8a764a1ab1527475a9ec55454d5946062f550cd8a93ab2d14b298127551e68347599a3793345945538c52ce9e4450743c6ba0f15619711d6618ce4550b818b8a42098a5f5813349a99117478c34ec96922cc4adaaa2a6e66946a7146cf0a32cdd652b14aca7644571b18c34eea249d3b45aeeba31)))
(k 8 15 0x334ad17dc0b22c518a166c55270a314bee17221b659e16a2590e3628cd14a59a8d7449d562ad5a669b427d2a2bc613684daeca70c333a6e30d1eaf348a4a8d324dcc50a329cb39d18a546ba2c8db191c61674f58e6f49668ab14c33e66a79bc55a9c2ee7a5262ac318439ccf9b88933d1e292c3225c65113555a3453857b0dc699568389135d059b8cab95a2e18b8557463491320ca996291230964519122ee7a3aca3a68629a479227622eca3308e3aea5535528226aa6d13f36d3d555465929e9dd2415514ea5495794918a5922546292af1128b5da55aa0cf439ce8b8714ceb24ad2f4669ec31553687d264b25c57d535554aa6b131494d5863bd7629d673b1323692a9ac9d3b11))))))
(br 168
(br 108
(k 7 13 0x3346b8620ed430c4523e9854f6baa532435d4aaca244bd3389a642147d2066555c0a58644d16194de31c752164a4a55d534fa5952857a9435cfa2522926b25312a69f54a594e82edca81a943ea74cd44839441c89135918e188da729f4639caa4a6aa5335325113a2648213a44d32b3186a313a3cd32af3e93d247850c9c2c9489cd6b22cd9a71)
(br 100
(k 8 13 0x1f4cd8cbdd1502d1f6b24d59a89292194899f70226a72a26b21b4e584a7424ccf3693b9aab2ad13a638b99969da0631ae889a3cd76066a64561062897293d5752543e92a50938c90a1b4e54e93b276c756971614e51494d53a55c08c0acaaa90fa49ca9aa74893e9254bc8198e3122735276948c34ee4633e26e5529846692f5287d334a58c8cd25ea5a48a544c449b95694891e155d0e5579f4cd7b93312fc1aaecf232f7529372ad292e236a6acf30ab8a6af7569252acad24a55294cd448a562a2a71)
(k 8 13 0x5f9448791950e4627626db18a1453a56bbc9185f57e57c8d4a56b949e9816355d18b85ac8c53e84d53d5765f1352913668b335cd53140e3855353a6a9f4d6af2c08c0a93adc2859a68c7372c0a54288e2590a349be86b8f2c712473a06288e37daea94da95d61549beb363230b2f48c89861a75de44c9d92673f049d9ce49c6549638c72ddca6119a334da36cb22266dd68a54a86da96ba30c4eb1dca7130aae9133dd4a6a92335b134e9461299)))
(br 176
(br 56
(br 100
(k 7 11 0x839f477a14aea6acf0fa216e2127731e7574eeba72bdc36a6a6686f45e8a22f455f851bdccf5c93526b5922e9ad15568912345dee3dccfb88c3424cd368cf3de6aad1177b8c79488933cf79a8f772a945794620eaf25cfa2bab9448dac5)
(k 8 16 0x17e9d0af2ad965fa94cd08a13f29ae8a527d594ab148ba4a618c3288b333c33e1233e9ec530cc7948af2b4579f4d2494c3ac89f1f43e89f18ac34e95a6922e256c7ab92b73a94428cd678cf22f3d4ea3463875b0dc62adee60d576787399eaf28c92aca7d62916e233c515c442ca43e9a4679862be521f6e2468af27cd2528c4798e36194a1dae871b0cb8a52a572851c3c890639a5869d17e1849d61b8c2bcf656eae2bf06cf16b67957159aae4228e54d4ba257711a50a1ca5d059c956b30ce557652ac92bb8914fa5c4ae8af2aee2310c395cd51a22eab0c35ca8a4adc42bd8649557351cab89599a9d44d46d618b98ba353a57571274acaba8912361a558a1868d0c32ae568b2cd9ad9))
(br 92
(k 8 14 0x1171717651bbcd0c0c29d8e40d46791ce39c424ed9230e5241cd21a4c981a7428cab3e845cad17528c73bd0314b7920763428e740c515266922ea54e86294ec725ca30778b9657794f3dd3f58d8e4fd6381a1418aef31e5644e2e5952b4952381a748b7114645cef40d120ef1714653b1c2b88283bbcd09070342894992085aa34a143a2aca514a1a57155c5c448451a50aef15651c0c635d1de29eaed1cc3d96061df6543e5631487a0ec715664c0e4a18e77dbca9d1cd2abb3d2129da8b658b8288d3658ad2471ab68a91522e2e22479112ad1863b8c69d8185d94e6514e7d1e491a0689a564fe0e9d638ad045568ba8912922a6932586a792353a2e9d77cd44e8852e8bf57d4a2948bba29d289273dc45d7653d1d3d6497d14b5d59535b88ef49e52e5)
(k 8 15 0x2dcbf2927292a5597e145295ba7494ab46d8514a5ca4aa9495a2e595de2aca534b149d8efb28efb893b16e93369ca429851b55a12bb2a524a4db85061d95553eb9481cd549214c2a929aab702186b2b95494d439535bb9aab2a2448ee29aab68a12630e76a4cd412657a98f661b954ac928a48ca991a61c5c2ecb6b1a6f2b10f6392b4908b1769595883a6ebea7aa2a5549638c418ed759d4395cd441e4e4ad3b8b8c389b954ad9)))
(br 56
(br 184
(br 84
(k 8 12 0x87d4ce711548dd64f68a4659a172cf2acdb89ccc2953a2e4d98984f9f464d14cd8a9294cc739b72b87d3c58c628deaf172e599889d65453351643c91a1f79645193ed748a98a604cb9e8cf27632335b22944fa56ab5cc5c6356514a9d8ca8624d653143494a9d89831d5e65ca4579965757dceb1455828d27856dd9438cdb52a7657090c745d07a993e15624dd72909f49b1489a76ae33d7727cb9aee4ad3ec51733d14a9d5784e89f62ae60609d578abb3d0a33d2709336cb25)
(br 108
(k 7 11 0x33d5e5191914fc2a332b4f8a326cab1a50ab9095a87175582521455881a2d3e3116458caf95cd5728d13dc0ab2950ab2bc511d4aa226e54d46b8cfa7899b0ccf899a4328b29aa3572604e51640c572579a46b8b93cccf89d954d3e89ac4c8bcf6b245c6795646a7ac8c4e8a9d)
(br 92
(k 8 14 0xe74bc77c8d0714669c3c6697e55986395a659ccc2128727dce25c9f26cad618454d55631d070b29a9ca81984b19a69f9cb3d52b8c1dc8b8b9661258bd959a27c5691483965356387b50d07465290d622e873d57b3c54e5627cc7396ae4bd2b5e495a8692ca53d579194952b7388bd8c99a2f4511b09b2bdc4ac8b4993e22673a06c372892a7ccf9a89296c7b1af2b0d620d5f4ce5659226e525639e4b35528c322c4f91725145afa66579f49e9338981a44d2b3e899a2e4a59186e50c39995eceaf292cd4d21870f19e8b0f695917251035296433e4b3546a7410392b8caed3d0704f4b94692cac7a05f4f11692cad072a89f28cb227c4f986559146918839c8a2e92e47abc40d9261a8cf231c639464b9654a24b2b113a58d630325959646ba2624c8b2c9a53ac5)
(k 5 11 0x2147912b6da06a333467b1c623ddca3de6aa522a3dd15638f755909949914f68aad))))
(k 8 14 0x13e6186955b1422e9a956f22bcfa9d2521a509565c68a8ab15e559a43692a4f513aed647d6c863b94348bf3ecd53a4a463b8c9d52823d8ee318e45b65156685918e424a551a558a9913a4255a33c995286d21252a558a89109129579567d33532448669b466cd55a13d9499f5d19f3552b24a7a6635d334f932314e373851b143eb64e361857a24c56484d974891f4ad67822ceb4f9467d19a9923467ab462a94b20cf4ec4d432274d5566a33ce33bc679c743192558ca4694b3d27a1f48d6ce44898e3a1aaa9ee84a1a9e39385635919ed66bab9))
(br 76
(br 48
(k 6 8 0x9d3bd134f51914e56a326909d14e5b956c5a49130909da48892b5ca1aec71aea34a8b713abf13ac30a3c2b14b21af2b44e6aa5)
(br 40
(k 7 13 0x5ca6e479374f652930a3525352e8fa5655a4f489528db66b8c1257212aadac99b151ca9a8cd107221f4cd296f244b642cd432f76361a4e8494a103619a73d8996553471d55ca4ec7d17e63c24a5a49091f4da2ab812966a9d)
(br 32
(k 7 16 0xc73347904ce27655f73a3bc7b18e8b36c246b1b0d0944d3b655367a18e3d3370a5913d5393d718b918f091f4a54e8cd8ad242bccd2acc75398553d3d94873b1c9ea52650b363a94cd718cd19bc1225b35d1294e9474cd4e2aac7718aef04892baa6e4431e26a1a6f850b73ed55b2e52528a9b2718e3455de38cd989cd43c84a57e61abcc75288c9258a294819c6ab3cdb295)
(k 8 14 0x4ea32c313abf314cea92316323270a38eaa9a86d254e531472a6a9dc09f4106652346d574e50d36293a7dc8913592faaaaba2b49d2c8bf097d957d4eb169244c2463a2a718e35244fa2441a925d12e69946591e81d14e8aaba5916663d250a2075b212bea9b2b29e9dd2471cd53ab9071a2b852c8e3ae91936915a4a6a454c538db644d190b236a933763b34568ad275863649d5f91335d8a274c5c08c32fcc891219ac8c31495353561a744e8c351b14fa3245258e51b161228c279a44997449256758f36983d519271c65b9e7134e8518f70a591a66395e2b4519f45d1e8e34550a4ed3b4914e71a5238d293e91b5d1134ecd57239c1c6a7146c5366569aa7c6bb1c8a9c662b6c8a9855258a6ca2d9a2d29aa9a4a6bb2b2d2aca9a9aabb1318e2c9caaca9238e9b3714628f0a35d2aa48d3aecf54a31))))
(br 92
(br 154
(k 6 13 0x518719f4b34ed3c2249d3e855a348956d29365ae32371576ce454d927566366ab2b0d74f9667191777d0c1165e6ba1a6e2a56c8ef2669f1c68b4494d5548ba677919e719f53b13)
(br 164
(k 7 12 0x8a98b2b0b3998d738c6296e55bbe57090e751e664ad2f4cf164bd2b84bac4de2e2d627cd72dd871538c8bb165699d8c5f55d3acf38ca5e99844afaa6b16574f1475d9c631d5538e2a206799df85534a7a6684a24a56293b3b)
(br 174
(k 8 16 0x38d29057105c6539947188294b342689f1a4496ca527d13d538d9248d259d4335c42533bd8ee89acc29d339e8b76ce446196f19342269b35520a14998cd15479539766ca342bca37785bcad1681832944114fa24226b3499aa23c9234863cf4e308234992852f28cb34f2084429046914323cd2d94a54a1df4308b5293ed723d121d15e29ce35184d66827cd226d942569f2889f34b65293e9914f428dde818a34f9945b8a26a8d27d4489329ca314653842c8aaad512655946c908b5594e694287791681a9c4592977a06ab27a94acc5d9036ca7d1a1b31308b28d856ca532b206364a32ed3e1466559cf54a31129354ca6685ba5ca7186a3554d51a50a25765256d94a4fa0eb364bb31c634ce7aa725c5d9b29f4696361499c4d431639591358ceb91869ace673d13d95ca54a59)
(br 184
(br 44
(k 7 12 0x13aa694f1b2834cc5192e52b170b2b0d9277162750625ea6a949d628cf99c4c58e56616ca2c689a76fb4305b5348723d4a428bb46897044210d29d09dc694fc49e4799ce5ba34998acef62f9914f29d17c591741eb48a3ad1353c99d8ef229c9728c539b28d117aca7495a2e999e79b3d)
(k 8 14 0x9f4a44d1634f9a43643398e20b1656a52b424ca79588f22c9a7929ea189a53c95d8db28d10a30c79324ce9a53b7d232a795b95d34468eb3e917135291a422c9a792b46ca370a50ef2267130c33ec673b651162beb327f4d75933b1ab244d174cd2fa7835d1647a9447ac63669a8d1486908f34a74b38b345a1e8d2ce1740d599ae479e79a1171358c99d3ef33d099c4d59424d622c83598d94a4364621e93b651b24653b4d3e84fb64bb109b2a9a9d468649ec638f64399c89adc4a4aa4ea3494a9a29e89acc44d674335e7a14f3d5949d8ca148211663cf5192b26b57d5369e314af4ce269d07a19f17b289fa69f4d24f459a073325253d599ea9c948af9eb3c9584a6749a50ca7ace7ae322653d135667ace93358d4f8ca74f245))
(k 8 13 0x519669323c51976365169f1165388b19c974f9a45b89722cbb09445b6445c553e479242a8fa2cd03998b331e5231d9e12e518844f946317193f22caf15e45906668fa3ac8323cba311054e7914f29d0977a0610399a12af28cbb22e2be6684a5d3e11eaf0caa710f959de81a8cad0fa3295a510b7328b73e8844145a2429c95ccd6e104834cd861e5ce8d0b1aec5291a28a2c97a46eb9e91720659ccc8ae36b2214790a29d50d3712e5194e29cf25e5094e83ca9cbb2129d46cf456d3aa19339be76ca09a8aa143486528a76fa38d1364495a673da6899a7d4316681cdc29eaea9a86366aa364c5a6cac208a26a89331699906a72e9e4ad25ec4966639434de2e3147dac8c50fad9a6a9445893116bb367164ad032ce661fc8b41a370a59)))))
(br 68
(k 7 11 0x1d7795a53555499d944dd173b95d4d516729294fa943249d3e8c5ac88b29eb4892a6b9422d5671d7457627350af9b95671a554ad92baaa8cb4bd2b156579b45d88d1457ee52553a2dc27cef519b44f946590db8b92b4bddf49159c2aaa95628aca9aaeb94959ca8b1caaea7c95528a4ab3852b2a4df467d555b09)
(k 8 15 0x89949aaa6a6449ade4b2c67023bd711b6129d09d348691e59a55612ad2565e67a535ca4653dae875cf69244e6aa515d1b53513e5946840d17559a52a2ba9a9245353d4aa6a4cc57cd55d50ca68c75352b370cb3dbc82aa54518c95d092954d48269041c884944d43bc841c2a9a2ba72de4625e48cd754d4f52a9a98431cca94929b494f194a1a9e49bc86ba266130a4ade67a22d3f0b431d2a729269a9a88f13dc5abec721ee34a6ba5952852c4c4ac643692a9a90444d55534fa52b2427b8129a7d6187d8994d4d47d529653ad9))))))))))
(br 148
(br 80
(br 84
(br 192
(k 8 17 0x4252524a1ce77d3d4b95ccc55d6395a4b3b15a324fa53d7fc294fbc8db3be4b370eb53c858af87cee562160e18e3cd927d17284a1484a566e102410422c9a43494f13657ceceb649f4424a229c9334a5477a370a47c64a7699cac538c93e92a354c942cdeda47d071665b55729d8e49caf335b737bc8ab13e51204409f48518e77a364b5d0ad1b74f59e0e29e3e3253315f4f0c9aedb443d5f9d95d1412b5d1936784a4a538a7213535989f08187c248494f271ee49d1610b0f4ed2784a4a9b24a53abdb62543dd9285336c493f6d0db2de1e7bd9455a2c5596f2529e573d1ce315e6215aa2dcab35676a283ea4b3b4d85da7a9bc2c4fc95d641c53a76a2c3c3ce9f1f1332b6772557899abaa2c3ca794f1f4959b49125a4949c8af22347d27572494b915a64ced3613daececaba66495794f6bb4f5155e2bb074f64f35)
(br 184
(k 7 11 0x11ae718e60adc9f0b34690ad519623f494f55db688d274855c8c93eabc3e9163be66538c711a3eb8c91bbd7345256aea7a2baa1a7b1b48eda494852748d5c89327483cccb5902a722e8a324faeb1079994e25683ccca736933568813ccab468879cf2b2f2a4c1c91bbcfa13faea6aa4d8c368fa569e664d3e4acd)
(k 8 16 0x2669da5ea1bbc3e97229d9a2dcab2de26eaecc8a7dac9bd2b248d84cac144559748d8489fe1c7f2ad9b251279d8ad95683314af9fc7c958db458db1dec93e92b36ccb1dec9848739df2b41e661769f11a6a9032b43cc953d14514eb26cc2a8ac93e9331f57236cad0fac95e5895f59b4923ebe8af334b9a4cd4116c69069e538af29e8a1b66d214515b6959449f8c7959748d84885635733d2b63accd4268ea582d1f4b94245ca138d1093eb266e8389ddb5798f8b93ac6495acda49091b2738e74f8c73bd5622daa4ad076d8845b656c9266ada28ced74ad9a865864d9d8e2bc93c2ce727db70931a64a9e7ba10c92548dae96d5767aa295d23f451b73dbc95d056db6574525687b1a56cf7121926d23483a3f454d436e1253cf742c1)))
(br 74
(br 132
(k 8 15 0x13b4fcb3147cc887d6d4752f424ed47c0cac1c4579828795a9eef0cb2dc4f95eab9592b778ef16e43cf74f9cec72cf02256b760cdc5b8670da933ad8e598756a5b67058235ceb0e3338414992f75b1c87b6f42166222acc327c51d6e55cac4c8c328acc35e362061e50e4edbb691b1d75323685d9c6ba1693b0a49ed6db0a24694ab3bccf4388aa4091a204a59b9de6945b9b6812568d26e24e1e7ba967a27e959de81b696736cb314f3f27f431673716eb78db2acc3398d72dcc251d762dd2f2b16f4fd5795bbf1a35c9fbdcef16e73cdc30cc24e8a31b49d1486d18e9d3489f082b33ccf46c92725cda176ab2dca1b0cc230cf36d3ad84599de50c60ca763cdcc6bbf0a27f1f1565bcdedb510a259d6d4f75216428db7226a5823bea345)
(k 8 14 0x18675d4461984579e4584610e449289020c251206da551322ed6d308f26913e2a8c34289d214724c8eb1fc61aec9d248bb0eab7308b730c69264f27d3522c8590b3512a88b25ca8aecc2196af1c649b1cf2a51272bc3ab0f0210e812c2a88918b643926c3c0a34aa2ec872bc49932c3a281d49949a46c33e93b0fa33c7c24cb6b190f3d29e93cdc61cfc32cbb2d8bbb1857676a2e85618585dcecd79bcac21ecb31c9e3997693acc5790b6396f24d43619773552b644e92e5d94a938bb083c3cbb9aa569d25697618459864c853274492646232cbb6ccac619973557ac49a88d1b451ae9074dd35ceac23acaf585719e86da673b10f270f3958e78f9dec3123959de9bbaeda36443a9d330729981dc7224e5581619442ec9361a6630f028d2a9a16042a88477ea4b89de53e3f6d23f7910e7595e30ca72acf68ac1))
(br 154
(br 79
(k 7 13 0x23eb3166c1182b91664ade63cd07659b6af11f6c89329c7560b0c73a1e8f98e4cc79d3d5e3cd722570f2571f61d8cc0864e04d94f44953dc0a235d5470e325811a4cd2e582494a730d3355cec15f2b41f02604649f46198e99c890750c3d94f1fbc86cae693450c185a7e364c17b895a7a9bc2d1f41d8e41d1f5786f22c7d264c34bb5c342456f2b0d74a79b95d1876183a3e176c317663a9e7b27)
(br 109
(k 6 11 0x938ccb1a8a938af2ccbba99ec539454e976c319ab1a8a93c2c58ee25c4aa2a3615e59a42c9bd8d2713d6193299dbc3da5785276334c34ecd24ca4f025e68ac1256998af30ec654cc39da4f11)
(k 8 14 0x39c619467b91b3dd2e30d771f172528e721c9761c3c839c6162c373d7c57499cda860c4491e4faaf1860cd57bcce313322d3a51851cad5ec3a7899d24609575124b5d9d864aecab0b93272215e60cae9e47d2b2b44e95ec991b0e8a30d5d1876193bbc5d8b926e162568724dce28ab907d469ceaf49d6e15a8d1a424d930b5290b2ba8b277250d73be5635e169927693a9d5651581125511815c8c441ce79d94558e56719cc739c77b27629c93779c72320e8fa4628c4e9aeef39e564adc74f61b1cae84c9870fa5a7e304a58c1aea7e42ea2d71824cd3a63b0c5bd86af2465894a24ca5798ef61b369e2bccd1e646aa673b5c7992b4cdcec3b18c39ae55e053d5843c8d72af023bd835d0f639d4e29e6e2addf519d8f735ce750c30e92306f31f14391a3eefa281f56faecdd1f4f64eb3)))
(br 64
(br 109
(k 6 10 0x154668c4668aa3ea8a4905566d4428c4eb2c718fe49b356631c4eb5d6e39c6927d5624f3d302216c32b2c649d0d77091de2ee7a4dea20fabb248f311)
(br 119
(k 6 9 0x42a2c9d116335ee4eb32311622662249136668cd58a23510a722d72790c9c2951b290f49c5b9572bb0a8b09)
(br 89
(k 8 14 0x1cf334ed433034b1ee99ae2888d7303850d7c0c969643d81446775d15f39e969d8e7a1d84848a325cbb6b9d73d06d265ae659d673d145454b9b8b687253cf473cdd25ae963126758e7adcf49ba5f4f1cf4b16e5295673d1656c70afcdd4f3e8a2a4f4f2be878938fd751613f8b0eb6499a6d1ce83848394ac7b928f739e6615652b1cb94cd4cb0ae22655f20d8e6b8f73cceb648ab11fa8954851aea566cfc5d9365299a25d1526ca8bac7bb35920aa7d2948509b9f5252a99a42e04494ba428c7529e5721e62349)
(k 8 14 0x5895acb28ca70e738e3eab1098faec41a5624d765692526446a7eb38e30fea29ccbb25e5709145849727d5b884aba9294f0b0bb7b95c5d9d72f648b90ae4cc252f2dc872de339d7231f54a14a6724c1f4a7496161f52529e5ec94442666e92a3e20ea69f9815850b95c2556c71ae35d9a4b9d635ccb1e638d5665b34eb25c4594e3ae4a998574ce12bb958bb2ac7d26465d3c12f2b5b8575d9562b4bb2acea4f45752c24a70e641926918bb2ae5653c958e9f))))
(br 164
(br 92
(k 7 13 0x2bc289aa27cc75b5452e9f446b34598c3639de8511a9d11e6a91a3e88d6688d4e85ba34d513a2acaa26b250a0115d4690a14428b712889f2e94a313eb645b94a2ecc3648c3264a5028c90e89d21499236a52c8e32ecc30332165952b1d16277855b461d143b9c71f455de6113e2758624c79a7c25d3e59ac2b72e8af186ef27c8b6a8b300ab8ac288b1ca2bad4a79)
(br 108
(k 7 15 0x51b0c61abc294e785aec8faac494af5b9ce0c9a7ac71b4ed0f39ce328a519770b6192539d0b558c328a8da770738ca2aba4ad1f61a4b0b52b1c53e1638d4f978bb738a530c92a6c6a3cd1f2665dc2c87eac962bcc33341eca7a7ac72515e6199b1f4dcee5189bd3d3326452c96a615e2748561e05452967ab307ba9e76858619ae551ae619f4cd514719e685a965642cab9f91f12c6b9dd534f5669f)
(k 8 15 0x99abacb0ae45b0cf24ecc33ac6daba552ba2da889b3ac5690ac330db45d98630cda7d063916611e6563ce6e27cb38fb34638b2267a53c8779e732a88c72a230aec97c28751668f9de59ae824dc675b1c9f2ce7aa51ae2154a4568a5b59a16b496cabeb37224bcc35b4369f4b190b9fa36a51ae7590f9ea3f451ee538f73ad8e8b1ee83842b347d2974aae93da2b6c2974a44561aea8aef3089d2146a70aae9b4575ae29f0b759de30e3f6d33241d1fc8afa666bab6b345b49ba0f99ae8639870abea9545a88f743ca79aea99aa29f5330e5630cd59d9454ee1675b1c1ecc387a1642d0f9e94f1ab3b83a6edb2166d842806569f21e7ba7a19ad73de3e47e6eb330aae95330e8a8fbbf02c9)))
(br 54
(br 89
(k 8 15 0xa4c08c2e045241143bca4acd0f2124a24c911365927d286e494b4ef0247d4388c244bf0a246efa194f4cd090dba7a6631ccd84db66e1c677b0ca78ef61db47b27e77a9e3e334848fa6693c3e99a7b0db14e9e3ba9e4b5109da964bc2581958af0a3096063e1f43af26bfe0464c266e6049f9819dcac334d72be765c67f1f0a9dfd2fa88559af5353f0226d0947d2360cdeda29f37bc8618211d583093364b5d0c956da54544fa226cd74639093adaf4b4ee562b49594f3f4ee4a32464a4a53a13ad0ea0ee20db47b1b29dcaca764d766e29cc34268761171132649636d9592b5c68630d095c419edb5d8fd145386cd75796183cb0cca8d72bebb81208790a2d92a8591e45b89f2bd86510af6198e9916e8d2167b8af6d9d6c9849091935d04164dc68b3d)
(br 109
(k 8 14 0x24a99a7c2b64a999169313e4d95e7b05da3d3a1549b49b0c3f8554789f4584d9ec5da7c8380a56a4cd2116212b492512e224c7b45a665d1863c9127509f3cebaa8885d753d604d2a2a6426cd71eca7929813049db2365514638d220c8528b523ad8656304c3a189f6a4b59d4558a74cb1c6badc5b95653b146b93e288d24cb0e7b090b1cfd4b2db5d29761959515868630caf256e74fc8d90f2db5e7a13253b5c5dabccd9bc446155da7855e456d302b690419ad6cd302b89f451f024eedb5d2e2c8d144f95e558de3e8d76194f61958c313e30d465595e2bd4f092d7450f62b586419e8a70976194e41154539f60e332304a72aebacd15653b5c4fabe6ec9)
(br 79
(k 7 12 0x10962b8cd73ac6b8a775b0c6b98630d761aef33acc31d6bb398ae314c32edc630c66b5c61aed572b17630ef223cab2da6e388bb126c30faab64bbc5d9091f56e212b724c4ee0f2323e6bc458611649c2c95a7aeb2ed922ed0b39ceb07d64c1d56c7)
(k 8 14 0xaf2ac559d6c912664956c51d673b0428dae5792ec30ab6b95ebb19250cc2f261254d374ed4bc08cd2476d26e9da9781608619a47d18709888a7e3d3729ec919391494759af99132d495a186551f50964e16a22c464656c9a28c32b4b6b0284b245392361a4a30cab84eb6c21af791e647c575884b265565b1833718a609c4606564be6ea78c3224c0cacb5a5f3741d4fc2af224d4f4dd07b0b26baef132498d942484afa6f1b32314b1ccd24c9b284a4ca7a3e234999ec4586186551336d106a395a1847325e57095147d5b8993ac9da9e266568f9073ae7ac328cbb02a8fb073bd862ed1b9792346cbb2b8a9a7f374ae169364877cac97cdc53c1c759264190a5d093849d44ae128d26e83a56217374f477cae12a29093ea642769ee0561848e7889a556c7))))
(br 44
(br 174
(k 8 14 0x46e145291a933ac24d7675a7c6690a163618aea53085299d633ddb22b73b51c52cf6120e2550e24ca948d9ee6c8aa7521592c727a66d8524ceb958c2cacaf93299cdc6ccf6a6b32f2b6a4acc8eb32483a6ea58e3a399f0e294b72c4c97b892adb2b4ee12ef12b3bd991884fe0e0ae4f53f83a9572c70f7a7af2b6a4aef3087192ea519ab13c94f5b42cd4b3d6cdc466464a9d8e599de2ccc194e6291ac7c28b331d3729eefb6d444f96614b855b5995c65653d792776d77871b1c9f2ce7b11)
(k 8 14 0xadaa638e870927ecd10a334923cc4454e6f81132097be8adb6cac4bc7e1247cb6caf034509f4ad5336e12bc895aa66dc26da54cb6a8b2b212dbc089d1247988cf44deda3664b51212888a79374eea646c6be4e972b36f025b4a9a56275096de045192e5dc467a2a6b314aa98d7b3b1c41d9288b6ea385181208d21e4d9185720c32b27f072f3434959a286a50a533593250c7a7a3f6da885d98e29d4f1925dccdde6d984a988b27d8b20ca753c52cce56d90c736cc22c4f3790998a45698656a18c38fdb68a2ec20d861d75f153c09b3073154ac71164fd4e61a4ab30c73c8c36ca7c1854a88b6e7b71))
(br 24
(br 184
(k 8 16 0xc114f6694ad90ab295ae57ae4790e22e90ac925e1b260ac675d8696a18eb9e842866b5db53da288fa4ad739ea61e4a599ad9052aeb0543186538e729ebb3d10657c7c39aba4299b259facc53c711d4719f458982290aa2e89a38857b64fab9324619d65799a799594b454eb10aaf20e92b341ccaea2a55514cd468ba3ab067e9f296a394fb296da28bcd160e28ac32aea8acb4f8f8a7246b591f52b0ca5d3e7a19b3f4f64ac714391a4a5b59a4adae55c52f0365162649835d19351a7891d3c326576d192cce468aef24a53eba336ca104a59e885a293d5142919aa28e582db)
(k 8 14 0x11f43c619ce6aabc4c8d75ca1264e04c10d79f8e7578bb87d849e875cc907496a241d254f6c2276a2b646b9d70914748cb7468eac10c14251a2ecfa3a90b811e67599d298fe55875609af6195a7ca596da2a7a2127516e91a35822fb374ec35ce792d2d4510b3dc094b4f53bb09790e79589f2bce735e6e35ce79ee049b8423ad8471b0ab0a3e92d46a615e9b94f92d449ea4a234ae418e757d867eb30c2514616486195651caceb38e1238cb5aae71cdc35e6e3888564cac5799a48d474f1930749702154849d48d6090912f9ba9f6d1d725a892b11a42ae49ba5692ac43ab06c2ef13b9293b2778114b61958af1356b9e8c310b0914542e64308ea14483bacd542e0551648c50e255132b68eb14493849d582db))
(br 66
(k 7 12 0x39d3b247474457133675e04b3a56ef17284864e6ceb35702a8cdc546de6ac7c6d8b30c96399cd5172ebc098966622b8cf49b9b65c511605de6051163de44f9de0ef33a94390ef84b273621261a94c9b7884b25d62e5ab61)
(k 8 16 0xb104a691e4891619bde419d82584922c4f2c5049b0d33608922224907f22c9e8a89222c5351266c138821d92c71929722cc244845cacef4dc77d85792569b9deb08efbc98449962792259a124c1424792258a5523e49ceb23ec34cc996084cb1c5d982ef308c73c89318e416c861a664cb049396279364998db24d864c8b13c9a75232427ab69042d6398424d863bcc21de6164932c105ad9c08b34dd2b3bc4391e598554f9de6712b4f92b6d93d4dd6677dbc2a8c251137608db3bcc2eb849d431cd20a489a88511c44bac2889a48984909212896693d584b14440de7f6392e710efb0aa258a2289249b25bc9319c970ce5ca22c70ef88962af033904751a8b31cb64f2a5))))))))))
(br 88
(br 114
(br 162
(k 8 14 0x143132539236198b2cd670832bd864c9c4b3ea6566a4b9172d4b0caf1a6d4cacefa7e04598a730e3e1a96195f1fa7969a1ec45f9c61c4b93b94e21e7795f6f16fb3966972cebb186a74ce5629c4b97693b0e8624ec32f68b0cf61c6c73d6c71d0c5298619d5ea1965606ce2a4759349b59cacefa7e44077b78774997ec305fb0c832653ab908b30ca741a94bd976af8f8b8af71f15ee3a1de426d273acaf4aad660d5734c738afc1aae69a2e9e17e879ce67e2c73af63b956831722e76249f235f246af61889186ad1d657a5457e3e9d95ea55385ba46c334d333d)
(k 8 15 0xc2ced864ed5f1f2764d94f579d72b1367595f3716626e4e23f3b49cb3a3f4f619d647d5f3d1915e6d222591a894f545b1b0951151b0af33515f5d469b114ba799d257615e6fb6922253d61646fb5126e8fd752a15f3d26a9e95f4f1234a93657cecb08af9ec9f025509db0d4fb4911ae875a763ac89d8da571ce88fa9e9bd96f21d73d2ba5770a26ac32fccf9e9c49b89ab0e7b79c0869a574f4d4bc92b5d1162556b24d35619333dd49a41dca8aba97a6aa1961959de2bd579ed3d86246af758b32ecc907725ca78fa865867ac39d8c08afbccf4a18af9ed864ea51376ca3e20d33ab9d622d33b1a4e60453d43d8da4d8cf5619d814b9ec7da661d3d2714361ced5a34c8f88248d272b8efaf8e741b0c208ae186be41a2c49a469a89dcf5a6994cd3ab9))
(br 154
(br 84
(k 6 10 0x9ee052a675253e8cb26692afccf529c40f4c96691f52883d14a1b36e24f5990cd658759f55e7b23e3359783c08af3ad2753de42947a2f345cea24a7afa50ef214a31b487599b4fb8a7b91)
(br 89
(k 7 13 0xb1c95434f52b24e9595cb5aba4ad863e92b53904619d63ac82256a1d85255e59aa28793e9b4758cddacbca7b5d458a8d3cbcd74fa29e9db34b99290f24e75a7d2b5389ec3cad4ad875f1d6928a52e51649ce7618bf1cf2b1e4fa304959e54e8307bd8d3b928f739e5658d45a1ccc758faa297299)
(br 79
(k 7 13 0x1971f17f431468f0cd49e3e3bd07a18e347a2c5797100857b2cbf33c625c46599f613caa27d0e78f91e1265fc7d372c32b0eb3497252cf5164dd1f15e3aec32b3ed7447dee585515c4b92be9e4f483a969fda4ceb0e609575d9dc942a367839634ee4a1f65651687331de75982335456997e3acbf5ca64bfa223b99e5c9791a66ca94b9a28a1b4e76939474add6a7)
(k 8 14 0xc18795f3b0afb88579f51faed3c1c5865295e1c673b0ca71cf4fc8d1413abf3ea86eb12357864c8d2615ec5abaa8af27d59d43a78eb18257b0cd3186aea66bb1127ba46ab9d8a7e04beabbb112b50d863254e50d67a7e4579a289da6691a9ec32ee4eef1862c8c32be3e6c42ed2b61849578c47595f1113657a4ed915e29e5da563b24d861464f812a8af24ebda9e65b0c2bd965845792e715e587810c3b393dbc8cb2fd1fa93492b24e23d86bb1d69390f2ecb0cad869d132af3e847ce24af53816c42ecd3619d615f3312bb79d6a1b0c92449339123ea1de68a11661a66bb2768fb4c8fa5c1551224abc85b654a95))))
(br 89
(k 8 16 0x2872724ee728b1f0f626c8fb35456084f1ed3a25ccd2eea269cec7b95150ca1d153b9993b5da4c32d924dd2691a2221d3749d4a22cc326533cc90f204931ee9bb2493a94a7932aea6711c191b26ea79f449d9e7ba2cc315a991de9bcceda43c879de871df2717266cdcf73d8f73bc77d0c9d9d666973378a9334949969d4c9ea3e6148fdc4a2a54a2aa69e4f5372771fae91b58d3b92945998b8d15514943691fb892ac3222516e2a8d7475ccf06233452335d4cf32216e723691a4d3b2e2a8951aead6619331fb6849bbd378a90f698f714a939d69f276a2c3d4f3f1ee719a6275ce1fc9730473a74879c763619430ae9f5337b9c76309332dee32e1e8fd3d9a1a6b714e65c3ce79d88ca9e45a6653b344093daeae44594e99a9424dcec3a29372ba4dd5f8a8b988b9c4cd26f713f88afdd72b)
(br 84
(k 8 13 0x13315f4f12357bac8f9432acbb57c9c49dce49a3e0e3a79f4a1ccc75a9d5f4514538ceb57956495335dcec50cc547c7d11f31702324fb3b2da9eb2238a3232d1345578a7a674508fb2cc9317033b52969514aea676d2daec964b4c64a1855d0eca4cc77d3e8b91116538fa89668c526438d5e7d1ce324fa62d3c43a6ea70c5aea8b3375cac4eeda2359aa292b614a75ac4ad9b25057c7eda29f1f49455cad9b650af669925f99e3254e5f56599d14a294b3dc883aecaae9f45b97e679934527aa2a976246ce3046ecb914669ecd11b48ca757bacb29b2539679994341d1fb68a79ed16e33f)
(br 149
(br 74
(k 7 12 0x50cc512e5d8bba2a9429d8aa18b732cfa5763e2d34f1164c8cb3ed74a79d90f1ac659f4a794f1f50e8aaf0bf32cbb3e933a185fa2c9916e57d3cb4a7aa74cc9762bac579ce5151b38d6e34cc12deaf25ce20599ea97810922c9545d92e6915e5d9f49196f45438c12ec97859431f4beb0369352c0cf4d48e28cd153ac3)
(br 79
(k 7 13 0xc5579364454b3b126cd17eeb15e4dd3f51563668c9445619d8af62dd67d0a52e4af8f8a52e471abd8a15f1f172c5378719d6b732cbf08adc48a48d4732431ae8daaf3ed3cc2866982c0c8c9ba16b7446ba9914510fb8d3c659c75d668d35288775a9cae93fb897227ec51f543578aeb36c6176814fc64d76772515d57862a05715759a1f55d7587d19a5794b6750e8b33)
(k 8 14 0x7badcbf15d25dc673abc879967193f52dce296e7a7b0c9b88fa4e7ea18e7b18aebdc28b9e9ecd21e9fac630cda2eccd21e9b2950242d0f23ef72faa3b9ebb3b19a334a52c8a7b34bb2cea1a3f6d2d73db88739f42e4af5c4c14997ed8c7c608b73276367ae85dae4cd29503451115f95e13653b9d072fd8a4fd5f1fcaf2fc5797f8b1ce8397ec53ea86eb14e4dd3f5794754d265b59a1775d9d843b0ca5aae8b29e8a6145195e5db02d8d742be9eb6dc48129ea5971a294b2e34fb48a2a76af28c5cb34bbaee2cfa15eeb0c160571b2ad23253751d4bb0d3c6692f3b6281c457a1cc9aecec53857dc587458f8eb2ae73acab0ae34f4ecb8d1686ef)))
(br 119
(k 8 13 0x24650d2336e65712048f89391d745193a55da60e33ea86936693d4bc49ccd43619332663db145ee663d8e34d9f54357d3ca39922665e29e6493f231514568e5dcdc5b9925d93f335788311622d5e61956c92669f266bb49baca7a6e1876558686286c31deae4cdce30e3e4f53f14f264a730e7b2311651956619764ad0d3357c9c9291124cb748d86999254cc11e0d6d15ea7286d30bb579d64d8bb325866dc28bb1a6a71a74f494a8ccd022ec9929d4f17687b0d334a8d30712e63eaf15e6099a14a57c7da7471a661c3c6096e2bdd661956c923e92aeebb3b0eb53a666187d6048f9cf512c848ef2b3d3d3d50c52d871fb8875a9d33408a517653e1ec32465289230cd244abd2a32e7738cc12feb392bb11c7791c660ae36d3631921e2bd4e48d873d075abcfab3d3ebb45)
(k 6 12 0x17e42d573e95149caf2e5331f4dc679d65b557719a612ee334cde216e72fccf15e66aaee33acfa1c72312ab7445334f1454edc651dd6a70e33ae0e9bccc26d4ba78a734e7725)))))))
(br 168
(br 96
(k 8 14 0x5dccca72fbad0d74d9d6812b26049fd66fa4cd1fa2b94aca2a14eaf176c3a2a542648d1570227eeb30eb20af6d9de991de2bccb6da259b5d081268898894f6c943107ae8712269ed7266a7abc85aca88bac52d438fa32574e2c3ac8d723283a6eadcec9bbac1cb935ff534f20e4ce3230ce35908d255866a69e55c0e148fa6e51ca7986c0acb074ddb62555d061e052a56904ae95a4452a40ea499a9eae94f576222ecc291466a06ca89778ad5bcb7a544cd9a8111240d74b78adc2ae22247140d94d99f848e9eef1ae62acf0713b515871f29f3763db435caf3ad4e61891bbc53cdd0714e6195702116c09b35d5ac6d9de604d9aed3cc3b682cca79bcd43bc4d44d759b6113a4691255ccb5dcaea6ab8d3c32caf6d96763669353bc4eb6c57986551024cb37021de6d9047595e619c4758db57a26b325)
(br 108
(k 8 15 0x38d194dd4352e156d10a4eb249a98e4693a4a9e4d4ada990c73a8fa10631107518e6459d4218b6399167d2c892964aec64aed24f231c5993b5158f493950a083b1cb2a546863d3d091351e566294c9729cca4a334b18e72a153a0c7394faa294b490da2143da488550dcb914c9444c873cdd255853a135394e64ba7483a4a39722a4a65ae314b313a4cb5d4524b094d862b1cb318e1e92e5db5c31f0ab0c24a7a3283d154a2aca527e9aa7c47c7bcdd4ab366a04104a1a6f09192619f441ede18f1f41d2f9109fc7d375989741d3763db44f8751f58f254c84b8e6d726c399ecd328cbf0e64babc63a6aab4e8b331d8a71)
(br 76
(k 8 18 0x314397029d06102d1462863b94712053a7d2ba1cd4b5746398481a48e51ed530e2274c2c3c08612050aa52fa1875a27c6b986bacd04f893599b753112774d46da744993ac718648d0f47d5ee53e89a9ca732935d52c855286d1135d4d59a2ac47e92c714eef0ef31cb2604c2d266a225caa5514c23acd75143ad3a639f455b350226ac71e447d8657b94638791263f9b44bb03353955e7d38b2472a867787297f29e7e34e5f1f2963bce54badf43153599de6398329c62c0cdf0a2c64f838a75ae16593850af38d741eca763a064a1475158e5156677c7d432ba668c73bf0242cdedb0919ab28a5336ba564b792f09073574973eb24c518ec0879c7eba3bcc7b792ea5c29852facd12eaea969248ca33acd326edb12e69acc8fa929bb1edb11)
(br 100
(br 86
(k 7 11 0xdb31c66ccc4e8ef49b0cacc941b5356689d2268a52a2c20f4966a8a52535529494d497275de5253b2151f6398477c44aca8a61430cd54a3bc3992ec7849c4aca8a4d845d3c3ba3e49c9459ccd9a31e1281)
(k 8 14 0x6446215d0b30c9a9947dc08750fae50f479a482ee32c896461a76a2d24e54285758e77964859076188f59d1f6398157545615df49061a4d3bb091fc8a93350b247d496e4fa42b94c231c47d8e25cc7c29644292e638ef276c72c8af18d7455d8e6052e1cc9757cd4c191f3d919abb94e20e2e5164a7d24a4db44bddf5d4d622a51ae679ee4cca753e6e83a4a1aa408e288b6ca489a2ad0238a23354f8cd1d6971536d9e622ce288abc4ce7675a8abb778759f49d8afa7a9559515ca8926e36c99cd53e2ec5797e5dd4ccf778d759d1f63887a5eef4dc42a971f728a753d254dc429aeb3a3ec709b35ceb3e818e153552a12a2bbc75a124668a293852928c8a48c9648952b94c2466221255596ed707d4987b3b996eb352b0c25029d))
(k 5 10 0x13749492b6c43c9d2b4a5c29021448fa5ea5ae8c54abbc0e38faecbf5289baed5ae5)))))
(br 176
(br 96
(br 146
(k 7 11 0x19635c8b16e4adce9f1ceb3498b35da3461b02849924fee230d713266a9d0d224cc23891ab896908f35eaf819a8690d2cd2ac49b0cdaad0cb4f916778db3bef20de9f3bc8b11ece424cd27e9aa7c849d6ef4784f9df5d62a244f8cb26db6778bb26cb90d6cdb393509366b6cc71d6ef47851976db324b1addae3ac2e6563d94e732ec5c9369712b1ed26cd5997b3bd3f574755c58a81)
(br 97
(k 7 12 0x8a34994b88935670a454accf459d74b8e1462364933689ee055929f719a9ca8d0ef43ce795971172c0cd4e59eab4b396650eda4658120e8c93f50edac0914b6b02512a9434f44fdaeb3a870720f19ac88d145431df2b84a549f95a6492b0bb9e8c6e21ae6936483a4cda0ab815649ea57094a9590699ea56ad5c453f02acb266a9d)
(br 83
(k 7 13 0x5d79a7c2ea6ae718a24c9f2e885a4c85a7dae1747393ed719727438c55654324d362dcab29ee77592b3be1281143b68b715ee72a8811e6b216e739848184a54172e51ce47a18325172b39495a7dae4d4ef3951e89085cad924f93b5593f4adcead18e39e7e35cb93ac40c26565c4753266a9d)
(k 8 15 0x2e4ef41c57cdd474eca39474edaf671b68ca0e8f16d2e6563ad0f9b9deb30af9fa8e3355d9db1495a0e77d0c5685bb5ece4dcef5998a4d4e523277a0e41ac8b330a892b4a1906da2bcd227c4091ab735572224811de83dc49fa4f356683be96d72bd273acb1a968ad640b70ab8db4579566916e6a90755ae42bd3b32e6acdb588d112690b31a50239caf1046944db42058a2cd1ab911a41d021467532512cdaea2c2ae629aeb38cd5755b59cfcb9965ab9b23dd974b1de364af6b98ab3d1e560cb366dab2bdcbf0af95bbe86224ad2a6859b64f9565b8c727eb33bdce36cef2a6a1acf5a810b32bea63d93b4f9534fcc73bcb37384fcac155ba547389f2884fa1693bdce74091a4acef44d767a1b45bada9511240b1a6495b851ee759ce77d766f09))))
(br 100
(br 64
(k 7 13 0x14e2eeae57692771aea189a1d672a2ca32ecca3ac731e6972ecfa9315d4595f84a4a853144ae129287729e856392542546ad1b6779ca216931dccb0a783e744db4a246047d6b94f9392575849b5c55977432ca929f6129d)
(k 8 14 0xc30ef350a75d956891464bab4604fa8494952a74428934ecd91869ad254a5c46d1273514f5294fc0d253a4ec8556b1c4ed493b9964990a4647b9d73717252cf58e212bf4fc7b9970f1636bc2cf31124e94aeb95a2c569121126b21261a3cee43c4e9ac61a128f50d2655d5d1b54942bbc3e90a0b729d1f0908335a8647ae49b937c2a6a7d4e82bd4c87b0c479ec95a7b0b5285fae42b8f685a9512e5049b1cb36b89d4f53716395a7b1b6d852acc3dacaa99868b7994953c6b9694fd4ba198b2b2ba9ac9c6393b2377835d1b48d26a50c795a4693a74458f2b4a25d7112ca88ae2194c5aea6a7281568b27e56af126c713f35394fa4acef424610b37b99f5d216e542884b1c9721642e9e4ad853e986e52561f69e6189792cd54a1462bcf2b4a2cb4c951242463984495c453f0335093849b55a71))
(br 108
(br 56
(k 7 11 0xb339484974599ca26b25424ba792ba72a144ad3e408c3187a9ae8426ca452128120f5db89ca7d0f31575d256c3257094fa343ead6848c725535234756188192a744083e9032b4f6e2206ba4fc52d5d4f4691d5872b4a93ac5)
(k 8 16 0x21495a7e9512aae9379aa949d031b8859cac87a473dae89f2949d9aae44ac69463710b39588d48e7b5d2e3355c92a35c59cf53726e9ebcce352895b9d3a790ab31d3545872a147d5c88f1f4a48c53518e5c549292c718a6a8b11e30cbb95a6a9510b3dc85ac75d4d656a195f9b8c39eb954a6108b9586f1768b4245d92f252142ec8728c8f25e4a5d256b89f56612b7bac69fc9495c242dd1684a340c8aa2dcf31e8a5d3d09576e27d4f90919447a144fabab29f5ca2869bacc8385592a7c5587d4fcac329a93ea359a21ccf25723256690b666d667b107d49ca41f368d1e62cdee83a7c4f9ca5d95650c4f9d57159d4c50e121675d3e83ecad074592b27c95ace4b0b52833a7c2dcab2c69f95ea4a794faedc454eba9293e5253f4ac9fd4ae2a515d3e94e956283ea942cd2e29d2539b5d2712b5bc253a81))
(br 92
(br 64
(k 8 13 0x18a79297813ac42d2673b5d2714652f022dcf230ad25dc67d950b53887a2cfb6b0a363966728c54f8e531d4e1a5494448513e49bcc49a2242adc42b3d16334c73941e935669cb8118472da4fb4f166628f72ecc5525112146295359a4d161ec8d27ce7538cd3941cec71e9a9669cb811847387a72da4fb5d18a524cf2dce7638c718e7bac7811ae7927649da53e147815a449ad2cd126739e4a4a15672519a678ef3945b99e73e84821a66badccf294ae3bcb8a7ce5af859cf52b50d0709)
(br 48
(k 7 11 0x568c32dd3a52b5d6713a5594a9a9f441c85b8a6aa4d0c7393d1ce45b8aba5c4ad9a88797656a3c61b5c61d9e92c718655aca738e755ee235d6720e8fae96557479c5461c3e92275712b66aef2d69a837b9c854390f39cf34988555853c8b425269d288b72acba53ca49dc3d92b4f616932869e8934ed49aea154ae5)
(k 8 14 0x6692b4ecd4c699a528fa4ad0b5d16da187dc2859cac5290b3daec244592e30d46638a733c9d13a5110433656d28c6e230d1b13e59c569246427dae39d672b0d77793e6399b25d674fd673dae8cf30d712b66a791ce889122ac30d0995a7cc72b4891e851acc4adae8ca7cef186c70d730e567798f8d01adaf2b4f8c3638c3778f4f222c7d146c310b25296a3a87092869e89e89e79426de354a56c5094289593d63b0d09a58c6e231c679aeaf372889123e95427e56638d530cf2448f459a14559462bc518d757cad3e212af28dde26eaf4ec85598c44494a47841a15661dae8c72bac30fa6a4ad4ee0439d8656da66a10b4989328b0c1aec39d83bb0c7daba95ca71)))
(k 6 10 0x54d4a56b946d30ab696db4a555d0ad658175ca4aa957e0846d13e2bddf5d0efd48ea95629c41b49508d5db953a2545fb954a254e5569841f4ab2dd4a0fa6baecb74e92b3955a81)))))
(br 96
(br 68
(br 136
(k 7 12 0x135256425b76d0db3be9ebcb12104779164f9a4d6c24da3bd02655cb6511f348a1a769fe161242484909c29b42a8db84a54538dba7a06db69075caca7bbeda3bd723be135d0ebbd90fb496b615024a923ae9852555d1e69f9f81b4819393787e146970a95575b649d233bc57cddcb59)
(br 208
(k 8 13 0x42e121ae9f5c99b5d2fa1af6daed14aea568495d6b99a26e9f39d5edb1ae18a6b9de762e4cd8f8d72bab9335ce2ee7b0ea22a7c8d25679b9d5eef26e9e8cd92b0b3513235d4ee52f64946bcdeba6156912b451239b9594264b5d778b692a42553451d652d9a4dd4b848d759e8b5d958ca9735d0d7aed666a57447e8b692335972e7421283a3f4750d25b497b1439997b4cf0a92bbc92cd4e5ac92b143579973325672a9c6d9df09a2822ecf0728e9d909ceb0b2b099e7579ab909a3cdc5668f25aeee4ae9455753e3326d1ce8123e6b91f5d779595146b90b47d75b611ea722dca4d)
(br 216
(k 8 13 0x1cf0b3cc496baa5a4eeb34c46dce759e6a90da4590254925424cdb49659e845a04a92568a2e48cd1439d16cdaecac2ed1e2ecb73cc23d1692aad5e2b2bb73828b234ad5eab286959e6bb34e3eef19a2cab4cf6124fd3d12b43ac89b62cd72b273d0c69b5e558ee8f9d8eb3349b257094992522c95c25966249da7e247599ea8a6b13284b5c334bb369524ad0c8da4687a3d5edb19daead20d72be3f79a291f4959a47c47ebae7132538d718cf4ccb2b250e766d0f3cd5e7593622c9929daf9daccd4b2abaca8beda42ed955d5c8992acb4af257632c927adba296723cd75e54353c99a7e48e8aaec6439d3243d1653cf6b2e5)
(k 8 16 0xb6bad451d666a8b79257a908f9b88f838afa190f1cb1941d4337d6423685b9447a18959de9a9cab9334af8f8b7254369069f395ae2a475bbce547a9c2b8cd36a0e57891c7d35396f24d43977b59287459993b24c559b65babccb16e55c7ed641c73cfc73afc83abc3255e73bbc779cf1faea2c34ad23bcdbac92b3acd71d6af2344d13e48dde565456d9144f875135b61dae8af27c6dd14478f3779b61167395b34da36cef1de95ae5450a33ab35022b33d2b3852ba36eb39d9a86b91fced65454a82eae54524687a8648e329ed65ca9915213b5d9a6ab2ddde4ec4092742c6226cf5b62db3d2ae579975d15e7ba166a96e4ecaf32db769276a5a8a9eea65709))))
(br 56
(br 97
(k 7 10 0x10e3a8a31970b3f87349ab4658ea4d55948db21ca7318459a6a72a5d268d2462bc9f4648d2b2756c865ab4a38586152c7349a54278e63087328cad354d4a34da0ca8d2b45e6b2759a84f49cd5082849d52a9d)
(br 146
(k 6 10 0x3aca312ba589f3992eb316626d5a4d44ba053a4ed5257b6c20c9f3990e27dd6235722048d4d88d57aac5495a2a8a92b6b2c9)
(k 8 13 0xd49a46aae464d14799923cd0f548aee75799ad6420cc54f8c541caf739374ed356d84d482a2ab592255ab810af35ece35e1e3adc45995634cb32ad721666f185361534fe6e95acc2f8eb4331435966a198a6f57ccc36c95236baa293d12a46d76f252d9d5b464c7c6d9df4315a739b62b5933db483acefaecdcb6c7c87cf6b23bcc28efaecdca594b324abae9534ed4b5b6cb2b1de3bd2b558ad6489531a3147aa9275b73dc086495abeda477a3e4e979d692b54d9545095274a96d89f2b5573dd894352c54d94aee74a2abb6d1aa559cf1f23eefb8c24575ae4d8ad2355e75849bcce73568a28c62aa449ab6da21c93234ab20875b14932049d234d243c9f3545691aab5c84ea6ed51dee71deab13a77b6e128b)))
(br 92
(br 78
(k 7 13 0x10f7d0c2931876b126b5a8f692cea9a7f592568f89f9289f08322d33a58ef399768d1de2ed3e651de6118dc4999e623e655baa45b93e1deae6c85bd65798f89714e8720dce888e711ab716677b0c57d33348ca9fb88931dec327d5b35)
(br 70
(k 7 14 0x2569fa4c53d4bc0dad111de9fd6456da43cd265d9b22ecd910893367535d2cabc9695670a126c32ae4b71126b5a22264c32aeb2b485dace6ba3e45cac9f87f95acc5d8feefae8af1169286734a7cabb88c46c89f5d841d8355d2b4f92b59a4c59aeee21fc9356cd42ccef9993d8484dadcab928f32ad168112650cb3176599be669294506555cf6121265dbcd16a9)
(k 8 13 0x3d1e6ad1563cce74f99424c9f5389f99974174639df5924a1743dd8da46193e92dc46188b6ad748a39cad19427d4e516665d54857c5713e835389399975ca09f2299461ab453a665d9a9e429dd64cd762865397465598a70bab34990b2ecb3438a711693057314835391699a7de61de4cc85a2c9ac518a21d4e3166647d161664fcfd35929944990b4f936438b3316663be125d5b8c541c831523ad3e59ccd091de8b1d72555a041e8c7ae879d64b28f3acea50209762a049a5a55913e7b94748d8a3dcc50ed747585399c8b54d6627e5629cf777a0441883358c2859591dc5b2bcb78cea1c7d4ee50af3bc9f23e57b954f353288706b23ea7418aca9d0e4ac25d666bc654347d262acfee52cab4ab25a78228b6d031b2ab385d48ef1e8d750d1f72a0472cd4ba99)))
(br 188
(br 154
(k 7 10 0x555a449e9e29e9652ed219472a34a9ae89d254ab8115b59e0ea1853932d7286cfb0ccf8ceaf8fd14a7ad2b88af47d324951f54861c7d715a55acd20e4dc66b6cc92acc3658469326528aad2555e4cd2530c348f2a7738c358c53de7271874524679d763f59)
(br 114
(k 6 10 0x26eb4937ae9819e9a493a46999de15e6ba667a54cd7126c3246af8f88b59cef70571a1d142bc9b30e66a789929c9b2bc53aaeeb35e6e03ae043234a667a52c619ec93a9cb8d5e8759)
(k 8 15 0x12f3dcd739c49e8697c7cb6aca324d73cebb37043e8a8b6b9d6849873d15973c9424cda41c34cf5250d266cdeba39c5dabcc51323c97426d094988f26d5e6d5481ae93349b499a4aa95685dc3d2748c312a43695307266ccae254c9454cdd3a174939d45ac62c0d155924e2e955190ab374ab6c52ca1da4dab892aae853e4e97d2d4314f50d8733739254dda124e54e669be057126e97c4499986e7ab8a70da1e58aa909a8d0daad0e6848aa53d43a2a555e4dd470ab61d0c50eb2a3b4d238fbbc0690a51a4e95a6d2e2312127594f29e4ea911a2aab2959e8619a52fa58950ad549534ad64c2953655766e35ceb49c9ea3f692aea5a4f5914f579d647dae53ca747e4f5da3893a4719099ae9814a8a754cf454c1c39a4e6b98657c7e8ac7)))
(br 212
(br 32
(k 8 13 0x59869d8b420af9eada19c09d415edb3bc57916b33a8c4628f20eeaf2da8caccea2568b36cef32884acab68db68511ac994a7a962ccefac9770a453029ea8aac829c6bc0d74c0d1442cd653d64ca5753d1a5593ab94c08d2ac831b8824b4b53f0213c7349e13651254cf32b8d654536a743beba2bc5995ee73cc77aac8a1669d1669317649a6cda5755911fced15ca8d0d23a8ef4688b1666da749b24cda72ab493a12619193bc579d684cdc36477e06bab8cf426e326067a77d142bd118c9119e8eb9bd656641cb8cf4ced15596b8579dd7f41cef464b6b033d5658a95)
(k 8 12 0x11ac0d74aedb436d674ff0a4a8996c6ba20479265cb590313147923ec09b48daeb3422cc34a872a34953c822abb810a76b9d7c14089523ec0b94cd4cd145c5b65c5de7297157e7e3bce53033b2133fad9252562053a46c24d6b369618669103811de6d862409ca2061365069425024a86956db67a26c16db5091cecd0db13e45394ca47cda1b59a99212950af3483f9772b6688184a36ba1024ce042078365102469335d0650c5322357d383651cf81408d8881c0cad074a8256bbb11338172e74a5976396ca19495234e0b4299ae95d1b74f30c639ca99c0cf46048f996ba5c55a336b7c7d024ec478aa84abcd94adb68a29))
(br 140
(br 102
(k 5 7 0x778453c8ac8c4ea24d1f368b346d746e4da3c87f24d1aa9)
(k 8 15 0xda11a3aa65ca15f4f1373b29e99c9d53650ef27a2be6eb3394ea3286d54857937273aca5a66c34a84dc9ceb30c49b5d1b5d1259d8e59e8af35e8f690952344a8c346e06ba2749520430d2b95b495414eeb26d020db815486d0ca604ea990f32ed6630e3e9520832a9c61a54ab6d1164c94e24e3de66b3314468aa8f2a69fd0dd649c49bad362d692e144c91b5d395ae2669294e6d075ae8651d5ca992b43daae8aa3462a3e29c322aa555e11b5d3941448d2a96747c329561d64396f6959335acc3b387590e812a49508125443c511a548c34a9890652554e3f90532e526661ab78229c9da6c4ad6647bac2b54e4cb5c144d54a849a2d334683f92653b9532af1321552ac3c08468c081532e51360f2a757aa454c79aff674af022bc62dca5473a3e3686d5488f884e54a8e546d776345))
(br 146
(k 6 9 0xc08efac99b5d1813acd463a34b88ef31cda5666a9d16936a6a36c3c9b4c0cd6b2ad06d236ba759699d93b3aeb2a9)
(br 182
(k 6 10 0x213243ccc93291f31479a56b33ad744253328e4ce564dd1f79a64ba20c75a9cc51a4b28d2793289b24cdaa910f5998a8390f59cb39b85babcc38f861bcd47a1a54548ef22c9b24cda1d52aad)
(k 8 14 0x57569152cd1522a55a2bcd772d14236ba54c247b9971cb739da96a3856d666a04272d7509a293b56545b2c7cb4a3f4315d63935459815a5595755215b45287594ac1c4594ebe8eb35d950d7599cb59424cd10932aa49d9d66bb2a35eb284a5484a36ba29d3319a2a48dacd74e5b2cdc5dd3bb2aba2a6a5d94a39ca6286d549374a91b5dc0895d2c9dd6d431524ad76121ae579694fd4bb593f849694fd4b61abb1f0c3b38c38f933a1c1c60475b4b3f14f4bb5a12998991e495236bb37ace146ba4e579d6655595145495aa70e5aca8a99b588d08d45aa435d27c08d7ac8213968a99ae92716959676758ad93e04394ea4e92a4689f89593e555b59618c91d4ad2344c91a9511a569522352b595140c47ba8e954c9525ecf746d76133d)))))))))
(br 64
(br 136
(k 7 13 0x1666792b6987b23499a7de6335c6a52745d8cb4e9695754a8918e1eab2216ca22e7aae88dacc9f4cc6393ea715d599f47188587a2db23bc4594f3d29e99d953518e9a8a7e1499db53d95d77022e35d1de4fd96125b43ad173d594669d7350c7538cf45d2422ca763879a2d6622ddf593cae413ed75b84113b090eb3d8eb97a958e4dcab09f71926ad6683fb5cc7334668e763a15721245b94acd2758a99)
(br 184
(br 92
(br 132
(k 6 11 0x1650d9b281af3f516cab72aedb2b2bab286cd149fd96db1f0c9516db4308f9cf3fae848d06afcfd3350ecb25)
(br 146
(k 6 9 0x27c97324c525691a36c71464f98e52566595570c5d2acb49b1b345993e63b5c7393fb291b58d3fa48a922c6ba7eaeeb15743d355496629d5d55d8f59)
(k 8 14 0x1232870b286a49672cd439e8a1d9edb4521e85b5c59a16eb0b335db27b91b7189b67869d5d0f6292b47c72c2d2343c4389348ca5599931b5393f41c8f8cf6cd0c5b99231d9f1b08f35e9247d068396d5958b57458e756477d2446e936d256778d9b68a7364cfa4d1446c8b3956e64d9430953353ed3c97887a352f42d4e46d6339497a16a73e855a346492b41d1f5bc2c67a7e87a3f5345dac6caa639dde728e71cf6da28e79a8a7a8a6799a62aa487bbc85a7c8da32b3a48cf2ac55ecc85add231dec9b2ccc236e3a7ab24d60e4fd59256d71a659b52be93f4ad6e45d3e3231427d0e4ac719d73f59992a7054d4e3e257076caca8b9e839d66629af2b14f48d5239d662aceb4fcfc6caae27e3e2567d73b1edb5d)))
(k 7 12 0xb72acc503ec654e2ac5984a743e8bb3153f31c95a869eacd352ca3253d4533692a508f2cd8e2dd9620cf3629490e2a4d154a5b5250cb5698a3e8aca6a939296b18a3ed3c3bc94839122a87ad61f4b33169e675816964b4966892d744bd475158e7184aa4428da3e892d259a24a718498a0ee659f427d6ed733a9294f51753094e8a2a7499885a149392b3477c255ac9))
(br 84
(k 8 14 0x5754520e8fad23aeca41d1faee1477acab4abb2515d849d652cf42b63649d1f33cef458e7576136d1d63954a1f5254cd454d59a29c41e4e9b18aeb2c6c69caa5266a2a6acd20e44aea9e53834a3c639f45d90679a56b3315d631477cec4798a3cd67274d8c73954b191b6424b6acd9e2949ba3e95c259629eae9f5252ba5766e5768e2b4352967b09638eb2958a712ba53a9ea996747cb353d4595a6a4240f4fa42adca7a4a84b1aa563953266ef15b35678ad0ef1e9f492ada450e7959de65668229f45d62ae48d93a7b88731c8dac67b9744946a8d19e850fa2eb147b8ca428fa58d4553d9e638f47b98ead5c89dd8c8b216a9c6d4a2cc77b14658f47ba168db25d60545756db1b149aa8a4ceda3d0fa32b24a7a6692ab59b49)
(br 100
(k 7 12 0x3daec759aea32bac8ada4ce92cd133a497425e3e25cee1d68b25cbb1499bb35267d1491d75d53d161eeb33be6684a146b9652570b27d6e1ec4fd748f97238c25335581b4fac7538491b48559a64c529e849915b499d259a53ca74cd0951ab429d4f6b87d53d337583e98b4f4cd360833d6a6129d)
(br 76
(k 7 12 0x35cb30bb9ed5352b1c3e94a4ad3ac50ba0fae729449b5c47dca77b4c7a1ca77b4c73b1cc21cec727cef668b314a73b1ccd42ae46283956e415147d6b8c5938b354c7b2da92c2c51617a91ca95e4463d254a2acc566b64165ae34d662cca72acad2741dd4a5953d4e964559c58e1059a0ba3e94ac7126559ced73357309)
(br 92
(k 8 14 0x30aa528eb739ca7a135308d54c28e4675a7d4a27d6e21ee346ceb73d7429c7db59b11f69e39eba1eca755e4b490c535d4a1ed652350b5b883a4c7d55821ebaa4a94e7638f33ac53a66f71e655a2ca78abaea67634253f2b0e7ae8b2abb4f1ce39ed239ecb4b2bb3d2bb45958ae9f455a2c41c2495ccea6294999747b9f44b9763dce62ac9f108e727ca52c954a7a661ed2b92b342287bae87b92a1692b32ca1a67b91442acc87539851ef49a795930b6513ea99cf4999a12ef1a963853b5d46115a631c69bbcc20aab327c468849ea8aaeea5b246d635656929f912662c7ad92d259b351ce719a62dc6b92b6ca3eaba94e71ce699af8b09eda612296d6aee84ae2944391684e2c5594a73e84824d5455648cd74b739ebe28a9ac7c5ad5d53a133d1a663cad06e5)
(k 7 12 0x1915248ca6e9e9761ae9f42c719a66baee569a88593e7d1168487d92aeca76393352556292526570b1e63cf36859ec3dcd795a7c3e8eac6d4d66a5292a996635d3b958d749d2ac50d7256639f56e2a70926ca549d6649d8a9d)))))))
(br 136
(br 76
(br 154
(k 6 8 0x694a52e58519a5cdf4296f33d18129656294b98f91fbc86b986a52e67b5d23ec284e9f48fa56a53372369)
(br 164
(k 7 14 0x72b5c6db3452ada719deeb0fa3bd72668ebbbab24ad1fb19592967a1f439a9515c28cd296ba35ceb18e4ad376db37323114a668cd29792490c335d5a3e8adb68b72766b9d6c70e3aea7ab6b0d4a13e8b36cc7669e436c63a2d9a186bcd74759df855b54a61)
(br 174
(k 7 13 0x13b1af474bc3e9b21c4592254a35d724246494a710e2cc871b496452a273a089b48efc0cec225af474cedb2b1c666559332acf04b2324a5389125c8c9071225de71a970abc94f18f3bb6c7c27d9a28f815c8c71866bb941c6d2117693096463a554b19082302716c831cb3c098184a157228d2b21e71b1c499b253acd4b3d)
(k 8 13 0x54cb7b034f2b6afb32c8cfcb1a7f3d15331db256d641f5921855b6911f9f8b32b6869b8ef4dcb6c7eb215aef2db2b36c5f73b3f51ed235c4eb0e7a36d994256912461c296450d1fc8ab2b4859d0d5928f69b6834b0e7a34cc70fac91535998ed9c29a9644639a43893e779667d1a9614b238913090e244981b68d33d0e244af250ca1d97221f509c2a3369d69b450d99297a984b0229cab1b24ad3ac31866badcfa1934352cb792b47f3b3f212c0df49db02426de46d2f85b4848e862cf7d6169ec32dca7a6ec7acb94c0909b78ef93863d1d3b17f43b6a2abe8639ccb4b336d0d37d456b218a35d4ac706152a8c1cec72cf02acb667a95))))
(br 68
(k 7 10 0x2dcbb077abcda2bca34ab144aa74aca7a4f52baea94c2ab2b6a7aad0afae8a73c95d848af27435cfa539e5094f877d2495d744f9e50945ae4778efb2abaca95d52826d176d37a7d1ca45a94c20eb45ae475db4a516d4d44fd955d579f4f229c3af2a7d0579172baedb47287b458eb4fa96d2c9)
(br 92
(k 8 15 0x5e427c5927ed93e91a115793cd946c8599de63914f35912b998b322d533be8629eef31e969f825d664f98ec32963ae7ea7085d894f6c94b25cf28b9e87927c1e4d99facc8fb1eb37112b5292e5db164ec3ccf74227ea3af842a9c9d9f55e29ed710a2bc52ec4622bcf24ad4f84bbd1657c9dabc27699db5193e919468d752cac8fa329ecfd3e2768513b8fa329ed4c2be3e8ca7b3f0a56c873d3e32b688d214a59ecad66342419ce678d264a142ca343892b2cb4222ca70e309afa958f5d1164694a27453a94859e8cd23477a1475a76ca23485296ba30c2ea9c8791f43dde8b0a7759869f14f9fa6624ccf276f6274d3218e339ceb3b933266a72eacc27c571c675a95864ed2b46ceb5390f45b1cf349171469715299a4e827e7b5d29eaea949d6c8deb4b896157d2f33d2de669d6b1b4b712f253d3b9ed74f335)
(k 8 14 0x256b2965914653e3cd168d0b215661cad594f4e29514f50d474ff0a5b6b2164c2b832b466ba21ec72569fa7c4a9193cace7a27a596a66aa51654d5e62569bd953d4d5ce9d059916d708b598b3618a794eb33dbcc48d8e4b8a7578aeced76ef1273e8d71df2f49bad4a05e686ef849371dee0b524118675964759df193ed94666ca66571c094b3d14eb5ae29eaf3352ca52d253a22ccf0af2dcb345bcc5259ab6b6c29d5e4ebbd5ac9))))
(br 108
(k 7 13 0x49acc5d166558d2850ab4584be0d5731ca3cac9ecd53e8d15e465664652b4f9f4c908545885998fa4cc458cf3ed3cb6a7b4557aa430cfa256c3256d7157094a8af54b1430cf64652647d194f53e27cab26a2bf0b1f10f61cf46bc64d227c6f4cd0922d1a4d4ea9d)
(br 84
(k 8 13 0x9ab3cc723e73b14d511f45a6647ce73ea4b592463ea4a998db237675f50f0a55998a4ad0737ccc2ce564da366dc944999e3bd2b62a2c6293a1366d997574547b679f69eaf095d75359985f156e33e92b4fcef41ce7458af18e629935792bac3f93a678ef41d911966499f6d0af8f867b431fb6d74fa33cd511f67abceb45883e456d99d14a18e350d478fa4a3bd2f0c98f9de3be573f24664d0c77af2ced2eca0af67c7c3bd9f0f63beaecf8f8cb95e442ccc78fa576da28a3b3a38d1bb6c7c5ce7ea3a9651cab324dbb6cac4fa5e4bd6523e9f9fc96bb09)
(br 100
(k 7 11 0x47caf1ca8f9353955e7d0f7598af7792518c6f21d8e575654f5ca8519626a729cd5e6047352c3bd5caf2571f63872a6b9d0c2424ab814b8728e52bd4c246c749b0c57cbcaba56679ee3fa7d0aa52566d884cac8a36a6a515094b8778f5351b55e214af47d8ead)
(k 8 14 0x9d1ae631dc235de8b2963988d2950ab314a4595e1cc8d2953a9f13e2154b186a3a566b93f1f55d4ac712e5195e35457aacaba3e57bbd164247d21255097779e53e0e624d2e7910624e56855990915acf10a4b9464d95ac30628495a2a8f29f6391425c8d5693a4ad5710761c7d4a5153d12ead2ca73a8c87a75de3cc9d11a79ab51631c8f8ee970eb3e95a3d154639de95a753e13c730ba46a5c418a595a1566591564d92e5951f51909578d71e66a9572b4585794675cfc62cad3e2bc87a56855987d13ee31fca393ecf23e47ebe8398aa563d740fa568a234a4c8fdad23618c339d0e12691b0d3e1195e6ba9ec7caed5d4ae505d144fa7288d11a314e91f0e64bb1c57b3cf230a9eb0c4fc955db4863ab45d0ee8fa94c335)))))))))))
(br 164
(br 136
(br 92
(br 72
(k 8 16 0xc30c33d91a215321f4a730c9931c0c4ed5e759464e95535cc54dc61c7d2f3b8894549d31537176518e62e9131f13a9fabb2f31bbc79a1e27ed73ae2e3548d266061aa61cac4c91b1f77a2c4ad1f2685d9e98a4ea2ab30b7b8d47186ae933151673d9591517f2b1ce75c5e661748aabc62a8ccd1ce9d8f84cb1475cf4892765e9f13e22a7d22a656199e13a7d2ca8aa7b5d64824b1489206779d71507d8aa7a1f5125522a7367a4499477a15aa4253d224ba0f41e9948aa145d4c82438e0647dde1df75575091c6739e699268539d651976c31869f2bad533e7a1444f9ab090f3268ca996282891a7d2662a1c675a0699132e733d3a590b1aaccf2686baaccf362aeb567a33e2a2ec26b358a812e22049d22a893e91517d61a753335)
(br 132
(k 7 11 0x7f2adc652da73d1de3ae7b2f0d338e3e97cec719773726e4091633c8319ebb598e733ceb4fccc5d8735ec9fae8d72cec22d6c32aeda176eb28ee316e1768561bbeca2ea3ea942958e66a658a14a5bbbc811568b1d66ba7d1216f7d0ef61d945bd553b2b)
(br 60
(k 8 13 0x56c7c698a334c619fe3e22c8da5675b0dc634c45abd9e28caf1d7bd15e758c333cc963d3c9f53cf451d4e679c63aca334e6647c9ba5e8fa66a733ca788aaeb8c9a192af186d3266a5de4b6ac6acec46bab35d9ed949d895b5dd627c459de4fd1c9ad8477578c914e3fadccf668c3204a129ce31864f9fd471514645cee1f4a77789728d3e23653a3ed734ccf192aab551689266bdac23bc61b8e9e30d4f237354bc4fccdd61a733ac84195a38d3ec3326769d)
(br 36
(k 7 13 0x999af633ad590eb9e89f284998a89f286ca1f58a26f5908aeb4e9644690a4c88f27c4f91499b2a7a2958a5648abad3a13a992084e9f543a90fe3e94a428f44c90a38c9d7593710a52cceb24549d9d8cf38c87a769e29e6b9d6210f4bcf3444d741ea643a13e7d2148d2743e90a4693a2147a27eaa1113a1eaaa5122851eeeeb2673b13b4f5566bc9)
(k 8 15 0x459945d0ba9908b2298a22cca8909f4be7aa52ca117656849a47cbb33d1215f4f628af22cbb8a9f43551627c28a2cfa4f515468ab27cc54550218f3d52954314ba26f032cc8b3e84ad17150e645b15025951546b349b89a38c71894b1ab222e9e4db29031c667bbd120bb5998f1f4bc59cae7a167331672b4de2a85175958ad35b71534978b395dd48da5765a7881ccd37ac877dd6764ad2f75a748a98ab5ab65d899a1499a744ea5e9aa6777758c717681a74851324553d5e4aa4ad3742b5c4293aeb2ca4cabacdb185522a8527a42bac5965697b36da4fd5d55c3e94a2576f454bb40d3a4292b1153e90252954456569ba15ae12bb2c5d5d66d8c5750a4fd3a45d5d4bd354ceee4d533b1bac528fa4ad3d4bc7a25697bac2de3e4de2ad7429653142d763b298b374bd9b6d059cf6669bd646399)))))
(br 76
(br 98
(k 7 11 0xc726c489a66392ed7095cfd73a78912967647eb2245461465594b3b565a6c321e8fa362ace307395b6cd30ab95b1ede2566d9c69d14ed3a582caaa9d0ee26984a12452f090495f63218f0338cdb3ce6e36cc7156528c75b92431c458c4a1246da2aca52dec7991565bdf445ec69d94a5ba0656cd)
(k 8 14 0x1cea99572b1671919b371a65191b23cc7618c339cf35585596661b9cef19af314ad3498c92fd131f18e619091a4426da34b0d4227aa8b1c84afc4d6a231e7ac35292b4bca7cdc2b4eab2e849bde463d459ae32569aa6e978bf2dcc915664b1e8e17e6496719166719572b19b379991b4dcab1dec78f96d4255914a6499425ea563a067aa718e245861f434b1d422459218f1f1b6638b5db563cc8922acb740cac26c9329db62adc73766c545f84911e31618c92fc5fabc4ae2a8fb0cfa1571f2bcebac8c926671975b18e35f67623f655f69e47eb2c3488739c71f4bca5ade4bcac256db3ad0a3ad2ebf09e4ad2ec78488fda57927638c95c7d87752f33d1d65cca361cd54a9d))
(br 100
(k 8 14 0xeb1d69d2b4850ad214d7b19d79913a5690a3ac4122da46b9d6286a222485b4840d5f4f2066dceceb099a6e766b9d6890c2a8a843ad3accaaa85de9f4156479334dcec3995647946d73ad1222a9ebac619d661545420f4979867911e639a44156db48fa2e29c4493f1728dae3bc8d91e25ea751b5c7292f47d464eb0e9e3bcf31de79b0c8d95647946d79d88bc54bb75a44a19e6818a331dae3bc63b5c4eb0e9e13b3322e99aedd64bcc315e5198e6518a5dd845d8c7819d69d9da944ce5633c81a9d339ba3e5e5515288f985515096554432c5522cd)
(br 80
(br 102
(k 7 10 0x97b8ca728ebbb28c318e9f2c69daae2a12f5595e692948162cac5d95e9f94a22c95b1c2b5569f7389f2cde625ec322c11ac322e569aa7c528fe97956b371c7c27d765695e798489a5634ed0955933544c56d9795454b37)
(br 82
(k 7 11 0x45e76ab4dc812dc84a7627684aeceb458ad2dd2e116895453d57b2c75aa210953abcccac2bb9eb0c4f656979475448da5f3d5d897d1c95a5f3d53830cf22d0fe492063ec712f6ba1245d612067612a34924915794f1df094ed8ec5)
(k 8 14 0x27587633ac49276758eb658d75b8ef11b4eceea7c7d865448a8c35d927527d13b28ceb539264ad3538d334f51f4e845cc3b1b5c97bac6d849275873b5d84cd87630c357d3c30ced8a910b1aecc78b8abad6a72df1757656256a745e7a9792b4bc6296eafa795d18ea39c74f4cd2f758db156cb31c3ad4e8ba66b70c2c59d88a8bbb2965629579ecac30aca62a7a28e771f22e8fccc2a2bb3171e547521df51316eb2f61db42acb708bcf55b95895c5e66db5d895adcdb23eab638db27c1ec9f95adcab65895a9c4f63e5e45b97aec93085255764991f4bd3a512ca2ecad9e92b4cd2f47d3a6914631ca3274b24aa35863bc778eab70a5cad3b779c6ab0488924ed953d56e5699b6d8b09)))
(br 72
(br 102
(k 6 10 0x14e5d9c72b22ea794e46e67371668b8a79353f1f093a11339ba3f510d72fe561a467acc34892bb2fe6e27e3f1506252840d1730a94b227c812949236230a9433a9cd2c5)
(k 8 15 0xa8a7a44aecbf11f9eb0c6793b3ac67c257635ceb4257e11e719645d92719266268c22be7a2be2a69236559c68d61ab40e70934d6613eeb4257e266eb1b64cd9f095d899bad4f4ed591770906b47c7b19ca99c68da3f623085949fb793c61156539ccbb849a4518f68d36247cfa84b55869d0d75d8791a4479ae291c75d0b3c2c25863acaeac3095f857b3c4a89234a12bb2fcea424a689258ea29eb0c1248e29cba39aecc20ef27e12bf075c5d0924aed12212bf2ec40d1e208b2c34ea944ae064b88d852698a93747c4fad6a708f46d5f1714e57d3dae58c51d3cb1a9e9f8699ec7cb1881abca3a7ccc28e9f2f618a3186bb1768aabc619f4529867638c4ee3699b6c99b3c5d9aa2ecaf34b0cb0b0abaa9612c5))
(k 7 12 0x10abb0cb5b92f0e347ecaaaa7b2b5f91b267174bc43db72b5da748b94e4396e45d2b6588b93f334bd9e4bc9f3bd1712a4fcad7ea50d75d8bb679334ad7e267171572b65ab42dc9f22dc69f8d78b92b6d85dc7c5d54a1c64ed947b27d6f2b14b5dcbddec5))))))
(br 100
(br 168
(br 72
(k 7 12 0xa7a6a8393b1854cabab39ec6c4cd7e1672fa78619aeb33be7a2776b19b331674f2764fa9ec39ac7c596ba5969e3dcef41d4710775987659994f35c4fb34c38f8779ec9f30e76186ef3944c94e61ace5f1914f9b93727c61ace3e53cc39ac5479a16334a1a6ac3b196154c77e2d637596146e9f25)
(k 8 14 0x5787944933351af666cb1913b4cd3a4d4fb81085116550b4ad266328adb4998c3a790311b9ea14b6d2dae18e4ec951b759756156d11bc4cf5359da948d9338c93353c42a065db0e3e53cc38ad1429ceb92a323ad124289d9376ba74429f7021d65693319b687793231d5ac308fa76067788fab49963b5c8cbae8a47c8ca3e751e485119be91fa2a646da259a18c8b24adb07b92a1e8fbbc23a9e1d64753cca3eb1c31cef8f88db1e7a334eb928c430e32929256d945778a2c7d1b4652563964979038d94558d4f29ec73be3f3526697a3ee5529844d425ea7b1d4b3d8d866d8d3b53c4495a42e9f4528a31d4552cf63e13b3526b4526ecd8a86ba9f35057d8daea786175a94b1a9ecd92a848c93525f6d0ab4e98e7d12fa7d15ae13a8d89d6a64a7d29e99d15d60bb75ac633e9f2526aa2c7ca7c559a81))
(br 176
(k 8 13 0xbb36422d7252b146b99a72a4475972812ca3ad0251d6548cdc629b33b1b22169d3662e2376b2ecd916fa7c2eca42cd946e763dc85cac53ecb1b1b3179bd14618b5b0e1635ca1314b32a6244a159cde2e2c7372ba61cee373d055dae6cd3e1630e3642cadaeccf3dcabcf49eb662f352163da6a45c9ac0cb391e9ab1d72668acb5cacbacb28859e98ab91b2cd408b31af3b2e4cd176eb1469fb0a317522ef221d7ad27f656173253d3bd29475ad3bae82440ec68d8d7abcd5225d55d2bacca94b91b2cd0f36c9728127a0eaa56ccd54325)
(br 72
(br 192
(k 8 12 0x12b4cd3b1d62e6563ae6e9db14be8eb9b97d9997d9da7413b6f46ca7d4e564ac7999f1f9985fbac27e2ed7312cd1ae678b3e2d3e6f1525699986217374adb22e32b2d7378a851cac45d1f77ccc8ba9e99cdd3b450859ee9926e83a3e2e4de36184bd93e30e9f032ee3e0d75f945a7c7c28dae79cadb21871f41d370eb5c9866119a759862926e83a3e998acd49d9d63bd8645d1929b1b3986d4b952174619d4619de650bab931436e9a1873bc2935324eca7b5c46e9e3dd4f27e66eb34b4508bccd4ba9917b78e58da8ac31485597eeb17eb922ed71b67294577b0cc22bd6b13e397133b35b4710b8fd66bb3d)
(br 200
(br 146
(k 6 11 0x22c45a049da16a9a3c79a1622f4258c9dcfeca58d3b9eaac9d862b5ceb33c7b42cc3b18eb18a9eb5ccfa7c6c0e6c32adde1cd3e216eb10ec3216d733e063aca323d769d)
(k 8 14 0x14f4ec5656353e6646e76c516395a763dd075645cd3c83b0d3b99d94b793b2cb33819335da74959de4bd8745c77ccd122172b46ca7c7c9dc648587753e3e778f78c8e4858a7c38cf36cef998afa7a26ca266bf53c9dc647bcadb21b6c3b0c819773315395a5f4f4ed145555f30a28a8db5ecb4f958b7d9461d163e4ed1b62d459989da66187658fc0cdb45ca930843d1753e76b58a7ae6bf2b4cc30de64edae67c7ebb1506d4b877c7d765491b27eabe248de14b7b17a51531515230cd7b8acb453096f62cc2c6d9925e95e946d9af454c86bcbd5f2675912b6ba0f63316eb25f4f2c62acd55786bacca98dceebb3d1334be1e0c3ac8cf30e9f032ee3e8d84cccca7d5d1b9e87b28ac33168d989a2ec62b35))
(k 8 14 0x352891de618a36b90b6dcac8ba6c0c5777591b2744e8c6772511746d25759252ba0922e6d6ba8b3d23e9997b27eba274d5c289f2cecb1519abbac6a792f4ac75ccd3a4ad1f30abeccd8a29f2b10775cceca237630cf8dd3da12a65cb14478f640a74c396f2ed3a275532e58b752b254cb7d3d594eb43a5928a7dbc4aedeb916f52e9f7d46c95b666a684a98ebb78eb8d8a446dd65c9867a3ac8dd3d1f19a75ccca7b168dcd4758d7a7a3e3ae6630e6a2911b1b4a7cd5867599a618a835c79b0e9e0c37d1ef6722d0f5fc7c20639b28af1e6c335e2a1ec6da8d3a3ccf76ccac5d877b0ca535c522ec5286d618a4529ae61d0829c4cf68b71)))
(br 64
(k 8 14 0x2acb731447e8a5194563ab49e98a4d6b22a4fab6895cf68aeb133a2925b29256291722e6129f6908ab491722fa130d167ab909997725b29b24ae2acd28a6689e94647d994ed14b92da27515a2bac1562acd1883ebaccd548d0d149b1462acaa42b35b2a1206659e66d9de0c7565451a63f3d18a104698aa7a1ef3b1b353a2cac4faa64b8b32acad6394653d3b372ee4f8d94f515b5a2e2b4b3a7cd5ae15a276c732879cad0b15314328ba31cc22eca331d0b3d5c83163645d4f8acdc4ea8a684c52763236cb38da2b332ee32d3353ea64fcac8d8a7cde2a53e7b35758a2b64b5859cae9e9982ce9fad9bc559b81)
(br 192
(k 8 12 0x1871729f1f13a9b94f8fb64b191fa7de49a9374cf422569bc5c30e565692b4ce9f1f4e86b9ef2b217376cd147599a2157218ebad3d3a19675d4e8a1732b1731f23fa19d91f41e666c45c9849928a4e9731f14f6393f079a89dd74afaeea9c5c8b9676b13a5ca8b4f0b9858c7bb8d74f9aba115f6b9d666eb427dae7b997359bc54758eb1688f9853a6a82db6895bac729539915e6b9869d05d54b54d252830a945d1ae184d29d2568b89a2e917394c2855c96b22e8faba47f4b895c68b3d)
(br 200
(k 7 12 0x9e96547d33d8a142069d2162a1ca9d1ca45a2e851767a611b230952184a99a9f447d8e9a93f23e8be955d6649db667aa52ca99a3e9aa2acd10fb2965d890f4bc9d217652bab2c54c24cd521af176c8cd32cb293a6cb5d031ee6b9dc6ba2432cc2549b34f8f91725644c7dde1ee75b1d17394db6646daa47bb667b45)
(k 8 14 0xc519ba50b94ecd4174855c94b3d4542b63e2172b1ae5cc7d3a47eca47e2a4bc95a3f899ed142cb2b14f5c92f4fdae52c7e8a2766a1168fd162a4bc95a3e47cda47d0a9d23f65075cae8a66c546694b3519b2518ec43e9d627aafa299aa927a1ef4f206859ef2b4f68ad91634293db694a668b2cac890a2ad4f68a276209736d33444866a24368bb659582099a6d56d1525d88eb0133b0aeb1c5a10ac739572276b1b1ce552cf410ac740d7266c549b9122176b09d61cecb5a6f654be564cd154d861cad374bc77ccd5a1d6c73948bb6e7b45308cd4ed1526e35cf795d15b21de57877ccdd74533553a1)))))))
(br 108
(br 168
(k 8 14 0x1ae84eb5350fa92e2499a5e9adc443ce64fa06575031cc85639e45da2435e8a3ea1232c831f485a3687acc478fab75293b5150913e819f4f22dd129d0c73c93a44b148d8b331c52cf463a07454d63e13e63c264a991534d5719e9a135abea649dd144c8a551712b8cf46b9861ed5729d4a35cc3a289966cd63e1565296f454d4aeadb3d27b1b43e5e40c289330931240d33630cdc49334f92a848f91f17439dc68d92f7992f87a16a50f78da4d6635cb8c649d926b5cf48fd1606038c76b7a86a56197f1f728a799a2df4f2fd8629ec297ec34cc7c133636b9612769f259aa44979534be7a58d4f9296353e6a137a98d397acc97b1e1211b9ecbc4f5666385da966b1f1091f54a62c667613b19266a7c7e8a12f59c9484a8a38d4f9ac7d9a81)
(br 176
(br 80
(k 8 15 0x1d48d295152cb45165a28e4bb8b6b0caf3369eb19639e85596e4694b17a2dc442d17a2e245c99a29d179e965a290b1ee6590b6b8eab7296128121e15f458b8c4cf6373b052a0545858a73136b53e368a8c732ce718e6596f5156373e85898bcdc5be1e30e3630d4f8a85db5ccb3dc73997374f62f3534a1c82acb7b1e94425289da6b81294ea4d43a94b3bd08e71aeb713e9faac6b99679a946b8bb8493b529d50325)
(br 64
(k 8 15 0x83c5d6b53c5956631d038c9658a8236b76ba746796e35ce755ae45d95365a962f371ee8b813ef738d666bae422e732caafd2c856ba74c55b827e8aa7ae4cd738ae8b3a7ae5e6276b8d14718c785c253d52cac4554e2dc9da949ea56b98b85b9672ba7cd40f333e9eb30b32ab343cd3e13ed73589f2aece40d1e43d3f5997467a142dcf3959659f9f5720fac745c478fa6ba7c45e569ea7e3eacd4a53c71adc4fbccab0f62a8ba2119995b42ac93fbea9495a068ba2452a458a256b74ec63c253b25)
(k 7 13 0x12ac512a18c314d48ba6a772547a4dd2b4d5caa50ba4491740ce51750a4692a2558a4ad374d5255288445d033950a214791f4ba668892558a28b2b257354954b890fa628855c945528b99adc49292b4d59a1cd4b40d3a18d032324ad358b8ab0c53592acc42e2e95a4a9aa7c369254f8c32ed1649566cd2e89f40c9bc5d352328ba74686569ab351a22f370c5c4ae32b22f3513e598629ac954a91)))
(br 80
(br 184
(k 7 11 0xa7c7d074fc8b9538fccc54e3e1ed072c6b2aded73de2e2acd713fb5b0e172b28e99a7e408b5b0cab2dd334fe8b1506691761d8c5cd3ca78a514d165612b38d8763061d5e5671d145e57245cc393a57dbd874f8fcd44ad2fb6814bb16063e43d078da2ac3b1879ae4af236a5b0d3322f354be9e47d152d66054a5bc5e8b3d)
(br 200
(k 8 14 0x29e84a8ac33cc4f90e22ac33cd278f24a17642c25452c89d3a9cab728a3ce4b7d27a92a94b5926629762769fef4fa668595295d0f34894b4f5de7a276a52dc30e3f0b29f1b2fa5bc5e8b89117a292b277252771516e4ad8652d14a220f1761c95d753315d9da671549473a127a9585bc94fa1f5362caaecf5721d53b23e8ba4b3d5299a16e529f4beacb5da2a044be3e35e5616f1f18635d6f2ba2909514a53967a295090b38494a7525683d564a99)
(br 192
(k 8 14 0x4dcaecacafa8e998aef157d9dc942c92251e9b3d0ea48b8b15115a7a77352fa9ad1442a2a256c32de6a6157d9280d5e68a254a29ca855289d3a8c34cd095145ca8b154691f45d3b4ccb5a76b6abb2b2129989d1b677250b99dc549dcd44cdce4ad4a61d14a3a114a668a22571722f4f2776247c85cac2891b17a295757461a9f1b186aec3c30ca22bad746c5e7a58d4f2c658e9f351aeada062e97d274ea53d0752cec694ba52cf64b8922e99a761fcd710b8f8fe4faaca59588ba9ed7294cd9a91f2772b0cdea7634d1af359e92b30e7bd7495b42aa9f68a1f4b926ccd8a885a94ab27c4393ae713e09235216552154a5926a41e77551467592a044255642d4a53d3b51451656d75b93d10f35e129ea8b2b494a2cd5860a5959e6af26ac3669253342e8ea4ac258a99)
(k 8 12 0x16d5f58599c7c5d99646d8e598e78bcdc7182d2073a57c859876b4ef0a4bc7b9aeb730eda42c7b9aeb730ecb2b19a3132b618d7bb989313bd6c677350fe2acb730e5e5953e13671cdcb2cacafc1e3635d5555c83d9c38e6f5f2fa2958730f133b2f3358f8b5977ae8512671239cd7b2cac5b9ee65a242dd7661997078bd145ad376b9374d4cdbb9334d49bb5c99b36c6204b908d5ce14c39ae55d96765acb1b0e57b335d5e448d968b150f7a5aae075b2ace122e51b20f4b4ce7725))))
(br 72
(br 192
(k 8 13 0x53caeae253f5b2b2c6a7ccc5f5025f7133b2aab1a063cd0b54963b5a8e53cafad7639582e53e43b9c66976a505d5caac5cb0e772516335d4f95849b0cab9da6f1522ab58f741ea65fe2e29f5f1c75945e6e45cc99c6b8d4e5639cab34c5491b52aec5d966cd22e83b0e774518630dad45d5322f4dc793b3128b917a6aa78f5288baa7895c45c4998fa2f4db584cd3571a38c3132aeacca94549bc5cbb879ae4d74ed3e45d8725accf430ccd2657e13ec3c28c35ed6b4ed0ba788adad4f19f179b8c30c3b88a430d3a66ec443d1761a665635caf2e4528f34cb0e7a30cb1c6c6199aab0ba9542cd876346caf2eae42e69681a764b35)
(br 200
(k 8 15 0x15d454a93149d29e9d917a2e248490999dc4a7a2e5493a6299a811866698a991526293a53c8dced2f497124248bccd2fb88cd315321863cd3e67944a2a137118a99378e734c27b1f5cb3c6ba76bb314cd40e3c62ac62ae76a799a58c9ed3c7998655cef1253cc2c26e230ccd18b3d425336b23e8d92b35ccd1bc6ba0e938b95d27785849332bb3b8a97792e844ce9e9d84cccd4f5748cc5e8a18a4e9331f848619773b1e66bd3e4b7d20e8a95d30c71c5471c2461a2a84ccc38e2a84cec6b9e654d9e38d3b61cf63e4cc6b99b0345ca992d643990a43d1710b45e8b5d18487a2e7313e8ba5c85156a9917a2c0d86424978ab92b0caf6793b22eab1ae9da13532328b9a195d15764948bd159a2073b42ce32675311f81a758aa5)
(k 7 14 0x61c251551413b4d54d178f90754d1b0d383c5e8a8a85db9cc353ccd8ccccb691ba79173dca797f1f848a797e71c7d07a2cbc22cc5274a56b8b5d8d4f14b6d668b1b362a1164eaac69a96120f6799565f38c8b2a481a748bb348ba968b2b236c48ab1aea5148c252c4bed6c7d3c8fa57631532c6c38fd67628a91714a296268b3d186c28b95157e13ac30c2b9a794f58c4599b45958c32e67b35)))
(br 184
(k 7 12 0x5bcad3d5647d31453e564bc619e92b9aa949585b9172b2cb33a785af5ab6c7c8ba5e45e56d723f599e9591578f8d795d3e6ab902ad6f2b8b93d107999a5a7c7c9991f46e9f2b27a09f6baae57175c8a7c7d2b2368b98483917959f54b450a7aa6560d78bcae8a4ae6acd04ec7d1959838d731f9f89f2949d13b1f978d738ccd2747b9c66693aab2965709)
(br 102
(k 6 8 0x12b26e9993246c5495d144ca2e4ae6627665c7d2ba7cd4998c1a569f34a43b9e76174452a4990822ca966b25)
(k 8 16 0xa93149d18a5589f54eda45f0abe91f46d2b22f4d5667a2570b1e67b39c63a069f928c72ecab9aa941f56e28eb7cdd2b15695c94a691f496b33d196496f64fa9f355289526e54d4d5667aa56289da9f1b27a9ba574b18a5bd5d3ad722a92a7a4ad3d9b892a2f639a91b2dcf314a559ce5f72257525bd91c58d6e5597458dce699cc9ebdc99916ba917b19ee9f9d93526b1709b22caa42c951522a276f72af63928f492d56b223692ced370d739f1ea3cad4d24a8a87b5913392df445d4a2e88a22d8758e4a58d33d4cd69eb903eadc45d6e9d6b84ce3e8d91bbfaec2ce6e9ab5c8fa36f3276a993bd0a6b2b5293d22f371e6aaccca9b432b257355cd14a9a764ed8e4cd3b8b8e335c8f93eab95895adc2de56c74c892a373b4f49ec5c5d90b4f93b4de1eb310b27da665cad4a166cf04faae56cb31d3b09)))))))
(br 132
(br 80
(br 76
(k 7 12 0xa32bc30a7ab90db9e91fa890bb79510f2729d4296566dcf4e62cac0cf4235ca3a95ba125e92d44c2343651b73d5452ec712b7184f1cd261cd4e7592b3ad2e29d5e42d46c30ab8f861d08ad4491ba8b34048f24ac090c6aa12479d48b22564ad2f87b1cd48b25d5289728c793a89a28d2ac5)
(br 64
(k 8 17 0x152188d46da146d23452e145ddb48927a449342490ac2afa9d0ab659ae6d83c862351b48d1b685b289517b63a970a2eccb334a544831e56db2692b215855f53ba91ce448a5c293db6ab4428e727efa31eda32cc7b29d4256c7156b5aa6cb2a6d70db35e8e59cdb31e7647ed7a123f4d9e86daec13d2bb1aaec713d5b9b61fd56cb4ee042ce6e18e4f577378b829d8e6589f5dcf4890575ba74157659e8d7176db2ad3a29513a90a36589763885275767516ead9584d2249d097639965d9d45dab64b6118e33453b1e3e97975604d68b256e164b51)
(br 52
(k 7 12 0x2ac52c7d174cc638db6588fcad869d1525383d99753558af6187596d6342d4a23ea59b9472d6a3df6664ac529867b0eea79db145ac9b6d94a2944230cb2568c714acb30e9b3d1964f57d18655d96560abb2cad3d8d89f3be4b61)
(br 40
(k 8 14 0x11b4952fb7e1495a4b555d42158630d262578f12bc795d755bd9492833936b7b286726eba6970bad25638cd7619b652df41d44d9b92b495334e95f54d473063dced3735b336286dd4d3b51d4d9ee044f4a597661d9485df6563148bcf66e5957d92d84be92f60c7b18691d6d442371e2b9ce21586145c78aeadcad256d8552154a23ebb3dce30da9292fb6b146598a891c632d124e98a21e28d7146758d79e89a4eb0c529b6c5488912ec718da8558452df44aa742b98e31d1e47dc625692b0c92b6d3a0918a893a88f8db95b5c36e56c723636ca595b2dcba1)
(k 7 11 0xdb10b95a36224e38fa4aab0db9e98ac30625481209a8521c71a271e31ca92badc639ce18e6f6193d28c775b92b23733495b647dca75112428fa334a8a7a8518a090c4ba21491394ea1d431394aaa505193ab72e5ae274311b5865bcbb092728da732a58e125512259a8d)))))
(br 72
(br 168
(k 6 9 0x4e9ee87cbc59c6c61852d3ac32fdca33cc513ac377855dac9325ea9a16a559c7c4e89d4fd3e2945da4d6725)
(br 176
(k 6 10 0x528d55c86bc2d86217431f45693ad75d89d2b49ea956628c3db0ca522ed562cac5d8a55f91b679aa33cd562cdc43dde43d0b4f93f4ed6725)
(k 8 14 0x4bc6194b2b494529d44ad7e5c97b618b93088f92fb7afc92a3e4952bb7b0cb93992f26697a56c32e69613f1f4bc399ee4fafaa28d5aacad255da742ecc225692e846189a30e3c738c226d1d7224cdb1865f8e630dbc5cd2c47e6695a4abb4ed9447a322173f8f83db0c8f88b8bb54a993aa5958c333c4ea965e42c4b976c32964ac50da4a9555f4a249452d7447ede8de1443df435497a96ba575a5c290b21efa92a24be9aa75d087baacdb1b6bb0a230b3c7191fd088918471a4f1e31e43a165dbe8992deb1e86d6b9256176a98fb56ca0dec3126cf18667dac23c71c7d9ea92b48f91fae8b31c6a9c7f0aa59e8bf23e8db0cd533c595866798446dce498932963e23ec3354cfb79cc58e4a8fa36144b24aaed3a1cc49b3cdb2a671a36750651d586993548789dc7dc655d63a98594ea958b91)))
(br 168
(k 7 9 0x14aef394495b62eccd274a577a046145deb48fdf54a3bce54e8ef629449b956314bf4e9256d89dc7ca3a1f2f16e55cdd8e4bc34e3eb725ec77284e9a6b7236978d338e3e92b1ccd408c32fcc7354638639b6934eb1425ed38797da395d23f7d72a94a299)
(br 64
(k 8 14 0x39c3bcfa1dd2b8facea923eb39ae991374ad525dce75c8f44c952ad1d46a9724d0730a78fa958e23cb31762ad3e9595acb16ea393e23d7654d4756b3cd0a9a277a15346a19f0f2ec9f4ad4ac75486bd1d3b19e6bdac4ae8e9d92ba9eb42cc8f35e2e31ccf2acd78fd35733d09f13c616385dc7d254ac41a562ec834ac8a36ea499a6e32e575511f67ab5529d19a5da5e31ccd958cb256c7256cd12b63892a567d234655d986ca1196591f29d773310f6597663cac63cbc4294b254e93314a42d572b4942156e4bc7b9a56149f35d6f2b268d733ce70d395aacc3655cdc4256bb35446d255dea53a2563ea86bb5299a03591f378ba56bb3355a4948d943216d795a4a890b72ae5692d948d8d72ce562cac792cf57361)
(k 6 11 0x46d174943bb1467ab43b9748b9de72a9473a346294a1e95a6912b5d98a1145fb953a511de7287d1ca852e8e55282949d95bbc4e8fae51c88bcdc2756e52cad25288c32aca5496e2b9)))))
(br 84
(k 7 11 0x2343dd3e5657656cf47595a9d14a5c9d6a793d4cc95d3c5c92b52ceceb10b143dd816147d99a4a9e91b59479b169e4f5151e629656c575dc424a5d186ca33e7a144818a959294811e699628bf6b4a7ac63ad4f9ba7a9591f45e76c5c085ccf466c5423ce37599a5cb16e291)
(br 76
(k 7 13 0x9d52b1c738c79e8858aae44b94a1944d294c24eb1431c9da28c735cad5159a35cf30c7a39e6569649518ee5528c73544113a7d2da3cd47d68c34befaa52886b9f435d8a63a9503510ab669862fcc39e85594abf126c34e87d1346516652a040f475d684dbe8c58a2148d1744d2042eb947bab4799865694b3d186278c2266c381a746b9e647d1bb1b172214abf0e55295ac3147beb344f9b659b16a291)
(k 8 12 0x22a45d4fa3b5c72d0c8b98ec52373b2ba28e67b5cc5a7a2f3722e8182eadca563c942ec629e66e184851e6560f2c55964a2cb2b4947a4dc3ddaea1cad255682bddce72a69594f9d8cf9995b1527635e2e575251875a0f4adaccf44b84f99cd5174aa31c5d35d4fd4b170225ed713349461c0ad33d0f23ac67d3cc3652d23ad4f30845494f2c5b8a04738e74f89e873591664fa4c6f61856d64a7dc59e4f5151ce9d46839494c8b033d2e8d333d3d19f151ce6793ec54089f26671aca24e7ac30c230e7a44975ca91)))))))
(br 136
(br 154
(br 92
(br 184
(k 7 12 0x694a1e6446b044fd4b8991f50d2bb18adc7cb7ac2aacae9ed91893c92250963352c49893c914b18a51a29eb1b654a3ac2ed0361d8f3244ceb58d4f1c6bb9a1b1989a799453db2a5ae831204a7a9458d1a52b64ae90256b04b1a66ca865aea47033d2969fa662f64fb0ec652d5b51ce31664ad3f337593325d4b2576f32a4cef3a50fb752ae99e069e9d)
(br 176
(k 7 12 0x12733675a8664aaa33465489434acfb5d13b176eb9e88919e5da7e8e8a82b4c9cc922bb22a9dad859a949f2b7a9226916cc5c9588babb2b50dd646d179d95b4de4ea710f4fda120e7aa193d4549dc885997eb7cac9fc4d43bd86cdbd151073d4fb0cada8e51e4e51e2e35ca11aeb3166ef1864895b434de2b4f)
(br 192
(k 7 12 0x9bb23571b258b3a2c722bcd4d4b115d49b26e5a9364b1c2b2244d1fbcd3c23cb35893753ef21c667a669d29eb1c8d3489a9e2f71353ef229f15192b1c8d7434c911c68d2b56255c53a9f4733ce34e895d3c9d6cd54a7933a9a9618f6f2ae99a976b266a7d8e9a2ef57297675bc4ad8763aa9b91644f94e2100a9110229ec327d2265042249176ca96bb3d)
(k 8 14 0xb5ab6b7d3ca7d348acf422caf109935d55444ea65ec87dbd33a68b1a7d132c743ae889d7499987639ee6447e9e1e713ae84d29ecca7489a6828d874f1e664c4c63bae7aaa9e41135d89a4e1873d2875db185293ab335cada9645516596a69eaab64144791a51a32889142449745d9128d11f4deea9d108539265d2849929abaa74b253d5aaab04ab8e35be9e9e95b6969a234c9ae93d38d5daa85e6beb5957add3455d535de3e2a69d89dd49ea4e4f6275dcc89d1754ee645554f8f95d9ede5839115bb5b22bc860e4579a7a7a53ca7de460e4410483108459778b20cb227c5548834992792249132879664d952cf6ba56cd938c489f6ab89))))
(br 76
(k 8 14 0x29461a6645489665a9648a56ce1448d546b8a16397e30cd75548fdd72a47c2fcaf3acc335ea3953e8b150c63c7c49ea638c9236ea238e9b37668f345c49d6e4f62f7718e41992568a76bcbc5bd8e6691f4cc9d5f9a75330d4b79065398ba244cea7aaa907521ae35cd248b0ccd389512a6aee74575af3dcc8731221947d20ea4668fa52964676fa294ca71648a731c75a4ebf2e66bb0c5f98623ed3589927d23e664a5a9a499bb348f9539ba7aa5bce044ea7ad489d32b7923ec93e91f38d9a4f59927b7952e448f89d38f223670a0bf89a3f7923eaa8329c459c2e046391f5fea4d212b6197e9d324fa38c4f98f1f1c7430e38f8e3a1e1591669432c693c7c4494e719536ce149793b44d278fe454b69)
(br 68
(k 8 16 0x2eaacc4af2b1324a11929d151bcccc5899250a2c4d937284c96b95e75a9cae8a7dd6f2b088f5548fde5610ba4e92a8b0d795a3ea7b484eb648f8b14591f53da752690d25a5513d93e645695477ad4854712bb2dc47ea2c95089d943759bd22e2769544679a679589f41cd2724ecf5791727689a2ca75d88b27d6e4cca995c13c9d194a7bcac2b49a4819de7b4bc4e91e9f649b532438d1653da55126e719e432cd345925620c2bb0923cabd42a511f4594e2271f5f95d27a8fc5ca75d853a94ad2759e0cb3d5549eaab511625d8b127d4f616495514a4ed8453d45b291)
(br 180
(k 7 11 0x11350c6165645c8b89a86a52269d91393a7493a7689861cad13c092b66913529612c2cd08bc4ec254f0aa530aaa913b09f4f26a4710bf27e2658e8779147b38cda18ef2fe27611c63695bc58cb418cb57d54d2b132211f4e9a41a63f81336f2c10e61d67d5591e2f2b098451d5bb0b5269322b0b7ad49f495893bbe3f814e869568c32b72b28eadd0c27722bcc7d4ac9)
(br 100
(k 8 16 0x711de75869d499a7508f5d8ab23d5e7d14e5e5613084d195610ef61964b3aaa8f907026a4ccb5226ca7c09995d5a9092b3e049a0858132de4298ce27d9627d1e30d4e592cea18d647d84d264479125b166551171c8ef429d4fa3aa299a3f810924dc4254563a93ea743893a26e8fd45616689eaab79584cd6a44f54e99e04d2ad2f2569793953a196369275218658a7424aa3a92a88fde4b15459a1246f53a6123f513ea844f599398a713d39af71b14e8da3cc2aaa1967aab08e398a61ccf641d4861a2e73186aea2f7b53c9fb089724c47abcbd8e6ab186a30ca3ea7ce25ec8a9cc4e91f4f27a9f50a442c4d92ec55cce26364b1276565c5614acefa188f22cb333cd713eef8f8b0c5c67d3c27daea79b89dbbc308af28eba4bb5c4bd625dbae7aa5)
(k 8 14 0xa7254cd0c72758624ea724cba6683dc7c9329d4aa1186699962a8c334cfa45cb326e9f6688fb8d371869d52ac40d28d09320a570210522146591c44fde495a26a1d8444ec2916688faaa9515e4d9d4545614a92b53d3b207271a713c09542ecbf32d2a6a4ea69312a893750ef2b0b342c881aad1b1eca30b28fd4913b0a456215f4f44d3b49c388c321cb214f55584aae55b120e0453d27bc999b08af1ca7993ec3c0833926c32ff526927693b62914e89eb2c5d27ac2971674a8ae385ec9649eb0a5c4e32c88bcf4a8ae38514ea499a2e6b8c34cd17b187b60ca7a7a4f791436194e30ca79596353c5bcbb6bced138b91393d854ad9))))))
(br 166
(br 74
(br 88
(k 7 11 0x12b1965bd5561d3c2fcc332e5629e6f270e3619973b179348d91854a54599b68c354452adb6148c6451e564ad3f11fb694b3b8c92b4fc5d9973b34da42a8af2ed4a34922891b2164d95a7023e8bf2bcd299)
(k 8 17 0x10331d616a4465866798e493528c9549b8e64658e7908bb5d765998e811095d8414cd86611ae4dce3598e36182395d5f6396428cb22bca33892722ed70b238b0c620b2a52ac34b0c9222e9fb0cc2c50c3348c34ed27c0927aca129d045b5d7632d5e6293a32c57afc27d7e5da76128916636284cf461619174ad76465095f8348a2bf2ec464d2c34e8a527c1c4d2c327e6d9b18bd648b94e1446961c658a911865f81cd263fc7ca76388f8d79e8e395b0c4ad86bf6c88b0c234b1ca362a64538c3c08c710228a7537ac8e76046ca66c0d4cc08e7accdcc0a748248d374cc174b23a93bc127a9bea4acad28984879a7c4dd1f43b9cc348b044cd3d1c69ed846156d8fa6691d46124257964532a1))
(br 64
(br 88
(k 6 11 0x65a9467c9c679c6cd0f334ceb958eb8b9de1a66795495a7e8bb3495a7e8bb672216f2b3bc75c5ec2b90eb64475d862e3ad4ea7c645767614f995764f69)
(br 70
(k 6 10 0xef14e99a7c539176b9de2858e34c71b64895c966a5182db18e2ccbb334cb20877c5d09419b627ca799aac2c93a669125953d1e671b64895c86cae477a251960942b7)
(br 79
(k 7 12 0x13d47c6c93a1f57635e3eab1579eacab7172cf27e9d8ef45e6e50d37918cf93c246cab24f565c8ac249d615a48fe475a4ad1fb89cb4f0e59d9d647e4e1cb27a791f1a6b71d6ab33e2e48e12a70227233b8f91f93965165c8ac2d9226575d22636e6e958ac932c50cf5cb6489b68eb19eb99e867ae72333)
(k 8 14 0xbb31e762e4bb31e2ea5266599ca639deb7266cf18250b6c11f65aecc78b89e9364eaeca7679a4778479deb32768bb1d4a6d849e2eef55832ebea79fc8f47d0f29eef5b8cd31493a759e1ca7798f3b0d73bd7663c5c9913acf14edb14f9598e729deb7bb9ec639de53d0e0f6b3073224f665aee2e31cef918d73bde62edb622eef22e348f6c722e314d23db5d5753232b488bbbcc726ed712b395ae7798e6923e29d17425de7b5589d1deb9678d9224c1147338ef6b8e341ae436cef3969eae8b99995c5092b31cef5c9ed6f65))))
(br 174
(k 8 13 0xd91aec91b3270d959a3e89ccc47d4f6ccec36676a1a275129e5f4e331e3f5916789a9eac91f19e77a3f4393826489559c65cc4e677906d855b36f2acad3272e26c9c72ba1823cab819de63c9c32eeeb494fb8cae8e39cef19f6f2cf475467f1929e2acd938ec61d74f566461deab23f5b33c5cb664e2acb9166c5a86eb172256b9cc9b3635642cd726bd7b71d3c4c9175cab313998892c4b28e734d62cd295591135cab3330ab58b3cb18b993ab2d99f8a993ed72b2ef2b2b49b2d34cce356e779129e9f8adb3cd91626ccfc8198e898b977d1e4e156639c6365734756e562d2b12ecd938e7761)
(br 184
(k 8 11 0x77d2c6194e46d63a796f2d6a7d8d4b8fcf453e7a899de5ad092c867a8e62ae4c1229ca18e59c6cb7dacab52e3f3f1d66b99a45d4e58cd7287a345d8658ed6a78b93646c8916294e290cd6c984275b24889d315727d2c8c52748b8b1a274b61ad66069eb913ac122cac5293a565094894329f3d4adb22349d6088b14f95aa69facc3ce569f5c89facd1750c759733d0cd6c829302cc9f5732b16e2e57e67c4cb22744583c91a4ecad3e1cf2b4fd5359ae41766cae51a6453ac1228b1a9f1f18250c4dcb33)
(br 114
(k 8 15 0x26eb0aaa585556c89f2bcab2aabb44a749926e32e664cd85a8927b0a844c9515854235d335a4d3a915358592332a8ac30926653a3ec9508558e6c936569589091a532264ca0696ca645d98ea142db42d264cae8e304a7ac460992999b8991b2b0a74b19de041b264c7c2ee3e89ccea232499267515a6da08971a262fe4ea79af3726e53cbf93d0c45dce93a9ea18e349d4f8f8af33e2733bc8a9ccd3fc8889c9c1074257927afcdec2a52aa4c8411c59247c8fdb6a233c9bc2446d179b8c395b66c2910ef9397933d5b48d179b857cdc60c4e6759)
(br 44
(k 8 14 0xa1a8f2755ca99b73311399dd44c9725289fa66d9ba8d9d2e44c69336286bd4e7a2c463b1489a6f17d487d265922948d116639378b899cad37a9ae42951a496c893aaf374cc52cf6f22649ea9613812066da7e5c9c663d647388da46a730d33818b39f9336d8a119a52a658f5112b9e8ef36e864ad1f1d6accfc779b743169959234ae869e92b31cdb9b927564eb9fa9f0e4acb4d0d374fc75ab33d8b8538bf614e34ccdc3bcdb93a4622ea58c91736f0a71d0d3dbc8b938c6056995d1cb197eb2b0a276333f14e4c96d6697930b816b95789ab337b585f9c7371c7435b49fa87854f61230ccb33ceb1d63ae568b1434dccb739d69f96d30e3f9f4a522675e06569f2a6256b9244c36092bad99e4ad534fdd671acc619d689c0c649438490924532acb6e6799)
(k 7 13 0x332d88c419124599de39134958ee50d374656655516d91996796f25d4e266a733c9a1665d256aa9f5b2791822ccbb0723ca9ce318e9fa2ed95ca343bc8b12e5da7d722e5795655160a24bc991cc892c0a1231ce3ac8495c8e30fad91e88d224691c44acd76197d738c4669b241d495964581aaa643991e5c8e21a45c9c424a258a2cd811de59ae51a0a6ad8e2349326ce04599162e4e34df5399544fab1)))))))
(br 168
(br 153
(k 7 12 0x5e42bdce2c59ee31597399eab3553726e0ab43d2e9bb8ceb39d675319e4df0a3ae7a1cf1910955cf53e3ac75b9d673f04ed6eabc7c8fd3d43718eb4ed4317e67c4d562ed132be6e47d37a9b941675f564af4fd7e4de1e2871b73889b2453cf64fa459edb)
(br 151
(k 8 15 0x30cbf33c2649da9dc74329e53cdc539333d14e4c852a65091aec3a9acc29c99b6853e269d986b112e99284fa14f1923299062c948891284992ad534dd4a2faab13d5dd4d3784bbc61a7a555194f53e4f5195993b425df3f06bcf542304c92858632509192c3a7881304c919284a854e59d535744badeaec2489a6e8cb3453b32408d74a94faea9532c70c34894f5754a286bb286c329c42686add754fc287d19291aa871ad699276a71c6a5a86c326f0953edae5)
(k 8 13 0x16755e1e67b94db1121d652de532649d922579616b2ef15f2be53bac58d59b3959b7b0dde31cdb2bc3258e71bbc61b3e9e176d7162296c3b79aa176a5b0c6b95709a9bbc4c99253d5957d6bae8c3b38ac8992bd4ac30934a9ae55c26a6c78fcf45f9b6758c713e58986cf898af44ceb2942b587599e853bacb3a87591aa63d3dde31c63a2d5b2b239e12ab46435d2252a121e6abaccf489a9e3256551daf558fcfc638aeb2462d65de1b659b5c89b1e365dcd71a73f226699c69faa6c72a629e61e14c392b5d54dc6e5156ad96f17663e3d534fd8631d7b4fed6156c9566baef8fcec6b8db31d9a51d5961c5295e72cec2ff0eb3a7ecd538a9aec67aa67298ee32a6cb46c63aa723848e74fcdb3bc811b677a7e9527e778bf31d3f36e3785063b8cb191b969f37)))
(br 158
(br 184
(br 172
(k 7 11 0x2ecc51679fabab1a1ec329e4fd86d91d65789d61b04187035be7eb19432a6b3aeae4528b3488af27ec3608bd9565dad691aef5d1573f5cc7c53d9e8fa1e8b856de46a9d689964796089d2bd136c8a727e9f31ebc861aa68b1769f4ec5c56c5de2e2e56d8b3567ea9acd7333)
(br 92
(k 7 13 0x2845b942c327e9193f8fa2c71cccae8a79f85db0c27d3a59a9c53c8e965e4a72ec9d4bc59b9c4e94f3f99bac9f88b5dca1db44fcaf14b5f5990e64cac46edb2faeb5c50d2b6b9d6b591f23e9fe2c6393e830e24e94248b15864ad3f99d8cb191b19ec738e9645c628a723cc522903b1b78c5d2d63c08d933c63b8eba1c75d978b31c6c78f8b394f032ce674f)
(k 8 13 0x5745accdb463a94b6b04558e3176952054a2fcc34e8d762c64489826291722d335285bcbcc531e599538fa5ea56b8277164193f50d5e4fd8ac316689ccec66a5915e4c09228995e9d10248b1459a2e9f98ea5a7b6489ac6a7853a9e5f59d5a2750a1b5423ac4cf32ad22a1b732a1217522b4cc982a1b6899ab43ad132c94f20a770230d1309f8bbac55b5c779568d9aa13a6aea482355b93888f2ad1b276323148879075e2d5f6393a592a64e9568d94b638c54ac9)))
(br 74
(br 172
(k 6 10 0x1d661cfc4fd87631aa4c8a56c9835d27eb1aaf370ab579465da2e58d6621ea5246c11c689a658e1e6ab9fc7c54ce3274d5619762ad374fcdb79867b6ec733)
(k 8 16 0x2b499122c1206a5aaead88cd5d5b52ed64ad17a3899f6519a9b64306d6a3c24b18a9abc552c6a56c9b1126139122a424e0ed4d5606ae425c1a5e2430db24c9890a1a9aeeafe461399163618b1758d91541946122463965b2a51b25294309c8860c64209632bd4a48b64519b254d8309c084898f21c28acd43090e32cb22d9043a45aa89c4d745184df82596a582132449432b182509131fc899508284e45b2049aea8455a445752289367135513a608d9225625089d18e9918675ac4a1348b74bd374cc59b644e96e559de6da242493a6d92f63966a18490345c892c4a12642cdb216e794c9946b912589424c9245893250e654b790c54dd1b10f35e569ba861213a62c25122c652b5d132c645e373b22f3748db361))
(br 64
(k 8 15 0x53db46b9d75d02ab0499136314996bb66da364c16646cd54ccd94428592a673a148d6c9631c64590a6ac4cebcc873b5ab2994d560d75726c46166458c6bb0eb1a7e3d372596ca3225ed7ccd754b910c12ccc5488aea951314ad76c8aba9fb914fad664a794e99d95552469591729f1614e652950619e73ace675d5c9130c720b5c4898242ae43d9ce35ebaa54c82dcdb2cb045694a388b720a64aa933b292baeae613811ae759955b6122af811726b9d71526e99a5c99aaebbc293f55c136b1976b35c9d7332666b9d6a70b309cc871b1c294b9a99aa71acc2cd722cd4b3318e4c94a19eb331d7323aed64367322e517b58a50ae31d0615c838bae6ba2e5371733b3ad59538558c7529652349f5bcacafcde1361)
(br 174
(br 44
(br 172
(k 5 10 0x26445a76b58915dae444b042ecb327ca3122a75c8a54c983231724c98333)
(k 8 13 0x143133ac6386551834a148d6c982b910a46992608b350c2440cc231db21072f84a94055bcb04d9b684b94653a148d305721724fcd3a98459948d639c6d9528891c653a644ca346b9ce71a84978c738e56a584e449591b54d668987f465c65b49142448f34da3ac5b58645c4cca84727edb092a697d3c2e5822e5a65ae133b4190312b45a135334ed532a5e78a227855e74b6f11684b8ebe304c344ceb47c60a065956b54daf2b18e6bcef17892da528a5bca32464a9abe732bf9127cb293f771164cd8dae0a342ae4b124445a94a1266262441251a0c50a48ae452b25d61c657ce7a7143652a689a7c52943792a6af8851b28d1c6a1b28852948d33f5b9184e649d8c9958da1a48d2c4911c6a5418818a563c8d3b16336732849932bc58852c4a50eac10e377a06a30fe40c7f295c68a8a553b1d322272b40e6781))
(br 24
(k 8 13 0xb90b1b1e85365723654bb90b942828d72854c8c11664593eb94692f4ad4b090f2192651ae754890a2c6b94683250ab910a46c244690a589924ca972399069649821d6751556230612192349e42bd2f48dde59a3477899818c92349959a157222c6bc0c8191b8bacc28e46ef52de4468b34294a2e46ba95322959221495a668d2942157252a6435ea66ab277211a42a446ba6475b27321828d14e99132a5848b932633811636b8e7598b346e760f2d566579918891a48d365795886cacd3b48d4b611663bcb38f8ef27cb3918b94c8448b346aac46ae444b55822cd3f1322cd73230ab59ccd4b59)
(br 34
(k 7 15 0x2aa348e38102155482348e2d91364792459c244d9465386b961aaadcf339c82388679c4d328daa28c9f13ea70b73988e29c424118628d3eb0ab271329e46a89f32a24998515b9e67393e26c3ca9c99a7c4220c4fbcc208a2b739eaa8d10a1e4d944b2443d032dce7639c6425923028510b0912572990109926d0c4d3d5e46499899d675b686ca35721b28d26702b1)
(k 8 14 0x5cb2434b0512182b91c653913091124994e694c99440c8b565096082ecc2608f309508c11e58158959665327507595e8b31cd22ec89648411a50932442482b94c90950a142cc7338c58932d3082af9424c992c70c3589924ca8cf21c4992c4c9162648670215e699461a5771f1c72b0895dcbe122c4eb1c667b1c6488b34912bb248492146ba3e4ceb218e71e2482bc9898c8cb27d23b09e44593e192410858e692064fa25b2a50d35996e2cc611c58e5650926491084dbd56566a68da2582156388d78cac2912649d9ae75a259219964db4739c62ace36656153c24b0a45420c9c48551a6f23af32b0db4ccac2912a6719924ce05626d))))
(br 204
(k 8 14 0x2126c892832123110424994639a4c69924c962790b9266b28d1926c9a9464a13486c9051928522193913221cede429894ba8612123096a44ce449994f190c9ab899c8a86da0aa4deda5be135318e4ddde6dd5ef21ae48d8653b2425d375096f48c242c6b348b66c21762ed1a4cd5ac12c291266b26d19561edeabac64ce262c4c92e5d6153c8eb454f2657d53b7e26125b5814648b96399c4cada2e26481a9f0ed71068b93f538c999bac55d2eb7899428268cf2b4e85b93eb93651a30ac9d4d5f56d57508972b673132852746ca370255c46ae4aba871309b2963109b78c31df09b1d4cb1d1c59d8e818eb779b757bc86194f234dc8193e2ed673306dcaa123c95ac11868fa2e4cd17e68a52b4a714a12911152477b45ab66da66b259)
(br 194
(br 44
(k 7 12 0x184d92de2eea7095945bd8d84d548489b99256dac56c26ae29e84cfc64a6f57b2b4b890eb608a12a90331c2e96246b6450932c15c90325c2670325e9ed920661529a559c59d4cdb84de4cda9ead8d946509a98aba9fb9b58a753d6ba388d29fa936509b28b1dad5751c8aaae69d4ef20d220a12992346ca46ab810292652260a12132c121291c689130509d288d264c11e636eaeb1a470359)
(k 8 14 0x910572ac49956692351248b0460522c923264af2b1192224c9c484bc26f2a108d609095e542589815644cc27a211181648910e244c25326511a588c95e509508639a5094c9246a4d222455132469244deaeb7a667926e99b6572172892b6120926cae444c242de99226136d1123676365c882e4d938ac43646132892991b258a3702234addbc426cb3f1d62e4b1324addea12d2d5f121333c85dccd1ab92b48498142479329722dcdb24a66b245))
(k 7 14 0x36454c93096c565091284b1aba961935752c92d8e242c4c94652223291425322440a499d4b92c90cf899aed913a46853964714cc26cb810db64962508892c4a12c6579d6898c9c0b529d1426a5814e8a108f441b66f0ed13579d66b924d2304b1284aa36ca5a5c64983811474f9de639b76f84de4448f25b5b248909e491729c46922d94270361)))))))
(br 170
(k 8 17 0x19227d1a3e8b2b915758c595ce1495071d74815ce446e58520572649b3815a4aea4e75d2c64a2e2d2c9ae969b5d1c163c4ac2b9ae8aeae5873f28e34cd70c761b8e7664571187599fc7c9da7e59462dc4c0ac260561366bab92ba54cc7276e2c913bc0adb699592f51d3f77d3cae9922bab95b5b25b471891bbf0ab9bc848eba40ae6c2b492338d1f1c7c1acd0c626d65aca76b9899d96119381a785cd85026252b37)
(k 8 12 0x60479185b298a3ca0450d3f5d4229e53b7111250ecb5d23e23f434feb61122a6bb46e14955744994ee5998a74cc72d956d2869fa675da3b045f94e34c814e8a7a3866e1479d74958f937719811256913b4df02b49642493a812558a9913238d1a2b4cdb89022c9ca5c472b04ea20429c9a3ab0472ab6ca0e5254eac1294ad44839d4ce30d26d382812669fdc454d6138f0a95629710da4a9cbb12644cdca4cee37513240d953a91))))))
(br 132
(br 162
(br 168
(k 7 14 0x4bca9ac66998e57a7f1f48c4fd3b8f96d5ed539189bdb4c4cf65f6f077e3d6754e3e47d0f97a5c0a29d6491247d2350aec54d6654d67639b6224a177891b1c91a5f6f25c3263e91aedca811ae48dca42889364a14b8639de72c7c3967ea9c8c6386cdb5cb2fb7877a44d90a25b502a15da54a7a86145b21773348eaa2b6db71)
(br 176
(k 8 15 0xa6b129521e57a2671d74ab98f55d9630ca5325b2366e232ccdaeed91065bcbf21f9d182ceb6c8365ae70bb5864d75c12249d36463aee5793e42ca72ee1e43caf2ba9f7b9dfa109fb66ba244a172e267655d736d47b93e9d192d909f9d8a135eae5dc9f6ce84b985bc2d776cdc68e05da056ea10815b986b91dec912e4fc5dc3c5dbbd0225cbb72e646c88124592147b7a96311ee6ca05720da912745daae6c9968160dc6cb2b1ee0c78599e42ccfceb2c31e166790b65b64e71752bd7627ab3539b33b8b8bdb2a57e9ae54fc5db1ca6ad69dace3651c67542b39662cf2ac4cec276cb3674257dae57370db448f733c6daed3a45d3f6c85d8d92750a81cc91712260942cccad3f4a871d0c364e3a18d9aa85dd95672bb88cb0a1d0a25792162fcaf465434ddee71b66bb23)
(br 184
(k 8 14 0x644bc8c112260e466767091b29b36d17e56ace394d93244eaa6662b477ccd82274d9123b28d54eaa4b29b2c9165b9ace912e6c1c88d09845ee7e6485fccd3f5c983652669fb66db1f15e918832bd236c81c79346e3e9d36667551a638d1b9fa661b7338993377d3c6caca366aab68c11b26486d9936548983910e34e9b35508bae4c1b29b36d998b2c4d9359d0f0ef60de4bcaca6cdb65e1555b522e391d0c47d5732c712453a48ca93246493a91216999765492255d1f32d3ac1b289d324574624aa44389224e92ac16c865b045da446193a64982d9aa8548ab30c3918572205836517260b66db2b)
(br 80
(k 8 14 0x6d27aa9574468ba2a4da4aec4978959e854ccd2f25f3d64e44574e5468e55289b2b4214a5ae9cb3d6489eaa49ba7b5d254a3a113a6c85d234999e836e7aa9257624f495a5e4c94a9725e9eaecb29b29fa7a97dbcbfa9e4ed23adaf211a52cadb20945125e8d84ac91928516ec79b68d2563ae5ea59ed746483e8ba46d94c24e91f4be7aa911a5293d4c93d274a295c891f2ba77cdcc595b72965275524a8d91de6ca5485aa73a47ccb594d9b6cac1322891b47d926dae92a5752b36d524bc991444e8dac972cf74389)
(br 96
(k 8 14 0x49c7c13722590933495948912bb0d2ac8891ce9d4c89926759c8a5c5d92e4f5a113d9d9b265a3629ba151ce728ea6ade3e97f06d211f23e91d5448c653a6c86daee7bc1aca0415ba1146f25e46136712225916842bdb639ddebb1b297cc8d91849e9126cd64366b2b4a04b7a9699e0a5455519468d2b33695644c8d3899e8469a559bc91f25e95cf49e9b265039d4a7abc9b28d1b29510b2eeca6ca44aca272256d9d5b53d1478f8d91125cf14bead7a932657695646a52a3bd1379d0d745da7acc8639df3711f739966daa65955377ccd2f0c9b29c56c4d33dbc90b1971f18b47f52da8b3d0b626c4d33dc4839d3b32e663bccb8fa7432e3f651de6da241a56599cf6b2a9)
(k 6 11 0x4e94499152aeb24aba3647ce736495a5f26594d94f6de1aa529646494ae5ae85d873650cfb2b733d548a54ae24326ba3549d4a93d5499d64e661cb653664759))))))
(br 158
(br 168
(k 8 14 0xd73dc1b78518f5daf86de149bd76b255cc28af39ebb0f42ea72529a30ea65ac678cfd7864a86da35c55b3d22295a753598910aeaae76576bf6f4dc5d848b155fc78bbb5993537796b4ecabd7cb5abe9ddbc58d57afcdc49b1e33ed664d4dca14a5bad6294b6dace240a6485a76c92ae53a858f1f1de4fca5b9450b6dc6559250bb778952ad6672c7ea7330d7a9899d4d3b6d9532a624d9250a5c9dd74bb63c6c2d64ed93535995d2ed377785dcdc75a1f6f31eb599353728975756f16b40b642b4e240b24c18975beae1ce81326da53a858f2f)
(br 176
(br 149
(br 178
(k 6 10 0x30269684b5b24448c509ac9488619566909ac950e64bda7eb798b35ca12cf922dcabd89afc08a113f59972c927eab2aeb7cca042dcab5c8ef648c92ac43cf685add42e5)
(k 8 13 0xc454d4760e042758d2452a369caa11562ad42294c10daa1ae85ad8691306a14a9a463966143475ad5f5b8a162c77a0d562762cd96c117663a85b6810a521445a9ad650c4dd3f4733e2ce6f5326f5f3036b368659fcab728bf93e77d4d6b0d9ccad35f40b244ecaf4aaba295b2196ab295122ac55d7465b069550848942955742852aae947a2176a13166d8cb41aac2ecb36998e65a943bcf611c5d2251a35c7f2cd3eb7408b5a8457d4399177b9b5a5dd5357f323bc9fc0a0442d422858a216a12e50a52d759395143186a1316ae1b75b3046198aef18250abcbba865fd69aba7e762350b3dda71775a6ae9fa38b49974baf861cecb4dced7a115fe48d9306d254c93adf5fcc8509833b2169ddac43d7f3bd926dad753ae8913642bc9f3a94a46893288d2a14a8d910a6ca444fe16a9a85cb89))
(k 8 17 0x2bc699b70f31c57b9c659b24491a568af3652227e63d9463d1d5f5088d224ad182449b2611c457f32d8a475a3644e90a52ae4891c4295b69114a648bb28a85ca05130a24c4875236b215573a74a2c11b64f95652a44288bb4fcdb22ec734a852a46d1350cbb9597393fc116e95226a18cf5984fb0459a86c92945d946a1bdb6ca18a10a12e6ca7393ed750ef6e51762aabb2cdb6ef1ce50cfc65ac62eccb41a8633c50b6d6767409130e74493e7bd1c73a8e85dac2dd86598efe38c339e862b795626df3baec9c5d996899a131cb38d865b5c8f18e65a8465d4d130a1d6902304a14a96b15f53aea4c7395ed389dad6a9d754b6593eb38bcdc2cd2254d422b4c11b6a1d68c91cfa15ac77cec34992c4d4eba083479ae55ca750b1c4e94a29d92144eb24d42db15739daeef0513ac93a9acaacacd0325))
(br 80
(br 188
(k 7 11 0xb39b55d1526d91f4bd27639a4169274ee2445cdb288db18e6d34ec45598652925157276d8b594b1f2bab3c9d8e24ebb7283db0717186529b6692888bb5cf70d78bcdc6dccc549caaec9d938115d2562e2a66d9cb573275dc491722e6d1998baa4e5063cbf275d64e445c8a98d94757c73d766e1935d12f1099367638c7495336d810a9475b25cba1)
(br 196
(br 208
(k 7 12 0x6152f1c69bd7cc295275abe3ae5e186c936e2f7713b5998671d9c718eb3dce3168f75cdac5fd17b58759cf579791326e71d5d4bafdb4abb0a43c63b5cc9132288c764876ba325521c74b55dcb652ae55d2a36d534d)
(k 8 13 0x4ed5333216d7495ab6aead64bc9ba972ba9db4cc8994a9534d2a6296d74ad99b294b49eaa2b46d2345d5494d2652bb116da986dd5ecaa6836eaeadd94abadf53137a9eb4da1931754c55cac95a4a2748593b6d5245d532a76d22f4d4a8a5aaf1f165abcac6b9b72772861b24db0db53d8bbdacf3b0eb649b64dedabdd4ce49afdc8b9d4d9424e3e57daebb812d6afb62236496a77b08db5ceb649b6c7dbca9a367198b3175318b1b38c92295736bae8db63cc90a22d18a4291a492e46498a29f6fe4b63850ba46992a927ec395f54d4fb7aaee5b28ae8242c9525d0aa2e944b7aa61d6bac910ab930a2c8ad7292a10ac9ae926db91))
(br 166
(k 5 8 0x11f167270d793dec6856b7386493f3375861c9daf170a795e9d29e4e5ee66db26e35e3f53)
(br 182
(k 7 12 0x859cf172d664f1e1936b9d72b4dd33648f74cdb61ae8fa6f574cceb2d6c79b6174ad64e17735326e95895a2f576bcebdc8bfc2c9f39f434710b45cd751e5635e3e1b71b5bc64b1e4e16455cb3990812e4422c992a92e893b9463862812aec99577286d60e64ea2048fb94abb27992a50b65)
(k 8 15 0x2ef1754c36d17abd1c59d639d933a9957a3ee4cb93763857e9c9bb168de4d252cebbd5e765ecf73734f69d575fe8e47cabaff2b3731ba98cb3dc728d795aaf1f2a65c98eafb5d7435d4b51e5631ece1a4c93ac6be4ea636cbfacf2b408c91646098614e811a58e648639a4c9129b4e889212502124252c97434992274b2c5c28616a6a3e9d2510fadaa79313e8b8813258e43d6f6dd5f3212763976559a42e93ac919218e81664ba468d413e6d174d21a55664b144ad9285548596a493b2434b14d4a345d8b2d49928505a32451214a9b073218e6d409d6ba21f2b47cc18b9196b72eec659c9dcb65)))))
(br 72
(k 7 12 0xd9655b92d66d8a9aa4e564d944c96f54d936d153134d9bd872b258fb7871c7d574ec71b66d62ae8fa1464b66da2d6590b38519e64aa45bf922a76fd2b62e5b28e362d5d6c6ab8915d2a63e92892aaf1624e8f8ef92a3c2a67692aac4a9ca9db792512a54c7dc75929ad89651336dc88ccd9555322d0d746d96495c495d36c23c9db7b0c1b6ba40aaeb2c1)
(br 96
(br 208
(k 7 11 0xad51cdb1b669cac51e4eaea32bc895d5c95c9d63322bcd774e4ad670648a752c8af35dc5b1c15673e056940881236bab911751d5bc08992348993917a598122f69409174ad521d4812248d0ca46aa6bb1b2564cd4b8b92b4cdde2e45ce25595e6bb37)
(br 216
(k 7 9 0x1a4892b444a3299132ac9599398926444d66df99169604d2c4933ad1d12888d666b21b67318e8da6f2752d329508db285d234558c422471b7d96b20ca41465322aadb39c329566dde4bc89d2b6b27134aa41bd565954d149652a5ad5c96b57c5c8ca57f33650dbccd345ceb6d21de6d99544d1f49f8254a26b281)
(br 224
(k 8 14 0x19128ea99535aebb810da2b70a36c2d275521b4ad06da9a7593790d905b2cd0b18a649da5eb5b24695859d9a5b5a5e69b489d18e779a6f3c5095d4d473168daa75dc086ca742355228ea94e9a6f209d4c9031b081ae899204c9aba976fb4eb42a44eb26f223f5756d6b2663248193b6c23e664ee4e9b98eef13246d3364d4f022548f8cb93a5e81b4d34137321a5994e95a4ed532d6a9aaa08a32990d2ad234da6646dad665236ba26e751b28d2aa994a895a6f534ed6b0cb4d2aaa68e736cb2196f26954e2492925cc93b494abc593b47d252aa30e1f33b793f21f2521f33a998b1b4990daa927e9d176aaa8eab2dca3b9e6f59)
(br 192
(k 8 16 0x324691373a8d39914e6b656628ba32559534ca0ef5713a3ab9c5bd6d4b8e693cca643a8d2ad0d21854b1de73648b2ab2a3c9c648d273cc8b2841b4b25891a75a4ac3f92b4994e596a519159c8b539929ea9947d4a33ad4c8938e799469534acac9d469569b48f9ae63a566d93a1c5a93695a2acc96a559534ca6a5952a8a9d94a6ea4abadb19065b2a9ab9cc9530ef55946569c436e963ae8ea6ea4b9d6a04a6851c485d946db2dd026a591465324dd99aca54164ca29c55a36a9e45a9464da2a69bc5c9326f593a8ac9942c8e275409591448d92ba9a6e992052a364950f74cab231172316cceb7528146d7451d533494754eaaae8cc9b4652742e4ca810ca3150e4d95e990abbc8e269b289d0da9915acc93a389a481d69654ec46ae49dad65becba9c4899bbc63d7499c5c8fa6753266dbac89d234ccb52652569aa9)
(k 7 13 0x19495aa69d2b2892b423639a4eb7d944d4c854eca9d2b6b3990d6b24ad234ccb16996392b13adb8d9530c9b2ab3992d3adc984bed2c90c9556d299224ad035eaea7a64a1b26d3ad1652b5922af6557d32496b399b79b42d299564626ca54124326b399368af124ace64ea1b3892c759328ac8c4d94a855d6512265892c65dd651b5d15331cabac8a99b49d265795649fade6a6bad2e26caa9)))))
(k 8 15 0xc729cb322e95adc534b2a509d28cd35b841274559cead23e38a32a563a645b956165195388c91f20aacbb26651a9d3a54c75cad5ac918599aae93aba1cf552cd5dca865ace9a5355dd696718e45f162eece8f1c71f18d5dac656ace320d647cfe3dcef49b24194851b5925690f2b566cf09333cda5681b9b46a3294ac7388cb31caecec8dc5cadadaaedad4d0c7b2a164f9ce9b0ae8593e73a1c4ad66b394d47bac534caa5d4aa4309b22a96763a5631c69914d92a655cc828dae719d6b739cab729521163d14e519842a9b247d52cf166574a98faac3beca4ecebaeb9cca4acd935c4ada62570b15daeb71aee712b7bb24ae952a99decf428ef59d2b5acaacec8dadb53568d734c2ada66395495b647786563aa51a47c72da4b5a76a9d754ab9))))))
(br 146
(br 84
(k 8 14 0x2f227f89509239112e36cef4be9e36e8628697bbc8dcae8e1849d31462ec58d2049115e8fb067f711de2c75756e7659cef18ab3cae8e1832ba5e041de95d1c77d0c194616a475ae6ca14ab9244c162cfee215671d0c6298233d2250cfd3bc8831657474dcb298b3bc0d7427e48e272236c34aac6d8ab34932c10854ea07020c5276574750c1b582e4b62204714e8c12458b3fb8d5427489409651b69d1b6c51de89608c52252359)
(br 64
(k 8 15 0x3be8f6503897385d8aaa686bb6909d2adb6705de63d642653a6c855cacdb3bc4ee66aa0b90e3a5e15995b9572b3beca51c3daae53cecdb0ab13ea56ccaebb811de95923cc835d6e55cacefb2895b641546d639376597675aea849fa86d089dac838a76aa4fd1913a910b238b046389fb1cc2b9b2dc4b2aa6af8ef10a35d2635db235c75b1cef50cae8e1ee9f2a63668eac88236abec715ba9accef9b89f2ae53b1c73acc7bb6c7bbbe761c667e3467a242a8d2428f750a745993ed91ee6786bf63855c71a3bc649668336f33659fd8419e65cdd2f1cf3319e66cfd6656465d4d674bd3f2a697a7f572ce97a7ea7639531af432ae53cfdb623e9d18e9919291176891765b9562ef06ab8f653a85df51)
(br 184
(k 7 11 0x6d98e28d4447d4a47d5a7108b27eb313a9fb289facc9fae83deca30cfec2b903aa4d5e185461d53e0824d1d4391848a0e475184da246a3af3555655a1de410e6511a477984c09764b8c0ccc6dd0eaaac9645bd81398c26d4eb045d84e965de2a7332a695d0c978c9b2cfd6618ae32e44e9b46794a739653e91)
(br 174
(k 8 16 0x2acb9a38ef9be0462b32ceb421948230365314b28c973690bfd4e86a3a6f592b236cb7a6eefd0a244492613e36aadee2ce160e46926f595da3422cef449925c869324e20ab39f5a6923583611265843be84420851a604559876134847b0c8da6e47adca26849db426ce053226f81077b14a3611884ff13910c32965677e04b2a11614ad3e645a1585de585590a24cab260964629426d59a44264a129d8e3adde36c55aa6efa18c797864e34637a23ad93651922ccef4893716543890e250ee67f51)
(k 8 14 0x50e042341ecee4d945422cd223bcb327ec736c9faa7d11253351075509222ea77acf474ed37d0b123047ba84d3610a2308d2369812c8b7aa769605325e591685126049f92bc0965421531672389488d92249112251122690e20d29d6085144916c2143b2abeef266325892666e15ac97798f53286db0d74c8568b2a1c48ad1b65964cfea22a6a1863d4cef9bd4426f1f4cddeb39434dd33a9b0454d6691ace144c8db449474fc44872289335513734d84a1a6ea3d64da54d81099c0d541dd3a56913592c83bf23590c8aceb24fd47b09b52260451265893025918134932c4981624ea488b3650699f851a3d854399)))))
(br 168
(k 8 12 0x9f2c9caa5234738f29d0510e53a711ca9f93f6393a81042964abb94610b2729c54a3bc611de814e8638779b75a7118e8156b24254a24093b6d89d2b5de6e4aea145da7432d02ad72a244dc9d7786d57495638c7325ca1df1f38c6b495da8caf71ca9d388c935c66a7c1264eb24dbad28e315924fd744193e9513ae52883bd3a539eec90c2ae91f3992ec740a64628eb618bf23ec3325ca25e39e677135c73d8c6b95a64cfc8fb95664ec8fb72164815750aa51024cab4b7976c2aca9d778579cf334edb691)
(k 8 14 0x48cc958439499e15654e8649338fa469db884e95a89b0a0435d7d449334e89b9b677a7e890da4ccb29d112b29334ea070a2ed6d4a8bb2348f976a3845234622373a51eca89314a9933be8efb2a75520f7a9a6f430e7e0d1ebac10e36293bb293a0db8539495b095d2558223ec514bc2a76e291123b293a549926c84d184a91524293ac93650222eb348923a185c90248a744091f48e3448dc6d99f86ccfca1a8f272ba4acdc38cd9408d94aceec250c65cdc32d3badaec50dae276ef59f42257631f1ee73b644a88fa7769567823646ca555db0d1d834d)))))
(br 168
(br 108
(br 154
(br 146
(k 7 12 0x25c5797e5bacc5295551f5e69b1c294915998e1ef8324471a075766871e156f2fc63c3d2f61d8c5d9ee3de36658c354d8e4f9855849b2fe065ec7332d03156529a6c78992f30c55d9a5db1d0321681a7ec6d71ae11e2953b6114a2c59a57cdce35983cdae57cdce34f981294abb358f4f11e4ddae5e44dd53489c5666a57913aab9c58e30c9bb5d3f59)
(k 8 15 0xad9ae9dab235d5938cbfca85fa7ccbc3b0c5658666ccc335c64ed8f4f14258869d3d5e2de5fd14539a74f565861938129f4529453d65ae51d9929d9b7917ea7a762ed5e2edae53d3b2bc53882d7c0855b5d2216b4ceae48d8c63d3d3b66d544aa06144819ec35d42608a24fd78c9dcd5bcc94753f062955969891b0c59cccb798f4fc28a7c8ec253d3322c9994f4cc838118ecd19e6ba46ab132ae2be9e2be7631e2647d136b93b1874f23ed711f61a66a7c4c23f3b61a9e89881265ae41c09572c48fb5c91d3c6bcd329e3f3b0a161a664cc4d4a4ed4f0c38d8ab8fb5c4b9af134885598ea9b5c55ce2c31872309930e3e99c4eb33d35e48a465542854a66de5320e34593323a791f46c79c8d4f37))
(br 162
(k 7 13 0x11334d8123e69dbc8ca3e9711f2bc9b44e6661aec99a3e1771397d9c8f8732ee47711338c94d51e3e919232d6999673239d6b53d022656b53c899373325e9d89799b0d2a0c38fccd232be91cf6e3031938fa3248d1911f70571c9acd0a1871f46523b794f5ac8fb0e065ac815c59b3f2d64fd3b46d2f20f23618e74f48196672c7d0799d4c2771f48c9ea0f2f6192fb5891b9491dc69ec7)
(br 158
(k 8 14 0x39d5916d58cbcd663e9ba5e8db5c1871f4bd376bc4c61a673b1ae12f5292fb6a9ed723f1322691d65673f156678ab9cf6325eb7d3c9f923b791f4cd23a9d65862b2566a71f2beaccddae236e735e770313bb692257d532a73b5293b44e661235f4ee322bcd730c64ad6911868ca1e89a965e186911869da949d9875991b94c296b6087214ea11c6e240838dc48113241c08b75acc9b6897d3c8dcec9199313072a073b44cce81528d7206c10c9619c464c94324e21cd0360c8eb2c7)
(k 8 12 0x1ae53a9f3716d66a9f331af3b2764dd3b0e366a7733a9acc33e664bd8614f376b937a78a5325032678554e76e518697a6e4cd5d8984cd3ecd35eda5ac6ba9c72b0e7648e9f3f103a78a7a96c329e5e30d4f9f89529c81d3e76c72b257c616fe51d65ae3343366e71d656ba18e39994f978acb5d2f1af374cc6ba1e73a5e5666e99acea646c9f2beb2c0c64893294b748d671305bb0e9652d1b668b391ad74f9f86bd1d4f2b254d63565aea7cdc6bcd355e26a7cfd8f25))))
(br 88
(k 8 13 0x48cab44d4f514579336693361c7c28b33a393da7b3c19b5d53e6e3354553d3b99a4ae72669ba762c6a2b8c9d26e73937ab9aef2355254bc57cdcb5a9f3b26e4986accc4acdd5e4deaf793e8a2ccd3739c58c9d356669babece2bc93266c30b1d4e669bb3499c4c4ad142555399ced1e58c4f533b1b0d4515eb59873b8fbbc8f9334edce47ce74ec6553d9dee4a2a7765778e70cd8f9ce65a77b9226a2d96a6b311e5c55a30ca2b3d92a38c90af64a8e7d28e7395f6715eaba768f2771f778ad2068fa76c95993344d4553ceb059b3666a7ced3f3f)
(br 76
(k 8 15 0x6d98f6d18231d0318b037d23ed726697881d1efac913a289f460a8e6b90364a4428892b5c821c5810c41843164df59a1446b840e677d64877b249f35c62c0b346b85fc0cdb2ce6692a44da1ce294a749b6cb19b69facc668d751d4ac70612454e2456639c1872b8152c0cb3851b664966628ab2ccb71aec7208b32dcc73e881966c531d4a81302b68ca46981628c93e83ae06a724c8a94e11b53b5e3ec91032c8d33ac62c5488738a334cc7819645b96635d8e8152873a3f0311f38b1c73a3eef0e71235327e6e40e6691a5f7d66d74528afa387d4f8a556a5460497608c230cb710ac718ec08c24e9c44ed37c090a512054a2bd1f28aa730230cc742a9463a748219231d3a710f747cc72159230d3a513e891a5e38e3ec313a539ee8fb244ba3e0722c9b45d1d54e49b0522e5)
(br 100
(br 72
(k 7 11 0x237331af1f1df2f1de81c9430e9e206a36b90324dd647d9b5d1b6818c211e9f53cde274ab0ebaea9e9f10a62accfa06e3595c275de7b11faea7d163348fb5d2f1ae9f539b46d8a7778a71f5668124613a5399f035754b99a76595574ee5e30e3ee5)
(k 8 14 0xb27295d39702116bb18ee542a943ac39a36cdae842a2dca89085b886f22cdaad0bf47ccf8185dd4d3d33dde4bd4f4958e1f5ca9d12f51c896689d3e866ab49d1863d9633afaac090aa5b889d2970a29485ae93b6047521452a243ad3b53d4a4cd1fa2a75ca610da0cdd69b432db6778cd81d74a2b94496b22075d66934a2d951226692d65454eb0412f66dc55a4cc4f9bcc31267b96499986e5528459b4ac903b6881abd9a52d744594ae5449c43794e3acd7928d73ac759af53112a9a5f6d1684edaea749485055a9dae89274aa29c4eb968a3ac9b1565ba5c8b1561ae9347d6e53a74fa81))
(k 8 14 0x2449d15a4893a274df33072ced454cf022695db2b0c49a2a165764ea2d2533208a8d2770a28b814a88d225cba119a4886dcc947154914a8952448dae94518653a45ca0aa9508910b9743b9112368b223436a47024cc9bc96ca654bfa8e4df0b814a86d16e558eb1348ab2a249bb02952869fa661af374cdb9604da4aa36ba48c9ba8aa9903254912377252c892b48db2ccdcb591d63955ddcb021bc48dd66ba9c899af2532a92925c29133aeba29dca2dac9334947293627c93355aea72a9331764d9aea7a286f156a71ce8b4952281)))))
(br 172
(br 108
(br 72
(br 154
(k 7 13 0x1e673cdcab5149d1e6559ce892aa55525e0ae44972abab0a67762d09c489a4ac28c39eaaa62d37113a9a6f8523ea78d79ba279d13b551e73d3885f89fa797432a044dd1346902a7e758555440d9e2ada62adae79cf5738128a5bd453894f5551313e6656f61cf5737129e39e2e14f27454cab4b179e92322d4f30abac5e2632ac2aab2721e62c8381d8cb39036bd5e4b61)
(k 8 16 0x2cfa117238e0408b819675d20438d4a951e6739c6a98f8e5266b2afeb3ab717838409531f49c71cce2791072cde2f6113330e3e8996b30e4f551c6a991f8194344d0755561a2c54558b5a2c9929c45b0c8fa273349c30d4e5fc8e0640d5227c8fb0c4f93361cfc2d68b30e3e99d4d660de4593261c8c4c987277292329b3347c2face30d16838b387b3c61966559764ee3e9bb5c629664ee3e99b4cf78bcf42ad5d368c126e9ee64209735d4085cac28130aae9821b53b4f6c353598b0e142655618d742af2266585b0841aad72818b87bc5c8be455325))
(br 96
(br 146
(k 7 12 0x59d53082d4992348694c8f244899224db851722e567638ab39c9ee660635cab39ea68118e81b221d469bc9022057240d135d0d72e43ad850245c3aa7d124c8b727c53d867529e5596e30dcf55362b0b253b35)
(k 8 14 0x1534fc20446d757240cb7ced8e44c81a9cc3b096f55d030b92bcc355cfc9db1c579865ca1eb3a77538f84594f1f45e6e1372744caf08daeae483b0e4613f45ee2ae889205cab913a8995e395736f165d8b03371725791761d4e673d181a9857a246195e6b9c43293a53ee2b9ce8b953d431ae5cd4ef231cbcd4cb9aa89d186ab2f238b1c35e3e91d4c29cc3919958bd844093ab08a1c7d23b8ae67a2349510393a745bc5c619e65b9568b4cc54c9dbc912998995d48d4f2ba44865bca6439e3e40cf791a9c2bdcf179bcd49393549d338995d132e52bab889972c8c44dcb339e93317e2fd73326f3350ee3cc79205663258e1af174fcc746d742873d555724d479276f3718f82358f5d14eb08a7bccd4b0cfc739af179b869c4d0b41cf323e93b9d2b45))
(br 56
(k 7 10 0x9ba2e63c944df3aaad142a50e575733d12a24ad73355626ccd54973350c3554a1c8c89913c8aab33a2845a2eb917264b0c5c8c961c8c314c961881c7d1345d73339e86b8c96196f2bb79555731f156548c35c993132266191f45d733d9adc45c68a5c67a49d573149d040ae6769b993859292745c6064f2555ccd3246793e2358660d15d4ae2aaae66b61)
(k 8 13 0x21e4e54e265293754daf3d1e672933ceaab454546b8d74c92a4954b3511740e768a89b35cc69caa52ee35eca73aa6419e90719272cf499c4e8b912063dd631e89dc0eaa8a8e50e59be7555a29172cd851eea92067bac654da63d26e93e355524e91b967a0ab251533d0ab9d39466d566ab9123a29235545ad168b94e45d139997754e473d27a8994f2bacacf5558fcd5737116b19689a469bc5e7a03ea9472ae66f17a2889d3c5c8b99ba27179a95326e9ec0c7bc5ca38a56a4c99ee642e4c98baa7852c6294b9938d7abcd64b61))))
(br 72
(br 184
(k 6 11 0x81cf54319a54d8a9e881394a1ae633d5f3d102c5126739ca46a75721725593aaf5cca9adf5764ccc35cc36489f952c5116b39c6409533d27a469929d5cc7c5c9926293b25)
(br 176
(k 4 7 0x324b5a2e3164a45d25c2a049528e38e6ee5)
(br 96
(k 7 14 0x13723c5395e8f926ab22a3ba061be3e54c61a3cab3a915289948fa8ecd1654f576498ab8aa346066e64581a9832946ba59176538c9156931cea7b2899a8e8fb2512628f3324db26692d4cab5f4aeb4abee4454cb22759381c29b45ad1739d3211b3d454268dac5ca8e79289347ce7734c0e5525c2853c0c9347ca3a3ec68a762a2ae7aea046d88173945275869512725d5e73933498b391e59ccd4ee5)
(k 8 16 0x1e7a513bbd18a19a329449ea2a8d1ce815c8abccca998654cea42cf43ad3e61c54a1a7aa290a3ad944f5564793d4568a6d205935d0b24095dbe89e91231192b293362d74b1e96a7852544f4e36198d2253d12728a7572286a2d9499a4e9d2bb3d64b942e81f5255f976ca33cc911fa9aefb91928511747ebb659e85d3248d2d6a7e54469f464d762a2a671cf53b2fb9d34ac6d958aa90c5336ba0dabf30ca53349b902c5c29ca2068bd951511b3d18a45f0a40d17aea049eb95725d48bbdc8ba74a3875b2a2a28ceb745c126e752167a1d51526ec530eb1cf4da40d749b99a13b374098b18a4ecdcdb8528e2ce7ae56486da2f3724f470db4595f3b11e23eab36d7e1bc8b29d9e59d8b2cd1f648db62cf55381))))
(br 96
(br 114
(k 7 12 0x91c5c73927579269911ea19439195d52e6e1cf3754c8bd1d5b45986bb0af5be7aa38e756c79a073d51e6ea713e47aae659575c936132732a55e45c6f44c55a8a4788fa9abcb926c46b0d7630c392a76d1ec5cd5d26127452ac35937a191e59ae49b2bca2b0d4f33)
(br 174
(k 8 13 0x3dcb2a7a9fb15152a6a2a8640e7f1f17263aa6a28c99f8f3a1c8c63aa6a1c9459b1a30c34f3a9f2a6bbb194554d923bde73326e40cef5fd7627b2747d376b8be9d46d194a91d66ba043bd03cdafe89649434dd3d1b677ccde640c9b11e63a8aaf44c29e6ed71124693762ae68fc10451d4791b532264c91926d11512468c958cf31cef726f1f1ce7b9378fe345592a289322ed1b3d12a46c546223e7b8f23aa648d0d78fa2451512468cdaee892371a31112a9ce8a297254aecc93cc4988d659cef72a67396b4c9524ac7ca2c5773b114fa98639235ce2d539e9332fb27a39794cc204b264cf68a3dd1f23e39dee172812a58a6523e498757b8812558a7b18f570812560663a9e6f81)
(br 74
(k 6 11 0x1175dbac40de64cf0ac3065354322aabc77a0630c4cd8659265e6bf8afa38bb274c554851ea7332ae55d8a27d3b37c2e043acc3998a3a3e9d28e8fa2515a291f704abb9)
(k 8 15 0x1cf033bc819cf3f1926b86b9736554e8f170f3759473cd363cd733306b993655348a2253d23e9fb172a4cdac2c8f2324aa27aef0c97325137998c8b1ab490752648b91042da06738d73ccc920995322cab93c9374fd3313e064ca5958a2131ab2b3a188f46bb25124cc4dc99d4d76448849bea51a174653341cc659b91e6ab228902518825b2903448209145132953c89534df029d2c8ab0622087a4526653b54c91929d2642acd544871107528d3691f29c32e4e8fdac2edd624ccb4d93f5cccc9e8ef448554ec9503851375da3e1e76b4c9574fc79a2c7999a99a78f713e36e8ec547c2df27b2947a9aee2e45c73c0d3f53836cf49d22e6d8ef4189d64d8c24dce6dab4539173bd72898892068b91637a355e4daecc68dba28c5c0d1c26caf779b6f3998ad324408db2dd1abb172c0d1e4aa9))))
(k 8 14 0x3353f13e56cf48fa4692a740f22b553334fc4f9e75d9e8a5a7c8d09f2fe663ea4aa94eae41968f9ab3d54b02c92e264d84999ca569631eeb18f4b1e34a9ab447b967a0cf6328e79a2cf71d689e358a2cc6badc1158d5498d4eb15321ad1f1f4275d73d22675b14b38eb99a2eb5f04759af8509bd9d3a9eb9429f3d315d66bd759215a328f485163ae9cb8d0aa22cf758cad548553a2e48f58d326ba59cd772cf43295a7055d2a90b1508a2eb1a31d692ab15722ecc548d2509d316671318a91a4a898a9bad3dc0b24152c0ad31f9e848d4720e7ea909a7962ae6e2454c51174958a7916b39585c0b26c281))))
(br 166
(br 96
(k 8 14 0x1e48932239d4e2bd126a4d48c51b5d11ab088b1d6a7cc9a95ad5de0a045e4c255ccb2bd1f51c6247d47dc8c36ca545796547d76a3aa43649351e2e619a114499b5847cca991126c89918a36ba126b5f04d2eb479d742acd58b89323517990efb5a9e8b91f646bb6926e9d8d91ed85020f340e444f56540da552b91eeb496b30f32b082aa56f2362d0af31f51f7251429ed661e66ca13661a55b36d0a2d7439c939fbdd5b0393251230d1b9928e2b67bf066e97de42356361188469335d196592a42c8a2e46ba40d531f51f72cd05132782145799cf1fc88a3ac6c20a22e933c12c9cd5ad5d132aee44ae85361408db1b71722c73a9c8fb0d2a91)
(br 72
(k 8 15 0x38ca2c7c3eaa440d4a1ee8fdaf32950b1364e3958cf35d0739ce39f849992b3978d9a2823eba510c25ac6f24cfa38d1baeac4bab4aaea64b2615c1184a78b12e4ab8b9451b71b38d4e7d382d6a6467ab6719272ca4fa5ed78fd75024ed2b12b45d74678c93cd2b458c93ed3c5c956a2c5c64a9c62a655220456ce3ae8aec7d3ddc90345d5d18ac428aa52b9116f51ccf3dc40d52bf9f94fa18ae8c5aba97179791739c7ba8ed709d589648125453db2294955898aa9958e716495102548955790323659255874f13a6296d648b22e4c940b5e3f7114b95846b6440d9e739478bac6ba5745898b4f1b681a9c1ec8f58c5d0230c61a7452b142fab1c0d17338f640d1747ac52b61)
(br 176
(k 8 13 0xa39e489247711cf5d2e2ae9c453a2e216ca9da041171740cc7ae92bb8895a952a08daeae4b8b34e222f274ed4f043455b44ad3f5392b49ebaa78f78ba9502d90e24ed6d2bb4540b249fa961872b6687db689fcaee210646b6491a6e51e56cd0d91ed146c9724acef5c4c96e4d9668744198a46840cefa3c9d372b6a3cad9a34cc30868a31ae8693646191e59db41c5b236443454a8d94ec45d969da94c59676d16e5d9a66584264d1502b1)
(br 184
(k 8 12 0x186a7d5d4b1cea5aa6b345d4318d47e973d22e29e9f3254791a3f3f2ba81a963155b759478995b51d9a28ea9afab946d033369f2b27a75a2666834a956d3356253cd75b495a46cd6c93f55c3e92347d176b2ae35e971710a48e96c3191c6891d3db248ecb5d5c8312da3e99aa912b2159ad9649c4648c9759ae3e96555c55ebab5c4c8bb5cb293f46e3e46db2abd3d722d7131b2d7152256d76cd3d4a22eb5e66da81)
(br 200
(k 7 12 0xa2a042668b5d2f2e31024a9458b9def74f4514cd8fb1a9ee64578c55293b669c64fdee9eaa4514b25a4a2986ba185024d2762d230a04184fa46d75721ef2b27c2bd4e61bccc9a28699867d1d45798695b688d164a28e33dc619fd743eaa59a310615c828c8d30d7430a04648cf4693aa9a28a918475b6d948b93d4ee062e4cd4bd3b22e5498b2bcc9aed165613f631837196b53def2b3267ed9)
(k 8 14 0x30d7927eb1e643caf2ccad2335b22e46123e7b9a5b9199b1b648a51424e759f48dd492b58cc966a8b9916b5f4f7d49e65dda4635d206779175d89d1f5921f497a76a50f43e8c495b66d22949d234366ba539f732a912b2a9454e87d11435635521f56d1e745188a2e67721276d295b2950792258dcc9234ec46bbd2b2643bd2b3ea9c1769ba8745bc8d9b4c5d522d6819dea724eb1a8a2a599b4c5d021876d15e759874528bb90c3958c38bb652ba1))))))
(br 162
(br 88
(br 84
(k 8 15 0x4ac95d749925640865a74af5292649d93332a65e6ee2574f1df5dbec8ca78af99aa639e5613b3377d941cf338193377a7f5f1636684ebbd926594f3b1764fd92b1a57170efb28cd47f724cd3a469b94a8959df656e4e2b528d27495e0b042575399845ea69dee63e22f53716da193532474fbe953247b95f6ba3ccbb3253d49c29e072338b17bc92bb481e92264cccaec8c5397514a48df59599d7c9ec5f33b10af2bea3e66664c8c9539331cea7958b2abe51ef2ccccc95992a7778b1aae1f4a56456910e9c4193e5d8eb649bc3eb8a1ea262fa1)
(br 74
(k 7 13 0x6248bde49da3f691764eb325e582488bb275992468ba76c12ba91dc93b22cd327495b0c911224f9e695abc6240d3f2c7174adb39105118522ae953bc96b24cb72d395256b592640ebe9ddf4624acb1a566f35256a4ca53493331eb59272b257174ef73b1095abc95b0c625b495df77245d2b6ce84dc8a39eeaf1893f2cf176c9b90c4b3a86d91093b0c46956845d1e59e249de552361)
(br 174
(k 8 14 0x1668d27e779666d25632d03cd8d9c48ef256cd0c26c902a5be8e740cef2465bc5c5b89136477986463bd927d0c1d49228db2895a6640a958f2c695c8c6688152df42f8f73cd16be86d66b26a62ce73c0c73aa69facc64ac7173bebf910e23c9691e4fa6a51a1c427e9f40cefa98efafa2e4d122649a4648913064658e2fb9368c8a44a9a2eb1a7c8b953c8ad32b2d64996e3691af304136b2463b10cb5996f60d79dc96b5de2e49c47af2b3ee68f61)
(k 7 12 0x66a448911a68cd33e81f5df6524e7594b531df5f9995f5387d24448a3cd58be442fcd31ad672cd43959531ceef15395a7e9f2ce6627cb3538af2ce5baec579cca396e97156cd8b9b4a99033bebe1de7db2b0e5b4b1d962e1b2c916781a563dd0903206c3a9c9ba5717b0860d957517da9aca5954e33695d962f912d61aac89832b8bda451c81dad4e1ef2b2cf478bd878281))))
(br 176
(k 8 13 0x1652ece314e45f73471135d1ee72a2a4ed125ad1722eb5e64e5b2a044694a174d0b12a5728bb4a866d749538862472e51665d93a954895d09f5b8f4b5a9e27e2eaea44739564f92b5bb949593f91a764ecf713e73d1f7213e73c5d6bd0a941f56e48a7502d927625472409177b95f4ed7629e8e45d153dc8bd1d5a2345109d8b9168148b044896b13aa74085acc3b2edd7f51c53eca4fcdc2eeca62d67a3caca3cfca3cedca51ca3b64a3de6bac9)
(br 72
(br 96
(k 6 11 0xf3649946ca34604ba468ad1b28db29816267a44b94274e5574a24c964192bb9e9124e9b42ec97b29654f6ba1cb9513a991ce3691b5dc888f8ee49cf43291ad92bb150aa9dc0a04274a239d0295)
(k 8 14 0xe519b5d165456baa909d4a8e461a2e108a5ae92b8908b236a95d8c7afae735cd30be45b3d7281165368f32253d274a993e9989f5398765728f34553d29e53d955227c3cdb353186beb135f23e6792b6b8a9395df65aeb24538938f9c67b84994e71d7461b94a99e8c3324814ea64729024c8c91925daa4c21eec90b35296410abf34992a90cf9b90e45d2b5d8d76486b8a71729c2f9f48b59a042a4d240a55b230c35d02b32646555d408ab30dcab919e23e692657e2bd76a923659cdb3dcd7cb9172f91f35d26c99e84c83115e6b9b5935d2562a0fb6b53d17744619a461a645f986c90d21947d1b593991928117e40a553b81))
(br 96
(br 74
(k 6 9 0x1791978136443c4c7b8cb4ee66302dcccca75dbac2ce76659266ca6c1c88b8e51a6a839454a20e48945532af1b1dcb4223f896841211a6aaec6aa9c42302bb24c9d28932c3)
(br 84
(k 6 10 0xbb0f236a9c2ec93276668b915277a25112614e6114f3d368eb4eb2429c53cf4bb7590e32c934d8539748d5ca041954e4e89d2099a99)
(k 8 14 0x5d5a5727922e3f88b4ccc35d8510e52613e510e5b28d3121c8ab08a29cae4f9b42b8f64f99592890af55dee449264f4612241c88730a7a44ae4739054e0e730a9c893288914e61368af47d1a990514e8c9448c91175ddac39977330892b592a736819592890a28d72e646c8d9ba95fb68190bab9b2ad209b652d6a7b64d4b433dc085dbac9b2e45948a25f423649dc0c5d6b1ca117221af17c0a9f324ed2351c3acb9b28b2cacdb3bf033313a2ec970d70c8e52b57391b28872cc99666ea1948d3653d165d4a77021cf271731fb4c5ccc8ef4fed36be0a046a5690eb2e6cb9123e325b22e5cf8115fc8b02b29b5021ce5791f39caf53994b2af23099a6d4c8cb132af2ca6d334408654cf0448d1564ec512115367523686ccad3f72e246c473b91a94f5797ba2a44a645a59110965136d9d4a051b5d)))
(k 8 16 0x5b21c4fcdcc722e4de56b717520e2e99aac79a56b306bc5d2b5b8f34ad669d0691f6ca16c47997372cc8726d136c88b16ee59e8759042918e7d394ad4eaa46a92bb48e5188b73550a2cc191748d0a93967635c4face579525639ea627c59a9c59cccba33a3d3291a4514ea793b256b71e99b28ee71cf65d49f42cae53de6e34e662ce575d6c9171ef5d2a473aeea9b942ddce3d1ce6a97772e846787a568ad54aba72d94c233c59f32d509f95adc99aba212b62a35ca74cda92b4a92ce5b8d71089f35cb5ee7535d0ba29c41d756bdc96bd0b967ab906c85f1dae67d30a7a3235d2bb152ba72cf5722a55a5ad170eb3eaa4b5a9ee54eb248fa667b94a2dd5d268329cab914ea59e832b246af04958a8b316e649f463a953a99)))))
(br 158
(br 88
(k 8 12 0xa70c393abc619232964e24ca59bafc30eda51d724ed4ae70f348c56d7d47938af247b124b91a7b3c2bd4f8194f24ea7c0d9640d862acb953d3b698bb738ad11e9f2ce47aec9db25d717332b4ae2154719576d296f2645653235d5c56915e9dd9c348aa52de51e24d274ee3eef1225c8c39194f27cbf39ebe9d91f39c934edde244ad1d69daecc98b8bb324f31cf63a9acc58f62c4963327222c791b68a1abcb1b0c81bac3acef918b95bcd58bd3ee227c5c94aad51ed33f)
(br 72
(br 184
(k 7 12 0x58caf186b32ecc51ae89a7499ae6b29b28f9174946ba2753558d92676547ede14eb38db242cd864f855c0cef27cb3468ef156b32969f2e91f2159230c9f1564f97445b25ca226cf2ac8fb2502b90db8d97217ce34948b898c9315d6a9)
(br 192
(k 8 13 0x6918299166c90c14c993ad192599b68be6430dad4c9648b9662e59e2cd92305b6810db22e9e8b94e618c9304c34c8c330b9472a9e89834aec49b15b633cbb558ef64aa422f57cd899dad17a998645c599af530bed89329f0b2c3d68811a46db24729529919261986ca0c9b3aa74b31e64d5ca9a2fad667136d0a7c18d947eee2eeab2e62e14e62b6c72bcccf0a957a0672c6c54aac4690ab938eca18b1353c5cb5e8e18b4f3ac64966615779bb5ea75d)
(k 7 12 0x4c99231192d9163c191b44d63b596353ea7b935246d1671e544c9938913b579b28191722cc326454e7681ebd6622c47c5cc3267164ec64b0e3e324996bdb4264e519e815c9521df4f1df6364881aacabac7532ae64da9aedbce3d28b92a4b1b2525ccd9457a0640f525c9b21248bca8810dac9cc859367121d6c92ba2c9cb891d63269e6a6c654c4cdbf4a58d25cce46ca32499365656c6dac1)))
(br 96
(k 7 13 0x20591625790e54c91a265522344689232a66ba18e5593a99626d21444ee24812ae04448c9548eb35c4db65656843ad4f81408512a4890ba3a83a8baaf30c62b2a6482144890de53a04ab6d0abe044ee3f69195322648dae86c865236ba11b5db2e44aeb436907a2e89a4695a7294f4cd6bb694f5ad17496d235ae70aac5236bb81408b4aca39cad174328ba8dc0a0552b9)
(br 184
(k 7 11 0x1ae9d12f6ba94314d2b68629a56d759033ad4aa90c53496522ecb759aec919e22d1ea198a599632ccc975845c7c81c95ae167a9236b5a2cb5a36b7302b4d9cb2a0673c969eb90d27596722d253ac45c4d5e197135289d6c88fa4ca55ad2316722e3e59c4fc948b478f327d674f15ea191e59c4c34d3aeb5c92544ceb0d2ad0c2b90c2c0a959271)
(k 8 18 0x75aec83394a794e4eb244d9ae9913614e9d6bb6447a3e0858a4cd4f29d9235db26904c94f1b22d6334e060d34cdad3353dde2ed4735e2e2ec9f35cad326a645c6ba3f6b1af4f72ae453d6b4cc4b946009945d154cca143954e3135bcd0ad2945d1e90a292caa9b0a53f5a615c8a9ccc59d9f4f11f72c5c49ece8f966a7548a9aca616c8e56b441295336d28e51f0eb58a9d08bb394629a49918ad922e72ae6cb690eb246c728e4f9af170d78baa6b30e76e50a6e54ae55c86290ab924e6ba95322ecb1a0cb1a7cdc90a52b955218aeb35c3098a42ae5935d)))))
(br 176
(k 7 10 0x4f9df6530b5f54cb1953a595357d8158eae2c4629ee8118a59ade7bd769f3711757ede5ad5357eb73f15b5896531659b8d5bc28f339c2e6eac0d9463581b2b145d98b5b0c52cd72e340cec48b02cc8b917271304b11b70a35c6ba448b8e363ae435d224fc71b1d738d18e31d175c983810c59393f55d636be65022c73fb89131b265d8c659cf4f2f2c0b72604b9bec9ebb47)
(k 8 14 0x1767d0fa9d0d26a4fac50d74eb643ea646b94f59ace2a4ba3dd636a4fa428cf308216a45d1f58ab913a4c8b22e467b15022ad52274991325920464aa7229130a408c6a4722b10a24c89d234a924eb19ae706d2364ad23410b52c5c0a0572204c90b266503910ab40e0522c12c61936f2e52fa7891206a9a2eb9a198d604d753e8f710a3d957264844d632d34f62ae418572c909bb155228f4f31a35c7d216ca61296a3b15720a99ba8ec54ce05024fd572ca99d4c4096f47a374f137a7a9645cefa3e042bc47b2440ae58a2a499a86a3b26cb71488c926440ad2b91272ad025948164b6231455b6722910b5abf579b9334de9617248a0473a668f8160853d4b4ff12b4ec4a9a7e89ac654d1ba7e442449f9fa865949f32e8e50d3fb1866d4d1b1ce7ba8eb9a7dc5635d))))))))))))⟩

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := by
  intro c hr hb h110 h127 h112 h125 hneg h
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · have closed : ClosedState 0 238 (0x10040c003000000000000000000000000, 0xe7210000000000000000000000000000) := bundle0.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, false)] ++ [(111, true), (120, false), (117, false), (121, false), (122, false), (128, true), (118, true), (96, true), (97, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = true := hc (111, true) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x440004000000000000000000000000000, 0xb1118000000000000000000000000000) := (br 152 bundle0.2.1 (br 104 bundle0.2.2.1 (br 160 bundle0.2.2.2 (br 144 bundle1.1 bundle1.2))))
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H4_R1_H1.result
