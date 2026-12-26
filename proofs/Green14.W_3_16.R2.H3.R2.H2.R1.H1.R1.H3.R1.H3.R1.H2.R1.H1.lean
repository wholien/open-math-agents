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
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1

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
    ClosedState 0 238 (0x100000050004000000001000000000000000000, 0x100a1119140151510000000000000000000) ∧
    ClosedState 0 238 (0x10040204010000000000000000000000000, 0x214b1118400000000000000000000000000) ∧
    ClosedState 0 238 (0x10040004000010000000000000000000000, 0x4b1118410000000000000000000000000) ∧
    ClosedState 0 238 (0x10040004080000000000000000000000000, 0x4b1118410010000000000000000000000) :=
  ⟨(br 86
(k 8 14 0x14ecf2fa29c8b46b2c82b0c5f52a2ad9923446ce3d6aeaae8b5ca1ef7d234379541691b46b964a236479566f0cf8da9c5be36c39a975051be91b2514e61cd49b7912a82a6a4d4c37291b2ab3322c82a9d1a36c14e8d72a6acb1ca57b0c9a2eccf19632cbb37ccc658af6791b2ad7ea7156214e567c245f52a2ed499a8e3829cac31cd444d5861ee979965fb6c42e12cf26ac3a98bf33c81dbc7bd4d5623447d7f0571cf4a086bb0c71186249a4811864594430ccf818cf8fdf72a40c23ecfb6e55ca27281a4e52493dd53d34849b3c33edf0f2bca2c311653a6624e1224ec34cd41ba8b79c7595c67abb09eb0ca7424d210ec350449a2ca2bf8285f86f678c30d761944cb7d061944cb05928932ac498a755afc46e829294ecf12618836c0c8e5bd53a7a4623ebeaa6d729d024f54742d1f34b0e6a9d)
(br 78
(br 97
(k 8 14 0x42d0f46c67a1e33d0f2ac8799ea734cecd88f21e4d226c651c46921e8d90f46cd295ba94da2893c2c5fc3d1b1a5aa2168d8d27592cb453d76519665f93f316a4a674f51d9e166cf2d6ab9e6479468da9c526169eafe4e255350815194e4b57659d1453882a3d765990528f3551dbe1f0307d5197653cef272abc3d66931392edde6785dce4a2c0e1e3ccbb33c819aaa2cf495a33330e53a91b6aa4ae393abc77a065f481a1677dac812ea5bd53828e3929ab590bf3993ea7cd64e2eca3a383daccbb1029aaac49a6a4aa8dae1ecbf20c48d5e51a3d0e46c9597ed50ca8ca3c4088e39a7291a8d4f1f)
(br 89
(k 7 13 0x46d1949d3323f4f1ee279472523e72a8a928fb0926a42d1349451cceea9092a6114647a9c409039a9268b1454d5334950922d9e23d0924f3329db6bb13e24c4f9267da08ab458938488faac932123ea7e4abf1b629d254f956d3)
(br 93
(k 8 15 0x23c15e8326e3687b546d99e329aa42e7b4524648e0687a1b3511e49d7e6b91b44ca2c659e067a4caf8db5496913ab95f4520657cd4938cb0537d043ba8e47e4e6b8951b69e92b4521b35236d5a786d9dc934b52733c89a06d7a0a2caba8e47caf9389521ed527b456bccc40d1f4f95623f0b0b65791f2993b47c930f0b25253b46906164d24bd0f49d5e3dd358fc6daa3551e47cdb51a9c57a76a4a5a24c9cc7d4923f6d2e2bca932dc888f92657d352d9089f0dba68d796b552a4f68a29a9ec7caf82c245f8f349921414a797e4d9bca7a72a2a930922d9e1271dd464790338afd3f25)
(k 7 12 0x3548d1135252d40e8284a4a9324ea7849a5a81d04fa4e5494b485c0d1f45849c7e1222c81a4f0b92a7c8f8f755d4927b032372da09494b44ac7e120eb2d217030fa4f87145c7e4aab11b6a869a488db544f99e439dc69968469564f99ca38191b3ccf78fa9c415454967221292aacdb93a0644d1b12a3e94f0320aa287738c9b92ce4418e33e91b53c9d9eaf))))
(k 7 12 0x4ad0243aec5d9a6ab23ea30a75f8a73b8a727e9e21c3297eab28cc3790cb518690ee34cb4cb47d7651c679776b36d5e1964263ebb10f5da3e67abf422aea49968faec564d75d92eafbc9d442d4627ca35f8cb558a722c519564dc2d1b10e424c3519094fc3d763bc4287d9c92f0f57d4424f0b25b1f5189b27c8592d55ccb878f78fa9d7632d1f5f90b558a748c29f594d762bcc3c45c4d5f3d))),
    (br 143
(br 85
(k 8 14 0x3f93aef0feb30fe4ea7c35cbf599214d53e7d0d23d935485624f4bf58c8326a9fa8d234f87b167650ea59a42b117e484bf63c2c4d5123fa7eba14a3e9227f22a4ba75868b0973a88b2e4fa1d55a1d47d508751843a8ca6d0775183ba2cf6554489a9549a9f53ad110b599a24f89f6684ea7d4631cef2c7352c69db465e99093afda2599214fc66a5e9d8b3afcd53f33242a5a7a1fc9d6187f10e892753e13b332aaa5d8e5e13f152de2b57294cd56317)
(br 78
(k 8 14 0xb6d242c6db5117353cbf106da524d252d234d07d5b491a4a9aa886915e7d244ea184a6a5327329292e21e5a34d524a6a927d2926942d94688ea4fd2b4bdca5353d22f494298355c97cac95dbd8e0ea72a5c5f8ef57a163627f4d544489164c9a28bd26fb5517e589462fc99ac4a3939492667b4ac5fd5c915d89f0d2cb22490a4eabdec94d1c999dd2f352a2a49712e3512de49e3694d26ca2fc77146a5dc5215269a122b2dc4b2d267a2ae48aec94a36972d2a4c9e6aa51724b97e45cee2a37d1172a8d248dbd3e2fd1615e5da1c6b2fd8f15)
(br 99
(k 7 13 0x52a166b0872bd1a4b93e529fc52aec5290a4ed4d46942930ad478b34992e48c934f86950b440cb0b35897294ea11aad24e66a9441a7ca13f8689ac7912ebf28641c85121866b21ccd1832149a2c25f631076b1834b48cfe2957615e8d29447a852620c5794a50a4ca5c8d13171355fa9615a32906da5c8bf0f61e48749a6b2f528a52147524d9a99)
(br 92
(k 7 15 0x9aa53173bc9f5997e273554553557ac449d151ad3e459224b97e28dae22f152155e11f1722e94a7c94cbd0b599fc8b949998b30aa33a7cefb193d4bd2157935484b33bea2bb09f519224b9515d847a7cef5989f1169728dae1acb11474fcbca3a8c8aaab2157a4c5184bb4491a2d7e1329f3bc8b8daa4a6a90a2c8ba76d15784f9df63276af5457689)
(k 8 13 0x2791258946bf1966b95e4b97e728af146bf25e428b1462bf471269757b449ea7685a5e30c48c2d2f5f87f24d5eb33bc2bd162fcaf599de12624d32b30999c90a2252eaf12645c8b4bac4a89de112af30d163b91759a942952648cc12fd1245d629f2b8b12bc9f0da2bd0aa1166779171f53e45a9485a649224c59a8c22c8d26526af1124ca7c4f8b3459465753957a94cb291621fcb128d7e25d5e33e7a8faaf688918b1728eeaf25e2e32c93a2ebb4f93b30cbb7789f1de4fb0c2bd664fd3c61aba8b15e9909f5d92357c5e521625190b599a245afcaf3be368f)))))
(br 158
(br 139
(k 8 14 0x46c8f1aeb91aeab1162bd1a2ad225088f2ac22d0a16a6a56cd746ae526554a126c5cb5c97abeb315f4f3f89131c919268f2b463adc4d91e6bae46baad131513f52dea2366a2349f30d2f528f54d445942a544ca446859c6cb92364695a8f2ae2a2dcb316e7304da995d484d18da3d290b3555deab3a9552cc8dac28f16e5788d1b566b912b59ca4ab9a857bbc57a7c48acd4ab12ea4ec50ca444a3cab579551d4a5968f54d582bb08f5d850cad4f13ecb8a9812e491aa8cb26c55c654da3c4d99647877d54838113695a2a32ae4919a865d9c43a3d4a9d)
(k 8 14 0x4eb0c95a668b2164cc4fd76575721622e675f05f936db91d3c9593e0a0c8d074328650e3650e46bf2be2de57e555d61955285a213a5da1d5fa0cad8f47282a782bec7a3d045caa661d5f94d3e161664fd5c36e374f999291273350656d721648d2b42eba46d0ba785893b2b0b75fc2d862ccd72dc6d92b2ad3e59afe6631da33f126295624e94f0f512e69244ea5066a52ac468a9e9d8d830d3b550c34e9625dd0e56ef15577a364644f9de874a4aacec77aad863bc778b33bf06872df5f2933b26a3bd86aba08ab236b327e662ac5598f6d1569dae5a32f))
(br 119
(k 8 14 0x4644ecac4baaf432364ed3b4f116488d145d4f15f434e891a5f4355d1c9aa06276562ad3b9389d286ab24f53978abcac14ac7a793b2ad86294aba0cbea24ad271565c98f212fc31e574b2e255cbe8ebb14b8b8a195896aa2a59785252b4ca2ea7d4ca7d0c46ae6a1a0c0fa50d7656a7c8d1230c6bd3d49256db29e31d0a2957645c55a652f2f498292bf52d2f3e973652965965ea507d50e57354e88b2ba7d285190b2e2d793e9425b48d9735759d3c61957a7d0d6329)
(br 140
(k 8 14 0xa4a9a99234a4aa2891162ad66ba9d4469124bcca23cab3ad94c2aca850b346c8f31cb2184b2d4692a50ab9791714acd52c6ba9f2f99a4c5285293f5255172afe669d15f55e569189d998669b73316f5b93a2e151baaca752ca8528659a965ebb0abaea9a4fea21b42ce3645d1e55d74d13a896aa23096499aa35d52ac4266daa69515252d575ca534e525f854295f26658d5c3069327256d70db2cc9f3eada5ccbeca2bacd52cb6aca31c58acc9faecbd4b29)
(br 149
(br 78
(k 7 12 0x1571174728f412ceab8bfaf95e59d3f3313e45a421f4f222d6226db74f05dc854b2fe8ec7099ddc99d3d7e63cfc50d7e4d602146bf4055b5da2a2dcb3a7e67270b15089f3e9294ec48a0cbf61851b0d3251d494d5a210eafa76b12be9daee832f13e978992b47732f3e1e4db21d2f13eb1268af4bd3717)
(k 8 13 0x57d5753c4557e2ed6f271628aab7172baa7a2f2f35c97926123490bf3468ea4a87555462a25c59adc26e2e97abcc5aae79957afa9a43afd631b14a25c99296ce4d4af29686214a0a956653475214a55091b1174494246932af0a1618c3a7d444395f1274f909475fa2e2a45496d1c1d53ba795f53cafd1e83515db1c1175f26497c5c4be8645dae8925e53d3345dae938a8b349d3f4bcaaa66a3c5d622bc4ed132d18699d4576b91ae55cc735f3e31e3650c3e9332f35d2e1426bb1e8e17f5751c639633f2ca2c7465f69f2f618a155c4c9175f13e63d1c6697252cfc50842ae4a559cbc8a88b29512d7ae89f50cafacc5793ea14fc498db2fd12d79984fa4cbb36c4fd2c5b452d769ea5a932f09f3e94225c9f59ac62f29))
(k 8 13 0x12349c9792f4d57e4bdae4beb70b26a979155456665927adac456e4ebb25ea0aa2344c78a91551d51588a3c9d235d92f1634d4e5519987d22e618c78d9174bacc93a2e97a3ca5b2c44b5e534f13f9494f2ca44963354ee3635e669184a57eb10b152dca60aee4e31d2748e5f430bf36ca393855afcb731e5e19aa5a4e66132488fe2acb944c9c2ae82a5cce2a2ea60c9d76214afa2a35d26992946d97d97a968994d245064648e8617e9d11edb22c9f2ce662875715e8193e63d3dae14f50e4694b1e8e4a455716bb88f5569ebf236d723650e46c79f85257e9d2ac2aeaa47b445267e6894f59cd79aa7c6b96155452d257e4d43a8ff495bacca78a5a490e14b49668b353d43a5b1e4e1a254d355f56767266a0b5cb39416bd549aaa66d9a35b0d163923579af431b64f9a25c55f2652963d3e5f01)))))),
    (br 92
(br 98
(k 8 13 0x8b891b1a8f0343c40d064d899a2f2b55b9c136839f9565981f67e95d3d330db175bbcc53d3390b8c9fa1a908918b88192b8799c995393152d1530a90a1b3911395a1e7f132a5a7291779474ac614b286a43394bb4c9f9c6978f329e4e2ccd30b790b8e3e4ad3f40e1e2643e92b38b0c455168d8c30deb795d3c938729094d2c921389125508b1bcc3a794e6d18627bad2ca421b61a9177a8c45caa2489dbbc819df2b3e84b8de3bc7a66ce49592b99d44493883cd172b0fa4594f030a31ecac8faa1d3d1653bbcaa922cc9594b491d689b228e73ccefb2939284712ec5cda0de3bd164ac778b9c47188b958ee7d1168b85319c7b3ea4429dde22e5681a2e6d2c86d1c429b398ba66891ce9186838ccf458de4f4778b9c44f8de458838ba24779ce7d29a3e87d36a4642af)
(br 82
(br 108
(k 8 16 0x4a44fcd33926e59cb3958efa1d342cd432269d9acf250cd33d226b6a6210f0325c9d0aa4e9a498a367a45e5a16593e1c6922f5ba68a6a53172a303206459a49ba86899f481a370a5901d24865662a68c2d6579625619e8844ad062babf8d2284bf133b44c6672abacc44ae9e9da27515348b9df292c845206594689f40cef2578d2529c89f40cef1e8c4299133b9037189f3bce795964fa2268b1dd3f1cf2b34222ebeef2768c8459ea730334d742874f77897a67511234bd4e99cf60627b0327e7e59c7d11633accbac7c3d947434b6561e74d2264ff0a53d134eebb3d4b62e810ef57575128aa56877c4f529c9615e5891064fa1e4f53195964ad3c8591a53a40c8b903afbbd1a11a1a86422954b0855c088433b0a8bea50335)
(br 78
(k 7 10 0x13f0fa45c0c98bbc4c4fb2b2669592b9ca9a96c5c0d381a68799cf6d53672059c0d3496d672a1bcc322c94a5b1725a47ea333b2c3440d2f2c896cbcacc0cf219e5313e7f4bce22f33d5b479977592db6134861cf4d4cad372f29ec7eea5b434cf5eb210e2348693e88b2f3332f3172ae1cec3959a67d2c87122e790b2189f427ef321108e738e7335)
(k 8 15 0x14c4ecc3409120c5213499c5d08b4488b3492445a062fe562735d164818b8bf33e6a5503ca06c34b895bbd16eb08b1889590e672c87796e8b3491219c3fbbc89a9630d17398feb70ce97409170a745ebe2b92b2b4c625c872cbbc5692b47c8344d6e3da2c9c899cc53b87acc169031a881c5c7a25d030f4d221eb710e6722a04f245cb318625e2eef0535b8f6468672dc7b3490316d128b248450c5214d46316431c0c5b8533490f3bcb7468cf3bcb744a2c0c4798ba0651d2b908599aa04aad32563e877a04aa3bcf24dc45bbc9896e9cc3da6a3)))
(br 138
(br 70
(k 7 9 0x2628ba2cb342c5997e8b8b3ad956f322e47d17458b759bac619378b8d33ad5e26b315fc0c3395a2b51f4f6b298898d744d97679d3caca9e93c5d7e47d274c450d774f6c8816857508b3d91721cce5b9b44ea6586ef)
(br 78
(k 7 12 0x1032cc6f1de6999e8b08a99272acc5c8b88b2cd176199e4c551363ad1b115672a8df5651378193195a2e452ce64d893b4df02624f22c3990f3899e8aa86a799890353d314ee72d1057f3375605512be9bd8559ca82fe568fb0d33346fa0e4b09f49eac2aa9e46922c84272c395a3610e4cbbd172fe0642c98c0d9e4c53b6993b265174a5d735)
(br 62
(k 7 11 0xd158498d6477a6f512b21a8b466529486ba4c6c24c6b22fc89585a926e59a89371d6d120498d748fa6359e29146895117729a78eb3cd291df511d6cc9a3399585fce55d3463e9bd9447dd628cd12fdde23e9be248fa6fa94e5a608f48aecd32bd9f35)
(k 8 13 0x45d363b91e811e669917679c4679a6790e22aa72989314a6ba266b257499a88d12b2154a468cc440cb351ca8408b2388541e8e23c89435b28af8e24492361544b0acaa8902488d66aad11612eb32de2e4c84fc5ca72ddd612f1722ca70b3538de1674f1233145bbdb223eaf29e93a62ef6896325ea1a7a25ca72be3eeb10f5395e25f3d4dd6f3b0a72cd2f4ce7a5553d8fd6426c775ed91238e731698aca625d9d68b2444384ca5277a388b4fe4ea31b24895143ca13452140d46a71a64593147d46b722e87a5d8650c24343236b36b42a2aa9cd0cb322a6b3d21f3747d9e6d))))
(br 154
(br 122
(k 7 13 0x2dce339c3cb3c574d1408f255256878f23f8eb4b8895d9461e4a122499578cf2fc9948974488e76695e11655124915da34718bf30dd622d7651ab445d7e24479678c333ef230ccf4c8bf2bcef33da29d)
(br 26
(br 86
(k 6 12 0x22c831fc77a06410e43d9174590e5913e690ef40c3f8d64ccb220a2caa8d1a645843a9cc345c8b368e322eebaf92b47e66419e40b36533a5e6ab3919eafd3dde910d33c92281)
(br 72
(k 6 10 0x13330c1b49d779d681c5c6797e7d11633cd3368bf34caf3e8cf1f53a39d9a671de9ba1a626aa9895f534ab17e40e9f17bc867a7cb3204fa5d1d62997e175368f)
(br 156
(k 7 11 0xa717e999c71f067dcd4b3d97352da7132c68990375d0c1c7634ee3ea1833ee6a59ecd389e748f98334e263acd339ccf15e69ccd5bae92b44cab56e9b911a657cab56dd6818ef39e9a4cca7a8c342acc39599e4eda67392f2ad5b545d62747b175c755)
(k 8 15 0x38cbf1c74f1779d64420683a394f5d8814fc345da1e38d034fcdc818bf5d8bb58d061ed3f1320639cfa1f6ce39d66508a8bad032a2e7868a5a9b81c8cac154f238881d3d0d0a72be1a436632b0922a9265095ebb20d0f468cd094310eb4b99a43da627d5e792e871aed0f4ac9d90e8b92b3ca9c8ba84718a69f368c4b52c8d3d330f34d5445f89f2993371de4338f2450e343cce47b453a590822c8aa668128aa8d2069791a9d205b22bc9d2044e8cd2744e81e046243c8793f3321e4fabc29cc345cba833c83c93b7920c4eaec4ea7e4221029b2a833c849ae8492770233ea2147c3a2e39ccfa7e0489a6f2129f51d48419e55d10eafa2e67c84368aa1fd3b811d6a7d46f20c75f5353b2ac44d2ea5a4e9d0c333ade58579a19b5b355))))
(br 42
(k 8 15 0x24cbf33c2e91f50c455767250ca1a7b0c95aba2442ba593b9c92e28e4ea713a4897e30ca76989d679f4559a67588fa4eeb38ccf9084724e2ae5689ce449d8667d3c5f99e8977a2c3ac919085d1144899e699f5de8117eaf8ef49e764ac7d22ca755823e663ec4cbc91f3d117431173167c0c2fccf19e5fd74fa0c655afc81b3d164a4ab36455afc89a7a8fb3e661c6cd17eeb53a7c38c2bbbe5e5ba161766f27cb716e4f98ebe3bc692735b9d88d1f5a9257552b4779c6a1a5689ce5560fabb2bc3d9393ea759ed114b89a3ea194f3ae7a43c9baec89a7c5d93e212861e51ead0faa18ef3ad1e91b09794e4cf272b191f9db4ce73aeaa186ef0bb24626d31867793ee71a6eba68ad2442462653ceb9e8eb8fde48fac6bce24759ce67a66a3ce49eca6bb17)
(br 129
(k 7 11 0xa366d94b08b34f565577121f49dbc8844693a276f22047123566265518691e4dc6d26e9d3eea46c917334a89f495a1e8d3c8b2abaa8a349213247947651323ed453a59132389b24dd2b50d31368594eab4486b6a1a5739)
(k 8 15 0x2565dbbc28cad2662698b4c5355f1f99e8bb9c2ee9a2ee524c8bb8bbac33caf2fd0b699c67589ca569713c57abebb779331d7177393f4dc50e568dbbc69c2c8bbac85a2ee7c3873c6caa94f779ce75c5d0bce94c738e339eaa38ce72964864eae99e8e2c399544aad76560d33693b211df5156853e42a8bbce33ac2ce56546aee75d8eb15347e56ef39e735b16e5f84ce3e87a7dc617e61a7436aedde2bc8b9869d10286a2ecd73847e2eeb15a4c93a4dc4c9c9814e6aaaececaecc5a6692aa27a79366ca1d69f2cc93b12a3a5765cc8a7de64244d7d615651d689d56721d69f1b29cacc5dbbeba1d667a7c7399eb3157a7bbea32f)))))
(br 122
(k 8 14 0x459c4575514a566790f248a521163124642a8a0422ce23c86f2568b29b17345025513f4aea226661df450d2baeeb642ad22e779662247915f3d68827d295447a7128424d5e519e427b174f9de912c8a113e7122467a4642067d362ecd10f61a8c91409745991622cac8cd9eaa3992c8cd4093d176c3116bf9082ee7a551e5a28d11aa884fc5c8b1762351659b0c378f338d16cf9083c8b43ccf3651d677a341691f58555be97d3c8ef46c85a29d)
(k 8 12 0xc345cac95a4e97879a7667ce4daef27a9c8cf368d356d4733cb3171168b836a8d171468b6183bc5c53a2e8b6988b22e9d2bd9f210a8b0ca727aa8e15de4f818922bb8b8d390a0436b124f5314e471ac2c4e548a11f56ce4b1cad3f27321be8bc91f9cbbc90a731746d74567021a481d89599698198a4208e81224988e2ad0e29d16823d3b394c4449029098d60663952289bd649587f2ae3f3908b3693b31be89b4e42fd36d31123ad3e47abc4793ea32e84ee04791e6d912e4593b2110f4eda67993d75ce46cb023cc799ccc51ad1))))))
(br 148
(br 122
(br 95
(k 8 15 0xa99de8baec77a2eaf2a22aef3b2893d0d2f22f37b6a7a2ecf38aa745785db6c9f2ce6651e2a4567e3bea22ecaf2ce1493a5e9b94f4de6646d272b62d7073f4dc3cce39bccc9e246a5abf4326737ab8d18973593f434dcf647d4e2f3434fd692676114b91a5f59546fa0ba5288f294b5ab8f67129e9987b8b94e752969391649d2e7929693ade308f28da6b9477a7e4fc6250d374fed26249fb08efa895729c4cd175d96a4cd2fa311f759e66d9df6f27e9a2cc46e86ef13b17b6959585512a25d2357d117a1db62a52d3f29631176619ea54ca927b494facaa225ec32d49996a53cdcacaa31fbe89995a4f93379d0c5788f47d7737b68af2d457ac3471574596abb27e7b21296999d63ad2e2174f45d335d8388fa3d1e499578db3bd0b11749db677a178329e8ba664cd5d3b35)
(br 103
(k 7 14 0x4cd231334092b0b24685d9c52eb24cca1c9ec2616a249d2347eca544abdec93d9e9ae51b627d4d4f4e75384f9ca4a966f339eae2c2a8a7cb38acfc2c2a8ccca75b66e7194353dce39ce3565515b63e47e7b211432ccc35ad33ab94e5a4e79389ea0c9938ce78fcd40cea1c9d1649d3f518c353c72a6a994e8a7c9d76ef157a19434de66204af07b2549d4d91e53b948312ead166bb6d853cc35dd0ddf17)
(br 101
(k 7 12 0x2d485a574f13a45a422d49d4a966335152ed3f3304ea8e5dc852b27e66a796f372be4f89d5b515a796a3ac7d2d56e5793f53c9c5d96a4fc5f23d3a5396e1d68b2ec9d4f89fc8c832aceb1e695b6d5f17)
(br 102
(k 7 10 0x1f4990b795a2cb30b5d35153e8314ca7c265e62ae8f6d9d7170a8a872a284165168dbe857d655158430a86da2f34f2f2b0a9ca12367b2124295859a5e2e25690d3cb545d6e1b74f1573347c3e96ab71cf174fa0495a6e93875c8475cad16409660ad99a6f2b1c675c7d274f89f2b4bb16956b6c4fbae2f35)
(k 8 16 0x2d5572574f256ef29e9996b371432364ed3dde5b93e53d3357c9c2bf4f2be869b8a150e5650c731f5065993715f4347c5c5bcaf4fe862871b99879d3c8aabca5cfe565bcaf16695a434f256539673f91851c556f2de4c543abaec4594f5d8ab51d2c8aa7e28e97237787f1dc8f2dea5bbca5adca72de22ca3a58a74b95c2edce2d56e4b94e8314b728e54d53a5a9464ba643993d4857638d2eaf8f8990b527506999329729c9fa32af072903654f5354e94f5d9332656a23ca757b9c25e3e4794e59bac9584553b4b4584594257286835d9574555eef29e14b5dbbc972be869f92b9eb6e2e4542335bbed445f6a36d1662bd1b6d84bcadd6719df654f65ec3)))))
(br 82
(br 119
(k 7 11 0x29f312bb3b34c29dd612ea79889d2be4ebf0ae4183ed754f29e6229d4f1164b9775d9db3c4ad3a5187f29a59a2ca326a9d208bb0f29d11743d761f48f4eedcae0febb0d2248f28b17693a750648c8ca4687d748ca1ebb2869dc9d5ec3061c9d5e4b946c5)
(br 117
(k 7 12 0x2babba9f2b1662769195c5fd7c5fa0d4e2d4a714e8316a5395d3e4fc8b1764ba549f57c7c8c93e13ecd30d4e1e4e312eb75fc9c959212d54e22c9d4f89ca56952569f5793d2cd2b16a59c7da61164aabca714e97618b3116a725c8ca7d9b1716e59986669432cc9527d7f2f)
(k 8 14 0x1271273f94e5f99e4123e46e9e33d9a34c8fb3e7647ccf988cf29e4e8319a5b89fcc57e4dd3f678e593ccc3b97e80a6229cbf45e5633ccd16a5399f3b4c5279193d969174ae32af2729390d22e816688169946c515e5667a9b9ca55e7e54c66a0cc5599174d498e648bd5c9fa2e9aa9d9e30d5913e5098a59cec9e93b4fc8b27e9f2ceba4ee6b3169c3c16ec32fd062fe666290d2b6b313a51a7c95659332ba99e6493a664f51f90db43353b8695d30d3b9f88fa86834ce6b5708b668834cd6a4ba9d9e58d59256c31065996a61a662d4c32569eac35d4cd4f3b13329d3f3169c2c28653e3ec326e8fc9d3b186b3aa656493aecc5ca19a5da17274bc459871f8688b1f4c32630f0af539872f4de561a49512741c2d1b33a24eaf4ac7e6ae3)))
(br 102
(br 154
(k 7 13 0x435370af33c55a7dc71f1276dc6c36d9e4cd27262a1a3e9ed8d3e24d4313d4fd8d5a27ccf5d89f4dc99b9e570b13b95a7a2d66e25629e7b8726e29e7a959fcc14f8499fcc159c3c49dce28695d3db71709f95a4e29c29e7a9f8f8c8caca3cf62eeb)
(br 90
(k 7 12 0x159585510691e6b21e6c2a8df49e855cd38fa7e7e5e599604a7df450933a52c3958690b11639d3f95596561e47d265012862f5d142574fa4f4419d47d34c843e9424f51e174453b88f0ba2aa84920fb61284d2284f281)
(k 8 13 0x24f67167530a74fcfca7caca7a569e8ee0647956c5c4ad164ad4e1cea70829b1e673ab62e6d0eb12edb8b93f4ad6b0ab739d717cca04a79c18f917bc8a7ab695cfd398082cf050122f799ed7449d1f758af25cb726ea1c7de671917574d4af2b0d3ca773c348b9424ad174c9434dd2b5b54d3e88b2f29eadb1704f9a6ca7d3324fef28ba84da58551272c0aa36d286d8b02a8d94a8a84b6ab2a8a724e4d24e4b2d44b239ce33aa661a1653d0b2b0d34a129a7d908cf0b234965534fa49d0f37d3c4adce5b92b87b0cacaa22dccfb68cfa6acb3329e4fa1e95ada5667a1b7994869b1740b14286d2b292f28e3690317b68cc9036533369c88db27c53e428143ec22176d5866e5b5591b4b59862dccf59a5622c7d4fa066315)))
(br 87
(br 152
(k 7 11 0xb6937ab94edb126a1986ef18665cacb4ab21b6c3368acb052a1b67332d4f27ebb15095df54d4f52a3ac5fa7e34e570f256e7aead41e69595895778ef86b142de4fc9c3992f0fa68eb14f4fd7e5d9d4388b23a895c8d5f43e9a950eb39ede9d9a68daeb945adc649d0f4fd7e4ac5dc6c71c9ec246e9a43e7a47d2709f95a369dc3ebb35)
(br 157
(k 6 12 0x394c515db1a4f1f29e9fa6625653a54aeb949ead63e47d4393bcc6dc6c9c9762d4c3304bb4392b34d2e22d3f5391f97bac7287d26ea123db70f0a76090f618c3575ca2bac121ec39a8c353d8aef)
(br 147
(k 7 11 0xa130ca350d3346d0f232a19218fbcca19ce256329bb6c6292a0d6956d95923e4f0d6c4d5ca7729832675729e6a0919547d4ad0cbec7d3790b8c9aa7e9b94fa18a1a2c9a9f57646c55d0d7e1b75348c30b215ad2a8ad0d8607d559472330ce346d8aef)
(br 117
(k 7 13 0xa79a66197ee51236197e65a543ecd48c94fb49334f70225e7d156da4f51fac9192fa8c9547d26a99a7b815b49ea2e99a5e8fd649f5d11f37a2e9995d394ea4ac979f5331de8f93395c5d2a4ad1f9aaec6055972891956c32fccb4a8bf45d2b9a8d49a47d23f595ace445c8bc7d2f6191f4bd7e97065a367d0bf3ea74a19591b4be8715)
(k 8 14 0x246bb2324f7126f462e2516314ee869895be5647d2b728bb256cb4fbcc4fce579b3cae9e60bb14e245d95495d74978b92b55e1e254b58db6c2364f55d764b9353977a18b2b36d353971212b1f9096d4ac62d5d3ee30f66d9c68d90d50d822871721e95a367d5d87b28ce346d8aef25627b1f799b6575158790f09eab8b795c7dc645425cbb575a93485aa6b5d2ed393e93dc08c5b6e24729ce6d92b48ddf6f062c6d23719b648ddf21a788d27435a421ad6f4872a1deab9a5ca950f2348db3ead4778694a8fac5456b2c3)))))
(br 117
(br 138
(k 6 9 0x1164e9f4b32843e94259c5c2cd865fcbc30cbb3e942256c3a187d1464e516c3a7bbc32dce5f8a7936b72fe5e51c9f2eddf31)
(br 90
(k 7 12 0x9527c5393e50c8fdb95cdb4cc5e63e8695d8ca7a636c245d2b4f42fce244c7f024648ca72b0c34a127b1fd49a49e93f45d1e1874f56e1a49c86a7ae74be866144fcfc9e913178fd64958cb23d6e254cb5393e27c955f9f44fc9f95865adc65a9e4e13f5d4d41a52a4cd3e4cb9ca592baecfd7e09f5fd765e3949517e69a7e3f31)
(br 154
(k 8 16 0x17e2fcefb9b0b2b11f5f9974f1676114e4cdce77d0cb9a973d23e80af286a7a29c9b368bf32cba25d2a5e5614f53a25cd327a80912c12eccb27ab0974aeac26d2549eac29dca84aafccb34c5fa5cbb12b5f9969dd49a417680a5657c58c136a664adb65e48fd49542de8e2265651c51ce477cad8622477b0c95b6d7627ca76589d4e4bb14b2ed3b2b5f9f4a39764f89ec7d27539275b95729dce47c93a3ee551cbb29eaecad7f31)
(k 8 13 0x2742923e992fa96da55158452d1b5d1121751e55181bea7217e752769aae9a461897a3e027788bc34efad94f3bec212f7797f7d0a793d3687590bf3cab22dca739cef47e9a2ecbf17e97a36bb31082ac8f225d3a2ecda12ebf0a34f916cb2ee1a1972b2ed01196412025dd644497627d967d40969182309f49ee0448e7b59ae9434b53916e60976368ba23c9b4e9a4b08c14cd234be875972d94968bf32d161b4614b8bb2ae95afccb4e89722ebb266cb112c12a92d5445fa745fa2ca8a5a60916291a4993e89d2ec458694eafc4eb2c4f9b68685224d32c1988149334d5752d14da1d645d98250eb255095a2c976182fa2d7e6918660839c52c12d6c32febb3172877b0d3345c7788f9a47d5f92b20d968b23ea194323caa3cc95a64fac10551a5860c2695fa5f0a95))))
(br 97
(br 138
(k 6 8 0xe73cc2c2b729e1f630a787cec5845197727a188b304a1aec2653aa3a7bbc5f88d4d52a254c125c67a756649caea7e9dc3db62577b03ab7d3ddf31)
(br 90
(k 7 12 0x36ca11798fa551908f4092b4a9242ba666d9e43b9b647d2a2049524e0458656ab93d4648cc7d6e678bcb94508f49eacab0ea4484e2b0e069e47e4e4649733e76691023c8811e4aa3cd0b4653d21b1f34d641ce8795c95cccc536c523cc8fb9cbf33cd236cf27d080a8e5de0d5725e8fa472b73813249afeba2fe6adb29aaeb947399e9587887976db34c5fcae1731)
(br 98
(k 6 10 0x10255139a7a4e9d9a41a4812664e50e97594c4155272fb3b564b24ca5c22e969c8e64bb4c3e932a3)
(br 74
(k 8 16 0x12b22e8b1b650d1f8ba421b671ade5623d21545debb1b68ba429592b6ca5c90aa29e829dcd3d2fd2b4c69a4ad31be92b1546dcc4923bc87e2c6d2573311e4bb6cd245d2b6ca74988fa2a9b24c4552487d4cb043f8ef0fb2136cb1cad764acd94b8999b240492550524c9f5838510fb183a21e6dd8c6e4b56349ede1df7d2367621a5921aa1a06b253d61574a7d44a1d64149b38115953f16999b74d0da99a34aa574606d2ae943436b37d1764e8834bd34d236cef1de8d1ce879de6dd3662e51ce6093a0a48f92480a5624a74c1364a18b2149823bd3a4cdb3812a8e34ac95a745d8a4993e8971debb1b677a74d20a4993646daec43d276d99e77a766335)
(k 8 12 0x264812fa2c9b4644714c86d2ca34106531fcb253d9d405329d15d584f22f37d545613686d36f025505dd3d3bb4981aea7226d694e4da53c9daf3694e447d353a69147b08b7a3cefa78a72649d13238c828d86891a5eef0a5c5d2f77d944c93a46c34778ef34d1b4da1d641467927e3650639e668dae8878d6b79a6834cc779b69da6cc4299273f98247c8fd3d43728e51c477a169d234ad1a8a11c453936509b48b9b677a743890253d3b1b533468ef4ee04aa25c9b29c15576a11a623d76ad17e53d27739de728ef2aa74d240433d0b3be9e3be4e9da747788aa31b6274b23bc4534aecfa4344ebbc49d3adb21a43ce749db64adde452c21a4519e55a3bd1a4eb966335)))))
(br 77
(k 8 15 0x284c518b611c75b0a771d0c6589ab3ccb8595958c9f4e5b62dccf29dc70d2024f95a5d8a727cad6d996264b57384aadc4ab3ca779860ab64552adb87862d3ccf71cdc6152a38ca3628db5ac646d87d5987d6791b5f91b20d76ef0bb32d3e53843d3560b6ccb5b93750c4b9764ea5451b15150aa3ecd59e0fa679769529eae8fb3577cec36c1bd066dd3c87ccc3a91aa7a68972ecad10699a36ba32c77b0499aec458cf99a7445a665386da2ca74cebae54a851b6c80a8636d7e8b2565869e2eeba7d146698da34d066da9c69a666a585592b29a92b6b19e3696d4accc34db62ed2a599de34cbb4fd762a25d0f3cccb38c2a9824bb9450932d328d8a0994aa6a21a39a7e16db13587b4c5f9b62547d2858a4cb9d6b31)
(k 6 10 0x2fc5997651c8d1b0775997662bcc5b515738b5146a785b2c9188b5196622dce4fd2179a1ecf0fa2eca34587d19e8bae8e54c8c122ca353b8c3ea2e22dce5194e5589d28d9e25ca3628b32ad7eef))))))))
(br 156
(br 78
(br 82
(k 7 14 0x15e41a67132f2b6c9c45ef3a5191a69274b4349470cf45e8fadbcb6230db4348c2d890312469c0d374b0d0c238861248d23cade1c4d9082389a47971899cc5279b8679e671c4d27b289bbcd0339c8fa4ee3a6b94113bc8e738db5cb2105fb3d538192773a1e44d3b266a0c9dc735)
(br 152
(k 7 9 0xf29b1de87abc9593643d7d5795477a1e950490eabe9e5a21a50d0f2d1d2aaab51c69b88fb8d372293310e4d95ed13aaaa19e5664e8717e4cd9e9b2666896aaf1de93a3ec3a6b94156c3beada26e452675a40c4dbbda315)
(br 147
(k 8 13 0x22c9945cac8824d841578993e87d18421c926c9d48d2ab445e5c638eb68fc846d8f30b250b8e420a6249b24523f4d68a543e90e32cda2e62bc8720db420737b6d643bce36c9327d68d9455a5e2dc4223ec30f26ca6ee647d011a24ce648fe44211656193773208b990445cc35cc82d90fe558de30ee699c08bf11ec3165618cf4cd377315e5d8af16471678872ad866f1873f3496553486a86164d19b8e380db4b2ab755acb944aa42869653e895434aaa1a69267025550dac90d48ad461a2e38cab4357e808211864ddcc4ca8c689014d90e47d8630c68abcb26c9544d9765cd86659a7021c6d0d5430c6196469265c7a91c677a0630ccb34933813e8ef17f0d47c4123e30a822a92a594052335)
(br 157
(k 7 11 0x33c9534aaaad445c976793e33d0ee510e348b733cfa48cd4869215a8aaa9acf3bcb772a2a28c779b2551a46796e7d2466ac30b54d5de878e54553567a6c5352a68a42d288fb46aa4ae2a0711d9460eca320db4509366925f59729a728c2c9b2553026921e779f480a466aaf)
(br 87
(k 8 12 0x38c77cf48bcad1923e68a7a71d64d28ef23f0d486aa39d033be2a38c7d22e77a07811de919a81d84251a6e47ca320db41d8de9f9a55972d3c4f9b6778da5b4676cea1a3f591327d6898124291695655a899254b52fa1d4952c8cf3887d50c86aa69ca3099d39461c4618e24ce9ca320db44d8d9264ea468db2ecb3590cf2fc762fccf37a7e406b269728a323e4acb26c9548691fc09a4267027d1365f882254b280a466b13)
(k 8 13 0xb54553527acf2568baf621d17559815b68e4d51948bbca3a5ab7133c0865964a1434d25346d265333e8be9a56d26781bd93d5368e96880cd4b5455234f12129a95aa96a0b399255218a86d1e4809a5cb5912e439733bcfa32cda10f6d10eb6a7b591b24c9f5a2564779b24c9f4679a49117622a9a9523e678bf33cea38ccf4ac86aa69420c9936ceaa6d54acb44aaa55215a8d92647788b9cc8726d9e0c23c8ec26ce22123f735f8bf3bc678ad5f9dfa713639dcca320db44bc4dccd9e5f8a3a6680db5558bd64b28cf30e9a38d7d536aa1031dae637b3c26e66bfb68d31a695e9c4d9877319e6fc086797e59406b269728ef69c8f93639dcca322e438e621c9b249b2551c65561a47f02690a1556cab48d31a499c09f445dde22f7353d3e21d4745d7e208b7b3c55254b280a466b13))))))
(br 85
(br 154
(k 8 13 0x12b24e9dc7c2bd866591f5fc4c6596b0d141579a61d4955a92712a5ac7d3216ad332d1222f3b49db223f3b1de8f91747d126cc4c366268fc9caa22693aec51e26bf0adbca020ce552b4e2c31a6cb34e0436886bad274ef5232cd317ebb348eb2869593b49ceb3aa2bb5435126046d34ca34c9f45fa568fafa8688fbac45d3651d175fc4c86a3f27bc8eb17f1322e67cec75c9e0221a196495bd0d8b90e4bc4c67cec6797e65c9d129114e4f9ce3ad334edc62bccf0eb8b8a3b4c918fa7e2638d1744e8639c7396b859595352d415461acd)
(br 138
(k 6 10 0x17d124739966197667eb4738a161a6230dd7991d69d9123ad3b50c846193d0fb1f75a7640c4cbbe62d105d2358611657bbcf3988bb22ec32fdd695)
(br 90
(k 8 14 0x13244df451d3347cd233d3244aaa7508951d33348c348889c091749eb2266634d09f1c83ad0d5f6b2668e466924e215497a4e8fb34d2aab313a88fa1a4d1d4551f512d129aac8d24c84d154a1a6ebea1b590f66944b94758fa24e551966922499c091f66537436b233d221a499989511de79c7efa564ac9223acef989245d99e69262992ea5468a569e89b4f4958ee4da7a713491f33c4369a3aafb272568fced1321)
(br 114
(k 8 14 0x5192a249b2410da8914d2b46d209841cc44bacb78d72714e679de51cec8275097124d94a8c24dc61a6841364ea4cc93a26752774d4495424e7520849cea2031749cba414c88b29cb2a8f1727629e4e5544e04a693245a6629a4c95b136190d57d5b25686d3445986add564e30dd6536760c2755349922d3308b6288b5f9772715a50ef280b0c2ecea1d69b3bb6847a248b11767a645bd474062e50d55a0933274eceb10d50ef280b0f02691322b699a67220754cd9cb368867d9cc523d554488bd9c93db438e4f5524f5b809835454756e1a167234ccb6aaab1a4222d6727a1917166d14cc4394157c9e6f592d2ac8365a275b68d10c260da29528424a369a29c46b46aa53424a345d9b2349d6bb31)
(br 98
(k 6 11 0x13f0babeabca327e27aef5792e51e6450a32334d227f851c469097719d4a34c8751b5130d1177993345e0630d4127b1777a541c4a1248d325ca30fa51c9ca09a651ced1321)
(k 8 14 0x124692eccf32c938b336889a023166ab35d27a286af3ac23ca150d5f27b68b6b66b23e92747c38e3e993659ad119e4c8d26c833d5f273ad3b11744a02914c6ba47d2f0ef57c9c8fcec579322bdb33168867a44ac924679a64222f791f444849b6a635d11a15eef3cdb2082751c4923ad12d10c35795f186af8fa7a67c84ab550695f9b253450a868f9042ae046199e659a4a691a7d1c6a988dcc893c7efa9bd655e32ccf232c30ef4fefad914e9991961bad2233c799d6c34b96d2454354d5123e9bd64249124df065f52db4a025d2b23ea348f937c1a034d5d88fa4e45db630dde22e93b0de6af0899228b0aaacabd51779176d92779aec539274595e25da25d857924a69a49961baeaa95))))))
(br 134
(br 154
(k 8 14 0x3aa5c8d2542bd2a5936426d9e890f2c2aa234caf2aab50519147a36964228da5aa24368c351a67521a6451845d9b41056a89c09f42c6b5abf79186bc8b5c2d3430ccb8f9b355d48d30deb9b0c37ae6cbc09a457c6d9d71721ef215c8f127020d244bacaf34ccb112bb3a8751a65d9964d0f27d5a8759dec31debb2066db2d2a9114767a4e8f94b8b97da0aa2cd0ea43a2e51d9e336be49c39cbf33ee7856069a2bf1fa897960682a5)
(br 170
(k 8 16 0x93a769b21c1083d14d5b4bd1251abc3fbac2bd164c8c2133136c9f44d90e1126d1255e6c8d1c08d93e90422ceb4eda60da3cb3cbf32d5e6c9a4ad92f718af8f9b35909dacda62257665a44c38fe978822270226cc3112c0974d2236b2e50591b55e1657638db21d657afc2dd761b4335455ec33645d9b257b3c823acd90495f99e65abc678eb61a5cd22762e8dba6b0c6db2d229519e534fa24844c7cd20cb30cd31f547521131f0eb014895b302c88832bc99c2c7eb2b5)
(br 82
(br 210
(k 7 12 0x117b1d1d5754ca5aaeaf8eb45e8f2d2a645eaeafe340de711a6d4b0289248d33c95f22f47137a3eb6f21e54b2d69dd0f623cceb30db4224923c9913084896479227624643ae3e99dcc93cdf0a244611c64916a69227034d097b8ebe38c4eda71fb993351c30b8e335d)
(k 8 14 0x1a48911649184791174b95ebf22ed3049388d2c314e99a2ea088925caf5f8974c5a60c46111a38924a09a5874d22e29d4145d9e69857882389a5872d1868bb42c58b745e664ad73738bf33ebea0d740928b27eba24f796469a54444eb4564d23c9134d0f233cd244d75cab513149d415671a2f230924669a669226da124a334e9a092349136d127bcb234ddab1438e4e2bcc5a78691e59a0c58fa56f31cf4d16f3b23e799d673c5cc38d2ada4e9996d5755997b3ee63134754497de65a06b25da71349c73b366e20671c9c49d3fa6aa6b5bac75b346dd832ce9a244cdb6cee3385))
(br 90
(k 8 13 0x28e796a581635410892670b592635d1196352dbcaa20459be16b3ad1ce2fccd245593c9125bd9e33d2f998cd2be4aa4448d741a434a5e4dc2d663e19aacc7ea37d31a26469226fa21c71484914c4094a7a3889b3531ae91fbea5b795048fd476a4c4aed65ca75266232991a689c2899c9ef20cf4ccd244e14fa2544da7657a4e3ea24bc9853893b49d1269c09191ce895f44ce4f79127316f3d10e744e0522342ccb221a7035b227479895b3949d9d6a3aa2ade16b34d)
(br 74
(k 7 12 0x143544612654119e5b9912257e753469d999b7d34619176c91744e04aea2e968af97d644b9165f92b5052d23e2e861a6a2ca6a5d86692da5ce9a534c2aecc49dab229ac321c9b34a624c52e5042491381564369a477cc43cefaa6a455ec5)
(br 98
(k 8 14 0x3344bab228d9a5919a4913e69038b3438a8edaaca6428e4b9df4f57a24348c20d2e512e4930298984e2125122bc334b2249c4a1224da1c4a12449b7d12298aa2a08e5ac866c9d312774154559c697954472d665a1134c912a32668baf2d8a82af19ad313345d796c541578611166926434a253643b9430b62a0933b5b69d4a8b4a263b5696fa54428ccd4cd670a14244b4ca3282af112d88c228d33850895789951e96da5d0d250912188c3186d31124cd17263793aabc925b5311a498a5c50b4c98a8cc21a6519d5234d)
(k 7 14 0x4c4e2448836d12fd3ae61e5462848920b02224c334951acdf4818fe978421d89bb994614251abc2fe26579cc873524c9b244a6c26ca36c913812089b2dc1e516bf348a3c5c6895bc8b5327ac85393768db45f94e68d3473d7662751b2448cf225813483cb5ac0d36620c393a5f7d12f4ce16b25d0afd76626148bd3498d76b28d)))))))
(br 155
(br 102
(k 6 11 0x80dac39c5ca51b6399c6c5454718cf36e2a0e671d958a6d1b6132db29f2b2d6a7cfcac91f17628389e56a27d3f13e5acacb352e144f8736995b4bdb671a2a0e2248f2f35ab445b53d6294a4f56b21)
(k 8 15 0x9fb4c344b32ec73698bb65a7c38d3f1f18a529966d9e6105234bccb0755358a59b6cf3398db47899b952171afc9f93f4842d44da65ca909cda625c48aedb671b3c479c66d8b5295a6b70ee51c974f9a231e5fb2e06286aaa54e56d8e527cd140c67503c0895396da556b2db398a0e0c5bd34cf19e5fa65c617e65b6d1e27ccf11743eaa50b6ce73bc8b9ce81a1e73155395b673a3c528fa5090faa88b1de7d62b8e9eaf0da16a57b6cef4a896a9ab515f556888992344cafe68af36f5aac869367034d0af999a253db55572cc42269b28cb336d9e2d4af28d8a39cdb3bd7626ca52bd962429fa1ecf1e6cb19e5f996e716a2fd2a266b525ca36284ac4d0f67ab6db39890857d6da35510e4d8b757b942dccf578a6a5b8115f6d565ca2ec5b99eafaaa544b94f578ace152151b1472a95c632c90b3cad996e73bd1f27))
(br 113
(br 154
(k 8 14 0x30ec6bb14d61a2c6199623c5d1d57eaf276d3053cea062865563eaf4a91330c1ee74a1c0c11fb1504b233cbf4485922576226af6ca54aa2bc99aecd3276cb096a569a9db0cd38115e5acaf966b4d5565226b2e155108fabe9e93a77a93668181eabd2a34927485124ce076a30b51257a9366818ea2bcbb4a8d24ce07327d1ce51839d166de14d2ad895e165ecd24e39e5653cc322e3e56d1314259cad43cc92f44c599171f50c92a5)
(br 82
(k 6 9 0x49da53141689229d332ce1493a5e951169994e4bf0ab2d7493a7643ea6b324e22cb38f9ce4ee5e49d411f461a678524f5db2899e149562cac89a9e2fc45b3e4e4ccb3aba95b0e3e2ecaf28e5ee5)
(br 74
(k 8 18 0x49d965ba1c8f1dc49364891b15069a2ee048f98a44cef50d1faa91f3144ca8268d5702410aa1d8c3999325554e1b4d910e3b954de692aa0b65f8de87e14c5283552a84907737954d934d64da82cd358a1a290ed6aa7d08726e4e2fe263944cd5421ca72c9125506f2a8da691f55e6c8a728ebf75a2c226da16ca12a93330c8b34943ac8bf604999166917e34d64da9f70a3bc4396f1f43c579061f5425fc9eaabb23ea6a5a47eaa2258a47c8923f55316da49ca68ba4923e891211874d2c85d44e04aa2ab274b51f08f50cc55564e878ef8f956b25358123f6d56461b9436e4e95a1e8fd54d2971e621d3b33c58d8653916f3be92743d1fa687520690d358a54d2b2578557444c84449b677aa6aea43b5126aa91)
(br 98
(k 7 10 0x13f2b40cd3256cd0af4b64ea315e3bd466d1321a66912e493897d1251212745cacb313b57c0cb240c59b34a336e1449d0e26497619274d8c3127a7a2d4111647ccd5ee5092116751751233eaa9e92329e9ee1d5b40e9b21)
(k 8 15 0x1591e4cd19a6d095c9edaac8fa47d9ad12027587d47e2623f794f59a4f6b35d1de5e54d6d897df444974ad9b615f2fb38af958afa99d5a22027512b25ed115e5db6ceb6d1871b275977631b668abcea61efb31ae8519d656df4679743ed3433e262fccf579d643550712dc99d3ae62ed4619e8936435a868f943c50cf44eb4aa208992270233cd29885fc4cc349c61b526923e93e0493d64cc8791691f2b327be84cb52c08b559c2959aeeb461a265cc896a58193ab3655689f23c9b264890d247d3249d1f44e045e69a346ab310af449274bd33592e97328c4594e2249226cf26c9544c8bdb3cbf4490449d1f2094d14e8929ad92ae04308cf45932690d129eda53ca715ed1a68bb15ecf2febb31067d9c8f89a8625f5d98d64eae5)))))
(k 8 14 0x40d2322681cbc7995e2ecadd7d3336c629b3035fc9c4f9a632e062dc97232af2fde717091564cd6d9a6465e70f0c51b6cd2aabb958bba18f326a909c4b75f85dcbd195992745d96e727e23317578c325ebf728e54fc5fcbd2716b174a89128cb72ecbf4f896cf51927b212429f2aab2b44bd98a1ee26e579898b9451a7dce8784ca9ae73cc8cc5c9789727a99abe2f1343db6246af36c51b3c9e93d5a93148946c31129eb14a8b0ab296a72a6abb7790f09789abc29f1745afc8bb2caba5e263332b699ade4e16657cf62eeb1192be4e25a99cf50112212aaf52c662e12252c661ef32866297e659172cd219e85f98aabb96622ce32e70af979198790343dcedb1316889ed64914c58662bbea68f))))))
(br 108
(br 82
(br 154
(k 7 11 0x4ad1719e8bb0c7198643cef57d3c186915059e5b95e77c4c9b9134dec22048f25ae34df0b2711e226952275b598ef45e8670447966a1d8471ea70a575a9545895867b3b126a1aba33c71a2e9e1c6bb34ccb2de18686cfa094d33d3b61827cc643a76e323c71cdd4f31)
(br 64
(k 8 13 0x694e513d5052da99c63d154a893b44e7a33e8234ab29148bd743becb410e85dcec9ba824de5b2744d2a50d3719f133ed848fa26575859d99a4dcef12b6167666ea4a9e469a4dd2b19b9d1ce77d8489e468222eb39ac33ab28baccb2b0b4322f1f9e8a1b949ec5c49d4fc16465a4119a8989bd3c9b9dd2bb68e54ff0a4aca8e1471e469a23ca7b0c77a2f3b11f139e93744c3beca61e74a1a27912273da092744e5a59117a78cf30c77b2b4122f2d9388badc9ebbe2638d6112de092dd6dd44aa7a96e94a8e167719)
(br 74
(k 6 8 0x1271c6731de399c7371174ad5f1b2c21cc8f9b93345c6f8db3c23c734892b57b2c29c979585392f2b10f5792f53399132cd3f19f1740d1e40d2b45e36c3)
(br 174
(k 6 10 0xc332cd305a40d1a30d191df5125681cf4f21ca910efa1a7a79308a8a8231206593e8cd32d190593ea674d25f413ab8c9f8cf32cc3819138b9de7188ba06c332ea64cec28f)
(k 8 13 0xc30c2a72a68195fccccc9d8ceb79264feb37514f49d3b6790f49c8bcad1f26271a4743619332cc83073419a48d5dd34b4aeaa6a9e2ce561d46159467d368633c59aee6f410ba469333ad4471873cc5438d91e45cd32ee6f2d0c3a795129f3d668b327cef1df414b64e4cd414b53d8993f45cef1de40cefb7a3c819dee3206779c69dca8b1a264cd1bbc93746edb3d26ea9a2e77d348bcb74a1874f21e959de9fcc453e7a98b36ea1ccb4dd4a190398877679774d2869b86199f4d5d6634127689d449b9a620d772d729644ed3e599de4ce0672896d3cafa77330d38b9668191740cb244dca73a98718af99117398af61052491173991727b032b8925911396b966e33c8caa233e7a969651f85)))))
(br 138
(k 8 13 0x16129ea1a77692c2b4859b9ce7531deb68beb4495b0cdc3bda25a4236a75d2c85760677a4446b0caf4aa3cae8e73bcda15e489744d95e752352aab2cab4b3a604b5a3655ea59911e55d74a9a36478ef55da6620ef688ab539873149c4dd1f4fb0cd42e996398e73ccef478a3b9cf315eef5596f54d1b3be9e33c57bbe8663453d777d1df750ef4d95e66a9f9d2ea66d866f411de4ad364ad2234446cab4a90b43da29b2fa2aeba91988919d8ef1573f23655cad5e23eb32ca46cad8755236479565852226e7623c7924499236399566d12bb18b65988a39e6a9512298ab28d618ab5844516143d9e585cf351ce8d6691b4dcab23d5f3d)
(br 74
(br 137
(k 7 16 0x40c9aaaa2465e9ba3ee31662747d26c915f9552449b5dbbc8b8731c8a8b0a7d30d3345d55b68f62ad35556821cd034e89399c731479ac0d220b393a962467f0b27ef31024793a86c0cfecf25aa0aaa4f70239585556b227a96b3cd23be6218637b3d1748a5c1ce5e2450d4f5358f93593849aed2725dde3953f4ac9ec5de6af)
(br 147
(k 8 14 0x43c6599c7311f68903434fa8baec81976799967f1965f9569d0e3688de8ba5c8585d96a82aa9355070247eb24b53f2ec9d348d095c6d4ccaa4b496e148fa57553e879e4c79d9d7d13b0f98b0caaa82969414d7024dd0dac92d12ba1aec878de99a74d211c6b11b434ccaa2ad1b1de9d0e743e9a4ccea46b94a3a175517f3598873204e326296a74608733f8ef4ed55853ea6c3ea623bce743caa33cde9f9851bca9a56554fccacc49897d1bd3fcad047992b71cb535c18799546f4fece50d0d1df1f4dc3cdcaaacc4aeb2a51eab414b6b243ce397abc60d4b59ec2bc871d754353cb0cae82536b20faac9ac276069f9de95dbc3794e9f9889fde54d5665a57450d86678e35fd3430e9a1d6bb3117e67cb5ca60d67564b0cb70a2637d1d471d36aa52d2f40ccb0a798a3ecf3be6a91)
(br 152
(k 7 12 0xe7156ef256f312b8da4633e1e2751b5accf799471dc97858e74bcbf2de21d3b0f81b0c87a5e274f312f0b67896a2c7d0ce4cafccf30dce48c8dcdd0d2ac67a75de9b2364e846cba339cc8faac8f7391f08b9ab3ce7858e713a8db3c67b9415c8367cd606156bacfd2b19e61b95e653d374343daac679768f275de91)
(k 8 16 0x12f4cd2b48c4894f1f33c959e681c5c438fe6791b5391f4651f0f2dec49412eafaa6aaa4f5335cc6fc091f5543d8ac95e049ea324d5558fdd447a3e571b5332a96f6242cdd5850bba6d54fa554bb27467a2e97348e721ccf3cca6a6acbac697c5d234f1855567a4b52f8693f544aacf63f59193878348fa73ae8f35d90dac89b32c43a6e3be368691e436b2bb1ce4ade613ee339e1e731591f49171a1a47d7471a5e9eaf087a1c87d1d9e4b887a4479a5d4e2ccbb43c87a16cf4d93725d2f43c4b982155595dbbc95bcd5f3b))))
(br 154
(br 152
(br 73
(k 6 10 0x14d19a4d98d3b2ac2661e15e6e174cb8da1a3990f3bd3a452bea6a761de9d43956e506fa78cb4589b2454e55)
(k 8 14 0x43c85b2d0334c4dbbc61b9c898e332ce76684ec3ce76192b46c77c4d5e2ac69b94751552249d1f43c87b2d0334c4d922ef39f366722687867a9e0633ce78690d53dde0f24eb449929d3e13e9b1cf4153ca70e6bda9ec3728d333c73c344789b30dce67c0cef1de85a7c5397b1cd4f61b947642d1343c53c0c73c34ef08f3793253a7ca0a9e5387353d86e5338c35049919e33d06d132c4c9868f0874ed1a4ca9c4b6f0f24c8e5155220de45932912bc5048b739969b3a82c8e28757c4d9874d264308ea38aad1a16645a455a2264da2c6591ed126422cb371a06c34eafc779cea690f113ccd8c68a9e61d5d3fb0941666fa58d3f2c7810cf14e459ee96f210bb0aa68f0e73a91372aac979de73b8eba3346597e679ce9b14eaf09d6891659b0ed343))
(br 102
(k 6 11 0x9f34ab697b8c30d4f0322e93917a7b9c9bb3cb084938c56a3cf232cb0b3ce7488971166d134e2468d447a8642da2458e78b85908b47936811c6794f9547393750dc64ad43b08cf38c8bb9e1a75)
(k 8 12 0x711749d53c729862fccf399371306d275864dcec2b49d4386d2c251a75862fd37270da0846f28cea264baaf0ba568ad15e594e8a7de45e53b557281e95e5d2b46a11e39937132bcea15f4f1864d95f2715a3953a26caf3ac4c49d365789d61cef021c49944c4cabc539364c9b489a76ad1135f8cb2b49b22a7421e264d95e75d49a42f31f93847abe9e1deaf9d89b0e681a74931de8f89895c9d3b2c34f1034e936479271313657857da62669d492b4f54311757d3c67a2f130a76188f29d5e4ad373b282a6b0ab096752d13aac9f02552aa49c2c89ac0c4ef244d9d17f55d493b49c45d9e6197f13b091753caf22e5599f271033be2e1026d2c25d2759f130590a752206adb3ec33b1a94f23f2720677cec579df132a8bf2eccf32caf0bb7799645c9967c4c65cecea91)))
(br 170
(k 8 14 0xa0c9d13122b0cc462495a2795b69134deb2585225b4caa46a249cc32be8246cab586626d27634495b0e4e4ec97d3ea24dc93cae821ccd122d411e677d3c30e1f4d98a7444d7e506b22be55c9d1f29b0f08e91a9eef24639b4ccd926f3246a7b9e628d06149d225f4da1649156424eef3ce82a7cc51a282ef3950230c9ba7e959df4fc29594c42be7a49e8226c4eabe63955f49e83e8f29b98a35a25528219e990ef5d99f4f8691324f4111e3bcb3718bf1b55731ae8aba1c7790f4124ea0ceca0aae2fd0f1e687b3ca793eef4dcc44be368f93b50491cc5de87abda275)
(br 58
(br 178
(k 7 12 0x39ce33bc60d67286a3a7e8717e5bc9f3ea6cae9617290291a692b1ca86d3c9996857bbd4f2ba68adb191224dcacb6ab337a0c9c2cccab02591432cd569bb4457dde5ba0471d7682296abab3374fcf338e5a4fcaf2fcb725eefa8c4c958d19b92b16d68cde8239ea2cd)
(k 8 13 0x151027aaf4d68937a0a2e89a1c5b5571ed2b26e95d044ccb64e26f6d0ae41d34a68bb30d046f0cfd18d64fa2d3398834ab655b3e769b09b679335fa764b6260de39e66bf09b9991637b3e62911c648d2ba7a763448b1e6679cf3398aa24ad370e3aecc53b2db4fa0871a6c8323e5aaf196ae90d23d76394d13992e176ef43c8cb3c68abaaf9d89953d3321e53dded10ce45a7e3cd74256bbb7ab21e57ee51594b47799d76659b43ceba27c8d26c8f5d8e5398f34babc2eccb8686d436ba33c458de99afdca91988688a3b44ceb78590c2d13e90daccc4ae90245da34d2ba45da24ad03410e7868e7aed459b75))
(br 168
(k 5 6 0x50ca1d64a1a3e4bd1f57d3c8f93629d5f3b15e1bc994cd9e2357f13)
(br 160
(k 6 10 0x4d95f274ec9dd9cb316d2ce574f1369d9863bd5f430b3e058db69619d92757cdc1cd4f2bbad05a6d1ce2feea39e9a5d4896d5353a2bd3f15f374bc9397b48ddf5d1e681a6e26caf77d351b31)
(k 8 15 0x204a1a64479a45556495a3e5e46789f5fd864e9111e4c85927c4f25d22af2565788118637a176d2f26908f5fa4559938b4ab36d2b7619da741545f9345f9652226ea1c9eb28d0792e85dac9334ac9bcec57d7c9d95e2748d4dda45e5224e8da0a51b59ba8911b49d0e21c491568d14e838a742b95b6871b2a912869da9e1cea64ee1a57d1e55a36ba11eaf0c31bc8b4187f1346322c719649f538c3207331c659598bf47a4499906438570c238a0d334d8c32fc59488711655e8d29e17e9b2be6647c3fa070f61a769b3108f1e662262aca5e262655e5e498d34436635904dbc8a723c41134c36148969286a78710a94f44ecb6d2d33102cde6ca33ec291226988b39bd64da11489d955b2d)))))))))
(br 140
(br 98
(k 8 14 0x34a643051e304e67d24e89052984693a9312b2618a34d9744d9d4694c828d324d2945aa2e2cc26a7cdb14932751a66695e694893b49d130d2568189dcccb5a6673a992715999b8c53a66739b81cce3529515349a912ca96aa2154913369a7d19a38caa75cc8a8b3475224a524e0d54a9186964aca829d83ea449b988f338c9f2de2618693bcc3991f0f123035a8b54b8732568bc9c9713dcbafa4988f6c57d24e9a49d0f45ec639ce39bc0d5e950b234a1a2bc45227653e82cabc974a871a1a6710d538fa30a8cca941beaca3907312e5716959506fa869649e9a6579a52215686d64b29f45064e89a45126d23e43d3b4d879a1c48a6e4e8983992ea512ec323f3144da612ec3196439872719e5bc4d6a81)
(br 82
(br 134
(k 7 12 0x4b4b53343e852348d328e98b34418cd388d4969744222c32d161a9a45665ab2974ea146cb13a51b3cd3147acb34b2790164f2cdc2861964759e6cb511ce3a899a9cbf958b569d7328de61d47797e2b146574cc468a32ba661917e2ba66595d98427dd693a624c4a5c9d3b6593b4c5a606a61174319e63be768b9642e9a5860eae745d9a91)
(br 74
(k 6 10 0x2044592e4b498ed55e5922444875a2c95abc61a5cb351116236c332ccf5797622423d5e59a89548d9c6398ef1a6c2408977598445a2e61865a3d5e22ecb0c68bb0dd691)
(br 64
(k 7 11 0x28c1f5859daed3f13b8d9c7030b74ec5c3ae2e4ad272edde2cce73ad032ea41bbea614f038d9c6c308fa7e5629d0f8184eacc9f40e7e24443d1eb525abb166a1a3e9d8bb2c678cf2dc823bc8fc5c98c3c5b9df8b2b8b39668fcecc325731ba8899d661d44b5274910b665845349e5061fd3f4ac5dace66d3)
(k 8 14 0x103095a2c9f1a6b340ea673066ccce619a519a679224af372a230a3c1e88f29caa276ca3ac3d2ea553367a22e773bc66a7e9a09fba954596668ba765a28f4d1752a93b2db486199e698e366cf42bca32759667cb4f233d2b3bd175d44cedb312c63af4a696da45eca45eeb3d11653a2f2d1655b6069fa568bd35224b56d3d42449d77d96a222cb340c0aa4bc5c81b0c4ed864bccea6730a71a7172b82a92f1719a4bccce7370a730e061849bade918ba3f0a590aa22d0334895a2c9f2cd032291727cb340cb23cc6999eef1474acae39c0c43ce6b38d86599f033bc3cc87a4586669032cd975319e779671b1df614794109198cf45dcbc5d90fa9acc99c0c334d345a06598cd4fcadc75d))))
(br 74
(br 90
(k 8 15 0x1510fa4108f489847110220561434c26a4e229264d48cb489a456531aea7a96914565318fa8e33240c6d37584899d633c527d23633ce647902f5565311e90f1775b167b4d1c34ab298cf495a1f51d487d102f5102b0a1a29224422ac8f19e7d2045f99e6103523c659ad1f2a8fa308e48f8cf1a9a434a25234d141489ea40c97cc8cf2a3751b55d522accb6c212f99204186c21f5022111eb08817aab2988f4522ad1b11b67a3e91349325d)
(br 194
(k 8 11 0xe323c9e93dcc92db48108b35da8abc30e7ad89474dca1a8f2db481a5032d4f4c219e55a77332f639a46c3a8aec2a8fa47d53398e31ce6e13e8096d149172c9547d4795123ea191e2c954a6aa22c9f502c123e36902968e30e73723c7aa05821a4c24ccc3a8a5caeab2166a2b08811961a586eb0c35591eaf2e93f2f3a527f5d14e4ee664bd3b1658751be8e32ac959474fd2b3ed74ac8bb3aec31729c309023e93b38cb245d2b34b0e9a91)
(br 122
(k 8 12 0x584488ef6085da44c1ccb6341182b4d649f9d595d44b09612677d15e5d23682102c1ac96f235c1a8dd44885524ec1b4902b08913057d205b111fbaaf2b0d47aa27edaec551e08a8ea418964165764b8f47789f95a7ec12562edb691ccd3447d61b4b62267756c682ac8a3a9699d05612564badea5d47aaccdb448859c8d331df311572b5d88f3ad2e39cf32047396677c6c77a3c4bdde5055195b8d8223c23cb25f4aa3125698da454cab95d448d95647a455f5d)
(br 186
(k 8 12 0x10d3aca0b6a86aec3acd29d27a49c61aecebca94db6e64a6aba96ab20bb6d564aa2839927430cb2813e90d4dc9d98b046193626234b0c988d29b5d83a9a4619653a61202aca5a47e622637d05547d7681275a227f1f5352dccda43ac97b0d7612f3ebac59a3f3b958c387d441546d186fa154611f69a38d0d1825f91765bac23e4eaf2e823d1f2a8c37d1171f55e2047d75d347588f5d8eb659d45238c81127d892b45f2e2ecbf33cbe45d0fb1d346190d23d5e47e637d1967595e5d2c847c9c97117659869d1176190d4ad1765bac23d1f8ba56bb348659ac5947c5dc351291)
(k 8 13 0x1b46125aad917a6a44968d244a6c489373b034a2d2d488694dcc43e87dd89311546db48be955733087da8c4ccc9634b4c24b6d24ad03a891b14c7b23d22c3206779310e640c9c9fa2e5bc4e6e3bd2730c659df134789b30c77afb3b1df13718a6aba7d244a3a673186b04989013e9634b5515d8894c42c9f469458550aa4acd2615452e25679afcbb0b61f4522c95d534d2c308f73a2ecb48bac778ef8d97d9b855478a6aba7d4c61a4c44b4fa98e65612ba47f32406c223ccf47cba566fa552bac112dccac26db48608ab36904a6aba5661ab09f4a08579b9a9085565f45d47954622561c9121cc8f2c954aed6496abab09f6a205d2bc6c99a3f0d1869d9d6e30c32e8ce65aac1c8ea3e8ba2eccb348f31966345c872ca3d22af)))))
(br 90
(br 64
(k 7 12 0x47a3ef33bc106ab8f92e47d4e27d2b2edde32d6eeb04f91e7d21d9e5453d595de59c499f48f4c56f13097418a324cfa21f033bd0d47b0c3b82ebbc974189f2caef3e91f49c3ecc54e0419e59e87c0c5d986ef47a4432ccf8b93e33cc3779b6f5)
(k 8 13 0x1769da4e6684593e6b50d1f39cdc4fa0677a3c348f2388fa5d5415a48fa8e51caf4d8d84d9d4711f447e9ab4c6c98d4ce629a98e6434da46129a96ad2309c45a461349d55646cacc04309594c4f27505a1c8c23c9f4da9c51e28296d94b49534dcf3590f3314eb443aaca47d31229a2262a1b6c2bbbc3ea8698c0c7599a98b463634466ace87c0cef0d1759e677d4c4c60677c6c458ee4f8a3d05234ce2e77d851e18471264891223beb2989d46d853c9e06244f5565de122064aa753a2b09f4694f8c4184d23e8e2d155d74a0ac2ac93238898d0498d843cd6418479a8ab3ad1696111f3cd65512284c6bb412eb6111f4891f3cd6433559bad44ea33c0a4ab7598634922246b31f51cacd469b0d))
(br 122
(k 8 14 0xc35d499a7eab95f55eea1b695ccd57b2d0423e3e67957157a0a2cc371d343992eb799aa693364d6f25eca4cedb512c2d8b32664b226ea9966b22a73315399966a3850eb4f875256eb599b64c52f12327e62979d493a5edb0fa619b61ad89458a72eccb4fcac3c89927c622c83c9166b6249f3aacdc61766b62439d3fa6aa2db097d45825dbbc56d1f4ce624bea2b38d90f2a6b0c5c9f9411ac9f9993f98a5edb0fa1322c9d47d4fb12b327e97a62ef4786081926469489d4282c1256a8847bbcb3a0a44ea332b0b343a89a1cac2913e88b0ea7d24467996892a8c5575d08ba45963bd3f24e59a7e5399e87b2cc3518a3d049f9df591df511de2ad3e244731c6791c659599655654d8b9d429cc3778ef54d669fa2e5d06135b4b49dde8b94b1cd27599f5822cd172ca7d1853a81)
(br 178
(k 8 14 0x4e9827d1a36d15d60d64368c25193a9b09d0f2c12eca0b2d022a671d66ba86a44a88b98833d5454dcc9a215d608c3414b48fd44fa2eca6a7ba93494134cbb32c0c469ccb12a8951e8d7469976659b445da65d917658f281488bb434559c6a991f4bd22b4aa35d2d2d1acbac8694128359ae81a6b2796885dc344bf2a4beb35d345d615167c3448ab35d1593cb469eaf07d4e869244da4cc4e9f477a443e923c1408309f5590ab23ce3206b291ae96915eb68d279185a313)
(k 8 14 0x11b23ce3274a6b5229f3d0f32d5072a304479e49d98abc4e9410fb31609955b4f2870e3a68a745e7acd1179e9954c65a1a459a09b4a794b988d333c8baee9a29f31b083ce3e7923e91ac93b53d59336a30d176658ad91e8fd664e2447d2b7597593329d419885da445d88760c9ca09a6505965dbaf321a667a1c9b18551093a9d1765a461a8119158682a794162599545d612245f3225ec1a0aa2eb0b36593360c9eda6458911791e6433e7f4d1172cc63415459a53d4129f3f2c687cbeb219eaf3344d99a6119a2fd5e7921a1a5764357e43d1f6599e912c6959632ed1e26556c198d74be93aa6a7a6556d23ea6a82cdcc8e325f5b47c66d34ad93f8fcc6d22748f8d266d3498871e659b3d1e647ceb34c8fabefa4093b593c82ee629b334c2d1)))))))
(br 76
(br 172
(br 134
(k 7 15 0x2fc668cd248bf26caf1c6cd3c923315452d19a9b8cd97aa233e5b651275f99e33e5b55093a6d1315e5d11396aa26d2759e1748d50d3b4fd2727f2f048de5912ecb586e50c35452d2492e4888fd4477a3e9151853eea48cc45ba3f5166b143ac9b2bd7e66851d7e62d3426cb448cc4d249d914053133ccd3c879544e254512b50d2a89d65441a53124aa2cf202aaafd5e332691c56a95)
(br 78
(k 6 9 0x75dd44c52ef50fa3a881cc50122c546d1317593d555754c55e4bc3992f3d07d1d44db48f3317ab4447966719279b8619a32311789ccc4dda327a6861c8c2ccbea2e5)
(br 113
(k 7 11 0x1655d0eb336ea554bab349e9e5a24f4f50d198dd6ba75081e14b2c50cf2be869b8efa78b733caf9195d40e5e297230ef9b8c3234753168727a692fa8b9493a063987d2468f9cd0321ea0c9d5e2972347ca0c9d1695)
(k 8 15 0x7595f153d46da2e4c5138193177d743e9ea5a8db2fd5e953447a9de54626e52b6a18e745d0f598b789831566e734e3e454f527aa8e14758db608b56199b5d1d657a54d12a2e547d4c9ea2644d3d51c9dbbd3f919134f65e4f65a16a95346623bc77cfcd18f877cf477cc445e5a3be625745fc0c979794d93c4c77a2e255a31fb7889aab2f10380a27271a29fc7c369a22d52b31be8b54549ea62f534477a2a6d15e5aa5496b96a6ab127335e669927598d3898bf3bc66b9e063951710f72898bcd0f9fa2ecf17325cad89a62d319e43d175b90343d3e43d173b9172bcb789966db19ab9a62e7398af3d45ae14d12549395e33e26e5478f51b48b9ea3be765052d93b9433d5e5aa555737))))
(br 180
(br 152
(k 8 15 0x23ebabd4248ad1e92b4ec54579376693a13b757a89d2bc3c81519e752353af5aa92b43c55a7c0e645578af34cf2669f4752b42bc8a1568dcacfa3c8af3aa762ad11a230c2ad8647da7ad20677b462a6d16e11f8deb5820db1547ccf579155aa54678599b6689d44f8f2609f4ad7a846e3ec14a867af6a7c6c8f2ae2a1572b237555ad741757ba38e387a563acd3568eb304d32fc9b9c6cf4f9474ad6a38ca987527dc79b2aa5549f43f4a51d0fdedbc8794767d0ca3a5647eaaeb2489f23e51cac9fa870f23eadbe85d5ec71c3cbdcac6792b5519e7a92a1f4958aa7f6a21f0b454cf21621ea342c8a33cea8a91c8790f679cc7199e3ae3e34ccf858af8aa7c5fad53b35)
(br 150
(k 5 7 0x46cab16a9d15e6056d93cdc21d9e42f024ac4ea7cfa09767b9495316db13)
(br 168
(k 6 9 0x9514f8f8891c47597b9585089a9f2f728c5c28b42fd5e4d5823c8da2f3354e9f49796a8a9152c875368b55e66acd)
(br 154
(k 8 12 0x24f1f226248714ed544aa2a2ad6b8514742e268fb0a6d45fa76aba923e43c924e91f4ec8bc4c4a96a4922e93a76aa54d37c294347db52749d8d1248bf4ed558534e042bdd66d838cb29511f43dc675275820ab759c71f61842eaaa3a1e4fa757e23e8ba759ef52269d9463c8958eb133d582147273ad133d73219f271cc33e4e39ea455579938e6592f22572768885caf5249c732c914164e633e4e754553a7d0cf8fa5647aa647dc644cdb33c4fb8e6ecd)
(k 8 11 0x779d6af276d30daa326e2bcea4bd37b2a744dc5a3d4938507ac6c8f2ac493a91b5d0c55d57d938952d4d19785acac68abb2fce85f6f32728e85cadea24ef531457a54e51ea72d76db4122643c67c5e6e314f52aad157446e8e759475796a95938aa8f5556cae31c74710f2fdc65593b0b958c525652c619a76f9f9555b676e519a3f8679c67555b4451c95d94ea7296b5d1d65556d1c69bbd47d608eb33d5e5aa563f4d)))))
(br 204
(br 168
(k 7 11 0x6159d2865a98a9122b6d18a8a9f47183a1ca62a447d5b6de5b47d1469fb0cd38de9fafc9ba3ecf57d3c9eb3a0ba36b949a9ca753152221acf18a97576da1653a92a62c0c3cd9e5b9ccfb1308fb0cd326a752d5221b47525495c56da4d436a55153ebacb689ba3e41164718686796f2325686c7d8a5750d5a86d11e598a89f23eaf2dc8fa1a53efea3b3e6acd)
(br 150
(k 6 11 0x2d5355353d21a9ed0413a752572a7d1a6568da4d493a26cf34cea44d6a49d8a9118645e26758e5314954d64f812de4b937939b917453dca62d972212f133ad27c0db40ed3f3ad2a6296b31)
(br 154
(k 8 14 0x1134c52712b26e627a94789bbc10e4d9f64e2ba7d8992725dea3d662e30731575d279178188fb945bd1d2b93bac3ad6e4fca377a4e4fe2e2dc8aa4eef45ee62ae6b2af6f2aebaabb9523e97aad4dbe88f2751b0e69392ea6b8e1ec315645d0f4e84eb0e06455477782547637abc93a75c647ca7aa72f4fc5d513b989fafd1c4553b2b75afc878b726e87cf5156d85bd1dd627d2747c2632f4fc3dc6cd0e36694313b2b7588baac9d46d378993d53471d74aec544d8f24dcbab598b4ca7a4e2ba9f22ead15b7f51c93c3d9a19abfa7ca7ae6afa6f4714669c050f3e86698747c9d899d4b54892723c72aad372c687a75ea174d32bc4fb34b52744e89b2bcea2d4af2e9241e89b2bcea569e4274ea5aa4662cf)
(br 158
(k 7 13 0x344b68d248c4c47d4f23f13ae9035bd4345cb21e6719247968b346886897eaf2466234447da26714f6da064bd1f68dbc6dadb1766dd43989d4b8f3668db18248a5c3a9cccd2c8559c6344bf33d5e518e3609d6baf515fbaaba51cadaa7751575dc08591b436dd55da0c541de8f10336c8b1b0eaabaead4348cd44cb2c5226988ef2fccf248da0bac344c8dcc4454ba3abd5824c4711a56a95)
(br 166
(k 8 15 0x1914c4758af2766247d9ad113a51d7e67c3475849669642278133722b6866e46c6246eb44ccd2db81a3a1f65216999c622cef334d130c55e8c9f958ab0ef98a871b38ec63bccf5761ef514f505a930b81348619cc4f25dea30c89b3cd3104679652238d91104591434ddea3d4afa7a26cf0923cb4489b4cea3d469a451a5b46919e914eb9423645ae92b4ddca283a924451d7e67cc61ab51312461a244c30ba3ac4dca30d13334b2c510f1d8699f831105311e88592467abdca06b248628b758d1adf813522c8733abd495a8e11f27879f443e66a3a3e30e17316081cc8a690e6819756a95)
(k 8 17 0x2fcd133c60bac4ba07131a3270cf38e1a68b344e89260927c0893b0cd333d22e526e12491304b233d574cdcaf52d44ad4f66a2693b140ea68b34eb49ecb8d19db2c547296a62a2a53c95c372a3945a8c499a2a679244a8b2c17a86798b916770230cd333c33dca7505967bd4b53152212b62c34d166df457d632a781bc99d7a99a1eb5f19b539592b24e8abd497e54cda7dd475a268092b44d9dc09915d4b566895aacadd4c4ad4393b8deb5d18a1b62a304d1254b513e799831512ac5be8c1454609d43acaf334ead10ef8a9b46796a60a56ea19f7d57d2f25e33ebf3f0c171d0430491654fa3044acef6087459344ea56bd48f99e7599560a541a73f54d4353e364795715081c6c81a3c8a17f3f17f432be97d3e1a4aad6ba256779a3470efa1a8f151474dd829528e4ab16db31))))))
(br 152
(k 7 14 0xcd296bf0af5fd34869de9fa4697a9b5d2ba2bc9d3cb4459d53c08334c1228b2689d4489f4adaebd40ed5e1e687c6d0d4dc9bdd48dbd5829531a96a9a5f4a9a3645202b1c36ba1852ab52de5f98248a5a306daa68c14ab147190fb791b40d3a51ccf0ef87d3487cf5b52068da4e9dc08cd344cf236b51568da54c8b3a309225a8c14ac341356a9dba89140471a7d0f0c171df487ed6bb35)
(br 102
(k 7 13 0x7ab446296b0d2ba49d1f4de8e87d34b1a9e4beca7a853e5f750eaf52d6ba25ec5c2cf46296b5119e718b719e9111f55aa69b9c6bea1a9fb191f6d55a1c69f345036d45ac368e53d4347c71a9e93cddb55f61f35)
(br 122
(k 7 11 0xe321e8da9633c6797ee393d0c8fa3647ea73f1b68d88bd0d1f5594fa98db54dc7331866792a6894f50ca7a86cf34471956bea564e99a5f412a671a3638d1b2ac679825692b5d286a7e96fa3bc4ab042bd2a46b0ccf2487199f550e393a37812abb14ecd40ea956096a23639a54558e64babcb524860d745a234591d4679b671cd53b3d)
(br 62
(k 6 11 0x60859a885940702d4a745f8af1276c69a9d688aad46ba21aaf32ac12443055124626758c12464e9d9a9d46c462368cfa883bd1f7587340e27b51067985214cbf38cb30d60a54c5)
(br 72
(k 7 14 0x33c5a5911fa8a5a9a89729cb26d0e745e9e57838d4e57b0ccf938b323e2614193b8c619a6532c9742374f38c7734cb28d155a78d37592d33e4ead0cf2fe4e2ba9aafdd62ba9ab3cbf898b2c353511372a6acf34c5225a8fc353510d4d57e67c9c868bf33e6b13269d49a8c23a9352e83d1491b11f5fa262fd2d9394d61c34938ef619a667cd49ab509a1d44d8994d4b64ec5)
(k 8 13 0x2d42bda25049bcb5ca25ae5629375a8b49ea9a268269d66a5a8898eceb2d52a629249ba5a1d4959aed43ad2723cad9aa74deafa606aac68d8c4c3445a65e1abe93b2710d5a92aeba68eb1d6d30eb30afc869568ba9ac39a8c344e7ba925e8da3e25f552368fa5eafa7868d0d012aaa0cb44395e50d874d17e61cd64e2372d1814b6aa53d1fbacd4699a25a93a4ad35d65544ecd53d1a69ee94aa95e5b84e9ed4134d9f2d89e549397eae93d1d755688c12744df0260d05510eb2d728c10e23ab958a254a7b0c3098230d0ba690d4de5b2712d3a92a62c4cd36d)))))))))
(br 68
(br 172
(br 134
(k 8 14 0xa7abceb1d75514e22cd248b949d869a0c5fd7cdb8995eb51229517e48c396775f4dd9ea5147a796ac512f4854a2fd2a1d73faa8eb296ca62d0434caf9f92126eb72469bbbd1714a57c7e764dca1d8d552aaafd1c71b44a796a8bb1438e8ebf27636e869baee4f4d18aba9ca2d4c5277750912956ae515667d96462d4c55d462d963f5101a5365d226579d425e26b5254579465d825175cab2a959e2949b0b56795e5bc4ceb6984bc4ceb28e71c9d7e38cb2c4d3b49d8b2d)
(br 113
(k 7 12 0x4dd1f09bd3ceb550afa1877abe6ee512e458d21747548a54266e55569ec526636d76658af22d9ef52063bd034a8952dababd4c51d693d56426887ad0ebb4115d91943908d18f903286e5286a71de50dcb4f0e5a1d74d193d3432ccf909b6529671ac97a474347d2a4ed4f6292f21f3372d4493a5e15ee53466f2d)
(br 85
(k 7 12 0x20647ddeaf2ba486aa4b496b453322dca12f1723e91a5eef5a89740d8a2ec6d9de79a5c77a2c5f996914ac4c57ac2a99334fd412fab7d352d89a023bd3f5bd538f873ccd5b13329dca2ed2a68d344a8955a98b414b66f27226aa927116bf39c23a19012ecd12fd1e1d4b534c9eb44bf8fbac3bd17758eb42dce1cf2122edb5d88b12f6dabda245c51bbce742d9e2bd96f5)
(k 8 14 0x1a6abc4c33c8e26ca53598a491435559e315df210e7318e53450e9d92747de61cecb34e2e196f512f5bc4c69c7cef40d4c28dea44e961b73b44e06314af3d47988b6dc4d2e1cecf3144b9df4d203414b64e33ca5062b6d7e1fc954bd9e36d6f1321e9da2640d0f4babc799a272a0655567315b72719e739961ac7d6dbd4e655495394c519e6598aa523e4b94b25d6e2ec9767c4c32d462d468996a3304e6a58db4bbd432d0e59d43315363154b2740cdc2674f7a9de22e779b69790399d747a96ad19e9173bcd18f85ac8499b949eaa35d898db3bc8ba06591b6819de810cb2edea899333164e36d5f2116a9da4e57b445d86dafe2657885b3cbf2bcbb93b966e36c631d677a1c6d9df3b1ce759df17266579b662bcea622675a049d95e899df2124e579d6d122644e9a96b96c28f))))
(br 180
(br 122
(k 7 12 0x276ef16b371163ec9c8d91e56e6f170ba2492b4eeba4ad3b2547792b71d769a0eabec848d9c695a88e35b5751c6952261dee395d76824ac55bbc47d5647d1eeb07dae92b5e682e39ab044a8492574d24f41ae88b45e6a49cb745e42cb0db1e721aa8ef1d71f51d0b9a89badca3bbcdb32e9a24eab23c6d99677adb37a0b44908f344c6da3e90a2e7338e6e2bf3738d1e26f1711657c9c57c7d56cf)
(br 82
(k 7 10 0x25a953955d48422f2b47d961cd4347da6eb11712b1f6585da0737698d31c69bd059e62c4c5d93747d6e1031f45d0f6588fa871b23ce30e6a58af5dcdd9e62ceca6851a0495968af2d6824de4226eb52ecaf678af5f98b27)
(br 62
(k 8 14 0x40d1b19e7323c3a9033bd2162b8c679de46ce325e67c0c39a3647c3c5a98aef57cec1d59e6296a40cef146816089f5d887cdd013bc3a98ae318a8a8b47190f9ba8680d855e21f374042adb72b3bd37272425052b27c958af57cdb5d8ab38c8f4fac227d02559a9210db5d961579462bca31e983351b7653a8909ccab1de8123d6a2f2c2aab2162c4c1032b1029f1c6b0902bb102459a86891647eeb2123e9592bda903353a8cb2fc479565511e798a8d12c33525aa8a056aeb)
(br 182
(k 7 12 0x14119e8bcb52f29a8d9de8bcdc97a3e47dde36cef8b92f3bd174dcec609764844de435528677a6e8fa54c52ab15579551825da54aac54c54dc9c40c6957a8247cef18b41575160d6a1a55a228e8fa55558bc4c8a8d122b5d394ea554ba2fa2e9552aeb)
(br 52
(k 8 12 0x14ef32ac4fb045aaec8796e2ed9e779373bc478e671aec62b064e9b2364b48dc852f47dc64dd1f3145d4799d6148bd855508f8b8c577a1e8fe04a6aaa9aea67610f9ba3e7328640e6e80a3eab09568890d3d163054ee318a2ea3e4eaf24e97a8654c49e8e8ac6ce39584ae6aa0b034353dde17dbccd471d563eeb12a28647cb4a3cd70a2fa3976b351a24aa6b4d1c616cb6f245c40956b5236559c68baa87555436a54adad6c225bb50b5010d396a6b8510b9a95b5ad84a78d38b96b55c09650e5256f2b0d3451ce5da8e356d0bb095bc2cd45862e45d162ac815ad575313)
(k 8 11 0x33d1711eef20640e2e77a3e46c81cdc68b8e9eaf0d15192e609175d90125a80a8c0db425baecc14d93723eab1de8f12a538909d4ab45b8d5f273422bf0e5b8953be3e23f372b68faacc396f618b8bf1cc9b4594111f4dd1b38d5f354b5a3131de8989749d152aaa0a435d8d847c6c81b08a3aa285c4caaaa31f5589529c8b71bac9ba5a11c6b314a691f9aa5aa0abe7622f355052d898b720677a2e872863598a9b282c2941ae91f9aabe4e14e5aa2f355052d759414dc80a6f2d1038b88f879477794d8f90f1179ba02cf3bd373b12d5a9822ed1b1772d305365052d23f350e3aac855f2717e6796e3bc9aa5ad11a7174393723cb525a1c7479ab44779c68b5795559c6d8b654cb7579266b23cc54dc4cab81))))))
(br 188
(br 122
(k 8 14 0x3acef1b6bb1b6d121e8bb2c49d2f5196a5d563395515db3c578955b8ef286db5d93522f3d535a21b71765c6c3bd5e5b9b6689961b6b72bce6344db22ecb47d4c545ca57555506422aaa72de6a50d51504a0c853514393b6d7643d9622c6da429aabc45a8d9ee324e8b95113d8bd744bd333aaaaa88bed0d55a0a7b211ce50dde22dc7356093d11b8f94347946eb27af327adb689965bd1726a7d11649efa546de71d0d9eab)
(br 117
(k 7 12 0xab23cb70ab5fcfc4b9475f96f2f11f170488fa52afe7e4fd2d17735939472ee2f0d147a092fa89414d61a2bee346e9eef17e17f2f7182ae8f35545df4304acbeaa38cab0ab48924aac34d49237d9a8e326aab34c86afabf32ea31f25e6044a8d139dbc3190e8bd74978d82d0d13aa6a5a94a4925e778a58bd4c779a31b5851e17eaaaca90849688489266a752548fad5573d)
(br 147
(k 8 18 0x1e65b99e22d7ee31e65b97e1f59f1b196679e68f2de3ccfa96a2e13e7d6784f8ea7d23cc55faac8d94d17f415591e5054d46e9eef136438ef5789b21cad99eafc08af15e3113633cbf57c8457936c1348c516a53dbc9aa422f8f25696a23cde53afc5a94f2d48887ac222cd4609a238e4275242b5242c53e8629a25bcbf4ad34aaaca6296f2fd2b4120668cb6da26a90b3cc552cdca3a7eae8cfaa8c533c25d7733122aed1d3fa687d244a59a8b694acf1a252d3553b8e5b0d11b6d94d505de56d3324296aaaa0b3e6e574729a32d14e819de6d9a34d0c14a94a628d1aad05c7432faae9831eca7196919a8af2949111ba99df8121a346362452e77ec432ce348d769b1f)
(k 8 15 0x236cf4bd1712367a5f430bf4be0640cdb8d8db8ba1f372468d91b9bbbc1e68fa990f3be6e4855d21e77b46373d11b7992f71c7c4874222d6e12eaf21e3e585a226e8b5749bc0c79aae4de8269a5c8f88f54e2e731538ba6c1ad1f688d38ba1f02554c51a223cab54e2e40c8b9cc9b45956da1546d1a6999d4c52d4575032ed3623eaf34ce627ba95b762312c219eb545eaa9e9553949521a55ad7024f45a92b610cf5aa2f55ca895b6c842ad534362e40c7326d1626c972ad6ac134821c555d8d31553f351a254521458b0cd4aa15651cd5827528e5d9e6b5314fa1568b1bc9a9f4379163ecfc8d91e1d45d1b495378facf17e67cbc9191b9aa5eef0bf458fa34cef5ac7c26aab2a827cef36c8b55a1b3519ee53a90d4a98b17488e53cd6f07369d2c33cd386a3671aec71d7497843d1d9e8bc0d4b13))))
(br 122
(k 8 12 0x2ad0b27aa096ef312b46d565b93546d3723d5eef16e578afa98af479551f48f1031f55bac55420e96aad766a1f48ba89ad2555d4d682e308f8b8ef3cce345847bbcfa485511ac8bd54089f48ba3db6bb22eaa91735951282a882240cd4aeaa3213e8db1ce6dc5d1ecb28e9a8552d67a0b57dae9554d4aa88f5551f9e8eb9ae049e875aec849236ccb3cb44595559a92fa8a825447922caf9b93738d1e394af0fa8b54556cf)
(br 147
(k 7 14 0x4557d434a3a964be9f5d12240afad490f4df0ac8a1a484529e45f69ea9e0447a46c20d3810f27d2947288f5a94a91b28ab38d912fa87d86bb350790fac1ca8c11270236c55b3d222ad0147c73cde2b552269b96d3e94f4dd1e5093733c9a94ae312301456ce6049aa44c1aad042ddd6738b190e9bd3d417196753d130f30d4dd9e23c7399e71a1c4590d53e945ac2c71cdd7e53c9f12b131432b4dd972d)
(br 117
(k 7 11 0x10d21a8dcac479568dcf41cd035754b5fcfca9a2646c47943212ceaa9423451e879ea1b170bf17f5316e5fb8e5625cbf2dd17898d15bd5317eab9ecbc9a95b51d15a086097e5d9f6a223e7aef29627ea7acb735f66a344ab434e3456aa1965fa9c6597e8ba8868c6c68ade8daae7b1f)
(k 8 15 0x45c699b665c3c2ee6e1f61a9eb3c9a8b59ba569ebbc56c69cf62e26e97b6ccf8188dcbd1f719e61a33723e1e4d55150462cf5deaf21a5389eb3eba3be821de9bb3ccb5aa9497a2e36e1e778e56785a946cf3154a47c6d9417992345ddf0d1b64f5df1b20673a1e77cdc678a09a30397a1e2474177955206c59b9358fb8c4062e45db671917738e579a3d5f4f2ca45c459a9955552a629414f5354b56a52c45d4471ade8dd75610d167855aa7553148f8ba3f812a8d31bcb52c29eabb212ba1d5164f56ac13486291f4acf5411172d556da2aa8faac8f12a47cea629bc5f9de8b2ceaa98a47ad5221a74122cb39515761a47ad54a2a27524248ad4aacd565294594ea33c551d4919a951484915a94abb17e2fccf3bc7a1b5774b0fe45d2f47d5e544792459e14a773448b5f9ccfb13)))))))
(br 172
(br 60
(br 134
(k 8 14 0x58480a6c90a5ae315ebf20217e66d1ca6c054e6f0cda7ac24d92d7190151d7e8b45c2be9a2be62d111fd88a73464233cbf96d54a8d942269da629b0da4ea1d9e4c4cf286e31d7475fb948f95d988cf908cf9693b66422d9e5fc843369f51c28cf0e351b28bf14e45a2ecf72a9433ccb9392768881d1ec238893c2c6599e5fd1c3ae4ea5c7e9a0e7aec05472c65f4758094da3dd467b96622fc49d9649d7f472265794acf969851c6a2b5)
(br 113
(k 7 13 0xb336ca58afae92f2113d778b5a2ca74cc9ee148157606a512d688cf3ce427ad542aea3c0cefba88b29d0240cef555a229e9ddd6ba40c81aaad11ea40ecb5d9e8166066de665a47c539a35517ef5909d448d3349ef62960655d3310eafc9eda2cf0f49eaa1a74354d3b2664fade3be774fae96f25e9bd2c97287279086dabf2744c6da66afcde5ae5)
(br 78
(k 8 12 0x10345cef0db99a2e750e64bbd446861df72a228fb15332228ea6d1de8b9173a8c38a9ea0d56a3d47accc229372ca03172d782454f52d75a811ea1f6aa2d4f51ea5ad56f2554aaa2aef2eaaacdca592e8abd6c20e64bbd5152d4e32105339a9681880e0d57938af43cad9ccaaa434b242977a9652d45a903166eb3126290bd4ead109e44ce644d379394742d2e19e5fc4cef4de9a30cb51866995f5fd1c40ede9bb3c4dedabacce62e5)
(br 155
(k 8 12 0xd12ca908af689d44bbd465b0a34cef22a42a51279092768ad47a94a43b9499aaea889f2ce7a45c753d481aaa7ae14b22d49f3ccad556421a479a175b40da2046917335fb6c49d82e71164bb3cd3729cc599335694e1cb3353ca72d6621165a9464bb3c89b4ca796acdb08cf34e02394b50ea5ad345acf45acb5a28106d99e65a0457b45213a8af1de977a88119667b4481c84ef5a87789121e07312bf2708b5fc4dca8f)
(k 8 17 0x1673d54436de68b857cf70a590f38a9ea9eaa35d0d38fc848f9ea47d175a8ead1266e521e8f8599973d4c479c7d135b8831dcb34b859bcc59a1d1773898b0cd3345de2d4294b59f9ca818d333ddf755b46196a634752b733151ea44d6a3d5654564643c59b3ce799cf43be622941aad64644cef93d3433e6228cb593d542d555898cf32deb210b567a269ecb6c2812424049f1de2e43d0b15eeb68829e813456a8acc4204d15acf4b2c4e065548acc4f544db64fd3b1a3312628fcf5de3bc5fc4ca3a6636d9f31728ef206759de40cefc1a1c2bcb332dce759df1716a7a9cac5aea3350656d1f999b61dcdb3bd5ef31e6759b677ceea616a2d69a4ce7a96b441d515519d6245551d4290d56a810e77a8d133ddf2114d939139985fccc89b3e6296b96c28f)))))
(br 52
(br 134
(k 8 13 0x1374bd5d0de6194e5a8b516ae5c68cf42ebb3116a8b93b4fd86aed34718bfa397571565798a5255ca2fcd3aacb449c5763e5564f3b4de9a52d3b19f3796e04316ca72a6e594e5978a393e72ad43cf2a254b5ba9caae926624fd3713a5a9d7472caa3a7c4ab965a57c5a963574933150c9397d8fcfd37a6e641653a3acaf1d7750bf45b94ea56c77a07471023a93a38c2c44caf4f8d33ac7d6a20ce51038987757936cf16a1dc9b57b2ca3aea2d6aa51dcabf4a866d1c55ebec5c2d1f0776696b8519e2cb954b2117eb298aaaa6e34caf5765e2168fad4658ba95067539a6669d48fa964250c8fcfd3710657b2c8fb4c45e7647e7ec324e8fb169a2d4aea9457b145f98ae51ce978eb38e4f759885ac2cd30ba5a92a52b0c52b165a91)
(br 78
(br 114
(k 7 9 0x23d8656d555fc049dcdc99a5ef50cf4797d1d52a5d49a5689535abeab46199e5da3cb3212f2808c34a8672dd7e30c80ccd1f4d0f32dd7e4d88b1bcc347893b0c9bcceda12491aa8c30cfa79865ae645f9a661a469b31)
(k 8 13 0x5d44c6068b9dea50db399175d8ef45d2ef51033be63150fa32c7d52a2a1cd1525dea2d445d963ea9445ce64bbd78222adb40cefd6a04585753a9ad8a9b4aaa9a9691f4b76240cef4f52dc097d1d54d4045542a40c3a49117a695459489314b481a637d16a8a914799ce75b4abaa7e2c691819df4dd689f931be9152288b1f4eadb2c222c97a46625a83acc6ea8ac0c9ea9aefcca545d52a5293726e951d6aa8a8299163e8b43e9d4a57a9752948b98755133b691fbaaaaf5e097d4b48fa5ab52948fdd4458e3caafa1c7951877d4a88b2267d3a8cf47d6b552aa27933399335d97d38d2ef5bc94d5f4b52949394b750d3899de9bd55151334572a5a8faf5b097511fba9d4a52d4caa9a5f54d4a8cf3a96b552aa22c9e27ce616abf30d2e5b5755551f5dbd48fc54e321))
(br 113
(k 8 12 0xeb531ce8787d1d4c1336ce3cd3ba9b6c4c61e54e96555310d157d364eef0a9cdc57d0e4e99a5e49d0f0ea2454b6d1235598830e1f3128622cc3a79a3274ce9a057a464e87cc53796b94a1a9a344e5314a59886294b3144e661a3312673d978a525f131a33718b3d96c0c4895a0cf47a441bd22ad72872c9c7340c618bf72aec5d9d63bcbf72a2c2a9ca972268f8c595f4347f2a32ccf2e91fa6a452a23f7511f759434dd1f57a27550976894f44d16e53a88faec99a268fa2c8fa5deb21)
(br 85
(br 158
(k 6 10 0xeb4fcfcdb115ccb0b1727eef0bb4893f3bcba4fe9a244ea9508fd5d3f3ab442ed2a554ea62a2a6d31616860bd5152d4ea23eeb44cf52d6cb5d)
(k 8 14 0x123075255230125ef51577aa7654c679973f93cdc5a9ea2d6ca62aab1311f569131a21c4ef1f227555a848c4d377293744c4ce261d7558fdf48f96d556265d4a8339167112e951f5ea4dcb692aaa96b1326667bd47592aaa9ea1dd6b1f3ac8412377d86862da718f838c86ab150da7286f29c5f9ea8b0f4579b4409554a9ca2ece5aead6d22d55d3946d2daaeaaa2ed01556fa2d48b2ea54458da729d4923bd5d1b4e560861a6c1d5ca2ece55552abf2b523311131a31f999033be623be7647e7e0d18fccc8fcfc89a3f3b206305df31b7893ced331df3123f3fbe873c0c44e6693c5cef4fc254752d62721b08a5c5d033bc9399b3f9bd3410348a54d15f845afc4bac2cf899312bd3b49e6f2d))
(br 155
(k 8 12 0x314a561426d8a6d16a25dea5d52d52c84554ea26c75136715a9ead112e4ccd122c24c5d764c4f549d6a950ee3f8bb4397d17d16e51237298a254ad12372a6e6233c972de263bce51a6629973b12f1352860d2c977a88b36cb712a52aec43a2652ad498b064e4f47714acb66a0444d315f84da04ad2956e116e543c72c2d9e3344dcec5a91668c4da61a73f54c87c5c69c85036592140c6695f17136e5738cb12a4991c4d95e60923310955a895458958b9ac458dec56d9ccb18ce3d49545895968671b6819ce8b1b665cfd9a39cef6084bb3cb71367aa26db09b3a8f521d2abb7283a9ca45d2adb3bc6db9d5e8f)
(k 8 14 0x2073144cef196eb1de628ea3eb04818efb18db40cef3398296897c4d313bdcabb23e4fcd19eb3442e9ead97e8f9de30e26971de3bce7338efcf897cf4ef1a25fcc5138187d4dabc77aaa16a66cfe7a40c48cfcefa68a1ace62cf54d998a6ad4819de49206455de919893144c6d9d65dbbe4e44e5a14b95554a1aaaef3d6423bc77954819de90a2d2d17e5d92d4b89529516eb0ba8ea80c0c3120677a2e914a9a22671390abccd47d8465a1e8f91f1d7135b88fbcc8745dce44d1f4b869a1c52c5d3b7790322665bac47d0f3a90343e0c8fa1ef321e43d5f3b0cb9e8cb7aa268fc5ce617f033bc779d4819d6778bb2bf06871962bccb739d62bddf171317291f2268fadc99a4f6743d5e66bcc8ba1e3ad5e77ced1f53))))))
(br 134
(k 8 16 0x5391e45d7e911b4408bf48a749da2e4ed177588f1dd5e2fd225446d2445f9a64943a344c5d6262a745c8ba746d579516685391eaf17e8772897abc57cb48fa5b51b29211246daa9d45352d189034be42274811c49266814d0356d2f4c46a1d0b45f9752253c7725ee319e8f0ee4bdc6a711a48afdca206cf4bd371e681a3f51062249232db294f1dcbf1234d0cf9da7e9bd470aa519a05a3d334e21164b924ea53c3b8a67136851934298ee6d48b1436ce55d55561951295316798a2ea2453172aaac331461a62528cb48dcca639cef25c6198a5459f4f20898a2c578c4988f43ea629d03d439e68ba457e1cc6f22c5553a7d294538c5438c679a45c695)
(br 155
(k 8 19 0x48d7ee50bb33ccba793f40cef5f95a95065c0cef345213a92a728e52b873274da39ebe62857d7ee51412aabacc6fa38cbf2e8bfa6a545f94e7292e51b1523271653a88f7298a22d174a8571b55f22ec54385fa2c4ac5d22554c50bf38d554ea54fb131765d52db486f22ca74894b25d03898a722ecf32cc59d8ef4fc51b2cbf3164ea5133518c10bf33ccb99a1e9d19668a8ce63bcab8cf99c8436e6687c5d7629b172a7333469622d331e66dc5c36d3ad14bbd443cef5d8ef4ed131a3318190f40cef4b8ef1dcd193890aec87a5ca9a4277c9c1f4c5a78e59889f9dc0dc643cf522f3b0ea32d2b8914e6b103b490360cc4973986999e7d0fa33afc0fe7538b443d5a240e2ecb4e91743c53d234a88d65c0cef39d1eaf29aa88d1546ca10f4f92e81242689d48d13e7d7a8e353cc2cf58a14e99c0d1715a9ecfc81c854acd)
(br 78
(k 8 14 0x24eef276db0bf988bf9ea270323f211035fa2640e8239489b6d03a79bc728af33e06262bf19e5fc4d1f3792127b0361ccc4edea809967794d4f52d8993d4bd3b8fc5c778ee2ea8ae6521a785d515cccc51347d7e55515595ea7d11a5d5653a8b4cc5ca4f531485ead113349d1a3bd4a42cea34c47c0cef1a38343872914689d493a5b650e599a95e62ab414548fa5e99cf457a272d8b8e5242689ca75234a59dd4c24f434bd315f92f4ed317a931568ba9ea8acc5ad3969e0cf98cfc90b9c61cbc80a2727a0810393a5662911cb1317eaf2a672873c7d1390bd6662d33153477a5e8fc85a37d24248447dd6484d157dd475a27653a8ef1de812eaaac85ea3bc3ea6640c0d4a287274cc50e4e5309193d6c99c0c33d3b61a6668cbdca1bc8b2433327a96aaa450fa49d8649d1699d343e9d52ae3)
(br 113
(k 8 15 0x14d409f490a34908a325c2aa2d023351a36c9da5eef1334bf2abaaab213ebd42e9434051312657cc449e868982d98ab5220c75f24f4d4ec34d2224a1d1ae5093a1e8125e91728af4c51f2b7274bdde09248cc489cb43e93153c9c9dcce06a514a15e9f3cce20be3b954a54891f50cfac51a512f98dd5653160624ea77793329db629c97334539245d4c5819de5540824982ef2eab2c0eba2aa550c5a247cc51d68994357d545047b5e6baf590890a5b4f242a6d0c29d82b4cc5ca751d639ce630c4790e39913339f5761ac711cc93a0640c9ea09bc6da07331b6819f4809de9ea9d5e30c90ccc96a9d2e27b2347ca1a83270e51b8d690ccd2d4588113d77a94798c65d2aa80a7a89a3f4d127a194d808af8f93389df52295)
(k 8 15 0x5555b266aabd46d90f729a22ea52a2a43eba72d3cd11012ed5e48afe073113f34487b6cae9a303a7955ad8d1177035fcf49fa2e68c7c8f8c147e7a34662ef0bf2b5554a9ea25caf3d96517ee5488efabc4c93a1e49cc622cd121e40dcf8343868c7c57c9d0f7990f226af9d93d47d138b869bcc758eb4bc5d0f1e61174fa9ef38f996146f336ceb89adc14c8b1f5e632d0e32e2ee714b3ad0e79a7625e2eef408eb17f033bc6d9d42b87d3455e8719632dce44dd677c5c938af2466247c87d6e6696bcc799966d8af77ced1f53)))))))
(br 60
(br 180
(br 78
(k 8 14 0x49d1533ca6a2a27721277357a8f534853e9619f4f4b8b6914e6e50e63bd0e9d8732ccef67cd66219e73a0c39a4eb3204a5a4eef52b0c2435523e67cd5ea5b4adada2d6b48d15eba9ca752fa1d48daabd44bc7f2395b398bf6593f350872bc8a27c6aaa95a36ccf3ac5662d12423bc257276f4e8b7b3112b938e65922b466a03bc9e95aae5968cd4aac85ea24245595358a9f4a6a5a536421de832ab2b27e6a1f4d22f238c8438cd54a2ab217a833eaa3ab4436eaae51de4f8db3a8ef36ccfaa9cb3598ad4b696d454348fb55908a52028fdb69a47c49cfb5507d67a2b619aa5b17)
(br 113
(k 8 13 0x55d471d6d10659872baebd43451a30eda1d48daeb9455d4720461b96ea15c9da0c779cb5f2bebaa514fae88d1d5a35513b699035798221c5f9d475d7ccf24e89d751651d371d74355466a7675dacaa9ea93a775d5394755472857d57068733d3b6183a9a456cc487a3e57b34daac27d68cd4348459a4ea556da19e75235ea27d553d4fb210ad7284bab4690aa7d9a857a9c679968b3a8cb26acf30d4b2d276aa8cd29c67a76c39a829cc3959de81e1453986814d54b51)
(br 71
(k 7 13 0x81c047595e899d475a26579748aab45795a2bd133a9a493893b466e9d95d8a9152a75557642a89475450b146cf9abd47294eaea2e6895a28caf2edb4758eb459820e56d187151ea36d86a75188d578eb39c2b90657c0c67bbd6b310f519f155198224ef527715578834049f5a9f48a96a21f1551ccf9a91fa6aa2cd)
(br 64
(k 7 14 0x1555ad848989b8d89b1dc4dd0ca8a2aa10db55b095415546345d6576aa3ac3ae76af99e451566a3acea30d0147c61a26cf72869996eb30d6b3118690aa2aa82d1b5ca4c453936553adb468aa25866a143352a88b1bd172a2a6a6a9b25cea27c73a4d6acd11367a1680aa68d9014c6ea28c4dd9659b34b095ad326ecfaf853cac530eb3a91aad1dcae4c50144cef1875346d06a5)
(br 155
(k 7 12 0x899b4db12eaf1367a85ac0d5e5292428ccb7a8f51f62640d4f49d135b44bbd49a881c3da33157881b2ccf529ad34487cd54d5459a5721e81931335e6335ce0b76999f1316b273d42ca6a68b36be1f56d49d310aa3ea62b6c4cf526acd6d91345cd339d030cb679a681c3d5e73)
(k 8 15 0xb1b0d3b44ceb0c344d26690aa5aa2a7d0832be3e32e562bcdb32e6a9dbd4a5a8e5465e546763965b6d19e30cbf33e9e29c57ced5f3cc7533cba39d9639ccf5acc47397e699962bd9ea51164389325cd229cfa1869dc7d4722b55484a3cd49ad45ea0ea5d53ccb2d479aaa56c542d6bad69cb01116cf989554549dbd4e5b68c334c81b2ccf5295c4b86b4d835a6cb28ba9734822d5e7590ea70ba9722a67a6e6221c8d28457a6c2ea5dea1d44b976da40cbf34ccf32d4a490e5988e734e3e43e161a331263554d62a2d6a2405131271f11335a3e6913b6199623ee760bd41bd3643d267a9f440cdb2ceba47ccf9a8cf68869c7ccf72cc45462aaa9ea72db433dca3b8cb33d1659a963673))))))
(br 78
(k 8 14 0xd11b1a6b9433c8fb0e9a45c93b0c99a2ee59a9173a8490d475a264864e4d5aa442ab3519e61d35ca15a6799669cccea2424d5a8a68619366ae51d52253475b69a486a4240469aaa808d480b06cca42a89141aa466a7d0af10f24a6da22bf7515f5f99e618cf68db46999e33e9e33da219f8d14fb7dd5874d7288f99e68a1b4d4f56a33d4d4f4679961856a1d5a253471b3d87759acc4819d698a4e1f4abb3c90b2e9e39ce33cccb24e40e62cf12ed39989ab2ccf8b89b1c68324eb340c2ca429abbd86a513f51c67cbeaa9887f4bc8db325907fa592f219e94b25d99a88c1ccd1722ec33448ba4ecb1223db3e6af5)
(br 134
(k 8 14 0x14d93a6c0ef49eeb4d4dcc498a444b4d248a626d0b29095d98a342bd7e659a258496d5449eeb4d133a6db4d2266eb2bcd31d693b2d2229c9711653a444d90ecf3447592e3ad22578af678af659a37598947575615459a750eb664fa20c53c043ea7e6222e9f1175453e596688724e4b99b174886d14ecc9f5310a8d8d3e58551a3b348a25cd32bc518d157cc429cd32bd315fa44625996c551b189be25995468ecd3acd424f75a68af3aeaab09215756154493d34555064fa03353e839c4c9687d9abac21c755f8871d597274894728f612c6809013948a404eb5d19e729036d599a3d366254d6113e33e8f355459ab51d63ad224b95e1619aa42a6c9c57cc59653c51e5a9aa43271461dd5f31678eb137316996351d6112faeada9acc49ad459aa5)
(br 155
(k 8 15 0x5bc6597e2fcd13a96a52c0c67a5c459264393625d5e304d32d44babcd22d4fa1d445a2ee52d522396da266d333d4b131a533e6abe857afca3b2cd134e872c78357ccf0d1a3d86ea4d46d89b6094b6787369b944d95ed1a682069126e66539a2e5b6cc46096a5789b21c4fabcaa304b53e94d5545195ecf26657afccb242b54882fd1f33e9ae50bf33eeb3526a68ad6621a23446d2b66296b9555b68af2fccb52c9c2495f33dc60b29f2291719e8ba7cad2a94d26251e9ad127b6507199d43538db6894f8bcd4ea45c9ee148bcd54a3443acd56acd)
(br 71
(k 8 14 0x53ca5d0d1f1664f9a33313e87a8f2707d2b6bb3111b3d25f5115a46c84578fa5691a5744893f2115ed12ad54988553d4619274b57e910cf2de4fafcd1a6cc4ba29b3146b94469a23d5965f8db40d9a28caf13e779f48d3369a2347d28caf2444fb350e28ecd2451b15e48d862e1033bcba9112253a8c27ec6a3b359f351364b88b1bd1722e37afd221bc4b92d4853548ccc8b916d132dd612148a2c8d89171a9c27dea89896b95214d523331ea48c5d82244a7122cf32d463bc5f9968b24e98b455e134978c57559445eba5925e25f7598a9ad109f1b691b18e387a8f35669d475867bd43ae3e89a5a9aa4426ca37393575cc5ca1cec14bd3e24ef339e421233d19f1329a438a6b9441cd4d167cc60610ea6b0c9eb0493b3ddeb5)
(br 113
(k 8 14 0x1df5d5453d2ba2367b2113d778a8a7a5957606a515fb695357eba908a1d965ae5296968cd878b1d3d435454b2eaa897dd38d3c1c3d2d4387d294b5cc4f515acd0f5878e7a39ca630d345927539a287af857bd4a51466995f312fea3b359f35127a1a5ea8833e86e54865a3d67a57cadb3c1f50eaf95b67e566b5519a279224b481cf466a3642d1b43e629699557ccf1df4752d5593cd47aa4f215393d4b467cd467c86663955d4f52d0d24c57e659a6668cd67cd4679a72145849e6a9e9a56d334579ca25caf9acc5a275)
(br 57
(k 7 12 0x40cdb45c819b68b90345eba59091b195a36eab350b3aa95b211753a8935a8ad9a88f9a55baab444cc4db3e62898e733cd38fb94738af196e73a849d7eeb34ccb1015f996e7af8e747caac9d0fa6865b9cd3439274c5e621f3d23f4d5562f53)
(k 8 14 0x24cd319ea33043455e699824f1ca6095e2629b30ca544cc219d1739c7b5d182658cb34ccf98a274b15e6194789c0c36ccfa78f5244a5b293144c6dbd4ba970d1a68b33467aa89479ab34678cf68a2e77a0650d1f19f3119f354b5ca4b4574d116ac33d5471214b3119a4bbad136986d996f519e65c9c4bbad1335875a26f3394ad9095d52d271a29729643916518693d52f9525f6d1de67a46aa572069399a1eb27458f55b4cd508cd4685524ef55b42bcea5a9ea9acc4cd4d9552ab4f59436a6a909752e26b2740c26c6a395354849a751064853526853c9e81b94b25d0c327a4e4ba349ab35222ba90bcc66d8c5f99e69b954a49))))))))
(br 150
(k 8 15 0x1d4155a29526e256020e5a1b8c38d5f37a791711649dc6bf2dc405634ab3e277921671871aec71a5ca7dbdca1c73b1c74f3ada238ccf90d5433d139d8b5938d339ccf578af2276f479374ad01558bd93f3539430c923692e4586d5da55c7851c6858a7c6d2e4dd762b73b19f4fb7e74206afa79d6938fa38d556748d9c6559f656254751f603bd24e1c4d121f9d0ab38e1561958b0c9d17898cf0d367c4c2d5372719e89a4e14ee333e9eaf9b8e51d4c2b14538e53ad164b9764ea560381113728618a136b94bc8e22c85922a572a44caf2279922ee53a8952edb445cd32fcc59593b9b8812760234cc522e5db3e26a50cf5d52a5d54a6296a2d6a7a2c4a8ba44d4ac32d5ca0da2eb942c85d72a549da7e819caa5d6856a5467ad5a331)
(br 166
(k 8 15 0xd145d4f09d5289fc4d3750d2aae8baa55a32722735072b4e7e758d19393fa7c7c688d11134a9a3b5958594ea4ab454f9b91f11f72eb4d119e5298bb59dc04236d19384fc7e6a304312364af325912b5d92e5aa54339379fa36d113e51d763465735da895b949b8cb8db449ba5466cd752f52569b8cf42e2644caf3a92b808939de1d6c099b4395a6f475a99912bcca055d28667a1721528779a7134dd2b12b61b8c41c2e6a49d374d5ea3332b62d844dd2bd489d2c9033bd024dc8fa172bcc8a7cac8bcedca4ed2b2172768885a3ebaa548fa9447e76e590db434edea98cf47e763d54f9b91f42ce39581ccb5208e32be848f9c6832268f9c6af9a847ccf38cbe44d26575d461a4e38dd68312bb0a36719538f99eaf9088fa56f519e8ba567a9873b10b5ac9c38e3e93a2eeb07d71abda355)
(br 154
(br 170
(k 7 13 0x42c9b2bc57c4d6316eeb13af51d634579718af8f8e3ad8831b61655cd329f4e3acd3116539a2e314e5fc2f068716b458af688af53937275615a8e332cd3438d125487b6f06751165797e738e7236eba392771820e846d1765aa0c49dc6af8fa16ab226758eba3a3f171a29b90f699d68f8d1718b729e1638eb73b)
(br 194
(k 7 11 0x12b256eb2a69593f3062d556afa2ecd9b95f45cc33ae876306da2d7622d3f4b96322d3f66982f51569ba3e47acea9963a1a7f132162d54230ce22ec9f43da262cadaaf3738f521966dcdd5338cb234d3f3055b3b)
(br 176
(k 7 12 0x98acf1313a55942b3cac6593e49e82abb8c41a56317574ed775b183438bf55a770b2ae3be83150bf4f996204ab2071b5a82fe62c5a86bbad8c3345c617ebb858a9cac77a1f438a8f4739a6504a7345c619ae7ad8bb274d385a2a75236abaa6a1869a7c5db2e8e5eccbad8eb3362aad)
(k 8 14 0xd1d391c5b94ecb0bf619a2539cc72976b516e3e8e3578d352963275d614a3b15e7594a554fcc75f085a765627e1e728699cc5dad4cbc190f1c69f394add38cb34c539a2e3afa1c1068b29cb5658b529d822fa8b13ab529d7e36c57b8da27516e36e1e27ddf3b0e3758c373841ad44da7dde26cc35388fa8ed14ac9b38d5e13e8b13ebb1869d5faac54d1b89a8644ccd9b88bc4d3726f47ad9274bc9399b3709fa58d15eccb27e8e49ea73125e8da1f43718a1ab6c19d427dc63991e8717eab85861b8c75c6caecfc899d743306af96355d4e3f792ba8b8cb30ccd388cd5090b688ade2d6727eabc7f5222f5b59d4307ba1aa71fbc89717e6daecc127662f5))))
(br 170
(k 8 13 0x5ec7309f45dacaba574f05ab519e55a9e2ad165a9744a9ca7a8f52d45a2bdc5228b521e75abcea23eab33cbad12c2b594f5be5e54f8a54c8f2aceb5d057b6cd3156eb3a8d32d4af15f3b1de4f95eab16acf2eaca3125d5970a0eb4596a4c55e699d6bb1502ca755e60ccf97aa622e16927d0927368b54191353c71c9d5f4711b11671d0e5653d279bdac9389575cbf2a33c9b1c6a7abc54e56eb0c13e8db5ac4c4e982f53a89bd1d5345c75a4e4ded64dd3fa9a5eab28e97b3cbb21)
(br 152
(k 8 13 0x1b69d10fad9ea9511f6a52ab524e81b2ad2b146995b609ebad11f5a90f47dead116a4ad035284e9d481a94b21d4da4ac75c0c6d8bb958552d607994a82f9268b14a4ee3655b0c9bad5ca66c7d3aca3a3e2bd9e5d11f4adf440c7d2fd5e759d5a3751ca25439b95865391b2bc3add43993ee568db44593e50db653c679741e8b236e55de1cc9f2d43d2b4590925aa560616e54d3ebb25c8d85d5f47545ad461936d30e640d5621e5547abda215f371a24a8daab15f5325677a775b1512a7293b7a94a50ef64be9e6589daed6a2f76b4ec5aa06c22d497a3e7323e73a06a61cabb3048fa2aaf4785a9ea72d7d2f16a2d1ea5adf47a96a729d5575d)
(k 8 15 0xeb755b462eb55d115595a2345ea77d3c346da2d6bab2c4ccc96d4a9615b6ba5b5a3431ce9f9c685927156ef28e80c5d4238d5f45cab62c346eab29eaa13e8f539455d74c19577d21775b39472fab2b8d0ba192724e6d664953958b2b089b3cef8d8ae9a34393cec5299a7a8a51b59d3d6cabea2a102590afb6aea8aa5433d2a629b75a2cb1327693adaaf3343be4e9fbd5a272cdc51ecabab3a14f61db5ca595b51174fcb5b2aeb791c79d2ea30dcb6d68abb2f1ca5a95b33dea53ccf42ca529e1df4f61b947199ef5b69472952b3d6ea2eaf58a8a52b6f51ea5adf451e6e51e577504e95ebec9e8640e6f15b08af11660a36f515e9511660a362aceab50d3a98f58da96bb21))))))))))))))),
    (br 72
(br 82
(br 113
(k 8 14 0x479413794e45c644665a989e49925aa0a02a89321274d54443d06126107926509598994255e7509e5054d308c33996793a74569562152757a24539161848b4254649c855791b47da623d3a26252d5b97c3c30e5f0b12a5193b4de9697c6c4ec7dcb49266a79412af33308cb1665d2929c9128523d4e13d9889d93acc8115e774c853d5f312ae43c9d17032a24ca12a488b2fcea4481890ab3315a623d3a5049f4bd46ef)
(br 141
(br 132
(k 5 8 0x4dca4c7d131172112f87acc9ec5cb0a62a4a822b67a2ecb3ae9414f6caef)
(k 8 15 0x14b49d673f0c35993144c53987432871f4acd498a269ec0c539165dbbc3bd2a53e5e33497cec77d3e7b1722e5f86b95a57167332be7a39517809134c5274e819d8645a2eb32bcad6c9e40c23794e52ca345964b298a81166c298a95818753649d17573d04ababe99cb5ca1bcb512f59a9c8b77c644be6e28e7a8f8afa7a4e1846f898b529c47cc59da9e93a2f122ecaf6c8ef39632890ef45ee23bd17ae9ca2fcad1dc7516677cf49d9a88b27e1ce6ab345cef14666a9e93a26388ef4d66275404c5cc880a049e94d98cd5b22049facce51665fbbe3299266908c39792f22f655d59a484a30d2a0b348fb0ec61668b9df7513ae54d48b9dec59d8f342cefa7919314a5a5ee54d4859e6b345c5d97e51a5eef938a352d2f2742756677dd4c54d66349))
(br 155
(k 7 14 0x12fbad45410bf2f8f34d2272d24685a1e12ed389dec97ab239e9a44e5b85127859e68790b3cdcb491e66994655857a2ca74f91313d809ca56c2cf343d673f282538a72d4f227d1242d2f47d27a4893acd333523e91853ddce727de6184b589c842edae698b387c5c45a3e3493e4c5a613e97aee7649e46ef)
(k 8 14 0x10345d1316c699e651873c0cb75b18a61cec30e06cb131818c32fe6a90c2c89ab62630317e51c3d9630c5b32e763bd434c57613f3185a7465a3e50ca1a76d78b897ac64bd9a9dcf49d8bf93c6453535939359f93d97cc6060e71749cd312a40b5e2648449e264ee8741277494c4a4cd5de2cc811ea44b94958590342c32d4344e06630c3a18c6ef15a45cef9e9ea39e328112181a2677a1635c8f8ba56deab166459de39e2e2cca0bbe26242952cc8b85901202691275993d44d965193342b643d4ef93d2443a2652d136595a3bd47191133593d59a630940862c87799df2748c6cc2c4255a2d4beb1c4c5f9ca6c92f174784f184879cc43a425fa27270bf878bb85b2c8c912a30ef3c91972a429a9c444ce63091393a3d3b61))))
(br 76
(br 154
(k 8 14 0x699dc42d86ad29c4fafc49d665f9de3d62e8f93d2fcf51caad1877d5be2627f415556f85aac4f9b252d27455665695e44cf324fa12167993c85c7c66a6399217495acdc93a62728773aa2a44d275f9865799a34caf15f153955a187634ed270f661c4c24a9a4bcc48aa4e729df1f5ac6c45dde8f873303790ead94e62644d5e53c8fab48fafe4e5e5492ac30a7293afcaf7a9491033bc8e398efa78af4f99457bd44f8939169f5f95e752eacc8619e53dbcad6629d05993f3d2e8711742cc8b38cf44f8ee2e91b22ce365268714e89f40c97b4caf11640c976993444e0642e5e9d3289d2bc1dc7126ad455a5e4e95e658a8af25e85a75eab9)
(br 114
(k 7 12 0x237194e88f4dc97c6d8aa72ac938899acef9b88ca074b44d2f8d8a7cdd1b6c879424aabd49bc4c8c879979b689c9d3ab31593c94b43847a3f012765e8994925f416646d8f289a749b937a08591e692564798c8b4a8a821845a6559ab49b95640d274eabca891fa4ade1ed0b2269d4788ccbc47c4d5627e99a1e731844ce274b2966da272725e6e14984d2ca4a332f44e36b5)
(br 139
(k 7 15 0x11640a0cad33442a2ad92668fb4caf0653d55b7d18657dbc668f55a881ad6de8f13d2e97e97a26669130ca1b50a5710a7b1672f6987acf51557ae4194f5455992c915369194088189f2f2fcdba48f51b7491b48155913b79135ca741948569897abcda13f4d4b5190f64f9cf815050227677b4c4e9a657a823da5edba4cdc2ce1e534b36b86d1cf499b845902b5808d3275df1b)
(br 119
(k 7 15 0xf6f50c315e5e3da144393e5388152566c52b497956478e78d88b23c4283ab90e745c6eba49d2f23c97aac6d9a7371171ba48a1b0c93a7c9ba372f0899b7653292f168572e86c4f24e4ba371f20d02b524e8fa5e9ba36a307b8da6e5fb644e5ea8a8573d5133a86de64268faf5332652c915664da15c59075aca1331465022368f8bf53d8a314ca7adf440e5e2f2a7c0cdb93a3e8dd941f5665f9d6929d)
(br 129
(k 8 15 0x36489a744f51944d3ab9156232772cc8ca2e3613b314649e88f2ad1b26d746213aaacc51946e920de2e4ab46cba2e4ab46ccb3d15655637011849d40ad45995e2ac8c8b3aea9240c6d6a38ca4afc55a36b52beaa7513a7191b274b22e459972e327b1ba48b329d02c50a7cf5865c8a75783aa74595742ed244ea925ca06631514e5195e1a66c946811cd6611359906652fd56164811b4aca9f650da5d17d3b8ca5fcc43d8af135c84bda6b92bdc685)
(k 8 12 0x979ce4be16b9226ab10b47c9d4091536cdcb895a898c3879e71b0af7182ae66e793897cccb915b97b8c97cde1e13ae32e4979af37858a32bde64652f1166993a51c2caea970f15ef38dd245bcb90db378589ca62b9798599e6b94de1e2e537274ab8985cc2c5cbcc2bce78f8d3859e6274b925f3787ace929f14666842e9337119ae8c52cc9b9de9240c6d6a2923995640c6c36bd45a95f1522a65568a70ca5915e6d15916b0998a049385fcc537879312bd278dd253adb))))))
(br 64
(br 92
(k 8 15 0x822adf54d4d41950a3db142a8ef52485c8487c5cc389e0af2f41c0cba52517a69032065f22eca12e819744ba06559acf45652f4f4d69086723d0e0c346cce653cc541743d5a9352a9ea61d1f2cd0345d0a10a6b10a871c88510ac3a3f3d10b652686b11e4ba1d8ad313e4f51381915908de23c7b459034d4fa13f3d315158bb341767a9a85d2a84d2428ba3f3d4295146c908d67b23c858aaec25ea72acceaa85d154ae9966a23c7b8a9033bca6c5d0ad9)
(br 78
(k 8 14 0x12744c2077d5352b310b3b088aa4e53accc3989e4658e55195a591ea61887a54db3d867484db21d9645c6f25e90aca2b47b32e6220e4eb516a4ab0cf2314953d4b20920e8cba6a54d3490e5a0881a2e9530855b9496ad45a16b2744cf5b28b532ca33a889c5e9b191461d4955991355b64458fe518b52b487a376f278418fa3c8d2b507928d6665acaf51d4e62ccc20aac322e3e8a343ceab30be3e8ab4bd06b5938551d57709)
(br 98
(k 5 8 0x1615a9a4164d3598db2ae779dd3d0ca695ad2446d2e4a88f539314dd1b34d6719)
(br 86
(k 6 12 0x13d27a8ad8531404396ca7922e9b9c659202a8951555151691b43c93c0cef23669c5c308ca3362a7a96432893c053d5a9ea79b28cd27a599ad24a89014a96a7a8e527ab53d6cb190c2186a22d67b09)
(k 8 13 0x13f36cef2ae633d077b0c54809654567a20693a2b61479279b9e4738db1069e35cc33b9174bc55c7e7a5449e97497d954d7a90b4bce724c49ec29ba7ca6a54f20ca3bc5420c951ddae8fcf4d34913144c4f47cea1668fc6c55a37c114e478a442e6e55897615658dd2487a260e6a725e376127f319ec24594c23aa02185012e996404f612b0345cef44c3ddbd1e2cc8f32c6da2e7b9b8ef40c658f6158692fa5e49c4d560e4cb12e5711f2f166c312a7b0db3be7a6947e371903292ab33c8b32c94126e30c5c7d22c6983627a3e418953c8d2b516655946c322e2cc9b8d875698b234aee92045cf51f8da6eb320220aadb2cd)))))
(br 58
(br 78
(k 8 15 0x27a9092b132432710493d241f9de714c426cf59a9154d6424c47aafcb52bc3e9367b1768f1766d9315f90ecba492423f274c5162bd3153931262951165a9c67211ebb2bc651315f9175d95e95a49a48b96ab29ea21f715055112f989311c887249042ba5e28c7b1c92f248d35972843947273d69223c35104da45c57b94f521e2ccab2bdca7a924694ac64938cb16e625f86757847a9e2e1965f0ca8f5a8de790952fcaf3e931458ded907349d665595e2caaa8e69ca4eb314f93ad4af11ebba4853916b32bcda1cd2711eb52bc47aee4309)
(br 102
(k 7 14 0x1573f1c66722e6d8ab23ce71ee2a36eca9ac6c8ba3ed311e559c658d3f34c933913f45eea46d6a2d4738e6e225e73b1424dd4f5a48c50e48d9252a116b32ecdb190bf5591b23c85539a44a830916b39fa2e2c34145c6f22e6ad90a4a331b2365d23c8b59853c6c45a3d6a79)
(k 8 13 0x49c6125c3ca12388f65714e4b9cc6d976858f6429974911249caf3ccd439c841a509328b332e7a36c852429a9c47b4491307571166448d2e527693d2632ab2264c527a4898a4ea73c8b3848a725e32524599167946402233711162bcef4939453c84d21dc3ca128cacc77a428b8fc6c5f90e448f227e3284849d167942402213494d5219c8a725c89aac8cc6e3e8f14628c51d25213287b32ca33984bad484acc329278ca9c84a8d1e2542bd2b1908fa9caf90c2442519242b534d4e09326e97094c52759893c25195192157d263628c3e91628e12b312ea4a0690abdc6c5)))
(br 52
(br 78
(k 8 16 0x49c728db40cef4acc43bd174a8da90d843bd2a909c490c2447c394ab643966e7a90389a2a394c51ca81d063216443c796d93f4bd0f818bb77a56624c4b516b9922b719c8a72bc652d410e6dc9d2facaea23d1f3cb945f9965dbd44ecaf9b8618c88f165ea45e3e36d0398a5692139899eb55115aca723d6924ed1330c474317e5da3c2bdca3292a8a9ea30e265916a8a959426aa9c9555d6931f90df457949164af6283bc856a16b2111e2cd262a4c4a4df5552d4ab206af728b47a8da23341728e5194f5454b245c97a3eb1a9ec32bc40d0e27d7e6d91f3cc9c77a3f09a4d944a9491591e4b53155598a269581887a562e13ebf226af17eab729555253d44ca4c7e434d)
(br 102
(k 6 12 0x13f4cd4f40d21242c30dba4a4261115256371714946636b51c62ed1e9f26e292db26f174863630c81b151ea70da29c8323db64f8f545516185014548ca43950e78ba0690d352aab)
(k 8 15 0x6f5647ac65092421869240461a08186422269385428ef45c37a2ed91033794e8bc0453a2485a6e909852a1e52121490b943091295aa949504d32edeb7d098b8cab13437b6404a4261262a4c05ca1b681abe2a2d29e538c235a6107956602c3728c32146199515818c3778e52273723c93c6e2f650620ee9f2bc79a5dca1cc3bcbaa6cf4890e6610bb154a8f30ba650a7459ce422b2894649ea2b7111247e7a04d246590644b943d49a0aae522c2d5351230a2a1754d9ec848c89ca928c97485d367a44d0b47d4d448c21762a95558af196248af29cbe8798c539128a8efa49ca909dc5794e8b0490be87c64c2465499e949535128aa5636b510969839a551b5a847b4d4e1172740d3746d5ec5)))
(br 46
(br 102
(k 6 12 0x87d24a79367acd461c8487c5c4d556498c636c0ca4a728cb6c484be359354851e207490b54557e7a937353e91338c89a3d86464b916b3723e2e43c8cc0d4e9f020c54656c89f26c5fa9cf28b)
(k 8 14 0x13e3da552f1573bcca42dea9eaac819de3d62e3bd170d90345cef41a3e8f26253d3b4c70e254ef8fc6c478f52bd494866e2ac8f157494d4933908f7a89fa888f1249a3bc9f4867b092964064e8a8e62bcae27645c0c438dea74785266284a9caf8d9e430a0223c9ba26a792479b2a624bcb2a033711644e028facaa223d1bb89011845591e47e36394a8db2cccb1de81a3cab46e93190f6278da2d52e1b49749d1b539364d49a95e525214d526b515950d2d4391b55926a711b34d563d8bb49c5c7d5992115e5dd2424e7a32cd47793c42887329645595e2d4555398c0b655a9d0a6d81843e7b031035f9518c91f9ed249ec8490aaa552929095e65085d25215a94ef50d9154656194e2bcfa194390cb6554481a1e858d727a3f3d5acd53eb9))
(br 154
(k 7 13 0x2ed1e3648952636559bc98a72255126104fa3e62156952bc9395ec0de5121dc7d224af29e3ccc6922248f9cad447e4e13eb59887d1bdea4c5171f46f22e458de590ab7a9269249caf3d493a262adeb79525121bdb244cf59ca749b8356ca72cd1163785f955153e89f1dd6a3bc558df175689f45c6f13e8b3382aa7c6f17e7d22c5fc5d1eb9)
(br 178
(k 8 12 0x2d48530c5ca1c8da4cab10e499573f23e216b52764e13af31ea8fc2d0f2125ac4e7e9f15a5c93d0db134e91918637d3c5195f3362853ebaa4cf5135aa2a2250b0323296a72aa89f0dead274b223c5a9ea8aae51bae88f172c519a85454f53688d9a66b13a69afc4993e7aa2a79a4c5c22a7a9bc6145d5a1f46142436a92f54553a21244a8d8a0ce42d24249135d5abbc42546579191bcd6984a0c5d5a29279225095a909225412a210f272bcf5a0c648d90997a6e8f89f1e48713ebf93d253ae5)
(br 22
(k 7 12 0x5ca74a32bc224794264220277dd585a4ad43b8da8b83da166f184b56d8b545830a74b577c542db515683e91f6d4e89d2c8f21855d2629d6c93184b94146594858a0f244c856a0efae88f36ae4d98a91916a4ec24d972e5418898b6cef0f393a0631a484e9e5091de3b916899083bc31a48894e4a0c2642b5aa8a09649da5ee2b0aac8efbad258a1b55d4862a404612d4c5232524b247a75cb7d)
(k 8 16 0x7a8956698b1913ad915e5a86d4ec242c8f511f1536ae426a0211f033bd01364893784ac64d9224c2224308df3746c8f8b90f4fd2126f511278cd0430a134928230861ba8792272a9514144a120f71743cefa4bd490961524897288922f497a8590de79116894ad548fa622bcf24c673154e832c05511843d8de9d12aa8aaa4de424c498a3c90cdeb22549d11e4e936927903ba9e4998ce44793a24c9d26c242749513490a14f61dc8b57549254efa08931de4aaae5e2ae16895a8b7961a0a630922e378ef1dfad5648ddd612274631ec6f24d2423e0630a2e37c6445d3e5a95e896285452b1909a369e4d910a5aa2b396695745c3be627aaaa1962b5d0ca5922a6d18d2693a44aeac2aaa4bd177a88762d25737d))))))))))
(br 92
(br 82
(br 108
(k 8 16 0x59d3fc5906afa673d0f294a721a458d33539a64cf0ab28a2799e93d52c69a692f0d3131de39a9610645cf6067918dc42ed1b22f5b9e8a7a8698e549edd65e8994f0d62e94fb2995bacf410a1c4ce7ab2aeb2f25a53eeb13b8917267032133f4dc9cc4f0a592868fa9616110a14b756c5696f4b26c4fcee7a57c831767995a5bd2c91a96593588b20632912428850e4ccb7dd65e30c8bdbc9eaa399586275d13f9ea2644c84a1cce3bd175b91e2ecf318645a2e55e9e411ae5711684d7c81ccd0a8116353d3b1864fcc67a0e75398731a590b296c3898c345c8fcce5f35)
(br 78
(k 8 17 0x206872729e909b2cbc9ca9a9ec4c5967aa68a22cd4347c827920627246e0671214b73c90f27cbb9789f2ee263127e25f3d25f4310f3144e0622e2e2ecc71168dcfc21d2d4cd2f46e7aa192f21e624ce270311b3ca2717b89643b9652fcf2144b38850e13e5dcb5294c539978afa6e9693cd389c344ed1b818f54296e263035f846e8e5dd949c93ea3bd45998e4fa8e5ddd65e3bd0310a211050f492065d9ea98a4e14cb70a64f6065913b9e8b7a5dc4f210421438bb27e2643c9f0cebb9792f1a7139ccd4224692469b9c57623c859c53e13f5f28689d2d234dde6226f54d67321)
(br 93
(k 8 14 0x21418a728497ca4a729a9248b15a424b5164ad388fa13790a5f573d50b5109220917b69036990345d5d52485c86ae27248535d49244397c47dde9aa075143c9793f3b388c345c8b073498fe4593c81a2ea49374b643573489f23e27c849dc4c11684d7d49429ac3791684a1d033d0f35a840cbcaa1c46910e8169939486da26b4b4f479a172124297d4539abca4458550fa6722c63a061550245e0c9e544a4ce445c86da18c8122da62fc8713e4925f5118e4fce46ba1a8fc86ae89)
(k 8 14 0x25c8523ea18c62cab44bd0b470a745cc7030e619d0f3f8731fc412a89721cf245ca8c0d0a810aea072f87889d9487cbe72b3216a58a5a14b73c8f330d0b9090e8b272968a70d24f34e921c66a1e4635654b4828526443c9eab9a67125e9093f525211e846a240c4b88b20e06d71066bd1c4588b9094381966f3103664ca40cf342eae4cd0353a7ca592fa4a6a2ce2e52d3b22e064ec8b42d3f0f22e40d17ae903146921a4791c643399e88198c7711e8110b90a2d121334fbcc6b9e622d3f0b14959a2e9ac3e52b52264ee062147f25c8f10a47b0c4b90ee308b9334327e9acc67a94a6d5a38d131c64d9170b40d3e2929aa4e57646e327671c4ca5a77039c8894a420535a1a062d51715d5f23f493c94346cbb3d27a94912525352e8695c50335d2c2ba164fa1c52531598a4c2c9bb390ba19359bcbe1ec7))))
(br 76
(br 102
(k 7 13 0x10b1e685d5ca71368795185c548f86beb56579a265448b85cd493a921171f5262a51d0f20d0a9a93526e3626c8b85a26c71a6102d389c5c1031b3992e3f90b458815a90b2d66a0da40916f344c799070b42c345967a0b2389033d27b3118e459034962a2a4bd494c50a1f44914798e066a48d3545491a16a303)
(br 137
(k 7 14 0x10345c42a2e81967392b42062e59a0c1ae41c0c9ac5d0d3b886a6b393cd665750d4d53e18a44d9cc0a133b13e86d4502b50d124ea3c0cb343432d2cb6272569064fc0c27e6a86c9cf610a9ac0e7624e9f858ad1a286966f38da74a593652d39a38655694b26d061953ec71362b86534856c0cd73ccf64e4ad35e5e136651ed3eaf)
(br 95
(k 6 9 0x1172630322c98a328ba1a7793e43cef34d0b0ca879061c4654fc0d16b5098c0c4c6065ba5841a7cd1858ef346364e49f13f0f38c30e728793f0342d169d)
(br 151
(k 8 12 0xc727499acca3a722ce1ed31af1b16677a868684193fb11253998c0c1dc7b599364f8b525cd3419af0b16a24aa29ccd420c923290f20d0a9a94720659a6b3920da6214f54d55e40c2da36859148da17493328489fa8a049ccd56a5d09220d0a204770e66b90341a72b32069f5a92338d03579ac4e89d9aa2a53cd75a90a0da4e90ac71a657acc9f13a42c0ea21670f07a68a7c5a9a68335c9213a57c8c165de59b4cb39c6a7c0e7231c6998e57ace1287)
(k 8 15 0x5c418d24a492441a14650cb350f3116ca206851b58685b4c3bd0aa585b216064ed0b0329caa37122827d2c8540c2da168d86509545021250954539a49516a5559aad4349ce4fabc8a9172491740d0a4ec45c8b7132a48d1bb2d7477a2e81a048fa37490495467698cd56a38d2340d5e4d46d10679a14428ef229034091927d1740cefa49173bd8112551ae9319aad6966b2862bcc338e3e15e4ebce4e3cc87b0ce791856a1ec7274d385898ad4854560634c8f89fb0e4685b1c87a4685a7c87a365c5194e483639a657acc2d49dc08512491fa8cd442b4446d0ba79ae9d827906b5274851253998c0e7a21ec73bc91a4f5d40c8f8b2868f51b50d289248198a4356a4292947e2b510c338e3e93871a1ec339e464560739ac8ef4d43fb4442c0c525662cdde9aa06b520640c3224aa240e72c71e641b4e9687)))))
(br 64
(br 102
(k 7 12 0x1ed0b11743cf62670f978d72066939d5645d5a9320639d562670345d5a8f1132acb79087753e1a8ba5c20cf38694f37a121070b4589ba870f8ba6c25d277991f918a1cf6064f62658d3f18a9ad44908f2a8ad6665453d27ab55961240d49434b2a2aa8cd4fa23c671ec3dc2ce3106479c7034592344c89c0e2e9f)
(br 93
(k 7 13 0x2e95a8f242438e75583f97566932a2948b1a5a90aa35708a7b9ea7c2764f909518990e1df512ea5c4b95113e5e21b51898a8cbc4faa313aa95421c6b228fa43c9ed45292e9b213e25d334d914da5452f12e4bd134f9365d2acd415a3693e420fa36a7c9b3586d43c544d89326e2616c9711eab1092d92e69a6cba0b69b3589325c84a6d0e85)
(br 108
(k 6 9 0x9f3cd5497a262a89b27c972284f9264b914ba24c972ac9b32cd49aa7a4f425c8ab2d54da3ec544992ea388b26e9325c9b8783da4c9726de685)
(k 8 14 0x15a8f103439034493d2166b4848745a9c21679d2d1642d2f44c798fe5d13d4a4e68a9e6661e729242c510e3cc564e0f23facc9fa6a9bbce1e485650aa58d2d9d859d0e1e45cf4458f31581a7c0f68b7985f09f4d67a44a2b3b22e0608545692b3167174d50387a4c19c8abcc831e620e168193e4251c833cc9d93e263cc46e428498a94ced0f0f3909df512e91320d0e971035392e22c8924c9b878a3c0c34a1661c849726de6224930f25ba5c9b41889c5c398fe36c8490903479e55ad3206286158ae11c6b50cda50d174d6929b0f226d0e8f5685c5199e88ccf5514a4f22250e344a745d0997a6ca592f539369312f2e90e3ca5e1e2a297d0d2338ce71371314f034189ad0ca590922e3ee30f3230a1c7c8f619094d88745c2c1e487a7885a9d17a1c0c35a1681c4d3ec7))))
(br 46
(br 68
(k 6 12 0x25c212aaa6b3b2067b579b20aa3dcd4f55da7c8186327c208e26d8b9a227cd11b54984aac9a86d69849c3c81a0d8e1ed5ea721e6989f5782acd4f5215769b)
(k 8 15 0x9b0b245ee231e922108a71126d109f29d8e6992e1ed5ef51a6578afa890b34caf7ad54668669a68710679a1e9323d4e29c8bb344bc8a2ab653e43c8322ecd25cd34d868a4c9f2369726d5f351a23ccc327640cf685a0c859fd3e42c7b206a74789f206831670f13ef349ad4a4a1a819de1e66bc0c822bda210d3d8de7731c579566d1de112067798e214b835c491a462ab4784b956ef10343d4e43d5ec71861e84230c1baaa7b188c325e1ee42310634943477a063662e56cf34ce922274f869148230d331b3172c87b46cf2b30f338d6657b4526216833cc45d8e2bc4d6893359c3d36850d92d43d956af21c55a165d9fd3e19c9aaec1dd7669aaca7478770b581a1e5d8fe9f0b63faccac8b327cd1978e389abcab4980b25338e6a9f26a40d173b9de2126a779c52e7d))
(br 52
(br 166
(k 7 10 0x4850d1b25dbbc4d89b579213354ec71b2d113e4987b2dcca18f2912e4db650a669e42ac93908ab9c90d3bcc71b2d142842c84ca62a24a4889869a242889328ef629f431d172733fb8a9221cbf13f138684fa72524c722d0b550ce3d91f38ad6429d)
(br 178
(k 7 14 0x19b490a726d0a4ecf43e93b2d06d4493d13cbf44ccd4289f3e8bf44d3bb11852c8c5214daaea1a4b5132bb4b17e89cf4cd18e044493a29d374cd2f4a50a8ab642ee92868f327abb4284399b494b4fa491715253a61d4e5256a1b549b5aba44e2e4f92314ee344d8e50c2d6b33d4649998a5ac4e073911342d8e10a58d6b3d16b1944e0615b0342c27d6af368a1a79)
(br 190
(k 7 10 0x6d1297aaaa4e5558a9e45bd33263556c8ef3d4b5948a4a4c8f26d8a2966b23f2114e57936871a2798aa141de9fcc48996b39b883cc54da2d49fd548aac2aaaecb0aaa9f113aa96b3990975314bcd54a198a98a3eb5a4a742b44f976aea92f517685137a5a929fd56424348988baaa1455a26b53167289)
(br 34
(k 8 16 0x11318f4fbcb124cee33d2bb2914e4dce468d245c672a4929226bab527a3e912c527aa487d0a279aec54b68a71e4899ea92f50625c58945468cc5b2575494367227a8aa147aa2489939a7a76423d4b5144411b2d13cd542eca7de4a7dc67ab0a9257441a4268a9210a3cdc549c2cf56a628a72bc90a6ca4ada146ba79121b693da4a762a18e459a2851e4aea25ebad29eababe1e49d8a8d15a98a7a86b9124ec8479b68d91e521604276421ecf2b5314f5b88b89a33d1ea8ac86c24543cb128cad4f522b29486ba0fad1574c50853cad6626044bd0ad9179585a21eee2790f3310894293a07244a149dd4c86ab95)
(k 7 10 0x1a2711162c831368b52aca723e422d44c6aad92c31568a146c9f436a1a2155527c2163e47aaabb90a744e912206909a279121d8a762a242892756a242a496a487629d15a479a2790e790a25ea1e44ec54c50891e61a6889d90ad43c85dc853a13b2144bd72a2d)))))
(br 68
(k 6 9 0x9f09f3d4ca24cab5ad745a9ea32b4449956275ea2d4ca1ac8762d245a98b0d09f5689d89f899144f9548bbd53a13e4517e5b91e553e8d909f26c926c884cb35)
(k 8 15 0xef3449f26c20c874d86b21d1e6d0f35a8a888ab289e42d033dad422c7fab89e1fcf6f508ab2c541fc935aa2e45cd53e0f640e2a36a7c3b9e66c98e69ab51e0da56bd44cd5a27c553d4db3508f36c5536790d347827b4426e2e3789f9991447ad66a2ea1cd4b49efab2d2437cd5ea12631c0c3dbbc9f8a8f5555151a28a98a5925e89845afd134f92637cd489c34e220c13f654d5ea8a9e44787b1bc9f4189f3fc4c22dea6286f0fed122e2a8736868a6a818ad27dde38cef8f9064da1c3f916bf126438fe207651153541c4cca9d0833d857a0c7f3887110e7b17eab4588aa6a7115e7b4982fc6f24e6a7104f8990d3bd0e7b2dd3a455350f66997f131a68a9e44ea1d1e7d)))))))
(br 68
(br 132
(br 86
(k 7 13 0x272551b4525cb5513e77a144289af509a42ad42fe52a0a9220843a3c9f276429e91431cef7a8ef5a8b4579495a9ea99049d4449c848a1ae450f4639de2d5a8909de44d8e2d146457aa04aa8b55569238c6393f552d6424846d409d420485ca63ea791f23e26226c723eef27c819ea5aa5)
(br 82
(k 7 15 0x1174fcef21e9fa2e59159c293363569564924cd3ab094d949131a653aaf1f2eb2fa89131c74d9cb944be529c9512c3414e626a788db1e7b5d23e8b93e42d1b6391b276bb77d24898b72263ea3ebb358b72ed0e176e5176ef51a042ee3646d136991b739134f61721)
(br 78
(k 7 10 0x43d3457957391ca6d15547c8f5d871d553f210e636e6647dc7491764f8f51b671d55a254539272a8914a8d9555729731771b51cb2bbe92511565556a47d5e3691b42ce3a4a645d83eaedca09e518d243c7c779f56a2d4ab2ddea81)
(k 8 13 0x11eab156394db3d8db3bd0ea310e5595e9327eb0aa29c93d68863cf463a2f371a66dbbe9225c4594e5192ed721c73abe42751b62bd262369323f3323663c4d2e4854e69023ed790ccc8fa0c931216bc4d2e07527c84db21d4e10f3be3e359cc4a63e47a1c99a26d711b779f5468115e328b73a90a252db20ca695522951328eae50a38d8db31e17490d68f8be42d136b8ef36d0e815aa6457a1e45cef4193e5654f47d65133899de2be3f5118f4fd37558ef5191357ce5ca1caa31caaf2c8691d4b718e9f9138babcda13e450855797425d6a25c6ba8d6e579d64218f0b45c46d2f1f21e85cf4a5a76718a3146d78dbbe92c5))))
(br 104
(k 7 11 0xf328c34a9c1f43ea05461a4434d28725e349f52f130a72acd240bd41d4419a60687abc43d3e1ad3643855abc872e84391d1f408ab226870bb238d69b08d9c71335a3eaf3490b16e57a868fcdc35a868fa16ab7aa5426c57a1caa1771323eaf3e83793e43aecaf2adea0bb43c9c5d96b133d5029d0ab4d89b8997e0ce96a37133d56e2731346c348b4cd48fa47393eb8c71c3c5387b89c0d5e99)
(br 108
(k 7 13 0x20c40cdc81a6a8bc6c53b1c4cca32157665aac44d3b779414be2eb71139b9178d8e755abc93897b948f9d4838994e44d275f90b43c53e3691a26ef45c85c356e43cf309b9b98e8ba1a97a823dc4d5e992664c8289323aaac3aa3dae44c9398e47a3624f359bed4638c79a8b46b8d6226c7a191f615289929d0e0e663cdc8bc6d5ead24e296263cd0f2723992e79c4d5e9d)
(br 76
(br 86
(k 6 10 0x9d6dce44789d5bbd423c77a2eb711e8fb1ce6106c727438a5d0f1312ed7055c4d8ea50d39ba3e36c35ce61ada649cdd1b0b28fa762650c872552f1262dc4d1f1adc6af)
(k 8 13 0x28c46d46102349cc409f626226d331d36ab0ef43546b70611de86adc77afd466990f25e4390f215472710b4be8686a8e808ab9cc4d8e11f8da548b1dc1888a349ce1ad3b26eab97b94798955593d459241de5e1ad1b89a155ea518e4dcc7b4965506324b479a0640e16d710d858f642c7b4390b6bc4c1a72f1ee268fabeb2216d721642e5f3b1e68588b31ccaaba83272364368234e5e434c785c4d4a20cb70e69723685aac93a1c5fa948da06798ee8fabcae84f34c7b195ca184316b252ce61a2bd2b1334832b94db45c329b636d2334dde8bcdc8ba263bd0e8f14d859b68bca5eab525e4e52f2fcac8d25294e5b97e87939271dce347d5e25cab2dc3496e5fa1c5b97e7d1ca419e69ca94a3a36104714babe264e529195492049aa2eb728e4babdea9d))
(k 8 13 0x20645a8c930fa7aaac9495e43887209ea951515a53986872abb694646be04aa5246bb96b21dc8b3e9d43d90e28ca725dae5a4a8b5cb4aa313ac8d72bf133e92945cc77aa0442976558af5388593ca755c89b1c8dc0c4a55156549859394a5595265f0d5a88b40cc710331c1b6d041c0d6a5798e651035d98e57841a1d2f2fd6b571035a91b5798ea7a791b39c8d9770f15663a37038b89f127b3a7ec745c9fa068ba54ba852cbf93d949ba5f75b491724ec730d243096ab2c345d4c2a49659ccd682a50e37a8bf938f55051706fa0a2f673588722ef52bc8ba943796a32e2e6b14a579c65391e8626a52a4e57a9d178f83a94145ca240bd4872951ead)))))
(br 76
(br 78
(br 137
(k 8 16 0x40d270ad3cd8697dbce316a5995f0d13571a0638d376987993c618ae3490a4f995412dd2c1a73925d0361a822b4b694a629eb395565e13c974f8694bc9f2584b9e651b0c695049c8f556aab2f1de79a069f2dcec49cae1fd8615b279793e27cad6987712e9f71857504c31ca4195b2f0fa3492798a7e06ab0af2ccfa4d5ca11f03a39091a531568c1adb65504c379c6c5595a2ad8a45d3720679c9d6640cf35a93545c3bc0cf3579ec12e835a91b49d664bd6e2acb73e91b4c4a18b298ab55e23c4115a59272714c4d20ed3f504569a4409a29f1ed0edb12f4dd4b278c234ca326f333993331d0a554e53cd2e283553ce4f0b)
(br 132
(k 7 13 0x4cc59c6d2313f0b1294de1e91a3623ee73bd8627b1b31cc3858729df4b4f5c6790f54f61e53d3d858e527cc77191b77a8c27cef45ee2215274e48dbbc99a7d17a4afc8f8a39b93e639de8722e555de1b54910e819e85910baad247aa0662db)
(br 87
(k 7 11 0x1313d8f39d9e43da772f262db25f1b1033d8f39d92f8d91746db6a70fe4284fcc4fa25f3125f1b5191b13168a6a86e55473c898b6d1b29c9da3698ab50ee31b65990f9b83c90e2ae5f31719dc4394627d0d7989f4bd1b2adc71f)
(br 82
(k 7 10 0x1dc4090a5f98a395033bc813e877c9d06a30eea385b87a72206ab4ed0b4197e4e48351cbc718e340c328e34b2d8949c6c31c681cbe764ed3149e3626a86e4441d243acc471859e44e65e4bd0b989ea22e4e87)
(br 122
(k 8 13 0x50439a9e9cd248bca4a4a637517e5996f3d1992c902688e52aa98dc494a04d10ae544b92347d1724f699489fdc48121ed19892745e821e5815e6aa0b399c3d27087ace666dc5e937d0f24391f518ef45cd12537121e8ba4f495f88323d7128647d2447d06815a955524ab0db39a4ee30ef93916519a640ca5664bcb324697a4edb3bd175bd9451a5e6d956718a32f8fa29e93d24a7a4e7d17d7e4bd0b5b9d44a4fa4bce649c8597c875f88bafd2f21ca3618a7c2c85cbd6f35)
(k 8 16 0x8fa1d3b216438ef51d3c4391f3c90d97879173becbca39d97328d0ba78794bca33148bc545b6d0b338e7a3ce3240dde5263e40e1a3144d23e85ca8ef0ca62c649ca2b1fbe8871e69a1465faacbe9573b13d47ecb0b15647e174d0cd64a78a7afe5e464f2438ef10f1f519f42aca77788522cef53d7e13956944614383ed25193c9a43bd3d5d62a169204d1aaa14566069f9df1510286ad72a20679cfc9cbbc8aaaa5914f8a8aca16aad10f24394681139aad26fa10286ad468939a4d569a13d53966aa95a7923e778ad3c90f2f11f8591f40ee622e7ebf28e6b311065393b7791f16aad9499ddf45ad345698e262ad94a3671d2c194b58c93598cbcf242cd121e9cd250d263355f887a9d4623262a9c47ad4b7131b3a5e194b5456b24568696ab46d90645afd0f27))))))
(br 104
(k 8 14 0x1371b13681c3489cdc7f0a72cd36868932fcb39b8808eab324eb772a144c53621cb72adca8b0b772a5c9a8b32ac7793e5e1b4596b29899535214f247c69157314a90f2b44bd665bc9d0e1a55953c77a1e4be173b0954bdc64de1687c9c77853a7e160e6a72dcb387cc5364c4b72061fe16ab216b389b1c42d1b4354e43cf38f9de0f26ca6a8a88a9e48b42c9d0e17e5996e7d1cc4dd665ba1e2616c731ac9522a5d0b479a1e4a9cb5912744d6e6197e7d12b314d84da265fcddeaa309caac98cde26554ad8d8c35052f09bce5272165e4dd3e4d683130de117274e47925e85acc8c3eab25553598c7dc62b7272aa9acc491b1c6dcdc9d95d2149798c6e1e1a5652aaa3a9f411572f1c686a36b321a4c636a712a42885b2a7a5047b3ac4e06af)
(br 86
(br 87
(k 7 12 0x14e4dd0d1f44c24e97ced0e3a8c736c4fcd5033c86b26cfee306f25e4e918d727691c7e1e739238b89da1c9a9e47f71ca48184389e39a2ab340e7a2cd039793138caaa634f283436d83d9bc5b2069789c6c56d336d8a4a7e9ab6e361aedb2ce2e738978fee52368fd2535719174d53f1512c96698b6c3996649b5c9ab8e2737)
(br 75
(k 7 12 0x31d1722a9ab6c5a93742ce713424465313485939bd45a97ed72941d4799a8797283d334b24103c8da738994a44c791a46d43c044d517669355a847ce713424a5639c4398413d5311ea6989835a267384855cbd135283bad5ae61)
(br 99
(k 8 16 0x1a49dd65310e63f8d21fe62950ca208e523e41ac8d221f354666279041d0e7a9ba3e4dd1fc293747d6a46c8fd453f8a91f36c39b8c8fa0cea26f3111e41d0c85c7e6acd26e8c937aa89fa36cd1c7272173b19a398fe23a183ccec3cc9d660cb2736ccd4791b455554d6629b0f643d039d9034bd4b8d9430e71f85841d0d3747d9a1e47f4d86d11e8f9e42b9cc7f93a1c4790e40c93c2c4f103a8a7ecd21ce62869b1dc42e764664eb347c42d0327a96e56ce9aa33313c893d0c8f1c73134cfea516a2464f978b5194752629ea5aa53c92f2d4652950f091062b28494a66e4452eb2254d252c043499a52c651e139d48e28cd453d34c1bd4b0324f0b598754f4368c266d44b252d4725a9ea94b5555359882dd2d1b2ac698876196655c2e3f13)
(k 8 14 0x4dc8790f6b9294de4e4ce2759073938899ce6687bd493a269b84ac9e5230d2744e366921ea493f4f889c6db646e0630d139acc4526a2546aa96877a2e815267b0911e94a36348db166989862cd17849ac2d66e8b9175bc4ce61cd131174d6528db0c194e63ac249b09796d6640a94f213ef54c5090d698903479c68da6f133fb4c3cd0b949562ae6e46c699158da1e6d21e8d9e44fe6627f37878932ac3aa2a8f8d9cdb61cc7f0938dc3c293374fd2f8da4e87b6c8f8fe99a4e4a49fcde1e9f9a87f23c6dca48791369cdc848f2505499bc6e2e4653144c89a331b131a1a26ab24e4ee7a89a62e381b348188793e8ba06cd3989a9ca99c6c399a7370e298ca4f245cbf2dcfed9))))
(br 82
(br 160
(k 8 14 0x5bce316b0d1373d5190ee7aa32719ae5e2cc8326d462bc459849d95f513652a3645b96a6143b9444d562670344e1a33445ad4972bc978bf4667ea7a8e361cea32cd3342d139bb5c63a4e91861a4f2377a2e46d2349dc629693bbcd7898c72d491a7aaf81d1c519353947a194711d56a49d8d4f52d42851a54e525b3510338c71c6eea1971b49102a4acaa6adb193084296b0d4fd350c231d0b03a88a321c49d6631d1b61a049514385cd5b301063b8e468b8e3898c738e0739)
(br 133
(k 8 17 0x11fa59e48fcbca35749fd35512028fd252d2921dc4aa2d3f9b94d545498fadc2ad0647ad49b93738ea24bd4d5765226e5a43cf3404ab27b1b21f379f839cbc8b26eb526e8da8c87b4e92b324e9d8778fa8625e8fd452d8989ed9d3f26261d26020a64f65eb312f5991677254574ca5749e9b0d25265e4aa9e1ec712fa4a9ea1863d246bd746bd352d98829e1ec79ec0c2ae3ad652f939599da261466118e852a2b580898b349725a9b90ea325ab579822ccaabad4cd6b851b0cc711eb5b1c34979ea2550322cc71885ab94c711e8b2d93725faf18e6516a4b98f5729cee4dd1f15701136a7cc5b335)
(br 151
(k 7 12 0x38c86a6e71923ad9ac31d3540dc69b8e335863b8d032dd2c8b8d310723778973bcd3898af718278ca69c4c71c9c41a733181aac38cea4d493d25ca4f55138e0215d59cc61e28cc32cdaf1b0d389835d671b31c59cde1e2a2e558c837793d8195120d0122681ce5c73b03990b0f63821d670f20da64fcef4d5b24353521ec73bd469b)
(br 115
(k 7 13 0x22e8fa4e91923adc34e34dc1470d4deb64de965b23e15e9fcc527819c640e66ab27277a3e479563bd03718e33cc98c8e1a3cce312a4798b239ba2c3ce4e21e3ab1ca391a6c5b5ae35c9bb36c6848d70bfa3d248ccb64e35e631b)
(k 8 14 0xe331d3721a40e965b119868e3436d64a4e34de966b0e579a1e7798e9b8c5718cd86a2c38e1e798ef91a269b19a2fc59cf5ae52cbf3364e84859bcd0135e271b12771a26819039ca0240d136ba1e24ee340d1324e89a073924e53dc701226d72070fb295c3593644d032076f5584d64ef31194f5670f11769946ef9492751ca39a7132730311610a38d0d370f6389514e7944d493bd350f289a7280a1ec771889b94899c7012929aa7ef325ad70cd28d3fa188b8f9af0f8d9335a5194b42490b6d2064fd1f798c77793c5a8926529e1ac30b5a5a268b8ab38e0622e1a2d5de4f513638e54348fb8c4dc6cd31a7131c663c0eee0e657a55132371711e55c0c4a5a65abbc1cd2a44d1ec722666c358669)))))
(br 108
(br 87
(k 5 8 0xa34dc8d1b45c46d294de7a46d370f236f31361dd3d6b9e713)
(br 91
(k 6 10 0x1132266909ec6dae84a4e1de691de5789d9435d23778c789a2f411655553589a2e26e1f2f0d749e6e8f8873967e4c66a22698a6c8f6386d2ca651d4b2a153524eae927a7d561b0b)
(br 95
(k 6 10 0x7523d290c45391594a6e452623e93e2ab1b819de1fe2e951514a445ce5654294727d653a880a8c7f22cb7a07754a8939d493a56ab0d24e1469522c9f6688b21aa32aca727e6335)
(k 8 15 0x14b26e951866bcf51310d6192f938791ce26194899d51516db49ea3e9da4e26e2629b278684dcec439372735e5225a63a1f2744e6f59069cdc456db1b22b293c91b24e89cdd29429f446d36a7a7a4dcc72264d9d6ea12a9b8a91b4deaa136790c344c9b3c9a67314f619368b9acc450565328811c5313a9314a498cdd0b09084dccca2726bc9c9bc4c9ba6309a787524f0135cf34e5364de7a2269526d86a31354f5319489ec0d354fd178d8328ef038688db5d310caa7c9c98c25662968d9314dc3c66c0d8ea71ce77a1689881a26c30d284e14ca47c42c4c89b1c4265e89accee12b0b13749ce642c4d364fd034d444e8698a3ec71ae89a6284ace7aab))))
(br 102
(br 79
(k 8 15 0x81b0cc728c465061a52a1747547ad442e529b95681a2e38cab4de6a19c8b86afc43d036187362841b8d1963a9c9a9ea3f9a64ec6b4a81f4ea490ea290d69897536af10b9fa2e8190342e6a45c279a63dc4ede44efa2d4bf116ab47897c0c5f95f3571879a1f3f45c8fa1e8bcd6521133597598cfd1716a57cd66e11f5596b73106c3227470b54d4f331638c4b2abaa09299e8b9a8e3d5c66a4cc81cbd1fa893f31d174345a97f359c894cf49ac7c7198f132829aa730dc88af116bf2c8c74344adf42ca1a5d27a8a95d94cd6622fa22a56325111e4a7224dd1fa493747d13988c35191347c9ee448fd244fd8a44d8663cc55681)
(k 8 15 0x2168993387cdc98a6ea7a271b29c5052f8daac465318da86254779ba26b51378da2646de626c3da5f3787abc899272ca71c4e7238d13a388326c46e929fa9e1ec7282979414bd6e20d6a11b87b0c8d93d4c627412368fa1f2f12946d6e43d46539570b4a88fc3d8f35055936731cea38d8972a294cce1650551898a7c6c4993645cfc4dccca7ad453e369998329e5fd067ea31294a8ee4dabde642d1318e519135a94f63146f3418a8c6d2310a418af3ab8c5a89b57bcc48e8298c4e8e47d13226b509aa89136296b851e7359cc341ed2f3a8b2699ce25e2be83330d297a833f49c458e6a1c6c55927136ba8e31c8d9a73787c5c8688db5cf325e83478bf518419c64f68747558c73147518f0f10f51d8e8335d4e12b47236d707535e8f1307535e8e87a9d5f03))
(br 90
(br 132
(k 7 11 0x214651047792e545ae419374a672712a2d4b222a33746c9bca489a3ce2e50a5d965263a36aaa9e98dc442dae59a3e12e7729693ace3646d1e46d0b6393334c639670b9bd249491f0368fa154b49d6649cc727a98ca50621d2725d1e81)
(br 122
(k 6 9 0x44d174ed0b1de6d9274ce2e24699c5ca0c4efa3bd4344edeab1495f8c0cf5154a8ab4fcef45d1f371ca20c8f4f9275993348dce5354913e1ccc359cfc6bb6e1627cd736e2f29)
(br 152
(k 8 15 0x53c9f39c47d234193eef29e8f90621a9ad9c8b4ed3f0b11959a3e26ab394a370f2024661e23f0b4f9064053951c8d91ebf4664e872b6939b64652f9da6608b2de9ea6c9d3385886c2d1e55899c2e6e43c99c2e5246455a7aa1a9a4f6b642cc34be9e6525f572ea2deba4d6f22fd4fa4a3256cb7b4d044f70e34a3e7b8db5c308ea21e0262caaa725348c4f9b6d2b5c9aa1a63a46c3b991b4dd7e8c8ab46c9fa3e43986c79ec4c8988da52d723694ace7a46d1fa7a32af)
(k 8 16 0xd74ec99a8285c4d27276a795e5050b89a4ec70575050b39dae57cdc4ed8e55863a2f1f949955361a1ca5fa1e4e1b73f252790eea7b952d6b90108163adf5d434e58986b9dd5e47c6da6685b5c6b8e7132bc4ee7a8c88e4be868f95e47e4e4bd0b89b1c979139392f42dae57cdc19602a8b2a4bc732bcea42d51a6c348253d192fc25e163d83bc2c7b39c4c4b52f3aa02a891e19477465562fc93ace6e94b5c35aba3babc5b5910da79067789ed8c4a5073b2174f8f93f4cc79a173714fbc8e28c93d257531b21645d86255e7292662553b8daadae4bc83254bf11947d0d4190d46d7ec3106879390326e8fa555e4dc72aac5f8ef1b25aa087513461d48c5acc34398c746e7a13cbcd051930a562669))))
(k 8 14 0x1295647d4249da4e194e326e2684aac21e4e4da2646d0f84acc4993625e8793a12b712743a124255642ca5a6c93a1d095ba2c29337849095390944d564a4ab2629b09b27c8155967131ca2ccb24dd651d693094282062684aacfe1570945b4c4296e2ccab29c87a173b10b5596e53cc5364c56b504b5a2e97a8285a6ca790e4dacc439315054f39ade26134752ccab29e12c7040a1b13425565396e9707321e261deb72adae3bc066b24e6630d6193f36cc72630d4d91f23681b5c8c9861d47d55c4c18a6ca7b02a5a724e4630972886a268721a93a269b21ac335c72859d661a1911b39956719f435c510c6924a9694e61b311ca15c7338cb24dd1b26e3114693094289512aa485b1061b6d18e18e9b35cc3a489b4a89b21cc386cc431ee231d37a4c24c2a3))))))))
(br 104
(br 74
(br 52
(k 7 13 0x1165dcdce331c6392e101be88ac7106bb5687325d3e1b47322c9755b0c2d4a08f685aac9f3989ead4b727d0e2d455a5cfb130e6458e54b86b38c89a630b26e4c54e5bc3d8e24e89885a2b4998cdc2897e4bc6d769b043e2a3acc521536d24053dac8c7102f345c63c3e92f511b358fa4563e0eb1345c808eb1b6d87d075899c6a1aac1d515b48718ca931b106c78190338d1b13e97cde1eaf)
(k 8 12 0x6d2da554c42929d7acd47aa623eafa1f66a26a7da49244051520a627a82a91598abc7d3d48a4c4f59a9e4504414c6fa22c6416a872ac9228db28c88f31c9aafab687da492457c64a2156f51f44f95e3eb642a8fb19389744e8af26cf513a579f43ece492262af26c4593a7d8c9193644d9eb2f1314d9ea6cc2cc22bc5d9564655e7d3d4e22629b09f98abc57bd4f27509d989ea3e861d0d5547c43e7a8fa26439434d954519f5b210e4d9544ecc47d8c82a93d45662c310b5648e2a8ad2de629b3d4f281))
(br 86
(br 64
(k 6 10 0x89b1cbb2d416a3aa7515989e4618d22aa9d4f52d3cd649389ea158630eda26cc3988872d4bb34d244eaca21d6b19043ad4aaa153a2ab493a88508a3aad67b09)
(k 8 13 0x1c46c9e5192aa2a859156728ce04bea728c8f255444eca21555bece43cd24822327122a7916db44e8f2428795a82caf2c69b37daa8851944b4ca42b641050a5a9e519b2d6430c8726d7d0af15537353c845139184d9aadf50b310794b93e0bb4e9649793e791c45aa6b134391905a4c6aa4e62a9a9646ca327114e38c7b4bd2e4f9e55e1ad19155b6ab24bc9f42d1525e4fcd662794d838cf64f89b21e1755849d481a1e9b844e360d67920dc6af13793a26874252e262791c47528646cd698a144bcc22167a21c6b364bb2bceb551869d91b98c553642c1e58e43d1347d5e4bb8cab09b3c9b632d0f374f889986731944bd1f5792ee321289cdc84aad261ac3ca6c718d7090e342d03639035da1d1e69))
(br 78
(br 64
(k 7 11 0x7ae056914643b6428cdbaab5a28c8736e9a9688fd9443ad46dd567b0916a4c5ea2148736eaa21c3eb6c9349262ac8873a9135ac647a935454f52668521e79936a36188510a1d612899cc79a6c2b693c3e92f55981ece70906a16bd56a79)
(br 58
(k 7 13 0x23c899f44d8fa7a87d9c9248993657b645662644eea1f6cb190be418fa4d91f092267a8f510e44cfb39248a6c4e322cc43a4297aecab849845d839aecb389844d3e14eb2bb2cdea29e120ff13206871b68da1285579642c69792459156f526c25db6af9c9b2595752bc9b8c93d48612710299ea899cc9b5988726d7e4256a214a70f68326d5e79)
(k 8 16 0x554d908ccc54115f39526da5a820cf22cc24c1aae3da82d91b2154b584f16aa1e62a450571ed2f98a822133150539524af22b2a42455aa8592721c4b23ca92cadb5557a96a2dbad524798a8b447e72a490a47d31aaa2a16a45d57aac2513398851c487a0d5e1e487d25ea10b553d5154d823a0c5da127aa3c9b43df4978ca47d0a21c79b18654569e4548726e4e40d5e302ac94bb6ce48c9943c8499c9b2852d62652459292797a88fa27391df4916b3d84d946c8249b38118ef59c8f54c69335)))
(k 8 11 0x8f2170d11685a1f370fa9890b2ecf334a7c27e6e86a7243632a310297102061a4a048534a7228c3fa7c9331c3f9de85a3c9e89327ca3a4a04f2f5119519691e5194e53e464810ea5953daca32694bc4c3c9374fa720fa429a41d52e710ea419e6062673746e1eaf1264784f8f25d1a4fa3889f24c7d2149ab288da26ef06921d4e4dd3f0b1375392f0f3a88f1e41a4e65790e7509f24cd225c9328c9f3992f43a067b09))))
(br 108
(br 78
(k 8 14 0x10e3ec4caf42420d5e168af988c344caf3e8651d485849441f48f20d4631caf438c389a9423c55a14b2aab0926d7e15a57b946d434728da868845695e5143886adca1a3e86aac79abc4e5ca2ca962621e4f956c31569b44c87abd2a692629a8849150d4284cd36b72b46529a5548a9521a85349171bc72c24ea04246d292c90318dc429c99db662187314dd1fa6898d3652e51868ba6653cd54a790a32fcfa8495e328aa1650d42a6a42484ab4ab2264aabcd21169b166579f5093a9c48fa1a8c92f44d4a26ca75184bc9587a06a763839a4e29509429e49a8ea42a8c418fa955991328c89a555625ea511f85a1f0928e79c4c87c9d6e81)
(br 82
(br 64
(k 8 15 0x4a91e1e54f3d1dd9114339cf39ea276129a26ac322ca79ec049dc640ee858b8619ceb332d16206a322cfa1e4239568553904c299942484ea67a5bf224b4a0cf6025453d4b6c225f3b44e321976715644e369bacc8093e8f1594f14e8b93731e9fb126a8fa5e738d39514e5196e65d049bac27d20dd427d015990b44dae3e8b74791b4de3e4a51f2273518ea71374d602b329e63a529b8771f4a22daec77adf1628c8f27a89a3ea7c6c8c9de8993b9ed8537ba95c22e9e4648c9bc8ba08b73e9275393d586135f0b350e5a9a91944cef9391e28d561dd3d464ef94a0c4a94626a9fd84ab46e7a8f8ab1676146e26227174fe6f33)
(br 60
(k 7 13 0x9529c8b94e4114f5f2bc296e527ea7dc6ea5c4a352e9a45e5a3bea222eb329cad22e77e1463a06778938ba67719e89ecfc4be7b033bd174a84db0c9ea86a745d339ac6c5d67e8b9de13e63cfc69c5cefc295916653d35ca27aad32ca34a9179acdc52c653cd0b5999934c9b9e68fa36a716e8d8af577293742d8e52d3d9a859cf537236d78b9df29)
(br 52
(k 7 12 0x18b20d755c4b896494d749fa06cd0ee478bae64b25d6e223ea7b1c8cca6bb2f2064a4c727e819670a4fd0331cef1acb2aeb2f22e9fb36e22c66baecf48d8ee42d8e2ddde18e8f81c4c23d8e27d639488f46d2931e9a46c3bb1c8a45d3f3be6e31e1695)
(k 8 13 0x10b1dcad2dc4991623c773a8771045757d0a1bd2ac71261cc551251622cea22cfa0e6471162b4e66f116399952a2b4771042888e5757d3342c6c9fa2e77a6a45c47b948bcd4ea25d3f45cef3e93d1dc4157c574cd0a45c8b1f4859bd2b3722e7792f3e8ad4f44111e2b9450a194ad0fa4127a328c52b2930a24c8722cb21fc8b189134bc87166a39a86395642d1e6f2161951653537499cc639768729a43a6e1ccc723ec23292f949dc5051756889d052f28245c2d6646d2923d867f4a82ca1ca68ca0c4e7b0dc4638478c6c35d12d73a5e858b0d7575196e5a0a5445a2e9989bde49ba876140439a9f31a0cd4ea16423a548f25ec292b3715d97ca4fa21d2f1339cc4c2b8924511e2b8922b477949650a61))))
(k 8 14 0xcad053913ebcac68590e465415f6ea151142acaf8b98f4d069a0aa223e91a2c9f91639cdf4f2069fccc638d34145eea2eb3f505398a88f26cab29e86a8c5922ea79c44d97e579e66a7508fb0d4628299d854f4f45d93e6b9e61b2269ba1b6d27b1f29e32a7a835993327e9ad051755a044e626438413884d8b4f21646d272a0866ce70b7d1150a29d1710a6f11794881e167298843a1795a0df48d98ec29152a0b62a5842d114a0df6aa2671321d1522e711e466899ce54189a16ca24c8f26c0da6142d04479664fa07330e24293e47c5ca21de9fa3c89b1c26e6266cd43366a2c91b31e9e6f26a81ccc8989f23dae57c5caec24eaad)))
(br 86
(k 7 12 0xf51ea2919a14984294536916a36ea245e7a29d1714a49d879b29e8b91f49d87670a34d98ccba492f47ca55b4b6afb315452db48f518623d9a45deb651463951e2d0a3619367acd4a5949e46694f06d63a9281b0ca4c5ca7b48639766b1264f0854794acd18e5da54c21297a90a4a94ac707b9490ae5136d33c9a47285a14661544519e5ea194f5254d228d4b19)
(br 82
(k 7 11 0x1754f4ba83d21682a6da442a5e8fd4451976668c71e91729d0b4910a668cd1894b336d2334c22142a87a42da44a984b32922e6192d5a8aa18e552d6a218ec32d4114b255b488728c43946290955d90351964c319117598a745d6e2cc770f342829a1516a7252835a84bb2c6728d867919a9484aa26c712abb08f45b36d21ac5254d6397695334c22dcf269)
(k 8 14 0x5b9a4248d3494a4439ea558cd21d2e1f53e11ed721c93077af829194ae41a7c86a3e5b906a3146194774fda427dae618c39899a49deb493c8cd3d47a879a7ca3668c4610fa66da42a8fa4f59a7a8e4558532ad2f35d3e21d2e491ea499714bc7f35d3e15d4920d4679948871863cdae5a5511e6275924e28d8625c41a7c93899f42eacaaebd632b508730e6211cb7174fa7a8f51862a8fa7a926520ba498c861cc4f53c8b49e4690b72acea164691e4c2c6d51be91b45d1fa6d240d2248f3959e8c345efaa6ca59a19a3e8b234d244b49230ed3294658a95)))))))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x10040004000000000000000000000000000, 0x4b1118490010000000000000000000000) :=
  (br 91
(br 76
(br 113
(br 147
(br 95
(k 5 10 0x99a74a312b2b53916c9c9fd3a15a9d4bb6c2960256a7225ca395acc3f9d64ad4695)
(k 8 16 0xeb554048fcac4c66a4193545656aab6c1b47d2b28d439593c8872be5ee510e4d8b34ac3aa03357a90145491ca4fa4ae12951ca4ac34215464b875214e610a7322a6c9ca7f2269710aa3438851cc97a8d360759a92a42c4c28e8297c6ca08ada988797c8d5ed10e64b86b554959f44ac348f12b6f2566dd3cfe3ac731fc850fed90fe47a765e1cc3ca26978f8972369dc8d5ec326a8a91521546578a321d2f59ae495a164d539c2ade809d64ed0baca9627256c8c83978830ca5290a4114a42a1e260e5571943293a42c045293b32ab4ab8ca752972b10a833c90d4c442a85b626a8a8eac11b65346457cbd46605591a43f946a5253094ab1caa9464e884a0c4a9d58e1d4a4ce5662bea78ff3712b1f7283baa663d1c2953b398684392a899bc5198e72a1a4a9fe56c5))
(br 155
(k 7 10 0x28ca0a94a7bd49d92346e9eaf063d3cd1438a7cac9f5197eb90da36d022bc9b6889b18ea52be921cd7b53c9f9acc44da82a989554da253d33346561cc85236aba669715f396d89752e6b1314954d66294956391b236c70b250a92c57293d2fd4b2831b13f1342c57c8e5709)
(br 143
(k 8 16 0xa798f6f212d310e4a97e17f313d71a44d5c6995e2730953cd151d8c4c6be8cccc89a124c53d1cb334288729ec3294c228c7921d133993d2fd134b9558a8f54245f92cf351c899d4e5dd8bf227731bc894788744cbf2555b1b2c65ce9e25eb256531528bf58ca49a3590b33450e5fd3d723bc95b3a6092ab3266e5848b325460b95ea4e53389d2c69a56159d6a349f18e69d4c2958e6c9832fae84adbcb6a576325caf0e686c6d8622a8dabd1322ab96896f2da8ac6c565869793f4ba789534c59db51599cec0f2c728ce610ec746ca330897a63691a75548d0a18e6525e9edb5571a2d3a58b331d2b2ae409429f4bc2c345469992e2555eab)
(br 151
(k 8 15 0x26ca514b9da56872542e69663a8c53d6f398611a673ae963554e551e9629f2b0eb554062a1b78d1ca4e9a657bd480cec3a90680cc7763d5731366f2251e13661113151cd5b1b15551d821e4956389d3055154c33aaf5b5f839a9ee50e644ab5478d8b327cc7112c12fc9c93e5fb0c5fa8f4f1864e50e5197f4195bac6995e2b6af3d4b9ac8f517eb9112afa7852b1cd327242abe625554f10a4ebbca7a62c7186a7a832b75c8c4e89ed6427d3652cc452cecb9638a52e5a61ea9b294b95193527d014c5d70b2daac97252931294c2545574cc1d4a56397269d74e62ae99cf531256aed450a36c9b4ecb1abc26cabb1a8c5fbac5193b332569d9a24fb4e7313)
(k 8 17 0xa595bb38a5566af311e6569314d53d34aca4a53b2775539489a0c68a3cad468972ab314d6831b14b439b65f94b2fd3dc684fcc546284c544810245a091a4fa8ca597eeb27ac2aa2af1d6554c58da5ca5a7ac7af88962cc5a845054631cdf551465fb2b3114127d4631d12c5a78a8c4cdb12ebf17e6de345098a89abcac9590a4c53a0ce4ea1c4d9e43494a95639315948d5063627b8d2a29ca2b592728957c8c576464292b48d3a48d392155e09fa5cad464650b1391848543832a6d0b3c94b184854ac8c57abe2473d4a69f1b1428694f309134f50a4ba972b63d1c98879254ab936adabe4612aaf9592b14b56d2bb38792fcdbababf318d8b34ae66e7)))))
(br 117
(br 138
(k 6 8 0x14953c63c045f9275992f9a98f311464bda61727d4c59a13a5cc9c59cbd7e2cd8f2b2461472b46d235f98eef)
(br 133
(k 8 14 0x14d25f294d435e4e9a94b97a534925f5513e5f92fa09274beb6aa89aa5494a7c94a5edba7c0419b27a79292972d095a3aaa4fc9c46e9e0a391a7c1e64643a2ecf3f5f9354ec5a5559ac9c99a77294b5af0d2660954faaa56afcd756e4e2b2aaaa656535b3ab6bf9f93f4d4a717e9b35e8e554808a31e4db4ec9c5ab2aa6aeaaab9c6d8f26697ed7a7863dd55d5546bcd65f31262173315f898b1e8e2aa4faa655afccd11e9f93ec72e64e54d5751dae2e65f13)
(br 153
(k 7 11 0x1132374f51c5bc855fcfc30cbf91a56e712a8992923cab5fc9c609872f2c65e495d8e528912a5f90a69894cad3127f0d66a9c4a92b668ab2831789859c4e5e9306dcae2e3047936e4e978d389842cad3f4bc1e61a9ac9d7e9d)
(k 8 14 0x1472b4c4b92ac24e5628e4e336470d0cd868bf334ad95c6c9d93f988bf12ac79581e495a7b1c564a59fafe46127392ba9cafc4c6ba9caaed71ae4ad3163d1e261e5132548992aa528427d464392aacb044ad164a93e1ad5b59afc4a89d5fb0ca39133c90e4ab1e4e2de53e4ec111e4d89b95966c712a4fafc9597ec397c042d4a55f85a94b27ac91b4ae5e1366b98ecd18f4b46c34987171df230b34fca335e5677cbd261825cbbc6d9464ad0127e5eb31de8f2564aca52c92ba4a1a9aafd3a14649bbc6093ae751c66c6c13f3f5f89f77c8c669394ad86274cd468cd4fc5cbb94f2fd862751a48d3b4fc9d4e13a49ea67393edb24693a8c3491a8718263a5477873b5e572f12b1793a43afd1329))))
(br 105
(br 137
(k 7 12 0x1312952f11f472e4ab2b21fd3e6b95155e56a3aab370d298a2ea391755a360fe4f89fc09cc40a149a902974e66f0113731cea25c854e4611ae0226a4291b3ab4455c5c3b91e41b1cfe20220946c727c9aa7a9cb45131f1663b906478399d4a5215561b481297359b8851cd4b8db6499a2e47d2f45c9c91739e64b21d4da13e8b9cc399374fa5c8bd2c8ba5e8fce66a1d4ad27d029d)
(br 139
(k 6 10 0x934dd9b632975925e669664257e117093353b9bc3c5793729d9a84b6c4092fb19374a4b3b688faf75319abdccc49cad164bd5627a80a6f6d8d8cd21e76d7)
(br 135
(k 7 14 0xd730c732a61ce1646acc6195ed10d72be6252a127912d599a28710b4ee3ead9ae9b95d18498c56ea20cc72ccd127e7aa315ba99a212c6bc2d5b2728aa2cf21ae9bced5b42d464dd0f590af1130995a6edb1391eb5b59885acdae12614ebc4e9b15bc9394e546bdee56184525538496a7316653a15394566f2f262425b621d6635cf542495ae44ea1d163d5094fafc1d61646d37539378a9b626e7f29d3ecd)
(k 8 12 0xd71466688923cab0fe44d4da27288b4fc7c335a26d9ca4fcdc98a769fa6e72829e572f15e66cddb71b0ac92b27cb598afe7e11e4fd5dae344b31a34b0fa48d7252a8c216b21a47d849ae529e44fafca9ad29187568853ca53ecd8f8a52e44fb34529728489f669cc7a99a988fe5f91e8711e4fcec5993ed79b835e5613ebf35e6227e3f6f1ae525557aa3e2b4d798c6c9d933a4a9627f2b4c6d296ca44ac9f3990e9d8b30e69f6bcde5f0b))))
(br 107
(br 87
(k 6 9 0x43d2b3cc39a4f1b1e6435178d91b4de2701117798a345d0d22e362aca322e26d909dc3c89cdd4622c95404d955c7c8b917798ab4de2693)
(br 81
(k 8 12 0x36ef2b18db27e6f3313f95bbc459569da5699c7c9992b36cb32569f79c9c3d5374d52a4dc66d3d3b4c61a49d6627ea747d0d73853a672f0c54acb39994f3f1067f6d861215290a7dbcc239898a5e6b47d0ad928297b141cdce41a9ddf1b0db999294dc45966b995861ca5372e6761847314ec32565739c8d4bccd07f11457a99867391bbb8dc3c9f933af8599171b5f8a9a8e9791b1b2a68b13f3b4188b2542bcbc8d5591b1272b4ec8da66574bc8d2569da7e6f13)
(br 69
(k 8 14 0x102c2ae29a91747c6c94ccc263018d875186675d25614f85a2edb1e513999138d9cc4ae164cd5b0eb2942db64a50d4a8859d4f24051f89c9c809012792947d0143c80a3f339c91b434811131f42d014291b10f85b6c7921c42e668dc4ce646c99ab694a16db075858fe7906962a02426529520299a1627e3f1393ad4ada1e8ba368090d4de16237010da84aba42c2d1f24d2a46d1f0ea3baba308e642c2c933c91b43b942fd3d44e662fd1343c89ccd5d308653147921d1339852c4d2b4cd0f9c9130f243a265fc6c36a1aaea733f2b25fc3d0ad924e8f9274fe2e4ce2653cbf47c8f8d8db3f92b44d1b6c90d46c4fa9e5fcce1622685ccd26cd)
(br 63
(k 6 11 0x2569f4348322620d138d87727e16252868e6b536656c324e228fa4aa6a236733a92b142857290f2050d2631b10286a370b0e640ca56a43d2729c418e70b66b6c21689b34e53665693)
(k 8 14 0x2fce51e48590b6950a406bab51564d8c689906cd2b42e5064d843536d93c8e542855c4cf326c836684090aab2669b21680912835ac9c938f26696a24e6e10aaead4cd8d97218c43b0c94a3642ca619b1b56ca7318b5336669b0856cacc9f0f10b44d8a13f0b45d133a9139a92f47d17215ca1e5136c87d21a7521a8ba143acd59a25e479374fc2d6a20c7a9bc2250b6db9c9e8f337216619368f075315b642b948991342875226853cb648f8de899ea8490b40662b511e858d929c8f86a2ecd8d8a112f42b644492b4c5378598642d1b4dad44093785a2ecd8788942c85cbc328ea7944c8da5e50a1497a26d925299a163ca5e89ad64e73)))))
(br 119
(br 138
(k 6 9 0x504aaa6f49236bf09351b4446d2b6097e29e5a91f1b4dcc44ad3a2569d25691ca5464a51663b0c4298261845c8d1ba791b98abc98a6a8ba3e4c48797ec32ae562fc979864fa8e462632b2b636b9)
(br 98
(k 7 11 0x1f5572b25e25f653e8954bd0e2acd247c6c97845bcd0e54c9f4bd46b913b0ce39cad3a5a92b47c94c3c91a565acfd162b6359172314f525314e93d52d2f5257294cad46c318e458c35192ea512621a5a9b339282c70bf86d2d164ad2f30c9f5194123c41d8d552b649cae360b33901cd3a932c9032b27d2f13)
(k 8 14 0x952fcc7113558b944d095189528d8e22c32a56a368c7c236abc4da24ac8b618c72fe5293056c6ee2a49134c66a22f711b48152489cd5822ac936385195f532468ba576f256c76186125cc712bca939a394b89b0e3e236a4bd4a54d45289ca6aad5785c97f2b518652ccbf2b48f45b0cc131e529d236848689e4874be7610b554d4a598834a633511a51cc12feaa346ca4c66a75294499a25fa1626d904dca696309b24284f67695b0cb34e89e9cce53649d8d8db2966d937230a12352f948454bd732b1729888d84c6d46a7)))
(br 115
(br 149
(k 7 13 0x1a5266a0e3c47ee74d4dc87c2c294f29791f5cd3f4a849b144cd5685c7c2152a4f9f59b6325e4aa824bcdb255862bd671f51f66bd417f3f619b612ecd2e6174f27e436364351b458c529f153d4c32e5822368b27d0d6c87330d4f4b8cd2e4a51269b638c309f4a95a5fb34a52369b5a95f311863c9154cdb630d2a0d641936c542d153659a30d1b12a7f1864da2d7f27)
(k 8 13 0x1469b52c4589328e360e68b28c9385c7c2b6168dcdc4d94e12645a547aa1252a8e3e236c73166ee526685893a174f4d89d5f8a346d4e3350b46c394ad4dc9e6edb1e69993752c8b0d67994e9b28e463d4cd0f551ae44c69e5f84ac9c8b9ba6e169f2b64f69623f23253330b5314592330cbf7a845b0c731f612216c728d3613a5f98b5331d375289d28d2f5cacc91a3e5c9414e485d659a116a5c8d1f42e9e33485b6c27e6ea3a3251e9a96aab232ab1b9383c9b32319a5c94b0b46e630d))
(br 109
(br 133
(k 7 11 0xad0c6e2a4a6a9d2aa96a6226e56c71354f69e9584e98f2b8492b53d0925263a6e622b6a998f2b66c3c2fc9899b4f8d89b3361a12e7326c4dcad8e53d093d463a6c4193653b36532f059d3abf0a74ed3d5b98872a7d558689f2b55589862a050d0bfa9a1a9d31e57272565689f43c6096a6b204ad4d86396a51a6e627a86b43cad4aca7668939ccc715a80aaa8b25e2737)
(k 8 16 0x28c8b66cdc8a89ba6e6627e532719a7a93d848cd3d5092290129c47a1ac521a4ce0295a75862569b93799ab69eb1457c049bc56824ac7320c95a6f632cc5fcce5e40480a669d13a9b98f1546c5c1fd3325e3d4c33fa0c938c5979acad95933598a318a9d12f95b354e1357aa1293a747a899cae12b55f9153d453b348a93a99abe6f1b306328bea9ab6ca4c718666c6e5633466946c30c7a4c267a2529f4be62137270d64d91ecd9b92b0a398a6caf80894c9c31c954a6570944898afc5fd3c35cac266bf95a63091694e55b4ce57272bd3a09d358fe99cac5799b5b0af93a6228cc566cde2b0f25e9b88dcbd375798e54c6930c4592e6b0b5336caa895346e7a7f24f5b23627e6f33628ad8fe972153904bcacd624f2b2fc5323cfeadb143692fb89029acf44e65e4364e9bccd3b13))
(br 147
(k 7 11 0xa32545192a9b2bc9b89d95a1c3f9b227e16a3a3f1311f5187d2168f9ce2628d361b33723d0ed108910ea727582b923e4394f4652ba592b51853ca51b4aa26c32560a5a4acc95a7d46395174ad0e0b29f28e818988b304b528d2ac51a24fa9e42cc58989fa7c949b3359b898c2d15364a0a629cb1656cd)
(br 155
(k 7 11 0x7325d4b146d12fc5f91b9da629b12b52d162d6361cc8d4fd6313f4b518d12fd2f1313b62a94a58e64b88f8af6554c6896645c2c9f5192b1b452c345fcd53ab91564589522c9f1a228c8b86a567505f51956459fe1646c952048b27e9f11717172a4cad8a117174ac9aa7db24ac8d9a2869176512b99d042833f22e1a9a93395c2d26cd)
(br 135
(k 6 11 0x7921c8db3485a9c5098a98a329b1354a90b22d3e2366b23c6555ca768c7c2e49b689532362f5b1292174f47d864d8c55288ba6a9d13ea35cacc46c8f6885196b1b23d2a2756626d3ebf)
(k 8 17 0x4c4671ea8991b4ad134cf4a46d334ad13b8895a7cb33467a44e46a31862168dc352b4a9a27f1135993e9717e2d52a8997357d9a4c53b19a671cc35a16575158da56559fc4793e1bc7f27eae336565f5238aa2e7e1cc338a530cff5d2776f167152becd27a9c855a549f9a9ca27d67632d214a5c995834aee62e4cd4185cdc53d5f95691cfd462ad2b2a7550ca95da4959577d17e66986225a31b2b227e624c627574b89f254669b2619dd1323d5e2fc5b71ebcac6cd2bcb912e5c95e52c645197e6695e3954b5f48e671f0d62fe9656513559599988d13fa7ac6c32e449b363627ca79668fcfd1b4cd165649fa97134b88b0ef2b117132268f26d5f17)))))))))))
(br 82
(br 92
(br 78
(k 7 15 0x2168b89e3ace726ae3398214ba4e9f1214d5275393f43535a784117e69d7cc58b91722c9aa7e66f30ef39cce25d6f68d95a89365396d2da21b51526ca9a9144292f950964a53e49de6338efa8a6e7da78b311979a529f999378b93d4b6132b1172cd0d4853579935719233cdcf3904cc973c8d3959e8bf4bc6245d2b146739e669dc4b229aafb9cd3a48a32fd2f09734e54699f66b0f)
(k 8 17 0x43d1b1ae8b23621a147f1098d90a10e8989f4b06b21e1e73226854592eef171204f222c7f25c46d2d599e67a97a272b0f339d662ba42a2c9777cfc10e89a15163f8a5a72574592050a8b226439cc977989ec6c9777c5c4cca5a5f0f39a4e1df4b14b799cd39458fe45d2f3521a1ac39a9c7f2262e0e6236727f10f39a969c9e43ea1244e661fe2e855989591f8ba166b22e87a9c43c9e7f21286a2e45d0d3ca4289a2516d322e599214f494a250b4592eeb0ae97a266c889b6442c2cd627c673f86b0d67f08771d3cde3148923e87b4ceb42d165243fa346c8d63fa048984a2ec71b2628fe1de90a1aa4a247f2466b9b2628ff4f3e887c7c7f3646c98a3fa174f4590b3144f9fd860a6e31fc718fe810f27d1392aa2487a16120f395a2c95a7c739c6b343666a3))
(br 80
(br 98
(k 6 11 0x1092563bd1735d2c4fa2f3d13777a2f2f22f13061859df210694cc349bc9cc5caa1a48924abc778659be9e1df09186828bb1c8fa16739de97)
(br 105
(k 7 10 0x1494e487c24719e438e5e631173a879309642271f909378689da133d4a48fa52898ba0471a424dce342c448ce2629c7f21a8938cf29f12b4de16505c644cb530d178fb1c52cfe428590d643c26922770b47ce33c841c253345e5238e72b3)
(k 8 14 0x434a5a553d24f2144c9b9e6879d6af12140ad49088fa6ee342d2a226bb15c849d5024ad0142c9bb8d3e970cb46d3b4adc60ef2f44d762eccb808ef42c97a0294a16eb5a8e32a29e92726f2371a5215d498593c44d3d71a3f571de44d3d71cae123bc77d453d10e4aa7a25e49154de164954d4c2e31130112f15e121045744a930ba09298bb1c4bdde12f3bbac90a5eef9586b2563e8989eabc979cc639e497a148f8f289a5dc61ad3d44c308318de35954612ca54798093b0c2b525cbb8588dc854ec3129aea4e9c8b54291713d225294091b3b89b8b63fa049f2111b4de924f52f94a729508144a73135d90125f2947d5ed7)))
(br 68
(k 8 14 0x28c870c78ba671309222cc732cf49ba364f98e44e2e591169f88b9592b4bdde44cd73be2f5d14f22d8e4f889a77417793b49c93abb134bc54c8a97a1e2e8114689847d058e226a7d04a77792f4f93d08fb0a6e63c4c5dcbe2f351274ac5dcd53e4a49f2fd2a2ecbf16a2555e236815db5e2e1d689ce451c9c89a5e2aaec47a144f92abf8690d22c869ce85ad49a9165a92711c59b39494d51e86d051763c0497a2e47ce395821ea38da2647e56ef2ce47baca7a6e55e3e26f6747e564ae92e36391f4ac9093e4ac2c9fa42e71ce9fbad9643d2b4e495a3f5d4854929290a7c8f89f95a4221e6b21e2e8122e87a2da627cef2557e25425a9595b8c9e8bb28e4203f55cac4f5771b38e922ecaf22ca34abbd8b09)
(br 108
(br 60
(k 8 15 0x5356f136a8d2ccd13a31c299e877d374a44d4d233512273db289fa67510e663d3489cb42089214e21104bc984cb3dc29149f9164fd3e639de4f52d5362e27cb331cef2ebb918e9f9de535298be7c9e863c6513b2889c653dbad443be526399ee24a449ea69facc9fa7cc718ea6a5a94c5f0a591668b9de39d0b3bd8e4f4d7166f31a66bc5c95c2cef948ef71d741369bd2c7325c67c9b71d746193b53a676d988719df5928cafa672f2569bd9652202779279bd648fa569bd2ca3a684ce6f5928d2f26f4b96b94418b213ecb29c8335889b4cba882af906f338ce73bd664cccb1868ba0ca78f8959df510a79bd341dc838b92b65917a79174fcf43099a93ca5ae8127689835d8459406ce49ef232c8ba0ca78f880cec77c4d275988b136c329e6335)
(br 64
(k 7 14 0x49d09277194dc9da4f1f2b21fc8511ccb27dae22e4fb5cef9d81d166133d1ce779ae1ae84a152324e7327cd72f011e8b99c5dae1673f27b174d445cade673b3434d8e34cf335d6623441b4ca9a6ed78b8bb1774b25ddf1314f505094cd664250647cb31a66bcad3f3bcfaa30efa7a123bd230d335cef8ba1353228d335cefa08d73be5e47c89a3ec71ae80ace1687)
(br 48
(k 8 14 0x214c74fc84bbc39c5c4b74a11b3dbaee4425de330878d8879499c4e6266688b518c42cb3db088bcb4b2cf4ca452c2249392e2bccf4ca28ccd188c71299598e8b1a7172ce14338875992945a2e22c677790b3bc34ea67338c8a22d17146ef18d741f4824deea9989710b4292e674dcd0a664691e4b9ae5e1054b0fb2f43b94399364b91629c9eab459468a5a26518c359a2e8b3bc45a828bb1cca22651a2c9721c45a8299a6ceb35)
(k 8 14 0x1da5a9fa6a58cad95a2c45b1c54cc3799a7173bc5049723c83378cd28c51cb43991e1893a5118f014584fcde2e08f274a2534be127512e0ea5da0c9722d46404512cd173bd0e236ef899f434c5b10a02288ad1dca71f4825754129c7d1a717426be1f4a72b851b9489cac69cfd17998a31c71341a1443a5e5191b58cad395162753f14697cd53e226f334e2e23d8e44ca377a342c8848cc9b4ddca47c778cc9bae9379a8ef31d711de6396431d1657a135d26227e77359e87723cc745c9f3bc45cc78f9de31cef19a6e4d9ae5e23cc71174691e771ce23d3f4d52b79a168b6689da1669b1c1ac8535cd38b98e8b08a2caba9abbe2669))))
(k 8 14 0x27e8db345199a3119a6119b691c66b8639ae7a35d0e3ace335e2631d464f51321ca318e659ae3d2d48514c64b2ada25c9d21632214cda4917396b2504a730d334bd1f14e61a674913a42c66a21543d2747d2268b0aa4eb0ca7175a4d0479c5ed22cc95095a0986c745c5050e5192b1927a4a99b293096466a5218d171ac2aa548bc4c61a828bb36d24f51312e950eba4a52cd309a42cd3147e4e4b94f2d5176388b9165a98e7318e5a90e89c9c9765846cd63a8fef312993a5eeb6681fe2ecd11627d6a51c9c4cd3653a15ae79)))))
(br 70
(br 80
(br 92
(k 6 10 0x4f52f27b212171325e49e4234e2621d134846b350734e50913a859bd176390969bd49e8814d65e438d322ec790c54699ae85)
(br 132
(k 8 14 0x52436e92590bb274d3899468113a5198269c84348b236e7a44b4434da22c89ec85821cd273685dc8459308d31a6595244e86930976609a7211de5d98269b46aa2829ce65490c2590c2d1b29d49e8924f53a594ba8734e67b99369512a37511f6398669d545dcf6424f46d1b677985a22754b1a65193a7349d02f51312172b6d93342c6b36e5e23ec734d792825e6eaa69d447d8f512764224ee30fe4ec2d1f4392f35c3a89a2916546e521644d7634487a2ed33f8f522f6597956102bb47c43c2dae850da608bb1768f9c699ed4d0924c238d1f4e4a32bcbba88a32bc8faec47d76472dea58c745d774f15e5da7d399ea5295)
(br 152
(k 7 11 0x9b30c71a0285b6c55cbc344e665a1a872aa5e49d9ac4c8098e57a5443a5e395b64a8d72bc612c89ab6c2a9017290a8aa1c9524d24a68954f4618b2a39a8ae9032f28c248c260a562b2923e3469a4051f4f6aa5353d7a863a562b39)
(k 8 14 0x12106190da490d2539226ba9134e913698a5b0d272d3136384f267b15055e1246b350d7134670da4e982538b94e06db4c4da23bcd1309d48b893a6caf35e924ce72e50e56b98e22ebb4055e951de22ec727cef908da3acd75d46731caf4ac542566a25469c4e9a2032b4d6821a6c69847529e9d456422429aa746389d61d3c49d768ad0449d569ba9ca3a7ad19c8d731c639ae3bcc3410bb9aa42a727a6b98f17141b4a724e4da4f4a6da463ce4c2d14492735ca7a7a79824ace6d20cafadb0c619a6a71ae63c5e52f510e4aa42304609849aa4369348ab4dd0d9c88134480cd4909a2609d515448a3486522ac57cdd0d1823f95e6926e86ce4869272be6a484d1434c13a8ef8aa249a9373be2b29d48891872912957939699243451294985ea7d))))
(br 92
(br 138
(k 7 12 0x2749a8da90a1c98ca49ea5e90cec759664fa42779353bd21bc9294ed86a71c66b859bbcd7438eb38ebe9d85fa7c43bbcb379d3c4c49794a761c63fd3cde3bcfa53849bbceb45d742ad21458609aef34a53b4f8ab59ccc2b74f798972bdde4cd3b6b92b116adcf5d717)
(br 122
(k 7 13 0xcd1266991625687d2c8508736a6a909cc3cd29bda8e89ce53a22c9f38c7f24d2ec319a5f94e31c9761853bbd174f2524fd39b88d329840ca44f944873f8b2a7b294ec8797957090eb9485fa74a79ea3f1709a9e912d1)
(br 66
(k 8 14 0xeb2569ba1ad3116779391650d108a6bccef688ab40b644f5a62fd5944db222cb3998a717e8b94a4c9094fa8a52a48d19ec2c238d12c966e315e9c84b959066b88b34509af94f4cd5d424ad20d3994884bbcd743877a2d095584ebac22d4e49b5cef8b88f8938ba1a8b226ef2ccd179d94599c67594f30d093469a0d34b2123ccf52f213139d8d1116689a55b35de62bca7aba849046c89769b450e22d0955890a75471e66bc7e2f55)
(br 154
(br 50
(k 6 10 0x3bd372ba45e9645ce64bcf48bcbc3bdb227d8245d3abf11231cef6c88929c92369174ea1c53d278f8b39ea6f2109b25db213e972bdc638cfe3ccab26c9f44898b65264cc9cc5d3b13)
(k 8 14 0x13e45ccc898d379a52c30932749e3d9a71703f8424fa5a729399aa711638d860fe8b998d33354e2b47f22466a9e2e2903be528b45c45ccd26448d3539c75d10b29ce3a884fa2ecd1e521949127d089bcce33bc77ce5b21ded91fca738e7a27ca725d3944b44638eb31c4918238ca73c89225b294f1c73329ea2182639a67921c22d174989f53b344f9debf2faaf9de9bc865229d3330d171268b9e477afd2f1373397e4cd268bc4c22de66bb35b2166f343d3a3526642c358be9727aad26db254497cf41e7651289a3acd32be7b3312f0b186999138bb6526139699e4699d68b5384bb0c3ca42d115e7d29c59ccdc61e46d1c6699d697266af448bf22c16482a4b0c93a9c79ccc939de6993375c5d3a45))
(k 7 12 0xef565273ac3bec6accf455a2e2ad1735cbc53a1635cf39b8a745e7a1e68ba4ca78fb3429e93cad3e8b9de68afc22cb379a16779ae870928ca9a3cd3347c4cee29d9c89f2ccc7a8c4c6998e4593127a90cad2f0f36ca16525c74b12f71d749e2247f18668b648ba749da9a79b8c68c2ce626ed347c9d36672364a4a1a9d939211de73c7c4f9a2e342d2f55)))))
(br 68
(k 8 16 0x35c869b294ccc9da4e27c9b6bc5c4362e999048a86fa089f99915302650a6758b9a44066a2269db8ca7a2f01aa9133a93b8a8e33ac3aa2aab3b935292909299a9d5157788a95465409f4a088fc8666205212ca8abbcfa34cef35ceb8bd64a4a422ab212caaad24ea5552b0909a9d6261d44b9468726e4e848693d50911c7a90f1f4ab444062e22e60a0255133298c2539a66a5646932a2a7a85dbd6129d22e308f222a9e9a5596c8409845258e4f92a40d5612ad)
(br 104
(k 8 16 0x614f49eb4c1a67af329216429e1669a68db4e4592b2699ebd49e87908f3cad2a4bcc5266ed336ceb75137898d34f5418591326f176d84e5498fa4eab15f4cc591e6729ea8259cb347e93372468fa4e8f79d94289022c84f92ef315647d3e53da5493489329cf33519a3664e0bb24ce34dcc479c9dca0e66936484a5c9327c3c93d8490925c9f93d94e53a8989d5492269389b1366198b643653d1d662669e66a1873b13d4dcc4799b7270819e97d3ac26aac10d24eeb25553598834ab33b49c1e66b314d93b0f22147934c9caaa6b31438acd94b4a7298cd6264e55d11f49d37719df5584ab4808c2262c321c7d27a3a8a63247d3d24ca7266db27ae3848551ea19d1bb4a3238cdb849849e9b436b3419dc6c71de8089f425c69705731cab308c79ea028b349134251b23cc72028113d84b8cf295)
(br 96
(br 132
(k 6 9 0x131574bcd246d1593e87da48832127a13693650834adc68f9b29e8a0a7b5d083211c7493ad541c6493a881308e39e91f38c71cf6aa95)
(br 140
(k 7 13 0x719b2809f559075d2d5d092408f36921e75d44a7b53490a35d93b71927413e8a0dd4498e32ec93d18f32ac8735941b793f5d98877aec9324ee3acb94479c6104daa48a4d66ca165d49f4a086110479aecc44cdc759729d40835912731aeb0a2050d47c9338eea95)
(br 60
(k 7 13 0x101252c313ba4ccc94c5c579d6ba89b72aaa8a94d555150e34da2657d74fa52d15136498fa5fd751626c4512671b9494a5494c55860e34db945993f1599cc41d6aa3ac3791699a2e9b10424c9e25eae7d7294b25d274a877d4ce34a62b591261248f2052a254ea4f5512369bd2439ea7594a62acd)
(br 52
(k 7 12 0xc345c4d0a44b936334411b29ecc49ed25011acd44d97e524252835926880a6c972086d9848b19cab09e93abc8691640a5cfae51014d93e26d2e27d4d50466d24a6a92a0b030d206ca40453d1661a83319a99445ca6262a4926bf458c222caf116973e9d4aaaba1c645d36db336924a422c9f66d266a4084d8fa66d264315)
(k 8 13 0x611d4579fd0115686ea4619ae57a5e19d01439154a97f3127a9d8d7999a6859c7590fe4ac614f48da6f155d96580b3421c92408c218645852872fc29eef22d36619887292481ac84d94461204fad90bf208aec34fa0a325c9b20d745fd3662262a4d74bcd36b2124cd1de869027d56414461124d93eab2e507d249b275b2829093015e4de8927d17e22c5197e7dae8a361cc41d492cd9a90b08f30902bb38ca6ab2c28e4988a4d76b21f70a38c754066a494a8a7bbd372b34915961a6627e9ddf54b57c9faecc62b29)))))
(k 7 12 0x429a4792d23ce925a479d250a0618bd25597a86522e85b287f055a4ad279156698ab344c4f22c86da6ca734a7473a164fcaf1fd1f7992b0523c9022ccd53e23d0b6388b2049f0fa27d1ef38b9355d48129e57a766040d5064e1345909a2cea6266926a4349a4cc872bcb229cf33110d268f240d65094e898d6498a7b35212ac8c44da2627b558498484a2643b221a5314267a590c745ab2849e55ad9))))))
(br 64
(br 92
(br 154
(k 7 14 0x9eb6434ca3539c66c93c284a36b9cc971a6638456cea471aca1a6a79e9174484fb0c1ad75b3550b3a586cacd1f4b84ba2433a9c4bb6468954619168b90f5949f539e44235d5d2ce59a634b16627e3e4a66297b884f25c3cca4519275392ed92c9949982a9ea4d4985545499a2ed739db213e553d4fecd1a6638f211f3d516931fd9aad252449d6225a64a4328aa890ab155182668bca5152aa4d9a7d)
(br 138
(k 8 13 0x5d5312625dc9f90d85510aa3e84256832b0cd11864594e688aa210f2add68b4aea4234561574d6abb5998898d749bd871a2ba689b46ba16ab7d276438aeac2d908ec88e64f9e67a1e4aeeb6921de75d7d1721e421e442916a70619e4ca428faa308b1e5e68ba7c068aa428833ca5c42604acac2d90d6719e52135b49187511e8d331cd931451ab27d1ae851b235d0a62df6aa4513f95a6e2569fd7c6bcde9230c77ab6a234cd725eacbbeab65)
(k 8 15 0xa725c539564b8a72ac97a399c73a0cad22e9f22e4fd176689f27a4ed71c608ae39e9136c913448d911444d134d3ed54398fe13cef1cd27458ef4b9176386ba2c7d10d4ade73304f53e8b19de71766b14498fe30c8489761b8c6991619c8351a9c8793e7f32a22aca89368358b3672169ea52b318668a9e8bc7cca22cd33355af51c642ce322824e1628cd3539c645216539c74d9e849c2c69a9ce3a888bb4cc7949295457d133aeab23cc87a89143cf1654ebe99d35b20c453a9b3d29b29063e2d5f526fa57e9b517a8311c6790c734c8a57e9b3d1a663d4421cf3228ef31d7da8895e2d5fa6b66aa22f955348bb34c762877a8ca11d6a71425592e2ae8e671a6ad11e3ad26508ef51b5eca85)))
(br 80
(br 132
(br 178
(k 7 13 0x6daec9734d5d18e36da74912e36da635d466d0ef47e925267a9d27a8f93dae9a2792668587994a3e8991f778410855527431e92688a27510b97a668f999948f67ab521e5568277a3ee510ba08a5cae5212e4a5a6519b4b52767af5186438e339cd33ac873f8d10db95a268faec95b4e5e5589ea9c7f2edae85)
(k 8 14 0x29c9baece31345d9c607a368242226d444a90a5aca49e8bb32eaa9d072b8d1f4cd3a1b428a14550e5659769d10a4da8842caab53d512256156d2a8ad6537d1554b44e90b90a5a8906b884adbeb2b512a2b0a5b295a8cad44892db291ae4ecf5ea2dabeb2a32d3a26d45ca2d1761773da882aaec9728e52147909618baec4a8db2aa9d512161a51f4cd0b1ea24c6857f0ab0cf5371eca56a0d75a9ea894a4fa16a4aaec5ac3ce54e8909418baec9d0bb6b9a7514a50b4d14113eba26d2e938ab1fce61cc9b0be398ef44cfadb5d8db3bda216a531fcab13a43a55963d447d13978db3f9567325e870aa5a9f5a61296d99641ad4398a74a49e42b4c42a4ea310a8985ac8513278855193d44d314adb64aaedae75))
(br 68
(k 7 12 0xd11d66b9b499a2ec50d79084715c6ba27211e98a690530d397a1687899174d8d328cb4a52b56b897ad453c55d66b42166db5d135ac84d25510b5a62675921077909cca34a5ae525295a5212d290ad4ea44cdb54469c8435d27a4a534d0a36ba27352a9f4908d335ea254652f5)
(br 148
(k 8 15 0x29d4d594a6a551510a3693ac52769b22aeb49c18e6d27693a758a2d11561a2e3acd790915a889ab0d174848f9ae75d44b236c871d695249153c8eb24e759ae95203354544aa2b6dae9511b6491e56a5509d31d8a2d39d58475bbd37242beacb6d8a8c725c9aa2a939d69d4a93b32d1f49c9e85dc8752d721a9ebad6a691d631452efa51c5535618d328d2735ceb53a660f2c31b64fb5cb48f2eb5acc453451cd49aacb150ce3b9068fad586274bb2d59611b909b6bb16a14a8dae7d332148fa5a85acf469cd6425cd4b47c4e9a6a71ae63d3c4aad6a2f5)
(k 8 12 0x89cd4aa44c87b0d2a51d1f1b63ea630b5aa742756b6514d4ac0427586176639546da092744d6ac5161908871d69aa56625f6db1522a1d48fd4501454aa5544ed8653d452d2a280d36da16a752745a987011a23aa6b15989e42a8c76289d10ec51d73d5a8c335ceb4aa422ca2169ac3187271b64bc8769946d708b9e6ca4292a8abaeda21475a744e96a6918a1685a98adba6a6a490b53a8b580875ad53a8a9e66213a80d356525e4acd49a92a8a9a4fb49))))
(br 108
(k 7 14 0x564552aaa69f4328ea22aa33eb443a8a725cca10d4b94e870eaa33e96424e8728d133ec6435d9a3592f43a2614fa927b9116501d894d3088ba56d709f8ba56f33be828511335cca28cea35d271364bc4d8a8926612b72a6b4b020ab2a71f5ca2ce6a730f29714e4da1586394752161209e753cc33a023a9e6731368526a3aa5e2625652d594bdcae310e51a26f339e4e9d)
(br 68
(br 132
(k 7 15 0xb28faf5282c69c9a494f39e7a52443cf6ca1473d1c68fc85ea47ce3aa9d44986bc4cdb4592f21cdb1b67d242439b67553819dae8f8d6bb1b66882a94f3d4cd1f4a5ae7349d4647c8f4bad4739b61de35a3ebb43d6a32c6727d0f7aa740d790a92aa9045a1e88a4851307a228da6b21dea242b53aab4345c66d9de49cc16b84716443c7c3f946d7228ea95)
(k 8 14 0x691dc348eedb282858d23bbcc6d9e636cf393a6c3284dd645a21ea313f1724c5399caa27c32a6cd20e645a1e9b1e68f91b77a1ea33eb5c1768fc5caa2d4d24d4519d4fa16a8b9545a9a45d8ce6b8ea7db49331d49ead4950d23ed56b20b47d8cc4c3393e1f4651566a35cf35a8d70b49a9543bd46559f4ea4352aeb282aaa7a596ea4d4633cc752b9414f6be53c9093f5d0eb4127a8fc5cda35c6b418ef23f2145eb22553d2748dc5495a9eaec2caab8e92256e312b1f8cbd445ed2a88d7125515a529564aa1a70d45cfa31d177a8a796a8ba3ec72267ab4c7ab2d3a2ce6b23d1f56c043bcf356479d25ea26c43bcc4db6e4e2d232cd475898f312e3bd47132b255479d9e92f55a84747d2ad1))
(br 104
(k 8 13 0x1551ea9a8cb652128c91329309394f55571a426ca750da2a8a71b677a7d59525193acf4348f31509f6691527b592ca8aa7b49349133c849c4e321f442d65a690b59692750a33b9064787553cf612b511b8a92d3c93d27a5925a79ac86110e4d91513f1f669e69221c9b8c8aa96b3d84ab471a324644919a791c709229712b355a6a6a3bc4fa174d1367946436cef38e123ca333d3a823a3211c9fb49a42ecdb38e928c92436d9a798087538c3cda62a95)
(br 128
(br 86
(k 7 11 0x66a2a9a90a4a9855908fa0a6296da4729659e915596a2395514b6d23ad6d26b310eab2b3692791ea3345211e4ab344abd49b3088f27c95274cd21c4ea6cf230ccd26ed32902dac84a985517a9670f28f47cd319)
(br 78
(k 7 13 0x4aa5ec31b6eb1176d92af511f65a1c4f492b48eb3d6a24d5273ac61a2ef5a4964979a671b621d69505a22b6cc21d645d36db0633cd1761a544ed17619d72f18a428c34ac4ed243d27454a0a2aa6da6b2690d228ea7b0e621ca8ab0cb5ac89b16ac3a49e430c9b6da7a3ae5e4bd0e30cf52c92739430bd4a6a5535348c326cf3292ea16ada348fa5042d1d5eb19)
(k 8 12 0x33df43f8c2b4d343f9d41d43f2faa6e14f5a496461a2e45ed21bd1730d15a49e46913e58db66b87d4cdd67aca45592e4f86746d51186454d52a1cf3112a98d24418eb538eb4a947593c87d2ba310fbb11ea3e984ac99b6906a1e84fb34623085757ed22912e4f87aa637d4d52a490d73acc3ac8c398895669e6525055d594169754f4eab2d646989f6b9f632b51598c9654bc87948553347d10d5352d24ca51905b66964639a52a26cacc4ce729a5d96af32928cb5d0ac5)))
(br 140
(k 7 12 0xe51ae75165394ea29cca35d8a1956a0dac51d445574b516d641b4757289b21c4db5d8a3ac870523ca6d2a1d46bd356b311464b8a371887538a321d260e530a9cca275513945da4e6bd94ea5a871a6cd71af13629511144e98a94d34754a9f40779f6cb4112aa730dc6186a314fa893a872563ef5)
(br 164
(k 8 15 0x26cc51f43ec84aca62275ea22c9b3e9ac26ceb9889b3eb6c3a93a118ee1483a1dcfa8709b3ae6253498cd4753e8210f4757aa549e87f8f8751fe2a4cd1762b341952a31495b68c5254fa16526b159a2545ad644adb4a6aca9a92a7d26a8ab34932930aaa8c55945a194c51542daca6230c958eed726a4abacfa53d4138c4aa75ea1d51f22ec56696477a1a4f93d908ef1de471273ad4e62ad43b906734350e31d2143479a7cd616aaadf44e9554d9143eab2b6d95b622ec52ac97669a4455ae939d60755f5719aca44a90e6b937159886524e759d498a56da12a934559a79047e5671dd471d54b53a88fd553a51ce323eac99a752d6ca534acaba36341536ea21ccd14e3bec559282a5ea46d8d424936ca7522e8f9753aa543aad67b09)
(k 8 14 0x16510da0b146293a5909b27d4f29cb5628c54d4b54ecc4646da66875989e431ce39e8669af3724e6bc7c6292a1f6ab132ca4ebd41aec5116f5554ea29d1722f33a68ae9d499c5ecb3d2c87aa7422deaaacf44b56d62a7a8a893b151522889b16fa3969a6915338e2a7998d64b2a9a256da5b4939af65534fa27ac52559a3ac4aa2a3366a9e97d5669b4f07d274659a8658a94f5ccbea9b8b36c834ab0c639274f843ac6ac9f5ca394248f3354a94b57e2b5d1664f8cd6283ac54c54a94d72ccc19d596b8d775ad663290da3e96a4a89d15413fc19e85720dea282d4abb3db286df6571575c1aa9d43834d10e759e86dd54f54ea54b238d8d18eaecf45367a4ebd41d6ea5767b552d49993a1d477d367a94a566309)))))))))
(br 58
(br 68
(br 98
(k 6 12 0x1ae21e4ec11de7189e38d464389ecacef6dc244f95e25e2627e4e22e85a2c9f146ef27adb18229956e3849171b64bc7b27ddf0950c849993b44d2750c3425c519b4c11366b9261295)
(br 74
(k 5 8 0x3cc248f90e759ae22ca745dea0de4bb8d2984b041ad1f7a86b47e12d1)
(br 86
(k 6 9 0xb4e54f5063012266bb644389eb1d17aac2445eda3d6024f4f510f5584d24b4a026c869d4901c09eb351172d4d27a8d71af552d61321)
(br 80
(k 8 14 0x12f4cca745d6514e8b9a355133504de8b94e4114e688d1aa893b462a26a9086dda52986ad44fc5ca718249ef244ed2d1ca95457535bca9294835cbc8714edb23e4d5656896b13b4819d5e43936d111326da23046d29c5ca71ae47e26b5908a721ab55b672691deb49820d744d8244ed2db1ae57a26ef27e6a22675b4e1a1aeef27c4b8d734c3b18ce6db9089ca9eaf49ca6a6a9086d8f44d156d29cc4da27d282ba93db296313eb2c2cda3bc37935512c8a33043d1e4baad45a8f3652169ba3f5514658d0bb2aaa6d0dbaaaea5d55516966921ce85b1c9f36c7793e38db64dcbb47d8f751b677ad64243cdb3bcaea9aa4aaab2b8c4f56ab2c2da3090de53a2e1bd172c86f45c5d946a79a8ef27c6d8da2914c428da6f18f171b67d1a6a79089b19c7793c8736da2f5)
(br 96
(k 8 16 0x1464bb6c0ca949f48b425464254e4ad2eef1163695e5392f1712655946424594bb1c3c98e94a7ca7a2e539b24f652b48b512e4fc5ca72a93327a9b8ce8b2d4a72ea209794a67b95348b4a528ba2c4b95651b6cce8eb44ef294bbcfa28253bbcc727d1722e29e7b7913f697acd45d92624c3ea3e8b5580f8ca949f50936cc724e8aa2d4644d09256c7176ef0ef5792b849ea8b4b87a9d684bbc7aa2d4e31c57cdd3f2114e1ac877a8b38ef38e3e9727e262028ab6c4b926e35795d0ef3590e6dd353d84b446d8f338c779e671cec739c727578a329c94a7dae5f465252de9f471acaaadb449ecaaad65d60d72f1767188235c8445a8c639de877a8b55d48fa6671d9442ce32789f359b629d0e491c699df61349)
(k 6 9 0x1172170d0d7869dc2aab2c71b653d5e36c43bce4e26c8fa5e26d11b62edde638ef42da236c959b6216ab23d163bb5c5db4e4309))))))
(br 108
(k 7 13 0x1ae411a40df4f4cea2186829cb349c8d23cd64348c21a3313cc54458694c68244d4b849092634fb88799de9ba3e874bda3550c225c9326c68917312096108b308b331669132c2cd29e45cc4f33524e6bab242571346aa8a884964b89858a851161df133e82cb9535a08b2a6b139983ccefb28ef9ac4e2e59421c7965b96129d)
(br 104
(br 74
(k 7 10 0x7f2ec8dbcc8db6c9e8938fa2aef212438973eb8c799b615edb3be3610f270978f9df09718e33bd8e6711f668fa43863976cb8590b3047aa26bb1768aabdb62851f0978995e849f5c62b2af425df371c69c90b38c61848618c8579164b924639ca610c79888e6d348c738cf29b)
(br 80
(k 7 13 0x874bc21c9b79c8426c7d85b6c4dd2f25f35595c685a3f131c6485364855f4907a05a3d2d4852089b21cc242c9338ca2484db11e6b21c520af719df2125e8993c779ac1845571a1c85b6cd20a249cc43090b4d4f48990f371659e934b30924e44ed22a92744eda1366713693988ef095171c6671c677a4e127913157a267a8af3d4b21ec254f45984849cc449c24f339)
(k 8 14 0x899970b216db23ef31dea68efa083ec86f2b2a7b5926221e4e1f51f6693f24d1f578af1b69395e7d33485cc4934909244cc33909b308bb24ca734c64859b6938db44d3e5793349c313ccdb3bd367922629c47926cb859b612e6923e9329ddf09212899b61366979913425de850cd2ab594648d9c679a1e89da4aaab244ed32106b21eab093489b44d39465093090944c53889d953580b6ca4a7a9a8fe53bccef0574bc9f579a6e31a66688f63c2cf213457cdc57a129bd549ccd4b2ad)))
(br 80
(br 132
(br 74
(k 7 13 0x3d1b43f8da511ce25c8e65a46610d721cc225c7a29049985762746d6395e4b9a44e98e9485e29a7a36c47b5dea2bc8771964659ae7903d1b5960a63d49cbb2890b39cc2314c7148bb2bc9724649b1cd235cf26709f1f4af21dc632dce4adde256bb6bcdc129292746d0f48213abb28861177611eb29149292c8f351)
(br 144
(k 7 10 0x2d4a31ca3b89e5199f25f512d5b6bb1b919c77cdeea4f4671df37aa8db5ab044b90e42d1e525260c22993ee3ab88db8c46e7abb42e821365a9a52f42c9f95b1c27b553d6ba4de9627d761cc9f4bb4c44db627dc64bc39a9e7b27ddec5)
(k 8 13 0x4e6dab0cf425e7a96a8232e73651b62bc9789946c52de938694bdd48989f9e94d5053922f3d7a98a5bd2725eea24d17314719df759b8718da42cf4c509f2a92725cdb75269649794628e9e28e6e267415848fa66a3db66247d0b52cdb23ea3a68b090f3bedb2b47ea210e6d9463cdb48fd946d8f34d9cb942887f21f3e3393622651d053922f3daa94724e95b8d1fba9796440c8523090a3ccf6ca4f48fd4450551699aef51315463f750148d3994a67b653688f4a4e327a4f479aaaea4d1a6659af512c8a8cad311471f72d74699de34c69cbcb2a2e4f9673d3593338d0b217313bc97a2f3d6d88fa7a69196699ae7b4bc5998e6dc2d0e1c685a629eb6c6bacc95a3e97bbc33926c751885cac6d8a61e8eb3fb2c47b5c71b4cf349)))
(br 60
(k 7 11 0x2d463c5ca714f690eb8b94e5aca49eac249e6e638a77190b47d1523eb529d17b483ad274fad51594954659ae35c4d9296b9846b9be661cceb49d4e34cd78bdb46b8729de6d93c8fa2a631826ba7d6a26cc123647a9294b5e660e647b5d4f31)
(k 8 13 0x254a3a028aa3f1709f9a84e8c2cb4a86dd3c9f90a1a7d1217a90e75a9c47d3123e85c4e6a2270b47e1a42d1f45642b51e64d8b55789ec5c77a9cb57583fb6c87255ae26cd74cc2edaf1729eda4cc6dad4a798887216db25472a2b213ed245391719f545d61bd1757877a3ca8c6c8bcddaf6d1754049d1474137895998eb53cc692590c54550d2a93329e6232cd73e8957a90d4f462c843148216db42d6d33114e8bbd413e956b9967d1491729cb526a7d05a94edb9a8eb8692b6909b6d8ef31d0e25d2a611534bc9f8b8fa4dd4e35d6b21348629ea5527430ccca70f5b48c3172cca44cd17578eb93a2629e6234cfa34c504dec77a93b49d65454f51f65245c9e9374ab2c4e9315aa2ec71d67a92189b4c4aa7ac534899a2eaf21a9bc4c14e2e539a472cc4a0bd4b339)))
(br 74
(k 8 15 0x1de8f31ce318f511de72a422393e336473711b759ae6d98e7185790d47314472677b27e6e3d6a246c534cc6338c438e357cdc4e9c66399d5124d2420937988d72bccd123538af99cc4578afbd88e919f493291ea334f52be6e104f5a88ef36ceb19a578c4438f33e91c44c9d29cfa57c8c9f2489d08e91c6ce31de36c8e9193f371de759b7512cc6487871964629193ea489f1e889a173d28e8fa16f5239734f4f53bd1f38cde27d2e31c5118e6118e71924ce46c8db9cef0a9de549a7a46e39bc246b89bb5caf9893746c6da3d9a79)
(k 8 15 0x6a475cc475d6457535524932924294ad22089aca489da66222c9f10f273ac49abe926909aa5a4eb4a52348af3ad2744c3ae933dac839a7c931268315e8f29e6279133acaa2a0959b2a5a253591f531ae851cf359a4c641a49e906422fa5112e691269309252a4a322928c96469399490d294cd4c25d84bee290a828b88bdc46d484d3591174dc673494145c9349293197a82ad4d2d555a49494a66b314ad19059a4a32f51b6879389aafc7d26e2fc6d9de7d34d65198986d12d2c86736dc436eaa5ac845a91faa91f19cb5b2d26129d))))))
(br 52
(br 92
(br 66
(k 7 13 0x43ceb25caf18c25cfa3ad4e591365792e1129729c9b869b412c5943c2f99d3a4d92e378d38bb1c4ccaf29dae435213bde6878d33ac4e95653bcc6624c4991297126ae9132fe66ab1a6a7c28ef34c53bce6e274a7338f33ad368b1de1266321dc6594b299b3d225e6d1)
(br 80
(k 5 8 0x1a6a722e9a86f29d177aa2a9d0929cb144d62a7d)
(br 62
(k 7 12 0x3cceb45c5cd130a9ba7c4592eef04fa5eca25e5224c3354e1e44d499c76509e4ba4e9ca744592e892287912529224778669ba74cb351de688aec8531ca88b27cef346ca10e909496688487ea5399ac542272b4f81ac49c4d16f38b88744ddec5)
(k 8 14 0x10e90cd4f52ca4866b151b25689738c7f29c4b93e27c9a9489b25caaad14e29d2615b291346a4e48acd9a8d113e470938b93ed714f1f09326c9ea7cd627e6227c938fcd4ca09f9a9547188b34d4e3acfe6d1e675b3429c9726d1622c97778ef38d3e658a9e41fd864594e4f51f8b8899ad1f18e8b9de22c669b96435a3e305392cd24ca4354907f2ca933d4bc4ad17435e68709f799df1362890a964f17e909cc60a5c34e2622d7f790339b5496191f8b8439cd275388b09a33a7e664511f485164f98e12c9f11619a6e59229966a4e4ef27c37d3ca70e63ce72a794e8b0977591f79c5dea21c79087b2d244391797cd435a3e47c862a9d14e6888b94ead14e9d0873688693f334e9166a1ac9090e6d0aa9d8a88f91e6d275ea18f1713ed10d64710f1f0ab29d1622a8b1fd3ed732844de677c5c89ccd8a89))))
(br 68
(br 74
(k 6 9 0x226a7a2ec72fc8fab4aa8871c6af358af8fb4425dc665462921cadb465a824597f3d4b53a45cef31c7197e47d969d3469b09)
(br 98
(k 6 10 0x1169310945a6c9f1425909b0ef46e7b096d9794b53d4644fe16261564dc5c4dc250e6d1aeb4a720e6d70d76dcec8fc9d8210b46e7adb38c2ee7aacbbe13492661ae7349d82525694e5430d)
(br 80
(k 7 12 0x47e437d53414cd1579ae23f174ccd189890de5291298b94f69cacd431cef90913688d72bc4ec4e6a5a493c853986890de48590d8fda490ca72a36cd1434ef3e8ef1b677c8612b50610f55a2d4aa4a49ca7a2d0db31e2e53cd53a27d2123655b44fa4f529252575799eeb44a5b631cd334627650a7185396da4289cd4daf50ef484da1a32fb293b35e6b15)
(k 8 14 0x18143429e6a55136f511e718978684bbbc90a2c9aa8290ed5ea485b54a62a7d10e978f3939ae1cc8b7594f47d1312e253126cdd4bca533d9a84fabc4b9169b1364fb5e2a1cc3590e972268b7a994899132c83acb3352a9274d4ca8a84f45b212cb492d243c9f26c67bca93357a816bd555454608c23d69294889df6733526b0d80845e27356c949292851c6595493682d90bd6129d25aae9855553d5e48fda435e7b299a89eb6cc70d66ba3e8b23eef9095547cd7116779f48fa7a77d6421e2a9ea16f5a483cd1663c2d1f1af29868ab25d2711f4bc4c43cd686a6caf688970ee63885d544a5364b8f51677c84859ded10d79ea668586b21cbf8fd2612b513e10fad4f555454aa428f518e4fa2e6b26a3ce2e45d8e4fa3d1f8085f9de852428989f358ef43bd477ad612ad))))
(br 80
(br 154
(k 8 17 0x14f2bd2744c2549e3da2a6994f312628986b8e3bdde4569ccaa931bcad4c20db394e65a996a3aec8690da094ee314e8bc7c4c56a2ae830b4e9a929689bd6ca35d3b0936393e2d52b318ada4a589d405b6978d74ee7a30caf35d2a202db52c1ca9d405b69792ba93e90b52cbca024ecbc4eb6c6ba5663490da4853a1e5212b46a4ae2a36d212773d5a89d2d48735c38eae95abd2a10e6da7a30cd74a9848fc875221d4b1375a92adb484fa16ac326c4ad9c4e97653a023eb6c538935acf66258d1b31cd329e9d7aca4a58d7978e52d5b6274b589a4243d2722aaf35c80c4d2a4877a13ac31774129deb39)
(br 166
(k 7 13 0xa71a286d2c639a33d21b1318e35d27426532121a90921434b52a94b2132172a7489a427a9f47798ea5a7a89b1494a1a18a68984670ce7b16a33a0c7d5d875a1ec31d687b2d3a113629c7392264e92971c9c418fabb578759de870a0c24c33ad76344ce771ce831e58e39c8fb8c739762748f8592971b2c42d0ec73452e95)
(br 178
(k 7 10 0x6bd0435cfb494e42ace33e8ef47d3b0924e84a7a14e9d1f6724fd374f52f13a5994bd44de1699a3e31c93cdda2b510635cfe30c6ba58d749c6b9de8fc265e524425274e9650d43939898c31b72f44d491667ac50d121c79a58778f26d3465f15)
(br 190
(k 8 16 0x13112a30d8a13a954356a40485880cad27c1b4e872bb3b0e665a1aab22b17a091522b6157643690da4e8c598872a1cab09d7298ae34ce83090f2908614046d13ba0a9e99a75ca34eb8a770b4cd1f5a89ba3e98a7498c052a1fc8b8f6418fedb2966b29693a1c6ba4e5a461b6a629562d244e8fea5a5e43897a570d26e8fc856a13a597a8909b62a3d4caa92d4e644fd864dd3f8b8f510649cc56b6910135cee43906611aeb6a62793527ac852b292aa31c9d1058a5aa2a35d233bc80bad134a9552d436a92c5849012f28fa03550da4e98e1b482c524e57a266ba544ac56da4566339)
(k 7 12 0x4ebd4e5254b521ac54547591577895799275d55d4550d439158bd04309555853a5862b212427a83bc856a6286121b6916a4e95f214aca44b95513a4b9ed2a2ad29418b527c97274fe274c52aa2ca550f09131728b53145acb45852d4ec86d224296a753d1ca9eb161227ac53d652272612749cc0498a7a4f652424a75753d9cbd43093a94ad4b4a1a5865a5b52d436621667a18e6118e869cd4ba4b175a2d)))))
(br 96
(k 8 13 0x5258a9b0fe97116a725286a4c3d91620d3e3f89b49ceb53926792429a90d17f47339210fb355d8f54544d314654fa1e3ad134846d29a94c34486b294a13c12099521f7d5348a91422afaaa9ea6d16b0d1361954e3e929366e2aacd662454452533526b0d8090d226c5113629945951e3ebd43027ade453cc6d3352c8db09a9b9646d97e2fe8e67116639b7012a661a66738c3779a70f121779b6bb0ef359b65fa7e929d)
(br 104
(k 8 13 0x51d332363f9271f1364fc2d150f346d0d538ef499e463853c6cc79e88da6c97308bb36cd38aa148a8d94046ce64aad848a186fa0c28ab0ccd49d13b28872825967a23cc2852c3552d2b2c54da394b55544d9154792e2d13d6695523d1f93a2765226bcad223d9a1446798cd4f2ad08fd548abe8f33bc4bb8e9a5251936ca3a3eef1966d8d70b17646d6aa708b799de931766392ee3308e3464212bb2bd1e6391f31caf719146395eb8979566ab4d293359e88ba6ebb0d6af11f5dbcc3591e214af25cfae3808a0da4a490bb491447d31b48e3a4cd62a95)
(k 8 15 0x22ca727c438da86a6c4d89f13f15668558990929d174388731c89bbc66a7d0a1ca2d1cb652269899b353cab4399131887324f992c88744cda5361a169cadd44ef2b6d4a559137bed04bece41dc9b4390949d7e49c9b3cd35ca1e685c9d0912b9391379a1677b1422cef2ca1a65b28730e6551e64c51f4ae9a9c9573ccef53539a794d848f342cbf4be82e514d2ac36aa256718cc6749d0926c2fcaa9f49b7291422cc7198ce21e4e8488b89964b28a726c8b0d4285f94ec327a9797e9b11677c4e6a9d))))))
(br 68
(br 92
(k 6 9 0x1eb490ab3509f8b8f5a4a1a9d04927439aaa34c9d9c9566a28c9d1d69f26a558a9f44f98e0bf9ccd549458128aaa324c9f689943993354509a4a1ac5)
(k 8 16 0x10d09b8ba1a8b136c717e638572acc7209ea9514f45dea9ca52564f5a48f54a8429045586a74579ea27c8b10e7ad9cd6575494d51e8fab40ab355690d4eb644d95e26caa1463bd27132269b2bcfa1b69b7a89b15e23a3e870d68fbd52ad110a8a917344909295e66a869a3952a95147d794a42d16445d3b3514d42b45ea4a4248c290ef40ee6893e27ef294e566a551a2850d734e6a4853968bd4faa1146688672a2aaa9a3e90a51936bb0ef519264dcae4212f4d946bb1471f42e9242d4914d1ec842a9ea7d25e29ad7908b285508551f46da5a9e841a8c9f90914590a322aca1de55216fb4962897aec639de45cac9f0aa428c727cef629eb494e91736cef31c8fb448f8b29d18a2d457b149227d0f4e4594e9152b09))
(br 80
(br 92
(k 4 6 0x22e4f9fc35a268f2268322a7d)
(br 132
(k 7 13 0x3944d1ca9d03d49d0649927be8efb288323c93728419262d13d35a27657a88323c932a9b421cc22c8491d62750e6127a9493a59a6a54398d3559c62ecd3166524e890d45290dba48b2c538c42dae699c6759fc2ca76fa1ae559ed4134c699fc69b8c9da6877a8c68c4c68a1eca8516a7a8d752477c844189ad1a685190ee5346ca7d)
(k 8 18 0x2554d0b436d4b9aacab69f412a61be86da569a9acc4989641dc7f21d2a428406fa95434722ed271b4852486111fa8a92a7a668b91530df54d07f214b29b452410b6da16a851866d06ba556a8a8b59a9866222a594da9a9849ea6b2112a8f8b2b0e9e29a955ad45ea454952da7ad44614844aa1a3082d53642391826b895c296a7a85a35caf4c4f59aaca493e8853d4428851bdeb512cca413a414289d4a4490934d2a2a69052a1a72f27c415962a4d42569b6d3e8689b47d27a8989d308fb65061925294a8fb4d13a948b3357a813a951f4922cd348adf66339)))
(br 92
(k 8 13 0x8bcd51508b35c2ce315a0d44f9542a9b42aab66a38c3ad3ecd09f3f9b62a7921e44d1e3d5153f8553d5154591722d0d43827c8b17454f21ec3790f1bdde8ba1c2c93e7f0f339a72939179a9654d5ea2b5398aa2cca9d0d92748a5c50d0e49da683fa2c9f15e5983266a4c4f91677a2e9d328f339c9f92f44d0930cb3a9689cce569f10949a263596f27949a5bbd1762877916a30f245a7c9d0ef45cdaae9a395117459a24dd3e77d962a09f9989986acd268cd304a5946551965227d398aa4c3ae528a9fc4fb8c79a1e22d7e2fe668ba766a7d)
(br 108
(k 6 12 0x24c8f164669841551e26a554d9e44f8c244cd721c778c245a6d5a850fa1fc874c489909439b4779395d55524e84d95ca3948a44d81114ca7d10e898e384a14b211e7349c87425350fa84a14f29d)
(k 8 16 0x9329424136931feb23e9e4a68f5be8ca49d6d1f486b343ea6e639c7593c94d5b4a6a6a7d0fe5d9015453d85a2a71bd43e9ea5927a8a8fa536da79a481ed35492bac0ab3012da1c96d3c90447d37bc94d80b341e66a1e4415243cc069a7d9491b3ace70f2368ca86904808c2a8bd4229294369a7d8c8590c2451c69b8aa308e39e83d94a934d84a5449cfa595ea1b42a85b6d21e5d9f416aca9abd4194951f5ea59a48552027d0e6520823e99495292f58c9790da4ad243d4fa2ed275352a5984a74799de4e49213565849011e677a4c7f3c8794250a1648c9b426dc679568f526a7d4c4a693d4047f38c933904995e6e4798e26c411f5c6790c29e8fe498f3809c71929a1c685d34453084791485d3422a9ae39ec252ad1)))))))))))
(br 109
(br 76
(br 98
(br 83
(k 8 15 0x13b1727e51bbc9e91e94a1b5910346d3a51d3c81a364b91b4890342d1b6391b51b5c778c728dae4dcec42c85a6d8e5192f4e8a348cc43e91b4892e2372b2723ccfe526364c6069121d3a6391b4c485236912569d51c9c5253a978a4a764e0fe4b8974ea5263cac63cf62e8593d39427ec31ed2f5453353e5698a7b49256370904bce455a9e97cac918b89f20c918189fb1e16097a7b5c9112753e7e58d3797cae36cd)
(br 80
(k 7 14 0x9712e49a127324e49cd26687384a63494341fd3e9504dcc42da1709a4a1a4d13189839d2495849d42372b4de925a55140a1a5250d254d252495849334a44a53e9543424a0662b52368692b94b0c25f1b6ba1e2924ac25de43cef61a8c898e74bc9f6691735d3b49d13348d79888da2f4925612ab)
(br 81
(k 7 12 0x9b0c31c69bcc53e2cc95a0c93b8d2f0f1272ae6249d0d31d3781895a4e94b0d2f8780e2972ad3797a1f6f27e97ccc399fe36d707b3fa1e24e569784f8f749434adb5e4e4ac3dc9c8d9c69493a559fc1ee4e97d6c93848e324c9f4bd222750d25693ca586ef)
(br 85
(k 7 10 0x1fc933bc7d12b9392b63a2ecd13f1272f8997e7385fc4d3b8b85f9ac73a0463cc64e9b10a8d89345d1b6384298f2710a66c6ce609f669cb3324d1644c97c6d2ed722e545434adca11663974754a8adc9c97c6c9784bcacd7a0c5e9309)
(br 89
(k 7 11 0x4ec3d1b56445d2f4f21e4dcec25d3a1ce814346b61f494890f34d373123677a2f1309f23c7721c2c9caa4a7a98a5e1e2929721dde46d298bc2421c9b338e62528d99c5b1cd6a42839b044fb952227c7d23687a44734e881434738eec10e69d3952f27)
(br 79
(k 8 14 0x40cd739d0f1ae799ce25dde2f2062872748dce4549777894cad37879aca8a2a0e27292b1340d8e1dcc7408389072b1dd3a8690f3ce527f098a6dce25a9740c3d92f276b898cad3787c2c29a911a5314b61a948799cc9b27a8b9b9294dd2b7392b4de1f3312e6190343e6225c5e22d73252c312297075536924a92d86cc616275c61224ec0c5266284c3c939494366284a2c973588f0d249e630d4a44c6521a53186ad4d31494364e89a7666bf)
(k 8 13 0xd2738bc7f42c44cfe85a2c1fc833487fac88b21a8398889cc50e26349093a268b99aa30d4884ce929d10a256971b4a612bf11b49c9ea9e8c91b95c3d0e252d744c86bbd164a51b434a9a1aef0fed741b0c41a2644c9bcc57e738c377a4c9ca3212f899fc9342ee6526624c4e710bb9a62c7398652269ddcc6b293319b8739bc49e66bf2e661a634f4be1a25e61c3c61a5f1710e63c2c4de4ee721673cc6529b2b2aa8c74dd299c90933656425310ee3291209a495922709245ca0e6458f641b5c4aceec340894aa2d74e499a269387161a44cd26648a7242ce795cc61a97)))))))
(br 102
(br 83
(k 7 12 0x9145c94c9c4a62e4f5298d8a0b22a7a1b1b21b1748e5623d2748e72af21646d3f9e88dcf50bc292b22f3d4a495c2d2a63c2cc35272549edd4ea20c9f4e44fa72952ea86a4e759a89fa7d398ab1c46e668586d526523029c8c33d4ad371c685bd4ea1bc1dd5e5b0ea348b2671844a4293a9e52a2ac8f15f2f11f172568ba6e9fb1c9193f278a93756c488c34122a94c9e6aad)
(k 8 14 0x28c9c86b9eaa227d2f949274bdea253274dc9ccbe6a0e451cac55eba619fc879ad0a5d4f50466f0faa325e11aaf593aabc979ceab236578611ad2a2e64ac3e6a2872924f3928695d255915ef50d647a55353aab49ba5e262af2b61e15ad711ee715645d1e8d917868ad9babc8d91e9bc3e6626a4a96a594b5adc3cf311e5a92f5594256c5c419c647c6e529314626d2b26e1d53e20c7f1ad2ed707524e56c7136988c754e569bc3d6a13e4b9ac87a4c638c734d2e4a531545354f9d55b0b13d4d84fab66e958978b8c313e4b93747ab4b587931137a89164c48f3aab4a32ad8e165434c43ce627d21e939ac1f5c63b8ad1ac3995663cc53621f3750d1e7524e15663cc5364788b9ccab31e567f21e1ae5618f314d93747a4d5f15))
(br 99
(br 132
(k 6 11 0x2d4a10a73a93b310975a839a4e4bad5425194f2b21e2864ee30a1ad4a19594d2d663292baa4aeaaa8ca2852a103292756b3d)
(br 152
(k 7 13 0x38d0b27471a7aa10611fc938094e284a32b4a7858c142d3dbaa549ea164ad54116d744c3ad533da569b3a9264e87524c9d9e89b1fc9d25626e1e9394ad489a1e44d0fbc90fa487515e9d15a4fde5c60eab5284404ea53ab461a76162aea7dcd5f13e7193a53de67a54c9f26f0b94cd427d5e15ee31d4a75692b21ceb2bd3a1fc41a4d6b15)
(k 8 18 0x49c9393661a264727a5193a4ad3d44d5a590ad94a16d7182568af2730142d3a14ead3289da4eaf1c685c4c56b5c9b3a9278a8c344c53a26592168a8e54553a60d0c49e935513b0d0757194e85a84836d22a4f95615e539d4955089324e89c2d155a94f4ed2744d3a0c30113b29454368c2a718693a7689b8c30c2d5a25f3528252e6b0b38d1529e89cf4449353aa564f8609d5424e94e505c68ada4aba6aa09c68a8d72bb1353e7b99286759ae93a7648d0f46e9f2915b19ca9294549f2ac948d750e16b52028a893a26752261644d3b28727719271854ead26e29e2e1664e9dc086122aa71139e8c235cf2750d744cea4aa8444ceac11869393d89a76da69094a2b5d578e35195627a51b0c87186af4e8d74349d24d3d1374f5aea18932261b0b4556a4549ea2a9d202752264493b0b1158ba16a71869da4e89b8d5b59)))
(br 90
(k 8 14 0xe725cc334c989318da1abf1ce8b8c340967236b3a48c317f319a84b93e27d5ac334c2369bacd432eaa6cc6929a8914c61abf99a749598221ab326d5e4b8989950d5f8ab6b53d09b9ba7b59424d321a1950dac89584afd1212e41a56c32929aa1abf4eca49593f4bcb89275c4d621a9126cea9f1494d53a22c7532ab44c5378d8a4a455986d5499a4f2b5f9274dc5f9bc93a6e9f060a5ecea8cbc2853e4a422e4e4be670d26248c6d7e7524e998978d8c3399027f0ca4bc5661abf4b9294da25ae10994b0c4ecac35e7a2569a35e6a2fe3627c974ecc49387524c9d98cde1f0b2869ba569d89b989373ad3127c9da62af6984ebd44d53b27252245554ae364ecc57e263290ff1b1494d57e2056645d2741a758715)
(br 95
(br 78
(k 8 16 0x9e93cacf309e81a4f0f24e89ce4272af899d675212b6a7a9c9e6850eb44d273add44b90a939334a53d0eb6d9cbd44e5ea2be6275a4f1504f40d394c4eb25e3ba2f133a93112f294e5ea42484d54f5428f53ac99cc62a3ad13272f50a798c54619d6899397aa1463711397a88730e7a27ca78587d5d4f5998eb2ab2713e9ccc62ad11591f491939d62172b4f612123273a8c32b23ec9ceb257094292721680a16aa56498a4e759d6ea2530b2964292f1b45c859335693e9cc9dea3ac50d37aaa1e246572717546cc62b4909199a521f46956493a1680d550a0d298abc7d2caaaa44eb0d2069c865619d62064be65694e62621e4f8ca3a9a4879f48aa464e5cd0b405294f48790f809495a6169ea52651275793d489d430ef630d3f159885994e6122e97d2ca793e9713f274e5eb35)
(k 7 13 0x489d50138c9324f151319a89740c87a57273a926194719499b9558d9d4958087525475a4e98cd652175278aabc85a2a4251235c8f4a4ea9f17124f494d4ea49e2aab15e449265386b4cd152cc4b95ea78d9152cc9f47857cbd3742d338688aabc8b55b441a5264488aa6a654887529cf225c652168a9128f2add644c650f248a3da6ad))
(br 97
(k 8 17 0x25e1ee31ac45e2a9310f3e87340447c54d60e647c54fe23d352551549abc49a8c4b89790f4bd2735b8c7f24d5e518ef21b1749d4ed11c64995e459461c653abca37a90d13f2942c87b8d0aa1049d0e35b8c8da52a721e388f645ce69357857b8d1654d1b38c23c6172a6a6515f1548ab49f92b879174790f49d3e25660a5f0f21a94c5d2e22a79087a465914cce35a14428f2730ca7b0ca689c48aa524bc48c9dc67d099d3dca9a9397aa2a8f5782c90286c8c9fc6c48a5a24646ef1ce77cbc8681da772b2189a9951548a5b1713971898c2e9e42e5727539396049ea27591a49122ea1a2621ca795b955522ef50408572a24f434aecb151de8b93193cd55a25e93a9d469d)
(br 96
(br 138
(k 6 10 0x2bc879465593e4d86b5548d90f9ba5255974730d63fa7d5f310e75193e0773aa8cab27d222ac9f4d931122959ac3e92a2acee7525689286959fd5f27)
(br 74
(k 6 9 0x166e324c3daa7295b41faba77d648587f1ae0224ce342cea1cd27949f49ba5e879ce4cd294983fa7e17311c64ac9f27a98e565309)
(k 8 14 0xc3010559ae4e1ae12e309f93a124acf313f29292acc055e55a245c6122cc9f93a74b5aba309121847325cfe498974bc25e4f0f718610e67f2b28911ee329652cfa2ea4e6624ca128e162ac34e040ab34df54d448db591ae5995625d5e2ae4e7d94b94a993a26eaf2a69bb5e0211e91149739493491a97abdc638ca385838e9eaf11e808899489f28616d72da2055d9e8e3a4c245249f27652245c685c9eca1464fb5d3b44c2ad1e25e6eaf24c5093e51c2c5254d57b8c6ba4e57493a5d5f29729494f4939228995d24e24d255ee3aa9d42bcea665690e33aca4949ca38d0b4a4eb953e86ba4e7d1ae2764f9924e85da4758891f4b328dae9d84bcde4f29c086513342d3dbca92754890f21ee31af0b4f4a9a164fca66335)))
(k 6 9 0x1155794f2f43c4ec5c27626919158d9234cd1529e4e21a9ba36af13d456825647d3d65e46a5e2e22a4553b3153c9b12e4ec9e1ed1))))))))
(br 68
(br 70
(k 8 17 0x4cc13cc389e5357937171364562e99904435331bd5e690a7b8d014cd152a271a6680a2bbd1339b9c686ea55e2668ab5c455ae57cec8a8eb273ad4622e5f9df133ac99a2b27559f414e6618e9babcab8b89baa677abc93a8cab3ed64a48a4d94ea38eaa4ac24aa8bf27cea0d6bb4ab445f87aa271743c57b2c75a26bf808695658212134576f508f5d97ee51ea2ecbf344ab5584a743493322a99c5eb207aa771743d765fa3e02ad0c732e6a45dca45ca7344ea1aec102d8e6551d576af09f57b2cfa176e518e609d6122b6ef14e5793f2735c4e93d47c5c37a2e28c8f53b1deaa1)
(br 64
(k 8 13 0x1bd1712928dae75ad43aa2a194754544dca36bad6b22d22e228ab3084b946d73ad6a550eb44d5656893a26975a9a41de93a269724d6a0b594a2ad710f271deeb518e7559f4639961431ad8ef544c63a3d5b0118a07ab53488b0753ad8e65a9c34ad4aa32c6999626ed794ad4fa29d292d5eaa10ab60843c9d135d893a9cef43d6ad12aa28c73aacea07553b1c72847954eabb50826d46c14a8952acc11ca4aaed3a29c35d0f9592b9986bcaeb6bb0c789843b1e570b13a53843d46d72846b5dcf4a790f484959584b976d79eca56b09)
(br 46
(k 8 15 0xa0a1249ceb424f6434eb42526a30fa456828b9298489b3d8bb10f7191786a5d1549abc244de1a51612b2984a7c4ee2a44c32d051644ceb4ee2e3ad3b44e6684aac2ae4e8993621cbb26c35e829793e31cda2a271d0c97cadca45e924aaac6b8bb878871f5dea384b14518a326c93578ab4353e156470bb559ad2ad11c60cd2f39d562527d4253e0c66d344349cf351c6479ec9324e9f7a8d754d2f26ae702f4ce6a6907d429ea44e6a9f11e932a884b9c47a4c7b0aa3ea7cea38d0112335117425562bdc67560829cd33522e2bd4e849d48511755b5a2c8ab13ea72be6a29e42f56390142c57cd45395e756588726c411364395443936691562ee9221e422cc258aa1)
(br 40
(k 8 13 0x2ec5f977151370b2b624e6671887858731156baac5da3e6a0ab4596a5516ab473a1e4f88727d7e698875da744e9361f4bb4f946c518e22cd6238bb22ec7478af0de2b62e3ea1c299163ea7c3e91699a2eab4ec044a93651929438a34a55611c6b1f52610ea31469b1769f05a4bceaab62847aecaf15e255768705a254e5a6aac2ecd62a9de9f4ec244982b8ceaf2ac49d5e879de8712732d5e9f4e8bf1766b0872a8d28491d2ad126a7a92f39d0a2749a9f4e51ae35efa853d87b3a8d73bc8f4993739d274f839b5c8724d6a5b44f90a47bd5096383d926b50e742d0e4993e55212756593b2532744c169213ac258aa1)
(br 58
(br 104
(k 6 11 0x24ca9a5eab0424f68f24d5e3ad1349d6554c47cbd562ac8f4fb043d96a13e87ccce342d8243d96a1035aee1295)
(k 8 16 0x525971542c6b9ce46d2e53aec25d69585514e6564f6922ecc790c242270b43847c5c2d91e7d17709256899294558e1f48b425c645c239f50947a4c1762bc5d334251e0fa84a3d267b579434cc1d7292a87b778c6699f449a2c3bcf643c254623c6f11e34a2d094f8eb0fa45c4c949c68aa6727242368e3a4c2556c10933991747847976999c74f4ed5e7588727cab9388b898471166b18e8f80ab45193e93a2626c459769f28d2226cbb25677a8c90917a492aab84b146b913525296098a658c126694b2c47aecc58b8c11048b98a5d99691176f5378859263d9a4915a863996ab24223c7b72aec1658216576531ca90ad423ccb2c89a6f84849d3e3daec47b1c93b2d4e0e33d90f3bd46bb0e6559c64d652c102ba1c7b278c64fb2cfaa1))
(br 79
(k 6 11 0x10922cd111399a023062aab20299a2b3b21c22d8250a132922612aea3d67a18aef18b1340d5649d0f79893c24a743884916c1286536509d849a2394c54558245122569a21f5420a7333444ea2d8335)
(br 67
(k 7 14 0x32c23cde53ab44ed0f4d9264ed2744d2e24d171bd5a1bc75a269d5d9272831355887a5c3ea3d5ec11152fa1e12a5b1644f378ab298c214c57b2c8f53a442a9a625237a2ead23d8e4a485b948b94e55658299558aa132a0a7a4a7f0b44cef3d6fa272e51b6ca182b52bc8b0915e2ed0f5a9424252ad1)
(k 8 15 0x1c6ad27456c0426e4e75a26c10aa629eaa11c67a9539593338e9309106d11ea6290946529728c1286ba1d6508a148c9cd73d462a669e9c709a48c13161a68d9413b609a3155a91534414ccb8aad4ca284ad7a9494358a2d21a778a16b848cdc71cad0d938ad32c8f54e764e49d312b492a9caec5fb8e261c48f32cc77acd444d7e65833c256a2bceb44c55855579b43955e8a9f4a18fa86ad5820ceb515e95688ab26d8a1e6531aead22687b2c5d8bb5698a8f50a4c4e95a579424254e1a28f2544555e9b29c47ab445a1e6998e609969d27a729eaa113650b162e26c47ab465936a1212a731835d3626c9357b044f5365794e4ec2439a1a7a98aa1948d7142ef23ca718250abde67b))))))))
(br 80
(br 148
(br 64
(k 8 13 0x13aaec247d1955758614ec32a8e745d951d693d759a1179ea56bb84a1429d8e0a4b328ca71f586f52d2a89ae4ae12668bb274a36199645ca32aca76389594d9ec24a692e42546c332c5388234853cf52b84b1f0a31dea9522e39d2745d8622d516b93345d560dabb21c989a64bb0d4ec525613d84a629dcac778792b4dd3e1dccb4dcb37383f9263b91741cac95b2d376393b143b2c24a6cc53d4dc751767f27a9ba62c56b91722e63bacf512e5db5c7ac9d4eb5)
(br 58
(k 7 15 0x1ae3ea1227b217a86d2752a35e6a1ea9521b654d5563ac96b5d09498a71f5094faec24e2e27d4ec70f257612a48af4c47d9a8794252ac10691f5ae84a4e29c609f66a425272bd354ab2c148f24849ea6a90a1ba9349373ea12079aea9b490523ccd50d98ad429d3345cb56b8a71649ec849584936c5)
(br 40
(k 8 12 0x12707b6baed3345c47946c30da2cc249385d8498a664aea7ac11ded2a5a6107a2cc248492bb88b351caa540e4aa3ea1217663c845913e6199a63a572a146c34258a85024e54aa21a4ae54d24dcfa8484e9246198ad430a669da6e1665d9caa227d372553112b51be85d974578b67a18f39544a89669af52021966939d3a2d61655885b5cf51765a9a4594986b95e7d1ae57b3430cc45d93a6995ef53d8bb0aa7aa2c7acccb52a2909f53f35)
(br 52
(k 8 17 0xc149c9b1168d9265598263898b05864d9b49da4ed485db0e62ad13b9e8bb29e6ecd12b608c327d767d0d72be9e43e7693857aef524f48bd3d3b49d9a29e62550831fc8f07d7792e4193a46cef45d1e7b07f23e2e9327d762b4ab11ea76391708f5d93aad29d86f512b4de9e93931be8932e92b4dd5d4b42ecf64235c57d3d3b29e93a773718642e9e9dcf4274bb24e1e30c938dcc66a26a9f86ad44cd3e45c3db5cc35d9095590930d27538a72d61a4e44ec244ea9cb222e9996ac1a4b1486a7a406ba0c29e86196aec63996af2129ca5ab52e85dada989ea550f6cd2744f885cc656b52ba334f5b49a9cc9242ed1e65984579e466ce6fa31cab0c227ed29caecb48f29cabc9e8afa7a769390f98ad66a95)
(k 7 15 0x14eb50af3bc9720c8f5d9a6f510912b37abd7669a14125396b9178498265a548ba122548f6b936c50579f48b425c6808b5628e742d4e871ea84909a9847ccca7425ce31533424a797aac0ab35182956b8b5759ea848f52d4f2424a72ccb293116538a742a6a5a93322ca72d4aa22c3ca9dea1eb3322ca726ab5988f52149ec844bd0a591767194e248e2126722ca561205224a12bb32cfa9f)))))
(br 156
(br 70
(k 7 11 0xfe57aac579ce9d23d0d21a49d234ac93a6cdc95a4751095244f54c576275866589566c0445d1e5966e868d739d0f8089bb5ce743d2623d0d1ae6596657cdd4e39d3b3314e346aa335091d6ca31dea23cab15f3731d2b3d)
(br 58
(k 6 12 0xc50b455256719a662996911cb311766898ef522657a62345ea590916598e7911732cc59993d4c56a1eccb539a432e6631dc623c8b9ceab1ce63a4c73a7d762ad8b09)
(k 8 15 0x84b94b6a7af52664aea22ad379e92618e95718f533424a1a2ca56024253b4d1c69982ca56037d0bb31c9d7acd44e95d4f5ea5a92f6a55531491a569518a49d2ae312a5a8d729d8b33be89d15a4ebd414e619b59a2767ac52d6ca30ccd1ea4ad964ed87010f54a8f5335c62aeb6bb1c68689db0d3a334cb55cce6a6911e8693723d0d3d9274dce71cf335453d558cd3d5094cc73cf53e39cab21e9f19a68acaa8a7aaf1514f55ec31ea4aacc4393ec77189bb5ce743d514f4e322e73a1f334986b9ec4a8b234a4c9f176a32cc8baae024bd271c68f22e479c7372aa9a92b0d1062493534a1259aac9eb1d4e434590da490cd868551cdb46396a698c734eda0aa4dd169f9b50d669a4459a69fcc451a9238cb24ac258a5d)))
(br 132
(br 70
(k 7 12 0xab15e9d2048f21f5125648dce28ce724659986a731caf9392b87b8c3a8c7306be4c69a43c2ca89ca52541546ea394f5a694152551b2ccc978bb8b85dd54aa242bb0da90b1cea35c8ba562ae5f65257554287522e590b23abd495d552b3d)
(br 64
(k 7 10 0x38c31e56bb08baec5dd450a4d16a4994e7185d23c2d8e251ad48511e28c822c955767518e7190f998772ca971dea31ec855da7424c73a756a35ce724c9d38d6625cc739ca6885af8ead7166739616b98e47c5d7635c5dc5d56256d74bc9588f5dc5d4f3d)
(br 58
(k 7 13 0xa6a2ebb31462a9c46d76629cc29cd268897608a765a74146c1314b37794ee31175d95e38c33135828f063ad4b292ac1858a31ceaf0fe68acdc653845e924aa42c129d8a871ae25d4b1646d2561e46c7323cc75d8e3598ef46c73242c75a8c753a4c629761830b2eca76385dc3dc6216c12ed1e9f2ae9f9de31cd7a9933136c54f65e262e34f533738c538d3e4f53338ccb1368f0c7908914a9c4d2ab)
(k 8 12 0x3149d38c2c9eb3d0b53953a4f58a2ac506da9ea742b950989df49629554c4aa9cb494edf4628b2555caae8b5968b51179592f77b16921494eb14b59ed946298e3bdc61ca68d553a164e53d4b52aa729ea5ae545a10b490aa429846290a4d1de9d1ae77d46fa21f3d5448d91e63c2c43d0a4f52ae312a2ca4c1652a72a769a5116a46cc723c8b8e6479ec5250a4f5514aaac55a7d763d49e8c7a8a5427d7657956857189521c7b15ee317657a3cc710a4a99663aad4e0b2bb154b517630aa295498ab29c4f5ae4f8d727c5255493211173d8a74395622c43842aa874d223ce32ad0b490920a49e9247a15649aaa544392624d8e28ce6719658a5d))))
(br 164
(br 60
(k 6 10 0x2aa7292b7d59442d0127662488e366cd49994e8b9a20d75ac2ce316b339888bc050b38cd316a8bb2d227514e16a7529e1618e75216024c45512275215c65d10a4a8b59899a81)
(br 44
(k 7 12 0x1d69d2433d075204aa1d4e5168811445d75895a54856195e2570b26e86cce4f6d10d27d2a4289d26a953489d196aa954e517661a151a23c9ea5438d86852ea442e91a30cc718e534ad2a26f4f5ccad38cada6671dd43a91ae5bcb1a554e51cab9a56954d53b311653150a29c29e7b35254d222e85255021549ea0295117b2a151acd)
(br 36
(k 8 12 0x950c36292a611374366625687858eb4ee7ab534485a2e7785a9a89d186c50f630ccb9aa54d239479996552151a42c578e361a148094e859c695202552ea44a890d274a7998878593b8084dd4e4eccc43a9b0b2ca9ac07521ca2aa3453a0285975227d165628a738e6a56c99a9ce34043db14ba38ca690b0118d5ab15024d445e029546b34bc8a79993555616395c60ba72a544ad5487cd60215735144811ca8d4e89d90228df4baaaa5d186254ba40d358b31)
(k 8 13 0x12713b2b13b3108d7281693b0f187579a87d29cea3349d18445d2b6199a914ac041848093a559a88b728ea1843aa452ae30bb306ca34a49d37b2a756a2d4cb2edca2ca80d8d7924e9d9a89d2024ea452b330ea29c5a95a53e9d0e26ceb30c98a56d7b8848c9ceb116d7afc2c53d9a6195e9d9993346195e912a85d94ed74eceb15f3515e75d94ea46c9d29e75ea4cd0cb53ced6a2749a8ea914acf41ccbb95a66978a729e3ba56d71565aa6e629d89115653a1c55a6e4e29cbb6193b61460ada869748ba4f7d21e53e2e43d1793d959ac5))))
(k 8 13 0x11e3d66e6126aa9a6f6511e7525e1be2e73a4e87a74a7986538fa154f5254c24d46198ef53949aa553a1eb35b28d129ceae30ea1d6aa7a8c730d2a1175d996e50e5baa1aaea5682394752565b0103b906bb2d4a7318b529d0e25a90ad4eb0b14f4596a21d4e618755965a35cef49e82c52fa5965a38e4215e53b8c5393157c05339a81566a7a90ae31c64798ea7053cd4aa7a96a932e8cb45ca713e344b32d5273306f345826596a63c2c659a2e33a8a71a4811825a9d49a8c2b293a59502344a73ab8c2ccad4086bb04cb196a745cea1d4852ec06d279)))))
(br 72
(br 132
(k 8 14 0x4bc6c204a5c6e7aa727a1d53d1cea62665d1c47525f3d5585d2047509a3accc52e2ea789587a5f3d8daec9e8d743ea70b14d1752a268b51c617576959e87d2628f2550b236931de938a387b8ceac11c611ea31689b1c69fbe843a769f29cd23bc1769f87b8c53c6c878f643a3ceac5171aa93d556c29886526c8f1e462a42729244f966fa154b52aae51689397630a5498b969a1c4c523d3113e2696498862d85311c42b951ca2d0ca0e9ca368b36534893a9c9f14e51b0cc12ed022d4ab2bca58e693b045391e24f552d64214ea34088711749eaa7a96cab4aaecea0e2bf0b22a8eabb3051a9d)
(br 156
(k 8 14 0x45ca70a78b996ab1a645aecb2a2a9ab0c3c8b2bea6a2ed7d1864057666859328658a8a77ad942eca7478bf32ccd55cd4d229290cdc538bb9aa42ab46ab49b95649ce735c4192aab4344f52a90cdd764f43accd0d09f99a7b375393f22c5448b5daac4c6924acde2ab5137538a7b28a728cb516b1321ecd22f3b13f273ab149896a456fa12b55a693b44d273d66a2ecb514e5aaaa8adf4195153d4b2a4d945f98622ec3808591ea8f5da2b35348559274f99c499c48f0c2458e7538e78b96acb2668b94e5a8712d461248951c4d2bb226d33a8bc9d5652aaf5059c5d862fc8bb0e661c5215dcd45f9764ed1761c551a9d)
(br 140
(k 8 14 0x1fce32669308d80933498cb6512f7189338d02368bb38e921f51722c9338dca2bc5db5c5dc9eca750758089f204755da5445ca75dae22ee9229cbb36a1a2cc22e4e8baedea2ecc33d50a10f80976539d4539a52acd22e5052f27c4fd2f8d8d79bcf54e0d79e8c28512a690a71dd0a388f6755dad44a9ea30cd24091a2fcc22acf5266256029e9a43bd6a81235762b2669769ea02691ce77a0499865b29ea8d498874dc9ec6c8f1865da047aa354ead13643d461275fa1f7d5353e093c3d2e27daeb50d749f0e236d74c45ac9c9e23d06a7408e718517292409f49790d4fad44fa5e73a9c5a86f1f48b2d4a74f89f39d0e4c44fc9cd73d8a41bca79f53e49cd75189f5a94e390e7538a75653d52435eb2e54343e94e954f90d254f6493a8379166997643d6a9f17e9b08532e6e4f63647a9cd2c5)
(br 172
(br 60
(k 7 10 0x859344aa745ac548a8b4668e524e954ed3434d3a2d62a2d45a2769a21d17b2a04809314e8af8a84d4049d15f15169174552db29a42bcde45a2e0de53a2ebf4e85f94e6bc2d155a8b5669d49b9c61d5154e9155699a8d)
(br 44
(k 7 13 0x12a2689f62a2a24c93a422ba168712a9f4edf445857c54f6455262d0ca62887b0d0b39c9f4e99b4d1764e872a2a4a9969d579171ec21c634edc6c326e71a4d5a4ec6299a56a1c9d9e69f24d4e6914621aa72cd8a21e8bacca36691743c75b9c4abbd3a194e525439acb1556a04658ca19ca3728cb8a99a4dc30ccb438c69db8d5a8d)
(k 8 17 0x18b7d0858bd9442dae8ba1f4d10b4e98a5f45a1ae8b9cec510f5da4e9da694454e168a91542ce360865254b521e8b9de7d4e9311df272a6d76283dc5d0f669d42cdc650c72cc4b34353a4559a8d093cc4ef4e88b9df3d27a80e2d560af99a7a9d27aa742cc514f019b94f0c69db0ca719a8b718b521515316c26349997e5d9494c54ec518aa4a630110144d2a72927a48e5908879de93a56629d2aa38e865c55d98c56fa1ca9d40424d4ec52631518a405ca4f440c05318aeb42756a405ca62871ac33d1965acc5218ae545a1ca4d274c540421cab3ce4e4dd274ce2f49292408b0a05495a8cd4294962cf477c54409ca86cb6ca3049d2ecab2bc5593a2eca7170650c6924c5ca9086bc2e1ab51ae77849a7d7e5797655a2c8693a6292166a9cea2ac32abc3950d268e29d16542aaa728818aab453b351a69)))
(br 164
(br 60
(k 7 11 0xc36f56d1273316651c2ce315e24d464fc548088b30dc62fc1a63640b2d4ead14e5444d13675858812631b197378aad44562e4556a568c31a4752354ecd0d24091a1a48d10ead23d7e4dce72770f16a3ec9d17659a69d)
(br 44
(k 7 11 0x499748aa0471926a3032c54ba34abc3292a9f14e28ca234b14a68de4990e2634d4d53e0b565535022ec65abc65a9cd228c5f9664555ecb46a742cd3e1748d5184393e6922a42a354ecd05a0b62a26887255214e96518666cd67a21c4d22a2d4d4a20e6428ca7ad95024853d35a9ed949a93d5f91b61d3c90b2d1aad)
(br 36
(k 8 14 0x13d156869631871b34c8b9992fa888da5e5450a3db5cb39eaec8d89f458692054e2fccb3ac54287a74389729c9faf85d20475a6c2c858fe5d9c62d4ea1876317671ceceb202859c74fde8aa9748d13485976719d4559374f8755ac5662c124e7a89f98869234816187d1d7bd4c5822cc9f3bcaf3d8bb10e4c53e511d51e42d3739c55abe9dc9d1743d969d01f69a9f9893d61456e4e9893b49d313089514df412bbac5e4f6521e8b8b56bd350224f5f29f174ec4d94e2d24f65348ba92b3121b2707d5d9310a53d5aa042d6627b3ab148d8eb12a5594f1b40dae2ac5da5c3a8ba46a9e2e1c6ab2669f2369fa9dce2d4619ae47acc2ed155aa7e1ecd)
(k 8 16 0xe342ca707a9d693eb53db2931a7837c6cd339aec45eca39a9ec3053c6ce357b2c658cb53865a9e7a2633309dc6c8b6bcf57657d6743c391353d27a268ca758591b30c32b2e2ab50aa1fcca4845d26a7a2acaf2d43f9945593e5aa062a15e55a2d172d4eac11765f9823d9274ed9624ecb14e5f9de23a1832afca72bc8aa6bad2566230cbf27c65a9caf22e99aed1e1d4479944d1963aa561a9d21e6b9ce9a8bb4556a1175d92680b5c71b9d564f89f90e46c6ce7236266d750e6e47a1b1722b2753b344d9ce77839a1a754f898a4e9f5f899a7c9d5d8b52744790a40d2765df46199a93d94499d54ec5))))
(k 7 10 0xc34cd1709345a7c499c64c62aaf12671a8c7a89a29c9b3a87529c9ba4e66135256631b4de2ab51c638ca238d1aad13e65895619a634cc332cd219c8f22ecb34cea22ebf30d1a9d0755a9334549ba9e6aa88b529e9acd))))))
(br 104
(br 135
(k 8 13 0x11559a5c8aa8c85a2a9f0874793e0bb43a5c43a3c35a7cd226caf15e4da7c4f9362bd1e873a89f1368f40ab4408fe858a327d76b503eabd3715e8f4388f4dd3e15ee340423d0e4faecd215e870698aa029f2e85697685a1c579769f3a8bb1d515405029507f619362b44bacdc627e1610ea312a9f5da34478ce938de09284abcf617e794250e49c3ca72af2aa6552b094f884abc98a129f24e4da12873a8bb115599095aa5c84a7d0226caac251a9d)
(br 119
(k 7 11 0xad0c23aa543a85946a74b0a048f24f534dc276265783ad943ad5535255822bc40a7586e31028d8b52b4ea45919565499d8952b5c64ad6322e95d549f56446ce5494e88d15a691646196a8153cf43f92642902568c34a93126f55103693c8671d481214c12b41f4815a8409f5314e9246093a569e69212af526caf13ac34c67315)
(br 139
(k 8 13 0xb392f3a91a9d13a46c9d55a549c9392b6662344aaacad8090115b3349846e7a23e6675047965094e96656a344dcee4191e815d87915a5a895559a4818aa5c24d6a4dc24cea8f5693d10e55c045a4d23cc5446569424d23ca4d2a09349302acce5090f2b28793d82ca12932ae5e754eabc1ecd2428f224c874084395d2f1ec2c8f24f612814e88f46c5dcdc3c93d84a751a23c47ad2908c23c8b275234aca055a23427b49426369b88da5a84aecaf479a4791095da052aa7)
(k 8 13 0x40515095a767a80a2a871019ea668ad5c80a2a97156a72164291a4a93a0793a91a9d255ea2be9e2ea5accc9cc5663370e3ab87b24cc61139b94e9327ebe2744352e46e6e53a4c71a7cea11b44e6e9313d89a7e760bb3b91e2ecea95275562541d48d4edc444d264f91b5f11a4253aab5fcbc5693a2549d1134ed6d760754a95abb1569d99a2a226ab0468ea9d4fc2c2ad7627d3b33079a4c557e26f030814e85793661d5535569434ab8ca78ea4390d38d37af8b527495a6c2c619024bd563cd3f3308757d3b3c93ba4c554f27))))
(br 64
(br 128
(k 7 10 0x1171070f2ec2ca8c8baac8ba1e8d0d755966538a70d2ab4ab14538f53ac619d62adea49a4863aac2ad8e30e2ea7348c7146c33c88b9ca28d2ac33d6529d0429869245ce75248acc52db482d12a693d63230ccd131638c7478c3539846199b699488b32c4391f0f11e53c5c0d44d7a9174a8a71ac429eb4322e8fb2894a32f51945a15c8b3ab1cf2ad)
(k 8 15 0x4ecc4591c67913e267534dce3598ef11661cf546595552a2e526315568c51765696b15164d238ca1c54f3592da6695112b6d534fa266ae87327d871529ae511561a54619d6454c56bad6632927a18ea32544e926b50ea5d8bb9ed56621d49524c9f2aa4aa74594ea38d3daa863cf52aa32cc24568b59899a314bb3e875a74594ea23e2aaa92aa302dac9373ea6226661c3d1766accaca6266ab4b235cc317655dbc6750ceb02d5055d5994f4f56a55d644e976274955a9567d21e4a9364f956cd249155544eaec4d9174ce4e75aac1fd3e9383ea4d8675ad4d21d499a4c35ccd3a8b328cfe49c54598ef56b8cf2554b526671d94aaa743a92a24d6b3d84d248992a43d2744d2e59956718c51464b93e750a33ea55761d45a88b2d45b590ea6292a5acc45596a551ae2c9f52719))
(br 70
(k 8 15 0x12724e9526c53e02af2ac47a1a55ea44d92a5d93e579564ecc4719764f90138d5e49d57591374ad3d5d9658090f71b349b93a2cb417195580a1622aaf086ced4f5793731d0d6b8bb4549d93ea4569764555f3107723d5e4fb36925244ccea80b94a08759ed943eb0669a83552aa4cd27a48abaea4315ac9a424c7f579462933555445986e32ea4ac2cbaccc9a9554d69254d2b159888f14999816d262aaf27d9a4dd332270b1313bd1f151335995a51b8eb2792a21e6b286871cc499d66ba2bb591265da570a56495116750ea71a4caca621b5493a8610e52abbba9371d53d202a090fa88ca3a9f4248f359b2c641b6624f521a4838c249169275b28511852a4ac4c495d24ea4ab8c4acf6ab09)
(br 78
(k 7 13 0x7d07d24d242a8fa1cca42c93d696925a92a56d3daac2426249a48399483ea2e22e59a4a528793a262d44ae9365095d6d764867b55849d4988da4c575555151646db891522b5590847b0c47bac569569b9485d98b792e28690b9acc44d5768598a59406d21df7b12ba0a9e8b9872724e258ce4c65643d173bd5a55a6caa8faaca62eba48a4aec9f2d42acbb27e936524224ebba4d561269)
(br 74
(k 8 14 0x1c995564932909231449229015b559a6c6452ea2a6a3294929456da4a515ac9e47198e328f26556d1e50194a928c9045793eac8a68e449948af27cf2cd11e3784790124ca5191650e38c8f4545949824ca5193d9f44f549a6c248a8873e8579f4b24c47d38d010b2938c8b539c4c56b0b09b93859924396b9d67b24c9f948c512e46d773d184439264fca6125d13199a2e8c9313347d15a51a2ca9a6e71ccd170fa2b51624c9f99a2f4926645a2f192c88babc9f24827c9399917311264fb34f20fa299ec93126af0b216d26a326694a7e1275)
(k 8 11 0x184492125112942c7f4d92e43d26691134252e51842692694f9094991342484a1c9328c2486b20cd29f8584f9244fa4e579a62a752661269b09b2aab21747598a7ca38584f927318a9e40e6528c95911e49979405319aca4d242ce30c33586b8588f719a4f23343ca9335554126691e62a0f28744e16b50f62ad264553547ccc5d95955494cd5014551e4a519165271722a4cc6690c77a4a3210ee313e43c544f90f0b3ca2ceaad))))))))))
(br 85
(br 133
(br 95
(br 76
(k 8 14 0x7f22c6392baea1a4ac9c4c5274258e9b08b2cc9593b8c6894a4d53a13b274bc8fdc4519164e90b014f873a4e53a7c8b4894318e2a69f9acc49a9a31f0ea2e5854294a4ac368e22cb90f59390a8aa76aa24eb34fc4fcd55aeb1319f9518f8958d8fe27cd12d230a5546f325e30eb2141b394353cfc5389b63cbc4fa464dcde62282afd249f14e48d54ad0ce51cae4f031221ec8d1438da5a85638eb28e93b1d16d7)
(k 8 16 0x692122128b34a7445a128d0cb3aa121d535127a6a6a90b3559525094681f4a29d22c308491845546d2d5d9166913b094ab44574e29a87124e899ae4393626ce275176459a52a29a184ba954284aa6a694e83aaaad143461a4e89cd40dd5549d13424c29546b640cecd2ec99a752a275164cc37a7c37a6661a5461a268b6c893a7c939d67aa2c4698632e669d2944e92a2751669a492b2cc95a2c4ea7e12910778182e91a914f87d10a692066ba3516b9063d1caccfc9ecbc53c7dd62546f1f4aea2c65b4465ccc38e1a3ea3ea7939331f456a2dae1bc7d4cc4a8ead11ae8b898a4a7c34a2c5291a953461289))
(br 107
(br 71
(k 6 9 0x5aaec9f10150d37979374392d29a96a6b3389b944488b5c82e5775751e7b211124c9334852f2667712f99a25730d)
(br 151
(k 8 16 0x1330ad296924acad84a4453986394d3073175766292692524e54845989329d8e27a95595772b84853b1cd316595aee52a114a50d5184967575350c798b232ba0a66d926e9496a4ad0d6687334c976184bc352b628772b49898684a832b10a9b15130c041949b2b53dbc93157d6926355ae8695b49b19b3d2b469aa32ba0850a632b52612752f25261226d3d4ae82c50a54292eaea4e1cd9aa712da08a49ca7325e1226a9544eba9363a645095d12f414c8a15392d2b439a86122269914939a4e4bc2472a1a40b4d6a13c2868253a12c714a509dc84cad761a64b9b250d044f65620c9350e93094cd8a890774ce1a23699a4e4ba9cd924d6625d3eb9)
(br 79
(k 7 10 0x9e90e8519a91172eb050c24c319a993689942b1c8f96f55e6e7594344c44d331f0a74ccdd8e3152144e4e227270995a9226cd5c4ad0d66cde667309962891264d62e41d6124cb1512972569a85d9e85d9084c94d2b4f4752262618aa1244b93650e8b)
(k 8 14 0x121132a98f6c718663a54484877292a1eccb1334363d1c21c61a565628699b9495286c789d5c0934a99a99639332548772cdc12b4142456a2db2364a53151233445a952222c9ed2490c2495a432924243a268950845c84b34357227a1cd2ac74c85cc84b0b9490b1d0d19a5054d89839b14c74ac9ca99ca599ea54d2931cb39e8d9244b986891166b917659a849529b131773d95d5c3364e149aca7ac7ab9763950d99cdcdf5f276a3a86266a69a855e868b95853cd61a425664ad59438651dcaea244494355d32c72ce26204a12449595a991b2488b53151224ec73353375126a4aa6868ad59d644d4ee4495b134a8a3b14ad052a2d1250e5656ae430cee11653b1e5656862a2d12a105ca2d125265656a464255c6185aa24b9245172115a29cc35091333532c712952542488c74ca5425d3229c935cace7b1f))))
(br 99
(br 76
(k 7 11 0x4ac59a7a51c241754ea507725e533994b1311f668a72cc3a9518095a4fc7d2a2869694398cfc5467e9aa631f0a6abc9c508a6599372f89bac25656a9566294cd5385694f432632b4d897a86a74ae8e4c4cd9b8a393c0c13f95a6d9a0b32fcfc9f0e6499671f4a946e7)
(br 68
(k 7 10 0x404ad2266f1d621c73899491b53647c95274a17ab4456a76408ea1d5a21cc9b226a580ad43b829bae268b12a2854a4d92f7aa9c27e6e4dd3d0a55098b2b9f92b10e9f2b63e13f3712f4714f2f6989fd0c21d5a4fc7dd60ea5688b4fc7c4a9469ecddcf09)
(k 8 15 0x13640865a0675455014a89546b442f8ee899363884d99d012e837d04a765a84a5a2626e5e90b04484812b456a346c67a9568868a04ad23583592ba2ba812358227481262956885d11b3113133976a55095d30c32d2a4686b21d2156b444d88b29d4a61a84aca96978c39ea42c134d243a875568614f40e71f659d52a08793b2d3a4bcd3468338ea81274ad2358227f1327f3d4bc51c53cbebab7b4c5693e19b2b2634129e7e9b87f29e4ecb13713f214c67ae750c24ae869b0c568cb4dd3e32e570925e4049f4fd277593f4dd2765a9d424f52b26d832911a8984aa0727439034d8a6c7ca9a57372573f34c9bb9e1214795c0d8627ea3967311674324e49d3b65966345373712a2a2c334e5e51cac62cc59f9a713a091339d16d9)))
(br 143
(k 8 14 0x12a59c2459ad46687720d7662a2c991635ce4e4b8ae97c3393a7723d7625d6625c9aa5e2467a9097490a6a2861294932cd153a3a6e4ba8da634494b0447a7a54467424eebb106599fc4aa745c88760a25d613aeb1fc43a2ca3186977188b26460ad49f9670973869a7ea325c4ae124ada225d872765a7c51d67978cd2eeae4ac97ace2eeaf6362cbe4850d132278ba9f619354fc6b1664fcf44893e568cf214bce64f43391e8dc84689664fcbe7615b3f4d45993566cf4aaa6a52c8424d59524d246e12948d144a1c6689d5f51b68a55d649c9397687186afaaa9bcf45d98662a55e64848d89f25686cd19ac5738226ce59c6c4a87f6692f3f09568a562555a44c9d96a7)
(k 8 13 0x4ac66891a1d21609865cd664feb6eb0cd256be0ce81b065e30d1ee32be256872553e47bcc2568751d5f3f891484cd40c669fd3e478894a44047f39d642253a5a92e9521294b35219fb2c22d0e9099a29d3750d765c9414cca762897658814348b1765cb6445b0486b2cfe2861b33349e564ad354366ecd1064ac43cdd4e4f52121d66c126627b335c899ae49b98866cde4ec5266cb4f89ba56ad1094890950912cb0cd2966293b1456a7a49e56c1166ad84f9673da1884a7cad9b92795ae67e294a1314519314252743b042cd826cae51ee7)))))
(br 115
(br 76
(br 74
(k 7 12 0x11657b64a738c578af3ad1651afc8b96349d3195a1a7191740c98cad26234758a94ecd23624ee5236cd4291b19b27237315a899b5d2716b310eacd45b141071b40c98cacae40d2ba3898c6ceb49844926eb26293a7e6194b2b0c341c6e3ec7)
(br 81
(k 6 12 0x12f1c62bcc32d4b979c9c5c97f1b11f3ae7e9f186978eb38e4e366370d0d9116e3939434de6303394c7)
(br 102
(k 8 14 0x2624c4ef030d795a2c95a7c95b1c4f87727e0638d1613e4598e853d4b50ed745398a8a8732d47198a5aa2a6381812f2795a06c51c69ba53154f84dd8a5a9ea1d45c719319bc0c628fe71a7d162068db14934558f490c74284d1eaad3a828a2c9f31e2a6d10622a8fd249ba57294f62e47ceb26e75cfc3f9164b93193cad3e50d2b4de062569b1dc8363a044fc673f9164b818cce7f2367313e9726e1b93e8b127c2ce4ba1b33923f510d7208c2349a9127c2ce4bac513ea8a8365428b191b98a4ec5151b69d693d94ea1165d1d4e329c40c7d4a47c95ca56b0d)
(k 8 15 0x26e4ec52123d5093984fd24813964ec1206c3099cc6068ba3e2bcd7958d92bc329274c4ea529ea1dae909075489eb2720645bac7586713f5750d1b93a7445abc2bca598b1e923ac52cc43f9227598e578852948d9d53b2786afc3f94e7192b6c859b946d1095391241a0582304d75c8c125cb524ee5628eb49d09639330e727263032bcb924e2d662c50e66195e2ce4ec13584895e6b256d91fc429b2a714e569069d2e4396364c6067593195b0450eb2989ae5c94ac516641b1c9e31c3b96663d74598af63d2431e622764f0d5fcbc6198e3d484ad4af31e923d4c3364849ea619aeb531d0227e8195ec30f5424e66195ec1262c53582b53a57b0c7aa1257b0440a92c52b284a62c797857cc5593d47ad7484d257f3d))))
(br 92
(br 64
(k 8 13 0x90c7c47a7e8fb64e30a521d764bb14a1a568192b86a427f11e4f966484b361ccc498c1628cd21db210ed961893224bb29c5c9790e2447f1cc2ea5d824848735c5290b5910f315d8609af2175a9c9aa5a2434956447c9cb0a573162875c7c758a77a844c5a8898b14a8aecb2a6a930aa629ae154bea8a9e7a13ebb1fc8f9669310ea7948a8a42d731512b50c3a18a18d91f4f5292264217ca13362e4f9670909a2d5359486b21c27e668bb358a17d6738d127d)
(k 8 16 0x719b23d49a910c536a844acee99a2e84a242256a3298a24ce3273292266a7d1225092b16a53c0cc6104891f4a13b91729c628ca5a9f4912853e25ceb5986308753a7cb32842ab1740cee3153e599f48b94e196123ea269218c9987f21d4e9f2ccb2a527d0538b8fa53a247aa4e98a866a23e6ca149a8772cd0b1712244942a78684d92247a840be538b94e84a243658640c314fd2d46d4e14339554918ba1285369744490a508892847d2fa9ac0cc616a890aaa11f4ee284890a786a147d3687114e99a245393599a843298a7d4f9a44f966a4ae20fe5391317424da30c7d45d09aa89790ebb35c53a668bb3486bac99c9c46d3f53987319a87717e9f2cdea2cc30d17819b4619eaaac8453a2f0d42a346c92e5196a364b528c9714e3e96b0345d0d3b966a5))
(br 80
(br 132
(k 7 16 0x4dce53bcc714377cbc9489bc84b3718b399c9c19b3799857b5d554e67b172aa2aa814a8a50ea52d242e93a4684ebd6aa184ea4294b210ea429b427ca661916812aa3a93e499c64ea549e1464eb0c3ab04cb3d8c34894346c59a429fccd4f1f)
(br 68
(k 6 10 0x4ad3390a7a4852b4cedabb26645b143ea2e32cc1998c131d1648487a593322d461f53397c9c90a7a14c7d22c3e9d4458da27e6a5d60828e368b63bd413f1f6098eeb)
(br 148
(k 7 14 0x86d954d1ea75a4e98a34434cb4aa2a4e58a690248d39539951869961dcfa8111b668bb1373b91e4db34d7b1969485ea52e4e47dd717127caada98d748ba5e45a7e5b4f54c63675a9c48502484a3458cd30cc532d2a4ac7ac5d274f96733)
(k 8 16 0x91294d70ba52902cd19a27abb6bdb42447d2e8913351a408c552c9c8fa7aeb062b34a0a674b4be56234731749f3b9362bdc73111547c6398b4b4389fcc498cd498d05671ea2764e75d2d2a1278acd48fd359a4c5350e6bda1b419783a93b1f24ee32569bc56422ce9552d3d048a362a52c84d2b0ac6af247d0d5358a4851f9e88fa565d2362a3153d2669bc56dacd0cd4853d5d95e2429eaeedad72664f63eeb0e62e9963e95d4594b4852f61877c562e2544ec854b4be672708b31d67438734365e15ea5a5f2b4acc692691227a89f31d0d6688a93b211766298f2f4f48aa7acd348c33ac7d244a518ef518ecd2482a8ce57a1a5d0cd396caa68c51163accd539b4ba5292452a2a7a9ae0ba6d4359a69b689d31462b34adcbca39385d1a4e54366339))))
(br 72
(br 102
(k 7 11 0x11518c8aa549f8a71f4ba4091546a7c4a935268eb49cc25d4f54d4ea35c8f26b1f8a89fc56b2690674fca51d52a4093e4351f0e68693f3145b64544674fd3e1a517390f5458ba9d4854f8a694ad9544659d52b19)
(k 8 16 0xef2cc53a5445a1249c7d1ea8b424ce425469d2ca449de4cd17425662252a45ab44351f274ad4a93e2b516267214bc45902a522e45ab5ae1448d10345d2a45902a56caec539c623e951672f6c92f116691164a903198082e9029cc056a565390c3092b24ac655a10d47eb26911faca4ed92b22964f3912f28dca28d4a4ac6438e3f094eb0c99a025688748444a556a1ea84ccc71a6634a728ca1247ce6204ff272131b4e89d46c4fc7d46cb0ba1d6a73a8874862a27c8b809274e85fa5e27499c56db270b3959c6438e39797f310c65986b21d0245bd4eb2492f2fce320249d318a9a6b222f271352e88b3993f316c846c0440a9c931466503925cba40bd422ce55257e518a7979d6321165d0da4f9167516a4587d22cba27c909468b3ac9c47cea2ebad12165556929d0ba891217a9c622c9f449d612c1))
(br 68
(k 8 11 0xcb1d643ab45d91763996a512b63996b51334ad4a5f857c5c8da568b116b1ab33362852c5d3393b6423e2e204fa2056a24251a2d5e29c8b1167d14e5a8633e88f459a4538fa484a3459d49e87d369063cd1749e9238eb28ca05ea11bb3ab6a71f48f50c22e421dc8122e2e4fc7dd6c11b21dc9522d7e50c43c7d8e1ea830b5909d58214750d8e9fc7dd6364bf13ec19984ec851f7193325299c5d1b0756393e4ac7d9709)
(br 96
(k 8 15 0x2532742427cd23d443c9c27cd2eb2ab093aab422cd24ae52849f4ac887939d67a9498488cbac4669290c9c9ea5e1cc61368b555643093a86d09a3e8cb2124e7acd490a6a41404358fa1ac7d618c3939d6556134934a741488aa7b591872918e59c26620e36183fa2c4f1ac71a1dea7599a4927a4a6fa22d2718462935294f4418fb152e8cd9a9a4718c2186ca4e8b39ec269230c3abacf58ca04349194a4fa2660fb1534d248aca519669172aa8ac7d03336b238c51a2c8b91622c773ea1c1a4633e91eaf0ea8ab364e5649eca41b4e53ac65d62aa8ab0c728698aaaa4fa2c8a9cb33988eb4cc1b5493ad943ad56128d)
(br 64
(k 7 12 0x4c4f53141f4f665a740f6569969da4875a744aa96d2690c3568eb23ec34e8690a3939848552c645d8f51867d1ea495a8852558a0d64a90e491a53b2904fa2f3d565ae4347361866d064e2564292ed749c5442a9a8eacd4a8714688fd6461c9d094e895334a31466299a6391c939cd4ad9)
(k 8 14 0xe68aa2c45cc4c349c47873434f645d0933b34458a726cda8688b49c9b0ba39a1ac3141be87327e9acd4aa14368674a96149e6a8d22e27ecd5397b27e12ad03145877238af19c976a50139493a63352e89513c7722ce6395359ca9419eb20854ab0e4e84a7436a1a21ec626c979393129a868e7270e686a4e84b3498a4e505ae439746ba4e19c8b66a12754a88b06723867188e69546849cd24d4eacd19a9b4255a27a954d4d712a51b0c2e828ade31c88770a28b2cce69ccc4aea6a45c7721c734ac9c46d2b095298422a6d22f35468b78d6c3103619a475073a6a6a5bc6b468eacd4a84cdae8b4255a08b3491ac34253a71))))))))
(br 121
(br 107
(k 8 14 0xcd23466a14314c345a94ad14a4291a0eb4111651d4c8d4a9842e8ea4291a569c46291913f295a94a45cef27c8d254a56ca0412a40b15b2890cb53a2a4489f4e4690d29cc54933659a2cd0129c932254a166d94648956a442be2e22651c7d474588b27e661a4368a321e927d2944f92b21d1345a058a204214ee3693e40c5c528815191f89a2c206a6469354fccd1209f2e90f3d4854e1212cb1321d166911744d168d49ae49e8b99088b89f95b1499a4d9a75837a54752255e22546a10ee4590258cf54dd3e5986722e4f9cc97358c3316261cc4596ac54a8d92d449ae44e61a267314fb15460e2952b49ea2e86a56c5282936684fa8d7e99)
(br 95
(k 8 14 0x2631b40d2b2267721c98a9c4c63691d9c5d946a5a5691d1c4caea5793d15550ce643aecaf1ca6892a4fccdea2bc30eb6336862becf33ac867e96bb89c5c5da66224998691922442946994a87f11b4aaeca3272449329d68889274438fa8b92350d3153aeca313a1dd6745ca739987334f9671f132266b213ad1304997a8d1504a09331b28e2617651b4466982519dc9f5c84a93f3313ea73044eb4481881a365f44d46992e66337182689322658628f1f758895c84dd33011a24a9664fc7cc589939266c12a6a093e27d41b3a8e9ba64d12e6633f)
(br 143
(br 83
(k 7 10 0x8b0b368bac22cd1435763464f59176658f646935272f511a34c5485295863ac68997272e49a90ac34fc845984f91abb2cdea26a9f2cd2121dd62ce50aa3735558627c4693e5d21e633d0f521cb56898a49d962149110a2ed224b95449d3340a7459c6d8695)
(br 79
(br 147
(k 6 11 0xc516a9986692a8994943d5da2bb19955da22244ca0c7760bacb394236448a66fa5c9354cc3ba5d3fa9890dacb9d4e52c318225e7e344993393ab312e998974ada2274facb)
(k 8 14 0x2bceb44c24333578d1339632533144e7e7726653468d667258e7e1ac91b367a1eaaf2eceb4a84e912d1112a1244b9909634fe27170af3acae2ccce1fc731c66c8cc6cd9c6b3b8eb1d75f465551ac759663aee6cd9e866abc13a6b3b8cd33aeceb4a8af0c1244b966db419c776687761d8c5cd66424f5394c53f89d5ca994348ec6519175d9d650c75c5d672cf6344d319f8489b2c34fc4c66abb0775d93a44baeae871024c89fa66c32bc9fa66b9ac8abb0c4cabd337a97350d331dcb3758a9d5c57cfd339893d4e4eb27298d5d3f89a5c43ada0ce3baec5188c7321ec61836321dea27a90d8c7aa6a8710ee32cd724e53f4ce621476312f574fe2737))
(k 8 14 0x571ec2ba4ec322e2b8c3909379e927519fc9f8ae9b8a393a2e8f18230626485135c94a2ae93a2cd330493a8d86770d19384ec9d3f6187f59a1c21eb2988b3898bb2ce4e594c32a65c9435cd5b4cd87593d42ce7f131a6264894593aeb8ba5c5a9322644cb0c619330d36851a64898b930642284995a55f66c5c28586999330d3b82babf1328c629868713f8999a3bd0f1710f0d12730d9a439472b1125c87f2ec895092321459170a538cbb27672948716c9224ace34cb0c449224a5424cd4c22abb509124ca352aaf)))
(br 147
(k 8 16 0x4e99cd63facc2449d33b2c65cac8c8d9898c32ee869589f2527f59a5c439365654ba0aba4c848d0546244874587722d2e628a322d72129609fc51b143f96a51c544a50e244fe4fa75861b20fe4cd262a94b04b90fec55994158d57314a0b644588b3f8ee47d1ca393e1025ad1e274b1424884593b47689150ee3fd1d2960c843b87725d024fa8c2451e4f92e955dbbc0fc5751dde47abe2c294b0c8ca56914f845a7c8f0c37789b913014545c94244ca53e47d2c3f9434dd3e4794352d6b77d650e3444789d4fb0c4891ecb10250932c54a84f94917689a0b044f91ecb28695b0e42a7051c5529608b55058a264c513245b04b97191309577a6a90b8c4e5424ccac629214e8ff43618ef2ba54d86a0c4c8991f435d85352a4e8e26092250b0c6092221d127d2d596af)
(k 8 15 0x759726f166618bb2ccd130dea7f1727a8d175a3ca1ac6759434353d18a6c976b6ac7371172b668eb2ed7212b61997332edea14b80896e5e7abb89a7c3f91e1dc8f2cc9b27e4851ec3166b9ac9d60bf5f1667f1669f23dea2742ce7ed913e47aee2697047aec9fb0e26564f544d9626c99a7ecb12a45a3e8609bb6b351395abc5da7a2ee6a948972bc952ab3d28c608a361d2e562ab3d8da6e15e50696c19184a8a3d2643171769aa369ba46f5b18a592ec12e44ecf459972d928e4d68250e7a1b357119609b297968619b35751e72bb22ea393f4b52b46d0ec5898609214e586485395cc5c2bd8227c9fa0657a969e947655cc8c2ee4221d5725e5a48468cb67313ac895cf4a1a56952b6498932b92f1315b898a791d9c296aba5e2695a475f14b95a464e6274727a8da2630e573f4de62ef)))))
(br 107
(k 8 12 0x47c2865e5398b3b2b29e94e0a34ccf58a2b49528e4e49d3f314bb97d0c4849caf6abcbd421c5214f490a7a5748897946a127a996285c9232107daba7f2f4f54f2b099294d6264851a672a2d8a12f4f50a2834339b4c4bd3d50b1d4e1168510ab9042a2c734a91f4ae5e5052d9ea644a88597a95b250ca1c7c2357221d222b42e92b2b4f5432f12f4f6764bd3b9993d4be868f5dc5c4e56542aaa9a88f2cc9f95c2d9ad4a0ee4a91e5c4534f6f22f12eb312a714c88b254a50fab91435ca04066f23892714672a1472a5e9a992858a29481244268ae254b5294c2628d6992860229480a0445cee369512433b4091f45ae43692a45a444ad720ba9584895a5521257359ca857713)
(br 113
(br 143
(k 7 12 0x43a4412a8f9396349ca8d5ceebb1273b891439fc938ae3b90e8b02a9b4ee2750e2449d7582aa127721cfe121ab95c8745a7c1dc48c9d16bf13e489633ac57a3947176418d951d5348d2f4fd5cee364509b29f1d6609b2832450e17695aab5317695a32aad1d3b93abc488d92e4912653e97)
(k 8 13 0x13e3b94b4592d4c55f57087b3a8e5bd4722e9651d5f2314e2bd4ba389f1fc8b28eafabcac2750e12a8f2424a9dd7644c951194aa268f1dc8745895c848729643d4c6093b233f88f07f4392aef10d4392a90c8d4e1664a9169134ea3a64b95f9434acb1a874710e5fd4d3b2b6aba8e616a713362133850ee67bea2b2357c9c3b885a389d0832b582488ad20d3a7f9388f1fc5c94211ec1a388d29495939dd7661d472b3572b34b0ba4a94b177433fa47275384ec9d7e0d1ab95751e664cd5356e4f132a6a185b3ad33b392b3ad33a3899345214aeae93c8d5f2f))
(br 119
(br 98
(k 6 10 0x3ba043b9468522c3b8ca40a7c4fcac4852f28cee44ca5d0c419ec4ecbca395a846993a5190622c81524b528c831469f95865292770fea4cadca99)
(br 83
(k 7 12 0x14349d2b256a1cbc52d57958812965f5128650d3b93847ced3f8187b23d439187b50e5662ca1b1d0d97d1c489064f8f54d45c9228529642434c710a9a94abb978911cc7f438a8aec9d13a914ac7c4689891aa12467221c8d5c8b92441ee4297a84d21a66393b2f2fc954cc545d843a058225e7725f2b508a1a7695cbcbf25533290ad20c9fb388129463ab284a66a25845c9336f4a6773d)
(k 8 15 0x6086d5250223481689134cab451982689024ca7c4d51a117134bd32830ae938eb2bc8b8b8b32b50e911462528123499568d12653e27e45a65061255122d2315045c7d2a4bd1a4e52947c96cbd42227534ec5452d5c9a250cbc8195d54d6b9595c4a542c7ab89c95a638c798a33130d14f6968c94b146eb4ecee63c7c9e8ad31ce24a49dd24c79089eae529a6cac4691560a5263cbe8e212a49729ca844aa2d3b2a69dc7c525792693b22cc21425b1c563536cb5b2b25ca931527729938b4a6b57142459ec529154a5432f13dab93da1abc256aea193d97a7c1724946849489167f092508a189a861853d9da3e2ebb0499ca32849024690923294a128122a8d23e4d8fa696086f2bc4ecd33d0ae8b87f27caf9389543c7d154888a91b3910246ca4469030915a695089108b89a5e832b42ba2e63cf44f95b290d65fc55329d)))
(br 129
(k 8 12 0x62897d060299d9c91a8ecb062cfd9a90cac13d4cb149d8989d658cb59c65c644bece65cf54e232b332c4f8be2ee5f134bc5c45d6f3f851a4f2b4f8ad12b0114eb313a5dc4c4a94a5453b4ead228672a489d4ccae5ec71594e51913a998982653a62c9c9ca924ccbe56af12a2bd224c8a71329d9989d4cc996c84fa658a55d270de19eae9390e9d2624c6664c67aa7132c54567e132b318c6c9dc6893e3bd5c871b24cd3a62c9caca4e214cd3949d98a9e5e564acc642beb33d1573f95799c4e2ebf)
(k 8 17 0x404d94fc4f98f2f0c52753e4bd2e1dd5f17202123174b84cc04915787f3149d4fc7c97897a44995f85090223cb7935aba4e774f9094b8c113d8ba84a557c7d762bc4f95e4b88741c7cb304ce33274889ac9d32bf4e9272bc8f05cd469f2bcee478990c12665e9f2bd071f09f8f9158bacca390e2e49993afcfe48c31d06485355684f6869f21a90e9c9ca86c729217e9f9ad5c9a83fa7e66ada9767b5847a7c4198e2b53e4734c27d8f439d8b8aced143646242c759c4f6869fa3c7c10eb32552226a15dad5723d434f9215688348d1b6394346d235fcfc4ec9e92a43d5cbaa126094b21e7e8f1067b8f93512b3351cac9728ca733db387f15a86a329ea3c9ecfeb71722a528b659a9a1748d2050e2449ca8442a652a2b50d9084ca7d3f5fc9d4eeb))))))))
(br 115
(br 76
(br 92
(br 82
(k 6 9 0x398ce3f90ac712f63a5c31c931fe3e71a16a30fa428d21886b3ad0b4ac63a57712c86720c9ca5659a492b4e61a9d)
(br 66
(k 7 15 0x3cc672443cc7f24d464eb0cd714e4bb151713a6b98ab329ebe91a3e8d2565194e466d444f531554625f565556a29cdc48a2c73d314aadc49caa3852c89138d0b3694714f3338ebb031de4e5512d6524a559545552d63e0833bafcd7858a725eb362c343149d2a293959715761e334bf09e5f8c471ab2619d666904a133846c9f2f23ebf334a341b1c7582eacd8a6688f9fc75a9c9342dae19d8e81)
(k 8 17 0x71a8c8190ea58f34244fd667a20e5ea714e44abc4892e3bc9ec0d3a40d46c30b2408da4891249a16d724e8b8a34f8e342d3d81afc4acb25991b1669d9e91b1469d224938f8ad85b1c4acd75992b28c4dc2cfe02ceeaaac3cf3246925d27a949a463994a8a7a31e52814991f4a50b449651a4348c4398f6448d248d250d4ead486a9230662292c156cc3938b331ca48b340ad440959a4a5c4b9ae989ae7a1fc5248187a4e8dad4338fec70c395a3685a5c25d1b3289a910b2a4a1a9d438970675460685a36c708381936a7668a72564eb0ce327293a62244f64c656b31229b97b145392f47d3d5189d27e7f28d864e44f1464dc9d7e2062e29ca32fd3e46499d244ad2ea5cf44e92f4bb0d66f5)))
(br 98
(br 152
(k 7 13 0x77a3ce313e5aca452b1c638b53588b27cc76686b26e5e311224b9164f91b53845a948da9d9a136b30cea56397156435cb3ada537d4b4b4ab37510f4d5ac3429c9f608aca52c35a8a563a04429162849f29d9a13ed76088da0287b0cb321a9ba528da6d6a12645a944f94a59a6d8e9511b5f89b5988ddf54d6185f9ae8725e43a45825351513e95dd59a1669b12bbaa958f49)
(k 8 14 0x45ccc9e92b031035392f1b14a4b93e53c2c72848c6d6a9b1754a97e9eada4fd4b4f44e96b2f1165aa56c652c9b22c4ddcc45b5c244a5459373fa793340c9727e9992ea712f4ea9481a869194f4f51f99ad6b2c30f638e164d8e5245162ccc35a94a2b2b51222453e529641234d4e5595a8a54ec3448ab24f84ea447d5994b495f871d24a526cc30e64592e38d8e2d4a161a1ca689b30e92bfa58409864dacca1086a569b5a9a47d080a1e8b63a952a14a50b0ce3296ad8e340c7331cf6b326e5f2710b31d164992e54d394d9474e51f4f493cad8619c81a2c42d16b54f833b0cd73054213f46cee23e95d25414092b22f1f45b0c3bafc33a569c89387b1d4a1070342c8da6d4ecd))
(br 99
(br 152
(k 8 14 0x27ca32bc8093ec1216ad216a113e8fa162937d536023acb32fc6c9c6af3add42fd3621cc326cc23f87f8f82569b5f99a750349ed2b4d9fe1651d391d50f0c6c092f0149ad43a95d2067a255b24ae02575098589eb6b0b47d6a0f275079254a33a95d9ec2c3ac7c68d6f4ab644aeae96a7f01ca8d92df3d21640a930151c8fa8ed18a32bbaa944ad362bce610b2ba7875136619fca3a1e935a8af9c90328ce34fc548495942782408af564dada509b8851a6cc32bd0927f694e6ba685154069355)
(br 132
(k 6 10 0x151535554e44dc9d2924e97a36ef25251e4e2b43929aa89967e1ed1b9788b11249bae731f1361ed29718cd57497556362ab5d4a52d85cf41ec9b7189f19aad85a3737)
(br 102
(k 6 13 0x13705a252fca32bc2b4ae9527a2b8c2a509a8512a4294ad917e22c9b56c2ca3a722c84ddbd5a26d3e419fc1dd6a5787726c8fa38a19c88f879069310b4553e5a871907431165923d1f5690d23d5e75)
(k 8 13 0x4e95a509464127a5696a51e045696a6914bb99462b497a977328eda2b4d34f139718c14993a0c88f8fe4ec8d435a94650c91a3e97b8d5b59256ac84bdc681a6c8b2ce5fa5f2ba7abc2b65e2b6965f89d2848fab44a69781208568f34b3532f15a952524b529858838fafcd213b0d46497d0ca3a724f96613b2f4e53f56c7eb2eb12a5fa5e2332f10e57936bfca8579d46c99494c549789b5f949a58c3519044da16619a6da0954395e4dafc4397f4b05aa3c090b116b58ada5b0c3f93aeb16a56a6cb5abeb3270e39589592b4b0ad3c92b3d0f64dcbca327a9ca5a1ec9b97a3f5916b52e4696a5e52e3e95d3d862472f1365f90b2b25b0b0ea4993a53539388bf3fc7dd622cb330ca315d30d4fa4a82a6a72e316647b649ba570b0c353e929cc7e4ea5))))
(br 102
(k 8 15 0x49c2bc95296ea29cbf2b447abe2a4556b3114f566469785195e752b28d0eb752eaa52d6633d08f539271915e568af29c9e2bcd22bea73714e15aa72bdc69b85aafc9b126359366ba7eaf115949911ce369ba9d2a1b31f1fcd72365aafc5f8f31d8d74c5261378d4fe2a46db2af45cac294d924e3e4b9362b4a55f847937155783ba554f170e323d7e5687f5a8284ad1e63b95b8d5e9f2a2506ca27ca7262a8dd4ea2eaa329d2a2554a29ca8a94956182fceaa08d7a8c2c85927295a895a47510de519d5290b240ceaa73655f0d)
(br 95
(br 134
(k 7 12 0x12908b61aca49eaa850a398851d564e579d4deb4635ca72bede4f8b793f31ba896c9eaa952163f9265451f4a50b44893c2cd249c939dc9f0ea8b25a95a4f0b11693c7d2228d374bd272b3234ac3088db5c913ac2c0fe8b859272998ad41fcc23a96642d1f5a901578b3254e324f0b24e5992b1f51a9453d864b52b18496a5694a3f4b0faac94aaaa15d62aa8515e752d43ba964e9d)
(br 74
(k 6 11 0x14a59a8c5789b29546651d651869424f52d498c54ca2d4932913179aaa3ad279591549e0649e2f1b1b24ac8b57946e329222e0622e2e8f)
(br 164
(k 7 12 0x2bca31c69ba522b4c34ec9c998ef171465a93a38c93a63375987d56471cc4c703256456369b893d6d4b46d2b4e89d94bbc9b91e9494649d1557893a631b22e8f257295a881abceb56807d573bd226190f27206eb4253a8b14640c459d489478b522ca3949c620685c9d3a9f)
(k 8 14 0x8195c5aa2a2bc96c9d099b88b8d99495a06e32068f084ce495c9d3a568eb1f5094287d3a89f3bd177a895abd2715e939d69d13aad8a92b0ef0345c4e946ef528651d6ad146a5c29649fa5611e719dc479c66381a2e2129d46dde0cb1b38c8f2129d4588f38d3e1173b9171b14f958a581b8c5789ca2c9f45dea13e45cadd69d024d6a52cc5198188b8ba3c623ac75a1242475aa8b327d177a8c3256af3ae2a9d0f5454ca454eac11dea52cdc493845d4d664f8af53c22d5f279585794b311225794b278183b93e24e8ba99c703117174788abbc568959df315aa2e364247521498c544ac9f98ad6535d))))
(br 97
(br 81
(k 5 7 0x12b1f25243e36a726c1f53a27652ef0a78d93b0313653897a14956c923948952863f0d)
(br 158
(k 7 12 0x1030d94588b1b32b398932b301304458414054ad940d4c4b91fa49de3049731aaf95b8c6c9494a857a9e2e4c6071b2de31a065991645d033d5094bc45a06872c87aa1265454da4ad1ba48ad20c8da9d029d2b2849ea2cc9d2bca1428af4a8b30d25754d98cad6b29)
(br 74
(k 6 9 0x23648e52a70e324ce6a1214729d68b133a8a024fd594be525652f8aabc4c4d62b494c3d014990121329454feb511b399034fcfe22d664ad5e1035338c98c6d4ad9)
(k 8 17 0x11b40c1eb2947d3a719b23b2621650d9ca92a1e34d709d8f9b33f10d47db2539293655e29d3a13b2947c4dc556a16b29274e35686ca047587f24cd9a9a3c5696b2929e77ad63bc8cc0eb611ee540dd69d11fa49dee33cd641cc7f22dea1824ec7dd62b64e24f1f29298a4f0f23e07d39295fd6f21e99a4e45c7ee63bc77136b51c6a529cadac91536456a9e7e435031223e8b59891f75a4e4c5294e5eb8d1c66c88f26d6a538ef3955b5913a5392b13aad8fa2a6ccfd0e3644b91e9d12946dca48a9c53d1e4dad48da94a11ca7589cb94f52b3655b5154b53aad3cd2c7593614b2747d55a4a7e54c93aa64b9064651e538978fa7450e4e8fca42963e4fd4f1b729534a46c8af71a524eace562026ca048f1d65ee8695ca4a19d6246569d2aa95c6e2e779314ae06274a728442abc4ea9495a3e94ad61b2f))))
(k 8 18 0x4ac91a2ceb49c93c550b36421d1675a04859d68f1169983c90e97a46621174b123594be4e21d5524612e31099e92713e5e9d266988add6443d2e4e84cdc29697a1e4e4bc95d2dd684ca44249d26698a1252e4ee32132959a5c85881359b24e8914c5099b909948872629521681cf5ae9f1d6859024543aea6731f53a49d099ba522043649381cdc75ca49e9ca4bd12948953953f40db31b6b909131849f4879068726241a44988918488725e9193acd0371a8c94895ccd3f28e6e20c4bdde9fa064aa8e3623c40a7428d4ba689545e7b1b1c649947377a88dbbd2b27c7a92aaab5caa88f4dd1b8aa46622751b297297585993e8b9d48b93e6525612a70eb47891a4e8b06f2252a9ea5f2b7192b07bad91524d1695c0c45a56e39b86b2467b1c68b4aceb94894a2aa31473d25f2b45c98c0e36af)))))))
(br 70
(br 96
(br 132
(k 6 9 0xa49b49ec84a49334be7a98859aec9f9ba54a68819e857c3d472449fa4813e31aecf41889244d24eb6518663a2e9093e52471a7b213a94d4f4891c6449b2492052b55)
(br 69
(k 7 11 0x1011425195e7d13e72a2b313344ac64579222fe622749f2beb213f31564579f6528c9243e92227c6124662d91463ad5a4555e4f898a6ee5456b238ca32bcfa4d5150d6754899a790655f9064e890c55422855e69)
(br 153
(k 7 11 0x2bd172cc4ea7c3b9664f8da9083bc0cb327eca7535246d2246537ac8a35d451d3662e5149714a7ac7712b5724884f966bf28f024a44fd259b350411f7024659a4dce32329bb9575ac97598a54ac8ee28495a36af4a9024a4489e566334912bd3f15)
(k 8 14 0x135394668c6b88d73369a1969f2cca37990f751d6489ae668b35ca0c489596b99a4d573490b371a8e49841acd762ceb63d9d6af1b21b31522b553946ca546c8f25cdc4c638c8146cb9275e61ac614045c9fcbb36481a750e575652cea5a4266cd4c2a6a950a12be631594859cd472a6b551b23ca569ac30ea7199a334eba790f618b90ea719274f126c359859cac4b922bb1eceb07b2ec63779ca598793652b5d0fe49b0d5e1a4b912b290c63ba25427d15a21ebb26b65555721ec49cad5b57850aec50a4d9a4fd1b21e9fd3dae284d71a93eb0248abcaaae45093ecdb191909dadcad019392927ea5c7cc0cf5d640c87ace66c8c4eb2c9ebaeb317))))
(br 80
(br 102
(k 7 14 0x5342567d0d28ba792b9992b26d3d8bca41a459459031f48fa2e9e999374f62f4911733aa231d1739117278f7090ce4ad1f3b92b295c6106529a50949b0c8da6e45d514de5261a9c8b94e45c7d206a79a89b31ca742ae44593622cae2129f2128b35c8326d7638d153f89522d4eaf)
(k 8 16 0x1494248da66baa8c94cbc40a5e22f094a52a51cf424e5e43ae418c454ee53c5d29979039e88b4243599c4890a7723684a9e421dd2a21b1f4bc9122dd62550d3bc90a7a9792942486e314f4c6929ca1294a9d5e18d2945c0cef5215354549f212126b21d3a4e498ca50951b0c21e564bdd618d4d4a43190e2569a4549594b8c3493921d297aa74a6a4d864bc7f2169507f12b5d49e360ff1f75a164f2175784884a524ad3b3d45461c7e2e19ca31ea4e54a98cac426424392b5745516c71ae53986568b330cfa4e52231c9152851d2428e2b294e662cb))
(br 92
(br 66
(k 7 12 0x59b0c8190d3b9de59902a70778ba0659ccc3bd4e0578b1b483618f32ce6627457a9cacd9c9e924cd8b8ef84d9459abe7986397d6743e2e45d0943a94486b2a88c73bc8118eb39e97115e599669af504ee2c6d20d865345fa42f315e8753853d9d5b47e2e45cb34861355)
(k 8 17 0x4919a336ba27acdb88c466d2430cce21cf6424e26d09d7199a67549a88925919a8119a25771319e633521a690b4392f2de4f52fa19273110e97b5c98afc47a06cd5393d47c639ae4959c9ec3c5794e4db362e15e8b94f0320495a3e29d179ea7cb3998eb25e90aecb31b25da6cad24e758ce47899a7f4f3ad27bca75862ec3d91ea72cc94912af3ecd4798d935d4e53d5d0c7713cc63d35863e8bf4f5218484ecf51f8b8af17ea71f44389d79949a6b0c3ae7a58d678fc5e6b550a194c6723d3e4bd4f23f17639171dc53bbc53a2e2ee669f5f813e9639a729d24243aec9761bd41fdde4f951224aa25f0945d8e1af3d5452e1352ecf46398657d339e881ac9e52f0a29a8b2876c917424a88be8799c8b9de3b9667b12f2797e43a3d3aa5))
(br 72
(k 7 12 0x84a7c30a127111684a8c84946bb09b518e22a853936a3329491e493ce66a28e2ac308b0618b917273ad763ad2759986cb12f6b9174245998453a2f015f890bcc2c9163b9674d0928791717618c31c68c8f234c044098596a51962ba3640cb3718a32eccb40ab4a89178d89f4584cd17399c69f13651a2d7e40c8b20586cd)
(k 8 15 0x18406f2b45c8bcd52a2372b45d16af0999e4459657e20c9b57a7c454b230e062be7e11e591c66aa314d81a2e46d379591740c7b28c8f9aa9c8da164395e849314dc84c6c84b8d762ab0963ab44ad350c27322e399c73711645c874a898975232c94d25f351e68bcf4d31b5d898c6c8f135719038d91f4d2065145d861364785b4d1448745d8ea51095f845a8d869d0f21467965830a3234aed4a0f251b0d3a0a24f5358ba9423f3d5453552aecc76ca045f9b28492731c5f997010a49ecaf6390b38d571c63f1c61958355ca216d3471a1d175fc254a4044f4254f6abd558e22f555fc255a89)))))
(br 82
(br 92
(br 67
(k 6 10 0x13d47d0b1bc4493b0945ca887727d120ee4faee7a4eafc3d844a057651b5c9e8a68a279b882886720916ba10423a0cb2262a745e6a23cafa1502d913ac5)
(k 8 13 0x11e9d21ea31461e4a337d3c8fad42849d28c8f598a32fd3f3308f4e98a7d1b24ec244792e315492c86bad4519766bccc5a93aa74f93330c629f47793e86a42a73b94b14e5acf52128d660a76c9e4a348502f31353cc4e9124bdb262d3c6cd74fa2fcd70fcf35a89aa573d2fd212568d8fd4e3ac97a7e77946135f1b24e92e43d46262bf14ed9314d73b89712e47a74a32c8892e223cd28ca749ab64c535d3e112772a24498a9f868894f4c5aeaa4b0c6196a28d3c9c8feb8c258e2e2ad8f34b13f4d5b2a312bc293f28c79b8939a4a6b3d27a62c85674d18e599214f8ef2cc9e97e9fd48851fcb531c4193e4f52f95a74972f90953c5ab5c2ed5b9ed649ed2c639672f87862a7481b6497b38c518a63cf54317))
(br 80
(k 8 15 0x3cd17404a6a82c512a97a4275196668572bd8e45ccd2629aa42cb30ed2790912c2869852a0fd1712a9aa1a61669794de5e22ecd1867a1d430cc7bab8a4df0b3d908812ccad334a79168bb1ca6a2ec33c8458f63fa1643537539c6611e625521a6830cac9b8bb14b18bb6b863b34afa78bb75cf4921d431c562a84724a1a6129697c04618a738d9a6156563cf46193345cb2ddd6d6688bb34c72be9e21b2152d2f93b14b34911f4dc4bd8f5f21ea242d575044ab2cea09ea0b1cad18eb31768bb0cc22425a95a59b2cc311b42c9eaba82c79ec244850226d4f23eeb24297c9c9ec258e4f5212425526d9635c31caf90a5f2762a246699662953478cd27d032cd357193d4d4afaec4f6baa4a6ae3306b6a571f242c563862cf497e144f903638bb2bcb3493949ec866e52ccd0c58fc8471cbe1b39)
(br 72
(br 98
(k 7 12 0x670a6c0d174a9028f1027b08b29acd274338f6af2c886cb49fd34a0c5cd35922e38cea329172bccd148cd2754d3089d12aaf12bba93f45f0acd34845d9acb0c36695e6708b1859a579ecb34904fb34b222c9f1a4498688bb0acda4a43392b25257e21b491659a14995a2f750e62491f4d2b2bacb52a2ce5f19236478afa793345c90a2e4e89)
(k 8 17 0xe310e6f2d4418e6a745c4f8a745d2a14f0d202539cce312469a4a721bd1729e32751d61dd6a8b94e38e12891265a83b9cc7b2cdd62251942546611397a8b529c53d2c73185d62cc6723ca3938ef45c8fd352d84a74275d67a8a49d64e1850198889276122542b8930d2331b232816b8ef40d2b12a255359b95c254af1b212939cc84a05b2bb0e63091f4049e49d3e27d0d45cee4a92b2973509b90349a5c5c4493b215d87322e869dc3ca42810f243a428b5a88cc048ca748f1023991f532728cc343093b3759830a055acb23e5d9c623e8f4e88f6c871977494e48fa570112a59b6451a429d7990914e5d9c7494648d91ed90b2599169d0b23b966458e34352b01a691f2568fb646ca3e9d12e5bd538789545c062ec315146c8b5d93545d8629c45aec3bafcea2b42cd24434ee45c64c2cd))
(br 68
(k 7 13 0x23dd66b85f1d4e393afc29a61a09160f647a1ca1a3ea7a4e755aa2ec712b759ae2d34b564bf93b2c1eca34095e2674b4be4e638812558ad922e47c6b50c1d48745cf6a0d2485ad49ea5aad2bd8e48583504388aa7b29240a42b529c9eab59646c4f9de511c6c3ab64a8ef1c6691fd5b254a216d3420d764dc5c569ca9ca1d7f09)
(br 108
(br 64
(k 6 9 0x1090faa1a3f2735cc728212f3d505ae4b64ec504ea7f414b53593a12b30a3a788e399015653d4b4f328863a367b19c8523e2ec3)
(k 8 15 0x109254a352d2f26a9592fa99cc97a97370959ea5ea5c6c1464aa2e624bd3d84b1c979ae93b14428d61ae9645e5e11f174a946c311617661a2cc742823d7571117353a8874c5510c381a7e23e2f4d26e2a88f354ab3423d8646d5952c57b14c711e7995967d038bb0d2a31cc34246384288218e64b230cc79a97463986af8c379881b0e2e959e86b57c61977171d65e15346cc795a7e29c8f2566f4d29aaed044fd5d1970b39332b8abe289e64dc4aae31b8bcf44f495d86c65e561a7a4f35669a484893a12579b90949e362546b28c87282538f70910f2739859d0451a2d2717598a829ec258e425270d73d4bc45cf32e91b47a5445a8d860733f90e9515a6194e7717661a2d9a16447dc44f4ba4dd1b3391e956298445a2e15e124256649d5e22cd729c9a9e6af668256364ebcc40e366393b4d13d8d9034ec5d8679))
(k 6 9 0x31c4f4f487186a31469e8871e90a29292ac861c6549a893d464c246549b49642d2acd2d6622cb545d8e524f313b17619e42ede6232611e4a0da62e69))))))
(br 79
(br 64
(k 8 15 0x24f01284b316a2ce4e98b14518a3659311270959849bad53478733d5274253a0e68accca326651bd52718a8a90f3119659c266e5652128d3d21c3485acf662eb2630994b041bd820752b3174aa4251a449b0fa5a91687938912d4a11d643b066212aa13644a8894f4eac184aec11eb5262a1758ad4d8b57a8bb2b29eab4b584b1c5a8fa8493d26aa31e428c5dcf56a3ea135f28839976488f2a706ba9cbb3167ab57985a8b5a59e4524849ac795acf5211eaa394887ace508bb35cf459ca19ea3f211ae538fe6c9e62e2ec5dad45da9c71977091f50eb921294837a2ec722e3283f9566ad75c88b1ac7f1d4c75a8949fcb91ea42a855a14d3d1ac29a7acb1421b28b359972b1295097248b8cb6a2a489033cc8bcce6e6590f718b50ce7d12717959dc8b91684a6d76cd)
(br 58
(k 8 17 0x4cc59266539e414e4922e79948659b91ecd23245ca73cbd44f4772493d2cc244d66e4258e1e46947ab411e6b9274395e79989274c54934a12b50d211669465ea3d422d7e909a64e48485a673d84a741f509062cd4a884b8c8f5693ad90f28ca1224ebf5a98a2559a1d647de651afc5a98ab312a66a42bb0be4a9175994e849212ed6a4858a29c8caeca366cdce62428ca72c53346698a731961a29c4e48a9e57eb51d63488b1bc53d24f26ca128cb046096a53b351e08b5f94ecd718248bf3ca32eb2bc5d54b5f8c190c9c5dc253a9124e57a12639099488b28ca7479214f447b5d276290918e5fa3c84b8d5a892123c8c718f4b438639e463c252a11ec131484b1e424dd292ecc51965aa3ce30d2579ea9890b84b1e7aa1)
(br 52
(br 92
(k 7 11 0x99cf49e9249ece49d22e99a2433a96439f45391f8b93d21d8b550a279875cf45dc7e2e2246099a792849d53857ca489274948d4653e82757f2b47c53aba2748a32cf6673522e2fe6642c39b04bb2754ef50f675833a1e791f4a1499764f52931536b5)
(k 8 15 0xbf29c578bb2bd9a9517ead2744349a8a89515e871275f90f4d62842d167a88b758eb84afcb52bc2fce242596bb4e88b08b62a9c86ad4bb66a444257621ceb267095f95e2bd8a4244f612cb2fd5a89045e03493657e29c29d16659966e4787323c53ad4f20ca479e55a0eb5799445a3d121ac8b9165aa1c9abd422ea6d2499cd57e90c9c5ac253ac11d6848f231cc518f4b439691e50959d4b4a84ac7c4d10e4de6aa088f4de73152fa5269aa094d9cb145a92a8a9ea1b50d2e8955269a29c9baee6b29668a72d4399097189563aec44abe4216a1658a484794252b4d14e4257638d5e5d0d72be92449172d4a794cd67aa1))
(br 46
(k 8 14 0x12735c9526e638b514531948c74dd29848931fcf2c10578aa84ca5828907f29dea45c085826ca9e6a0ee81a4c7f5a8f326a29ccc1250f5d9d643e071722e328c17ac246c8f55da9d12292a590e90b14a489762994088621c47990ad43f8a36b8795fcd4fab90559a8ca7a8952cca74244cd7e59d4c1fc84a9e6e652422a8ca0a73345ca79aae5822123c9cc18a6a90881afd352a3211cae48f5a814ca75c9c647bd4a88e647ad4850a23188b7988b43a2e4d3647191f1566a44488f345c539826bca4da15e53c5435bd453a14b21ace324ca79a84294d03868c135c53b350e1e68bb0e5325242c4d1b4795c98ec1126d70892a8fa488875cc0e4231c3d172848cd2e509c394c949355c98ec140e9635c759aeb91aef512936a6b311ea484aa42c267a1f45915e6b9ea2d4a7988fb2909394c252aa1)
(k 8 15 0x13b0918a7aae44293ad909b939d684a7a22499aeaaf835abb337988b8ba457e1fc5329272ad47d0fa7aa2c224ca7290b0943860b95152148593a498feb53c84899485454b55193d0f218d743c98248824ca509509b422d09a88a19ca7a592830d66d942549d1e58210d499ea790ca9d18a329f57209584a74c51eab9449144e8c51e409ee28c8fe9d5c8932ec32ae449d7e165194a90e90b14232bf7585f43c8b938951fe129d1c6cd4882aae53723c94a542464e4f6129d0fe4a99a79609092bc48b1486ae5122969ea1c84c84949514f612950851f65284a72cd50d347a99a0cd499c63f9e437a668ba741d65191e9d5f87b669f57208b3cab49d6c8998fab94483ca72b51122fe4e579ea9d0b3ccd7ea5ae4398920d49586b35221ea3eca41f49166ce43ea969e90eb92254335)))))
(br 73
(br 64
(br 92
(k 7 15 0xc5212853d463a1a2ed66b50ad5acd462a6a7a8b34356a2d0c55a9ea1de9ead4653d6ca22a6a3d4b59487d166b5426be51053848ef31cb35a8a3538fa631ea3291915cc54289589787accbb5a87328d4e10b212ccef848fa8712e519b2998b35a8b54d4faf30ef5995a1e4999030ecbd4b486fa29c9b14e972f8f54d45d937591672f52e1e6693d3154317)
(k 8 17 0x25d6656bd4d73ac6b88791eb37a9d7494a45696a22e90d2459539a42556a35ceb538f511f31599e4175213a8419d52a2ce62274b331c9ec5e930914e4a875255d62069ea5e75315ae2b44bacca77ac6430cf50874a586795a8b52cca33acf54e869464cb56c0428d8256846cc78f91ec17584b906a72b46598eb57a88ba9cad17663ad6128910a6093a146c16ba1228d9ad91215397609aa72cccd274b53c8ad274c52c89d4044e95a5916a79ac8d7335b215b5915aa38c8752b49d0b32ed3a3aad6129122e5694e4556a25e66da521a486b9d7492c8b4ad4b33c8c33aca31ae75cbc1cb345a87aad4d2274b3211ea3d4b3510cd30d6a7994863bacf54483aad4ad1173bd6a7292a3aaec5dace12a1))
(br 58
(k 8 14 0x131146f51eb7d2632911e2cc641cdea1ccd72be62669e438d5e45d4e59c24425c640cb345d1ead1d648612b50d28c9171a5197a9171772184a747188f6b8e31cc8f31dea31c8f75847abc75ad4ad8084592ac12b612890fa48d7e51a5e98936254ad6b81c55e51a544a9168bab59a4de12d905992acb0aa2d4d298b1dd622ec77a8c523dae304bb13146d2338eea14cb51e83be4297aecb52ce82abb1e12a116a5099a39462976631b42ea2ce6334c532822d66c129eaf3d509335c60f2f53ac5dc253a91)
(br 46
(br 80
(k 7 15 0x2e4c723cc51c663c543185a9de2e6387922516778741734f4256a352aaa72c72668b0915cacdea4a44a4e34598e69224798a98b21236999964b9e645652848f2449b422c976b8759a4914c62a117cccf52f1dea307963967217a9648b98e1e69e29e8745d8616a4f4ab4f5c8732e48f6b85d9868b256a0b1c63acdea30cbb2d4b90f28b3bcb398cd42e66a62c340da908c2bb2d4d24a4b21661295)
(k 8 14 0x3e8ee792628c93731ce31155794653afb49464b284a541cc71164b329c6b9151cc3e9655e84b052ad923e75a129b909949c64254638d5e1834f26d8a89236718a33988b66884994731171b5aa44122334faaf99a2e5a85a9e4912254e28c97256a7212518851e491539645d93663779352d484a248ba158e2d4890655196a7d3b83bc634bbd4a592e9ccd481a72b516a7aa44544791067a9782fa1f172c8d70f4f39091786a14a58852fa1e719f566b9))
(br 40
(br 154
(k 6 10 0xd29d7ad25292244e98266a4431c394e59a4a4897aa62a126266b64598cd3ad315a85f43ca13362e998ef2ccfab9)
(k 8 16 0x362a0a44a12242f9c67d1095055118a42225210c6ba86a5ab512250b94425421657244bd41dc8b3bd2244c541f461a74a12258a0c444c8444c356a224d98a85ca84897a891285cb9507942466a13294a9094e89d6c87a9e486aaa9d2aa7d5c8ad31463a1ab94491456851b0d094e83cad47aa129d6089d10dbca02d91ae6b69227672276b259166ac84ebd57e51c647916b094887d256799494885f334fab50e248bd4228b24e6923885328d223e99572212b518e7a8cab9136c544929164b92245a9cb0950d9423284e64a599a1ca13294a9094e886d450f3347d2920c4591c7497796686a757217e90acc7aa2ce548872a74856c863c24c52e5124f4a3077ad613213342ca921a46093a5984a55434d))
(br 154
(k 7 13 0x5693ad91175696a3d53ac13523e897a43a91f69e22ec329cbb176c7179a48c1486529cd3d9a2424aaeca77a8609cc8f6b92f4f662a1073196361cc659ba1a2bceb3d53a9114e21c285766193653c5d0d3b93d4bd21778671bc43b0c6ca7a8fc5d8eb9)
(br 166
(k 7 13 0x3355e3354e95274658af62a24628af4e99a9107d5796a4eb04185094aa421049b12a351165d8ef26c77639866706763a1a531ed6a33521608c130cc553a8486850a1eb545c4e942c36385250e3ccf47aafcaac85deb9)
(k 8 16 0x2845ca7450913b111250d04449f45d98e609125cbd450b944893b152668fa42a0a1a25289aea2a3065ab513a10e6d1866b972594358a2262a2ecc7304892e5ea72848c84e514244c356b951225c8a71ac86afccd14295a087593c35d2c7916abf22acd9c827cbcbf256aa1970118a369164accc62c7e9247e424242fa1eb50bf5a95e8b29c3094e272a1304b95a94f47d0f45a137117291a668da064d91f7591f4059717236819d6298c22bcbf99a124594e196a1224c12e56b5f318ad2d4af2742bd2a4e8cd56b6432cc33394e56a844256a8915a369214eb0447d8e778eeb94380c290a5576568bb4e4ad5aa843b8b563ae426d2a5693ad916a72b06537d033abd2a5693a10ab5448b5275821f517315552d4438f52c8c6ef16a7715e4eb1d7245)))))))
(br 67
(br 64
(br 92
(k 6 10 0x2ec8f186216125a8faa32123e85dcac84c2d6617c5d986c51fc895aa5c4198a5d9b237a2e84a6c71921628fea10fe39a065a91b42cc310ad75191b26db21aeb520d76a7)
(br 80
(k 6 10 0x1ac8b212ad13194a12b31c6212ad28d3a53b0c3fb344a4fe4253a42512619094c4c3539351d4e556966cb0d24494ec5)
(br 108
(k 5 7 0x119225824ea8c41a321372762acc4e8c56ba12a7)
(k 8 16 0x29c9d27a4ed7c833156927aaf8aaa8ca741c244245a98a4aca7522918a55447aa663c54c5ac8751673d848b31d6a72b472a8e53311d67aa1243cc33ae52425c640cf54266e478a716a490fa24ca5094a8949c6b34b8610aa3f9d53d27a5ad5d8a9e43cca4b28c22d67b095195953cf50a32ca5234c9ceb2aab2c253b4915a46cc33acf55392938c7f2ed4628cc33acf54ec6420d4e5687d518cb15abb0faa3938a7121538faa37a89d0e647d06a7206a3758c73bc8b9dea70e55da747594657d495dad452d2765976ad84a244a92e124a725ca3948cb448f222cb4aa23cb0ccb56828e4ecb1066595a51b0d3a25c9524e9d62c0432d5a6698a4e8ad274d21d4ad14eb53349d3c8752cc4552a4bad4cd18665a749218aa72b475a745395a4e9a43ad3a4913a79ac87526259b1480ab451a76321d4b52b45da761291))))
(br 58
(k 8 18 0x470eea72bc1755e3f98a5907599a49538458fa4957ca47a9d60b27d1bd5e3821da7e4919a759654f191c65794f0926e4c6528491e425464a5094bad46592e948d225a8b22a93a8c8f25cf28c85a904779a612ad292948958c8248d349465ea14f45cb234d252914719938cb1dea7242a3242bb84a74505174248b5690926c7197679abc238591c69e91ab52a4253ad90d94650925d661d71b23ce32d43bb34479a42fd165999a794e47198a1b47722d9b190e360c254e11684b8c4ac6c8f2d498a4ec5578d911719424cd518bf2ec93a12cb4ea44378fa84847bac3b9def54254e40cef1f509518659764f3bc4bb1c775a841bbc951de4ac255a2bc9b62a2429dc6819092c9ca4a8819caa33b8719e5094a5660d298ad45aa9e6f137171d6919c685c258e4c4a5c9ca48b30914ee51d693a12b316653a559635caf29d8aa1)
(br 52
(br 92
(k 6 11 0x4ea2e3e987352d4850f67183186b2ca75864dbbc2757626e2e0b28693f9aa74a1618c320cbb37b1c10b035390323c629ea9d6089b289b446d0b3c91e5093622e81aed3a77)
(k 8 15 0x87b354e19c551b4cd57a548ba1253ab45395e9d0fa4b9033bc9723d5a56447a934f1035d95b2717da49499abd48797709116eb4eb045258a8a92e194e323d5a20c6d115365198da12951038d9c6869dc71bbc81a36869c68b53871ab46198aa72fc7591542d6a56b2c485354a8c33d50945a06bb4e9011825dc548a97e5da748d9e67197645b155e911d67a8e5849363054e3155e0ee9105f6590f5d937095a8f53ac4514c659bc48ad47aa9c25c8f639de7292b0956a2421ac56184553667638c72544e8fe8b6587d22d011169d25c3149d45b2c43d3a165352eb1d8226c831de809354eb0cd71cacb5688b116808ef4eb0c95a3675916c71163fb3461916c557881bbc770fa4ea2c578ef40d3ac312a20cee45b3445b2c3b9de45b154ea1))
(br 46
(k 8 17 0x932942494a361847f519e47196a46ce35395e5248a93d256878cb15a4abc38e92a72c8e32bca78c8d745cb51d6a707238c9228abe522bc2ca9e12950d7117311866b9f42c9ae84a9c8d8e5249311f5092c8e2af4ab649ba5246dea4a5d684897579035047d4254662a247192e2ecd94555e2bcf522b314248ac6c77a4281b8d4e4dc45c6ce3518a72ed39424539e56a05945a9ca366a4440d1e1352c9e48910a4f49ab64f2448841b60644904318da91538595241f4489954e61cd444922f52428688248a1481ad5461f51728c8ba12af1223ead52e22420a1536b912a3c9729c86fa78fa4e529144671f5164e682154852561218e659ae161551527294cd49543460b8c61982659ae023d42c92b313ad0915e75946c318640d72d70af45b344a916cb538a74e4592e58a31caf31512a1)
(k 8 16 0x9babcad1954916656c641f5665a87d57ca50928c56a3c5d8939d63e9eb492c8eb94a3284a7423d5e29ac315e6f22d3a2b4c529a8b8de28d169da48b32bc5d95e9d248ad3342ca767218aaf2b4a329a9d8c861a74f21769d84a442bd22505171224da2d5a2bd3ad915e5191e4d8629b49c89e650f6959c6799464dbbc42d6a3ec0d0d4eae44d92a518bf32d3a28c8f568cb315226c8771bd171f57226c72a745d88a1153a9584a249092a8695d434922c89d849723d4e5113951685ca125d56d1f62a62d24429649cb950db284ece4b68fa9899a7aca4718c14ec24892e69a0fb294e4892e66aa1)))))
(br 64
(br 148
(k 7 11 0x34ab19673112b190458aaca3366b490a32cd2a4d43d90aa728d3ad90f247885518a34dae4254bb22ca35689525ca35a85acbc1a4f656a54395355396a7928d3b01109b0915b4aba3bd15576a24f4f52d45a4cc276a2f513ab51c6154693d53a95151b18954bd3ac513f95a6315be9333144ead51512f28d3a53bd6ca404b1a42bb29c7a96a3ea766aa1)
(br 139
(k 7 11 0x2ec3ca36a712a9d0955383d90aa74eb646ca1253d2f13b1f3bd0da484ea552f8ca444a96a1ac349b28c8e29525e8f96a539e53a13a6918e4e9e55b0112f484ad4883d54f2f484794b936b913a808f22cb6d2427d336925c93d29c9ea7612a1)
(br 40
(k 6 11 0x424d9146b9172849b23672a2d14b4f4d645546668f3651425d2926ca1236509ca8c54b53d3651942453e5e9ed26ca2e4d922dc45c9b2404b93648a284baf3)
(k 8 15 0xc140509464d914616b5197ae493a3f5913a629015a93d405ea5a4d98a8a33349e8b5a88d9aacbc8c9b341ca8b4316623169218a471c6732d54fa88d9aa8c55452155493b0e84a9e99d26a652509366822026cc9ca1c7c59cceb37d0d9519664d90938cc51ad4246cc52e451a854e5d1424d89d29c9e3d4d62e4d94246ba58aaa932f4b51f4cd46207494b4f2668b340cef9ed944056a7a8d98a9011e462ae50936519ca877a428cd0d4f29e84d24545555263e90cfc62cc4909673323233692243515ccaefa212a5a7a6b2924fd3d8fa5a99a8c5ca1279336ca19a254cd2c8f3490e3a8a7ab92c6d99adc44b9464653a0f37d1742eb1aa898b4912a51c65222d44a946ad276024847905d4d6c6909674950853d3aa72cc4ea8db21775114e5dcf4c536572f3))))
(br 52
(k 8 15 0x4ad9a4d8710ba3891ec557a544790323c8553a741ea795685391f211ad3ac115e464908b45d13b35798953341c4d6908f2668b4a990d3be5e40eb240c671df433aee37d2e3353183155e53a3d1b1015794f0d12b3bc6292b1947efa4845a17f49365399aa762e08b8fa74bb047a558a4eabc318eea7a6a442e96a9188323e8b6388b31d1b398bec55350e2959484192ec70fa8b554a6a529ecd415f2145c543b9294f55e9571886cbd3d11f4595e9580822c9f211166b29294a12951e53a0e6632371742495a429aca47711b47c0c9493a47bbc4ac354e22c17493a62b399b4da4a529514f4b1494e4c68ba532f2733d62a843f883508908d65f8f29d4782ecbc4ec84794b94d45d290f2630ba6d1dd36b9)
(br 46
(k 7 12 0x4ab645aa44244b24367238ca73ca8486ae4465094a8609e6956c9724f44ab8c4aa9cc54054248d341c52a0a78d8a72cdc6956089b1e47d5c859b8c4654f1b334b52e5224e509106b91729c8792e539c18b9a6b8c28d3d9c8f30110d9c972c50835c87740e368691ea75098c60922435422849726d722723ca848da4486ae5e63643cae4848f25ca8480a469a2448da1aa112e4dae62e7b)
(k 8 14 0x1fc8aa6a54338fe9d0a34eb646ca121e509394c54546ca13951686b0ca8a90aa333479b28a358c90d2479a6a443f91e489464dae4a88922ca125c8458faf53145a20c8f4349cb34165ea8a98a6b28eca24249165494e44a9c62553b092e69aa11011fd2a47897a426b28c954e851a75b232a2b52128ccd319e62d115215463c99a28ccdb883c97e9d79d942553b4d4887f2448f28c86a6d722550d12459424b908f1f5ea628b435a7a6694686d946692b4d509bc1fd2a479094e851a75b21b23ca124575a2d23671a1b651c6424d91e53b4d4880fb491b50d358f29d28c9b5c90d2a25912471c24b90cd7a98a2d0a377a1b6510a525094ad35427b))))))))))
(br 97
(br 76
(br 107
(br 73
(k 7 13 0x2771f12a5ce5e28e7b2b09ba189b998b92724bca49488b1ee3ec79d8c54a5752ea9518e28d57a98a5316533d2fc256532f95c3c6c845ae5296992b23f3b63c5c27f3d698c727a952675928e1e43c7f4b97f0308b949722870f47d2f63a1b0b08e5f9062e48fc352f13)
(br 98
(k 7 13 0x21e911fc7325c3f90349d164b92b12b87a8ce64c4a540d4c4ae26292859e881978671cc9ea5f711039ea2697a0497d256a4ad2e4ac8b27c38c0c81d2546b914628d2f44c8b21e959589ea5c4aafe061a65acf62f1b12a898e5364a3b988b36422a9aa35f87f1cce5365062764587195c4c42a5e8990f0b4bc3451885a1eb521ea33984aad48b28e4e4ad173bd0f9c92f29)
(br 83
(k 7 13 0x216c709752ca4949064a61eaca1c216c74a6e623d1b4a61e9512b12b42d4a429e423a1e95638854d4a55c9172cd0321c7921e958d8364d34e4973ca94f521e9594cf4958d38b842b4c8318e94a1a97858b33944292b2e8a5214f2c710a9587cbc1432b7797325e062861ea3)
(k 8 14 0x5553144c3690a39916b924f0d24e60843c3d1669ca422ef52361361a9126a59d2fa4a7294cc56a2d495518f51ea34a55422fc434e2971030f52834c73206a6135594c61a94ad44891651a94d701117ad8b92553d2fe5643c56c4e3621e952fcf64351b1ca4a94a3d14a6121b3913f27458ac91b4890f44e6245deab521a4098ea58091b08e4bb1c53e6234ab30d10e4aca49f2528689563a949498ead06b439278994a42ae6167f2562ba168f839c3c42a4e838d91723f0fa985fab31f2368bcfc5fd3d2f8693d395350e695948bf4f83e92b1327e4ee4f035189b254770ee4aa0229aa0e4501a9a0489a5e8f08587c6c97a3e2770f9e94f98ca54ad9))))
(br 119
(br 98
(k 8 15 0x13d4bc9e9dc959fc4294948a1c8f12b4397e52d4c124fe4590b29095a1c770c6e227c771fc9386c4f47d024f52fa49492924a9cc3b92b3fa06a61dd1e49ca3ab68fa2e1ab5045aa2a3d661a5994ee509f4fe560c429e4659205499e88b4ac8ba464593195dc422e4e49c8b95d250d5f92b5653f34d031398690327898e34ec539ec81cae5e27aa78519596418d2349434a4a9e1ac8395ad486afca792795a9d0e9d14e0f48a4ac4f4ca9110e938ee852c88510a32a46920ce8496495d2493d4ce61f4610c4938d6458a749e565914d4e656e50a729f2795d253a19c7721ca713e9cc9e1a47d2f263232632b1e691c9e52a3)
(br 73
(k 8 13 0x6712bb7d1cc0a9a8ca1cb7c5c87a5641b1c10ab9256a56392b28f235793148d2b87b8c4ae5e27281d6481cbe8e2148f2bc95b1ca39ea9c2d58e5ca1a276c74349e20cad2448b85b1ec9e3db790d60451dbcc222ca31472f09195cf4aa9ea2456b599c92f21ca755c879747295a7714e9139829e569dcf41fd8e4394f2f44d0b1f087a94f22b52a294d32bc7a94a9aa767a4ad0f519232632b5f93914a4ea165f290bf28f595d64629d4787a3e43d2b47c3ae5e5197e2cd294bd1fac923cf32a3b9222045a2e8919aed45e4d4a32fd752fa94a3f59c092b43c83244fb15)
(br 78
(br 138
(k 7 11 0x14b56ceb2068b27a27cb59a9692d3a95c6625cca32fd2f9493d16b4bee331ace5491a5e48c9f9ad5bc3aae15c5f96a6b8b87d20cad27c8f2fe4e63dec75a561d65f43d51a98979466d345492eb355c8a363969564aca5f6d4d6534715a5948da4949408a39a84d5a88f91b4909a6d2929ccd4ca91)
(k 8 15 0x11748d2b26a7a94a52d2f42ae497b1c8c97f0d09cc8d4b5650e24eb9d2c554a5938a591d64f226b2748c52a6b2b5f8af26a5795a52c9e2631c3aeb69dc9e5ee314697879296aca1c5398e93a8ca590b2fca8871e49593ea32732fa3828cb32cce4f320c9f0f645ab6260e6a5d4451d253515a8ca56b516a43443a5e51d26ca46a6a6529298a6aa548c7cada5640d8d28c819465b5ac91a2f5b10f529ec3061e8195f3b23e98caede2ce87d1c47c514b4bfa5ab69da56871a657c5ea628d531073b1067b10a8b1063d9172b6386115e734e45798e8571cf41ac8495d5bbda5a14e87149aca9a7916651d4f2f0faa372895a5e40a5b4f49c40c243eb950a2568bdecb4967a5aaf9551c97a8f397a879256bf24ea32572f27ecca9240cf49ea1a40cb54a21d3d24ebf24e49e8e96a8e6b29))
(br 83
(k 8 13 0x9e9b421da67306d3062a529fc456965cd3f6667a97a1447ceb428653ae2a9126a4bd0a2576f9e92b164f32463e194339b432a1e912162aa30954564e8790a49d0f488acc8d5ee312aa5a8e8a93b9e97271a3c9da5626d3b4ac9d93e5e2a32f5654747d3d3c88f9848f91f52a13514f5154a89b23ea3d2d2b51b1c49d2345c51cbe8e4663f0d04bcfae527b352b297c5487a55824ad1748d3d10abf2b25fa7a7921c9dcbda6277592fd3d5785290a7921e95a558e43c42ae44ad2a7aa854729)
(k 8 13 0x1ccc74352a47ad44fa567a90ab925e3d50e22e26212c74a52aad15e435064a50d45a94438ee93a8c508b3194b9cd43f96650a543c8fea563852b1d0a4f52915a61134529fcc107f1855a44d4ae524e95a46eb458852952208575a1e93c8cbf0ebac9fc429ad5ee308752d273ad1648856516872558e578c127c3990247a5263ab44397e21cbf1288d7a887b4cc742ae4214815c88b6391eb50ee1f4b52168e938e640a8cff15)))))
(br 129
(br 99
(k 7 12 0x4bc97a1e4bc3da970f2c89ea555a14f2f59d9c4d92325d0f1d89b25f4bb986727c75a76a5a3cb32969bac86726d474f13e5993629c1649f538fe49136404ad53d9c979787f0b25693ea726e8e93cac3f9264f53a295b313)
(br 147
(k 7 13 0x25c8593659a570f15b4ac95dbd3a23295a8d7216d2325e3627c978fe4f96c4fc8c1fd469786a9c5389192f01257334eabc3e90a43aea3167e9695e315161ad0b314d94792b2b6364ac42b445566295d249ca56b39170d12bbea1e4cd17354e895c2d72bf)
(k 8 13 0x2569d48c53b4c4ad3a971266c98a4ad3927d4e2a7572a686a5c3192b4c53ea71b24ae2a874e897478ad4ad1314e43cc63659ca72570b09d9595a4fccc4d663155c93f4b4af12256a2628e9f1b2ce4ba3cab895a7d0e27d2e2b4d12629f53a74274a79ea664f52b8aae65ebf2cead9735669e15f2352c5cdcca692f3f4ec5fade2b6a727cbf5cd667a0bfa9a745fae63223cb912e22d3e57a7627171368094798ace5f94f12e0d74b4ec7b53cc499c64988a748cac3dace479594c57e2fc85a7e576f4e89d97e4dd3ea610e51d3c5654f67116acafc13a870a64da8e9eb384ba2d7f3118b191824e9465f88729d3e4bcad730f)))
(br 121
(k 8 16 0x3f93a5b34c4ea5c25485b351321eae18a3f96c4720cd355cee2752e9f2b24a8d35cc97519199ea9c12f1b5984bcad3e1471b4a899a729d688a30874a9fc4b8975991f2cf3d4cda29d13e5992ac59fafc6288b4cd3a6c8fe13a7f46d7e3649d578d912b89a752e11e4fd2c7acf45ce96952fc4dab64b6975953c5c5992a23e8326ce32fc3fa867189aaaf0b22e3e4c51923329b3a1c4fd355f9295999c45c5d3e4a51b46472d1c349b2269428712d466e717478d91fc9d5786310b67129b3b9414735b3a548fa5a4a5ca4ec9b9aa7c8d8ce57acc4dc5d4e395170e3859169f2b26c8794e94eb34bc3c98a324b84ecad0f102479134e97228ccd94c7d3e38caca1c7191727e528dd2c949b242a54a353815cec8b16d0f25d5f27)
(br 117
(br 139
(k 6 11 0x4542cc8f8fa2a578b34ba4c9795e2528aacc8f28e48c7cf247d0e9d21a9488f4093e1eede9f8c74a53f09f2b4918fa33593c90d46ca3a724fca59a2754745495ca50e185294552aa7)
(br 147
(k 7 12 0x831068f4bc52d2f30c0441972529fc3ca742763e9f12a45822e1b01358569728b718fe11e4bacca4a1a4be6a9f1063faae43a468b4eafc43883608e5214a58c85b2fd2a0b99a9944faaa8509f43b9494a547227c71a524a4f250d2c52cf24389f66a0c5292b2312abf0e8a312b8f0ee63a7e95ddcc992966d1c870f29f3f89d28c65165276564faaa8545443b9451a551aa7)
(br 151
(k 7 14 0x13a8725c988d252826d2c4793f2320dc620d3525441c54b912325d1ea53f820c9759a7f2b11e509722156652a16acc7d4f498874eb1c23cacb8c9d9192eaf13a21c9759895a5c95a6ae31ad3e1fd2abf)
(k 8 17 0x10b0cda18793369f2319aa5cac0cd53cc5438594b336533f2462b6b2284ada59591425694b4b3c847a4c42526b32023fab449a843fa952a074a51063fab59a21aa325446d2a51c044a90e518a3d2c4ac8c97959514fcd3426725910e518d342d3b51ca3d4463a536b20696e50c7564f231d9a2750e8303cb1c9da58c7276b266ab443946598a586a454e254698d1436464bd6427646a35788525d3945423e464192e20c97aca1ca389d31ce34a4f23951543d2ca1aae16b2347a541fd5a31d0d26b2953b34a34fc7c27d39689431ed1b2e44f96729166459a29d959695544edcd0b13ea39a83146caf22c4ba761a434859fca5843cad0a9d1394ada2435294f9294aa9e7ebf))))
(br 113
(br 147
(k 7 13 0x832b4335132555a52a3c569727f27640543a5cbc668ae2b4b92850e52c874bc9519aad26aa52851e284793352f0f10b4794b20c868b398c2d23978bea534b26d2b87a9c2da1e44d2e56d3bd388ab352fc6845d6c91ceeb2af09d5985253b2b4d50d4592abf)
(br 151
(k 7 12 0x2ce36bf026cceb34792b254e50ba398b6b35384d62a9d214912569ab344384e9b32b539cc4d972569fd3f0f29620e3656531878852564629c95215424ed4f0b53121f595986509d43c553519aac8d29544d5a4d48510a9a97420d0b135c9415cc85a374b0f28d93b2343d4ac725622b634cc5b9d86b16e265f89f2c67a89f9884398e9fc6cac42c6e1e1dc7acad5b46e46af)
(br 143
(k 7 14 0x87098d2e1e95a7243c83175135c8b321498c55420f70f246a5cad4a19a899456f19aa5d0c27b954aaaa8ad655ac70a59c9ca4185d15943acca12961e9712e45443a269d5c8731fc8b56a7c5689f6c827d2f2b4d50d4eafc8d815a868b0bfaba872b09d879231b4ec761ea42a2acd25691a32aacf486aff1a0b3346d68b4eeb2af)
(k 8 17 0x48c3356f53e468f2469f15991abc46c7298f2b1d9294af1a4c52b4a61628e9f0c558cf5c688acd52985a1c638f5c69314d5298583058f3146529b99e69636495a9e84b1c95abc50c9b1ed1b08e5098b2b1d84e9832b3471a212c7276168701dcad5e454d92bd3e6b0975988568865214a5639871a47f4653e799e93952498cd48507b52a2a2950ac71498a90b9a87d1ad5e4d55a9f6688da569709795a6a8b042a748b2ba274b2a4a5e5625c8b9aa7d7e13e5f8bf27cae6389b538ec4a5196394b26d4f7325694c2d2a4f529253392aa52cc448d39aea9221c97a9acc99a52e5346b30f))))
(k 7 13 0x26c63c6c9ea5e4f89f4d91527ce5126c74785ca6c4f98f3b46d4f431294f884c5d16bf18e106c727a51a9e7631d3b45c7c32a96a751b6892f728a725e83638c74a494a6c97a0d3e57894a7d7f2b09f4053163828d2f53b1e5622c25d3a94a7d7e29c972027295a478eec72de55d2f28e529f8fc2c13a9f9fa3e1164f92e9d8b91f45c8f46d5e36422e3e859fc15b1f4188b47a758f13)))))))
(br 82
(br 80
(br 148
(k 7 14 0xa731c15d49639e410b0d525358f895a6a9f2ce1e3ae2ecd06122f7156dde6ba1622e91bbd2647d1749cf324f0b0af5c55b2147b95bbcd75398b211e6879de63887a2ecb1d68f1ec85cd59a25cc7a58f335cef90a5414f4b48e3e31c9ca7cb319679a561e12d53bae2e43d2d6bcf48791712b0f6b895da52d758a721eaf71921292c734ddf2f)
(k 8 16 0x7916495d250d0b2a4a1ab8944779ae4994f1717653bcc5392629cf34edc64bca74cd1f38c90e346b8f572335654d6924ed4d84835e76a6c7d0b0cd4bd754d4f59d9e6a70ef4be7679b8c4b5110b909659a8f38690b236a738cf22ed0b116e312653a1671891869a45da167189dd445a86964859c679a48bb18e86a9c6394ee39c8639df4d18e778ef53ced17849849a8d7a891f90a1235e9231e7235d331af1f49863d2435926b985827e9691c7c18d8e4d52b4bc3cb8a772f7185063671871c3cf245d61204d3490ce759a64ecf345d0a5447922f212aae451cd38bc2425717639c73953cf44882aa050db4a724c422f0d489352a88bc34c3491c6639a54d61b392c91b38c8bb1c813cc044365693a5a4ee8298849545215c8815e4610778da1a7196466941579a6692e6921df3b45e1229290ae50d38e72c5))
(br 72
(br 139
(k 7 12 0x970615d9b262a022ec799631e5aed93145d9e701b0a046ca021253b3350fb78a7406c28f1de43d7e4783cbac3ca32f327aefb091f27a44ec244e9e95d9d3b12f5391f0fb7a742bc59a8296b5db2a4a124254995a031b13a27501ac8c54049d9c9013145f99b654d6930d)
(k 8 13 0x38d5f2f13a1dc5771a271f0ee214ae33bbc2b8cf0f23296a1ed722681a1613a62afc819c6a79384ec351b44d0b126a495e4fb8e3e25659b8ca9c0cd38789fd4ca0a5a8cc4c96c2c8d91f0f6bd3424e8f25e1e24e87c0ce35390344c86dcd1911f0f6b8e34f44794e9d292c577889b5c95a26ef12e53ae68cc7c3388f6b847b8d1b5392f0fb8853c7c93a7e8992d85b5c6b903b7aa634e36525c70fa698c29c3b94e4bc663e23c47a1b194b5ae13a96abc46e9690a9e4e25aa5d651927a62d25de13b2711eb7a366710b52d1e4ea36a708f6c8c29787bcc4f90d46cf342d4e23e9f2c242e1a8d9c6a793838e8296abca7978aca928cc351b1b28ca3dae146d7166b7a3cb7a7459c6c9392e23daf53878538bb2bdc73d0675391e9d212a4b15df3b))
(br 108
(br 129
(k 6 11 0x53d6f98a32b9135b4a831b1a64bd4c4f5e69d89893e9d23edea9c3c4ccc6a6a7727232898b91975314f1b9ec5c2b9133190f53d4749e9a2974f8b93144c97cac4c6eac5d3e76c7)
(k 8 15 0x2632309731c2d1469a424b593731564c64aca5ab3314f6530f095a6857b1cb34d6529dc9c237713193d46e529dcbc6386590a9f13a979588f27d6650d695ce6b1f2964a94b54d6613f3d173a1cc66a9f88c93e7727aa72564fa5e3e52c95a7e25aaf9aa54b327e9aa569f93883106a730a339028f12a80a3e2974f5667a95a7c8991347eb2978bbcc4d53f4b91e1e665a7e3e23d8f0b2569f8a39a84ec9ddd58e2153959cf418cf62e91e951764b90b2f878954be1614d3d27e31cb34aca3713cc31f1ed2a1659cee261fc94a3627d025b25e2048b10247a54baace7b0f0852ee7a2048f89a0e2ed725e8f8bacf50b11f1363885a26c74091f43d163cd0b4f829cf33d4bc4ec4e2ed3))
(br 92
(br 98
(k 5 9 0x4bd130927d2044f9c423d16d327a3bc6b97a261c6429d11789a5c164fa3bcca3bd1f43ce2a3)
(br 158
(k 8 15 0xc713a5dc5c3c84240a9c4bd768594ed722e9d8936b93b2ec81b4c81a754e4127e8b8538fe9f44d0b2569ab8e3e40e1e42d2d4650f6b95c979650f5878c4538a7b8e14a59912d53987d752112e81a9735209171d6545a6abc7c8f91fae8ef90a6b4b464546e222ec722c9fae93b45e6b0f2be8405d4ba7ca78fa1e22cd33ce2e6ba0c97a1e24ca72edae2eca709fb8a429aa762f331ae47c40a432d46443e8e6b946e261463a5652e7f71484a5cd69a47d4b4650f798a738db1147811af510ef2d5af8537284d7491c8419d6f87a97359ddd42ce569793b8b96717653a16d71675358eb313bbaa6b1f87877ac24993b539771710bb2aeb1fa58599ae8f95a791ae108a3395463349)
(k 8 15 0xbb29ce314e718e35252d28dc45d8b58fc5c71bcc998f58f9c6206a738c4bd76539c7713190f0939fa6b1f29c6bc2c6bccce3a69e631c9f25e9ab5c6b8d78fa66931ae498d735c2caca9697a9c97b8e7647ce3216539c6633ccbaa6a9986b859214bd4e71cec4b5121a5191e338bb4e477cac38e5e44e3f7131893bac29e8e8fbbce3a689ac3d2779847eb27944ca34bc51a5f0d29697947491de5d54b8fa4f2124289947359d85dd1c81ccc9ca929ac7e2e9d2ba9a9330c8a4bbcc7a8a129c843d0b684aea4b1c4ebbc5258e47e2e5984e95d4977d64f212e9f13aef5f847c7d273cd1725649e92ef42c3beba9ad2c77c8d2d908eb35c2098559692ef38e5e082a4bbd0f1de87aec20a9275a1e7f24e9d42d4729)))
(k 7 10 0x63a8ccd12f18f3d35a2631d4628c6b8f4b2a5a9ead4531913a6691f13b19526a218cf312b1712b290d64a94719308a31970313e5b18e519ded25925233466ca44ac64c218d1713a6b22f1317663a5445b36d2690ae38d03a486728d3e4b91f49c46e07170cec725d4e2d49728dae79)))))
(br 70
(br 80
(br 74
(k 7 12 0x1848d91657c55011765790f21ef320303668fa456634902aaa2bb28c8794eaf478a7638a8ea53186ce48a87d1515d98e5195f351df15d48bb22c3891eaf18e6ba8dea32cd73bcf52d640c56632934238cd79e887b8cd7a8a5309)
(br 66
(k 7 12 0x1c6b2b34669244c51e63a1a5393b3913b45e5e90a268591722f3d4bc8bc84875388744d0d4853a4bcef10ea771ae49c871964812e6ca4c62a2ec36a9c5199a9ea4236de4617aca49ea9a14d5b35eaa3bceb1c6531df5b1df2f35ecb09)
(k 8 14 0x14d0fa38d0d48d244ece44ed17978f345e428990345c479648122f219eae45e6424092130839a72ef4eaa245d0f35e7b0912f4f4cda489d9c8e325e89d949d5c9213365244c4ea9cad282af27228e527d0308b33d546929c8e394b344ea1a9125e47e4229ce35e55d9e89d89ae4ab352424854e56853c84719af3d276438ef8ba76122a68f12653b1c77a767213b655353d25e518b345e7a6d2969e947352d2a88ef45e6a9ec84819487322c9c8ef29e429aa740e6e342cd652d13485764e54e6d2a21c92572f519a3364212321334924c4cd2c838cb2cd04e95f31979416684e98f2b334f5909a6d21514c6764f62f2f1e631e761ae2f2113a875c898b1c4ee5e9094e49ae431e064bdde9d9c8ef21c93a2ecd12349ddf21286a7a622beb693cbc2ca8e5315)))
(br 92
(br 138
(k 7 12 0x1664fcec77ca47a93b1711f9d88b4ee2e3bc633cd3b1b317a5898ca53b1a64ec5e5e6b0efa58c627cd79d8ef5652f9487f24cd91de4fa762e790bb51d3963853c9de621681b1e763be5247c36a92ef8bc8479a2e214d927652bf0561de81a76924189d26c5313a4d9ecad208a49143ec858227c9d1643391e4d93e6d2884be1ea5cd4339b442c852287)
(br 122
(k 7 12 0xad27ca590a9ca9c9595a4f9fc3c90a930e642c2c8b02ea468523f4b4e54ed321e3cc6743d4e498fe9710f4d834cf48bc84875383590e90a266d4faec25d4729c44e3e77dc4c62154725c6725ea79d895bbd0b948a719de634cf30ce428e6ef438358f2eb10699bce2e9d)
(br 66
(k 8 13 0x9ea5f3b4a46c93f9ea53173cc48da6872929c9231770f9e8c7a88c794ab43bcbf358ef8689347a6c75acc43a2e798d99c8f3a8877cbcbf948ef23f7113389d3477ca43acbe2489db3917173cee623e93a9c71a1675a06c721a81afc3693fa4bbe9653477c5c77ca6463ad033bc99a935d1d6819e677b44998a6336525e3ce1e6b95b51c4ea1d4d0e3639de6bcecf32092f10d34676a69e641d089d9e64f62ea71b2a8a6cda4ec631af173cd065e4aca4e84d95511de81a769355)
(br 154
(k 8 12 0x1754cd490e443ae22ede624cbb8bd943c8e24ccb251ca797f1f10e79a9ae31c733bca741c67921e969097f292068991797881dcd0b4fe96d917631c975388b25dc6072bb38c936089338c6998ea73c8a738c9252c41a673d4bc204da3ca9c4be1e5fa6db213426904490d1339e44cc833391e594e91418e9a7993d9d93d8b92b9484d365514a4c88c72ee9e2ed3f3d538b89e69d9218bcf4798c79dd452956844cd647cf55117ed9243294d86b2fc3db726ca73130eb49cd65f869d34f345e27790b220b453a5523e8b88ba762621c31dc5179789d5f9031744eafc45d3b1322f2fb989d04ea1e9e4fcf4bf4be1e25e5f91789dcc3597e24e26551b253cfc63c2e9665)
(k 7 13 0x79a2f570ff2b244bcaa26c84110268a437511b9da2e799b49de84839ea9c1e6a742ce39e93d4e5b22fd0fa8a6c4f463d4468a429ce8482545060e551a4ab48ba7a19d7e534f323f17909714ed1797879a2f21436269d2568fa929c8ef292872fe5224f2b47c94cbc818beb391671cf427672a8a9b13b991f1a281afc9ca9ac723e53bbe964e49ec5c4ed35299188bcbc68a1c228533d44e3265)))))
(br 72
(k 8 14 0x464a32bcaa95457946b29943ca93351de71a37151e65196628c13cf267539194248229caf0a6f325e9084f40d5e6728cb21669f2bce226c3590351996a72a959524aca928cdd48cc3484d3428cb2424da3661b6532881a9c819df491cabc9e4d8a82484412a90334cef104cb399a9033bc19ca32c8d3591e4799df398aa749a8e323635146658a846d66e316681a2f6542b344555322ea73bd0213b49fa298d25194263617659063455de1de8718d3b2cd64439de538ef2aa2a7913baac25c6ad)
(br 96
(k 8 15 0x42d1711f0f252338de47bbc39a1a948779b51e9f2743f9c64e89d2b2e525452d213e9674f66266cd477c565256449b9449a56321273156427e63352629512998ab3153c89f27aaaa5612b30d747eea9984aa168a9fd012ec4c52a393665226c8f0faacd94958c84a52a8ad6423e6a3bcd731d2a8acc4f284a8c46438e92999e6b245519292999e6625a529253811299aaaa8acc4b2aaa4862b5934a12ad04994a3234a1210c98886f36c8779cc7791b79c9c719df153f85d18c6d1cc364b691a1e40c694b9f497a1e939de75a0cad0e6368ef34a3d7643ceb40d26af)
(br 108
(k 7 11 0xa714e51aca851e68593181c544f9e685889a3c51cc607350e247e6a29e568587110c7f22ebb28de611ea728e062064c5e6a728da29521681893b8c1e46b21cda99c0c98bcd4e23f754cd4610d31e4ee33cd5e9d)
(k 8 17 0x21e79a3c538c77ad943cd1e23cc738f0a524f53087327ae3b2a14a4a73350a2388396eaaacc4c0acaaacf4baaab4d1eb210fe1591341955594da3cd0399ce4b25650d13d2c9335a6b3652b24ce63758c8e325eef0e4269551c944a68727129a718831b5de59849554d56952477ce4209491cb334293b7ad6479a7671a3e99a9a47d0a38ca4a16aa3cc877a979217499acc43992e429de71c24f29d0c2424d0af33120359ae885c288bd66ca45c71905a10d283526aa6043ccc66aad2123c8e2288a30f340d1e8d88f71a9c47ab4c213e73216a690e8bb1c1a54e8f15a53b8e7a1a47980a5430aca5253513ecd212959e91710b191df09159424f5539e53a13ecd0a73cab422b313d46953a760281))))))
(br 64
(br 119
(br 80
(k 7 13 0x4545ab142b8da62a748a84a96b314e9e414d5ab16422151f0f52a90aa738c43c54979a65ab16a21c751454f2b916d2e47d908bb256e322f1f316965449d3165e47d151647951d244ed4d136a22d455214954ec241ec8f5f62a2ec9d4250a62a6ab388518a9ac84871e69613b15292853165e212bb4a8552143b91e9510a6d5254729)
(br 72
(k 7 12 0x5853118a4e95515d5a5922a2e9e416a85a8935b2a7a3cc9591687117178a89f62ae415d75a8975b2a7a4e89d41c648a96a316fa2e84f6561bd4b20cd3c1a1c97a3ea7dc49ec5eca4f5150798ba766b490952d67a4ec872e4b5a88b92d6ca154b52553b09)
(k 8 14 0x1e447c5393a5713b7520cb210f154f6635927a254b21773d27663090b3a7a51cd51531641a5663291c65d91f4f4bbba8a712abb274ae29c9d2ed07192529e89aa9e3e2527f8a84d91ead719764249793c5395a8723284a8d3b490e3a88f54d65247ce3b28878a894a2a5da8c43a9c86a6c8214f5110b2922765454278933c890c550e89edcae26a1cd45651ea52cca5acf4438fb15ba84a5471538c7a90aaa8a321d5aa706f9a8a38a89b28d0abb3693d454d328cc721285042a8c9f8fa2a7f29697a7a90aec4a69a8c8fa931364993ee3a485da9c0ce6b174875aa7d8ab914e5193e2933d10b6509f43a2f155c871a3f654f443c555a20d154a8369070910a56946794648c89f3cd253ad1)))
(br 107
(br 80
(k 6 11 0x25444ea24d51521642b92e228a9a4bd219d93d8bd248bc2490a7a5192b29131a48aac857248652c50fa484da4290b63836c857621f0351a9c174872551328caa3c8da93)
(k 8 16 0x1190d70b097329154a8da7f0da3e92a9310342e764ed2b8b90342d17478aaa828ccf52f486362561a4c51994a9c4c4da1fd0f4a91753aec4f87f7987f24cbb8993b21d2924c7f2ee1ea31153f88fa2a7f2124baed220ee7aa544fcbc4f9467913e51c643c92e4f9472980ad442901252975a93e1fc972149ea5eaca928ca454ec50d23ca5284a32368452537d59535a488da3d2954e66595352a75942449c6522ad0abd0e7a4a53b978a349de627e63146062428b34c838b849ab48fa8c62a7e262572f48498a570324251bcc95c5ca8aca62c4efa29f2f26b3d10e28d594f677032ea4198b130552154e62bcc41c5eaa16a6531462a163212e166a7cec95a77175394956cf443d648b89359cbc9aa2a4589ecec8781a8e1eb9))
(br 99
(br 129
(k 7 11 0x2d559365192e4275b2ac9728c8ac4a93a5a9424122693a2e26e1e29d2b2cd13db95c4069e18cac92567978872cd6717653d3e1f8b0a1348653c93110f2b44d726d13126c8fa78872ab3b21f4d95880a7b2f14e49c3d6749)
(k 8 14 0x24d2b0ba3ca9c10ea6a530f4d94e065289753eb90835252997883524d14051e4ed4e202874ed294fab4598b3438a294a5443c23cbd1f53c8a90b71318c10f3012ed0e47c4fcbd279d949a6a748a92a3c8552766d215723d495848875c48fcec42d369247c8a90a6d20d4994a845953d4553e21477478a74552a232951e53a27c43ab4a68a4ad6522b4b343a5425652a690e9d8089527c8f96693095a5a4e9d2524a42fa773d8ba9d8227c8fa2ea59ac216b223e967912945d3e24d2f2f10b215c847cbd3d216809ac8f91e932744f5721b652f5034976925ca53152542e531a48da8550bac4e9175393fa183cd2c4fcf52f4863e27e97cacba8634ecda5a54b556931f858979472b13a53d0c534634a67a51c7e1e4051f2b28ca7626d3))
(br 83
(br 147
(k 7 13 0x25c50d352913a59d0e23c8d9e43fa1e9623c6291999a751b143294aa4212b354ad2151bcc59d3b10f1fd3a6345d2a4396753e5e1b297cd43cd3a952154690c0c1334aca5821e4c12928ca4443c053a2373b569155c89550bac47a1e3f87f1675952cf221d294ee5e5d48aa53490a179ccd2a4ae42e3)
(br 139
(k 7 11 0x1599ea5f4359c46e7a4b4555ce96297294852d2b68fcceb252ec625c9d7abcc4be9eb38b92b6b3cec3c91e4cd2db0973599e89d2e633030429e53a4552a13a9ea5287252918ca951e582236ad13e3fa75222444796635cf44569659d3b9e9e49ea3f215c87aa149545542eb)
(k 8 13 0x8593626cfe3997687087729664a98c4aca49d839c2cc694b2c3954627ece4bca35344fa1e86d312e4e8b99e92a51851a74b3a782da684742c42d23ab9469b2ec1f5732b13767438a110ea693dac9b28ca748f31c0c4a895318c1232d126a95b393d4660621c9559c9acf49aa534b4f8c12449727566f30c66bc773165228e1e2862e51e86a3616cec4a9724e88550ca4a5a466893a23d1b56942877593b0e5a5a46874a4399294bc2d9621c8dade8690f25ece2cd0daca542e5a2176b94a53e59cf455572274bb50c842424fb3921318ee5bd1b4ce5686a8de71f)))
(k 8 15 0x3baec94a5c9794623c1e51e519dd4749ca223c93b044ec04a194836aec7f2750eeb1297589749e16cb0a23ae52d31a67590e0dd3f177572ae7f3b89f953abdd4509b54920d334b85d9064b9314d6e7532faa9a7462ae4a490662ca64ef323e478bb2d4fe698a123e47aec7f1429d7589b17d3f4bc7f16a315428f81834d8a6c93a4ac8b26cfe12f1f5dbcc8f8c12865223e2a2453a25eb33f87747c8f5dbac809365989d2e62665c0d3f171061372b1724eace0621c439aca7a6c4da3e8318a4ea168f8a7d2cfeb379893a75296585c99d4d3cc33a8f291b27293a5da1dc650c3f8bba1a3e59bcc93976334bb56942e314650b2c5656998ac218b19406a618b31465722e56665c0d1e16650a1c0cf7749d66634a44a616cb1725096a2747f59946f31729589d2e566658b347c0d2f0f)))))
(br 52
(br 92
(br 80
(k 7 13 0x14921f3535d2c18d179acbc4ea2a2aabaa48da4542e8d6552d66b3d09a4ea7b1326a4384ea1d3b45e5e1c64ecd46d899242745545692454da1747d1ace324c9d9a9e44d49aa1c79a58525765ab149aa765e27626575491b67b3906d9e93a42c932756a0eb8bcf47798e9d7a87d2d44d4a47986d4cc7d2d6729d1af3d9a84e8db7d4d62b21)
(br 86
(k 7 10 0x6d2ec4bdc63cd03539de9b10643c639b4713fa7c38a4c9090e8988a9eaa72527f3c8c73acd342a3c318b215863164ae47c8f18c59a492144c7921cda0f6851fc9aa923685947dde870daa4a3d8e1ac590acb3a33494cc6d8192740c8aa3c931fd3e9d)
(k 8 13 0x1c6430aa7a9fc25c67799ae41a9c3391e9f13d135ea20c9b12e6ca7e6a5d12e498f34d84b9753e650fe49ad40ba33ad49736433aed3e4a46506ba5a5e90c54c5539f40ff3d45497976ef091cf5159da5225e2ec7242439b54e17687c0cf314f1fd2f63a42e30bb9486b4c48f8abbd368514e267395f90343cbb206879766711e1fd033acce5d98c4986b3f8a498a5b1ad0e292f547965de10a478970f08523e429aa92bb0e25250a479648a8590ad49719d645606676387f31c8f0e363842964f30b63799dde8710e2ba928b86763c845d8c53392e19d8f1308523cb28790f33afd160ceef08262a2a125397aa1c77a2f2111e6392f130ef798967936828a1c3bd0e35a26c110e8988b5f99c7991381a3c485c60fa47cd57e1fc55314f5359c53e9d)))
(br 80
(br 148
(k 7 12 0x10e9ea42ad1f463b3490a7a38d0b669541f64213aef27d5a2747d53bd463a4227e6a86ad4358ef29d0e6692b5855d5f5359084195ec727c3e93aef97c5484a72a5917668ef97a7ac52d258642868bb406ba9e8639333153aa72969e8ef90aec758c7719deafa68cb35c2ee3ee33befa2746691f90a7abb10f719deaf2166bad66a95)
(br 132
(k 6 9 0x2433d1b4ad27430a7a4e853cf49d7a9544ea42b513d2c917a4b144e8639af3d1c677a769a4ed1717661314ba95)
(br 156
(k 7 11 0x2ecc513e3ae2e7792d2b4afa9a3c9788b8fa1e5688b25489bbc9ea2b212028acd55e53b8c5a8ad2d4f53366a4f52a10e5d595358ab1c9a9e612753df6064597d594a7d34de9eb357788fa2aef34d0363a741412ea9ac52755e13b353154f0d)
(br 164
(k 8 13 0x9d534435825d8724be025d0f21b47d0959a0933b21c0945524ac34b13b63c853d2ec54a597145e5e5e59a19a3c9b44d2b67a334b093b3d8a84ecbd3d2364ea1a912f28a8f340e7acd2acd431d1b5d9263bd3a86ad4bca0238d3a25cc71033ae2e79aec9eabcb52e898ace66c044ae0671ace90a742d61f3da68e315e45d765abcc5394f479970318ed79aa54698ef4e877d2c8bcbd3d5d96a1c681a548fb352f4f55ec5)
(k 8 16 0x6b1d6b098e45479a5636a710e8ba4c2be6a1f4ad909e6242f51549531b8c4d54d4aa742ea9a5548fde56523e1cdbd434c222d3a559a88bcd490b422a8fa568da6126b654049a8c790a75ea1264ec7c86c2d6a2ecb54b4718c64d45d7991f8b9a923e89d54c37909aa631f7991f42d764b5355ae1e9d13a40d765355f014a92f5941757d9792b310ef97d04aeac22e95dbec84a19798f92f98cd62a2751b13aef4fd031419d8c66d2822769a5928296927a6c358b69)))))
(br 72
(br 78
(k 8 12 0x47c819764fc3c2c875a068726d2a4583ac99c0e4f4d10365a1c22e071722ef34fafc1c52a08e2c8eb43e3e8722a40d2a8f568f35f86f12a8f5dbbc27d0d2ca9abbe723cc8fbbe4e12fb3a7654e1f3d26a8b9232fe5e87c0447cce06255355d903242ef8aabc778a4a4286d54aa17e9f36490ce66a0de8f1de818cb9d8c68bdf41e59640d1f4d17e378cb3986d3ccd52a21a4349f819df651dec520640f62a0cd4ca26b491e471ce62aa7)
(k 8 14 0x12a4bad44057e6bab45d93627a33bbc87c0d5e2554e29c5799582117255d64051981a9d9a26a9545c40531a4c0c53976ef2062ed1577d848fa2a80d4d5a8f0bf4a8fe49887a6d76126bf43d5a22c8cc0d5e0da454c531c0c6698a9553c6c526fa47d0fa695a538bf2eccd4f89f45887a3c4b5490cc5699e4e4292eaf27dca9082d5f44397f650851c48f19d5ec51498ab05dee320639916339356686526a4ab3421da666b154e25e565498fb8cf33bc4aa5f033055e0b54d18b1f18a2fe930b24d6b0d))
(br 96
(k 7 12 0x394f4aaa6b7d09343a424f5213366b2921e939de8da5218e77b8c654d9291ac639fd3e26335194f51319a8ca7ad9c3ad0380a163fb9533479e43f9263ead4328fa22b0312b81a7d4e5d91549ceb063a4bbc3beb29ea7d03568e340c33976ef0ef5690d27cef53a1e5e23c8b14ec711e65a7c4f976ef358b56a4590bb77a067982bab50e35de45aa2b49908ad2d6269d)
(k 8 13 0x10f3bc25b014f5155da7c5d92624cbb9e875a07691d681a3e0208a9a8bb698aabc879e643cf3309995867a1ec818c68f8088718c77c5e2aa710b455361fd3e3bd034a86d2144ed8e9b087a18d68fa543c8fe4550a9f24dc608a9aa5443d1f71a7c933988ba9c34d4e9b24e364255559461454196ca9a9e40e73d4046122afa5266a3be069527a80a2ab29b51ead10d5f9361b54e1769f12343dc60f28f4345dc6e0612d47a36d179a9c9a91e4d4e211e8fa1c6323f4d6887749d2b4358a43d2b4fd1724e9fa2e87a82cd79abd2a38c9ac2c9390e8bc0c47d0f9ca4e4b9a60de87a549f79abc4ad0d4d5c64d51727de631c591b50d2829eafa2290f49d1731e9a950d647a1a17e95196633581a9d3ad9)))))
(br 46
(br 92
(br 62
(k 7 11 0x214651469089248cd4b5056908498c579a48b59a93315c47d0baad250a4d02d6aa5566a9f8fa1e5d4571774977d4452533519425445d863495a8310e4ca1deb8a1cf323f179ad9442b644c53911462214492c917146ef9085113ebb05177a8e92c5)
(br 80
(k 7 10 0x935241296a1c8718a7b891790d567a552ca5a89da27511174fcf4ab3508bc85354993d4854e0945da1653cf4da25e4fa2f3d594e2f50c731a1635cf31ec87538c771a1431a063bd173b8552426746cd328cda07a2ac850d1b4e2c5)
(k 8 14 0xeb28c9713e3190f0b0839e8ca20c214e5ea545650b23390631d3f3d9aa9c7a88745e8e2a33952c6b9cd191d6978f87340c9d90e978585ac5e669313e4d98228e87a7d2ee308f25c9306a2aa7ca39ab6434cbb4383bcdef30d73bcc72c8f263059108ef20a1d461de870c73be7643887b1cef8ba9c8fa165a9d645db2b34985f15421d66369044fd1b4b566214b90f3cc931ec26924794da145193e9e899a7c40d7685d244fc856a13651bbc6c9d6b34285398c9f03338e7a4cceb40cef4296440cefb296a18c45d3e318c49b4932979134d90c622ebccf53e5513d4f8b327ef26513e8f97649ad66a91)))
(br 72
(k 8 15 0x598254732725c2c8f2a4c555e2cc90c9d2f0c643bbd4ee3146232b34b88798c931bc318da6c9e4248f3492ca4ac65095389540ca4c555f1b0ca40d2a154659a8491369225e518cb651b2958cc3425e025d92642c24a323cc0484aed1e2ec791270946636b523647a1a255c612b38e029ea551521a71a14b238d493c88093d53a3c554591252a3bc9f2cd211249e9650a8ab8c40449166aa9ac36721cc8f46e12a1072309b227c8b2a67312f1b13e45a068f8a89f134d90b21f45196449a4c54ca46d6a4e48fd2519364126929c9b3652d50acd)
(br 80
(k 8 13 0x4bc62a2a9522a850b44292a2562a410c53690342b34808a78d8852561a7d0af12aa78d8579dc9b47a1a10a874bdc731115209152159a256625907aa631b5382cd35174984f9de8315ef30835398dc6090bd5318d91ea726a5a8e68d91e93b487190a38e2a551264548571b348d9f4479c731a49e4669ea988490b4cd1ae77bd531263534788a904164794994ef53358e19d2d25e491643d58e4bacc1f4aa52521429351e8f54c4b20e487a5e98b14923cabc87a4ea7718554d49513e8b95e53b146a6aa9a91729cb4a82af628e42099a989661b391ae6292624ca72a29e954b52558e2551718ebb24c4aa9e3642ca724c77cec6bc5c85a1d1e1ea5531429a1460d1ba6a7643a55c709)
(k 8 14 0x12679071a1a9f29ca314e51985b285090bd58e22a9eabca771821c635393f011665a94e25ca73198471c544f946a88e38a8f51967a59a484ba07511263cd4e611c73d0722cc0632555313a232cf4618489f28c611c4a49245195e1854f1913e51892388bca9ca330939071b0d567b096889729a3191b79abc799c663a9ca3097988fa21c63538f318d5e4f92411e6321e06719e621a47cc47d598f351984a68e34358a3cd0bb6857c6c81c366221a71b04fa849644f93b18c37bcd5e3cd462bc9f689c5b295))))
(br 80
(k 8 15 0x3154d0b44294d4aa447d095be895a6cc44a97d534410b6da989641c68093a951c64ea1438caa4e90b15beaca09580a2a4edf4276aa9899a7ad3436d949238c9d19a4293ab2c548093a38e2aa6a544ebd4b3390af1bc6b91e7b27d768084f642f51df1509fbe8cd3d69a9571951628be939654cd3d4aa951c415e5d93b21436fab2a14b29f472080a572a5529ab29f45352b310da4abd4428da5798ecd248cd3d47ace41699a535eb512cca486877d250d6289d8a8aa434e21bc9f27a629541ecd61ed471509f89bd4da454fab91264853a5a836d54f52a821d3ba48b2ef0da9f62929314e31de9d428e31d643dc624dde6bd352b09)
(br 92
(br 62
(k 6 12 0x43c5943bbcbf166930c577847926198be45bbcee2fc3dc3e4e43d0e24c87a1daea32063bc3fc7cee5364e3bd0e6b89390e819aea3298b510ec54551e314e29f)
(k 8 15 0x3d43f9514e5ea5918a2ac34b29333143393e41d948a4b54d23e2b90699ce4f50a359673156886731c21cce51a7c33afc8ace6921fc8714c438fea313e3791743d26672c9946391e272c7318a3378454f59c86723cb2ef439154f48b90647cbc4f0fea3107131ea874f9b423eef292bfb291f8a9552d427ea29cbd4e227d0b38c4ea3e859c7550d64395122ce3b2c548990ef536ab413e6d16f278e69ca75ea0c481d2435c2c40d3e33a4ca48627f5a8b51466d03f98dde1fd3e9d8a9e42fcae40e6647eba42d1f0b48fa7b655369213e4993426d449d8686d40d0f146478ce19cda9f13e499491234b68f5159d0f51bbd8a4f435c9f36a1b551dec52a88fbbc268339cd039ea7c0969f338ef51b14ae8bfa4ad4ca2fab2d748b8ef45ecb490a3438ef479ae14c674f9b62a91))
(br 72
(br 166
(k 7 13 0xa48f284ad49fa4ea31e68590b93821d274ebacd32e68cbcc5db8e3e17ef31cc799d68f4362e9f12779899c9d17818f334d038d8631ed1e2742cc954ec9dc6af10346ce3578799969d1cae34f8f338cd32025bd6198a330347c3c4a88ca8c51a7d8a2ed6ad7)
(br 178
(k 7 11 0xad28c35ee279a2e9f11fa491780880ad48cb16a642519b0a3c6ba1e40d5f1b0af7292f43d1f598cd4f8a4a72ad77b8c56509464b245e9242541117aca831910eb8d25ca10e8bd256a2325c46d9ca125922e8c89245e134932824d24794e62a9d09f27449a48c1276330d)
(k 8 14 0x71c644eb6471877d853b092ae216ad439e68b87b1ca4c519819198ba3e1e216873cc40d0f2f49cab8e313aeb43a4f1f13a1a6874788771c3c1e6bf2cc954e94f465133cceb47a1b174f84e63e87a4ef322e1e55b4ce4f030d9799a681c6c69a0643cd331887c0cf68f2ae3b9211bc6393a1e27e5ee35785689a554954eb8c4e55745c4fa73274ec7c8493b16449a4b144e8b53ca7315778ad15b1b119518954e56a60c342ed364f94656a3daf7d21a8c8afa48ef849391e5095a8ad274d90b298c25ca0ef2c893490ef4ece4d98a824a63494e5092a24e89da4a126cb94569494e5095ad5498a325d6923be12c52726cc56fa1464e95ed94643953a5ac272a2d)))
(br 108
(k 6 10 0x3e9642fd3e29ae31a7133cd5e51b944f913579460da869c58a6049cd650932d944f9461f4f357871628ab5513e4d94618eb328d3a85)
(br 96
(k 7 13 0x23dc624224e92f507f4798e1345594d656a79212948a8b8ca89e4165eb49202a8c64466b21e48266ca6fa05524ca51913e6bb3224841336527909f8089f28e2a594248a33471d654927a31e03190bb248522099b290c294c269a9508aca48a40457b0b29a68479e48795f295a9f4595ea3e8f50f5779f4ac8fa7a92692254f58c9159485abbc77a7e129d)
(k 8 15 0x214a6a7b812629ea9a314847aa2a15e85ac9e45f95542a2a2677d595ea2caa69f5313d493490f231c5a4cc4160559be8491e69a50d9d524650f224a16ca2141c95481ab77b4b6aa595ea55d1731d7b51e2b3907d4c6da1696d566fa1f54950559139208fa65b296d5f410e799e6b36542c64ca949be9494c69a534a4841a6996ca3bdea38c4f8e6ef429472ed0b216f5146551c685aac241953a3884ea1465126388da10b65555154ece4b2596323bc8f0aa98a7cac8ab55082988611356571a14b2c54f2ad1554e9c68c88c8afa49244ec2457946792293122aacb024051566a63391ea98d2430a0319be8a492431d46579e41c69f4ec269a95))))))))))))
(br 82
(br 92
(k 8 14 0xb525ca98f6a3135b2aa646a744993a51964631374fca7c5cc70327a94a16498675d89aa273721d174e93345d2e2673751a7c24c4ca254611255236855d95f1bc3390aa7094a729a9061a9913f8193186ccc87c5d3a772b29da6254c479a48d1ecc627446a9cb214e8b98e062632b47c2354e43c5d0f45842e529ea9cbb11e43a2502d313d5a88748440d395a8974e6be206322069cad66f3d538439d68b09f75a5c4f8f6a34989ca2c53a144f9279489f99a8d12d710e959279a9465750f47d176985648781a728b1268516b4594e2329bcf66697095ce48545a8dae28d1340c99cd5175d8831f48b2969ea9c2ecf64fc5d66d91761164e9766b9e89d438bb8982ee9eef43c49d164c89f99b5d46c5)
(br 76
(k 7 14 0x2bc8f11e86917041916a61acd2858f70d3b871d4c48937519374ec2c579ed6644c98a266925271d4c7b7783d8e385a8d2abf08b4ed31698a74e8a99273dbbc436a63db5d46c52d29b92646cb55191e4b846e3e21e7e9b88f81a2e770e33ca557e1166912b719b3531ed5ecd)
(br 80
(k 7 13 0x112499ed164a48940917242a7102975d8815995a38c4a67aa713e45a255ecb05aa669f8f84a5769f25e2e25c8f87845a668baec958f67f57b346b9d67a84fa16a79d95e5689dc853d5db4c0816b97657d3d1635caf9986b8bba7a4f4911f398b94b4f54ec5)
(br 72
(k 8 14 0x9d38c4a93f1f13f0b13e56b34cb1debb0d781a5677b141ae9f0fe955f89f5d86ba4e9f628ad09f3a89f8089f4eafc8fa1e93aec4a9274fb14a647d3f40ce52169543cd730ccc6990d2b49f668359129f42c50dae77d3c47d3e8795f33629768b15e40434e6f1f2757e23c932bcbf628815d8ad334bb11ebf11e4eacc40b14f632c7b4acbb17e5d9bc5997e1d4922fcbe19cd366a1e531ae6995e5da2d3e13abf17e56aec80acd1b1727a9095a2557e4d51740d215d8398de952fd8a2ec43b147a93747e62bf4f871ab47589f98afcb309f3bd7e5269690aed1a17662d245d98b5922616a727a4e93317f1f275011df3d2c24ea7a80d64f22ec859e4328819e8c269a48b31219b91e4ea7e7221a691027b17e9f8c82ab94ef22d12b5)
(k 8 15 0x14f4cd9653c7c59977170cb5987f62b5c13eaf6585793b170c70327c955fa244b8e604acddaf3345d9a24e874f445c4ca98591e65247a542571f4588f8bb355e19b3d44c8908b1fc6b9e99a898c3712daa8a5a1aea3a68a79e845c5f0a4a4e3b8964578e61ccb2309129513345d3e53a058a44d27184811ae47d1627e2ecd1169b91e4e902cb599272cc53a9eef2673526a25459184932913d52d4e45d3557c6c26e93d3d5d7791349e2e7322e9394e44dde4ba0576d9)))))
(br 76
(br 95
(br 74
(k 6 11 0x6729c9f0989eb1b6b89bcc4f54d8faa30937a8d2b5115a991aa096a56abc4f95a2576f2149f12652314938d91b42d1f23657946938691e4ddc6cd)
(br 104
(k 6 9 0x46c8f2964b94b9ca7489a6214f3723c9ca75eb351728993925dea3d5132e5319a9944e966539d43366e8691b42c932257244c5cd5446bd53a85)
(k 8 14 0x12eb92bc56572a715e4c54e11485aa71f4fc66a273751c342d931564eb359314348929cad418b94983ad3b3f43c66cdd461315ccfd0f45c28d314d94f4c5733731c0c5191b499363d88da4c9b1ec86aa63da8d721298aae6b259d3f50d4109d91ce5374d44eca5ea28c9d31626282a731446a742362ab998bbc4a5264e9c64f5234e45794645d2f2913b357a89d25ca321e8d946435354ea445693aaf10e9ba6e624a53742c936b885a5c4988d8fc6e2621694cfc948974ec7dd6b31ea66a6221699cfc1ae1a9493b1f75885a449fbacb9334ab9ae77a6f318184a4b9b3cfc464ef1f35c359de42e63375190b4352911f859ace30eb2ca1a44e6a9d2252e0f6b90f6cd06b1ed0b2fa9e42d0e13a879acc498a6e1e9f)))
(br 87
(k 7 14 0x6cd7c9704494eef14eb39e83da9c4aa26ce89c6c95a464547325e3e25e1e28c8b46caccec91a6e4ee3146404894aa270d2de49d3124e98a8c95b38525ca5aa2a8713ea313e95ac92d48d0f25e7b29112ac92738ca3a368924d46224939ea2628c8994689226936bae443946224932b281a2e872a63da8d72d3135255b225d2628c95a549f10a4ac350f25727719a6cd)
(br 107
(k 8 15 0x26a4ac6c4acdc8693f01236868959bc7c9313127e6a4dd2b291463d50e13f374a67a2623eca499a064ae4f374aa9c368fa4f5133a93713f294aa8425c933d66a293654d4ea4aab412f3d44e36868a359d5909f3d18485a3f2725e6e4d49594acc268c23a9a60cd4f9ac9ea26669d61612b4f92f1f1294353e4bc2cfe28c9744ad44dd0d4a4d25250d2052227a43a2c1fc7335a7c94a36954d8694c49319a989029b5084ac6c4f8734aa93374a494ada48a630d10327d9aacad54626e8da533d2364adb29512aa353b145988b256b51953e24e7321699a2c3d88b9585f819531ee1a26e6b4c53ea36288bb4c870ae3da8d4e1ac8744c214773190e22d53198ae214f64fa8d1222ca34d442d22651652b8d247cf685a1526b9)
(k 8 13 0x4f49ead53b4c43d559538a74c55911a5d9e8a74ed310a726eca81d650e1ed46b918a5a8a721ca35c99b0f0b92467a10b5392eb92454627d9b1f022d0e4d94e4bd657225d9b1726a9ba262366221c21c8b5328ea7947ae9ec21cf7412364e44d2743d2e2a24ed4c7b1de9727d724ec4dcc50f0ef4ad4628d0e4ac9c51ae54ee3127365364a537116e34386b42c48c7d3e236f513746e4e9122eeb53838d1b48c9c4e89aa7b6542e36f544d2e10e53c7c3d52f171533d50e4dc3da227c2d61e8ba5c8586ba590e9ea9c29e3e2761e8bb4572146505168711f28e4e818872449b87a7c8f14624662146b91469193a9d8ab3))))
(br 79
(br 70
(k 8 15 0xc4899544a88989a84a48919aa422052909139903372ea456c68f8b8d1204a134e1ecd2324091248a745d9424a438e52a166abc22e9d48857ca54268acc349394653a12e51cdc8f4a912131a4cdce32329d48afc949121e4a4aca8aca59a252e51d51515e5fe04456529bb34d226e40a1b4936472c6522455532750d4dd412169eb444a5428b1cb3398b04304bf349ea2853738c812ccc12fe62ad1ae484bfcc8b335cbfab8b32bc4eafe561b25326cbf4894e35c9e93d484739915e5997e4cdaf5709321d3d44dae5fcac4ea9c8a52c8bcf5132bce31379ea26d71d64f66289afcaa35c9097f5717f2b13aa71ae17f4faba562754e55aa8bf09ea269329c896b8eb44d7f6532812717298d2cd10f25ca6274d28cafdea21ccd17659b046093129afc359264788bdcd559e90e5fb5e2ab9)
(br 64
(br 107
(k 7 12 0x4cd279ba524f58aa722e4a87d48942b30aa7a949348298d23cd248fc65221e5191a662ca6021a47927b2950ad4859339b9491b5339492922542ad13d5389595f2991f3322727262a885d9ec0c4f513afa324f66e73629c56545bc98d872b5f2568fa637d8a82a8d62e9469315f4de7aa71379eb644ba266a2d4d925c8aa8eaab9)
(k 8 15 0x4cd0b26329314ad2ec4e93780a2a4d652b307a92266ad4ad6985cd7453c9c5cccc9da529ba670d3944a4d966a2625ca74de7b35133669a7215d89390ebb13793a9c43ab5961291e47f6698ab514228e9e5a9f44dc9726f27ba95749ebe4f692d11d64de4ea759c7c3154e56853906b52b456b35a64a44da4e7f0c194a2aeb173030f23fa3e975989b9298f9dc3990f3d26a60916b1d3c9b27aa793d8fbac22c9d80c9c9aa3e4667b1313545582334ce5089b44d16b95dc5c669c613626d8aa70954d99aad6586b1369514b93a628728c4cd176093769b357616a5f3d42e8d616c973c946b91467d0a7858d65da1c4656a53a2e9122e68a6d670f1a6484a30d64a9469126c9ec4d76455293643e92243b1566ef))
(br 52
(br 92
(k 7 13 0x11f23e9e975210bb1326a6b11621cce7d0d643a749aa423590e89a2413b0f53b8c43d2640c60c3d4e718e219cfa448b5194f521f354eafc11e9090e89a2cfa14e49994b2c54f22269327aa75088b44b5c466262b59a226892e832a4c9d3c8e32ed0eaf)
(k 8 15 0x53848d9b2957a5432d5e9d10e66ab45d9135f90d5388b8debf668af0b637aec1bca7989d689afd3a17e69977372748f84b57f59526170d5aa44244a71965dabcbf4e95a8922e19b3739866c5d1e719219494e3348fb8d0d19a90a7b2957937434485a65dca56a26acd56a8419ce54b42d9cc968cd33a3ce35d93723d422ec5d97e53cdd0d5a8cb56b445f85dda549508bf568c55a85a95b6914e7922453866d25695096a26d5b991425a9245094e568cd6997e5d9cc4854e29d6a56912659b8a727a3a8af335319aa2aa1292524ea50ad48a8ca899483cad453a9291055314ae32a261a484485766b1eabf44d3ac1))
(br 46
(k 8 15 0x1ea4a4aa792329ba1a1443297f3194a542921fe728ccdc8f5a83e9252ad1038abd2ad90559486892457868d13d52a1547d62a2429c379168b8f526b315395c4c54e659b9494661a22ebb22eb30591e4fa14c7d8b86b37afd9a19a9c8553bcf28ccdc53939248f28ca3d6a9126e47a1a71877a4457cc4b21665aa4c9ba1aa738cf223c5d94e59cdc6295ee318a57c3672314af4489516b2152c6bcf43685342b34f511653cc4659ae7d94a845995e6b9b2719032ccd710f40d7e6bad4d953814483188b22be92c50359de311469268a42b503ca4ca7b298a6505340cd7499c653cd4fa4cd1729c6b9f542217494842699499a2e53bd41348bcf5762d5174cd2635c98afd4e6ccd52208b9b5494369ec529ef51556095e17f1729caa7acd45192e5799512b9)
(br 40
(br 92
(k 8 12 0x4cd1718b550ca6c4daaec54f51264e895c353909b49488ca38ad42d4f22d5554553a314aec54fa1f465524d143512450fa19caf40e2e998a4a4471292689f56a334d12fdea165491b55d8a85fa74379169108b299f48932d9427ea49f466c5c66ccd8a1ae7d21a911c56a7a8c513413c73629f42ca748932d3445d375d966579c6225ae45cb32bce30671deae9ba2ebf1164cd266c912d7d9877acce32bca796a99b5e7638cbf35d0f35)
(k 8 15 0x1371153aca4154eab50ca2d4cd94a1a95087465ea9d0f54e95a334f54c43991e869274e9c7593c9014f5331ea9d09892576959c84dcdc56a3ce3a4893a269d2b43ea5632d107d6293743486ef56a4344921a45492b513124a76721c621abb2ce72cd1c686927a4b14436ca9ca74b2434868d347ad4869c6cd06f45d7e69a74f21cd0d0de44c75534fac50f54cca63e8bf379169d8ca44488fa988b226ecd44cb326e7aad471abe72151b2a9a85154a8bd53115e6b9967d94a849b8e67191e2b50a1cce323d224eb6444d423d4914e8809b29d579135f95a89))
(k 8 14 0xe629a6653ca4b52749b85310f374a88744c951eb214653a5910b5692a15c73254b59b91515e35d592aad495949e4194629ca908ab2960a2415b3111756b3456954f20953ec64e221c5dc4c5d966f521466ab4b244b441f4871e4a3579ae4d89526aa8ab45695e7966b6423c7338cda15c8f1cc45b8e92464898688c8927d29d2a21b171a645a1e22e2ebb0fa378499c8f2bf6691729ca0a32206a73c9126514ea99cd8219b371ae8f4344790d24ce49b8e547a1b190e54d5219ba1a14e85a2ad7479e56a4c44919636a1a0de95434723950d24c6440d195f9a6793653a9106595e6e8691e7187a9e4b238c7916672434e34486bcf4f514f311f652a1))))))
(br 107
(k 7 14 0xc526a4a99a62c342550d12a73146816088d146956c873205432907d22d4625c6f47cc55397e2548127ecb334bf5689715b8ba9ea0cfd673723c4591514685408ba116651f42bd16599142f8ae5db283ca4289aaa8ca2c22e7a90a9cad242a13488129d4f207173d8a70de8fa2e1645c45a9cb32765097442a76a89e457a0622c6f59a2ecd2fc45c4d1ab9)
(br 135
(k 6 10 0xacabccd12a4b9175399a29d3646d5ec110325d9a4da841de8b966bf7a8bf25ca79899a38c51a755e910d229cf6468408ee7d29e0610234ddc7b2c67aa362e29caf28d162bca723c5391f0b23566b9)
(br 119
(k 8 14 0x14c8f1a26c914689177d10a47d3416a791f4895c9225097438d4e59976810b53154e27ac55789544d765f85cabc4aaec4295abfc49a4489469e8a8ae4a315e7acf69e0fa2b8ba34ae6b217e628bab9344579766915e599765789d9456898a26c5489a2226bb2ccc550d047a95e489665f8916287d22c50c5cd12265f9a46894e17ca18b97459a05727b14e5793b34642899211426cc4c9528d76598b92457e8d)
(k 8 14 0xb9137568753948b2056acb1138faec3d42e6ca5d2b88dd7d3fa085cc4d1ab329e56982599722cdea2cd1e4f43491a85c8434a16c113d95a2eb28d285ad4c5262cb2364bace3ea711a629161442bd94691ec89a8e3392e8d6088b448b317662a2d221ec4aa265f18a752262e5b262a2c11ab322d726cb362eaf112488c1245ea898c12459a40c4e9dd72236b311a9519ad1226891317291b59a4468ae63e2af3144c9d43498ca48996651b44890ee46d669108597da23bae67e1a4599e44e9463b92a25d671309d6892af513a4fd8248cc4464be29e9898e0622ef5206653bae66ebf))))))))))))

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro c hr hb h110 h127 h112 h125 hneg h
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x100000050004000000001000000000000000000, 0x100a1119140151510000000000000000000) := bundle0.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, true), (90, false), (82, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x10040204010000000000000000000000000, 0x214b1118400000000000000000000000000) := bundle0.2.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, true), (132, false), (137, false), (117, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x10040004000000000000000000000000000, 0x4b1118410000000000000000000000000) := (br 88 bundle0.2.2.1 (br 103 bundle0.2.2.2 bundle1))
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, true), (100, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H1.result
