import OMAReductions.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1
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
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3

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
    ClosedState 0 238 (0x100000050004000000401000000000000000000, 0x100a1119162151110000000000000000000) ∧
    ClosedState 0 238 (0x2040004010000000000000000000000000, 0x100104b1118400000000000000000000000000) :=
  ⟨(k 8 16 0x40c538f730a1439c61998710e229a0c96a56124588d974ad5392b0a757cbc96926106a742bdc30a7a4ec3da65ecf753c238627ba72ab03a51933494e29d1eea7a734507620c7749935ac90b5ad5196c35ae0a6087a7a82f735cde45a0c84916952a22151f3087985a594e8872748fc2e7aa76aaec2725dbcd052163ba1d3a34cbb3090b9e8bb3a90b176859d485cf4859ee10e55a0ae34f473bdc96a070bb783ba1d05359056998682274f72fac692323d3724745a8a7a5253b0525a2ecc29e93a871663dd2aab848519a6530668195e47d0b5183bc71519dc9f379d442d661a4713b93e0795191e772169f37a129d0969c566093798f73aa0aa308f328e29d25cee6192887a3e9d42d3710e7988d396a246cea30857a07459e974185514f48fa75e65582ca753d43b541d5b620de65599c9eab54ebf),
    (br 164
(br 160
(br 97
(k 8 13 0x4f452976db27b211969f206608db40d76a713d4069e9593e4ad1b1476153c9c4851e237214b8a725c8be0d7121ab0d7c996d8a71469765c1c2430775996b712f13e45c84db4e8acc95355bd6143497c6d82d7107558db12f2f16d83c8497cf62e49d2b1fc93a3c93a576f24e7a8e5b6cbc7aa573fc184fade9fd8d815b6e249451c9c4b9cab3cbcaa9ca8aa7b212426dcaebe4bca31af3d1af219db1c22dae49d962352781893c0cf35191b206ab6c9612c28f24eab46dd6bf)
(br 157
(k 8 12 0xcf39c2ae422ad46cb06b48497ab6a3678a320721738939cf2119e73a8d9628d3d2072f63a6c4ce2a5d45598f6592863d9d8b18eb39ebd48d8c146cc797859b0446d22c0ab2a931e7a4f57d45495a7b753164218eab22a42aa5eed72a6b0883ade9e13e63aa4ad11654adc54aadae2429794725404a9a373d5992fa188ba373d147159bbac99a3633cc797880c6d2b19e639cf25518b4a742a4ab4e98b752debaa5e939cf7d18b0d18f2b909534dc28d2167aac35d5259c6c55ab697b1e7aa5)
(br 122
(k 8 14 0x4bc3ddb2beaab352dabc8b194b7514b6d6ccb42acb7759534dcab5d88d6387b97f3352d5d60cf45f8b098f3f58c8b518609eed92d37d55458f32d8ad3659a8bf0a3c5aad53182c71836118e40ac259c836d2f252dd65a1836735c5991a5289160d845ba5e5197e59cd72cca5306c29baacb194659b1e7b272a62fd5654cab998aa9af271829fe2d4f9bc545197e36c489a260a3c60a06a61822fd228f15a60a06c24bcbf5c497a86cf2cb5f63969146c5ac691196c155c9449d33a989fe0d1757d8e3dd572b)
(br 117
(k 8 13 0xa5156afb942ef06af9595b557552a628d53938bf99c552d0ab93ab2a7cd42b5ae5597e58d4f2acf32c65869e36f17a93e855c852f28ca7afd221666359c971175db16abe0ca9ac2f313e979462ed7eabac89918e5d8db59c5c979465faad4b250ab57d7e519a929637013022fd225292f2fc5fe2d5624cac94ab3638d741c8b9569f2fc5d62e8dd3d5fa9975594a5052c5d669f147559e6bf57ec33d1465593daf8b32fcab57e36244ab8a92f18a97abea7cf62f37)
(br 107
(k 8 17 0x5fc6d2d3dc970ab3de6681a74c73042cdb67b8c15fa4217e9d3dcc1d49f45d4c5959752a75583a7b812369688aaa5ee4e98236442aa49de8907c0a4427b1b4dcab54890acd8e20c6dccd034ea94909ee49a069985d2347bd9535549256098e5946da42484c15fc94afcac5f87bcd495b15525558e49583a93e8ab22a6293d42aa4c14894b4cc4ceab072ea9acf462caf022acd923686956a931a9e91760eeab2a6ac752d8ca9a968198e52cc7bfa862faa9294b712e63aae0e274c7868c7366029b9534dcf72029bccd0331c4e95683a029b9014de662fe06639ee1fdf8c7c58a1956c1abf2521ac5c56ae137939634b666a9304f731e7b591ee48463cf490a9495b16eab292158d753deab6d152152565832546d2b6d91b978c1306af99ea9909032c286d2c40cf3549671b5f88aaa4a727a95acdef4f)
(k 8 13 0x4dca123c5fd54c527a5d8a31cebf478532eeaa629374053d59d642fd5619e62a8cdb2fe6e28455d560e316578112b41e426d921304bb4dc5dc1d2b5f9f44e98a72901aa93db2db433c55b2e4239ccb518e732d7e28cdb18abf1466d97f359b8bf17e8daac59ca131596304ab5997f611525fcde7a2cd2d4853d28cdb2fe56156cb36c2fca355b3e0e91146166bf28e0657c9945db62fd5f17f1717e997391717eab6589ea0e9bb6c2c91e5998aa323647a6e18aa92cd56bf4859ea5))))))
(br 154
(br 104
(k 7 18 0xc71e6a32ca0a3c6cc7bca7b173cd1a45d01594faa916e55a2445946991465493d5da4428d122ca7d5493232cdb4d8b2a7a8aaa4bb28c9d48c9c59762b4aa23d5221ac65a8d373b0f74796f47d2f638b347d3e2642ad227524e7d2757eeb18e2ecab274c7b793b1cd7b32e3632cdb0f26d97f734b569b0863bd4912a381beb0c9d897b1c51a7c3eafdd628cbb798bb2759eb9)
(br 168
(k 7 11 0x1ee9ed8cf525f453ac8f94535d4e23f4523eeb4cde495ccc16f7758ecac296f52dae5cd552e37758dd72523e8396f5f4ea3ad454cb0658d45798a3122bf55a76c305fdbcb9928b91ae59cdc2fd666bdf6562fd7d8f9452e62b4f)
(br 128
(k 8 13 0x15722c5fb0563206cc94b58d61c194ed72c629dae1e4b1afe4e9da6c35d27ba91635d274ed3a52ec6a513d659b64bcdb306bf6b85fb5ccb36d361675fd1454b5d3b529d7332568796725ea5a28db2fdae75dac58e2e2fca3938b1c5c5f947274d8c760545565ae0bf28d3253c9cbaac7172c71f5289947dd7790eb5189933d7e36cbf8ba5e8fa574f28a36eae27655a8cbf9396158d5717f2b1823c97f27b984eb2c9f53c5153a50dc4a2a653b8795b36cbf1eaa294aa3968b39b7810a793d66aa53c87cbd2d49e96c3)
(br 176
(k 7 14 0x2444dede87a9e5bd4fc1861caee267b6c9590f92a8c40d2dc194e9598233cab15445e4e619d4a548afc24f3353dae75bdc4350753e4e24e8ddd57b1275f9b77343e4a29f275165765137609274dd4635c50e2e99a9ef57b94526cf530c7ab042adea61a457ed91aec79274f99e1ae59c9d7e2e3332eaabc5cb8976c387a6e2e44796e7b902509831710260942c35aed33d)
(br 96
(k 8 16 0x7ba044ed36619d69d171bbac69d94f4ed862753d75a44568654c8ab54cad2457d3a8c72fbc12fb91449991336926e4dd03b12961ee65b4e4440dc6ca6657d122651866d2faccab4408813a95bb15c5b25e44cda454e965ecc72aed3915c67af51563caea5d5124ecf3244ab26eb49b48d2b6ca35ceb30d3a8a90d47c8921a8f85fa3697bd52b9992b47d86a7d949d457224ad1f5e495a3f6534ad9456e3452a62aee6a589d9697945e6e20ea2aa74b4b4b5a9e8bcdf624eca2922bd95773107b7aa74bc887aa5aa5dbd45b8d64a7a664893b4d91f75893a8cdb6194b266a7bdca7afdb24de2a112c8ab3a50cacceb58523655aa663c1cba9ae75cdc5fc7c6b9870dbc8eb30cf51d66186d2748d489ea291ae61875195ea992feb5899225592475a246eac2de67b81)
(k 8 15 0xb58eba7986a329e7a9d6f718e26cf53ad523d5ee2ad473d1364bca3619d630c5cccd4fb28c33d5b28a8619d7813d4ab2e492ad6c79edc429f6f5ef3243f4a53eea18489a29b169499a3687dd499a3687dbc7b9ca8dd2c86a3e4ae66a798745b2875186991873b23ecf0bf92aad3a46d0f52e7a4f4bcdcd0f8a9331ef1712b5fd3c6d8ab45d7ec30b32adee3d4c35fb6446d992e75a5dd4f869af5de6e45d931d56783a3f791b68794f9bc548f8d21868f47cb33f937274b96b8bf4dc8bd2d573dc090d2b39d5557d51446e1f6522e28cbf928bf8fa569d2b23cb6483c54a5cf6e2910b930d4629ed77b9b635cab9e86d9ef275147bcec7bd3f221ee4f5b6d71466da7ac32e6e2a1))))))
(br 172
(br 144
(k 8 15 0x3ac72cec72ae452ea65593b63973150cb176bf2974314329b1657cc1aaeaed7be8b9244c3468a735c6bded4f3a8a19af7d2866be154a9d0ab276de5cea65c975b0b1423d67122abb5e4a2970a728bb49c99b5cc3aa8aadbcaad4f42554299769d14a5f6aa75c68a3a7f6f54e2b0709d31dae31572b594b57e9e35eba2769d12315122c561c3468aba4bee6429756154a52d5f629332d6eb35c1d51ac3aac045f53a5284edf70a3ac4eae42764ad721a65b0eaa2fcb7d7d4b5558b1f)
(br 150
(k 7 12 0x619e4a93642e862b0cf53ad84c194eb5a6660ca761e044f4ba21ac335cea28a4286ce958d729748b9ae31575395867513a55925549ca86a96c2225ad179ba98a729d44ea7aa5c0a444487a9992a64b3d0f248a24ba2a4895d455f32b893d44c975ad118329c65d5cb0c3dea54c3ad864a728d91126c9768ac1)
(br 158
(k 7 11 0x1610d72e52260c94a2c9ca2cbc639731f1a24893b6091545e66344c72ce6b9255998b610b34898280d164e31d8b2e260a034597dcc5c92547f16196a523448dc4c14068a2ce495666b98b27b0d7c9fb0a628c1a2a5e1a260b94c593a3f37)
(k 8 14 0x1635d4f253c9b3ad529d13a3ad52c506ba744eb14f214b6b8fa9d296c5549b36128a2ad1640d17b1897aecab4e92f30ceb728ab3cd470b33c9473b0d746d16c22eab1b1458e065da76e2911223aca931d8b2c645aeeca4cceb4ecaa91e8fc9c8198e67ae53ad135a468469237d316a9afa7517d75a4e89bc9452ac48b1630ecea192f2fc916bdf46ba34818d76d98e754e94554cab6b46b9d4619ae60c97cef8251d33b0df5b2316a1e0cab3165dceecac106b98727b0927c091f14e5994a274bb5f947273332f80861a2eae93bc094fb0c9c8bae32f1ca4e93b516c2b8c9449d3f5fa0ec0ae31f48c3414554c96e220f270ebb193ab8c9522515331ae83c9d8315))))
(br 178
(br 158
(k 8 14 0x29f7329f372fe67a9f3b28a50b2214ef524545609a2186c8a8448adaa2b0463972d1bc8baa365ce44d1a78b917f54d8454a8455ac2c10a928cbf55b46672718eafad20c16b99eb331cdb1833714a5c9cb698d818373a2ccc59e8b795761f2f054d84d118e3ab05ea18ea15299158455b448d956b3488d15cc94618a52e4c35096b4cdae515255ac55ccd662d7615c58b2b236b19ca27ea5179a5a472253c52d874517369b88a2b0c3ad6691608a5ae5a31f)
(br 134
(k 7 12 0x92d847d5b48fa2a5c56162d1436e4e49d3b348bca9e99c9e8a29f274beda9b13326745c8982b0a7625f251332048b558f7599d45494ec56ba44a7a966d97e348a7afd1f16353d7e83a3fa9488bca9f2747eda17f2717f1fa2b0c1e4a94c986b5a9e17e83c9d1f48899c9ec250a94629ca4cd91509254cee2b9)
(k 8 16 0x1d654d842a5b68118e55ac2c12a25093b60ef4508ab6085fa97613449d8ea55b0752690bf52c97e2cbb5c5821d43eaa4ba9168d146a5a04a5b06c220440a3455a2456912c1a88c7224639e446aa5a2f51d662ca24ac95aa551b08db4bd42a512767a3eafaaa8788fa8c599e53350e962ac9d978b8ac249d66215a28f24eab25649da29d5fa4473aeab3893a765e284bba59711a295aed7eb905d116639d4685714c91265171a59ee8160836aa489689371b72ba88d130468943a9348b354d1b1eeab1a2a8cdc23ea617f2733d073dd5657e363066e65093b3cc33ad466d94f7ba0440e4a95a6e9d489074dc674ab68983271336dcaeda183274cc5f9b72b08d284bb68582a8cde8a4ac20667ccd2b5f92b7bb4429ef795d447ba857315)))
(br 184
(br 158
(k 8 16 0x17e912769b1b665b0c4cd52d73ac9d9d66b9252bf17a2aac2ed862a5ae5cdd61462fd4e55976917ac6c2058254942c708b97e917a88bdcd4b57dd63d525315af530d787ae6af8a2a457646e97610c73950a3d4e53145993e63a2fb74b91b47e963d463d14e5317020c268a14a10ca915dae414b54b5cc33ae8ab683690aa97a972688a5b4345808a3394c5040d15ae23f4575aa421479688eb40ae4ba4518ac0925315222c725315722a49111b43d225d172854952f4adebad1d66b8e508160bd4509a4878d7b9a96918d860bd4a5abeeb18ad7a996d604689a58e35cf552c61aeec27528a24443c8fd2d52609ee5e58f456b98115f8a976c0a974561863976b4aa24890f54c952b1532f7a92b2449d31cc0aa248aed728d)
(k 8 15 0x304d128a72904619e4364a2de522365794c96323f456196116b80af26cd15ae20e8fa03a163551759555b499d158d5e5725d16b2c240a03a163454ba25cde4c5b65ea47c48972c0b5ceb62eb46cad6bc96155575315ae1cb1b54dd62ea72b1cb1c6d61619d450dea275515e4c5a2883dd4a7d9d724ccc716fbbbac87aae616a2f54ec5cd3c1d667df467a353a33c8da8af25f58b45978a7b5ceb152b09a2d0af2a8bd42058aa89795451a304c33ac60e8579316fb456d84cef6d73ac18f437a9736353c2453a236a262d157f2520e5164a998a7accd728ca2b6cbf95c5497891494609b67ba97332973b12e2353a6398216675315232f6b8a323f4b14f41e66bf29e2444517e8da2cbd86634c531a4e98aa131abc93a62a45730d))
(br 190
(br 134
(k 7 11 0x6056d0db8ba4450922c323645a7e30d3372a9450922b9060ccea62e4a597a8e4cd37bbadad712222d4a5c8f718f4b8b86ba44694c58d9ca9fa96ba3052124aa352d86182cb15260b5e673b18aba933c08a5a373b4fca3ccec34f)
(k 8 13 0x1452ac3951e5593b2f1ae2add653d8633ceb30f7e35cc33aeae5dd2c4e89d2aca613b453ad76bf146295b64bcdb244a5c8a84c59d66469e52e76d10cf3cd475ae6660c53daf4b9d8db2fe57611b252ca33a8c75e55228cb0d2cbf56991448a93426cab4569d4890bfb08d7d09a7522acd95e46be2e9d8d7af957a1a2893a1ea34bcbf48b048babe2ff16b6925a191762d815b6669f8a51724894a958912e4a5a3c9441ea659e5ea3ccc4050797abe47e8ec314b5d9395523e912e451d3abaa94999d78b0ebaa953bae0497a566166777133aadb5ae18b4eb5c35e364e9829113ab910ab6973850bb275225ca57750912e64a99b94638bb6151f8ba664aeba46d75684752242a503c59769d92a967721))
(br 82
(k 8 13 0x544e5186406c248aa250dac16942516a3791663158d275524bc97d152b176514b261a892b0c5b0aa522645432516627725549ca153255756b29eb5e045491f72e45223ac9d2ece509db1cdb2c92f7298491a894f5ae021514ed8e5d964e550cf453d6b9e91b5456f58e4a31d1bae8eb2d6c39693b24ac35ad4fb993f4bd6b54cc2aba61a9f3ba5c842254f9da7e968c353ee6696025ad4f4952d5cec226edb4bd430d)
(br 58
(k 8 13 0x25ea3dd4e55545f9662cf532513a4ad37a9955a38d14955597a6c609764f56627ae71b272976cf32c68a4ac74dcec96a42304a7ad69d31e7a22c9ba56a78a82fd3a7d2464a6290164551aab5c39555af8a5dd5553965e17ecba38a3b1d4b2aa97955a3c9c52eea8aaab6d6b85fa569fd7c9fdac9fa4f47b18629cab9c369e21ea34f46bd2e76c3072dad7930e5a30d5d5e4d12da48b94c0b22c59e93d1a2a8cde2a142a89f4a5ae6aaa464aeb256244d1544c19b9613046cdac35ab6b045b790a360b0e5a344aed44991122a6b34ace54cb0434556519764ed6154c9dc6d66919e8e51236118d48d44176b348b464af5)
(br 214
(k 7 11 0x494c50da2a98b8118220915c298b6d15192a1ab927a96ac24f5a280982f50b348972619ae4f537759a914fa8ae43acca2aa464a2e5632d6bcdb4b1b0c61d3c9ea4aeb6292d29652cdb3d27b81584b5af22a67b0130254b45ea2d0eb2a3a91d630ceb35f52912c268aa2b99284ce0447966619d66ba462a30cb68faeb21ab962889365794949bc5460b02244c1a5cf5ea5d)
(k 8 16 0x1150d9a29ca1874586a2ac12de8da1ac08a5b16db2121a90a7b0126e90a4a2e56d9eb448196d516a6a38db33e5e33c9eb1ccb49465b454f9d8aa90a629f48aaaab5a9f8122aaadb4b093d5092d4f51560d15ae45462a84b6903a2a6450a158620cc3151929f4baaaa8ae048adb44dec21533d50982a8d15d65450127ad127a53d12c1202689794f51560a65ea1b255214a8dad7910ac31455d5b244af25158db0942688eba8c947595328c68acdea2a4ca1874514268aa325428cb36cc33adcb3d04dc6a7aa88ca2a90a2adcb210eb68a4249cc335ceb0f7aaada152362b9545a264a8c956b344c3408759ac9d9d661a3c9daccca45d255acc3a2c552218751112c698a509a21cf5f264ab33ea3250c2514c30c32519f6bb09a250868a1465395222d7453ad4f4eea33d435725d))))))))))
(br 168
(br 144
(br 172
(k 7 13 0x1675d4e52ea72db455d72638b9346fb850a1b9d2d15f739ae67e2d7251d8b6394bb794735ea7252ae5ccb7ea458922d12aeb9ce8abe2cb9df70a31da915742a5a89346db13143ceaba2972a1a257d12c7c282768953ee79d18f859ac7c4254a2972a2dedca96ea2acb3d4cb3b1e6b01)
(br 190
(k 7 10 0x3dd5f51d7327e2968ecb1336bd5cb09726694a5a6db072e6659995a6da50ec655ccb848c739c97abed79dcac4d52faa84eec2a1a57b926aa152c045b52b4feaa0c342543855289da9cc33466a29cd130dcb1f)
(br 154
(k 6 12 0x39d2d40c68c7c96a3e1ceabc953d4051f6bddc9ea02334619b432d5667a0e3f6325a1f4a3a44a5658835acc3344918fc4c528d71f48fa44a54e8cfb08e735d8333d734f14f898a5809735a63f3b)
(k 8 13 0xb3d2d3f2eb3b13b396ea257474be4a7d27a256a3a5f25509255d55b0927a51d2f9293d39525ba96f54e2a9122acd14b4ee5a31c8ddad5348d3b9e865a569de549de16ba27e9dee6eaa52764249daac84a76de639074f6362743e99b1b1155d4ea426be67a76c72c97532a5bd1b5580889a76c724a31eaa729f436d8ea9db410ac746eaa39e4a8ab34b7925456a68da4542147b992fb486baaccf96947afc948985d8f84521289a34639750a29f2f18f4792d54af9567988a3dcc747d574ecba41d4fcab9573711d65f9ae679551d6a7c9636195296269d9756b99b892db69426a61ae67d3c6bcac6bc1ede052c1d47619ae66d8c66db50925aabc4c44eeaafced8f41))))
(br 132
(k 8 12 0xc7a99a3374ac6da5654d2bc292b54da24aebb65073b1c68dbc87d4e8636d2f4ae8e54e67712de1a2ad2ecab4cea62a6aeb1ce53466f59276979b65be7e2af2ba98db54efa27ea99b7932eeb24fc979b76f25697a5c51a5e6daedca47d1b18f2525eab92b9f92b36d0a4952b4be4c4fe3e31e4a1567bb1cdb95dbc6da561b68d244ba246eaacaeee34524a5ad538f95f5ac80b0b53958d155d1f4ee5e4bc9b937a9c94639a31faccf46d97136cb6cfe5e5c439a7631ec75d18edb26ecb156998ab57d8ed7958c72a71318e72cdcb19b665cae4636c9eb1e3741)
(br 104
(br 158
(k 7 12 0x791d463a6a1b47917685c4a246d6e2c48959b485ca87baecc73aa6aa12967597663a3443d3fa9937a0db47b91b1ef53b88eb1d68d0ebdca766a2fd4f44d3b23eebc4a444294f43d1fc0a963dd763ad4f1743ae3eaba7795c489d2b66ab91ee42885c08e519e7be2cab31c7a9ca9acdc8fb1247ee7535d92547ebb59)
(br 138
(k 7 10 0xc33ac4d9d73b13661e04408ea31cbb25eab44839a0e81b1c97a6eeb50bd431d1330c9b9585fcaee2b2db44ef2a4fca1aab2bbe9254ac67c8eca9aae433d565ca76899862f3435d93b44d3a206bf3ddd691)
(br 146
(k 7 12 0x14f44ceb1023a8b7a97351363cd9442d051a29cb705f1ccca3aaad1231c8d1d4a0a1542f51e66399e206c3b19072c6bf758cf898bb40ceb13acfa7ae413751afccb1074dd46cf7a8b930e9e25a8fafc9f75a26910f333d768194351d8e40c5da06aeaaca0a86a3b1f1647d572972f4b54151ede2ecc744c79ae4eba98a336cafa34b11e663ae4574bb53d235fbae6f59)
(k 8 15 0x175247655544d9d626c63b0f024eca99564e9166058f1323eeb3e8552568d8e240e44790ab5d916b111646d766391b47d56891765190763a85ea2ac55e447923eeb23ec34ec6797f13488499972318eae9771fac88fafc9db1c47d7ef313a63b3d7335172102a12e56d0459f56250923957a8b12e491654eb3173baa8c72269ddbc8fd4dca4ace5a084493751d7395396b230d592447bae4899223dd72acb96ca113d693b2ad62acaec8b176a5b1c26e9f31e2675a7633d72aca74acab66b2d))))
(br 160
(br 114
(k 5 9 0x79956529869693b30e7b2b29e52e7aa29532acaccdcc7ca86798e8dba907156c7296b77598725)
(br 174
(k 6 11 0xb1922accbc0c72dd3255cdd4375987231ceb18c79dc6c97ade334db808c79e9a9406da57d5309f7baaec64bd5f406772b)
(br 154
(k 8 12 0x1eeb89324959e1d6d72aa9ebdd569f1791f5559b9ce2fdae67c0c5f9ae7b89db8925454a54c90332d2d67b6c44d014ae8a5d46d60c92bcc6cb3c75a666e3cd2ba9a3617e5b99f2f27af71d7374fd56b32fe5fa7e4dd3f25696a06509b275c190751d3f0254f5eac086b44cbf3e99a75b88899f495d146c942a51ae3e942cd4c8eb4dd470cd4caead706d5d49995a7af70bb52dea35eb3074fd564dd4533496c4d9ec7)
(k 8 14 0x1136046b987591017598654daf4513d95a5a1d4f333e4af51ae7babe22c9facd033a8a11c53244d9ea519ab28cd30e2a4ac9fa56b31ee46ebe4c99edb2561ce264fdd627aa11c59a4ad3f61b1f326d1bd194fa48863c4c9ecad2d7a93d6698d0ba66d97521f4cdb48f55d5234546da0725ac959334ac99a96d9466b229ec5481a561f4cdc490336eb325d68f519f030854cabe3359edb03359f254b523b39453d6a63d606c7063aad5f7a8c7619ae66cac48e2b3fcca0435ce792903a996f2dea9d7c9911ab2afacf6d9234567e20292d1499d4e564ed074f4b3c4d1b145596272d0bf89a8683a7b230c344ccdb2a8a515659696d3367b2b0fa50cb2cbcb2d1dea1c4a12059a55c6bd1ce7a2c958f71))))
(br 128
(k 8 13 0x35c898a530d4622cc329d7f1f1b2b2853df5558fa1f2f13245971264ab758c718e992ad87232260fa9d2ac4c956c761897a8499acd36274ab132c752cac5690245881538ca94ea120485c28a5acec736eaa31c9930489e568a2ac4ad8355ed68b09b3e94a992c2ccb0651e56abb0c618a5a29ae9da9e6a1124e8db3ecd49ab0aa51424490a36eaa529746b9d61d7356154badc489aa8a52b0c5b561a2daecb2d095a848d7a99a31d2ba29534ad5d294cdc492b25ea59a92f48eb33d)
(k 8 13 0x31f1618f776ba9f3716295aa6cc9cb450712859a1327a8fa7130463a0659c289112244942f54096353ebb6506be155d818ab57c44d128119f5d638b130d1372d64aaa3e9792b99867e2d3320c63c4c5fa26d70812459e24556cd9294f35d130d744f9a6d24a95a27752562af532ad1b92a0c92a5689ccd1643cbf31c8997ed76191323ed730c6b987450ca11b599d49294655994e230d13bca44929793ab34488639d542a54ccd44ccf77291b59863b0c5e56b4c907619cede4d52b17ec7256999ef930d72953261dbd2e22c97a6a59a573330d76186e50f6b6b06c74d6972d))))))
(br 144
(br 154
(br 128
(k 8 15 0x31c4d97e46912c8aea31ee223461226c29d2c2589420f6ab94e2a8eac4d853a2748f5c51a2b6beaacc72ce4789d6bd8752690b8c7c329fd3a1144e99556274896398355c7b29c53952449b463ab440c53b6cb0aa68b4e98e750d41bca74e899a74ab31c7b23d16653488fa0e93b0c53b5ca797e9b0e6a3142c72ae04aaa4629cfe9f93b4f9554fc58a7d0211ae4d551e1ed572ae8f1765896e55d1f81b786baeaaaee6a6136a7195561438355c7b24ea7639f4b98d724d0339c8123eaa1366b8ca3daae9d2968fb798b103aaa969ddbd562244fa74ad63859a269da6c9dbacd7a9d644e91e6395629c9332d574ec49996aba778113bbe95350ee6919a453cb6c25cd230abb9dd67a15663dcd2352eb2a5)
(br 158
(k 8 15 0x91d7541163aae65710754e91ac4863c9c972ef33612762776955523b0854b2d3b47d5647d8fa913615a55a749723eb0956a9aa4c76b98647d1324e9da6c17f6154d3a4b853d84a1548a763b5c5598ec334e049d83aa06c26e589a983aa24a92849dab58e23ead2c4a928556cd0bf6b875396aa9193b8d8d76e599a988f9d450a7649b948f99556910cf9d9875cd2330e6be0435d3a5a523479a6c233cf34eea639d1f4ed8e27ecb4ecb4c7d562ac4795ac750a94498831ae55da45ddc63e28cf345ccf7397123e4f99f699d8e529542b9)
(br 143
(k 7 14 0xabd494268dec4894252e454f25a345256052db4aba23655a0ce5aaa24c8b3245c8b956c3368d7838c32a67d24467ae5062ec508d7276b929463912b6a9dec759272ed4a29dae8932c9d99e55a7ed245cc353cada9f8b1ae6192219ead5ca0ee24ec5db16b931c246ab6f2d6a79a353aca74ac8e7928abc29695c4a9d660e2e4da274819ce67ae455a2465a8506b1)
(br 137
(k 7 15 0x8f62d5513ed71225a45aeabc94483e94a8f1a2ab2e56252ca1a970712e54cfca18972a6b6a9bdd3b2d0c32e4914793ea7863a3c9f53ee616e58cfc4897252a3c9f96a84495c1644d128499a4a618f6c19236113f246aaa3a877d54c7b8e65192eab4e825cd2609ae9d12e811826ba3c4baad121cc8123c39946ab58b2c2ecb77b84894af74fd4f679ae5d58f3b)
(k 8 13 0x161554a5ab6aaac32d0abaaa4c2a75d4ccc3bbb5c29c6baad9618e75196ab50c9cad953b3b0a50d53b08d71866bb2c9339eab593068b99e284e747830d3a47d5523b0aa633d734f1bd5095a4ccaaae38b41d221436952961322134752b733555045c99a9dda4479565c8912e73bc9448d72b65569ea192753d576bc0c61aae81a4ca794f5c9ae93b9c4787d23d22528479e655c9d862df2753daecb1ae33c6ba7f1623c739469f33d0635e673b1ae618a7a5ed730cfa48971585695ca853a2cca11f4ab4ec9da448d956cd0d250a9467ae465b0d6325)))))
(br 160
(br 158
(k 8 13 0xa558c8b99ebb55c1a7024894aeb302d72aecd2ae29ee75cd2d758e73dccf9d9ae66e242cdee32d6e2cdce555ae2a59f091091af7f478a9335092ae7bced9e4257e5a575654334d7b99977133c7b99e6bcee9f1b0a793a0e5f89f2fdae55cabced9e3acd73346b99b8914309a986ba3c9db3cbf8daac4d99a39e2ec196d35ccdb895614b0715b60d716ddfd1e5cd574ece719a812129d99c1ff176baf8cd1427398c50aae969cf174ec50aad3e4b466a4ee75f8c5ced9ec7)
(br 149
(k 7 9 0x1af550ea9da9435e76c52766b9274ecd7b7879d5472d6efa9d1ae39cd73a8f739cd79d95f2fde753153939867991349d3b295ee12e54bdd336baac9d8c12b4ea40ce710d3ad7c81aacafced3a2ac66d7cbaced12c7)
(br 146
(br 172
(k 7 13 0xb997f53ede53f17950914e98b99021204914e9637d122568ea4357d6555517625cad678ffc14e8a962904568d73acc30a73ba0ebeaeaa52b53a6287d30c4ea9562592aa628c59d8bb31c7318e7d8992744d2249c63ced4a1565318aaaa86bb1cf8b758c766a243ad121d6892a43aa453a30d62d1)
(k 8 15 0xc887724c81926314b4ea9d0b268a146193675a3444d365f55575a246b9574d94fb489fbe88b394b7e66aaa10ea46b3a11e6bd6efa3175b1639db88752346b9d62ee277d5c6aa33c2ae4e2ee269b3524295250b5c5bd1e2fd3a8d8bf55bac29d1a2fcab42942c3ca9a475ae2285915d7122c4c693a58a84b1a26d229f9518f9d1ae304b161995209136918e53d866b9d755d481d591d4d5457c9f508adbad1369de9f4ca8733a91a674822c6abe572241d422df6753cb1a9ecae66ea49d132fe35eb7a916793a27990d250b5389be8ab33ce730cd73ad13aaa44c69625c4c691258e548daa8c6962a1226d2cd14f5ccb239d27449426a4a7ae6592871a1d454964890e73a99e9d8c44ed128511b3a91258a86fa644274c5ccad25911bb48d296a26eaa5))
(k 8 14 0x53ca7b946599ec52cea1ae6a79ca33d8aa5286ad8cfa794f529635646d99f4faab345f98ec3133b1ab2226b62269e1136753d4a25c912cea7aa58a2a489aab5caa94f23647d55ce4555d0d2488fa2aee673d5542968ab2be19663d5556a129eaad5e4e2855756d4353d75152c515662aeaa512665aae2b4b750d55ae58cd749d4f163aadcc31ee69315660946cb4b493a9f5761c1cb48de459a25a68631ee6a794f2d373c683791668d9c5fd6c4797f73be8e09a24ec93c8849d4cc7b69d6ea33cd7142c88d7868cb286db532e65fa1a5ccbfa9aad8a564b9df465ae653e776d314b6dd54a57d4f2fe2ad174fabea7953434ab31d27731222ad0a62b2c55a1a63d5eab13))))
(br 172
(br 157
(k 8 15 0x8f50cd71a2ab31c4f851a7e2a58912b91a2b9afead8e733cd7a7dbc35c6bdbd3a14659b9c4eb3cd75c95663e2c50d9e738b926cad6ba9f5331665585b394b14f5f4b5ae59d1233c59b9d622bf955d58b6119622c9731dae1dc9b2b6a1a245cac244c954e50cafd9d73ae8b9245a2146a72cd4b5cd5f3dcafb3cafae6a5b5e9e31cd761c344b89723c68a9ebb7b89fa9ef75b825d76a5c5c849a33f2974f6784f92f4b2df336b96f316cf35d8f1316d5758a614669761890b6d2c2d2b0b7d52c043051257d620ee5697244a0c4896fcad7d3a5f58b2fa85c28b127501224b91058b18e5c92731e1ac5adf5f5297362c48a1aaeadb6f54d8b1f)
(br 161
(k 6 13 0x10d54c5f95bc10c754d9a8918ed11034f8e640e9e8a8e7588cf2aee74498ab91ae166d744d07b09560b392b9d035cccc49955294c58f897424c3658cd25dcf3f1ee6389f2ccc78f863ae6072f19723)
(k 8 13 0x47c27cbf23d971721a2b77d5be4a1cb0d35cc5b0853b2ce740eab5f23e24b735fd5b47d9681aac8fafeb091faabcc35e0e1a30747ede1af1fa9861b5e1a15663972d70a92eca5317171f17307172245870da3cb456ebe7996d23f555fd73b795740c5297133eab1fbe903203b90c35775280973712baf3a3881d7ccf18b8b99eb9a7cbc39d47b38cb52c4e98b536b90319ecb55c67dbd531ce6b99eb9a79611af550d7b0d2c55ec25cd3c65aaf538394b54d672dea9d3c53d4b4e881a991e55d560255c47956cb1ae67d2d4f89cccd7b06224b1316da2fca54896f2da53d860e868b3c045cc1dce0c540956c30693053a2456db097d2dea61a36d59d57130a74b94652c0428d870d65907063a1497456276d20e80d9d4fab8beaa622448a1475418c3839095c6ff55157234bea9f2a5f70aa514675b163f3f)))
(br 190
(br 174
(k 7 11 0x8fa674b2c642656102639572b56caac7e4e3cd7197d1c619d7430d0b16afc2456f5256f1233e1291929675cd5b2bf2b50e2a51d615cd5b12284c94afa5f2b50eea68475224b12c2b9ab70d372b4d0caf8ea29d1258c7c3a91258cad4b3b)
(k 8 14 0x1474fc44cc33491348ee4cada50913319f3b89a0e4ee8624f3f57e56e52ae83a564ad12225074adca851b921a83d4c84d2cab9ce65d1e662134750e5655c84a4ecb9f8bac5cc319f331870d2122af2a39d17c2c052b9da9475a1239d172be67d5c67d6e7654c27ccf998d7afcee964ec6bd5c1fe4ecb24e9db9e8f25122669ae758ad3ac81b5f324ae120cdafad76344c40e5f6d22675f24639ae75a27b9a195350c47d915c7532fa5897bac2855732e6627e571333a45d01dc873aaf5f47f522ac8bae491116cd1d629dae4058639d2266e573217e539872b47c5fc070257cbfb0c9c809019384fa765709a3889d5c89a1229e4ecb2a6b8c7e7f55))
(br 184
(br 174
(k 7 11 0x13dd4a02424c54575a45186758fa4ecd721a63b0f022a715556da30ca9a36eb4899a2b495a46127527a2d284d4c9ddbd614358a53d2b8a8c5bae5499915245d646c83d850d31d866853d2c446e9f5566a128d)
(br 158
(k 8 14 0x47d5250974baa4a729ce9da3e752344e91a8a8db11a8b31cea4056142e54aa8752acc7d491539542554e52acc4d4cc720e0422ec4bac45dd69da6cd7a993b30c20b16c227661b951563db49d93b35d4224aaac4cb9baca5b5c67ceec22779124aa11ae9dd8499a4b53558bf47cc32aad74ee369108d5095331dce27d4f9db34459662cf166388fc4c61b5c67d3eaa4ec2e853ad14f8fa76457287323e46d33dba5ca3a9ebb3364a604bb1934bb025de2c5db73535858ab9)
(k 8 14 0xd73ad09186849734309f4dae695cecb7cfc2a675628b972db450dae61a765bcbb848b91954edb50a31ccf4350772873a0f530abb9ebeb9cec55ebeb9d1e4a2e5094945ca4a452da5d13f2133bafae65d646a5e54849d58b612da848f70f648aaf13186eb11f584b94ea023dd8b0930eaba136da1891424cd19e588cf62ae5231ef2b1ae7b99e9190320ee7a9ccc5c91f8dcbe9e316bbbac6dd0133667132de918d73de6635d1f3de5697d3c11ab94e8a9236022e58b09a38eb14ed72a70950cd495384ccc46e9f2fa58972b53330c8098b093ac8d98f5718e75a0e95b9ca78caa74c584986cb2dea394fa9c7e7f55)))
(br 174
(k 6 10 0x528f357e5697d1c51ed23dcc71d753afa473d29e529153148a98a751936158a8ae549ea5653e1aa5af8629d462e54c598ac2a4a6154f8fa56a5b4cec53e763056346d8e4eec24eea74b)
(k 8 14 0x59d3b256b3cfcb7aaea99579d884dbc8fd4e976d0e792883cb69618d5bdceabdb46154a629cb2d9f96d162449695cf2a3ab1633cd7afc9419eab3055b41973c58c156ebee521a958d733e4ac51479298652e9ea59dd84bd8afcece7a596b16650acf091574ed86b593b53e544ee97255282ccba3aa44a5728f733ca3aeed72beeb19f3b62850c9436dad50b94c518e8498a8ae045598e46ed6a38739ee67c6cc79da944fd8ecdb489dd5d5b2d657d6b4edca62d8458696186b9d7d6b4eeae4eeb6c713b5acd14254f72a2a35d6b156adc254f62d4eda14a6b92d4edd63ad76aba7f532aead93ba7c6ca39134ecd7a9ab61866b9d595212a5abb1eeb3d)))))))
(br 160
(br 132
(br 149
(k 7 10 0x62a7c9dcbd4f0a355afc8b9565bd3f9d850a9532c709a266d61aca12aa8329eb329d02b717e4bd438b8b59028bb1ebe1ef4554cc74cb6c4f84bd3d3f1567f7b8f7538f74f56e1f55550d7ecb102ae9522a5711d445a645fa5eab7b95f16ebf9996b2df4328ab2cbd8ed7)
(br 158
(k 7 12 0x15f226cf1024e8aaa0452aa6663165b1739467976758852846790254ccd2db09caab0a5549d65d9cb372d214a72c5e5e36ce559e4e2ea52c5d6796b1c32d7f57ccf9985298b1796d4cba8bfb0ad216651b3cbf18b2fae88b2a4296bac7146e519edbbdaa71b)
(k 8 14 0x2fca317e93a37334ed2d156549b66393f59c8c91d6c938b331c67b6e461b2b2c9cb2c8deb551236d9239f88f54d2f28aa9c8deb4f17636d3a22c936392d48ea622c67a2e9f36c55acc4bb1c4e93f54d5663eb4da2ad4515b7509d559775527c2ae7e5552d48ea6b336c4b97696a4e55646c74092d4bc4f8a5aad673f54cdb0b2a5ccd2ee5ec7b89450cfa2b6c96d4c33eca316aa16ecfa2cfc3293b52b1d53131ce979664be2e639237a8c789d0c2fccd998cb39d767588da4e33e475d247676388094a6294faaacc91b1ea65bd4518b7d2dbad0cb3deaaa2a0431e468ba375d18aa2aa67e0c791a8dcb37)))
(br 158
(br 99
(k 8 14 0x6dbd52730c92a5ad724e95b3436e26b68d7ac87bc5d3b7a89960d174ed4a49d3b5b48bb069dd64c5aea6dbd48b8d74ca76a5bfa3c2854335e2e4c842a2a72a6aa15596762d439d8995c4ab1af3bc78aba5a73a6f1719a9924e92a5635e5aab1ce6bceefe9f19a41cd7c18a5335322b659d5e2e25ab341cf70a19aae2ae952d755860d74e5344a92af3762d1b9dcbc4b62e5664a30ca319a51ace4e5757b147271cb6395d7c8994a6688d295ea35d263352773959294f596afc9294a468b3668b39394b5952d89859a876960452aa676cf)
(br 169
(k 7 15 0x3025dcb56355c67deeb1aaf5d2c6abc4cab855dfd4f2fca7907025cd5d7a8b1bdcbf41d226055d52bacc992dc0abad7236aeaaecd06bbdcebae89d9aef72feafbae5a2f74f8d889afd072369ab5e9646eaf892c69991335e964cd37ab94f8dde426b7f63ccfabac648eba3dccf35e5b59)
(br 141
(k 7 12 0xd7b8af74f33c5597e3ac729a33b4d82362e9aaa5ae1b668d3cbf619a423cc52cd9636d422ccbf758bf6188ba6aa96b9715742e91aa939453b4676911165484294317599b6cd09d9d6a7c5d5222ea9276b3aea6a2cceb30d4f4edcaa5)
(br 155
(k 7 12 0x5d56b5cc6d9cb7b17f2b13e6797e1477b5a6be4eccbac897626ab671a26da56ad167ba8f5336d3150a3459ca2a4bf609875d4e53047a94a66ded7617e8b3948ba46c17595528459bac50966a5166cd35def5d1ae5fcbf33ec2586b25fd1519a52ab6ce2f6cfb5913182f5294cd3acb99ea575b695b5ebf331255989933db63dda2495cb57)
(k 8 16 0x27c4fc1c54966bfadcbf0589469f57cbf93b2c96abe5396e5fbcc999d617ea927e6a95b5cbaac64d53a49c52cedcacf0e73de2e35de64ac7298a7a873c9efe9a8913d51b174f8b3c9d250f53164e5d94bb88eb54c5cd124ee52665d99b2baf89118a9da266b99aa95a59e57ccf175458bb2a65a5d4f5608548fe60c9ca57bc5cab85fc5cf333e4f3522e7bb44aca4a3064ee5478b2b6d2b4d4548759ae556d16539e4e968eb35c926086bc9cc6ccd2d54d64ab8a32c4bf938e5a5865315769122e95a6a72a953a1ea9dcccd68f73047540aba29553270c12a5672d24a14e91294f72c64ee50d7bf8d74f9275f95767cd42fe4e2a62ed10bf939e66b8b1afc9f7bcad5761)))))
(br 150
(br 149
(k 7 12 0xd718ea32c4db0c3bf9fc39d6231d4649ca32ecc76dd7c24ee7588c718e996d86bb1eb7aff53585657b8c714af751a7c6b91330c3e98b27206939eed74e83e98a59c9cd7559132d6a1b5d8ebf081a28a530e1a2449b24ec32953a3dd562a58f3f)
(br 161
(k 6 9 0xa9ac255c8c679576395331def1317e7b8f746d234958eeb17e4bd4763b0c28dce31def3b2e29a9134ed52d7)
(br 146
(k 8 14 0x33b9933268952a2b1b6928b712e211552344688d1b4913b89153a5650a5c442aa4d156e54284a9309b2304a9589125658a1150bad0d7548d21ccbb1fca748835d524c9438d3086126454a4454a86f2264489536baa5b217ef336c50922cb39d622050d2d248b45125d17566571408811465da2e1a35e0640c40ae35343566183711430d0fa7aa058e4bc61a8c4d986b1729d463a0618c9933db625cdb40cd13491340cd1488d736cccaf36740eb3650e22c44493ac71869daec9da8e1a20e59196639cc54d9e5ec7332e2e4cb6d52a5)
(br 137
(k 8 13 0x135344979b74509dbdebe296af0d16b5150da597f23d2fabb1c294f54362e5feae436bf532a60a3af9142eceac559426d2e5da961a54ee2215a36d1966b8b735c5db3c9f9b79909bbcdc44d95aa9a28d733c5ddcc2ed9e22dae8926cd186886b175924e2ad525dd5c36756b2a8a86d2d8e1ee8bb3d5f6acbfe0ea7671715998e528ab123713075a5c4d1b685de657110aa90db54a968a4fc5fecea98dbb1c9c970fa569594e9595148a52aa4b1a663dea6bb9a9451221ae9dac9592acd4b68ad59959639d419e639ccdb54a96ea2af0d2aec7344a5a4e5487359cfcdbb2d849d90a3ad5731c7baaf934b8cf35cc718e5936cc154891bdf0219f611324797e67b1e975b)
(k 7 11 0x5fc93d9cd756c2af2735cc3b79236396f1b65fa46c746eb6394b2b453f15667cd51b0eb30d621cccb6d97f170d17a98723b0c1c2cee6206a728ecbb396fad862ac52f20e97a8c67ab656d4e5985dac4a365a967631cbf17f450a5594c5b688b2deb631cbbb3d6463ced8636cf72cb610baacdb420eccccd034e8c55498263d9daf0d)))))
(br 146
(br 162
(k 8 17 0x169644a112b5b98e67a242c2a1224ba286fad91421a90a1046be448a46a74959666db1413f132af2f8b9e628c9d305325910238962608b1a648923449244c10b124923591ce65da73a644449635914663983791836918858a948d236cd304d2625615a5430d0b36d8c5978c5518274c593a6c9116ec358b94589b26290a2c434ac235f229d2146cab48a962c88e20d2adbcf148a117595a4659437911b2ae8b6bb645fb14b12e8c8d656913b285ae75a7465de433e26b1468b32853b2445fb5c4eaf262baefa17eab926659848b922b088bc8b6436722b08c29d1ae5f99ec50479f47167ac54aa91768d96745967b19823ac25333911656917e692145f65ea14e95355cb397f4717db19832fbc89f29cb72fce714f66a26cf588bb3ac75df58b71)
(br 165
(k 8 14 0x56d432ccb3b1cb3c0cdb18e58d59819b7ad20e6d9a9b2ab236e839b77dd88eb3cd6555d0339ca7b66ea2acbaafac75bd1b54ed33513ab1a2630c819ceabb5e9e18263df46b98f6113ab1d66770d1d66386dd5d0a1d7732be55d5d261f4912d2cd50867c5d3531db25654f29ed7182eb818a9a0757284f33ac81b3cb9acec79daa4b1a9e53eea57d5958d4fb48a72ce4e19e9b9d873aae8f56cb350d4f758b731d86e50d27a8cf48891548758eb34e54a9d6463bd6d2d1)
(br 171
(k 8 14 0x156c32ce56dd6c70d6cf21a63b5c3d51e9788914a9d2b6c5a794f167271836b987593d454a953230cf5af849d5953d52d767b6c57d4f3ac86b6c54c1d2e2eca92cc93b2d6e435ae36cd72e691a3c4c9569da7d8f131764dcab4b90310367a2eaf956cb36ce79382ee8659a6c912945db2cb895972b9e76898a72dd86b110345f52acad2cc94f46c8b58c91304b2913992c6459836986867d9455ac4caaead99a8bce35752c6c6acb9918ea9da6e236c89a76c719e8b1ae75b04678dba7c6d52cd)
(br 141
(k 7 11 0x81996a93446588b31dae759876306cb5ceb2955268d3c58cb29974f6b95f53d864d465926a952b6c49cc3488c34ed4aa31352a5220692ad9e32e9e9b9d93b5294f4ed86b10811b250aa64e2fd2757d47b1a764346b99f710dbb29626caa69ecd)
(br 147
(k 8 18 0x1b69d31c7114aa1132c11625d450a2cc19b851a7cb34789933d8e54d47182d940ccb2ec60916a15587d35c6db2c63b6451b9ca14ecd433556538a331cd9244cdaa8b72acfa478673048b598b336d8a0cf7514663d8c40c81f0535ac8fa48a7459b077e2c2babd46d9f48996251a44baac660b37161626d9f460916b318e8f315763d4cd50a04b08e64792b559034eca16390723c6dcdc658e632ca19aa06ab339034ecbb28516206db44cb128462913206db4097658d646da5e308db409424d513589f43e98a51cc258a953a156cb4eca160aa43d4aa88f2ceeb951672ce0665d67320b2bb62cb323c6d9eaa1b49595486794ea311ebf48b445995331c9d6d8b0af2752347a8db39eb29b1669130d62e5)
(k 6 9 0x344acc0c558d122c9da9bac668592a6b2c72ea6093a7593b31691d658f6f156638ab31eea3acbb31d161a5594eda4274ab54d7675863d0c19a7ab1d7e53cbc678bf6bd3e0763))))))
(br 154
(br 149
(k 7 13 0x2feb7a7d2f0db1467fb7828de64ccdc79b064cd4cc19e68b8a32df5e9da7866946ab4f84ca74c7196ab5fc9c335ee81976264ab4f8b3b1cbb978b2b13914050d18e7bd86de0d74ec0c91bdc55b1cbb5fd1435ede1aeab4f9130e7b0d157f3313a638f735c6b9d706b89692c2c12b4b78b8b4b5cf74c8d713e97bdd5763)
(br 137
(k 8 16 0x2a77b60463d8d6918263b2631d9a4bcfc4d962569565d8f733d3e6d98e595012c567450a7ace8aa998f4b28a3dccf55ccca2a969994b12f6bccee631c632e2993cc9faaeca9317611eab2ed0235d165548f3dcd7638a51ae912c452c0499d85525d53f3cc93a66aabdcd759b643d4691f56e27ea5c1d8e11eb7799b614a8f27daea12ea27c8f1cc9728d3a608b334515515ee22f275157613e6d9a327b18a93047318241d52f715213a609567d30e4e8aa5c61a8e7e554752e26ba8acf13f3992e51aae66cb)
(br 131
(k 7 10 0x17ec71465d89f60c8c5891b4571615558c5f02eb2ce2aeaa162abb0aae2aacf16251aad96146ab1469950c9c618294d7678a355b2e4e304b0aceaabacabb0cd78b95b8ad649fa9626465b3e4e30e2b4f)
(br 128
(k 6 12 0xbb14f5153ac314b5493a52d8ed70db2fd8e2653a5d94f54a9413ad72ccb2a3d4f2b3554dd7e22ceb1429b30c9ba95462eca3274a958c9c23cab5197628cbb17f274d94a18f71264ab7598723)
(k 8 16 0x58b3d531465fa3cc72ce979eeab2f22ad631716f47aa63dd5723099a2865a8cb1408b319eb12fca3478f736c5beae316b140d8458d162e97840d855319e8f91d3c409615595527cd16394b55e47431ee5f99a518db1d706166cd14ea37985f946e71b66894ecb3659e2c4bf28d5628c27eca4eea450de46dd5532334638eb8324e66a8a3369ecf0aa96703364935f96e67a646798e659d6ab9196155d550bf6b93f19b5bbcac3453ae3626c4c956eb156d719eadaa627d6fa7de62a4fc5654fbcaaacd20663b5c7aab2a7a9466962eb8bcdc5397e59d5ba2917ac850933a95e467c8c50c5e9e53d1b1272f45dae33c992acabac2ad9631b197172368bb34d7528d75155953d870d)))))
(br 134
(br 157
(k 8 14 0x35c66c55134dc3156251a5e53d9a20d032cdae53d865854f52c6c7b99614654a6ca5678c16bccc729824fadeaf96fa28e731e7f2b0a7c6d2b588cf31e5e4bd2b518cb136cf31e26156f744dae31c58947076192f4dc5894628ec2a7c6c285ee588c751cac2c33367c4d4ba928a336aaa78cd45e6e19b55314e5514a52aa72a8a5292452aa4c197881d8c6294b3f27f4595e24455131246ba444da2e89aa65f59)
(k 8 15 0x266f75b9b663a844adee639b69307324467a6e664fe5691b2c5f9628ba6645e5e092998fa53916cf17e67a64ab9182cca963a64ab9584ad2e5db2e26a51234cec6ac923a794f304911e6892b24dd23a7c54738b74c8b7449d6ca6350122e5f94e5ba24b1a9f151ce4883124781245122acb74c9d6aa39ca129e5f9b4388e7305021c53245073d955245522449968a20673cac80913230ab33e463de576526633c892c64695d154acd20641c2fe0683a64ab91865afcb741e6612f51afcb741c81b1e56c305fd3e3644c32d6589a4d0308f89d5e664ccf722765127579782ae8a9340c40d26c719681cce56d7))
(br 138
(br 155
(k 8 14 0x3342859a8119bc114575981515ae704892846d66e649d8db40d17758bf6bd740ca911ae411d659d486bd14d4a44b2ad2cd3897d59542a9167286bac499b6b8dbbf9c1a38a7dd569103409172cafacaeb440eafc115a304f7caafb5d1ee458b247942d1da8639b62867f5d11e50b4752f51d67a8712859a1b2f535c44942cd409132062cd328bbacb2102f512740b378218f274ec61eceba9eeeb17ed7ae91308dd4b12910d7beb134535238942cd5484dc9d4f4ec5fbada355075a4448942cd369131d6a7a26911d66bd14898d75568a45e9ecd5489b3ad4f44da379)
(k 7 14 0x197532ac4789ddd4f74fd8e28d572f1422c8b335d02ae8ab31da32711ea99572325e91a7e3451e2ccd148ea74f1a2998c7978d12ea9f9d6276c631ca9accbc6898f3b1a2aeaa630e7f27aa96f5656318f3bada9f070b32a67e6d9534fc9faa58e688db06f266ce56d5936ccf9fb1cd1978ab19f532cab9ab65ccbfaab1e4636cd199c4c276ac99ac797868aae6654e4743))
(br 149
(k 6 9 0x224a50f529545638afb1cab630bfa28bf39cdb9b95636ce763cfc3e8c54d945618a952a742fdce8b)
(br 145
(k 7 10 0x2fc5fa7ec718f7109d5f9a2599712cabaaab83639d45197627ea9c9d364fd4b8994a26ca52a47d13e529528b29d9acf146226a93e8c727449366b2b68b2aa54a990bb274a9689660a1b2aaa75214a5638c732e7eab)
(k 8 15 0x2ed594ec5d88f2dd8f45103364a16694b3f1b62a56235ca526cc35f95550d9a13acb36cd10a965cfe2733157639a22ac5499ac79f9450a9a2a96abdd45558f632ab3f2aa1af7d2368a6294a9d8bcbc9b93a9f89d8b88f599132fca36391727eb32caa2b1c569321d6ea18e59cfeca62eb4da29c5da5e5899ae0c5c818cb4fcfc4dc992b6ea28d1659d3732e7eb327e9799a2ad46c7409554dc5993f63afc4fd664fc8b63a8cb4a7eb1ae881a2c63a7456a9e5fcfc4ea7e22cc74feca651661a5459fb142e85d3492f3ea1445b124ba8e53d37be89d22c4ba8f3fa293fb2a95521323add4b495365159cc9535568c9c5ce8ab28a93469e33575aa9270cd6d9174fcdb54abb451b74f9b94516366d555b0cf8189933db668d3e5e5166628a52ac4a316654b36771b))))))))))
(br 132
(br 162
(br 184
(k 7 12 0x12d203550f597d3c48d2f7ad0c9d99632e7e729b62f26c9759527eabd965a2dcbf31cd727e5cd8ecf36e5e22cb791c4c55c59d4cb3b1e5a25cbb2ba5bacec73965e28ccf3accb9d84b867a4552a3196307128da86bf9fc7c639b6728c118b639ca6d986f236d3a62c942fedeae8c55d96f574639ee4bcbc55ede97c4c594c53898248afdae2ecd73dcbf28d963045f98f012ca4ee4446d85b72b)
(k 8 14 0x18a6cdb436e14a9048cf5caa5152ae8a92e95d52852d75239118a28491314d9cc9ca5e42ee2651cf4c55495d25648aa4e5528d91b55d256a9394ae9caa1152ae9ca91cad84664a92eb2ac10ba4de0224b534bf2245ca9aad822ac92d7cadceca9a2eafa7618aa92575d48e4495b0712256e55744ed2bc2abb0117627481c2abac1b4df45ae7a2569ecfce529e9ea575d12baea872227ea929e9ed75824049f9caab13f8f92d80b3ef227b2b23697a579112baec0427f1f4aebac1b489fa568112d9fa56a90c795b96c36525e47d2f4b8db429765ad3747d2fc2937ae835cdb9eaa4e527b5d4889eaa440455caafb8527a80d758236c42e94bb12e429b455547274c58b85293a62cb5239faa49ba4a91e1448b96c359))
(br 150
(br 172
(k 6 10 0x54ce37124a59552568495659e98aa938d8436cea5950a594da0ba85494a5549554951fb8a449e8ea54cdb92b0455525244ad9e84ed0a91b2955167b2c953ad1)
(br 184
(k 7 11 0x13f27e2a4bba1a76c713a168ba494c5b2ae4c2a4a17e7b9b73f51c689b74baa855973434ed47b4dbc68871344b9494c5c2925b48f736c8fd2eaa25d3351c55ece6dd0d4bb6d4c519b659cf50a97aaaab2c4caa98b2b9f913704639ce87a8d532e68628c89a56a1bde762af1350e9761)
(k 8 14 0xa5db569203613044294a4e899c29855098259182b0899214584ea215552ea84b0a47321836930a6158b61d69b41b67a6b6c2604c158480dd4ea928c2a4b615a50a4dd53664664eb611b701aaa044fc5d2764fcc248a96c22142ec044298b81aaaa455ade6290a52b0a2acc5295520953d153a1509822e6f20a563d9c31e8f2b10f9e8c7132afb6ccb35e5668d4f02342a1604c110ad1b48a5304958d6a84913a86da8d0a6d0a13044e923993a93f4ad0a812be6798e1569daccc7a993b958bf33d3b2acc51569da967ea913f67a7692b46c365)))
(br 158
(br 172
(k 7 11 0xe54fc938d18fa4a47c60c9716c715d8087353c99a7ceb3dc4893a56b2da2495833716b998d13064a1ae65b04913463f531525298a728a7aaa265cce74fd139b8b3a7f6515a9d89142d544fd52c5059b2cdb48b964e1b6a9187b3b44d6b964b61)
(br 178
(k 7 13 0x63d7c5998f3b2569f9ca46d53ae9a5575439113f9393f97a5701081638c7328a1574eac118ed11532a657cabaea87222aca9e458254da379095a4ec70d795a3f5387a962cea9c7d2717f2baae043063e4fce597a4a1829924e8fd7ccfcc8afcac8fa5693d77164fc72e2d562569fa84d15c850b944c99edb1833f8dda43945497e61da27298f671573f938ab33d3b8d863aa4d1929012fd332bf574fe5761)
(k 8 15 0x214216ab0104cb048fa56a1244da302d124e95c04c0a022e5a2c28550a9296162e5452c975098357cab5493228491ca88a34468e150a2449d115ca2b64a169368b4915858bad2be4acc79d91b4952bb5a5e143691ee62d5d4b4fe262e472aad0636c60b2ceb6193b31cdb3952b4fd4655c8fd2d3fa9974284913056112262eb4da404c11663dd554958e6da84c898236a46ba07a42a84a9d55752ab0114249d1b4aeaa92d84585eac14095324454d438114233d2361728ab1ee7598ea12b472a4a9d689d4164b0aa602322593954239493a56c8aa522a5)))
(k 8 13 0xa9c8a844aed2c128e51d3b638db4ed33a99474ccdb32e577129631d535bee250ed2d10c889d95791609a365b499131a1d485b2b47122c743257474eee35d2be678e751895d959a2a6959a36519673aaf71a7a9654c73dc5274ae8e196a32fd899b863b9c56d4666b3e77611371024ad52aedf49da564ad9940d96c226f89595a21cf432ce6dd1c73a2666ceee3550e22776518e6da74639476d9c6c23accb276c7196db608a9575713223ace7b0b95220c79d9561d51a48d9467937659536da75a359))))
(br 128
(br 158
(br 172
(k 6 11 0xc3294bb334c11765598f3517660ae673a77370ab5153799c4c55d8e9b917277855c68b2f1ce2cc9a9a355b0859d95559b93f31d5da2c9c66a4e32e66344c7b1859d4c59cdebb23)
(k 8 15 0x14f24e95d74d11a2186c7346ce43e57b92bba92aab29674ad532cb5a29f655555248d2b0b2cadd495d946650a49d233ad56ba5d565555a389296ab937558ccc8d2ba99274acb5aaf1763cd49f853d2f6da7ef50c33acf56da7e689a49fb36361a296a56f52cb6d3343aca32edeab693366ee419f3b8da5a95e26a65ac6199b2319b2f27eb1cac204a17a94bc0cd58e09db5e2e89ccc9fcb46da7e5ad8f2f21f2ba2dc46555252995336aa27f234b57511acad1466d56e2554b335cc332ac3b456bb282a77213bb921fc9c08d7d49a413f1727e9994e6d5488ba76a928cbb4688d58bd45393f8ba966b612ceae8896893795aeac28d1604cdaa94a3452d28b2f28b2bb88c35ad4f2575d346cb69))
(br 154
(br 172
(k 8 16 0x8fa8aa596199a75631242953a639e45291a4cd3ad922ea7b046188b9e72743e9e53eba32697d5667990aa344229a2314e8bb248a315a9d3c851a64ad2664ca75b24dd5b47caddec63c4cab6090f21e730a53ca5e5f947272774bd790f22c274bb8ba66618bb36449458a452976559e6b891493a669b9274ce4687a642af22d4d77326518e5da665763e919034ec51b664e2eca5227330a56cc9c65c8c45a265894658d5dc4aff1f2784e98e5dc5c31db3271d72324e81abb1f32e0c5763e53cd14ce5e4cc99a2ca28fa52a664e7b097568ad528c131ceb59879a5852c5db62752349d1f5893797d5c5f9b624e9b3c852936bf36d760c44924e79638c324e9b518c730c9b35d82a7)
(br 176
(k 8 14 0x515332667b266458bb61e644fcac116693284d9a53723d1a30d5a3ad1213675ccd2d1ae619d6553069594e694e84ea6c4eb5ceb30e8a45c4bcccc329d4abf10f1d7064aee22b49d1125693b7f1dc5493a5da3454976a58b8bb67b6c4d98675859a7689a6cc33acaa19453ab48122623e4e8d7a92d43d37a2879ccc87b0d4aa31ce67a7654c51a0493a2e8f2adea36ccf899036192748dd64348f2768ba754ab1)
(br 184
(k 7 12 0x18313c6555c6925a34e048792e6091336d767d1864d9af0d1ae4ac95aaf951af81b790f14bd49a4aba9781bea74a3a9652dea5fcaaa976f2baa5df50d3489fa971319eb13eaac4095a6454230ec64fd4b899d650d4b6bb1c52e265892b6d92f1631f0bf619372b44d1a31c899629d1638996245157619d66b8d72a4ad1325ec32569b3ad4626cd744d9f45)
(br 188
(k 8 13 0x2c43a9a455296a3aa64de9f812964deb6a7ea4116b3d6d8e59d5b55927a99279ba9445d134bcc19e667d2ed633cbad3c45f5e53d1ece47ea61328d54c4ca8c33e5eb58a7a19e487dd455ac6c630c61c7c31d325589953d9f271b26098f17add1452d560f22b6eba911abae04d2604a3a96a7ea4fa0ca7aa642cd1a56bcc329ea6194eab0f54c94ea7b3e8a30d4f0c231c973c85f59c8b549b299176a752d9428cb1ad8d730c61a8cb18f8589b79918ea760e2e186ab91d74478c1a858e558db2c7836472a307871632d58f0355)
(k 8 14 0xa760ed6b1d2d532a6b18ebb3d1d5711386b0a23d53c8d3c1573066e1f4a563a64a3a9ed650d8628fa92978968886a2cc1a7d945dd4f2eb47b394fa98d4d2cc2d3d53b58c33536bb2867ac6af45156638eb48d1628c6bafcdb2c5823aeeab1d744ce2660c7b29d7e0eaf55191744db62bab3a2d2d1469d09d2a845c4cdb3e8279229630f06bf09dccb063dc4c3d94e30f06a322e67b6c8259c8b61f222ae9d2e6b1abb99296abe256355)))))
(k 8 14 0x35c508679178a30c9b35d1b2f2d32b38a3372a1aec346cec4bc95dc5324485bd3cb5a2c4da9cb8a64c332832a6cb8a64a16292f19b37604a798645da493a576152d9455c39d8e5dc5e6e28d7514e7922c9d16b819cfbf11a63946669b44593abb3324eaeb579393b55ca713652a64cc94ec397d6458b0243553b6ad24ccc32ab6ba29136a4ad5544ae262a93a56d1485ca9474fc7ad875a23c7d2044594ea126429d424093221a40a84aa17e33e269922d1418440955424c9535507d4ca14ba296c329cab54cc513b61da5611164c94e31d87553a94752d3f2f2aaa64a5a4e6ba76a7167b48c7aaa76a5b0f121dd0721a9b16736d3f54a1aa521a5490d52b0235ceb44d176b14a36daea72869da966294a15a62dc481a2b0c3eb46cb2d)))
(br 150
(k 7 13 0xe586ec472a1ad8de443762710e64d9ea30d3a26d1230c72a6a8b8fc618bb2ce2e7326e30e7f7743d221d5351566d0da2eaa4892b4e21ea4dd4b171cb2513652a273313b939e6c358d8444c9135d6b122c34cce22969ac3545bc85162eab96f52e7f133d507b0dc4d688920f617297539545b891f4de6ac1)
(br 154
(k 7 13 0x1949d19d55532469c4559768928a2651748e6e8f8c322f798691f44f3a30d33aaa44ceaaa8690dd48ab23d0d38af24355530aceaaa7128b79c0ac44c9868ba4ac283d703854951222717494657038538889d4d372a69bec48fa6f81bcb0430e4e4ccc39192758c93955a79cf330916696357928a1c3ca1dcd378bd848696228a63c4c63a8b1f186a7c34e25bc89a3f4528b0dbc91348ec371)
(k 8 16 0x29f2f2a686d0c22d5258ebb3b0b1b62bae0d579d8bb48d579b9372eab1cece22cd172a50d166e548d84a9a1a7295324f372969389e7398665ced43c1872ced4332cf33d8a9186e54355d488e510d9de4561137b0b2cc3276e7abac435ea640d17276a3a86c7408751f5ca2ca992446b9d454d665b9627d2b6bac10a9d74816090d0e35358891dc486b02b8a4430e7eb1aac548b9175497dae8e7728c2aba72e4562654bee4582103850a58baa4cab96c222438d8497dc4728aa58422cca2aafc892e8bb48d2fb291a9108a4e87744c9130cba46ac61a2277111786abac0ae2910adc891738ac4a1b062b45)))))))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x40004000000000000000000000000000, 0x4100104b1118410010000000000000000000000) :=
  (br 82
(br 160
(br 144
(br 84
(br 133
(k 8 12 0x16963489352e0a759111396943bede4558674b4f7638bcd8e362ac96b1c5e6c6aec6c5a624b3e053b3d075a4e9d13b2ba48a4a254f49ceb15663c4ef216ed72fccf1ae33f16ab28e959aec71474eceb53daf1b9edd4625698690d4e867c24a9aac5d6124256ac70b5b4c6e7a5d4baa26f3b5126244bb4cc5599e6f19e8b8685f1cf672368b838cf1aea397635cbba9aac6b93ec719ea797f1b9e94995b1421ea6be8eb3363618a5d8d7af9bc7f23c6bcbc35a8e8dafd5607379274c54f46ba444092e9f236bb678d72cc871aeab33c4ea7a44ced6f25)
(br 103
(br 146
(k 5 10 0xbb56cf728e49c39bc9472453927d1235ca3aed3927d3a628812454715e9da2693aec9f9ec5d2f)
(k 8 14 0x51e1b8d25a86927bede425b17bc8e415f0744c9bdf50a44d434365a890d727ca7d1e0e898d727e6e9d1762ceb8aec54ef2d72e34726e9f8b947276bb27e462873b0cb0b49d8da6e40b5c65a7c65a074773cf422e7a7ba664cd3d137b7a7ad71129ea454727e2e27442a246b93ea3cf5ce3dd3d4cc5dd1c9f918e721240d914350a8924e91de4598d751c9f8b8d727d4773a473d5aed44493a35d8d1176ba9296a246b93e9db789392f6bdbef263484a5aa4a244be3241e925d93e9d24e89de66662cb3276b396e489372a7495e5696b93f17096a24a4a05ae4fb9c59a86bc9224fc8e7a49d1320e77d2489a4673cf68f7511339e762931b8ba5e0a289204714f9091bc32d035346c4f9136bcdd224f52d27ce713f234be8e0b238ed672c5))
(k 8 13 0x25b25314baa4a91a5e29317246cb4b58b4715e8ba4646e76f70bb55ade35cbb8da6e3dc479de4fb146b8d74198a59aee76166bb274c591cf454d1b4dd762ed3a2ecb5da9232fc6baf259aeeea45d531271b4dd8b330d75d859c8d2f4e89c93726659cf5ae9d26eb388da6f3325b472369bcf5aebb8badc215124e95d62a1a4ecab2453927e6e3150d46e5618b5f21a5a979ba9ee24c8362aae8e2ac55cdc51a129dc6c5a966933dc4dd2bbaa74276b8a57758ca0e9b93b8db16662ad3716e84a771b1668124c2def245d1bd494d84a74a1966f705dcee861499daed2b5984591b5b857c6e76bb24daf7511b4276a2cd0224e66425eeb51376b93e1949d246818c8eb3345dcee363ad4f83b167ae7)))
(br 80
(k 8 13 0x40c4dd279eab6bb4cc848898dbdca4a129cb144255b157475d88da2455c25397ba660c2894253962cbc435767b98a2ac87bc8a73dcc584a7224ca73153961c8c5da667b89bab6bb4ccf7bc85db1c5d95f1b2ac35cbb3954f379e909525396297913f3d0c746d76931391d68e51e7aa7272c561969524448c7bcd1d33137b4a124cd25a4cf4928894267af713d8d93d9ba9c848efa4a72c55bc5c8da0e8198a848c76557157c44a72ab0c3334cb55a9cc5a388ba0e8da247291b92d24838af8dc241fd7f2be36558cd32e6ea710744b167a4f49e9cb4927b094e66632c86a2539425eee72f21870d494ea2ae7a1250d1d5792a649d3b639573d0693aaf246cc70d2ab9ec9492b16924ac57cb5394c563a361a5573d848bb17665aac63adc27ab7daad4308de2ad16c5151157795a72a31cab9e893b1c9db4ccbbec95130b)
(k 8 13 0x4ed9cc511e27c9ecac54d1b9daee865f595868aba927722e45a4ccb62b6c1a69da5e919af1634c839ef234bece6561a27c96d1d8acf07d2a2205ee99d0c998f7bfd9d0d5d863cf4f526e63dd53e57c5faaccfa3b9c57449d5aa3dd4b528ec59e8ab95c2c14f434348bacd7645d235f9961c44b61a59116a4a258a4ec4f54e5d93a62c5c62c8d864f5491b636f168f1378ba5f671de7bacc9ea5ac56786797eab44d2b858b3236a3937999ee85afc4de66859377bb2c2937d5766ecf286a4b0dce91)))
(br 108
(br 133
(br 146
(k 7 12 0xce9bc5ce711797946c3206a9b3cb197f58d766b95fa38bb2cea641cf5584979ee2dd0e66e662e25e43946bb8183362e28532b719a51b0cafa5eab95a046b93e569271565bd2c2dd0359438cf2acb728e95a765e40c5dacd2b51d2444c81aa6a35d84da86d751c6ba872b2ed5654c5dc5c98a766bd2496cad6ea9)
(br 150
(k 7 14 0x12754c39ea6b313e59cfc559cf2b19e33e0e95c5ca690e8b9ce54d3f45d9e33d2a5917616f07b0ab628e56a1b9454d3f59ab64fc4a90f178389752c67acd6322e59aee2654e8644c55bdc1fd6ea395a045d93e32d7f2ecd759a2e9592fa6ada20f174aeea5d58a107b6a9b274adcb4913b6397632cc72ed5627ccb22698acc8999651aed9e24e6ba77071ae5dc4c51caca2cc56ea9)
(br 152
(k 7 12 0x17551495d3463a061cccb2ecd72ce2640e4635c9f9ae4bdeeab25e9fadce795d74a9927b38e71aec75992719e73c6e0632d1346e7e2764cb9c4bdee4bdae73aae569529a628c73163616f2f95d2453e929fa26918f735ce72de56256c719ecb2ec95adf2a4ac63a929fa56ab628d7176e733c80ade8aa9)
(k 8 15 0xc510e51aec5652f4394625e8728c22d0f992c9172653b4bca6976a33346b9c68740887a49334dd2f3353b2648754adc9584b96f3f23d967186f22eb391ba4cbc8f6b92b73aac46e6e27f1329f1b97866c6c43cfc83a9253e2e31cb337df43d4e540897b96936d09521dca8d94f9fd164e44c54b34b3a06379177d0b39fd954d91b3c24693b1ece29f2717665cce2e56e0628a93b1e564ccb698a52ca3b2c9d2ba4b0c1849159ab64bcb2abb270d397c5cb0ab6b3898e525e89ace9e2ce8bdd5452ce739c627e8baddebb527e164955762f9d22e4a9ca5d4c5aed866e236e7a1859bdc9730c58502586caa296f1ef2f4febab79593719ea1a6f1b0acaceca32ce37aa6f2718e5bcae9309))))
(br 115
(br 141
(k 8 15 0xc5514c31495d9870928695cb46298630f4e91cc4245090e691cc52a4c5654969240891cc552cd14954d035d9434c58e35ce52a4c75b98626e639cabb40c5baa6ea2b4af2dcc74fd032a59aa30bb2dcc72a4e58ca6e1cd239893195cbc4ee92314b72b6b7e9d23988a4a2ebb35d2b1254d286a498e6196ee59694950e134b0af95bdc4ad17b888b1de92728b749c5d96e62ceccd5484ed515d99a2a56e25586d707f4a9ca54d0c54b148225ebb30cc516ee51776ba77711ae62d245baa4c223c2256e61b5d43266c5408e34aca9a57a748cf798863a3c5b9fc95a2f2f2bd433d)
(br 139
(k 7 12 0x12b2ba48d2a5493b48c66a5f2b39d14c72669185b0fe66d8cf642a0491a763353d99cdc5143f8ca40cdd7663c0c418a74de668192f334c725ec595aac48d454a897cad8e21c40d4c4aa9697d1497b1c97cdd7648c9ba4699cec97cad8ab308cccc8ca9f3b15663d0ca2cae5e5847753d07123b3a5f19266dc9032b4a8c76cd5948c72a925d15663cbc45942959e8a6cad9ac3)
(k 8 16 0xcd15a4ad3959b1ca9a8a277754ce6ebb14e95b0c63898a76bb31cc35193b4c4cf276c730d2a4ed3130e7a08b5d524952a59a2eccd31d2f4adde58d3f274a492a54b3439686524ef99cbc9998671cf64e19f3b4c431cbb338f656ace952ba4a952cd2632f09db3cbb59895224812a536a30cd4399ea68c79dcf6462b7234cc31d6655cadef1914526f3b5d9865153b30e46256811874992c1c4cd7661a5e7b9451372057661b943b8bda777562c994d8ad25ebb59b1c9bcfe464fc98a7a9da66ef0a1ced335d93d50d86e51deae8c34ce929fd964f09)))
(br 139
(br 97
(k 7 13 0x13f204cf0b223dcaa484fccd272ecc735cf4638ab8d83baad772f17631cb22ceba0feb3275031312246cfe9512a4bc6b2567a5e49d89b4c31ee2ae8bb40859524409ad139e92b5bc9d257459791b18e8dee44ba04cf4ac1ca7a4e9d89f9995b918cd2544ac8d278c9131cb4f9c8815264a13ac711ec599659a26ab24b5314259c6e7b03)
(br 91
(k 8 13 0x11b54c2bc5d3367b3314b4cd171314b4ce264cc5d44e7a46d0f0712b46d0620ea64e6262a4a3a568199bdc4cc54d8d474e62653a56099aa55e2969dccd17132672b14e46c6dae46d2377aac296a98993d58d4d998a923292a56aba29134ce6e27a834ce364cc97c4d02102d731c9e93789a5ecf83866a5f6311b9ed4c18b1b4de7b33073a290252d5755c4ddebb1163f897cf6362664ce7b014e497cac9f7b845ccc56c6ddeb310e4dc81978ab27497a067a4f52f1164bd0287838586c658e8aa7a772b7b95d22cb3159b086133e32968d79ea0626d3)
(k 8 14 0x15abb20677accc715341cef8d927819a634eb249e473d059c0d1b34cd72f1669c9678c8b39e8659764dd673d6b84dd5abb34ca6a6ecb8391b2b41773b22e7ab377a541ea675d996578265668105f4ed66a92095d16459a045995ea93596327ab33d49e95396dd43e9ae47af2b1a6e19c8f32d2f59d152b1311e639432655e58c93c053927d66f7226287035591610ad75d848c6d454e4ad13e8f266a4a1566cd)))
(k 8 13 0x41c30e0f194949c9392ee0e41eba2f24396745778a2aed3b09cacd3261aae0618eab1369dd167f1305b9cd6553c4899a93ded3f17f394bcdd6e669a6749778e55c5ee53cbda9f314f6071b12728aa32dcada6f0946d66a197959d431533e9274eecea1b1e0e136aeaa70734c266a69f9a6b32baa9a7ea9898568ad51d6f1913d5996e28c852652256c6c4895aa3c4dde3bc63a9ccb27e4953d978ab94f1b31d45a796728b3153c4ccf64eb38192f49c6392b69c4c166e227d024aaa6ae84fd8c4a9336f95c1c0ef2fb39964053951d4e27a266572f51d8e29e999389512f3e942c725ea727a9f83c0d8723))))
(br 84
(br 132
(br 133
(k 8 13 0x3dc1a6921a65a49b1c8b9171328b9a65a6590abf0cb5d9172ec9f51d8e49d1b45d7e66b9c759ce2edee19d2b2ed8e2269ba633f1d6659c7494ad7eab0c7b3aa61674d9f8214cbb2c9e924bd378b96516471127a4a2f7522f911673d0c598a269ed8d2248c9ed8c8bc053e12f59cf5ca44d3716489a7ab318e6da93315db3c4299632ca2408c22249d4f48b8524ba8f0128a6117e405966bb389bb1ccf32c6786b36cf765a044aec21972bb29ca4ad37a2984fa53ca793e41c4c8090230cf5374788532ce54ad664053d28e95e54b551662b7)
(br 103
(k 8 15 0xa79ca41d225dc6ca4a7b2709f4e67ea7c4c9694b1673b0cda4cce4e22487266bf3353d8db9c4b4cba58b39d8db2fccd9994953d4b0d73d2fccd8d89d9266595f3349c4f9232d4de27170622fccd3493f58ccd3969a86a5a24ce72bcb3b2ca9cb6ea16772df50d4b465a5b751ca4c591586eb8d3098b2cf4f3235b11e598e3b3c64128c3131cf0db28db1b636cd6184813ee2c1c70144d373fa32add9c809764fc35124650d21ac89846d9c444db643a047bcc53a36d074e4809965193b38a7c32db68ba7e9162c8c8b96f516965149b93659aee762778b28f453bd078993d44d4f2fcada7aef146e78d9135249d99b5b177674f66641cf709d59b9e472f)
(k 8 16 0x8528b670bf31e027b92d6297c5da2ca3a7246e56cd11e4f9273dd5e11f073dcef27d8a27c93abd7645d9a27cbb63cec262c73489f2fd336584eb1cb0a6269266cb968bf42819c045d9ef9f236999766757c8c8d93a1f5312745f95f1b515764b53b24d8a2bc57df5671773b6391746d4913f3b166af66cbc8da4e29e8f087809124ed9cb34c64627b2d214af97833902db1123f8c2f713d3dd963dd7e9d0fa6598ebb8badca1891a5f0722eef3e8ef4a9434c50659830ccd3d0a6c353791c0480a8e9e9479993d8da74f715d4fe4e2d50d4fe46244838db8d7e24f0113f93a36e311b5f9275192b3324e9bbdc2cd2d4de2e2cd3193a373d659372ca4c45a54ca34c4814c896e25312050f2345d270db91a2e275654053d9393d8daec938ce5dd1c46543b2a8b3915328e468ba4e9f6393d4cd9ae7)))
(br 128
(br 133
(br 91
(k 7 12 0x334bf9fb2c95b9c2364e98d246bb5639cb424f6555d0a2ca9ec9e9244ca4c9d3120f4596b3c5990699a565950a4ccb3aba931708241931a494955d0a35c839dc6da165a8724eab8d217e67d950a738bf35e5a9922629f3d6593f624c5da493a7f496799b3b)
(k 8 14 0x2fc6397e630853e9168711b48d2b6392d40c855fa6432e8a66c5c98898a4ec725693afd3248c4fe632b49d0e49e2e9db9c0decb838cb738972ec6f1968f1435dcbdae5bc6b41c66abe6f0ce839fcbe92db399b2f0beb399b3f63873cc45167e8db5625196358cb98e448d5faac9ea6e10b4513d8dcee5e2eb4932d3b44e6229f03146e70ab5197ecb1965d591336f2b498b2ec87a4d9432ef2236d34529ea48d22fca373a7665df4b2ace728b32662e2c765396933d938beaca9ec9ccd4c64627f132c29e96154ecf2724e9fcc4718a9c4d0dc8895399b7454ee5acf))
(br 103
(k 8 15 0x624a6afb69166e516653e924dd3d53cb3b4d94a7b14a7cb54528a9ba9e83a07190b2a9f1b4b5319fc4c4ee32e706396ee317e59c0e3623683cee3224d2d4ee265250d2062dcaf71c6c348b61b76542896b6d0d4fd5e2cebb2ce065a5399dc4c579ce4e54d5b677193e827ab32fdb65253f28b0d71a071b11b5798e8689cb6d479f8694e607134c849c49cc53b71c6c819479fc4d6b2f27a4f4cd316924f4f7b4857a06cd59ca6ac646d4559cec59ade5e28e4ba3cc58a65daacc722681cbe7244c8b27a5fb2c9b2765baec3586b334f7408bf4f636b3938a2a7edb15f1b28b3b9bc5c1c6af0dbb396e71cb4a396a62ce465d2e2659c71cfd1711e5f93d6596703939036695338cdb44d0d16665c0e6258d4b1673f29638e7f8d17d72acbbd1c686cb49fa065a9ca62e249fa964f56d5f77b1910740d5671ce67723)
(br 91
(k 7 12 0x30c6c96a3218636ab23699057dbd3332ca2b34bb8d92f41d3759483a5e9bd16273b1575799696a772329a4c92755a764fd2383a1ae70bb939274299f578cd9d89cb2ccd53c9fd14a693a5999a5dcedb646ccb22632e668dabcbad249b9272ed024ccb38dcedae5154919663abc65cee0f17)
(k 8 15 0x9998c99aac9ea644295f192be4b55638cfa99830a7abf4cc6c578b32ecf741caf8d8c52ccbb1970725e9babe273b25ea29334bd3718e57c4d4f0bf8199657d14be1134544d4fb38bb45824e6ec707149b14b30d24f4e2af6682ad5ecb166cd272a2b16771713e08f65a5b133ac65cc58e4c57e2fc25a7ac727ecb11699b355f2305fc0c9d898afe0675cae1a49d334acbb256c531ccb19649d8e29ef72552f62dcc6598e9717eaf95747196638f74bd8a818c93f2ce4596722c81438bf4cbac4cc9c499765f8872661b3118b3b918d38de9fd14d749c629973b17d22e4e31677731b6438cb4edee8119663a5e2ee7))))
(br 115
(br 158
(k 7 12 0x314b8aecb99de31636d726e71a7c7b9261a59e5cd1b4eb94939ae66d1c5d8cf72a8e2744e98b1b18a59cddae410ca4c8c720651348bb42cc431cb337a2e4c9c45f8b73ac77a373b15634cc576a38bb24c9d6b9846b996638d75b8d75986ba8e215c58a81)
(k 8 14 0xf719e992667ba1446d762bd9e7b9c49ca9a19acf31683a666daee8a2ece535eea276e55346788dd6d3351d7671d14728bfb8d335d93395dd74236ceb4ed3351c5188dc9d7e97b3c9317e93bdeca6103da54b21dc7b1fcca1ec339dc3b9fcd222d0728b3b3e869195331bc939aea392795a64a222c6751c4593b3393b2ccac22d3b33aec99b5cc22646f0ae39964759b6265ee979944b9764fd664ed07479843dc6a328bb4a9a5222668b19d1b28e34a933f11e873023492b759232ee4ef7262939ae35d2bbacbd02c51ae256a3e0485bea9a3acd711e6b9d7b5ae8f7177335fcd72672bba94738d331aea3a72cfb29634e4d74ac49ec66b94d596724ce5773196bfa729599a4accb23dd66bd744ed766b8d795c6d470f633a058a892661c4618d8711bc991868e4ad4f12b5dc9dee1848143939314e51ca53d3bb8dd65e9d))
(br 103
(k 8 15 0xe54e4b89de89a061847112d944cdae9ca242cc912ee365790341dcb3d10744dae4fa72c527a6285bd14288e230d94439ee9d15e9dcf5ca20657a249d4f44ea7ae51122be7a62a468e3dcdb44c55ee28399b93a8f035d840a74a5a4e99cf53e5949fa06892749db16732316e4c88d288e2394598d74b2fd133dca386f5d9ae4ddcba11ae3b93f819277930849a06674fcf71ae9ca8eaf44857b5c9f1ee9f95f470c248ce58a13cbf3dd3a2ece51564edbd5331c99cde7b170e31de9218a6918b9d5954955d261471b2369127c43636bb0b3b293a9eb95399d8710fb3349425ce25bc5c9ea655f2f)
(k 7 11 0x28e7d38d333dc24e8524d76710f74cd2624d766125e9d897d1d7615e8daee667ba249da5e7ba6640caf45c49a9257cbc4192a59ced773d11e1a67e918694be921441f2453d27e8dcbd261ae9ca3d3f1269ccbc9f9db14176852be5e2664c67abb9d8cb2bc63a1a9b8772bccb2051232cc235e7abb13d6b8ce9b85fccc5f9973d3dca232c7719d37308cb27ad740a762eb7)))))
(br 128
(br 68
(br 103
(k 8 18 0x85d9d3f27c8cab6227674fe5e85b6c97a170323636d8f1707a9cf094b4f7398ce458aa3d50339d916b4c22dd461ce65c5c45c0c551b6d69857648d534fc979ef1712fb491930c0d6a22f3b2470366a0429d8e8b89915f1722c4c8de458af8bd9cd612763d9cb259cdb40c6695f17a1857c5dae9522e5b57d938176db9d88f35e5f1b2064f90b63c9eca1970b196e713f46e168bcdd2d21635e372fbad245da0630923669234bd2d16d5f65e91ed56a22681abc96a36bb1495d9849da6e97b36ca117ac885336cab6cbc85cb68b0d)
(br 115
(k 7 12 0x71b3e3f03a5b9ad4717e59d1963cf4b2cb57d0c735e2e35e4e17f17188bb31dea4ad1918e5f99727b2d244ad1720693a2ed75d848d6a4ec5d9614684c9d23132439571911f1763a0435923a1943247676397e6ba545bd0325abbca8d731cb710a30afecb0d)
(k 8 14 0x19a812550d10263c1c5d9962eb495a636d70bb408994a8815263251457d9457cae1a0c72fe1aa4d3486a935f1495d9496388f5faae3615f1b2328d91346daeb711bb2a8acd32e761853d095ce58eb7292cb0b74e95ebf236154ad1ad1b4a85a637658696952c6bdd4f5a48a4aae819432f1fd02bb137ba93746d454a8b74085bd94acd161acd8b8c732cbf14281996668a15da042c8d6a1a546698e5f8b731cbfb2c3646db25621d175d949568eb274a4aed7e4b495c0c9527e4aeca7ad250d10d6baeca4b2c81a1a4aafd5613d509cc50c9ccb35c6baeccd13243a2e49ccb35c8baed025917e6b9962ecd77a91b18f27b2d24359ae9510a3997666c356f0b)))
(br 80
(br 156
(k 6 8 0x13b4a889a072f8684258ee525646db24e32cc55161ae70b2868956185db94b6ad30d28a956d8cf9369bb6cf735d6f17)
(br 76
(k 6 11 0x42c4d1b0693f94f230b7c250391a4ee724e514c2a896f25d2784c2ca2a4e2b485dbc9749e122dcc31722e49d6ed70af0c8eb254598484aa9259434eb30895a068ba1b2f21b135ab0c2c88b25cc2c5)
(k 8 14 0x5d8ea3d33497986204f78b9cf0d04bb1c8baedb6e505bb6d7611b6daecc79e842b6ce7d699a25e1562edb39e1a45c6d90e9eb1c2bdb643b2dca0615d95e4b89f2bce247b6c8ba4e83b0c93b9d2a1922e63996629234ec3aa7643c2c41d97175b8579d72f41d2745d8630ccb176c72669bc5d27739649d8ab15f3b8d8ab869ce436160f42ad765bb942ec81b0cb72a8b72ecc266a5495a6e4de7a14ec32dcaa66a0466a5e9bc362e45c7f23c3de5e47cf4619cfad154cd17629aa2b1cbb3088bb1caa66a5436d8e65b949798e618b4b6e2e73c36126929aaf95640e1a16e83d94c54ae76256c527a9593d93d961649dce39c691ce6d96440cd76192b4ddb636cd75bdd4b28e7bab162f49)))
(br 76
(br 139
(k 7 12 0x2d49d145429ea30d5eb720655ede93d9c275028686bcbcf7729d41ee972bc7a1cec331c93afd3a31cbf1065997ecf5a8af2fd0b090d65b903214a4a127510a8b2dd8e24ec73dd2e314bf30c7badd3a33c6199e5bd256a6111e35d039793a5a95e4357e3dd8a1d48508bcc9644bd135a9ee8125e5f95f4967a444ae8a35c6db3c275b697b0dca15f45186e52d61a2bd2b39)
(br 133
(k 7 15 0x38a5ca30c3398e54b9463d2de35e064bad4baa746b97e5152767a14a68a325a73a04e5ba85158e51a54898bf96c36f212f6198a2dcc335eea4bd3bb2c6c7a8a996ec7b3cc3ba98a146c717f032cecb2718b2ba49844aede4ad2e9398a49d865257e49c51b1c5a90ab336d9f090eb424cf2fcc391913968954363630e575129213adb2ce1a49c81b5d076191b49cc3206b517e61a8d9e4348124e95d258a91)
(k 8 14 0x9ba66f740c6397f2b2066653995c344092a9c922292a9b0e1327232436563dc9fa930720695c342050d4b8c742847a62bf30e069cc4c2bcd7618856392d24d8a17fa2a157f1b9793908dabe5e6ba0ec31164891b44d3a46d46c59db6c2450993857c6d136d85798e4e67e15642922af28cb581c4c10aaf28db6719ee1855116a9181c6c818852bd66185094e58f2797b3c4e61298895938b314d3b9670d2557e2cd8a2b4e31567f11e9d0c24e90aa712d4eedea5a72c510d4890d4e9994350abf6d8b52bc728c25a90ac723249d0946dee8988b2bdc6b30af15f6f39a96428959cb6c638bf5a95f0310a81c359e29ee341c849c68d92f7592b83dbc6399f4b07a4e85f8ac9b1fc72de45fc64c228c8b0f4e5276a243483a05230312f7292b390eb7289581c9d8723)))
(br 72
(br 156
(k 5 7 0xafb9cc333c0be45b6e8b1725e4adce39cb5276619cf458bc349da460afa2b6e2e0afa2c5d9e95)
(br 164
(k 7 12 0x13b2fc2cb5d072ac46c8da1a84a334d17eab9784fecb1b2bd079db6c10946d94c58d853a12819c71b9793b1a50912f21c9572c9e16cf1038c90b9586919e4ad564ad99beada5d6cb1917d4b56559c264ee712b6c6da52d5742599be88d9649fa4eaf296b1a4ebb19e58d3f6db36ca30c61b9c97b3c5d99adbba8e719adb33d8b17)
(br 172
(k 8 11 0x39cdb1ce3a87a328a473eb430c3214475148938ba2ab9f7242b94baa54819758b903d68bb22eaf4a8cb22ebf0ab2762e85b0c45d7e65d15ca26f176f545869a49f92344db67062e48c6dc5c679cf277289d95edb4a8e74dd2f86c248ca262fcc52ee2e4ec81903b390d395459d91717618cb31472c652757c65a3293a1c628bf27645b0dcab295b4de8b17738cb2147324e8ca2e262e5a9a3c38946e327e8bcdd9e59)
(k 8 12 0x22ea2acae7206979ce8bb3c4ed965bc95c0c399572724ecb73893b9c479571761857a2e73c9d3710e51a7b3b27e8bcbd9ee515a599766286dc5d8627e2d60672c8c9bc5c8bcbd9e2accf146c3314519eebb73a048b99a6297e0d23791653c8d2f25f176786dcecaf22f03618bb28bb93d43d946517727a8e4a6a8a591456198a49d5e5d9a5ce9522e4acdb45efa4ad3f45eca2144fd17739b6cb1ce9f9b64f4972ee2ecf2568bb0d022468b843c8d1749dcebf0e78ba4ec323659c8f8b93d4bcbf21e4ecf728a32bc3dd2f6da2ebb1b685a2ebf3152a177170af8bb0c17765919378bb9e1b09))))
(br 140
(k 8 13 0x97b3c4f52f6196f17061946eaa2a7a4f5451e9754f4aa5950ae728a524aa5150adb091b1dce0f48514e2ab1ccb6d893b9d8649c8b25c59aec5525eb2a7ab567c244bd9e1773b32c55215b62cea19ae59aec073755b7722ec97ce95443a746598e8573d446390332c4ddaf3b2927a8bb42cbdb64dc32d4632d765ac8c2ccb634cbd9e19e6d8d75bdd455d6f3d176958b84cf5a4aef4ce9eb5125e7b8ab5190e206a31ea43a5c51a743210ea325c7233cab34dd440ea2c89034aeeb6512bba8694ad14a8aca49cd7bacf5ce61)
(br 52
(k 8 13 0x1653152718a6393a66c5c57cab16e7bcee362ed1321b2f678631ca66b3c25692869caab859ce3dc5b916c70f726c8b1e8aa42aec35d6e5d92f61a7493a569bb362f690e73dd170d6cf5d81eaec8b275861768527a9d6584786b458f45395493a758e32d7510647d959b090db679ce1ee970d68bba86d8f4352b67a1cebb4a965668d70f79dc6d0d10d97b3cba98ab2a1b0b39c95ae29e99a4aa1b17b48ab33c35e9e65c5c19717bab1493a2ef52ea31cbb9e8cf66d969261)
(br 44
(k 8 12 0xdb18ee725a868b32ecc242b3c7a9cec30cced6ca31d65968f445d9642d171666112e3d7a8a9b3e5b751861ee6dc5d9f3d18e61a5433e5e40d655d4e591891c4c40e4642ce79389b83b671d47aade2e19cc867cbc40e172713d2564e9bc5ed25d4851b69f97341cf52ebc12562f9d4f50d84d646192f4adb649d2f678cb8b82552f679cf272faccc5dea4ad1b45c93a5642d17ba8c72ed759e98436e36958bb8b8f449d9e45d2b6da16ca31c8baec8b95486a368ba758b49)
(k 8 14 0x5b92e53cbc97a7c7f14625d275b85264ea3598739f40daa641acd76cf1ce8586dccd2b8b8a32b6bb918a748d171cae793b2c918ac92b2345ede4b5764ad1b45d2e33c9eb9e4ec721a5984fced2d2d92345dea6589d99f230d64ac5c4dc9dcec32ca22edb3b9176590acd0db33d69968dba69611c930df54d7a87a8637d535ca32cc30c21eaeeca31c8ba5c988fa16aec2edb618b9439cdb63986524cb5d8f6ea25f45394a2a14b2a8a3dac8cf39cdb286b391f179e865a9a9eb6ca4dd48b90b5b8b77bd959a292b22da9241e5a45dce4290b36c2dd6a4b97717658872ac91b6c7ac5c438ab93a2ee763872df47ad352d153599b659d3172a2e45e937524693d648ba9272cf59e17642d2e6112e3d0b655146b5618cb1977519647d959a39))))))))
(br 132
(br 80
(br 115
(k 6 9 0x4bd8e7514586d4486d946699663a249b92f7ba164e6664de7b17286988755452a32cc3a5a5e5959a31e7b1b1862ed0b3dcc2b28bb50d4f4dd1236d5d1674945e7b27)
(k 8 13 0x12b44c83c6c2bd7662c9c9f8bb309330fe57aed1239457aee7a0fe31e9e9fe7c9b62c5c7b9763085db1cf7a887ba4ebb31ccb4485913e9fa558b230f76399a5245973eb5985510f646d0a892373d5d84ed655a61aaed8c5a61a7162cbc89a369384ad56bb3165e156a6a76bb3164629c6d94f33059b1e565969ef71a66d94e31cb37bcf45792ec58badc83a4e46c99a4ca73165e0ec6125e4a9d53d0611d666a3a7aa728e5da7a9311e558b66e46738ac6c58b897aec93081b2aa2a724ec591b0c2665e4adee31e4e31c8f8b92703fcacad979d665b1c32e565d90225f2b244bb4abdd5648d2d4bd3f27a4be571714f2761895cbd172564ae7b3729298a7a5253d9b8b79fc9da7d2f4fe56c7256639b6bb1ee23d4f9eb2ca4a624be569eb0c524955d92b4bb156f0b))
(br 72
(br 115
(k 7 13 0x24e832cc5998450e468dd44358b248d2f86a2438a7423e36868519d672e356530886c8d1ba8851c347ad2499b953a22e770b23bbbc9f0b286a5512bf1de59e2e46472a732745d66cf25a1768b13f99a8ceb9192d48d394de2e1dca336d4b256362ecad3953993b2c938e5c68bb17661b28a1c8d1ba8871a54ea25f1941d3ac3)
(k 8 15 0xa72244f62e215eeb311b839ee50cb3938ef49c86a4ef710aa72be5e50d2f2870725a9dc9caf919473dca4ad4818baec2ad765391b4e8a724ebb4ce46275472364ead62ebf2462753d2669ca56f78bb2c4b52b839ee93865a77070b24abdd27918772cab7a8b2d20e53a4e5e32d4546c9d12e678bb14479de93889c349d5151b9792b44d2f49c699b695c1e4650c308eaa38b39ea9c83ab2a38eb9ea74a4a8e9e9025aaecb2a8ea293a8d84f0b26b33b162ec322653d0729f754f6365264e1ee71d4c9fa7c4e8a9a3659b8aba5449d40b6c43a3623e0ee59192349c9fc4c44caea933d6d89dacaa4cf5df1b97857c1c9bbbcd328a4ea6f671b68f0d64f5b65facc2ca92c58bb3c938bb8b92757493d24955f82cd32bf23689a5717619173dcbf559171029faa68b9655d22f491179e8a39bb959f0b))
(br 68
(br 133
(k 7 11 0xaeac65f98a3888badd029f0faa198a2875f315496394344db6bb1762c8f539eba3152aa4d1c3591ea1a920bb9bd9c8f50e2e9fab44f9495f94e315562ba408d6184b3671964ec8532ebaa49f427f5d65b156f2b)
(br 115
(k 8 14 0x1df65654779430e8f522e93a7c83228852cd74594f55d93ea3d243d5760efca9eabb51e86b38b2950bbca885336cb0d143229072c8451669245cef59c8b8be77a5e6b1652a5961a15667aee8e9c8593bd17524955698425e96aec9fca897a5abbb288baec9f1d4ad59c45d76659ad0d4a9c4669064f89d22f3759c8b8ef1df7f51cd74311945ece596865909b8b9b636dde7d36a107234bd2db2c3576286bb3355a81)
(k 8 14 0xf7314a4a746599a8114e999679e9ee25549629848da4e255494365624ebb20c7b93b2b4e62e1967ab8c59434659ea9591862d7463a3695126abc347ad265e2dc6590d338b32b1269d9ea2148a3d4934a88524e1a1de5fc5c4e98abacbe92bb1454a8c586ce4c250c8f31450c6b31576450741debb27d573b926428bb57c3410f3b3d4af5d8ce4fa54e22ec958671c49d5d8bb5d6926909f868d63e8b3a1b65a498e669dcf5256cb40b6c53e364e64e4dc6da36216ba591b65fd246d92d8999b0d1675250d5d95a612ce4798a27d39869c434cd67b9b666a062e27cc72ba309641f576568ad4fa042fc5fb6d135d8712053f0d9196718ab3d7466a76aba5a2eecb0d5244e49f1459dacabb869c4228b227696aee1a2ee92610c7a393e434771a4bad2486cb57656a065ecf)))
(k 8 14 0x99a4ee525a89a4f3924f2b11346d2720e8e728f7274a7959191c6721ef1949ca38db2ce7256c4c6da8e56c6d9f2f20e9689bd1cad8d841d1d3927aad266cf3dc72a764ee719a2fdc6538bf4e98a27256afccd7390d1068698f4726e6d967390813e8812c8e2e52b59e12b9fa0e93b8c83a26cf29c8692b729029d256c561c8c7ba7a62833ee3195253a2932b1d472a546513d5399ead12e4293a31cc52dcce9b8e567964c23353d3dc63a9c31e7a9d408f7274c50afa3886d9d4f4de7256b3ce3172368b9491494c4eac729317a3830e4f3d64461966710c393d25ca29ca2afc5f9c669aac4d9664b94e5fb0c2c93b988d338e92b795949149baa5b8d262cab6a75257510e7639a672cf55b0b))))
(br 139
(k 8 14 0x31d0d21a9d13a5127a31d4e7b8f74f53a8119e31c818a238a74b224f4735c5fcaeba4a82764e9bb3dca27485408951444aa0493810c72fcb3539ee628a7274c5618bf256c54f4f773869a9cf70816ba5672a756e2dc72ab445b5c93a4a49f0249ebaa2d1d9e6114e34cbf4e85ba9e8e27461628ab2dcdb7b8e52550d10d4e944166ba7292a869845a93a7167ce44f53a5398a29cf7126c56d89d3dc6d966c5738ae9646d9372cd247ba043ab959e91)
(br 115
(k 8 15 0x2143d1155d25467b946293a216ba4a9ca5118e4e99a7113a42a042c92a8689d7289d2884eb1d02491464b93a3a8a3275ae334164cd22dee99bac53a5c5fa76562cc7ba7ac72ddca33ca75698458d372768e435ae2747bd4e5631ccf72885574954344e8ba42b94a235cad1d65905975d749507bd954595c3467b94c23949d3883ddd6610f49790e9d215035101d5cab36795d5250d5f99a3ac8122c759eedb06b9dd5349db645cac95acd8a911034e9c6494c5638c722849d8ac70746399a62916ba12e61274912574586851a5ecf28a67b1dcb39)
(k 8 13 0x41c5aa9286b5cb28d7a8dc45953d8da4ee54e415f1b9ea9c72a569cb8c93ccc41d279c922c51ae9595a38dca41cf738c922153b2bea217ea7315223dca738cc59c8af1eaae9ae31d5a5f5751d483d949d72984ab8ad3967657d4457549205b646d37778932bc9d1d5ca9120e7bce59f2f0bf718c73354e6283293a592047a95e81d1c3f99a51d8e57ab41d49d599811674b167039d881ace8a13b3b40e4e0e7073dd2740d5ee50ad6395d255663dd3b49d4572a07396790714777a264e60ecf20e49dca2be8e254e59c94795b8cae92a86902a71ca40a1a9d3158723))))))))
(br 172
(br 108
(br 152
(k 8 14 0x2d29bd4c4ac042e4f649c512453b4f9612e5870f0caa4ab3394efa9c4c40d4e9289d2e586176559722acbbbe899a9c0e3e13a59b0cbcb2abaa652589855c0c92c3c61a4b1379cbca3a765ac6393b59b0d25979474063ee70b915d59dce2f6b59776761b1c27d7273bbe1e1534cb3c2bd2763966c3898a727c5598e574a95caa6cf176a992529d722652563b9c4e8a7558ab4ed7232abadc421f954caea9563b0e072326e7184c922b3a988b1d46927d0f09987914229058e13f1f49e7e54cc718e69069d4d665ed2363a6453e06914a96b4b46194fba94f62c7c5998e2458b271765c8a7ae473a456663c9692194773d4e32926567fa929e4ce3433cfa2e8d23d09d38cfa32d233dc99df54d4950a2e8c52dcca411164c87a511762648b59a45530b)
(br 72
(br 133
(k 7 10 0xa9acc41f231708238d61599618ba041dd866297630cbb8189d34d8158567490f7c8ac2a922e928cf16593a4b6164693091c6a9a2e54a0e396262548bd2492aa63e45d1341c9f9078ba048ba6e83d242ce2ea9186e5b0aa32d)
(k 8 15 0x21f3f25ae53bc27d6703202102bbbb8c0cf52522561406a620649696b32ec599776508f59d4cae1dcaf2ed3e2bcad4253946c5c16629849092e280cf4819dd4f2bc59ab53220687accaf53cbc5cc4fc8c2ed3f378b8bb2cc4faa697c5e3e2bca8aee1e45e2645cc88c48bd245856644d8a5da048b92fc8ac2a9928cb2ccbb24f0f1164cc4e5a12f6c62e952068baa420d7672f32064e5254b61e8990744d0f21ef39793b4bd3347cb091666d7c4787340d3aa9879d864e97c3c83c242ad454ace487a7634e268f93b83cb455b02b09452ad81ae96360489d8503258b84b5251cc9d8789583c5c96b94515664f8ab5154e9c88192c0e46c311f6182c33b22d2b175d897a3e93aec8ba4e1dcb38fb0e9217661c1d37045c5d76629871f9692f4ed17605610694595e2cc511e722a8d7481a2e30349585668192883aa672e7))
(br 128
(k 8 14 0x42d9e73cbc42d9e738a1b9ecb27133614c5be9334deeb1f0cb3dd139993744e5e1970b0815d8c72cd86e78fd1479867b0c4ed862ce0679c5c8b9e7139784dde62c2a9c3cb08d72ce8b5f2066bdcd86176d72cd6f1744e6613b51e1ee71ce4cd6e0fe63883204c727d3ad713b40932b361c5c2049555ac289bce4e206c3093c5c61c0cd7670c32298322e7b0c74de06a7408c34cacc63aa29fd0e473d06b47cd73162e39cf34486296e61c5d3208aa28c34e9124cc5c39cb78b987237284cc5c51532cf07d8b9124cbcd2b39)
(br 64
(br 146
(k 8 12 0x3dcc740c7bbbc3de2eb9077bcc8a32a2479a7a45cf339d0e66d2442d0e5259a3348590c55b18ef1e7177b949848f48b9dec89173ce9240d2345cf3449d42bb0b3523ac8ce76382ae86a2a670b15729d9e79cbc878b979c8e0648ce73cddf51246738c71aeb3166e721ef3a4873b1c739e6b3a98f3779671de54a92c51e6b321ed710f526963990b3cd524b879a1d135dea47b8c339cf3ca8f7c28f4a3927d78caaba92cc9d62f61)
(br 150
(k 7 12 0x49d0f0b332c8f678bb5949f1a677d4d6e44d871721e54d77230bb30e2e22f3d41e46e70f54dc5991f3d8b98b23cb389bcc8f8f333e2639e0e22f3d1e713b08e70b3caa3e83a27175c9171c6e71ea87bce93710c3919e61770f738e554e1751)
(k 8 14 0x53c3d1f0c387d44396a29394741e3ee717149ca8cbe1e58626f315d53d169993240d4e13f0344de64cca741c59c0dce2ece520643cbb396a2412a23594689ae49fd85872328ac295dca92fc7a9a575ea4fd0f0872ce8a9fc7caec8c1acf759a9b335ca925cc50c79ace8a10e7bae6bb2313a7bc9c79ae33321e2dce73cd12a48d31ce875ccdf0235cbb3945d96e32c952ed870f21ef316e276e7619e61e6dba66afb943cdca7be976239f2b2718634ccb30e1ea397679c8c9f96e799cf37b0c5c9ba2691899a6f179e8e72c345449331cf2726628ee742e3e6164f811de276a3b9e3e97dc69309)))
(k 6 9 0x84c2c81a7a9cbcc40cef92a3ee71239ea5a43d234e52d5cdc439d8e77a065c92f30c81a5e9db9c89bce7a48cf339e735d0619e7139c844c8e7a29e892665ae5)))))
(br 92
(br 152
(br 133
(k 7 13 0x3132b0d12d92a66a90c35fae64b6c2a7c840e32cc0f3a40c4da9f21ca8b7c86eb5112d90933a49031c50d2a72ad28a952490a923ce077517e13ca73be54a78ca3b9c7250ca40d7e7194479861c0eea1de4a712c97347d034b49da3e81a5b750cf21f2a21efb2525a20696e564b0d24b4910a748694d9089faa50d34881434a9968b9a9f2120692c520640f2a25b99315022d49fccd533d)
(k 8 12 0x81d4440e1e89a3e9d4f4a885dc0d494edd4c52a244d3a62c949993d818e340e5e24375394c521e8fcf676e721a89881d75210e334d02e533b7520725a8949629032ae43e768f927818c447ee254aea72a4a5132a40e4a714e8e547c72c3d139ebcc43c81c9575a8903153a50bf21e0775207254e98a31cef147cac0e7a43c72b8c8fbbc5d4e5a893b2653a628a3a72994ccc53967b0361872c0c72d44c51ca8c89929e073d7384cd7669d444953e9790327d2f5f92f69a7486b1481cf5e723))
(br 144
(br 98
(k 6 9 0x8cccd031868c9514ce073b1ae6794733e932f13b8f8bb99913678791f4c0a5a71205865bc5c38902419762ee5b230e7a38411c4816b8a31c4814f8ab30d770b)
(br 168
(k 7 12 0x14e61c0c2ee0e2ee060ef5dccceb40e8e47cf740e76e70f24489f3890226681dc90a86957899331a67a90b2f267474ee06f313b17703679e64350341dcf2316f8f9ce436768193b44d0765473a06cac94e54299539525dc9953965b0b)
(br 68
(k 7 10 0x34c34857a99034693e2ec53c0e5e5e49d40e46cf22e45d0d9d86bc5c6bcedd62ee4651c6bcce06e728e40e3e45d0399840cbd5340da62d48b2750d44c5391703678f745c8f9eea72daba93a8ba07336bbcc5d93e729e63cc9f394aa3cc38a7cd7394d627cc714ea796a81b5c5da06d3a38bb3cc458fed73950250ca1c1c96c4c5dc7d5b0b)
(k 8 18 0x51c43c2d2311f42cbb6190b3ddce5bc5c2fc773e90a0f4b5154caf30ee2d4ca1551a2d50acf12549839a4c859ce7f3e83ce4a93328772cca39aec722e79b950a31cd3468c4738e740f1a9692d5a8abd8cf74fd2d429c4bb93e32b25a995b13b67977471034ef0a2edea4edca41eda41e9a96ccc92c7d8623ec35b8c29ea72ccd472324ce2e81cedce4ec870caa5b3347d864cd6f171864ec9d99c855d8bb4ee06cf978e7103a39decf1764650799b0e4617e6199e9f186bb2764399e45d3b6193b21d6ed73961642c0add4c2aea72a4a47d3743525dcb02429eb5f21a8fa4ac090a7aa0c4960685ccc85913654e53d42aae661a8f25af91340eea15481d1cc34193747e66311257a8499e4771ecd23d4ca362e53d491e54beb2b254290442d869991347f2a23f337a8a3c2d3310642ebe99df45496795929c5e69d))))
(k 8 16 0x15d434e561c8cc2aba8686f175cae71de81aba869caf30f3548f33c95d4b47399ea925b699e9170cf35c7a2ab9c679aef31ca3de8e21eb319f3721cf78b963394a9919173bce55a5e73d1e62ab1702152890f3548f33cb16c231cef10a8199f231ee728bb25c7a31cf242b9c9d8ef8f9ce10e518f479818797a90342bcea2810f39e8799ce40e155da88a9214cf3cd65b0867c8ccaa9e99a4a3c8c742b9c92bcc998cf8ba4a86a74918a9998792a64a214792a72b3db8830e468b9e75d569c4928cf979257993f24b03918bea8b1f4347bc962e31d1711763b9c47e5e91869c962ecf22ef39e9233cc31da55163e9187992b9c494b286b3d8a31d3f13db889724acf3cd5317b091f1034ea7a31d3f2ca92c0d9f23246e720686bcc8f8c2c3d0d739032cc4958e59a06cf206e791903434b3799c6a339)))
(br 128
(br 76
(br 152
(k 6 10 0x17181c8d130f591ada40cc72567b9918e6d893e561b8d23e47d9d3d5024add421503408819e52abad447a92a86ce46d86198b0336d0243d1fa4a1a91)
(br 156
(k 8 13 0x45c8b91f73b1c1672f47e4631caf2762ec311739d8e1e4939a53ac5087b6e5e2cc99b6cbec0e465ac9b98a31eca2fd07a2b6e2e4dccf3cd3311359a0630d8f2316663c9c63c7cbfa4e276a62be8a2dcb52be6e2dd8f17c29642dacf30e5e39e4e15b4de12b5b3c89b0e4636c48d375796acf2dc89a86a7b0e2ee527a6670a45cf3a2917728cf246db18e57c5cf33ca54738eb18b3b938af3cccf47d2724ee52d661d165e26edb0973baa6f316a48b0e2f0d)
(br 158
(k 7 11 0x2bcc331c898c730ce76f19e5f98e8510f6d8bf8b90b44d8e970792462e89c0c7990f97863d146bcfe2f3722eb7b0210397c3c4e96f55aa6a2c5d13619132064bc5d7f3310a8198e1eb035f8b31cc5449129d1e29ece59c0d87232068b91ea18852bd666b96715eb338c39daf456188bacd7e35ca299f2f39c81c8c6bc5d8f27)
(br 134
(k 6 10 0x29642c8d2f54493885c9dca42449e5f99b2d244b87917e852463e2bdaf1eca71b661c244e90b9917e61a465e2d70b45c85a2f992464f45)
(k 8 16 0x13bb28dba296522e1433cc391b94a2927515ca951022fefaa689fc8c73c9d8e2fa9b98ee73cd3a16acf24ec32fdc61cf2755d853146db946d8af4a9ca690e6718c738e922066521503650e3729036dde8e333cdb133619b717102f312a47cf55950323ba8599cb3b0b75993361c5c99b6c4092af3a29e48182ccc7b2cbd9e1cc91c0c97215ce4ec5965e918f440aca79215b609d214b240c0de75119e9f8f3818c333e2e38db640cdb2068b9b659a483ad664bb1481b0d0225eb31173a88f514bac372a4424f2338cbf7392320f17618b345c97b948ba059e0f64294e48cbd336d90b45c759b72f25e8fd342cdce8b9b77d0c342e4e8fd969219e89cbd1729245e6e99a3f6f17f4b1b61cc5d3de2e972168b09)))))
(br 72
(br 132
(k 8 13 0x13f21d2f51d17272a6a8a4fd39a5967a19171164f9671f293272325a96655c86765353991b2c24eb3486762cce51cf219193b44e5e2cc47cb39daed138bb3c1672f25e7292747d6690cedce4850d91848d43b3a1e4592f0a63bc84959db9c5dc1e2ec327646429987131765f90761c3e5e1ca4ac644ece6a593b5d90b2112b39918c310aaf1ee9727239a743890d4ed0f42aee2edb156b0961a693b5e561be897accdb186e531497dd4619774d1668fa5f65a4917167279e9134dd2f47e8b0b)
(br 90
(k 7 12 0xe5a98f329ec34e8e79b8f330e1a1ce85a2ce5448cb33c818831dd0239b0cf3212468ba1645de64bd3709d8ba46c322e91bccf2395133d0e397a1648d862be9ddf50d73891b0c65986e73ccc43ce063ce7e4dc61a762e30e1a43485605a590ce41769f8b8e39792113f49205e64852f48c4e956b0c5d8719)
(br 20
(k 8 15 0x4e99b1736c27e4e0f6c59ac4e95e8f35e2f3d21f310aa38c8f168a323cca30cf34e9171c62d1c77d117619176d91779a767236ca38978bb9c4ce068b9b6f30799cf1f4de2e45db739a28f314edb13aa2b0e7a43c53d37c2adb170f3819136d8af8bcf436efab68276072343f2abacc73236ccf2ca45e8ae71c6f31b62ee2f3d2eb31a49646d8e728af38188b30d660cb459eebb06979a762e1b62762ec322ebb9e8c51869f36c71ace628117e246cb7388b678a287b2b48f99c5ca1c8d2f61845db6bf2160f64795b338b91791b0e7a1872339e62e510b3cd4e36c8fbcd0b458b2d246d9e74518aa2ce62e4c545039c2a8b390e21e6530fc79a8c8f32897d141cb946a18d172a965870d)
(br 188
(k 8 13 0x247034fc97b6c46a7e93aa69b8e730d3b170f339e066d855abcbb8ba5430e4632ccf266c38bb9436ce79b917a995622c5a30c7349cbb4e89d1e7190bb2f9163a9a6c225e9d2ad53b68ab4cd3714e61cbc4655645e6fa512fa3a8645e6f951378bb96fb2114e45986a4a9a1872fa2879a9c8b137a2a93173c879a9c8b28aa4c5c2be5ec32cc344e91fa492a6561a7297d274be93b491769518b0d394d22550d2dba513b75394b331)
(br 202
(k 8 12 0x12743d1718693a1e1cc9d8be6457ac287a4e2ecaf5862e9502ce06c3918c29a4598ba049b97d6149bb0b812fac29c1b68c53a54d370af47d8461976811035f9769d34861a045f9cc398f393a069d1a4f229cab2bc4eaed132126e22c79a9ca7a8ea1a5e4bcb2c390893a9c93a6f1725ec3a2c348f97d9092a869ca1cb531869d43462ce8952fa1553b2139461b1b0d348798df3310d5da2c9b8f34e9c686a9c42d033cd3aa99c649d0f86b0cb33111e71afa39cf3a28a730c5dc5c4cdb69f8b1aee2f852a69fa07ad409173cc2c912e71b65862f810af6d94520606694a961102b0dd442db454c3254cb211e55b9cdb349675cc3991f61c0df64208f73b2c8bb3c2ccab23ea671881d4ce340ac2a2b0dcb19)
(k 6 11 0x1614dc739b77d08b93dd49be944f88f73927bab4a891ae49eead298a791569b98a3ceead29b90aa2e9a52a36c275866dc5c71bce9232cbb31503190c39098a4dd27a2c34694d331))))))
(br 68
(br 121
(k 7 12 0xbf0a399b6c5d97f0312748e0648db62fcaf2d449ecebb3362f3d1966b9172c92b390caab92716e5f9764519a2057795998bb3362e1765fa74af538af2ec57b2cfa17519f7da98f685a2c54d966799a5f46bdd6927aa056b2114e5369e48ed65362e2d4a75372aa2acb0d)
(br 133
(k 7 14 0x12f167b2c9c5958f1f25e8fd141771716b0f9785b96a5d99b1744e6623c9bb5e4e11ea74ccb591cf4206abc5aa6b78bbb093b50c2fd3ab08d2a49ac5b9544ed766599a5cd5fa48ab34a0422ab6da266ab2676f2669fa7761a685dcec8ba9c9dc24a1b02a4ad4a18cd16b49605af33bec849d94e2d69eb59ca154691739de072aa48bba688b29e8b0d)
(br 115
(k 7 11 0x81c846599e55c9d1f17e6390e31cbf35ebe2fcc7a699f2f2329e857ad64215b091f4a71ca3b902b5438868e5286dbb98c7a3c24f5a6c8c91a421034f29d332dc90a06b56b886d3caf206b5678db1535d96a55c85973b196819b640cdb32cd61b70d26f6747caa1b6bf15663b2ee627a2db3b22e42bb27ab531d024e55b17)
(k 8 13 0x7d2d43e96b131394356ae30a7ce5215ac0c2ecab54d3f639194f5ca23d194e6063dd039094d86c8c234b1cbc9f48d762ed9627c58d5f0735e2631c4291eab516062c6bb20e49cbb6bc4d230bb6b9ef335bc5c5d8cf2ed0743ca659c57a3d432270d14a664654e2bcb7242bb3e8a70fa53cbc2ee273322681c86764850d2327d27e8693b50e422ca45d9c8f50e73092428690da788184a9c3eacf339189ba46af274cd0faab921c2921ba9eaa29a432d5e569765157e7b19a2ec7916e9d3375a8d13b5d937cf8cd18e66adc53afee6276aba06bb4094323d5b2f28a4353d9b872cde721cb3927f3d91d962edb))))
(br 132
(k 8 15 0x1132ae7a90a1955729d214ce76db0c38fa421ed571c6cf136c393855b0ccf31e5e33cc7a3b9c65a2644d335b85da967b8f29393b5d6424fe3ecb31dce14e9084da74b53589d3c92ae71770761853aecc716721177336dc5c5d93750eea39585b29671ceb31437399775185739d70d90897b3c86b0e9b2315bbe97d5d6c223e9d2d499e14f525e9bdd4638cb5dd3497d969226f2f0db8ba27332c29b91e32d67279e844d97334bc65c7e8b0b)
(br 52
(k 8 13 0x72e548b91426d763d1b68527493a9b0d09d8b9179ba4e18f1719b3749c8b3d29eb59873108b758b772861cbd2363822b0ce748cf34e8c71236598663891b2ccd31f166b18f4318663b5e7a186c739479a766245c8b3161a791764359a40cbbba8cdd286b19a7f1866598e2ca74bb127459efa53d41653a3f96d5db948a22e9d25c7592e22f27215ae67adc29c9b4eb0c61b348ba46c713a4299a26c351647abbca8c739416f27188b24fd2f47c5da4e818c4739e66d914799b659ca873b0dca25d037aa74fb21)
(br 44
(k 8 14 0x2d65ecf14e228f540c7a29d0adb33a22c7a29d0a21d3ae71b6f31ce798b50f473a762e0f7395858b8f6ca3cd0b690ee538a33acc7599495958a13c63db47b29f2a25c61a74e5186c722891b3cf35a9e499a2693872c0d653d64642cdb2ee2e22ed730cc719e739e631c8ab3033d5c7b5990653ad4f248ce73cd453944594e5aa14f5a88819cf2722e5aa14859378bd96d33d29e719ea4feea48dca1c79d216d22cca713a39d8e72b0c859ceb53ccc472a9aa2aa245c45b14b53cc343ceea32b7d98877714e58684ea6f7d1870d2fa35e1b9518e4fe1ab5c28c51f445cf3ba937c2ad692694e50bb8b88f458c753e5463a1ab54289d0f3a4ad43cd6a4edd40f4854798e1e6b54edb5eb21)
(br 140
(k 8 15 0xd767435d6e5994f638c738c99a5e91dd432ef54561965628a4c9b82728a331ce5ba975de8b1e95ea5d50f58c72d16ca42e5431dce6d9e6274e331d861cac318ee736cf3a29146793d79ad481847d6b2f678c1ada53cedb64bd232074773867c0cdb79d4449d865aad647d7524f7d5b62e07ae716a1cf3772b0b17b2831e2ee73cd0b6918e18a9731d492a96a29cb55350a5245d9863d206b6ad45aa9a851c8452d42296af518e5aa14f321)
(k 8 16 0x73ad4c344ca998e2ccd733440d3ac399863ace6f1722e798c7a191709d9cf1740d3a51b0cb0a6eb531dae18f1739cf310f6598e4521e89ad5672708bb0cd631e86274c713a639148baa663a06b559c8c2ccc5998b3315161b69d3946db1d4e24679a74e3149859ce91b1d8616e61c2c61c8c91b9d6b3129631cc5398c73160619761534b0df58509d61895638c440c976198ef518e85ca8c73142889d31e2e79b0c8a1943111f52c73c2d2439bd439a065854993dd439d03a48e740dea39d0b6d5ac842754e29d1626f455262e13b175984ba9d1722e4b9d68b628cf0f390e5490b956b0d))))))))
(br 132
(br 72
(br 133
(k 7 12 0x4954521e8b90f599b7490cb27d0f3592ea927a2ae9245ce766d0fa2d749ea8a953948b9436d8569870f5989faccdb1965da269bc5d022245d9673d3155243c9bc5d2a0b39ec9dcb611b672d44396c28f873a3c9d2ae4b21)
(br 115
(k 8 16 0x12d49486d84a2a4b914847b8be4dd45be937b3c5c5d923678b3c7d872f24a33e4251525b0d1c8b82c8e2bb30c2ee768bb2f236528a4968e978e51cb9d1968518665d96321650d30a92c84953890d57495c88e51ca90b3c67a6467d1c8ca433b19e3bcb35dcbc23511866587791741d3f728cb87ccce317ef710738d1f619976f39891acc55b2ca3afc778738f97e71b0e961870d9c8cf32d234bc51e92409cb611ee8fc864e3bd1714620d7365c35491968124b215da74759c66d92145ca8a42db5d890aece3678ad2432332290c5d9689)
(br 109
(k 7 12 0x13310d839078989d87cb45998a2ecef3dd0fc8c9d21232176ab516263de1a4348f29286a761e1d489b1489a1e9db890fa8907436432f28a3a8cb629134e9654e4a1ab74521b2dc8859c4c62c1d4320e87c36c232d0d4e44297745a890790c8c5e4ea5158a267494e82ce5e46aac8f27a44acb45c889d3153d272879ca571ca7b11e4290d348f7650a72ee8e62a7ac32ca4ea7a8db0859aac9d23e4317)
(k 8 11 0xe343c43d533f0e6c8ae2a2b944b60f2113e778b554945728753145da76e243d3f3bce5a88bb1deb529e432f0c51769d8ca921ac8f314a995c6291e59a7c8db08bb32c39d148faac8fc889b95647a245d96675274c590c5c89a0e8791f44c93a0e759a70d21eb314771a9aa2b9521918a49d48691ec52325fa1e75a741dd1941cea23d8a4ed0f9ee44b28ea1e5132fd3a22681254e59e94962d8447847c1cea629074ec862ec3))))
(br 76
(k 7 11 0xef394868e5a9a5e1651961c8c2ae69abcc391a5edb27272a1ec1849274ca43eaee71122cc2c3958e66925464ea1caa3b9c2b69244c2ca39cb179e8e54e88bd258d0b29db892336c6798ee710b3b89d738a7429646da16335ce89a8a0431cc3a38c3465258795a1b65f892cbd9e1d50d205869d24a5152567986c5b8830d662ce5ecf25e3ae8e4349cace46e710f978af39e46db1666dc2ea271)
(br 84
(k 8 13 0x892753d2468baaecf07b44a5a4ee4a45e7adb0d64ba8f0b10b9691742e7b8d04e98b230bb4e98b3b6d93d227655162f3918e5f9256d9454959e12f9cb3d8b7118e5d8bb33c1c92d22b1c694f596e34e54e8456343d3951239c92a4f0b19e43d47638b35dc5e7a18e4519e668f449d17a48cf96e34e508ac69ca9d09f2ed0f19f477392747e1633c9f21ebb51e2e72cf70232cc733ee281216ab883328419946e5a97d4344242c6599a8319e6da169f2769197e65a2e60ca4a5a408e265678a9d0db61571f85aed122dcdb1b77d27697a17850db9999e85e541772f6d8bb85c953a42c1c52665b6d8b21)
(br 64
(k 8 17 0x495270a73dd331b70749d76568db879ca23e93b1ccf3368ee70cf73a9a434c792a5b231566698e3359e49d336d89ed4d655bc5c9dace968579e88728e924f62e6d9cb0b153939479287732c6d98e9f8ee65a5acf918f713da9acab72eedb8b8a4a7b274952d24b4725b2313d6599e4f58f1773871114493343d1d49fa2ead39617611963965e197234bdb65153d858cf31ccb1b677a1b252173d73d443dcbb0d666c5d23678a49a4773d4cb6d94719e1967b33d513dd3329e7633e8e4ce2e91aec67b95ce584a893b250cb929535f49da4c7e1721)
(k 8 12 0x434a3a2671a72a2b9472cbc30669abccb21b57918f555e5edb1dec292a72a1a21b23c190d3290d396aee742c6da161dd171659db6c96b1a9cb9e1a45ce742d2a43463a1a4ab9c197234eeba8692adb12b0ba89c44e91a34ea6979073dcbb13b5d99654da7172ae96a2622def236791721a678a1d7d8f3b15d9db2c9999657547230ab21d7eeb738639534bcea27507470a797a469f067a8f492be5e2766613aef44c86a9e76bb12f4ed7699b95b65e49693b6108ba393e5d95b251562aefab7aa64ec7e1721)))))
(br 144
(br 78
(k 8 13 0xf348d0b18a7ba3e679473dc8b6d8679bca9a2e174f0696054925e9b8bb27c85b5e77b123242ec22de927d0be1451654d2f5bde6ea47cf77a89ba8ecf29ef742f2b1711941d9622e4f5d97e1ae4df2b175b8a398a4df2b1713f234bd9e26f0344db633cc9afab3afc4d866b39169daec8fadde6157b0c4c4b72b3185ccc33e2e33e5e23ecaaeb534bc7b799494b44b533b0985a48f3448e22110aa4a5a4b5331096f1677d27699e15021f4e3a92ae33c8255ca2389661725)
(k 8 14 0x3cd0b0f5328ca9eb7d5744fb262fdd52d29c5c79a2f2510a32ad4998f342cf73e8f30764a4cd172d4bacb479c96c23dd33494b5be8679e7252d61a212164dd955d62e3cd179281d21a595aa445e50dca879c349da3f0bc28f34ed851179b8bb28eb764e6779ba885d1cf31e779928db206f342c81a1785075c5e6e22e99cdd7dc6dd43cccd22eebbcc969252445925611165adf47390d7991340d9e0faa79170d586178519e8588b7bac23dd3741efb9509f6d9e645cf344cebbcc950a17699b6c8fb9cf37a88fa667bb9c47d96f3040e562e3bc81999164ec855aa4acf1026ba770b96a249c93e4b6469794747cf729e7d13b8f9ee8b23e7bc5cb79614093147d075593147d07a992351e6f337389dd3c91a2c7ba0689ccd2513373a5f176d9332c33b27699e04b9a97491759295399cb616c5))
(br 84
(br 152
(k 6 10 0x3ccdb0d73cd329994499a044ec53265b69114f4cde639cf39dcb439646264bad3c7797572ccde69d07120440a152d7393b4b5b73d)
(k 8 15 0xbf133ab97665bcc9d98e71a9abeb0abaa4acf0656dcf46d9252d5e636c48dee25b2891a5abac5d25b8d846b92f48d9e3dc877392535ccf798f70f6411ee2d2347b914638e7678f46596ae51e636cf7738e71e8cb2d5cb614489db6c5d99e7bc5cb1c8c719ce4b4f78ba463d246e51b67392d44cd767dc67a36c43bcc73a4608a4f1ed5779d844edb636ceb35dce3ad3b44de77162a048ba5e33c5f9ec9f4bde62bb1722dce25eb56d849967174bc33676a38b9aba40d8c65aec97b5f222068f38ee248d3b51ec2e721a23d0d38ee63dd1735897996ba4b5024cc4790317103471473bc08399035338ee243440c5ec2f30f348d3b458654c88125a97a3d378bb6d8a27c8d07bb2cbb3493e3dd1b81103712ca51ce5c0ae3230e35a881b8cbc91a5e264b59d95d4b6e24dc55d948d197232a64f91b3bc0b6e7a91))
(br 152
(k 6 10 0x434693d47a93d31676db0a32bc916d89d2bdde2ac6798b5381a1af32a22a3959e98ae70f32b4f2a883490a2cd748190a814352323)
(br 72
(k 8 14 0x13347cc51028695a72c8c3962e45c3a93ae597b3cb290d21b793a8bf1c6c39e8e54353a45d0d62bcc186e33deca33c71e952d5e4ea30c71cbe7a3ccd762b6cb28af1c65152d93a06c32fd3a1dd5349cd713af362b9cae9ca86867c8d173a8cf36cf35bc40aac79b62aeb8e7a0a728e6671b0d6f117679e74b25a8b88b94ec3919cf034e9491034e9c65920673a0497a5b0d62dc477a06869ca54d47186a9b948792d779574b5cb2f6782c903033bce51870d799534ed232ca2167696cbdb605d72b3cbf0b286b34398bf81a74819b6c573d446195d5248126693b6cb33bce51b6779cb4718a61cede64ec9db149d738db13b711ce4f4b35d20469986e59184ed246198a30d3a59186813962f81)
(k 8 17 0x1cb6514b72cb4978abb958723042ced2d97b6c43eda32aae186e59184eb94ad9d872a1503a3b9c40c59c2aba30dca39cc386bcc16e7696a3e4b53b6d861d1cad396461dd031ae85798568c72b6ca969e43d12e81a7463a15ce1e61cc9740dce96a7496ad4798c773a1440ce7caaea92865628ea6942d1d53a69575a48b326c63a9d0a2750d969e492a3e21e89dbc9740e5a47d0b69b887293a4289d2168ee71866b99e628b5a38b521676f318a4e90f3ccd79e8ea31c3d2d43aa149d0093d276d3170ad6393d2758723c0a0431e2ec0aa231c79acd028689d4f448d03811e66da47515a89da5e51cad91d459a1e75d2550d2b473a1a96dc4f271)))))))))
(br 178
(br 128
(br 158
(br 121
(k 6 11 0x30c448525a94436e9e61e2491a729908f449814e5321395a473b91b2449438922e61942693029ca64b3851238b91b509170c2594cdc4466d646527a796d5dc97d3c5d95f4519a5dc9e2f49)
(br 133
(k 8 14 0x2ce63a7f2718f2f33254cb463cac7294f22e30e9e0f4b5214912c83d2d48530a1922e653225a8924e96a5699848a7e246798e49d2b5fa64c4a126954e0449c8935a4ac5dcb732818492d49d2b1176b0832ce4e95c5d536129e10a21473a11a62e45cb522e5a9cba11a589448a72d4c3117c5a3c95d0c958e732cf216f1754acc8d92f4de2ed7409891a4349649f91b4de2e426561e4895aa05436927628b378b861b949f2a4818992d4bb2a5662ed87170c7c5942b38592856709939095ac49ee687dd4424c3b9909afd153f19e618a13496bd0da65e2cc61a865749)
(br 145
(k 7 13 0x143286992874f1664c89fdc56154a329cc5c4c93b6056154a32265615ad179cad4c2899b8902a716612759bde2eb723217e9929719a78a94644796650a8666ce62edb18b27f6728543a794e264a94e56a49e2ee71d696a362cec693863a644fb64b1c6782584c29cb39466e6142d918f193788126546c3)
(br 139
(k 8 15 0x50c5391ab31436597631c5fe0440da447d26063362627d5729d67270bba48b3b4cbca18cd898c71ca57d16073927689cdca7a4e25e9baee7649d96166c732cbf95b9c5d8af5994b50e7233450a86c715ebb2fe561aea1942c728659d145ce92b4c6e5e284b394f35d8e59d76524a966c0c4ed9b7328e35ca1a2a7f1315e5dace6edb25eb394239c8dc0cdb5992724f1924f5f14240da4764e4ab24f6114259b1ee65a4524b65a549c78b531d672715693ce45da372f6bb0c6d8db0db8da0ee6a98db23cd7286262850713b93a36d761893c6c97b3cf71694246dd2502cd31c6b91b6d9277baa566b7)
(k 7 13 0xc32069bc652b49c9f9c616a6194eb38d91b81a86284b350cb39670f18f191671b0abacc50a86c72fe1231c81afe9e9929a3a9221aea1b1c87a06af28d322e66bc3d1b50b0ca4ad284a32a76d8b52565db0ca19d71949dcf2f2cea1952292a9c6d668192f4ac9ba5f1920695a932773903059b3cafb5a122dc50a86bba7852e9ed74bd871b1422048f59a9e35ca12cd870f166b5a9e61c4db73b)))))
(br 156
(br 139
(br 76
(k 7 12 0xc31165bb1cab8c73de8e3dea77d10e7b8823c8c75a95e2d2a6a3e64286479aedb6396a5b8d761b949b97325d4730d8e25c8524497ad7322d4b730dca5912b2fe67b6d8e4bcdb2fd5e18f2f2fd6b4924644d9e11e55afcc76d9e64bd6ea9)
(k 8 13 0x891534798e9b8890525aa87325919a334423352236d4349063b6d1236d42e5066cddb636cf75b84fadccd79aa419a31448479d45d488f336d4212250d270a25c66bcc12f2bbfad2db1277badd522066da24a1728b70f327873af2c22dd8f5717325db72b12b5486bb6cb73cd1236d43490db448a1a4e14818a755d9e2a4a16d96ee510e84898c72bd124dcc72c9835b5572dcc32daa5a5e5f895aacc71168f15f456da245d96ea1728af2ec5bb1c4595e2ad769128aa1a48b69231340c6b883b9ac244d7e32cbf2469bb153695b6c3991e4585faac8f66bcc3284b995566391eb7549a45798e195b24dc452d4244a1bc9a43991e1ad7351db944943992c8e7186439eec0b42d9285ca0ab21d7663d2c5b8a1619e72f16a48afe9251))
(k 8 14 0x41d0f59cbf3dd2d49d1f1274b51f23f6751a967b8c3c1d132a647c3c89cb44c94e61cadb73b0a987a4e2a53b4ae3e39454923534fca2cec4ee26bcad6e320e89a3f03678b391e89244a10895e632879a58930ca7097186c728e0e7b8a32bd992d6a98783c90ac72bc2158e5796461b94a999e84ad6a989a65b72f1b236cc318e2d1137d4c9b92649fa0663b3c4c94ebcb6c146c74cb0cb230bb90e36796b449438919e33c1e922c32ca67326256b2ae56dc709364bcad684a646391ee71424cb6c97ae6519b2c37286297e9916a424d24ed272a6879c7134cb3c5cd473492b56f1231d794cb6d532307191f852c96ba48b513bb596a995484c987851325aaa626264b5e145ad325aaa6464fca2d263ef3))
(br 150
(br 121
(k 7 10 0x16640d166da64890c4538511a516465794c899b8889103a892299cc9645097162440d4b5195e30d2f794c8b72ed130d13bc48bb348378bb2dd16692eac8e269e4345fd3d6b0af67a2d3b27eb5a9eb74c93b40c9da1691a3f3f4ad6aa9)
(br 145
(k 7 12 0x2d4a72dc5a8afa7871a1b795864e38c59d4c9fa8ec743612435039db3c5f93f28e40b1e1218a9975845a1ccf18a5fa664e584e39db9c286bb40942bc8b0a57892869f9ac9da877351c5d94363a046257351c81849174f548cf2fcc08bfa8d3ca7227794cb6c14bd494bb0a061231d71332bcb94cca128143532296899468154d2b395b2c3)
(k 8 15 0x21f6720e95a1edb24ef723e93afc8fa4e84d2c4c96a50d862f30d8d8b530dc65e569818b33ac86b8c30e1a93c0dce042aa6268da1a43551466d654519a7a6420579348818c88143532c3206266368ca9c63a0e86863aa56f2ee2659d5b87c25b72f0c359d4621ac33165e7ba9620eb3a8d4b3dc54d669fa0686cbd9e0c530d32146c32574f40c645390f61943690c34c94230c95a86b4ac2bb40c2444d161670f44e124dd1944d1b2bc41aec479aeb7a7aa5b73b1466da265441e58e6c8cf2ddca184912c91f44c31e7f275484db14b30973c952b728ea5afe1b794c8892d61650dbca654e081b4a24c0859bca64bc9ae2de269daa56a0a3408d3692ce95b6415b797290286a65862244cb325930a157adb0a04b098e6d9619f8db95aa6130b)))
(br 134
(k 8 16 0xd4a66e3090e7286138912f5861212f4ccfef22a48942713b10d2c4a126250944e04798d4af34f97863d3cc395834b1240d3e6f6930225699cc839e8e8bc9c27e578cf8da3e93a66e62a6972f15245da959c8b24eb74ccdef222fa11a4b890b34a8445d6e334d245d528122e79879a9c6d9e63cc7317d08c72fcb73490289b486dcac36e564aee33b1b63090a40867a26d2bccbe134508da3f3b849694268b5122e29667d3c48c3d0b3cc4494b3369f1f1b68fc5e76145b5c2c4c94ef317f1f296b38af5f8799a48166c5e6e4249d8c3ad73b5de1e39e136f0af40cc7afa6e42ccf3cee630c6194ecf39e1f45326adb0e30dca84d2c17f1730e8a33ce7849712069f6914e42cf38bcfe5e38ca394f97b9c4bd4b4c85fadcc3a7c2c33cb730dae73c5e4f49)
(br 132
(k 8 14 0xc7739874351c6dcec31dce2365598e9918e816dcbc2646da05852f2a9978a8ad2db9dd34878b33159e858db8b94b3353f8f82a4af584ab2c6c76dc5c27ec76d97f0b958a58cb5197f0b0cb2ecc3a597ee793859a7617e8faac53b1e16cf0a74ac49986bf2ceb38d91b558b9a4ca3142c350d8e43ea6db12755893b0c5196ebba998ee797d242c659e9c2057663a2469c896da0eb730c45c40a1c996dc2e5633d0b45c73c7c8589f2bd3f6dcae7613b95a9ea1aa2cc952322bcaa4d48b3c8a66e218e5fc6c8397e59c3ca1c5e92db2f262ace8f90ba79072e6a7c2e92cf186878eb8fb9e5f45)
(k 8 13 0x184a7b641e4916da2e8129e58d578baa4979b24dca7a2f2f54861c8cb8c5d037525e53cb88d31754830e76db16e61c5d0369186a79373977213b91b0c63d3ee24ad030a7b6e5e36e565916a52d3b4ad87850a5b3e5e30e46e54c90327630cbb2ccc797b3c97887b0d6b53e76db1436193bb5937a7b9d035125651c4caa5e61ceb48dbcca046db94084896daa4448f71efc140889976cf30cb7728cf3ccb754c9c44d99408e733cb7728af3cce733cb754cde2e6446d9698bb942dcdb8baa6774510fb598626f4b5a462d469e51dce2973b2d4c326f6b27636cbf52e6e93d3de646d4b2769392752d863cd6b870bb6dad2a88c7a58f393d3c54676738a7c6d9f6b978bf14352ce7639635d95edb28aa597f2b0bb2bdb6a5ceca5cbca5a5e5fc9e2f49))))))
(br 132
(br 133
(br 168
(k 5 6 0x36c63caca9a57850aba1a5f5d23ea196f16e972ee574525e18f2f4fe3e18edb2fe5749)
(br 176
(k 7 10 0xdb276a3d4c9dcac2ed470c7afcaf3251c998c793c3c5bcad5228e87c9c87a4f3327f2b72cf427aa1c3cbb27a9da7ea1cad020b39ea870f27aa1aec5596f2b54cb48784ce7b0f51d5227b33728bb1b6a9396574508dcf66643d47929470bf48bd456e1ea3cf64e2be8128c30cb787a7f3d2fe5749)
(k 8 14 0x4eca1b6c9d8dbd699b2b23e1c438aa4a9a261e38d53a588da24b9b4cf451e56c2838aa495ae463a267b2d1639e9ca4ad256b42ed0f31671cae7b5d12f4ac699eb96d212bc2cf443cb336cafcae7b5d1274bd2b9eb971247c6dc94639666d843d6e6db4c422cd1b4cd2fd49274bdcb3d16e659c62ae5e264876dcae9236c55caca99b6959872b634a578530f992c9251671f49d2bae9274adcb3d3321b73d40cb702051cc9532ace3ae8e354ce713228adcab72cf46cadea59764b92f48cbe899b4caebaccd152d1123e91a2e92f1873d2890f0c36dcad3349c8a84728e7a48a2aa55d3944ae8a51495cb495cf5521873d72e248b9ce47d2bdc89d2ac2e8e447d17679ce51d08549b70f3952b4cd272291)))
(br 145
(br 168
(k 7 12 0x13951459cfc464892e672a2b1c978999ca8ae510243d325cc342fccf8792b25ec7838639c45da754d3354b2fdc62fd2f75b0ca188ca3ea1d4d662873951497c658355d8e51497c65ca50d3f5161ae707739ccb40872a1a5922444a043b8f7579ce714c90d0f792a8a81265424e433ee6448f751c645dd1522db)
(br 176
(k 7 11 0x891c4a28c51b32d4954d515222ed2b11473986715cdc4314cf39ee233cd251c7396ebb43d2b30889b3ce748aa43490f2dce754844cd2b8b0c51ee2e74886928e619cf8950c344fdce19b3f67866cfd8651c5b99e61c369a2ed3322651b0c83a1acf0cf3fb9c7385f152c7e48246199e79226958c3a1dd65a1ee5f31c549e495dd68a81)
(k 8 13 0x1eb3918496a4a9d27292b148fa322764acf23e4e632e718a2333913b255159e18ee341d8625ea5b0c41afccd73a6451d1b638e734d0761863d5c6534d9eb925ea1a1a18666a6461ae64a256b94950d96a8a8117628e32153855e6723530d5e65a5e68a28a92de44ea8a929c51967945494a2a5a92de4c2a9aa2a5a929c471abaa6a4b196194549486925d68cb3cde454e7296a8a929c492c65ce9115253cb9b9c9592b4cb0e8a2e64cb6cc3968e725659b0cb99ce2970d6195367af21b6a9c4cb47b976146db34d8632cbb7388bd749fb9473a268caa59f454883950dc4d152d50e447399e0c3c2ce52d4953233d724ed434ac50d8e95dd444b354d24ad4cb5020bb4cdb661c94c29cb391b661cb54381)))
(br 139
(br 72
(k 8 13 0x628d34910a1c8bb314f616cf52750d2a4d240d845f83dccd9643c3b6357623c9d5158b710ae5261a47a8a46e446c8f747d962e3333dd1f5fb9c868e2436325cd3fbc93b59d0f36c9fd2cbfa4846cd3495091328ae513fa2a5b0d0ee46a4ea588de7cb54fe7a5fd242edb69ea263ca06c252d2f2fd5323cab33e1da7f45372d09333d14554d4b4fe1b2dc8b0c9c9398c9535151ba48cb25a8d9ac215022169254acc7b9b65fa3ca4952c5b092d52459a3eab292ae95247ce655d1452545b88db4ca3f22cf)
(br 80
(k 7 13 0x46d0d1de570bb3350b2f21a30a5a96d63a490db092dc09a452539604d24e65e990895da041cb3db48313967234d6736c95cbc40cf69221f3d10286cb539c092d0b272cf49e92f234a24cd27225250d11a511a4395499e8f281b0adc8999a5250d3490f4e53240834902db3acef1d895d253927a96e4561b99619fb0c102bb27e7a5868a0a240aec9994f0f58e923945126672e7)
(k 8 13 0x36f0acece473cb5451b667aa431586678cf51e7630ccf51eceb905dcb6e2c2a9218b736353f1ee5db9cc1aaecf176b75490f3bccf2ae53b9cb71ce5b944a4a1a694492d0e7729522ed2ba4e841cf339ca5a95dc57219f711394b5b6690d2892e2b938d844bc8736e924b42dc6b979b643d26ea276a3a9b191b3491b2b93c99a054b6ccdd388fb3cb73784399ae723eb736d133d1992a67b2dc092d25636c87a48892a65b751b25c9e433d12b98679b2549726bb38e5478e7a189f4acbb59cf6c281)))
(br 151
(k 8 16 0x96a72c51764e58aa91ee54a042fe667b863214a31747118475275764e54929345628c51573d2a6559522869ddc4992ae1b2d06767e1f45c8a4456d7646ca79e93999881435ee5e5636293d3149927b89c8a848c8f72c902388e52647120512624991ee815090f236558a34c9031948d4451525a3887c9539515524e5252cf475c8a96150d5152d0ea4ec944fa8e6da0e87d2502524968b392a93532276f514a4c6c9ea5aa48db5bd1e4b45dd253a47d561331347e8b91488ef30b2523e4651f46ddf49266a9d9c63a36a2d3ea2cf0b996a8a31cd92a50f51e9236c2ee7699a36b92368faa4e2364779671f0b399a36cf23ebf11b4375a526eabb13347cbf186cf10fd0ae2bba485dc34a996a8b914892551472cf43bcc7a690e59d248fce4a290f9ee45421d71943cdb23e4ecdb8ca36ef306abb1c8ca1e244a78facea2e7)
(br 115
(k 8 14 0x10d274b327cb19538791f49dcb3d21f2d08daed0fa4a8a968cd23e8daa47bae4e37121e7baae538b9b8b121275da1f494f5451762261f2d4092d5157138d842054e8c8bb8dd4430ccd53a4a156a2aee3660c869ed5793a8493a5a6c849d66a33dd9e2970d2d454aac28e3e93acd9623f4b28d86911494f64e8f8e512747e7a31e5a81c094519b492368f90f46d1f549074cd1b5c9c46187ba0d7647d7e91b890d3dd0f27699c6c6d97e7bc645361a9f8db30d992469327b09191b663c6ca597e66c7ea347)
(k 8 14 0x87e0d57087a74877bcac778d28911b4acb23bc9944d4461b024cd2ba8887e0c87d5c7bcaca4a337123381548cd534a1cf4ba99a23d439ed8438e575144a04638d23158640919a88b0a05514493927a2249dc0a049290f9ca5b71549c4516365f54b43e4e43e56968a91970d348bb30c87b2d0225aa9c4843e9258549a2c6ca6a731921e41e272d0a34fcbb3de1f2bb892b24e95cf54513e188c327e1a27d532dc8841e92a2c6c4e60e77c647bcaea291083d24b0d153d8d90d13d7b98b0f958ef266f79283b27b6f1f543938c2a0440881c08abc4c365aa1))))))
(br 156
(br 92
(k 8 12 0x277334f4c51c683c8c4ee2e4949dcce32e70d78c9458b89931626f312f48e064bd236391f9f889d9cb1c948c9133dcc23dd3a62cee2ecf0e653913678229cb7152586394515c4b8c65077388991341c8b712a646394b31cab8a931744de6187233cc33cf354861945ca5153bb8c5ce36123e2771928e18f2f3de771f7390344c9fa06cf39e462561c5cb7107159a649da468fc0c4fd6695c4de7511ce34cf389895a47712642cd491ac799e91f4ae5e89b0c728a235d13b88e5348c54cbcc53a3e6293d25f2b7bade2ea1)
(k 8 14 0xc723e679847913b67ad4638c32ccc772a744796f4e92b36dc638c59ae89da4895a2e9d0c24ad3a62e170291166638879ee488f738cbdb60ebb1cbc31e5e6dcedce22675d4d2f2a671cede61866dc4c7398628922eb91d446593d6d9ce13b134ed9e1a48931448d9f3d1562e98a9edc5222665268e9dbcc44d9e629ef170978bb9c7bc8ca39ce9da463dc73b32c1adaabb3e2e7125a45dee4498a91b0aa4899ee3dd9e2e259c4d3d6187bcedce28b1743d137989da8b712a64643ca28bb89c5c4bd133362e46646c311345d3aa2b3c8cb9c1762e19f1754917a4d8434917b892b19f1754e052239c79c3c79c4c5e4310d397d24e5d08cd07549395814c8b0cac6399aa2cf45b9e713b8c5d422450f13b59c4c8cb9c678918c8913ce272f0cf0e54e966c389c8ea2d9))
(br 140
(br 72
(br 84
(k 7 12 0x1ee5f9a499133451332d0992065ae72764f437a664cd1646246468bb3d2fcf78bb3c6289db165a13240c5c27d8b3b9eb6c23772315ce1bc8bee59e28a4be7acf1b6195cec54c8a4a5ae70db44e2e97a46cf40e4428eb7a3ce36293d2a6c56d91753c8bc4c5363622eb39e9b238d8b3b67838d8b4d17599d25cf710c5b88d222ec56d92551d4d1b73b48c174d24f91b176787b984c52677128a96a05cf61)
(br 76
(k 8 16 0x29c9d4f48ba471f246e311e2ca92525454b61abf1b679b4c35d0f6d949435e6274f773b1443c59ae855cbc91a2f4525e8bcb5ca1b72f48c6bc5d023cc729de43db72f45e92cf13347cab46c9da26e3618e30db9e89d969648bd257e4cc91a5f1b2768992345e9f6f20499a374914f99a9ba522e52c8bb5d4f44e7a45e9a92dd429edb97a4a9ed7446e76206272d6784e965491b68112381a2f6f276e3629495749d92f6197f2d86dc479a468ba4a45e5a2470336d17494799cf2dc28e727b2345c7393d91a2e59ae8cf246c3091cf4db28d87451872d72861c8c61c5d03810f74edce39cc328a899d7532273b79877bcca493b2adca77b3c53d9e24ce762b6e5e2fc6db14b9a4a51b0c8189d1747572b3e4751)
(k 7 10 0xad2ac4facca8ae25c551aea92c510345cb2a4aec598b391846e456125b718b9715465ecf12f598a34bd764bd8ae70a381a5672971a49ce4aca4902b8aa2b39792b919452acb8a462e8f34b102b8ac3130b355cbe2ec3)))
(br 168
(br 108
(k 6 10 0x4dcf71ca8194b77d1ca5ced4d1de49459b0d9f2f10e53e5e7bb9c979de44d454ed9e7394b44c89cbd87231ca29dde2772f739134ece722697b0e4681)
(br 76
(k 8 14 0x4ccc51c68126753266629c6c31c47b8db9db9ca29d68996d1eeeb515133094544ce25250d2e4c314672d15131eea5a26511b6819c68e2a6db2674b44c511c676f3166778aebad3b53d8e3bc1c74b5be76e529ec7678a334ccf10a28cc238acc4292ea5abaef79862d243dce66391e5939429c5b9da5a7390a810af679ee719c5b72f0b2256819034e90a59b8895b0ce73ceba226cf30dca206c8a74851e61a1ceef36d031ce6dcacaebcc75ae2ad12bc2847a36255d6e25914567b946d9470d308a336c8fa06cf12b3958ee7408e52b4f318e5fb9cdb14692b0ce323)
(k 7 14 0x17f673dd3b0a352cf799a6e928bb40e8ea6a760e42772b86dc4c228e9db94ad15399a777138bcc9995d77966638a4bbca4acc2898f51ee2e579835ee240bbc5c55a5da8ec767cbc4aeba568c339dca34ce7276c31c93b33ce7408eb17f4f4ed131a662bcc9db3c4be9e9db9ee323)))
(br 176
(k 8 14 0xb8c5c1ca8e45e774519e7387a4b5ca536e24514bc4ae273a2f491a63c90e4b62649d337b8d31e5133dd9e0f2d734c96c4d8628cf77392b5154d91a0421d133dc89b3cb8912db8ba465152d73849cccc52ec59976898811a496dc5b61cc4b577132cc729454ee5aa4ccd6f17045234a24952db88c5133a4a4a96dc43d34bcca792b4dd2d8b92d99b9c0d2b8aee4a0f68b23308b549445e8a2528a6122e96b9445e5a92dc4e2a9045bcce7a493353525b891728e9d947a4bcdca28f494954d1e65bc5cb8c8cb8b9d5230c34cc333e9633e2627ccf7bc5c519eee7408679871748c3968a92bcce2b9)
(br 56
(k 7 11 0x246cf27adb0e745e7ab91235a91748d3a991255a93a22eb513d8ba76d20b41693a593950d30861a5ae51150d3c85db6ccf0cfa7a2e9d276611e68b93b44cc32d13b67865274c3250cf176db9d91736e273d5492529a92c8c9da7aa68611e64ae7082418c334e7a574a992bcc46e7659d134ee7a08a6192b3d7371)
(br 184
(k 8 15 0xf22d49d12e4e8b68f9ea6109d3b8b67967cbc92a5a274c79e8cf31c6798e7929f69978c53dcc7a3b9cd28c344e5a267494952dba8aeb5d139e93dc091f226cf3ded2226cf2de9d19e73b1d0d3cc5c92a7a18e61cf70233d1330d4d494f32318a2ecc21847933e464f4b4cbd131e469a3e34dee62adc308f2cf8b99927b6929225ca3968873de7a610c28518e3098a7973ae45da7a266d74e94f44c43e7689a9f2f22723679133dcbb0f791a2e97cf4979834ae76c56d91722e5765f3322f2d17599d25cea91499994e4bc99d252d2273d0bb97a5acf0d741e5e8992d2e4c73cb0e2e22f332674922e61cb5ce27689b3c89ac6c319e61d3646d9)
(k 8 12 0x51cf4db172f70d92e492a9e879e899cf52d49546314e335e43d633970633ce35145dcb6da95aa5b73b2ea69a4a969864b59e4cc5b8bf6b1de7590367aa459a6eb918669a667a1d665cf434e7ab7438a3caccb34d33266e733dee3147ab3c63bdc7b976448b32ecf79e92b267a962aa5b71704cb3cc3519b619eb913a997b8f728c59a86d91ce6d94767aa46388fa0673d1d9e61a667a3d4c32a461ae461a664b23))))))
(k 8 14 0xa9861cbc87335571710e5dc2c97a661727946caf9390b9d9a12648125f0f41cb3a5f0bc8a8449e9666887bcd0bc48a5c2c3c90f1740d8433cc38b879a648141c79c3d423cc31d42e713397c3c4cd1b63d476199e2dd4711b63d865bcbc34d07619cf2b1ce63d865bccd0216f2f1332b4cd4317b894721ef3266619a64f8d3958c334e1e33ce7b5827d66d734ca5922c333ce73c90e4ad33b8c5ec33d226a3881ccca7cdc59a5635d6344d8f43858a31e667b35630efa1c4e460f350e2442e9e2cd2239d0b50d7462c917aa9f491ce274b72ae1643c879231367a065e30d4f1867311339e4c85a5cb3923898b324ac73be5ebb236264c33ce2685d2e5b51)))))
(br 108
(br 133
(k 7 11 0x2d30130b51247612ea49ece2ccb4aafa1264d397d2442451b0e9230ed2424b3a7f45bc8c8d2509489494254230d49286a4c26c20c3b3b1d534aea32d0959477234810e8461a56639a42069b638c72ae56994a88fa4f031c68f84cc3e4693b1c2dc49a86c3639c657d2f55caeba116512566925635d2b63a65522bb2f0f5b38c35765fa114631cc34a8cf21e63952b797a669331)
(br 139
(br 156
(k 7 13 0xa29849eaa4639869e8f3668f315ec34a945275ca31437d1552691ca4ad52448e5224a99d8a755d2bb1e8431eae958295e4b230dcaa49445993d61a645d966398d72cd1e4e8bb738ab4dc8f27459d159e27ab7a3cab25e9d25e4ad1586910c752d2f4f5764ad56598b97994b20ecd20e95cbc639733d6192f4f56ea1)
(k 8 16 0x18f2b4fd7934ab48c723c9d2cdc45a4d24aee2a908f25ec72ad86bea8a9527f490c3a59712c669d9c95bdcc3610cf54a92b49234ac61cbee23cccf30cb7d9cf7b0a042748f629a65d9ce32c8f67967334b0d2c4793a55cbd8691276729ea5bd4b4ff1a2474fba9332e22d277022372f4ad37b48c316e739873bb0899a0e2edde6997754d91405617992f54c7ab0a456793f49cb091469a0e6161a0499a7e62969ba92b7adc44059e5b8b8a04914058699a48badc6333d0c78092246d562ed6613dc0ac28114eabc0491678a9cf4a4a33714042a6819ed8432e0e77a856e2329eb9cd32924aa7a97c1d87090c38ca921571925f49156a4e4522425422f284d2c95bdec32d))
(br 145
(br 97
(k 7 12 0xaf2dc9eb1d2f18f270f6ab9ca47d195984ac6656e725e9592f2558e17693d9d2f9698125663cc561277519e8c79cc3c96a7a9c939ae939a992d28b3995c1c50ace59b02133955ad3ba8831ecea589d31e7a3165e6915d0aeea62a677118eae92b43d2a999895124451a06321469d14eab31e7303)
(k 8 17 0x4e428d02c718e2128dacea69fbdc63a7ea9c3cef097aa7712666229e3231e73032024ad034f519257394690f40c5754f29e57194f853c0d2b2a28cbbcf653d331de95a9e5ef32a2b09030fb2b19a7b8a3b925e2ec3db1d2a69103a983c95e7d22d09639c65c93329e377115e5b9470eea9cad8e999884158457ac248a025d4af585013ed3c4058e54d3f59c245c45198aa2809228b27e77a06a78c880d3c2a662992a280ccc98a9e7a42422c9963a56a9cc56128a9dd465a57533314e558c5c98f3b49c8192250d1672e7))
(br 151
(k 8 11 0x31d870f26695c7c28932a29094067a9ca844ed2b8c861b1cb938e1e30c53986733de373123258d3b424619333187a375115247cc52ed6691053aae062ec7d30c34ae2a74f52d8d8b32e2409f55d1de95a9cc38c8a72cea1b0d3387bcc4254f29e6be94f58c93d14e61c652da8881c7d0f29253ea69fa071b808aea9d0918630972211de819a440e3e274b9878a7a9ca7b0e37712369384db1d0387a666246d33265092bcbb11b59b0d22cf)
(k 8 13 0x71cc463ce450cf44f63f2b4b4b0aa2254a998895524a948c6487a3248943270895d9ca53aa2489422a503293a73de631b131818f7959314b61e17661c24a5c3e4e2a2e38f8a1245515ecf78dd1ca494554e569f8a7df53710e51ce49bcf6064f5274dc93bbc2464f4907dae8c5a7898a553d52d4e4ed2761c0c698d3b38a723e4f95f5d102205734f7b8409175d53cc3518778d73e94f5d30e972b8c84fcdca4cf49fce498a729bc64292c34ce7a9cc9d2d878b8ac36752d3749ca7cac538a3618a32f280d9cb8b369e59c61b36f629f537bcc44895326280a2e9e5e54f53893a3287dec87d3d864de673d14654deea5cb636f3)))))
(br 92
(br 156
(k 8 13 0x15d30d4f1ee9e98aeb152e34cca8a424fdc699d1c539667298e449214e8a14c52162cec486763d489a3e9d3153d18f5118a38e8b314865ecf18e628599cb510b3396a298a429d18ea8a6244d4290cf4c56181a49938b1ca8cfd2167c8c999337390f678c32268fb3d3a4ccc333d8a9e89eb0ccf1ca5db1a449853953a226cf2dc6bb0e7a69226c693a9e93d6058b71909474cc7396ec51ae638a7315865bcf543170b54191fc5a6662d3330a7a1f48f1a58162889e94e5634898bb34a2461a2e9984f9a56a72a7416a9f34ae33d9098d514e528a72a74a9a56a4b153d989853d4e5a893d31542f3)
(br 152
(k 8 16 0x11f4b53b13d87a26d30b78997ee313e44d76878f743ce318e86dcc71c7c30d4f5daa24ea7a62ced4997b3c8692b394525335da5672ced4723638ccf97a8f8d28f79308998e5890c7aea1a99a8897132a7b1ca962872dc4a9424639522a65e396471b4667ae71522046baa6a60a91c90234aec67a7c27473cf4c5dcb5e4237321156812a65639c4eb133b868958cf5d98433eea9d14697b16930b175a898a33cd7216d318b5d458bb08b95b4c9da3e9d1a6e5538bcd7c5d94672d44c51cb3d23e9d61857d0b434c3792763963e62c83aba747ba5e51b1472cf69e55c90a7bb91ca86de666266c6979ba887afdca6125e1f47951b1692f3)
(br 144
(br 52
(k 8 15 0x30d7672c5c9da4ee71435dc2cba8e5a4927b693b44e1af3216d48bb3cec2177855d4e5a4e348b91773813f0744e668fc5c8bc2d23618a1a3ebb126d727d9e3dc9da4e918b5d09048fd7c8fa268cdd48fccde69d05c6da3d8bb53b5d073ad8630d6e143170bb5ae2e8ccedce2dc45daec31865faac286ab30dae4f976cf858bb13e9d29c5aa668bb5c779ca388c2bf17627c8b5ab3de62ce5bb9c61ceca191cf423ebb20cd727d231772f6789daecab73845b5cbf39cb713ecf8585396ed344d2713a69b5de689)
(br 184
(k 7 11 0xef44d0718a31abb27450a3f3d176c561c5c4368e51f1a2eb1f05a9dd1d334e93b5b499e14e55d6a241d1927659ca16bc5e7a465071066b93f1762b9c6153a6151f9e98a2668dced477389eaec2aa7e9f9195121a8fa74c597b3c619d689b1a5d585396a229d6b23ec345d334e889dad174ce7af3)
(k 8 15 0x8ba4651d2345d8e4f5ae45d3362b9c51dae284d75b9570b09d4f4c58b8d78594791b3ca88d74653a45d339ebcc9da6610acf42e5e25ebba390b959274cd95373b55d5e61e749728d318e51d0b4cdaee714997906a393e6bb3c899336bbcd1245c6bb9c89ad2dcbcc86a26a4b3d3a30c6bb3c678d731d5346d87173529dace3951b54d5658c9f51e3259d1b54daee71ca4f8b38daa6f39e88bb0ccf1ae3e94e61b9d8a394b729285b3c95a66394d74aceb4ce5e3943f33e8e2d4cf35cc59db9c5b85d9af2f54c9f6793b20c9f13a8db5ce573c5c4cd1729dae4f53329d9e69bcc73a114f6b8214a199b5d5635c6bade2e1d6a1cf4613141a74735d4e5d8c262c5c62c8d862ec9747c851764f8a8a15af0b27696c8ca49492163e51e5b2f6788fa9cbb2ae8fb3c30d4e27cd35d93355d4947d9f3d0856798416e3e3ba25e681)))
(k 7 12 0xa488547cf721e2f3d2468b8cf18467a74e37124e5252d0a917749309033d8b8a4a8ae52ec7113b5267a44a061691d849e92f738e551616176e51cf0d91d4421a513085b966d331c63b9c638b769c5e7aa11e6256f348d8a3cd179e8739150d1e6678c333e1a9d2eb3d388a3952e7071739e68912d548e29d15240896986e2c5b08f54b4a39b913240a15872321aaeb9c1ea42a055d77a5686bcea319))))
(br 132
(br 133
(br 76
(k 7 11 0xcf34e3f3d0e51b7895267a44847d1769cf702a1054b1e5a18e59b3c59a3e25f1abaafcb792ec3a488bafc45e7a96b3cc3c0c0430cb331e3e12ee54068b510a11cf6754d5d6d873d9c3aaa35d51cb3aa70163863e3547244750a35f98663c04c0a769331)
(br 72
(k 7 12 0xce54b9445947010e222d470f14f2253d90aa2b510f59b4c8789d7395b5159e43d6a39412154902978ba3f0155b2c8d93a698a744db620c8928acb67aec2ce928b8e323c9d043a11ea6588f27692511964b50f896d8a94849784234d259e4fc952cd56bf09f202978b8b0cf4e38788bcf45a976776792d156bad257ec3)
(br 80
(k 7 12 0x93a2e87ad4b312753aec598db5d8b512abb658bb66b9c899131664f27aa4d5d8e029c5e7a22f3d44a04308ea4490f9e944696989ea04511219ee1c5da554522e6965adc2eda6669010e642b9596ab1c66593dcc91f49d0fc194758d0143eae25cbb53889cf5a6c3)
(br 68
(k 7 11 0x5d9957da4c0472aa25253d0859e985396922190896b1cbf0854b6425f6924b6c23980e8434e922ae7a1cb3d5241e9cba1b0872cf545a88b72fc5f994d0e0d5780944a48d0c7d010cf2fc9d8fd24558b763cf6422554922611f959ec86c2691c63b94e5a869c7d763d5b62ec47e02cb559011f4a88cb80d9c80a3c699c665c7d6e81)
(k 8 13 0x30c7a90adb38c2ecca26cb3c1863accc3ab94ecf0539cd3a518a3428b730cab4b99a33d76cb25e36d3f968a99b69fcb71225a6357dd08e46908fe157567a06924f52d06d9c5499ea070232d3b11799a363964f3d13a9e9338b89d4f64f491134dd3a809ea6bd99d2a8b2db0830a7a8096e67aa643c9faeb1c27d964992db38bba9abadb069206021a54743c65aecc24ed26622fc9b1962078a651967b60d57095c48d232d023368e1578d44d1f103015d9848f931caa742eee631d53586bea5cf642a9)))))
(br 145
(br 97
(k 7 11 0x10718e6511e639ec63d5ca72c2bc931584728e598ac3793083123286ee4c2a8a72a16a2545614c4b08247920f214e8e54850d2f24ed2db09447290790e248180a4438d1fc4921348bb4090d14469308e317671e2481a888ba54839372114e48c3463a0602a12e29898118e518dbc6cc4ea39489ce51918f310ba4ac36a2465314e886a5b6f1466da5e731d651d2c31d172c86da2ea9b1caf28d2a72ce60299)
(br 115
(k 8 16 0x33c510e598ac23166d9caa9cc5614871a61272b89391c9614e43924371b98718b3dd58f7198836caf5d6e2c7a38bf32c5f9966518e659ec24c8763a6f8318e65d5f130123e8c9715cd8951e0240461b09892677346d9590a7486862429ea43706cc8f53293921b51dc850d7665c84d2891074a8612d56622d06538c491f466e2b36790d4c56121ad692a98ac24871a611c686c048911990a74518e551772514e542d457e38c5f96a8f2429d65a4421b51405662cc4eb6c80c35175f856f124e6e660539a3c04a2a72c1937abd444e4eaa89674355380cc58e4c59a9909e4893b1d712177891a59646ccb36d991c62ed3980a3f831c7576399aa1)
(k 8 17 0x3acd3101484d2545210ab278b331f06ab94f014090d2046148487b323290fabd4c989831955780a424ed1f40a342338327e6555e024493a9f25b2f549751e4d343ce313e54cfc89a1e5468ae52031713b7b9a72148886c044eb029890da88b380d4c83931879ef2f4cb3c548f727491b8863c3c8f408bf4c92d0ca9472d4e6023093aa926465a44a1c48f51ea5449d48dc43b90a7a942812e2428897a8f5205439b0853d552488614054389468f513171a1bb930e4a92d3fa32811ea5e49d5495127523711ea21a912a4548cb48947724b4cb3d5021318093aa913a91b8e6c4290127552545012752240543894f8b3d5c5a9a65dbd444aa24eabc2ec50b1e024ecb44fdc62bd9e99b2ea62e24c8a7b9abc6797ef5113b9aceada9f57272bc95b50ee290cb65edb)))
(br 139
(br 97
(k 7 10 0x659eadb12e5dc1c408815d9261a4c234c930bb40a9e7a41c57b9e02a10ea4e88f9d49d6050224d3d50857ced3360486d24c2b02c6ce602991768f913678931271f33cbb3096120f214e92121e72d867a1dc8b19d0733c2bd9633944812660291)
(k 8 15 0x121266b0a0290a444ea36559215aa242d4ab3489128a84286869da36c70cb092bb132b399afc9089cccd42cd202244a114248c04a25fce5246e22ed0240496d6ca19673d1deada8733739274b5391a66697f3327a50e66e72e24f503773d93d18e4ed495d89b5fc045f9ee2a57650e67712b631cbf80c865e2c2509222fccd8094448dc46999a63a051adb11f59c47ace8f9a64220d1315e6555ca78088f997215841957701409534cc9344c1c93d40889e346f13f752d545d79959920290d5d5213ac0a048da27014c86111e8d9d436e268fa74598bf47d849eace598b347a3f2134246cd2409330148b3c44aa64693e2a6e218489b091f2a697d9c3daaea99087b9666dd5c1b6311c8a2890db3daae53a0499808c713ecb266204999eb4d42b7))
(br 151
(br 103
(k 7 11 0x30c8db6d073dc59d0d2ce2123641cf7699a48fa9296a064246c868846912d5da060289232a4b1a4e89d38831216a2272b343487b1caba767aa92db9885195f1330c6dc6e02991b68db0632aae5f5452366555c4e9c4ab919524c24ea06e243d1336c51b1a53c9b80a7a3953b3b9891b4ce42a912696a029fa924f9131cf1b728515665fc3ca7a671317e89a9f1b6d85f98459c053d225523de4291)
(k 8 11 0x42aec7aa5ac727642b347ba66a890725ac714ebf8089d29e62990a7618f72bc8da9d762bc99a4cbb236a725a9d5fa448d92d4e9af55cf74f58e20290a929366893214af5daa446e92b48853d6a252441d7e66a16428918e668939989ec6d4e0e269922512e64f67696e249ea762269296a0576a10af5994e508b354821145123ac224a15dcec225771b638549322ed231b1224cbac93ccd7e23e86c053108308c7b5d8bb25d262bd4ea120e5f94e72880c34ee4850d4a9669161823663aed4790a24a91215d8bb29e3e99a859ae7))
(br 157
(br 115
(k 7 13 0x9d2368cd450118f3119e4c52124f8d5d9ee23ecb33e023dc63aec59b3e7a1c50119ecac853aa90ef33d76879ca348e229d1b466a233ccb808a1b1c5db3493b2c334c75d92746cf7659a6428921e24f0d24f2124eb323e90ad4ab658b31eea924e8dc859e52ca32548fa4f2161a4452d3d6598e668515de5161e57aee360ab34b131f9089eb8e4ea1)
(k 8 18 0xa9142489448092250e24a18c74a92dada32a2a045d865b5e32aaf012755248dc4839016bcca1ee83b3cbb48aae698bb1078093a9ea1e43c83a1e4fd790f32aaea920240a2427aae69a8423d9e69a44ae32ccd2ec31d3253d3f3bd0f118bb26299262a92247383176879955734c8b5312234ca233477aecc74088093aa9246e20bbd7aaea92452121eb4c4d274675a2bc879debb142abb34c734ea626290a4ea924498a4293a87128d2428c843d77012765a3de4e9f1968390743d27509314cd2d49d3225b0749d22c3))
(k 6 10 0x4055118649db7312c223e394f66247e0246e42a926659d438d871c9d374cec246d33a8a02890e350d8e4851f177276191b2372166a8438e3e939278d92746ca4a1a90afd766792124f0d3958691))))))
(br 128
(br 76
(br 139
(k 7 9 0x27ea2de44cd7d5c74b4930215ecf30cc7a4cf46393a1ee97274c225cdb25ecf2dd525e54948c6463897a743d8af97afc73b1db61672f5b90348cb692313679031646dd250d2c6c719eaf1ce818c76bb958739)
(br 133
(k 7 11 0x53c25662204e596a1ac31674ad0d18b8998aa4bd91f48e065dc6463f4544ece9f863a8ca99b648d8ea99892f27e97c7cb99ce4fe3fb1098b1d0b5186de4225ae2ad6f31d8619e4cd4f5f91b43d335baa45f9ae61a74c79893330e7a5b57947e1b49)
(k 8 15 0x53d33142a4b14436f2435134669ec7096aa6728ca368694e4b5134650da790f43666bf122afa965265a9e93989a1a5261e2bc918cb0c4cca7cbd8a35d072927294657c3d873b29e61903a3881b0cc59d8c50e597a8ec331e1e30c6397e61cae1a18eeb2cc394c797a8ec38fb9c39e7623e4fe264c5458dde489903214b6aaea9246374f1465792d5bd0763b0e5ecf26253a9e3daa61ed8a4c4eb15e7b54c97d3d335f94f4c50d16b53e62c725a98a76c5738a9dac2a571436624be277917e899cea9a5f4f6790d4b445a364e947310e596d444aa5a9ee04910a34a8953965a86de44ee0628e97191134e89d31cb230ac72bca34a89d72ce58723)))
(br 68
(br 153
(k 6 10 0x30244ccd90e84811aea28d716e5d9ac6ba8a5551de617f0d2844be2ed76d8a99569bb5dcf3910b13a54e1454dd45495ecb5b86d92f42d5640b5d760bb5d62ed75f99b49)
(br 139
(k 8 12 0x2acc715345394b4a92b0cf4b0ad2a4c3448c6454842da64222769868858c8bb44d6319e79d14e59c8d73d69224225ed786da5190c7b197d2a785a29cb391eb491ce84a2b42b0829185a116f451cee59c84e97663b5d753d6925117d5849d3957590a1a176f31e6b733c67b9467d167216e22965611e631d9e5bc845799a39cb763a563235ccd19b753d692690e51761e6bb31cb73494321436d2169184d2bb31e322eccd19b853d69281)
(k 8 13 0x2fccd32d5e43576f317e63b9c31dce858c7348bb31d02cf1e6859961896dc6c6da057639d8e524c48d30d18e81679f42dc5bd4de633cf535dce292b7858e31764fa46db16e5dbcc4ecf35d8d75b98ee710d5bc2e9e8b167434e59d9ae7a92f39ccf3cd0ba7985254e54372a1e6bb1ce66afcc70f5b39426ba1b872164bce742cf3c3e844248ce742cf317639d0b7290b6698e3950dc3e24334bb9d9eaa290bb5e84722fc63b3c4e976f319b0b348285b6bb31d02a7)))
(br 64
(br 164
(k 7 13 0x3ed3c908f28cb0d3312f54cc340dae8388b232c387cec5d98a116b7b58cb2ecc5998632ac8d8ce459215a53a4f50d2a90f48964819d65198e7961c2c61a9e36e7611b4b4fb4f30e5ecf0bb29eb71869f8f899adcc530dae2eca71774f30d9ef319e6d8bb6b89f4ed4f0c72ce159a53d334ed862ac9daccc310361a744dc7327cb2bb1aec71ea35eeaa99e863b5cf518ec38c96736e1b17)
(k 8 11 0x36c4fbcc3d66290c2c5b93d4b5316d86badde73308b262969f5b621a7d678869b695cc52d79d3c36e76585219ea1b170fa8587d6792d79e24798d217627c95d4d16f328a44d170bb592f13d5bc2c46d1f858a797b3c9ea5af3a78ab23e6bbcc9694f97b3c29f2f908cf969e5862dcc34fd2f13a5998e619e45b9b635e7e9790aa92424deea2dcc3728b313a63b0cf219f3b334d754cf45d9870d8bda46d92f48c8b176f30a93e9233cd16cfa782157663b6ccf538cf35c87b6c3d5b667cbc33d1f5d90347d8f2361897b5cc34ec6398ad28c335cf5badc46392e489524fdea42e44659eb610d75b98642da62f19))
(br 80
(k 7 11 0x1713952d21a31d2d4f497c36e2d09174b4859472de2ebec844bd870d34da4908c39e99a4f4f21c69babc30b1c8b9e6cd2369b8cb2dd8e791693b277cd34abaa6690cc6fa484428c21858a72964639e61b4927643c97c7c31cd23ec85ce43513485e612a90ed44aa4272df6461ec8d18e9eb9cb73cc3e8b2510ab31d0d619e65b9a4578f3348f2a4a1a72e862f39)
(br 72
(br 196
(k 6 8 0x2ecc532c4f92a54bcc34b3c3cd0b5d86962a2c798f32c859484951a632694f51e74f5e672a712a908e73cd0b1ce79a1659a4873a554916429195909a632c3)
(k 8 14 0x91b6ce7272f30e7a48f39c984868739e659a488d242e78c8e748cf39ca9cbc93d4369248447956958c8971b67394ca728a61152868a6731729239e725e5395394931abe98d14af3398be84868185e73303579a2c86a43171ca3161a22e5b79548bf22e5d99662b9c334cb314cab0a1af32428690d798bf41d0f8590d8bb0c4592161a2ecfa493345ca7156cb3348baec30aa6c50d75d8bb2ad9662b9c8f9ae73845a74bb27aaf8b92191b0c8ba4238efaa2b3e722eccb314539965d9615258af306112a6f8b94f177174594ecf1174ae72a492a58642c38c9a486861c5d0d2468ba546116638d8630e1a299c97922c34b0c8b9166e52d1a5872102cee52d1a586958c8ab10b99a2ebf0f39991646e2ebb22ec52322fc3996519148c2bcb0e9251))
(br 139
(k 8 16 0x485390e7439064ecd7334729146bb921a9ee04f528e868b39e8c48d879ce53a33d8e7912e3c92a5d0f333e72869f433e7628f39a29ea8510332c7e4b895aae164ed4544c658e24799415f3b4bd3f90a1a46d234be7a516736d55d9e184cb314bb1965da2ccd798839ac6133c7a8c7839aeab27b0b18e1fa36bb2daaba56f35b9a49da5e9589faacc71aedcb03a95a489dd4c0b16422dc44c29184ca3da57753967b7113bdc92f4ecd24ec9d9a4b0a16d25d4c5a492b28b7926e95da46ba7662d261a21a63a6f130bb55cec9bb5cb6b4234b146bd14e59c87ad8450f727a93bb0937d8885149711a4c3692767aaeb494e67a39)
(k 8 14 0x13113a46e245d923628fc484f74bd8b3b21d0b2ce5b99a46c91a3731b88b72ec8dcc5394b712f306555de6312655b48391a73d5e4655e16cf1ae48d964ed2362846d0f98dc49d93b96a63896d8bb31616314cb7989fe244bcf734ae246d3fc49956d1ee6dd5d9e7d18a6789f156a2a1a486e6a3a62e79d866a76cf919574ac47cca54eae95dc42ec532dccb32886a7ce727e8fd4eae959a5e61765b9a6166242ecc59db9c314bb6d9634fd835b55767c8c334d24e48da3e89cb50dc4bcc0d3315dc2e9e8b2e24693ea988d8fba197a46274ab5253928e97c3c97c7c71a6ebca732373895a7f1f46c5b99a5dc84dcb430d21b7924286d245f53728e3e91ce5e61a495a1ba125b791965d98a43d2b5fd261733)))))))
(br 144
(br 84
(br 158
(k 7 14 0x2d45a881d3d332d676e70b895381a0ee736e9e9989f36ce75ac8c35d491171ba791b5266627ea9aac5ad02c7292b4c6d6b0b2362ed3e18e979c85dc6dae18e6b976ab8596d55d4f44d2723642d5340b5d470e240a7d3914b48d6a91678bb2174735c63ce4bad25b62349cd4d0b2deb08d740a7d6f17)
(k 8 15 0xdb1eee71e695c2c3ddce33ccd85a2c4ee1642cbba3a724ed277987bb9d0b48ad41ce79aaf16be96d4c636868eb616929cccc1bd7644de69c939525231717522d2d5d8f38f899aacc78588b4b463977473cd3920e9167e349c8d7a492b435694e41e71b9d91b42f0b4919597a56b68b732cc721acf9d9b56564e8527642e272dd090b36c8b19e6da174f15b25f476792b436164ad814b5eeb5c493b4ad895a435e1646c8b4fd9ec6d2467cb5028914f9da2e4b5ee22c63d3e8e2a7494e6664ec8b45d336d891a2c9cccc4b6329ca9317679895a44ad02c4ad3814b48f93398a574985b147993149d9e6da160c533e8e7b93b8fb9ca39ee45b6c5b8de45c2e9e23e7b89f67c644b5764f9aea3d246a6c3952329ca92c58b89596e67c2c98b6c9597598bcc83a3ee71ce42d170d2e7ba98b491e662ce6669d))
(k 8 13 0x62a7a2de1631dcf4f1769e88f4358753e16b51473151f73951316175d24e16f0b18e72b9cf33490b36cf34085ec898dbcc53a3e54d0740e66e706930869c29cb0bc68c745c799616162f5f18666987d896ae79e8aea7697b9c4aebab5ae696c2c40c5d8b49089a1b89206168f8b59e90b6287d4f4c51759e98a81a484ae169ead485d3d5d0b72ae167993d8ba051242c8f830e1bb5859d43ce3e5ad95395b585a248baea216c72171b5acf4d36913347d8d3a869448b554c22762ab246c79e8e745c8b90d31cb23cdc58b39))
(br 76
(k 8 12 0x4f52336c8fa7ae709ece77213b39349eacf09ecbdb61af2f36ccf0c73cad2c38b8792a6468112361861c5c6da2e54cbd9e5e4a4a5ac5275ce4bc4f486c7e2e41e46c315330e2e29f5330e4648d17102db2a65ecf2f24e8eb25b3b62b9ee29112d25acf978db13ba5a069c9474ad39dc93b2d5955150ac39195d40d391453ae461c4919dee4a290d164a248a14b892b2d73d448f8d27a863a073912b718959231f49d47819dec39197340cf51797acbc61cedb6544639a430af2f518e54a1471a564e6074728e36d712a67231656315232314e62cedcf31)
(k 7 11 0x67c5d7919e2eacf8ba7436d6b3d16a8b867c5d3a33e7a29ef3226a7b3d8a8112d4091729296a2479de4c24b4799a427de68162839dee45ce75d9847a4b496de48ba74c5b8d843493f4e52f4b6e22e6aeb9c739e76144867a0433cde1a62f6129e33c818bdc58a22f711174bee2cf9ea446793d739b60fac5ae89d9e667a5ac50bf8f9ee67a753da796b31))))))))))
(br 160
(br 70
(br 133
(br 108
(br 138
(k 6 11 0x4dc67c0c569324589951c9f2ecad5b91b4c52748d8667b1c5256e5249bcfd9e1849922d56a925e30e0e19ab733e6f17)
(k 8 14 0x19a5486f48d7e48d5acf19e8b95a5d9272b2499ac8f2b2a39275535d7eab24e97a46958aa174d2264fa10e9797f174ae8a2748ba66b22a4570a993a4695a0c35e8b3366adc17f1744e5e46d1399945554953964e574e540e462fe56c312f9589bc5d2b6b863c9d2b718a2cadee22f3323689cdd2717f2b0d72dd4247aaaf7097a855595b4ce35593349d2b097a8656d338d862649d2b59f092b2918ab246cf30efa48c93a69270d131e4e95d35ea31c63c4d230b76389348d572b3d41272b1271348d5667a56ea5ac9315263adc4f92a5481beb2cf3dc979eeb7688b763c9c678a7a5ecf3dda2136ab33cc363c8c639e631d862dc7ba4d2355cac4a9522acc333d8f13aa8b7a06668993048a2c871a7eba4acac81a9666899228b2166ba4ab1c35d565b99e63aa68b31))
(br 132
(br 103
(k 6 9 0x12746d17263230ee6197e5da446ba24b2885aa93244b34485174893244ab4a293b27737729132ab014f493a4646e7a89d950aa9)
(k 8 16 0xa1264a91226688522d5218c44e4f4d25e539ee63853ccd1f1750aec24d521ef175088ba84a9669a6b3149489122928554afc4aa8ac11555959a56849a76951aee5080926a4c5c89d34876ba155205742b5cc71177a8732cc8b6b98e9d33463ab5323dcd70d77aa74a90a96b87763ab5124acf70e71726f2f25690a2e257176daecdbb164fd2fc192f49e7649e9a5250e4dd2b2ce2e4cb1c5989ecbe2e4bc95938958994f4be56d7509651312259549942952774560adc27f136397e2ec3f8a3cc555339764fb1ca4afdee27ebf71895cbc90966f725e6095ac712f8989f4be5653967176982a58e669655257620495394b34ac44a56a95bcbc59a7c548a95ba3ca4afdaeab19a569494ec46cb2a49d66ba14cd2b5321aead48895a7e97b1c4ada675c5c4ac9c556923d5024ab5d421434aeca750d7499429551582c3))
(br 96
(br 76
(k 6 8 0x10d5bb0cd74c44c56e21a98adcd33b0d7549467995661c0c729313a8959b549156e51d64a434955262aa1)
(k 8 15 0xd1484344eb6514228586558ab2853b5bc948697192d148687592b9430d7618ec3568d1575213955645d3b5bd64928c34eeea10f2735c40d763fb0cfa30d2215661b2d03ac85bd7465dd455c96624c521186aca1a3ad94568d4ab2d749d316d95649d3135d6f251aee52425697649cbb6d9e624d5630d2735d6f1534d244c481c548da2a3292b3d6b9132b2a2b5ccd28921a6897c953d3ad133362e2846bc0d0e35c75a2614d3d41d2b6ba8412ad78ba4c758936bced6e49ccd075c9515a3a0c9f4ac7baece5559451ae89c55e6a922e40ca143a9a284875340a10f2510f152544221d5a48c39c4c9b13e49506568933abad560879d9af4922a3aa8438e266687575839c352b6ba4d6e1d4952931509386d15e689))
(br 144
(k 7 13 0xaac318630ce367a44ad044d26a4de4ea26a7a6919a3352a890b7928bb2ac5dade2a729174951553d3b24a8a8db72c9e921d51532a3e99b2544a847b93a9ea0e2ae562ad2210d5b976639a455d649da1c799b645525255567d08555a46262fc56b1dd645479a5463832aacc7339168dc959aa9)
(br 128
(k 8 13 0xa2b345d99ad10e55d872aed6ea12d22ac93a2ecd27472ab522091205865ba74b3591ea39522688489255a39543490f55557e33d1729d66216a2246c3246b32b2a4add3a2dcc3508249cc8b25c9156a6425455d65495d87aa744ad27b4b356e5f94956a245d913348bf4886badd9a44c44d96b72b436e06bf1d62adaebb06bafcb32ee0613a7335c8db359635d2645a28f32accf27e45969ca922690ab33d22526635525e156d75d8d740d7e6585a6369f9164167d150a23698b5ccd22666a635519a46daf454a821d9f2725e52c9593b5dcaa9)
(k 8 16 0x45c87176aa8be43b3c5d96640d4e4bd23868e39ea62c310a38d8613b314f59e9113da8922ad0c79e95a1573d66b0218667a9cad09a3a9259eaad221d53d3d47a9b4e518e31e7a950a72dcab9eb36d2691eaaa8ad928a131e7b4919a48aea33579566aa335594a8b754d377a91b274aab1d0a206c30d248c9c93bd49e96353ea2cd0cdaba0649d7b45d03c08ab48903a8d647a84eb0cf5c08b348d246d96e5459b699284ebd424af54e8646693b8127a4eda455986555255995a9198931244acd4481da61a9912a31d3a554a1254aa66826d9e79aecbf2ac990b7b4a92a13364a44e1a8909a4e8899a4914c4ac8d2489d68999b652269d2264a4c433d0a92c4e1a584c7091939d7550d256626759222ad6166c942ad9a89a567aa9))))))
(br 121
(br 96
(br 138
(k 8 15 0x24ccb0bf57bbcb340c81914108d73dc61cbd230d126810bf24e62a2881d75753ea544ecfa30d232128a49d1390836e5e53d1391abc938693d2266ba770dc48909f63289031574815b89f9fa068bb643e9422277912aba207315748a4c4224ba65089974fa989161a28689a1a8c9f4578af366268cd141f4bf8da8a86cc52a9908bb34d7b188bb0e429d850d5346cab578ee65b6c55d1cb7938b751d7523671d7455aa63bc932fdc75598d242662649d3b35cca99a4bd19247735794265a77133e8ef434a7ae665ac222d43133489312f899338cabccb4ee8a24eb751c5b8ad38cbbb5a8eaf24cbca8416d632cd5f7326693b2d034ec38eaaaed2662a9)
(k 8 13 0x9e8daaec4c4ca931727a3689968a93190d2224fa48c84368e33e8692461a2926c8da913367a46c6b9a2a48d15246d48c64eb650bb38e1a436f2a49b226489932a4cc5213ad5436457987192a88c984d93e8f724c992a4d998913484408c3c08d93ea6319ba890921434aa89264d9aaa54a79869d9814355d1273acc3b28c33aeba15f3b3acc3ba9f46c9267ba46325f43edd469526422eb195e42dc71dd6327515d8ca36d998b941ae934ec4b9334bd76af12f57ad25d15e95448af4c8e32ed522a49d12689b666238cf70fe448b7d9551225c64c5274cd76af176cb1773b019225ee8b8f76ba4c3dece145a2408e52b6ba4ab663345))
(br 108
(k 8 15 0x4fcbe51c9347c5c5594924e97cfc95c4c4993f54a571b0aba392691c5d9a4fd9eaf09521d1365ab44ad9a52c2a6aa2a4559524cb468acd98a7a21c9d2b632594989314c95b454ac25655e633fa2843d150aa913148ef24e6c643bbe2648c66ccc91a662637924f6321e7e33692a924e9f8a893a1d3d12732cd1a2c4c4deca4ce8a8a9459ca7acd8badc49d2f5695234503918cd5152f49c334a999d25038a82bec6334afa6bbc53c0c52e622dd9b490b777d4e362cea9b3c57cafbc9ea16e6d2bd5fb1bbe264dd272bc47a6ecd26e2bd5649c4e2ebb093a5e9d8c856d4f03262e54ae368991944c93a049ea26b727a9ca6695d1e2ec3)
(br 84
(br 144
(k 6 13 0x8531a24eaf4ec9433d3b57886de450a74652149519f158985dc9485455d669055c4d2a32c75afe2a44ccb2fe4a7d0cf18467de64a44ccb33cbf8aa44678ab38e2acd)
(br 140
(k 7 10 0xbb206cf19e215155d9961845f9971598a442ae81cdd2f5f8f72fd96eb1c64793177966262f76588bd153125d7e534b316687254f74bd9eaf2025988524d3b10a49a76d15d8aba1492abd7e2bd9e11e732bc42a2a9165c4c2da9a37926204935986915e9dd14a3a02854949da93155b88b19c6dd2cf722f136587ba157ed7)
(br 128
(br 74
(k 6 9 0xd133caea9a691765fcc448e9a6651345ebacd0fa34a624c6faaec545d9a21dd0367824f57bce54d26648993991d843e8c24966881afd4f98d545bd5e24eaf24eae35cb7aaaaf81a7745)
(br 66
(k 6 8 0x3ac67a1c5fb5c5f99eaf1d649d0e2fd5e6b8142feba2fccb15ecfa294f292bfaacc4a7a56689555157e2bd1b569a44dcab46eca15f671965d99e494ee8a91)
(k 8 15 0x9319e66d5c99a46cb332b79c6a9dc433e6266da467a4e99d8448ee6336ae4c481d3ee249d7340ec2b48d4148825c5613ea62450bca933f7195649d33a98a4c9ec38d0b3189422bc57934a19885f934598c4a148df46ba2e5253bb19234c491599494ed0f5d11746f7a26f1345d0d16e5d9f4d22fc8ba4e8daed2226f1345cbcc6d9a33c71b351b17966cbc2de7f278ad945d94f38d9e166b1904292842dec6438949994f8b91635669030d38917f4998d5440caf4ee3612f1b93eaf4ee2632c66c0d578b8af2ed6116f4f19ee315ebf16e4cd2f45ec62265f99aaf25e93d5ef22ed3a6516e5f8a722d9e3516e5d8afbc9034eec64ed0e258a8af24d3b09797eaf9f8bf81c54334bf57c5c959394c52b5ad4724e9ca56b757a7633cd749c4c8b45)))
(k 5 6 0x4e9131b45c4e89d2264a3dccf9cc4c5e52259525216270d))))
(br 128
(k 8 13 0xf524c5eaa2aa498ad2445cb2c56929109b8b97e5255e46c8122f495ba2438917348bf22e8dadd1222f65514558ea42991a2c64b2d25224e48d9a4b3aaaa1a252ad10f5488b72cd0a9914545468c652228b194090d45c41d5d0322e369a2f51235faccc30c386add322ecb755434c545d96ef544a74b29ea8a8cd3d4c6c55659c93b58d2745d1510a8ad969230d3232c7aadc8a9eabb44a842ed0250881246321154894365a48914c89520512ad)
(k 8 17 0x4f442ab49eb34429365194e28ca76189f28d7e24a391d471cf5665584286459154618393aaea7285fd0d67246b392a44bacc47b8c3678b38b8712457f454e893122cf122a75693d1d52b1913a3349d3887b99f253d52249565514950754e9532ae4aa2a463216653cdd0d22661a74b3390ad244cd8d8a3aecf729e2e0915db0e33491365189f5f87bc4d1b5b8bb11b44d7647227434a9453d4ab2fd3a89166254a4c947b93b318d8f54ec4ea16262745b966a78b88540c71accc32de1a24453a1433d6645cd14357e6192b45c34a630d5ba74538eb8aab632991175d99a2dd17a48f729d3214992a1abb1a651add121ee99c5d139c875254e53d4a39265bc548b99a40d1593a774931a29c8badd3a244cd1ea5bd558d8ace4698d1454751def55d99a65a2642a1)))))
(br 139
(br 103
(br 104
(k 7 13 0x894eaecab29cb72062f932b31ea9b0a74a9323dcdb4d8bf166f73bcdb48c9c4c93a59827d52569ac56d0d0d2cce612aa93e89d4d84eaeca92acad2cd23131562454e568c759890a265fa760e2eddec3)
(k 8 16 0x2ab091ea24aa661885455555d96f4917669ab44f94e5789d95f45176f54e8af568af2dcad80a243690221692394815255a1ae599c4599ec9eab6129109cc3556619665d5553d4856693d568af18659a74a2b363280a6435d5661a26226ab29e06246ab18ea72bc899a6b74c8812453a2544aa24990d689944a2a261ccc77a8c78498489a455ad926e1ae612467220442a2a919e89bc4caea4ea5b5c3e94b4fdae5799a18523251b635c9f244ad8999a27ed73348a2764b4525e5f9224bd5ee50f78995e958c92f255a92bcaac4c4a8954bcf7578aaa56267d17ea5a5e4bd5e24eaf89d1497849cbcf757a4e4dd5551626910ce5f96e59b36022acbb2cc2ce76578af22d146db9486a263dc47966db8083b94e412053a44c2ddae80acc99d567a85848aa8a7a18ad59abc4f64a8aa4642a9))
(br 91
(br 108
(k 7 12 0x1130c397a7a5953d89b1c9d92f99853a7443a8499618998e6cd21d964cc9bc6c5fcad565155d28a2aeba8b26e4292f4dc66ce4288c319a2aa44ea0626d714251586578959ccab25e816b885156639a240abb4589b4c9799a26697d144091e938992344d56ef0a15588f59ca1659a6f7)
(br 128
(k 8 13 0x51626a92843349d408a2a36cd1ea5f9969d4489d4c8cb17709196af22aa2b355224699a266183ecdd5e7aaeccb50b6c4cd1b97a26424696689520489a75122933315e65927b2c4c418e659c6c41926898b33e86720537a299b3b5487330cab2cc59aa53224e9d26693a36a925e3d67a89aec4aa26af50b5ca493a2049d4489ca55a2335095493232d42f70a4b34ad275022b48aa8a9d448899f420e85aa9ca2ad1bb2c244ee6e95d15421ccab27532d3)
(br 104
(k 6 11 0xa5a3286a42db07f23db677d1c8d91b779a73d09756d4d41cd336d773327a07325d124cced36485ea284b311345103534362654d1b93bdc6993d5d9367aa4e46d9aa7)
(br 96
(k 8 15 0xe6d734c35cd284ab299a7444a9236e4a9089dbac4355edb8c89515e49a1254a930d1b66692b1913b21998ef2ad1b23cb2c3489b5c93302b2a8469ab677d5caaaca92d268e24a495d6525de8f15e9da92d72867abb07d23d0d9d87d09a4da3c4955544c355e14c3aa2472a6d2b12b3d508b32fc4d97e59cac4958ea292586c4d26f71762fc59cf50d7b83aabdde2bd3b8388dabc54cec2750d99981336369bd25af15)
(k 8 13 0x13aa11b663aa427532548d350a9c669125086daa4b2a8576176a15382862697b5c89a56db1aebf4eccc4c952256c734d42f719a56863a7532126539655d97e85548639d47b89d2ecf7b2a142c902f50f534cc736d767ba55433d0cd102a71134bdae5fa746da0e91ab6bb0a5a0ed75d94f4713a13489274a230902f72b234866d2d27929094950a4acf55229c4f5565997e6198e9d4cc645693a4947aab6539ee44e67790cb34dee1a4f5425764dd0799a7444a9255673150c734d12a48c784cf5425d442d54539769ec9457c555321)))))
(br 97
(k 8 16 0x56549292c109d689832113a3ad0360c64b29655096548c245949d13b21508aaa4a86d65494e519689090db92d2481c6582524910f5b293aa11427aab2a4a1a48d279cb441a5a2275432113240da31953d1c609422b225632a4b044b93ed108135eca596929ca857627286b4484a42a15382caa2c1e7241e32d10eb35e128ca6484a84c14eccc8d8d1484759af091aea998f194e8aed6436e4b49293211828d8b2d12924889f2bd43092a663c6576126a11592c91b4cb4442543214654f3d28ea4a7213b285035d93a334a998f2134d249960c5433459b4a72395452931528ad1334ad48832d4e9d14ead335022b4a38af2cdb640cd391a753223c9f1764eabc7aa0e4e606a71764eb5d43012265f8a4c05192373d539136985da8463abcbea7650a9e0e182950becbc9544d424ea045094e932569cd1c4ea5e93d65aed9)
(br 128
(k 8 15 0x84a8a8a86d525ea68837b5d0248a7423e76a4903524a296f37a9e97cedae276d789847d744ddaf1b57aa447a26245eaad15aaa83bb5dca425450fe91428af4a9eaa1145454f54c9a256903149849ae852aa6b94547abd52bf0a2a36892454e46cf7272a75088f5151b0da4aa92a126e3d8538c4cea957b349f8a94797e1229d1454493aa92855e2bd5acb08f8493a5689d2b5226884bd77094e54242515254579ae4de7f4554932b3)
(br 104
(k 6 9 0x16561c89b0489a74569133d52733577470a711ea12a57659bdc7a89ac6919436ca4e50d4493b3326eb08b0a6f65428bb7a899566aa152bb2b52b3d)
(br 144
(k 6 10 0xaa9229d17d46d375d8f7496aa49d3b8a9cac1272a485dbd5122b6bb11b92bdd334e8a72449290abb2b67aa105dd1cf719b3d92869564bc93a9ed550a3ad273362aa9)
(k 8 15 0x2b497152a4d1c558af8d98ea2bdc15f47127333dd12a48f74cc342a5767baaa3dc54aee4a4acf45795a35c95bcab24dc9bb342255f3b1df27a487d5654549caca4e9da8aaf335522453315266194cd0ad9bd0a7aa849595b37ab2a95d8a2b04b30deacaec95b1dee15e59aaa4a9224ed52bb29cf7c685099a2a4a199850ccd234beb6bb176f744823caf91a5e2bc8fa3aec4be566092b63bdc35d324898244d2b3d577334e828577331829d14e0a74ae66bbb7aac2ed0a4a88517695aac6c13b5494285254f55dd844bdae2765628576c79ec24254e5608818eb30e75ccc47d1d3d579592449dd155a4cd3d59b04268c244812d94499857928a4aa266611eaf40d49a39252567aa95d823d37998bf32ccd31e8e9eaa54e1262ed5ec10cb5588563aa5ef19)))))))
(br 103
(br 145
(br 84
(k 7 11 0x17659cec5d98e59c0c5997640d0738d963dd192aaa2a4b0398a443de76499b21ef3b3650e32cfa4fcf748c4c289459887ba07154f5226c8952b4a724ea7a267d29e89a44aacc60222ca724642af101719ee2b445a282b67657c1c6d97e4ed0ee3729133dd0b0920657a722cd222bd3e2071555433a5602cd)
(k 8 14 0x40c5991ee54346395ead13e9cabab8b34518e538889dc4e543532554f544840a259a2648956c241b69fc250236d03448e50918ca128115e992255b010b729dde2ac63a9e0631c63bdd13139aa8cb98c0d3a5e48940425607314c88d98f073bd0356b642f90761893c0d0e898c321d138c859205b224b0310e494f55158707167139c8f5448891ee6da06bb22c89a06c74a88b18e6d10363a1438d0761a269d0ab818ab89b653226289a8c98a9c24b0751927102a29de83a8d1b53b0c93a628990361898c0d96ab1034ca329cacc7a875389036590abb48841e4e8710ac344c8ca72729b25da455ad1))
(k 8 14 0xaf33489a4e66c24989224495b010afca95566857e549bd16d2a48a4ad31b44e6214e59b948510b1349e1220244cfca4cdcb2a7b4f29f03166a6a6ea7c4cef1275d98e65c1e3219b2545642a92265696e2671349d7659b445b95a36cb76686dc4c89a4489112cd0b74c94544ab6122dd09524912248da06ad8082ecad2656e7bc6c55a8a185312058f1322a51e362acad27627036c86d96f2720e7bc6430c9181c850d0e34d9871b13a40ea24884ed16725154724c812ddb3136890728649d0d21af7122ef9daec2be0f3338c6b8ab2ec59a0466a4dde1ca34cec9314f4f612852c69992e53966af6d89fa3290abdc71b1314899a57c0c848bb31c68d95264650931c38e8f3f4345ba8e4ca3284d955e4e53f10b0921a9fc04d19d94531cd14fdb21f49910e4eb64d181c4d532f))
(br 97
(br 145
(k 8 13 0x10921299099a653981b4481b6475959264d971899284c181abc1d48715e9971899758e33ae9ab71d6a68c13655e1c684a64d13657f3f13914ed9819d62ba95b65c6364688e340db2871a2608e36c9d46c94e71a6475aae8e0998c8cd84ab26cb8e7ec717e344b35b8b353897a6c81638995353b6d899758ab2643667a80d9c9e9b280d3e072713b264d18c84cb062a4989ea668cb454eef0db38cc784909244814e8915684ea1d3b1a45198e5153b1912f27d765394d4ece5a24ecab10e55a775917699c258213f030ea9da9ac7276a6cadb211b5198ea738c3d48568a1a9d18e95b653307)
(k 7 12 0x22653e36d702eebe8f4fd4f8d85db064a95c1c5d9079ea66ef14e99857c6d07718c18ac9c8493946509318a4b04a1344489a30114268a0263af8ad19a9111b49e1290a8446e9284a32c12d2a4a3227672d19d82ed015092260c2468ce519a6915266609a29d236839a28cb8c44d154ec05332f))
(br 145
(k 8 16 0x4ad5e5bb3439672a11c64ed035d9ee32d034ec89a0669ac88185691495caa1c49c5095f134acfaab0fa8cab33b28aaa92b4d4493b20ef727457a064193e48c5532c1041244995c45daad4d57a7617ea72ee062bc916582ee268d8bb27cad8aabc57b2c8ab12aca333b177036085599681a7715122566aa8590aa497a4e5b9453d527838ab2ed3d23733538a97190d46d1314f2714e71c1d3a16e93c1d1b7bb44668bb344cd19b2f5b8f51129d2b498aa47a95f3f13a54ae22bd56a6a972f5f866abcb72cdee2ecad4ecab9a71383c0423c9f156f74bc30913275d96514e6128a89639212050749d2f10d4c912bf13250b1d3a41c57cbc9fa4e42afc4ab1d522bc44d549d95f4525582535755944ad5430aca44bd47b9024ca159b09)
(br 151
(br 76
(k 6 10 0x236a70853d57e63a746395a2bd9b192262a6364352b46d152b442a06a95fc045691359b444a9ca9292b39483245c64953a2bc3ba068315e9f2462ac1)
(br 166
(k 6 12 0x44c244051248b348d89529244a9e9ec6d2784a42a127244a32d120615f4544a1259632c121217f1305fc4e02e34ce8a24ca11018da26af40d2a42446e0345429caa9)
(br 85
(k 7 11 0x2744893a122bb56c0486895a7b1b12b1327b278484f97653b1ccd90a8457a8aa4a3217677c6489a56893e83352719524c227498d1612c1101a2a2a44d194a9ca4652118666237010699d89520248c555f19484fa28b134845799b19928af2634539472a8a950a15d97e8584aa4808bf44a324667249552d1)
(k 8 13 0x334e31de8da26a11824263689abc84a266690a509013055f651a2f51ee719de8dd24809a260c0c848b331d9a8990944d42578d17a91b24b3f57521436ae3d692404d18194468a929ca32849135948523689a84898bb8dabd4918290c0d520c268aa50928dc422444adcad11248b36022ec4e55e8db34898c78da4f09177215091923689a1246e3290aec24ca15991b40d5ecd0e358d378ca42c7549272b4668a2b72cda226e8d93b3d21a8dbdca491254a32e322639633330bb3e83ea26b28c913334af54c55833b))))
(k 8 15 0x6695f1b169465592a57713121549825751b1828dc567ec7182928bb334c18ca564dd4f2648929f4914f5d8b35bda429e7e202a7152bba7c644e9575db06364c5334dc5bcfc54a7f1913a5da66c189b5c2554234672255122dd32928a4952c18a9374ce4235c60a6447abea78c157aa414e5bd7d4f669ae595213055f490bb578a7aecc16bda636f71965b9a2608c114f47aee1253c609768f13737177398c8a9176d10a9157522ecfaa28eb35eb2c192a57071d6818d78d8f7166e32667b96f565c66faf8f74567e20ebb1d7154cc5b976f74f90940c54859aed8284c6d5f2715727cad58d2b44857c9555c6927b78d1256c118319b28a12a4af2cac12ddee256e33deb62dcaa9a266b8c554acc958268857a548549552bb0d18da9e7a177132931b49e66ef))))))))
(br 76
(br 133
(br 132
(br 97
(k 7 13 0x59923728ad63835ede66b1e572f1d619b3d26cad63a365651b29259dbd459993d9686db1e571717e8b94546dae25f5d2576f11e973358f47067c8eaa988e3246cf89a573f08f2fc5fdfdae17f4933d314aede4bd13254db33d8e14e8f1fccf2fdc727)
(br 103
(k 7 11 0x9790ee516e21dca9faa4aa9ca4de7ea9acc71aa6db14e59b1c28ab363d020deb3b588728cb331c28d0aa95b83bd2480a15b71b29eaa859cbe022cc5bb16ab54cc79e8628eb590bfa6ade6f1702b502ab26e2e4fd5226f3f147535994554db615ad94b58f130ad9b937332b8abb5359889a6f3f548b555c80a152d6d94f147377286cc4c555b3374c58f23)
(br 91
(k 8 13 0x28e9f8d397a5ac726296a66db14fa2ade638ab4053d999675b5494f65a3ac72955aea66a2b4e6f17098acd3a0e6d71316b97f6f558a7b5ea62cc51966e79b86d966c52fdc60fe28e7ee363c9ca9ae6b38a72ccbf3d493c4eaa54e9e38cb331e6227e536ba54b1c69acc21da662b966f2329e1a74f9ea6245ca99b94f18f310a4b5e9f3d18e35d6737ec8a7cf46bcc45fcdd1e1147556c6c5f93a5768a5bd4fa98b36383594f2f2fc9ba5f2312f3990eb329e9769840a4f532caa4a5ac714531eca9d6d85197f3f27f3713f6398a5fc9dc60e76f26eb34cc55c9daf2b)
(k 8 15 0x29c19b5346dae8bad469acc24c47a85ae8bb049391e091a4c9dc64b4a72cca9a28a929c771499ea14938dafc4c4546cb2b4985bce3b2cae9218a4e94f6717c8b968951434be56b512aa750b1c48d665393f46ca4aba9fc9d175f95b11e5fd0c54cdc2572aa68ea51cc42fe6f1715b1b17e4f4bf28e6f276388da4ec745d9ae712f3dd1324e8ba26c52fccd6b9c62572f2271769897acc9e8a38da4e49e26394b524e95d0b1c98912c11ae56b42cd4093d50c34daf3712f6b9ee5fcac6397f1346d260691f513699d671b149fb34c127e8b8d795afc8d8a1b5e564ad2f4c62693b1e8e2a73d1d669cdcaeaa69fc4c5fa7a898f735e6e71c9eb22cc4acee4d966c729c95afe46ab))))
(br 108
(br 138
(k 6 11 0x489373149d7e26d66e70e35f89b63aac7989f2cce33cdea2cca928e56b1e2631d3666adc4890252463cc6b20deb3b58d1918830eaad3cd6ecf1c655a8a49d4727d8ec3)
(br 152
(k 8 14 0x68c94b8952c51a231d521cea9628e37a88f31d1b4a854b145b95032d758a6364a48cb4a54606d68ddc44fef2b4aa68a48d9116e67c4d59aa88560569344919995bd74738e74996f910c5549a2aed6457469cc8c73068a95ca9953147acb4acb0325d69146b8ad679ce089accad679bed613b550da68c9468c4eb22ace730e8e1eeab30c8da4ae7498f738c63b0c66b9c639a2cf918a992546e92b31672b1ee66b1c92aaad15b9d435d8617e59bdc95b5d5635c91335ce4948b256b31c69f28aa95b9747398618727b58c72ccab1555998ecf24ec3918a931c63c8d2b256aac9d6f4d)
(br 150
(k 7 12 0x26651d155346c565866b8a37a859bd463a2e95b5c51b0ce635cc330dbc495ae4958648d17515537a95331e274b19e559ae4ad862ccc789a5c2fc68942b392959244e5202c5166bcad2b6a9af5a48c7898a32fe57271074ae4e293254adae18eab28a92ade26a9)
(k 8 13 0x9d5fc9cf308db5d7e35d136391b49d1326d8aab2360e5acad6b39391349e46cf1234adea1cc971a62fe561675991a675d2a6266b89d13671cbcbf136a319e63a1e4eb72369d91b998c79595915963a570751d4f9185996ee558d1b2aaa2a764ec315a3156624eb32b5ce5254728e5d18e6b8c735eb235e8e6f09b3358a26d8e8119a7aa2623cbf6ba4d23558e331cf71ee799c6f510268953132a63d69295a6c43a5e4095249d1ba4b5c8ba56cd5b80e6b22a4de91afcc709612ed61474940839a1d133791391accc8af26898e35e2e08993aaea7e54519d6a649cd7a4add9e45d0324f2b166559426d0b32de5e43946e516e7a98a728a32dda21aeab2094281060c9d57978a12dd0e46ce35f91b51d258725))))
(br 96
(br 97
(k 6 10 0xeb1ca95a7e29ce344d2ba3b1c236ab31e7a5947592a57171494ecd281915495432724e488c7435454f95d45497a3a570712d4953163a8a1fd4f4be3624e1ad7)
(br 85
(k 7 11 0x8941d2f12796a06bf28c28e4a2d66240ce793a44928e39d93b4b5032864e4ad45495152d6629b034d3e5d9e92797895acdee4ad4645d035fbd4958c734cf3968832452b17ef349869cae761d5431306d4c5ea8a848a566d1f64a2632b62862cf481cc4eacd)
(br 121
(k 6 9 0xa2c4c5f8936b87d277453356f0d2262ccb7938cd8d91346c69caea671cf47a91b4a896c34a92cd2b628b33149da2cc499859b9cbf1ceb79885b9ce50ace4f15)
(k 8 15 0x99ad4a993d945496a5d152518d759a4c898a491b54b5c9a26289aa441936b5349272d049b5d5224ad726e92c9c6bcc56a51c0c434d298886931a49744d6286d1f5ca1752a5964aa11b654a2e1d66913731334a9a6ef52267595334ceb7a99b711a675ade63925a2d8d3e22c71cfcc745c509ea9f0d338cba8319a75a38228eb254ec3dce392bd43d67a92c9dca1a73b2842850f27059c9dc6f518e9b276cd958729528685a8eb3d4c5254369222c9b34e766907320e2e59a56f522e599a64ae6645a4ca2a6e8da85aeb712b7a9373d495a1e4e1d59a41c93cf4a2cae5a4cccd2c6a3c9e2a52c41d1e3fa9e4895331d454fa8eeb10e5fb5c53dcaa3a57273364a137bfa7c5994e51ac62fc8f29d3e9119a48d1c62a7a92a36d724e71a8a63cae62e7))))
(br 104
(k 8 14 0x97a742766e8da9c9ba36a91521bc81c8d46cf2264ded64b496aa4a7a393729d26f3127378a391896d64a4a5b4712781a5b237591751c9379aac29d2b66880a57034d9154950734e264c5271571367b1c558a731d9aad1252b55526e624b4859388f54dea406262a6f519e5fcc513257276d87b97e9324f6b16f54e5a898a79389d2a62f597992f1ac93afc67c4d56b313a2034f8d8a39438da1aa78b89fa4f6f27e8bc34a4a5b1b5f88522cb590262481d66469d14e93a8d9e34c9d11586a36a38391324618b02a8ab456531103ac9765e4c52a4fd9aa725e43a26b320ea363b0c41ea6559159b8a7c6d860e7378984ddea93986851ea8b7298122661d644562661a4e7d0e655a6ef50db31519591153e975454d3131ee899873b332c0ad3272d331638e34dc8f31c3e91539c4d524dcc70f7b2a4c86a6f5726ef54ed9ab7)
(br 84
(k 7 11 0x254f31476baac98b6cb2b2a41d4f3e94fa2a62b718f409b6b5a4648ca29bc91aad6644ccacc56a13b4b56543c9d135bb3c4298a3148da172a49cd744c73ad432b1453dae93a26854892b10a5ac0c95d244298a5acb66212b49d0b6540c6bcb68abf0b793a2649d133486290b952aa455366227493d9c4adb65f38c93ade8ac7)
(br 72
(k 6 9 0x3ab0c434eabf10745da63cc38eba86b9d7e63c6f5ac8bd6481c8d9eb509f5f8a4afd665193b27693cdd451d65193b0d53b143972a16acf34ca4afecaad)
(k 8 17 0x30e476722eb738c69a3651e5aaecc44ce2e39461b4e47592aa5a9eaa2a845756a5550a10b2316542c9eb228ce5081b2a168ac5127aaa62a284516b2a5546198e6bcc4aaaeb593aa748693a3154d18a5add5559885bcec72cb6da102378ba6d8c34b4b64994230cd20ca72b0c836d31a314b5ba927aacc44e95af5a49311cb450953968aa1175989eab505aa2ab6f26118e618f524e91d64bab1b494e82d9cf494b4a1292411758b9755573a42d64559c65766ef55a87a8b47a9147a9d55a18e95274ad2eaaacc56d0b555662187471876b262b7b696d6a5eb4918e2a671bd44aa1b315a8bf36c9556de4c20e7baabab516a4ed5430e2e30e460ead716e8730d3a56d6495a2e34d5a508754ebd4618d3568d76553b45cc9246393ab689d2b579a2861c8eb351)))))))
(br 121
(br 96
(br 138
(k 8 14 0xab40d174fc7bc4ccd0cd8d8a955a8a45e1aaf11b7bcec738a4a869ed8ca9bd4acac6c377846ec6cd5157f332aaccab2514be9136ddc4499453355f0d21a8d913a2a5489aa6f24ec9d95d7ad5477d3d3d17e57c4f520a321d5f0d4490d36e322ac66c35432f15757c54d4cbcac70d998af284d98987d2a63646c8da073f5f95327ca940d1b738b3093599526dc6dee0af27967c38ef40d064edf42a5564ed6486d1c7797e57b6e5f3116b579ea508a9aceef4fcdb1eb994096321d3f45cdb0af8c95998942b3ae85baccdb0dbaad4c4f5de53a8636ef27a8f736d66ab1671ba48db2b23eacc519c639d4d1b0af59d152a5253b39c7b87d254fe53abd5327)
(br 134
(k 7 12 0x16526671b344edee5392f71974274893e8d2275225942bd4e5da2994244ba3dea230b94668cd514c244a546b4d248ad4654a4926d74ed1331acaada5d348d74ed13489574b53ba28a493e9dd2c96a76a9988a10ee50d5d494ed9ac5)
(k 8 15 0x53aac9d087274b3958c51364ad0336dae5798669059d24ea7296a62a4462b367a3649e9b229cd94ad54999c64e9b34517e4b4bf77887276564f56638cf74cd52c598c6c958c335c9133455543285ea59aac35ede8da74acd4c4cdae66cde7b172f27b93a515556c93b628953165a16a62e544a96a52d8a5d13a345c6759ec4c59a922448773945578ab0bf9bccd26254b29653292a729eb372627aaac579174ae6645e8f45538989dce71163992ef51ce1f5317797c9392e166f5b7abe6f1ceafade5e47d4c5de7f0933d54e73cbcbf1793d4872ce4e50d31398e54b952af719651ea5aa04b2a8ad10caa94e94915d3e887a29226b8b32dcab93a62e714e73ceca58e654a4d8b19)))
(br 108
(k 8 16 0xb319e5586ba8c9593666aaca4a56a76293129695952d710f271955967a989a254a56cd5b867c9c93a1c49d3167a6c37845d2d6ed7598b70a4c959aa94acb357895a8cb314f56e0640cb3a4a56a72bc5199ab761c6c4f55e27a66aac93a9d8a21d3d3d46bc9c2eaca9c9659eb34af5b891c9cb7315664052524a49cadc96fa810b7d9492df5455389722d6657d645395f4710e669659eadd871722e5148dbbc46e7ea7c9c55c5c9fcdc42b2e5693195ae24deba49502d75b9791254c6a6a2a37634dc5bab48da7e95a2eaf66871aac22e2eb727ab36288d9f5313bca92b454dee27537519534fe36b32bd9e15eb34ac5b95f1761c4c8d95623d1b5253f45ccf57898c6c4c636cf2a49f45d6e40ca7a87176189f2a5176289fd151b102b593f2bc8bac96ec314645b156715)
(br 104
(k 8 13 0x89a8d9e3bd27095a3a029ec5d4ec311e4d98624ea31eecd30e3611b428da9ba8ccd2ca1cc8780aa62625b791137ba1d3786889bdca74062eb71564f66e30d318c8cd8b896cfd37334c30ca22d15255561a3accd30e3614586c049b926ab94554d1b96bdd3d89afc93a364591946d135188bbd475216020939ba5f1928b1b2caa2c5ca4a5a50c9ca2cc4a2a6e5091b54d459689d5a553abc4dee4651b71861a7426cc38ca36e523689a8e7ab3)
(br 140
(br 98
(k 8 15 0x27a18cdd2b45cb35c439a3646c9d9589d8baa45b9865f49d93b94aca8a30d230d22e5988745843a5eeb49c59a2c91728a72acb330cd749d3a2ccab21cbf4bc599572735c59a573154b9c8b96e8990d24aa96b8e798a4c28ad74c61a4bcc32cea9c9dca2deab54d0d5162f5716334ece26ea2d9dca49ce5236b3a98d78692795cec549811d66baa4d2102a93e838eb3754f48d9273ae6e86d949b966750652150e1948529cbf9b88559df52349)
(k 8 16 0x16aa914f47147334f42369b1b481ab4954040fa56a466289c55521eaa33dd134e86ba26a921a9d5b85944a29d130da4bd133292ab38aa02a920686a755e0d281a4427cb734b5c2bb274cdc64cea69bbd513166af5ab3c4ad17b888508b454561a262898e30955f151ee4ea024068a2ad1b2762a852269515f255489d1258daa425636af568eb2baa4a1a4aabc4ebd56abf17e35d175b88badd3a274ab22e95d4c75a773746d6ad32368a91b4359e4bd2771901454ab25659c6cb2d155a1472dd0e51b9481afa394ea8116a8a8b7b2c353ac3))
(k 8 16 0x55e5a93c4ca795e47c6c4e95f170eb21e2a36d2b8b845b888adf4451d4da124616551532a3ad561a56489acc89a7c955a8850ee4a90a692265aa2a0ee4959d0a91081c6d176b85bcb62638d5f4504d95f1b48c9695f134a9554289b2be2b315488dbad312368babc47a631356afc918957191527645a14958d897c6c96a7713a28378db15254855991b10b3144d7e23c9da5b13226af49d6e0b459bd491d6491a36915a893a26a9236af56b3c91a362be2ed326626c91918bf2629126e562669149e2a33cb71b66526d4f1264c65abf16e5fcae26664a797edb2cb2b17e4da56b32fa458c4b3c8f9daa41a7311676d3097d2628b4ed52595151677548d263622cd344c5996a4ec9e2ec512759857cbc51e5f2d4ae1a40cb34ae368988b46cd30754096e9d28e5babe2ec3)))))
(br 139
(br 91
(br 128
(k 7 11 0x2565397eab2369b2b695a36b30c37298e66539284ad578af44c5f98f7d5353a22695abd52db09b2bcc36391b67c1c3e8e6439862773727414275214b5398faab898509dc9ba566b57b4c2766ca2c7f999334ee4e0ee9eccc4f5275591649c4d5e4dc9ca6eab4eda6214d925ea12bc5095ed49a4978c334cd36d26e4a8a91ccaf979f49dd1636d7)
(br 108
(k 7 11 0xcf3bc95bdc57b5c89a5644d092bdde2668b2bc99a96939cc57cac538ad494e71b6baac1fc8b25e5fc6daec32729593e778a2a4e8d9cc99a2daeb320e6195e4dcb2a14752569bd1497a93256b8bc90b4549626d3)
(br 104
(k 5 10 0x958d66d91b4d9a644d2759bdca3a7aa70b37b9de83c548995ecf)
(br 140
(k 7 13 0x5a9cab289b256ab334bf7a92ba491334d2b49893b055ef708f434d7183791af372cd264dd455382be269797ed72266195ed34eccc35cd34e94f3d1862acc7348faaca8a2ae123aeae36ceb1d6d7a493941ceb35e7641cd749b1499877aae461ee99a4caf899662bda6cf)
(k 8 16 0x27436d2f30cbf4eccc66a5e48d13b282be0f234dd27a38839cc89a7666cf09d24ecaab84ed95339db1448d27a389d166c795bdc54d3739853b5d552ccc55598e2cd0716a2a556d73dd3b3d165679ee6288dd945d9e8c535a72a1a9d2c8c52755d18b0d2551216acf1ea9d18e4eb1692511ae4cd3d5695212e8f1164baacc7628a4b1444c83333dc314e52a5ae639ef3d4e9846b84cd1b6bcf53a15269cf54e334a4d94668ab1fcd79e9145691b6bcbd9e27dee81069cf54e27ac77b8ab2d4c725d8aa11a62568da0c932cc77c8c3eab2a299b5b236335d689d1d8a44c2cd564ea8b2b0af95a5f0d0afa292751457d64f5be96949eca3d51349caf3ac95ee13b0714257cad3712a44cd23e99a2be8b0d17e89cb6661873b49d130f7b2aaa5a92a62c24f51ee2e923b2d64cd9e87aa0c7527e2ac1)))))
(br 103
(br 104
(k 6 11 0x1273592aa72b44354e436264bd439b828e6b55c4e067b855cbc55c4e0eaf107899eec71868994546e4ebf152579275f854aacc725f458989cabdb62b71349deeb3)
(br 108
(k 7 13 0x9188324e062ae2669afc35d4344d561ad4335c8f2754546d4d53b0c44e86c71a625626af25e9ea2644d1b7b8854a84124501202391ae80a06b21ac953dc6395f134989544cde27af711669afc9544e46b3)
(br 128
(k 7 12 0x8b25c84a149f12ea72cc8da46898919271b40c9ba8a4ac4d5e2bd2715e81c4d8e40d7e4545fa7a22909a6a149517f4559aa4578c32beda54c59906ab1ef1b4dd2249cb191959c8d2f4deb224693aac93d4d377aad48da6ebc89b9aece31d1e564913d68636d66ad)
(k 8 15 0x24e5e6697e2bcad4dc6c40926358ef6697ec32769695e31caf499864dc4c2bcd65f91348deeb31562a58e5f91b5a913578d720d39598a95250d394599848121a7112d49dae2cd069c93d72f148a2755553cef0ab29cb362c350716657c4efa2cc7d274f513a7a89d62a1446c716ba7248ad4e5d68af27aa921a408af38922b53369adb20e2acc78992f9ea6ed324a275ea2756a5d58a39525167453d481a8e4dd0d6deb48a3358d19a891eaa2de47b97e9d0b6bca6e4e97e548d353966c5be8c32bd7514e59b146992e57ab438adea9a1a59a6eb51ee8988b2ad0d5fa74ea167133dcbf1453092251672ad18e599ca44cbfa2a4aa909d559135494e59b149ea5e899396d8b3b78b363a6eb5b28b7c8c574a9489029f2cb3927ab7b5e9b19))))
(br 97
(br 108
(k 7 12 0xbf53d254f42852691cacd313d44d8f072924a87ad243aa8493c0493cf420a9250c9502266ab29e7aa7aa7116b3ac863a9d261a663aaca7a3b5c274add14c746d4e29d4223cbf44d5613b595149135c9f4e56703)
(br 128
(k 7 12 0x2ca2ed6450ca799a5681266931275a93a6395f2314546d5e184e505bad5353a2b58edb16a57853a84932bd8f0713a2464b49ce51ea276b2a2e64921a545309550b5acd9d4f9c856abc8aa74a993a55a36b548c0c4f8774f55e54d4546d7ed3040ab2a3ad4d31b69d998b531e5e4ee362a68dad4c72764ed7)
(k 8 13 0x13d3349e966a127aad0a1a38ad1072558ea19ea9c2fd13256db99856b9c9da3663b6c3d4b259692d79ea747592e47a364e8abc6c9f5f91b2929d53850a93470e35948d563ad66c5139435265fd53435394e89d13a9690750e722bd2d86a9e8e23663a9c246066da767a3d4a7cf4a7bac436b6a1b6c9797f070d355bbe2ad116a5987f5790d334951235598e8dcf43950e4f52b4753853cf5334e868cbc951b6b1a0c328ea9120e9f26693d1e2ac128a868bcd4c579674549849efa86cbd132fd3a17e9d28a8698ea7a3899aa663a74a79e886a8aa72d4b31ae8392f4fda675aad8b19)))
(br 115
(k 7 12 0xcd3dc63cf49392724ea9206b52bd7e49d8f0103a92b75516669e84ecccf74f57e1caa9bdd3d6384bb6cbf09348d3375a9c3dccd4bdd695aac54dd64ae4eb362c64206561ae93afcc7819234acc731566d916a5095e2bd2733606236a709353b15337587ab949f20c93a4466cad563d4a9ae29127675a7c9ed549eb5c3e922a2cad66c1)
(br 128
(k 6 9 0x17f1853d15e9d10a538952153d57a84ad07d236d726d1355957524a113a4dcecd753b14819eabf8ad3089c9394553a56abcee46d379eafc8a94544d0a274917a8af6998a25d7eb3)
(k 8 16 0xf718e66a9c6382fcee72c34638c74bc6d6a2550d46d4210f1b12250c348f5394924c7728448cee452868991b95d8c5b1ae116691f506715584ad2f0d5148f46d66c51495396656ca3a9c49dae48ccd3d5f93b56d473dc57cf58e9d01848163d1d3d538c77b88131cb52a4b314d3f97eab0ee9e886a46ca9332697a9e47a7a9993fadcec19aab959336ba8e14e59c353748d258b1917f3952720e43b78e5498ab284fe25c932fe3b9ca7fad850b1cab46d379e89bad496aac55a868e4b53b284eb1a49e9ca939996949c8d8836393b49d56a2cac57b942ae92498e55095f47245ee1847749c2d75aa6cf49592293bdc6bccd3a2462ac11eaa2a4e53a729591506947a36a756893c558249d334553d5f84d2729d1392b4ee93ccd3d07749d3d48a7256c5566d1))))))
(br 145
(br 103
(br 108
(k 7 11 0x3dc246622b64eef26e9889bacdef0916649ddf151533bcbf31c63abd462dcc709b46d8eaf69953146c761c1c8dab62aece49cad14e83b0cd618ea72a4bf3e897aad4524a9ea9ec311b9ec9d6612253d8693acc55a9669afc8d93a549a6a798c0c4a9524dd3f598a315e56b1ca98389ed753f698b32b4c5aac96d4ddf13)
(br 132
(k 7 12 0x10e5facc2d4a9599365f94ea310e31546152a38698f072624fd0d6692729f4b2cf5931d534350e2a50d5fb8c9f931938afa78854b49d2a431ece86aa6b58394f1dc852be36db2a67193f27eaf28f276d8db69c4c598ada6eb3a99134de7e276c52d58ef7)
(br 104
(k 7 12 0xf71035196e29f0359bd429f035996e1ea43a74a35fc9c58c4ed55472b60686cc45595a598f75493a272b72fcb351c4c439164292f21d136389cafce341d134e88da9c55bbc929ea4a90b0751b0c4392a869452ab2753e2a1163b96653b6e3651d4f4dc4eaa655a6f3f49c4ee7e93b8e262de99aad1b146b70abb3aa727117438384dc4c89a36b37b8b39ac51c9c8da9c93ace06af)
(k 8 13 0xef36c29c872fd3a5ac0c44e2a6296aa912a868af5485a99a9116a4ee055115e89aa6e29f24e98931ae93f3befe2757f549132445a93a57bd4cd1cf31b8ab45755e9f8b524ce7778a1a62af638af20eb5818cd2be1a2269339d0328a44e2a92abd53471522dcb2ad5ea10e7acec22d66e708759c0e4e2ccb52aca3618b52b4a957b94b6aba5756d3a8c52bb45be85a952251cab8906ca16b7116a9516aa9a6ce43f8c34594649c69c4d0a395220829cb0caf27e2ac8f818ab2735359bd444f32a8a73591793090d40c933127e728b32fe06915a8db166254db4f4f757cec739c6819032cd5f271269d9534365a2cc71cfd0d57c4c86a0731548f54c45a9a681122639035a8914e55f5d2a3710c2a89659c8651b522e50af9da2698aa55b01))))
(br 97
(br 108
(k 6 11 0x1274551b22a8db9c6393f69c4c59a561394ac9f53cbd476394f93855a372f49d7f031c627e0617c80a72af0f64dcbc9f639035be5707)
(br 132
(k 6 11 0xe741c3a90d5a92aa11ce83ab5330af2fece31e8e2cce72fe7e838b31caaf1fd3f2fe4ee31ce83a4e296e741d27718b341cbf99a7463a5e4ae7e4ae0e41e4ea725e9390d4ae0ec5)
(br 96
(k 7 13 0x49d3f12757cbd474ac9d95f0d24e57c4c5b95f1b41c0feb72be5e73a0e99a4c20e9f9991b25e309470349e8e28ec72ad1941c81c6e7aa7127719993467a41e669d113b8aba409594a92f688e724e55bbcdb58d0625e93abce7488ef36d0329ee7a38ef40d3f15)
(k 8 14 0xbf41c31e96ae9073993f4be729389566b8c9c8f5309022fd2213f0d2559a24c7556c544aa1a31d1b56a9c5998e72875535025954d86a745f8a72cdce39e4e4360ec520e49cab2ccb74344e52757c4d1b24e4bd8f07718af49cbc8a349ec649d0e7ad1c2bcd33b907bf94693ccc31cab81a373d5392724ee305fc0e5e40e4f3d0bf97a0e93ccd3a0aba3a7ea7bbc3bafe2467a51cbc5393b278ab4498ab2455a72ac9240ea223cc29c94b17f034648cd5c5f93d57d1c2d6065669631e2b4f7382858e57b8c6395e51b9c5fa56eb057946a726cbfa78a72cc5aafece4e657039783a92ad313a51b6c4eaaa2b6ca2bd2a5ac0d2b1554a96ac78393b3ace718f0720e2fece5aceba7c0e4f01))))
(br 115
(k 8 14 0x75a1a9d0af8aaa47b926569274eb1ca68af16afa5d545ae9151c6a8a2b7d5152a38ca786847a1b1554b344add64dd2b6697e244830fe9f28e9ca564fb1c4193e1f522bf5491b0a948a7295bad4e2c69cc9d66c51525695e5d4b55566221c9528e4e0b52a61a1a49b21d1eeb146af11e86cc49fa07275f85b58ea909154afc3eab2b71524ea9c75ced311672762c047196a5c53a28ca738e1a2cd0d28e8daa48dad4ad9f8bf36cb328c4a9275f90ee312a5abdd8e49ca8d4ca9bdd3329d9b0911b9895e16656a1c8dabe4e50d3728a4acc6124248dcc48da07275f98a4249faa71b2124fe36a317e56c0d9ad90a99b8d998a8651d2b14e4893e54e56a3d745998a49b9472a8e95aa63231c92ac6a3a0c913963618e599d47aa0c59a7caea462a838af49c4dd1b53b3606c1)
(k 8 15 0x1fe2a718ad53b1c8aa7613e95b8ca75355e29e06cd0af7194ebf25e938a98990749e76c513e9595a46c27c838aa248ca1a8da4a8a952e329d6e29c1062a9ea669d5f8e31ee9d236a759b44569521534f578af2b4a9899559892d15f4f0d23eab2eb4c44553a56b4c5794654b456e598a72ae96add3b16f134c58a40ca9a152d3d496c4c7aafe1154e95b2f0f54e95b373ba7aaf25e9bcc57f0113b9593b98a864c52f5b88b1eea5a8d1b838b729e4e13949d3aaf127629ef3b13a53cb46292a38cf75aa858e1eeb72ccb520e97b15a64bd074fc71a67275f8a195395bdc8da9d9b092368390759483d5d425954d968ef49d079d8bf1ca48a56af0e541a56a12573b71859a7d2b24495a870941c48c6dee49d2d4ed034e8af40c44d5e9da069f20c57a462ac1))))
(br 115
(br 140
(br 98
(k 8 13 0x55c87b1a72b3335311c62acb375947246632f26ea9a8a66a6333145558ab24455a6e623dccd26f2f2fc4de5eb30cd8694fa2a6ea70a72fefea18f697aa5d72b25e539564bd5255d2e2a6db38cc39fa67072c6a39ae5146392e60cc65639472a1ad751c5257f2b5b90d07739522db25e5fcad4e24440b5c2890b2b51d531b040a6db651d394adc62fd3e3344ad15310caa297d51463b12922fe578119a719d6c14e56e394c74fc58d4d6b9c69b89f20d39a1b6c3f97e4fcad564cd3b2673753d4326ea1c044893661d8caece4a793e5fcad6727)
(k 8 14 0x236ef28b0d1ae496e30314f2b095bdd1555b1c46d2b5393951b0c3aa7249d53959ae12b314fabc939478d95329d3395adc49849acd9e6690125680a54809ee8526e99a0e979339388351e37155f93d40424ee341a5680a5480d144fc548563aa4678a95f8195ca9128a8dabd862068f09381aac53a2a44c6d9a454cf63ab446d2b979031eeb3678ac92703206b310a8aaa50d10aa2a4b2b5f9274ad0324eb34345190e816190346d2b17e51c9d8e9d28a3aa2a3dd2a7a91522b494892741d035fd3e3d5454f5ae31c97a0e58e4edb30c5498f1b22a4ac0e8e24e9bbac54d4559ccd1b50c930a1a66eb40e6e35e36a7728b2c9d531533d5272bd663acaf336ce3d68698bdc515c653d1c7a92a514c22249d9385bdd6a672cce56c1))
(br 96
(k 8 15 0x20c91297471ee4eb6c28cb3779b6a9ccca39b24eb0c53a7a629c72520ea1a6e1ae57986692ab091954a98acd9e828db571a7a6c92b555143ae563adae48b1495922b598834cf46ba8b2b18b31968f71b4811afad2aaa39af4927a7bdc49e9eee592c6c4f53b53d2713d98b0c61966f5206cd057cc607473a9630b1c6dde5488758d4781b348da4ec33d50649d3340d3e0b240d1b98dc55d0ee4cd1ba99073dd1b5182eacc3b97edb93d252315)
(k 8 14 0x2d52f14e29d224d89b2bd8e6184898677185535fcac5f9862fca936e0e7b8db4bc679864dc56cbd7f0398883a44af30cc599c544cd6654cc761c9c2dcbf13adb15a2cd9e2ea4eeaa95639331574352d7ee318e2b48119475286aaa55c62059e50d3ac393851c43ab58e618ad5fb8c568ad498de18f37a3b3c71a662cb4954e7a9d19a3356e5fa9e3709095718a1b9586256c3928b7394a1b1ccaaaa21365328c730dca1525f986d72850a4ecc349ca3b358b3d10231ce5938b79da8b251ae958a728cad2bcc73790320654a4454a0cad25eaf9ef2b498c71166395b2b28aa95bcc42a5ae9d8c328e4ea2854a4cb798cb6364c53326c297315fa44c330e30ec69f9df2f41ca5a7699c9c554ea58d47418a9489ab5dca756c6e2ad9)))
(br 103
(br 151
(br 140
(k 7 12 0x34c7198f4b1a75b16e59a1b331a6638db4fcb37a93331d262744fd52e34dc9dacac757c4c4fd71435b64fd0d5b8e3ab8b2b6e923bd1322666b6d2628ee328e4895adb35d5f1b0af8d97d46e6669bdc6b95d436ca31e764969259c9f31d5f07)
(br 132
(k 7 11 0x59ccc28adb1124d97f0d999a6156d717d558a9a2b6e7e59432d144ed2696b14b563c4c55ade63c9c698ad1537d12256a4c729ae56dac26dae56addde14f4f50b654eca7d5c55dae53966af29a4e8d718b0159d25b71b)
(k 8 16 0x40ad65b9b7271665fa865f547a79de146c3156af839ef1515e2befa41c4e4914c556af2a68a13fbcace98abdc61393e96698d1498a737d38d3a9b93956c4a98657aac9b63c4c999c6156af272c3818af839ef0d28e7295a6457b1b74f3dd231b1514fcaf2737d0b3bea7459d143a95ac74de2616ea3cf44996f318d82aad140926aca8f030ad8dbbd078ab640a96dd9d0d28c9cac6a8a5a514970b52a68e254a96d926ab57c0c2acdb3393957a5ac728eac8a292aab38cad1792cd4da29c6a925ac76dcfe2621a63a7eaf2ea2a4b5b1aa22d67e126ab514c7156e32cca757c0ca895eb88afb3c1cf78a8e330d152d6344c7b3a7f13938518b759bdc8992653c89a4efa15b132fed6a3c0ca4b424093f2929fa4c81b59495b903a3b8c1cd52488911c6539669faa459ab55e15e2fd0aa96bb6e3701)))
(k 7 13 0x26257ab43b95ed712a5493e53ee24fd4f9c9af132729fc0c35e3677c9ca58d793c1c15b1b1229cc4d5e44d66d11314ce264fcb7d3c5a95e918d9491df5593c2435c8489faa626c52cc44cd729cb3548b356abe3612a6295b1b44e6215f1346e5b01))
(br 151
(br 96
(k 7 13 0x14296c4c22945436c6bca6f0725a1967aa8a8f1b2ca0b5aeaa2af8c94b41d1992a4e1cc8324c6b906a315eb38dbdc434519ca48c6d8a44d2733232939ca24a8ca6c50b0ccd418c344e5624eb5394c548b8c8390786899a5ca949e2621a54b146292db299420d2b4ba9693ad63681a74aba061268197565aa844a7a93abd0320683a390322681abd3e1ef5717e9340c7babd2315)
(br 132
(k 7 12 0x20ec58cdbeaac7bb1c285190a3b2cb58a2d58e5959a12650a7696b160e1472d77c3449886d8c712cd8a15e851866298e9726662ce4a2aa53b1318a4e98f2726655d954ec9d926452e69daaf63142711de5bacd8a0a1b9a76abd8d4d2cd4e1534539461a14b521a5969254b153b1b)
(k 8 15 0x954955ee327507083a758626e9f152834e4ad5b889a0e9d23c48aad7e1229cbdd67150ad4a8bd8b37ba44ad8a89d25531456ab1b0669168aaaa4a2369c9224fabc48a8e2a3dc8915e51c5461a750b0d12217e62a5c8540d394e8bf30d3d5789d314ad638d725a42b1c3298a4a9853d5492d40c2855e5654d554c54ec4e1a2dc4e55e44caf5495ac715e988af898b3c0dd683afc41d3ac3276abb162a2bc2a5aeb70a9579aec7054d153157885759aebf1d689aa210ad754922c50422fd2bc69466bb0e3701086ad5ee8da6261a266b8b32e2b517e63aa4d11d62a5ae89a4eca18a5ac1c63c4cef14e6b98f1b9d8e34f52719af73ac568ca428a94a8915ac6d5e46d4b49c93d744988a2d9669bb94718b52da9a5b55959a6f75496924dc5591ecd2b5eb19)))
(k 8 13 0x93b0c4adee28ca953adcb315a49a662cccd30c4c56a4ad52c77191b3bc8aa672741d4e46c6bc4c8dc9c6b8a791f81516724f8a748c1d8b1916562a5a1ef0d9590731e262450731e3609f95a86f7156ef46c8db34c331e4f0924a1df1b1270723624e0e89cf489a375120e77a275b6292724f5524e9124ee523289cadc64246ba1b2514313b2b84c9c728af6b9231b7b8f749e6624f550af5c5ee9109b30e0e81a269f8ab0461829e7e47c6d8a2dcc59b895a2a8db15ee46d130a7aa636b730daf01))))))))
(br 108
(br 115
(k 8 13 0xa72ac5ba74519eea918e5da848c889196ca48c43e552a4668aaa8c74e9232462547d8baed430911b538a5a5f1b55846e5eab12f55a8497aa5762ed6625eb329c9ba4a95a7c46e6e2ed1b42e4a97a1d8246c92a574b23695cf42a6372f5bb5c439ee2553a1c69da8c87156a15d843a849d6387b936b311959a1c719254d93d4bdaeab62851b5d09296859763cd5551a1c50d0eab60897b5c3dd424ea6d6f270b6b196628c5990ea72c93d4ac43c96c221d2f4f459a5632454958ea8ad95552b325a488ba5659a144ad5659a558a24e9ea966b2369188512566be8ea9521c207193ea0e40d3653a8d3a1570312b1727a4a9476312581a2e9d25e4aacc97a4a91a4e8750b0c93a9e2acb79b855986958488524421556a1928a32dc2d156629524515250d967acd)
(br 103
(k 8 14 0x8dc2c979e683a9c195464faec28e4644de621e1649deeb30918f6b350d13979de1664da6f2f28d1385aac91923be841a6893a8c9b5d891df54d31d4e42d56950a4c550122a929f51722e8b599176190311f175591730c919868b9451e9233790620c6f2faa29149fa36339d62a48c4922e455367ab321640e46525154f62eab4ab3424637c94fa4a889d554335d562072345cab31d4e40c851278592779a8c3990a35c91a5f553ce4ef7103918d78ba5a8ca556624e7d29c771ee79acca3b1c6bc5d6e9d11b4561616f2503ed264b0b27b171465d91b42d6f2f6b86ba9648e7a6b1ae42d22494b73e90aa3166f718e215668793885a4765123b2a4a48c91d962a26c8925c8a7d04592a2a6d27457d33b288a858982dacc6d1f48085abe99479936293253e9159aa9)
(br 97
(br 145
(k 6 9 0xcb1a6b712f4d94551e5669893a74a171b1c4f62e4f64e71a9c6385094f0314e5bc5c4ea9a2f8dec7a783aa9ac79790331d3f07)
(k 8 14 0xe351d3f49c9789d32e4eb724e274c740d499292595b5c4bcc12549d6385b93ea395c1c6293a8da2a304a12756e28493a5eb34fc9ecadaef329e3f93e13e4b9765e2cc47aae262cc9f2ac328faa74392f0ca8744c11e59e5f0341d4e4950b41d3ed14889f668858959fd1b79a06b30ba9dacebea9aa7143558b3c0d0753b444fb352a2cc6ba0ea708b25c9f5590753a1425d56598d741d4e956286ba54831ae638d7898f340d2ab308744cfa11c5b34cd6b717d20f4d4a8ab34c833590ea74e92b4952d12d5d96e2fd3c66cfc4392d4a87a8d6b79e99a9f0ab21c43a9dae9584e98e2ad76d740cf31796f514ab46cbe2ac6bb1d3f2f113334aa3a98e31cda1775f52c8da06ab4292e45a3d4317))
(br 121
(k 8 14 0x29c3352e2172527e47c4dee4dccb6b9254f4c577acc45d2e7b94e51b0444c9b77aec478873356619660c9c92a7acd7b825e9121d665dc9d4e4551945cb344c6297659c9dde4fc4ea3669917174ac45bbc9fb2c9f996b36baac197177a8f713d5d937495234ad67176689fc5cf724aa293a50b444552243936c125685a323348733887455193fb142752d599825494ecb2c660a3221e2e26c8753aee4e22a8caa48c996ab0878b946c122e60996b36ba7c22d5635d4e4f8a74d89f44843a96f50a337a9e779f445e2693cb435cbaa6cf49993e4eca98a3565554f6932759a2f156090b4dc1564e8724e9b146d71ae7d1ae69bd5424fc6bcac93b9421dae7a8929157d1d627174e85dc4c194858ca2a1a545564229f64ad72563291353e2a19420c7db0a924592b3552b7)
(br 91
(k 8 15 0x13b226d309795b8c4ee4af7256d71ae22d0a27d2b44b147a9ca1e8aa4ecda2ea4a998e332cd73dcde3d5a244cf549cd712d7a9af711467b8f728cea35cbb3b5344ba1cfaa124e9ba26595555c4ab4ee5625c9d90f278089f2cd2b96872a1c659ae7592a74669535252b6baa4a4a32b2a8a4e93d3dc7b9f487508cb25621e8ef70754eb4c54942ef89855bdc2adee77a84638f765a75ea1564fc8f65bde4e27c9790ea71164f94ec511b26ed33993d26f135d8fea1119a295992a2a29697d15591a50a27f132372f328b322cfaa924a49d1b34e7a34e5e46d0e1cca949e269d6b8d73bc8914532a4a8aaa59b17)
(k 7 10 0x4fc3f92b9f93f2725b4734c93a2a92c0c0de9f91e9712a66a7d9669c5c929554b43f93f25639a6f713a5249f23c5d9bc8b5085dcbd3725f1346c5989f639772780a2a644af93e47d8454d243d4de45a864ad7))))))
(br 84
(br 121
(br 96
(k 6 11 0x4ae165f595556361ae9386a5a2babad647d8cb140430d4b51962d143089b62b945b88cd5d264646bcc5ce1af318184fcc454e63591ae56c66762aa9d9af592aabab5acd15d5548a1c7552ecc69315)
(k 8 13 0x452b40fa4559b3c67aec6b93355d3b6699eb716e5dd545d97d5b9698a867acc6b99eb72ec8b4519e36d6e8a94faaa14439ae27c81926cf2dd9a33c2d1965d3e8cb35ccaafacf48ad422d661dd7614e4db5db6263494b41de92d739d5649865c5cf739c4cc89c9d1649cfe7bb5d3e07d29cb59dc6d2705b8da468b67b142290aaa81f4cda4c94b5308898cf29cf76bad5120d23e91492a153a2ccad2dcbb292cf8ac848d89d99a8e8093b5d847c9d3144c3e93a3288a117152768a4549d92accb708aa033b6ba26b567889ad41a64ad09345ac048924a9d6588532c3ae9265aac9f1969d8db32d3e49a9ca589b214cba4a762aef74f83eab34955926d713124f5959d0e24c98aae5ee714d26c8793859a448798949435ae89b3d8b19))
(br 103
(br 144
(k 7 11 0x53dae714644489f244d76295d4f62a4546b922c5ca8b462aaa0d6bb2b442e4aaab5c8226d130828c8e2d73488955612293256691417725455099d82750b551221a53b25233156b842e3435e0e71d54309254e912ad22a919399b7d06ba244893e2a7176bcf56a19ad72928ca458a1973d1134ea7a85316ab4d)
(br 140
(k 7 14 0x4dc6bcfc6bd3cef28aa5c1c8aa8a9989731d4d9fc4c5d98f031b6518ef40ccb93a6238cdb3de1224ccb89c8c5367a0714dcb399a7ed70b599c24514ab65c9db62d4928c75a98a674fc9d89824597277bc5c4ed766391559915394c54392718b317bb9c6b8c5a48b72e7134c489b5d2646c83c5484949436369fad5253145db9676454e5315cf2f)
(br 128
(k 8 13 0x39555214aaa6f4531498c545da064b5319fc4c336764dd3f44e62968c510e66914a48a3c78e54fed65256f6510e51df64f0b13b42d1521cf793b9c848b53159a4d9494fdae3dd0338d2d8682ecb7a29948531481a7eb5898b2aaa62d2463d9ce54fe4e59c4899b03434cccfe2b2f1b653d9a7b85db5d13236b798e5554fa2b6c4d99a6bdf4b79782dd673d166be96f2f3346590b1322659bde4e3346b96e9ea266daecc70936dcfe6f1719a8990a44ccd5a9ca49d133358a4548a9ca62e542629b3372a4522666d346689b7dc48c720e2447e114713994eb51466db945b96aaa8435666594e41b2a161222a2d16a4298a66e5448a26214e56b5758499b6524e98df73323)
(k 7 13 0x45d1b53c59961309131312f48d770d06b5d89f638d759cf40c3131770db291235cad1ae77d9456a248b450535653e90ebb0eed715522ab51239c8bd858155446e1635c9f8ba5f4d2264ce2e28f178da5f659ead4b292f4e8e74bd27093359b7179eb944bcf7868bb2de2636c73989e2d548bb942ecf74b473c9d13b08b7558b38dd9446d13858db1ca5dade2e97d367a2ec6dacd3a85))))
(br 91
(br 139
(k 7 14 0x10b2a6bb0454486dc2c6daecf71336ba9e7ab528e2eccb9eb9415999a8ed74e824e59a3765b08a750933a4b5e7a8505b1de7649a5a1ae66c9515a4b042853d428a688a891af3d5a82290a9d4f64a564cd8ac8489889184185ae9329c6ba766635e8e32dee23d672cca99265393ad79ec6410adb3dc214b539c4d9649d8e3dcdb669454dca4a773325e9bcfc9d99a9e8b397c6cb293344cb39ea5e66c9daf01)
(k 8 12 0x72c6d13454838bb8da27090d78d8bb89a2b2117671859a14cb53c64969ee9b9964fd4f41d136b99b01071a3c6313a5b9d9421af09428c14265b2f22621612608856399666c8c428c62855613e80ad4e5398fa2ec90b1cc17592746c46cbb3d11593a36a313a46cc613b1955cbc5aa8e9ea2b216b8f766b9c4ee2aa28ab1af3b929ca11246d2b9ead444d2b6ba148da5e9ba56e5848cd12f6392f6b99aab1ae66cec6b99a8780895b5ccd055b5e4aaa9144267a8a9745a885aad36430b))
(br 115
(br 144
(k 7 15 0x2440c2209f4ac93632b6a7a4647d4356d0ae54ac8d72099a6456d4f72a45149c0ab286ada1067a5d19a6bd5435ca4ad2aa974fa31b49556b20f719524bb488c766c54aa9961758a63a1427e7a2464e2452b6686128e85a251521222cf5aeb5)
(k 8 13 0x2373d3dc1ca229f4a1246b36d897c6c55c9daebb27a5ab345aa8ac726245e122672f25f1549dae28c8bbdd9626e4dc5d2313648bdc95a5a3ae4693a1c9fa1a35e2e91a4f2f628eb49d0963c0442e4e175ae48d271aeaac6e6242e5a3acd709f2ac4fbacd79ea5b653288dcc68a3ac43c9dca2b44f956cd27a5266e21d3b98b5e2ac106139545454fa5987d25e51995450cb15215ae1f4d70c221cd79eb941f5af1513a8ad1582236db4f4f715a4eb94b2a1545658b327e9b26e8da56d74c44fe765594f1fd338bc9c5589f2ae4e57c9f2ae62f713748d2b7592b6b8f7988ab2ecb393a1c2b2ab256b37591b6b8a1aae4e1f46f29e632f0879383baaca72ec83758ca9a5594c5af3d628eb2027d0fb1525698a7636d3d4be4ec515b51cbb405156d947452158f19))
(br 133
(k 8 14 0xdec53952524b3118a8aa4a4959749266929158b9169324a4f52525e2e63c0c93a272d0a1439221a47d244a9c9c8daa74f565ae495d611e9fb1ce38988db5c8da7ec766c8425a49d865631e7aa4845a288d98f3d2256a7289595346e7abb42c2444cc5257452158e21d136b91335ccd8bc0449d3e83931514cb21acd10d97a7a43aedae1f45ab345acc49692d2292d3290b4563875c1c49bdcc76089f3acf716ac72267b9495d98e66b5e1232d07196f712b41d3e5db1c2ab592ea9a495153289ec95554548a08f65a249ed256a2ab592450942b5e42ab)
(br 145
(k 6 9 0x4fa5a42942f71275d98a21cf760c1c62bbc9da4298885849d6277194858a2772741d96a71ee8a8cb29e9fcee3210b133ad3180841b14b54555590a12c7)
(br 151
(k 7 12 0x11323689b5c8da4e75c8458d1b3967635d494ed0a26ed749c64394855593a284ef29e36a2c249391546d17808a75246ba4c9ba36858cb1446dae28b4d45e26236d749ceb908932148dcee3227ab551612c70ad329452291b6291b90a12cd0de8490998933227152da924ecab23222c5d091ca6149a5a31e06c1)
(br 139
(k 8 14 0x2ed3d45489d1c2eeb68a87f23cefa3aacbaa5a4e9ee839df6f286a5a9e99a8e7599b1b5f44f5ae4897635c912ecbabecdc95949a3ab65d8cb24dee27693b1642314715241b58acd0e5b2d667a968cd27f3b49e2ac10857b93a53896926a29942ad1b9ead4e509a2ad1b9e93a855dc2431d4e7b94549485126e51266120649a245366f3d5d89b24427b8134ab2a2922245968510a5d4d3490911aa7a72a4c47a9e9fced8b1918a6687f53e5614f3f23ccd2264ed496bb14a494ebb99824d1ea7a26bb2269da9ec50ca62b366f01)
(k 7 13 0x12145577032ae267574793345499b167e404465319ea02bba7c6c23d1b5d901306ae236c59fc4c4fc8098b4f8d9194264ea719623d2d4ad8a27c6723c8532ca793ebb8c847aee124f4aca8b1560c1c71a7a5262a46d13456424ad1346c9ec1d2753c8a9c73f8ca12c717662a2a849071cb1b26249c558246d1590bdc4299a334c5908c516d2d6083492642aee32ef)))))))))
(br 132
(br 80
(br 115
(k 7 14 0x55c6c439260bab28ea9dc9d6e4f56646d2713a8528d5628d1b49d1756b2c2433b45d6a29dca1752a429210be3fa4c4aa7d960ab97c5c57db655c9c1d56e49957216baec5da5e2ab218d84bd3b332865393677aee2e484874ed179189d2ee4ec31b650e7a978bb13b2742d2f9085d927c19d456a1d3b9192725c97aee364dc2ece5d09b73d8bb1c15ab53d5122692745c42d967acd)
(br 97
(k 7 13 0x4fcef49c5d9265393a29c9daf8a2aee772f0c71aeb53a8754052635d3f093b5e669ecbd3a25c9eb1c1dc672dceaef0d736ceb9ea0244d073bceb3aa3c839d69f5d897075cf563484eabb09799c8f9eb1c35d0797a754f1727e34cbb18e6d2749592ba4ad42ae5685b285b94f2745c4f91ed7aa88b96e6bcadea17495a2c2c8b85dade8f27e0e23c9f93a7e41e5f23)
(br 91
(k 8 13 0x13d4cc6b8a35f0855d98e69aac9f8d332c5db1e9a31d0e2572f55c8c938f7639a64b4f72272f3bd275dcec4fd2f6389093c5d255ae35c6bc9c1cb27485ae49d8e511ae4bc575258e75a68db34c20dee93b2cd7438939ee7f23c4adae63cbc63cfd563dc95cbc93b2c25e7e97a4ec79dc2c254d239965534fa05fa79279fa7449a5c34ad44a93e3791ebb65853a02b50939e955a499644c42cbecabb10a9f8b38d97644e4e2547f57d3f4be669d6b8f72ca256029e93d3dcbf4f2fa4f69a2d6ca2d4ea7f12a4adee90a7a9f1371af1b9ecbda6256db1b70b2ec4aeba39976f71b67b92fe089d11e97c2f1636daf53507aa92f59cf58f17)
(k 8 14 0x22e9749c0fecb4e93b18f174be7a1972b35d12b504fa5e5d9e86f4bd3a4f49e9c4a32464f5498b8699dd5496a77452a93d2ca7d12737a5e9d7288bcf49da2f0129a9d4a87329a57e5e52c5b2ca6f8bb5c4eeca5a901a2bad0abb22e45da61de93d353b2029ec5d7649d1765acc8ba8a4054d4a9ca35c9ebad0a2547a92a7125e9fa8d8e21596598d73dc3aa9ab286d2549e486de45cb2926becad2148ce6116d793b1c1cd276392f69accb2b34479a67b885b2839acad734dcaa2aee16ab))))
(br 68
(br 86
(k 6 11 0x516668091475286478b51d5ae0c77aa8a4519a755bc2c1accd12696cbc90c8c63a2f0b5a8858479472127e462d146457a88f35c91d54eacf24693849ad49519a758b8f508343a54669d58e46ddee7)
(br 78
(k 8 13 0x4359e6daec65adc859236dd641274fb6ccf9da9231cc11aeb7739574b68a5513f6583b996b78584ad55a49dc14f2f5da573b27e3fb2db60fa86aec8690e8311365a1697b5d9e19e29e5ebb13342d7d554aacf64293b5d0173ad46d8db1a9166da86a5ae71236d83fb2cc1715ce85d554522a5433edac08c708763b6ccfca863b9c6bb3caa8b72c8b76b9544dbe8cf165a9123aab539923221671f259993d26caf5)
(k 8 14 0x9525abb4cc7a92b3d12b49bdc4eeaaa292adb0952566bbd5455b87d50d570b14e0d6bb51cd718f653a89f35d477a8a74a85d3d42ae428b98e75256aae709f738f51d56e176e721642ce73aadd2acd07f5352a3dd2e1dc6bcf527538a73dcd712e4a98e5553d9093f4bc7f35e56b7859234bd0b21624e5e9721691a8c9094643a9d9e0b75da562ee2e33e5e1de16970cb4ba4c9e9eaaa8d7a6a5446e5e85a46a310bb2afa9d9ea1f50d3b92665a9db619a28ca72aeaa7507d4352e20f0d3bd463bd2621d2a32d4ebb12e5552a46cab25d9e858a5c6d4ed722e63c05ceb5)))
(br 72
(br 86
(k 6 10 0xbec5c35e16ab2468b8e54849f9ca90c8c77cbc278d717be95140465aae555319db946516b3c45e02a88729dea31de8ba4e8716677cbefa39493a2e59c048c96677d445ae7)
(br 78
(k 7 12 0x22e7bb2cd72ec4fc7f5a85525582277452d4955db6c2cede236aba589f1fcb32d64e38cf71c67bdbc4f2874b15727608952d4755db9c49d4e6b91748e0e1bc7f73b0c13d573dd963d87f46c59bdede1eeb19aeb2a8ab30873989e39d963dad4c3a587510653ad44194ec31eab29653d5ae36ca3aaace4e22e551d576cf)
(k 8 14 0x1669ea8a652549e91727af785aac5246922f3d514ca4a8932cb0b48ceac32ca554598d4559f44fa5477a6259632391664f956493ab9c8b8cb2edee2edae3047bb2c599968521611b53a154b6986920ca71ec53a15764ed0b65cf449a7669997516d823d7680c5d2311b6bc2d8613c1f6967313e41c6953c9c97a168ba5c2aca785a4607593aaca725e2ecb1ee43a3c2790b359516d9ec2ac935991e2367325cd353a159e5fd2739424e87658f721d9e12b1761c0433e468dd44868e598a9252c9749e023dc7d0f765904721ee7d249d5ceb5)))
(br 96
(br 115
(k 8 14 0x4b52aa29755571a612da45c71c66ea5a917486aa6b47bc8498917b08e38cdd4b0a628c885db55d7a8e35b52dcaa54b518e93a2e2ecab90d576a16a45eeb612da2ece3176f7bac674275149939498c8bb524719091945c5b94e5d2ba29c6249d17c0a5b954a8d751dea24e755a87b977270bb38b53211763bd4f1baacf45da167b8aa976b3498ef2d4b32dd2e51d552ed5617717539234b5274fd94969616d56a27d474f493db46ba8f7d7a87524ef5b28b792e5dc1d170c25dc8c2ee429ec6c9ec9eaa2568a9d)
(k 8 13 0xd72742568e174872567aa712659555a4a5abb0b2a3d2f83c8c484952ec4a99b33256a49499d92b49bdc255ae4e8b37b92b46d4e59555255773d8badccaa9a68575514c238c2ce7696aec5dd14b5b28bb29a1773b24ccb4b72a9512b551ee49ad67a1ee8335c97ed495a7b652764ecab5551438a625148a2d5555169a954eb6c5953d5aa8a57d2f4fd1749c49b5d8627a959c6934b49d8614f526952c2d085d5367a1ae754ebd435e564adeb650b2cf69298ad5455b91731c5b22ecb12b51e7a4b53d4ebd43d53a9ead49ea8765515570b))
(k 8 13 0x1237ba2eb329a85aac1fca355d3b91a36858d7276ab9ea451af4d1d62eb730c6389ed25ae4ac29da642d07658a727dae29def175b8a329c83a7c7bc5c21d3e4b94653c2c6b9ee83cbd9e29295c2c83c8c27dae5bc9783c5d8614e6598663c8c32cc331e9213eb3a9a7f271236598e25c9561c5dceb5089947276597632cd713f53c9f6598f175b84fc9c93b5c9192f93b1dce27cb312e6badc5392ec71ca4ec4acb68aaaaedb648c8b8df5f29639e4e7f07348dea7296aa2cbc49e468ba7d869d0f55252d6394e48d17618871d49d90e31d752d4eb0b0b369c5d6e2468ba4e870bb8bb0c21e468b88f50e4ec773893a7c1ad3e53d9c7293f3114639d236393e8ba3c5a8c734c93a5ea37a8a32d50aa2acd9ead)))))
(br 80
(br 164
(k 7 14 0x8da1ac5454b4917316da590ea8a96a89066c5d2a3348da2e4a96a429754daaa2a2d485b29244aaaa1ce754f58d9285d8a85bb5c6b98d4f4c5455865918e61924aa31cc34944e8d730e7ab513a95454d21776ba4f55494739e62ec54fa0c39ead44ce2e951866bd54534b216b16da315254559b210b722ac3858c32de2e7986b4cd92acb3d2ca8bc54d20ba551d512d1)
(k 8 13 0x859658bcf40aa4aaec85aacb78bc5409f8b917b8aecba45ce72b4ab2ddca1642d1352710d2e954cd1866d62861aec22ec35d9542c94d2aa745db352a45e2b01027d6a5d16b4d9e8d70f32b45a2aad4a6afa954953a45cf324a8699b7d21a5d8ac841ce759286bc5cf30d7a6b6ce75a873b1ccd7a86d302552266bdb4cd62839d8e752167997d21a9ed35b6335ceb51ce1556d33616c5b49252d4f51e7511e645d0b06da7cab2de4af32a8f33ada5a229cb715af51d4b522a32cea5ada60289))
(br 104
(br 68
(k 7 12 0x9f27a750aa27c837aa74479016394eb51ea89a4e950951d693a75765387aa74955587ad543bca77596993aec7b94e77d1d2b5ab6c3b96a1ad2a49cf514eb52562e4b4f5146b525616b704953a4ab6c935d8bb32d5629cab1137b9de935a8f51eab52aa955bbcc5194e10e9710ea3898a8d65497a9270d6a1bd52a10f2716a4b4cbb4c4c63bd53acf)
(br 164
(k 8 13 0x32c65c5c9ea5e4ab1d071367a8f58badc52e2a41e0210b2f22a7aa542ed8e5bd2e16c324e31907176f7af927a68f746d079d91b9787598693a447d13723d763fb344ebd62edb22e4f5014a9015a85ba03177a901aa8ab2b43aad64af324a8a8659661d54d5da447d9389d13b25217159894b2552f6188aa02b5275eacf19a939ea246aa114f5268ad14326c96ca45c305eab296a929655346b8bd9c5962e8da3e7a244b52b4c10c32dcab2e87ba46cb0b04ab0c5ab6d565b891b2c5e2a6908bbac8ba5f276d85bc9d3b495e611748c9d9e13dbaacb173cd8719)
(br 180
(k 7 12 0x13d0fa75ad445e4e22693c5de617659c4d9e4c52f49d869d1b683a2ead0e55962e2ec5d94e971cc539548ba4ecd29aa29ca854a9652b49a2b431d4dbaa5450e267596566ad67a4eccf2cb17276678ab858cd8bad430e6245d0b229812ea562a69)
(br 172
(k 8 13 0x1656345b8bb3d0ef6188530cc14f82eb0d4e24b0b44c9ec5d6691091899ea5444fcf5e61f4f55b8b2cf5b6b50855d9ee3ad4e29e2e226f713e53c5de61eb81176599eb512459e48c53c95315945d94e7561a749394530491899512452d8389ea462ead28a9d90a6585abdcef499173bd5614eef1255160e639df232eaa289d257024f5831761860bcd175b925514439664ebcd2f1ef172262758679a5f512264f89d2b4956192730de62562f81679012d575515250bb2cd0a56925515823ad3d5ad95b7190b59e8255762555656c045f45d328aa2b5ca4d14e568e55585d5acf5224950d63445d435aa4a7290bb2aaa1d6b50ccf7022dd7524b2d16e96b1a4d2168985b975658bcf58269)
(k 8 12 0x15697a7ec749c496ce97c1c53bbc4896a819962ec61a9cb712653bbc5d94f279d84f9de5baeca721477a4e5edb13e11ecb55842d5c65aae9893689a4dee2de3eaec33a9c937789307d3aa02952d4ad5bbcc5d96a2a2ad0cb51a5438d0e4aa267ba743b8c3818a34992738d0736d1365a464630cb32d4ad29a80897244ea9524e899869d798915944893fa8cec61a4f5797b3c4299644d2649d56595011573d6d8558c14d95abb18e86a9c89a5e5352a31e7a9d6189b30d9912b81156569664d98693a459e302953056f17)))))
(br 128
(br 68
(k 7 13 0xc2328d7a68eab728a8a8d74a8ab3d59645d230f555c2c55b9d8e154aa86b9a73b4b4cba286da2f3b524e78a9144668a255af4d5ba74639966b8f513acb0cb8b8873365686c2d6e32c45deab71969379897a470314f171af0d67863bd4d773ad43d58e668873ac39d8e67bd4cd10e1b673b1ccb7a99b6735834c4ceb0e763bd4cda184bd274b58ef51ea3ab351ead)
(br 140
(k 8 14 0x1b5961b6cb39d1ea709773acc539665b8a72ccab26cd749dce79a1489873aed86176e793a546598a1663d90ac516653b2c55b1dce2ac451d4f328acc8f530c5d6e22e9f2474f10e919e68bcbc97b5a2d1ce91a2e75535869d13b6b86b9a683c5d8632d1320663966c32067bbd493a6f171272f6794912367c0c30c923089348c5c5bcade6b529233cc239ea2546b206bb3a86598c347895116dbcc92422db64a85f1c8526119e739e7517a830deb6723c7aace8a1266b50c639768f06a22a54d230c45d86a712a50cb35d996e710e47ace3d68659b3d22ad)
(br 164
(k 8 14 0x2ec5596e951175d8aa9748599e8bd950a334c722a8baed2ac51ce1ed8642ce731cc332d5631555455765554d22f7d5ba74669174884e923177aa2a24f0b176639a717b2ab46199e5550a7a8bb8a8aac6d0d14f1d54dba85ba6d73aa8b77ac5d2a45c5bb9c8ba551506bc5d6e619ce6dd5432d56599860eb175bbd53a13e9fb1cbb27625ed7334f58badc968cb93a5649d2b2072f8bb0c6591763897c5d0d61b9c9692d7387ac9d378b9653d65ecf2568da2e16f177a9274ce2aaabcd6a45d1b2360c38bd6531336fab510e2091b98ab2669d463a568388b574334ce45dd56d8bbd4738e73ac5441c83b0cb78b848a1e164f4874bdce3d4856dd955a491e622ef522ed7678f535d6e2372f4f47a8ba9528d861b63d62eb724e6d8cb8bb0c8baaa8ab9d3a5f41dc6548927a7d6430d3a1dc6553d2b48975b4db58a59)
(k 8 15 0x2069daac45676b708b1bd5624f4b4bd4e21441aeccd4ab1479a167398e619276588da2adb394ab997175d893b9c4b69b0b21a22a9af31454567693c5d6e46d1545c61c354e9d063a7ecf979e6938f38d839b6c638b5658a866d7461b94274cd4a9cb7d11f658bab40b4454fa4a91493b5a72df53a214f5394728b4a2914a28f572df55a49c4ab148ba4e9d066cdd278ba2aadb484aaac5db145da745962e72ab5224eccb5944999673244d722e24aa2f531699abee70d34f926f32462e9233a8869dce3ce849545eab2b0c869995a62eb71ce79b5a134693d42a96a269177ae65ad396fa2ecb32d48badc8a22eb71967ab0cea9d2669189729cca22f733b842adca783875c8d27a7b14b359))))
(br 164
(br 121
(k 7 11 0x12d24238e338d232489174656a0b581244cd3a9813369b3d21a434d2448aed663225b172fea792f4cce3acc66eac50ab10bb6a9a45d0bbee85121ae59a9b179ebd471a7aae9210ee494649d9ae89127accf44cd0b7196349ec23bea7752e8cd4853b4c4e2d748a26238eea4c6ba1acb335e7a491646ba24eb1522e4c6361dee31c67a92459224719ea451c62c912758a89dc546ba261b55)
(br 115
(k 8 16 0x2aa92e34611554971a4d2aa7a9593d4451d64a494f596a7448ab27a99b651ae7a99b3d093d655a1569130ccd15a6719b171865b9f4ea24ebfaa7751c67aa0f554f4ba3d4cd2297f1de9bc9ecb1509ec95551d648a7b658d84edd6439232527b653d6165953d8393d315655549ebd62e26ed70bb43c9c1f5313a8bab2b0c599c661bd62a590ad29e2a1eb3d27aaa9342ad063e93d53c5453b14ba24a9d22ec5be8aaa74496168bb145dc548a692c695aaa28f552eab2cf40eb37c0ab3156b8b5315652b32575846e2aa32dcad6691725b0b455ea89165b1a56315154885d8eb6517725315d64f5654944387dc0922acc54c56b9250bb153521d51548ab2b6d95862dab2d8cd74ac4bcf755d1deb19)
(br 139
(k 8 12 0x24912eb2a6f51972715a5952575897aec8caccad6b896996b32ecad2acc7938ad66b6c594f5858f54cc4392b475384a99a7519b658a8ef1dd035d9155544edf48aa1a1ea8f35e7b65534d20eaa6a7486d94485274392ab28bb1511e5963663aa73d2c8bb8cb0c6b84961a4e18a30cd35d9dd2d1d6619ae933e862cf5255542ea9a7d1551af152ea9b8134854d76a3bac9eb0d2709d3b9263e93d34b5eb23acc34adea27c8909f1d5658a9259ab7)
(k 8 12 0x53d3f4ad1b2dcc718f2716f57d4f8dbdc2b636ef24a719769e822e05598ac1c4658a49d1b436ca1af0daa90d57d7119aab92cbc454839ef2525693d950e4552516d6bd96be0ad34b5ee25969a0bb073dc3395ac720e2b58e3d5ee490cb26e4e31cf7759ea895584d16ccb3d424a933d4cb838cb9385b0a392a56f524d8e592ca2e93d6b91593915639a5861866ba4d2d3d47a9247aa247ba9a4ac90a56d72ed0e559a56f0b))))
(br 180
(k 8 14 0x27a62c6d132be46e7618a7155cbc5d8a7618b2cb54d0b2b0a623950f3b5b8cb40c7b9c42ecc56155c2c2cb3d275b62ec29d4335ccdb2a9b3d618e527a595856f171759e9caa29134351b62bcc08a729371a1767a4e91b62b9c42c9d3164a22f659e8f342e625b5271e6515b7131ce664e585c945964a5967b172cd642d64224d03978f72caa39ee9eade2e14d1af1749a5ab70bb20c9f7589332e2640e4eab8597524e6b9d6b531545798551f4628c523c7d43c9c9eb5c8bb35ce89)
(br 172
(br 52
(k 8 14 0x9d31439d122c8f55953349ec21866bb9e63151ce79873b14f51691555c55c9c2adceef1570324ec72e893a46c32decb3d1565958635d6e15b172adb6778c32aaab81c94494f54e86bad46d9ce555e639d0be29146b8cb6da1641dcf7d2aa5d448b513421673aae4b152fa9d38c848aa76559250ad92c1d031122ca7a98c55b627a98c5503738f50ab54cdb9ec550379eb4b682d24630cb78bd967a4549f98ec598d7456a62e5)
(br 68
(k 7 13 0x773d43b9ea96c849ed7475a4e10ecb34ca1bad3e4195a5d9171aef54b56f0b0eb5d9ae2a92735cfa114b532d03168cd1ae66aae7716a9332efa49d154f445677ad27b5db2b6c5d95ab1aaa27cb72b59a2b56351d557a89f18abb2b547758a9c852f2be8bc9daee71ea1d5813d67a22aef36d03d691525a951ae89a5ab51c6f511540dea89d5642f3)
(br 44
(k 8 13 0xeb1446bcec7bc5c3acc635e2e9310342dae7a8833164e4f4c5275d68720e41d0e9d9070ba5120683a1dce13abb4544eaa629d8f3d8b85d60c83a4f3b16592a7b1785b0c73acabe90eaf8b52b62e5544e9465992d5ae5426df6421c75f15383a273bd68ad72b6c9e93a6290645c315ae779ef5327b375153e22a5dd4ce35158645cd73dd2635db6f31b639c933d5e625af3898db39e0e1ca90cecf38588ca4a55d659ea4c4e9dd2d3d62eb7)
(k 7 11 0x77a0e874ec63a0eab27a5d8770fa933d56f171ca484e53b877629c645d268191765b6c8aaea55cf540eba59d43315ca394728b73b28acb1ae77c0c5bbd492394779ae2dcec8ba4c2eddf031aecb2a24ebd432f31676d8dba98a7778d78194735e7e27abb27aa7286f714e35c72c57298d274619af1510e759aec59088a8b435d8a8a9148aaa262df44bd5649d2f438f78bd96bae7))))
(br 68
(k 8 12 0x2ae771d66ba4c559d6f54b45a9172566bced267a8f5968bb1c665a0c3ea4e759ea752b5570b1ea968aa98b3d3dd154f8cb49c358faaabd4eb55886bdcd749bcc555152a8faa288acec9332efa276a312b3eaacba4353da6b6c629ea35d2741cf58a82d49ceb3346b91eaabd67a3d65ae710324caaa28d740c933e8499477ac5d6e0ee4995465927451267d117559265bbd5e60a75b4aaeb0aad712b7589d29dae7d16e4acef45ca1884ad55bd5cf19)
(br 115
(k 8 13 0x12a751271531450d174f8754549d558bb1bd2545c4e946559f4719ee9ed0d0f27151ba89f92acaa28f736d2f999750b73ed9525515761065d9e6ab10e90a9d8a29cb2db462cc67aeb0fa3f91750d762adc61667521d17498752553a1469090e7d10e9345c90a568bd0d4ec325e28d3a1669d1fc938a8a32dc599de95aadc627f234ad2f45d4e256b313ea72dc95aadeef516e6d8932669d2eca7518c520e8dc550e2753746e5e6056d4c67ad7)
(k 8 13 0x38ca6a7693a9c939deb7126c709332d0e9d957070d749ca1c1c838ee65b1431cfab7a86e31076b98e939d9132de759dcc538c89956a6a7635eca9397b6c9ea2a32d8632d561452d5d689a4dee32d6f144eb50c4e94ec336c4fa5e3fa4dae1fc55d56e3156a7276bb778eb1f477d14a2cec6ba4c939278aa8ef55bbcc4e93d5391321c955d853976c3196ab1ae93798f72ec999767ba4db62ae7718a3deca4e8d72ca4c49a77452cea3bd56f17))))))))))))))
(br 76
(br 166
(br 133
(br 152
(br 92
(k 6 8 0x639a3550d763886d449d95d141af7163899dc65643cc74ae9239e1ac5067dc481638c51849d186c7a48b8a92e72ae5639e1ab5)
(br 104
(k 6 9 0xdb33c93926a3aac66adc47d3e958ab23e96a8e9f4af2a951863dcdb5b8c334d56156a367bd48f9ea49f12ac8bf22ccd16e67b1cea2acb70c79196ecf6c8cf1866397e559d53b55)
(br 108
(k 7 13 0x22ca3304498c5515712550d91ab2b30fa2e8639168a2fcb324ec74a8b331d0aa92664b527ac91b498c73de46ab0ba436b24368e2fc28ce3959a6c7918c749b0c49d66215521670331d0d918c721acaa55553d6b2cf23e7baba21e93d54f5a495357442d258e4b53318e71d754995863a568554895b144297322d161ab7)
(br 132
(k 7 10 0xc134c5ab3c4be3654e4e46d277391349895575425149d54e5adb0f52d4a1598bf304cf548932cc2d5b7554ed242a450953954a8cd0c280a7a95aa87399495a2881254a95ed5312e3a93b710ea4ed256ac7)
(k 8 14 0x8b14e55b4c55897a6d2b5b89b53b1c4b692a32ba31d2a2550dc49a555692a11b636d8a6796e5ad8e18b4fc4896b6ccf12696b1430adc8da5ac7bc8bf1b6c531e92a9061b89518698954971436b21ae6390f62dd555a4a7428c93a7d8a4a88726d6a525034984db1c818c5a4b5d424dc5fa57472f327968d736c75a4e4ed36c718e71cad0d0eb35d8a7ad256e2377128a71a3693d749392759d4c24f5d6292a2456b0331ca29c663cac4a96a54c4f96ea3ab327628b34adeb49738c738c26d8e71a3686ad44f49b4ad8e8da1a953d48fa5a7ad158652441a8e8999a27d36c518e95d1481a925753330e56f525686ad556c1)))))
(br 132
(br 150
(k 6 9 0x6b9721eb13d4aab712aa556a66de04c0a849f9b619eb331ea659d5b1b663ea4c5ade63d56e2c0c04c092216f3747d8217f1f8094349)
(k 8 15 0x12f274409524ab04808d354cc739495d09b6a1085728db2049fa2e9560da42ad12306035930a2ac539a6639eeb71aecf408c7548c74cdb631d012849ba3e809438526e35ca193dedca0d7304a15bad71f0d36ba3733a9e0497a361aec72d62e4a15bb963f51142306d21334bd1fc2c06b22671326691d0c97a7e5b6471fb88c736c6da141958e6d9ca9721e50e464fe3f6fa8d149b8db8d9373d64e4f63e2ab1fb891b47d33059946b767cbc5b8c730dca45eaa9d26e97842acd9e4bd1f5f98ea9808bf30d714897140430cca2acfaf523e93971406ca2cdea7528e4995d2a473c9d6e6d9869511f3991f4b88fda53793ad58216e61d9c45d275b956214b561cf416b37699d6559872f0c797b6d4349))
(k 8 15 0x2a38928a4a84292ba91f49ba6697d149154897a67a925e99d156d2458b791863e8c34897357edb4924628cf248879245514ed6460b02a88f51ae53f13815493b26697b5c87abec3a493744cc3306b33d0c75bd866055212c595c4184a7328eae528a951ae619674fe26c50b21dc61956f54aa8447e8a7a89bb6cc789aa6f23acb5b5c5598ec3a4cb4c0ab24ecb4c9c42ae449ed249ebec3a4880a1427d9aaca5461b96a21877956447d2b72891594e53a8ac922c32e50b5186875a277916e758892764e5c90127587490657290a655594ad465ad125e4cd8625ed7b884cd2761db461a469225ed70b72ada32725e554e52464e91b0eb2256d724695b0ea219ef5266b5d142adeaa2de42a6b72adea48d248f9226089568d646b8c73952b61d465ad9)))
(br 139
(br 103
(k 8 14 0x23ec50e5b6a8a25e9d86c2435ccd9ca12d91753a92a36d2f47d235a9eb1919a5244db28c2c685b9dd4f4e93713e6bccc429eb271a71f2eea9987492aa59a3f2dc095912a7ad24525599ee05b22071f48ca9cb632811665256a2cd8a41d1f44c9d849094b5396c9752ea65172a98d7b7ad44e972c517266bd45cafa20669dad7d27323a9a8b918ca4446e9230e1a246c32be7221457a567a2cc59b5c28a85255669b246255458da06af1ca2a69b98f39435454292b1354945244246266b987394358b010db4f6024dc6dcb692564912e4b6937488912e50b6515e40d0b5530230eb2e52544693a40cdb429ca30d2b459c89113a579d5750819874732d1457a5632d1)
(br 91
(k 8 15 0x13dab9a7331a71f0ea4aa9c9793e57926a392f27d8a2a67a1aed38fc6431692d918635c3dda75314ec327e7a9685393b3318e69c7cf7b8869c7ca76086bd4c6bcbc69a7cc31ee62a7b718c835d56619a74910761d65b2811b2998ab8f8a731c7292ad336e7a29d1f13d4298ad9a48a70c762ae461b6672a10d33bcdb136699666dbde7213bb2aab391b32da4975227655151f1a6a78cb444ad336196f2567f56d3329e5e424bf30cd146859cf5092bc9b0614f6ca2acb3a993e46c4dee22695b1e0e44c899868d994898b30734eb0e661532f8ddb416661cf636a76b93751430da2509493953b392da84ab33d28a609454ec65a701)
(br 109
(k 7 13 0x99dc4999ee911334f54ea102fd6aa2ccd3a2670d7bb0431e5e99a8a21248937acb0435e369bafcc314984ab2c79e89d8fab6e2497a6f7925e99a6f495661a2aaa294554afc6bb14aca8ac70e716caf2cd3a50b0e73010c53dd224f54715e49bdd82156c125ebf8bf30a7a46aa6031928e95a5a4353d1374354e30d3b333de7228af78c94544cc12267a8852368ab31455989eabc9d53b0e02d1)
(k 8 16 0x12323f093651915659a126c840ee2c58ca442aceb848ab18a8fbad2340e32c11238490936672a117e4d95e5593d31457afcc759c049e93d2744eb144bd1362a7a4ea442158aa128e12677a06b29cb1f3a92351d334e9039eb467213a812e2912eab2965a2b44a592224e564f9aec11726898228ad11aec153d1c274a763aa73d10d17286dc522c58c891172c10b340922608d3508cd10381272a11a6c199a4c605426089112ac18f8a130666075255a6a11ea3292ac19ea9c48902a3a6627a81c091360a761221ac09c4a10d75bcc79ea5a3461b5912631eb2a390734e123161a3165b491226894724d2350ce5b21497ab0248ab33d1ca55aa66396753e8b39166539422cca7ac89d31d0d9189d2bca728526e715e28b2f4f58f0711b296c79790d4f6669cb5c44ca72fcaf9c94554e3229cab2bca19eb4e02c3))))
(br 145
(br 97
(br 140
(k 8 14 0x66afe9f1275788327d8f472a2515a248ce4738afa39479fcac4e49f638733353957842d44911c6b52e44aa1ac13f8304b23acad390fe75a0c9149c7c95a7225565514516a2cd18eb91cec1a384ab1c73a07451830d8f86398257b8d1b9ea9c19a81dc53e424812453134466a0751a3898922b52e4d19cb3c48972849390a344cb29c9968a103753a909185655144e68ad14c48142881dc50d2056a9d172a2869a7ca21cf2b2069f988eb34c9d409310c440ea2ae964188b37114e83a044bd3a51c3522c50ea4a8956093a2758b01)
(br 132
(k 7 13 0xaa96a39ceb4ab1c51d0f49dc65393adb23e38c9d6d85c93b1f72841d13b6d4453a844a93b014c58e23ee343d1359ce4b6a26ad96da1a63451664fd8e29db72d10a5a92a8098256d671ce5fa0f432026d99e83cbc83ccee22cf3f0bfbab0b43a8875214a893ab51b295988a89c497c06b30d)
(br 156
(k 7 12 0x33ca2a9c8f94598a569d2a224ce33a8751a6855153b070af7199e395454ec4ca99075583ed658e71851aad8a18e71a5489d7542314d123ee54ec0447d3d4aee2ae89d0abd453d6390f49d3ae313ad333e264acd122651b1e0eb905397eab27453b1e0638c9d12aa2b1e0e2561ed9)
(k 8 13 0x51c5cd95453952d10372cf481a1a99855c0d1b9e8a78f881c7d33499711268146c95c4d0d71903332aca0462559ba999566aaa2dc50d4e867aa21e53b453d42349b24ccf3a959256854e8cf8dd55a22055d31d2b43449dc6678d169c4c4350e5f9471b5ccc4a284a98acd4ee7a968c741d0f4b4207452054e204f60c55397f031cae748c36b251c9114f6397f2b28e63a4e9f0698a12ce069563a1b0f1555155d2558e514c52561ae70bf86b8e62d918a1eac12c8acbd4c5ae902206638615c712a1153479131370363a36c112b43c57946e763b652a5b46292b312a231473a5662d918a5bd4b97a6779143aed661a0d1b7c6c879cf4b544729076d4814ab6431e07599e8c2971408c1545855c52a245cb8910336d2a44da272de65b01))))
(br 115
(k 8 14 0x17119f5113a50982a8d14489832d0bf8f92241c72cdea25091f41c9121f5128573390a7668a9ad44a984509d58ea88e331c6dabaa98dbdac2463c6c4894e49c0d824f477a128ddc462d750d5ccc471aa69e95396881a3ce31314ac34479c69ea5ac112d7595e9d5f92d2bceb01fc93caaa4a14aaab31639312bd9e245594e52d4ec548c72a536435233162c04554919885b98e8524ec521a7521a9ea55c6095639cb0941d1b13149caf5fc3546262c709b98a4ebf3060643428c8b86a0643e769b0bf86abc40e629cc9c4b4ea42898a5a93b1cbf4ac2566d90ea4a9ea12ac733c9d0faaca76c5808bf33ccd2e46691626ccd49d523a93ec598862ae4b899531575aeb36a20fa5cbd47533ccd0eb53972599395c5012373154b15222ca75166f55144fb14808af1f68e9583fa1caf4fa5462a02a38f54c6564faa58319)
(br 109
(k 8 14 0x262af1339ca6296afcc70eb44d8e2157e9d18ea127240d2d28662c52f29ea5a2fcaf09d38e9ebce24c4a342761e8689d81a7cbcabaa7871d5d4257a072f1572bd03bcd4e62c127a969454f52da88a39034eaa34525433e0755988bf054addc62bd9e2cd3b1308d2672f5fc0e72d10a16397e60951304a1a28bf56c2fdc66793b1313a48943559c92f54d3b3363d93e55e5e38ea6af19af518e7194ea19889d2ad4519ec719f5396c2475a12404772148d29e3ad3e46d967613e95215452d43d8cf38d894f8b5979394aea7731a2608c13a90a5ad9438d3f3b5790129c98922cd2d5ea13e5fb14cf0f64fa9e0719)
(k 8 15 0x97abaa9b1cef09b87c341c5316391359ce42069da29ea15f03aa857aac599262453677a0e2bc57c9dc71315f039c886a5b132542ce26e512d89d9498d16a2d120687a1a47e5a206d12467227c87a072f54e6228aaf4c4cda8b642e5220e5b6ce4aec34e2c091338caaa8a5ab1d0d988b3395454c50da8c2450cd1546ca31c7aa05313455197881d451a2a4d11eb032074748857b44688cd40ea3470ef9d8ef8f95e7a8f581dc53e3d463a07312cb511662a6069134673190a38987bd949f1367aa9f2f57827d5359c3d07263036c91342446b949da624c4b5abb39898bf2ce12852626047d4c6269554848cc449a5a59553b593b47ebaa7c4d8b01))))
(br 115
(br 151
(k 8 13 0x2856663c3c565478f91f21b1b4891b49c2ce7b0f6093329c8fb054246d0fa8c2484909292ace45222daa4c2487ce542425824f5394b6a2d925aa299e2cd6e6298e25ae52a67198f49255861c64db0d2b868eb18ec34ae3f0120618a7b89135d1ec10de4996ed916eb98d895acc71aa4718932de56c70a96c983032122d582db8790330d0f46cc12e509938a918675c25018fcc4488cf5495d2a58231d72574cd274778ef4ed94ea2e2db1c65cacc1958229d7ea97a89d18491405653d50a257312575126280aa48091ba38e3878c395b052a2a26b9d6aca4e38c75a4c959d671add592a23ad27adb6e635d24e6557598de44eb0c2cdd6619276dd3d8b19)
(br 157
(k 8 14 0x3db1c912cc5bb0ceb2a238ca7509222453d515831b0f72742ce933d608abb8d43274b446d2ba88c32931b49e120c550d25595467a96b6448aa250a4e969512852719b2b4b57230d2b49d2d6cce453956609661cb472dd8630e562b6db96c0486a5a2a4c743d018f86f5acdb2aa879aeb78dcc438d012758259d753355923671d1cb736d09538952035927a66d1c57a025398adb19a60a6280add8619e628c5b8a4462c044ad447aab22b2c5548f5316925152ac119e256a962cc6d6594f52026095798b169f19)
(k 7 13 0x4dc3aea260a7a3ae6f1f0d0b8d42286db46cc313f71a3661cf583274b496875c7d2d5cce46052242539508b8cf52d6092b4e52da8b6427ebf31cc34ae3f010c6b8cd9a486dd25034b61e2e45ccae1a3ace38fcc47a92b4892b274c580862d247aaa48198695143274f73164e8fa57c125701609374b52ba88e350c1c69baa4ab62a8b032aea8cae6319)))
(br 109
(br 151
(br 140
(k 8 14 0x21266b046296a913446794e29ec516a63b3ca73bcec404d1c28a738e76202a88e33dd6a549a291426ca850c15998630d2a42853d531362826d8f315a853a5485314b59d860ad4c51a280dd6924e5511f475a269118309b2a4c2ad2e938f738d823459a49c575ee71b06ca304609a36532880cacd329d2a38ca93350a24495922f733d6aaf0f66994e16b7130612ac885236c52d5232d0679c73166853afd52f5)
(k 8 16 0x16ae31377b955718d747c6c5c4f74f45ab8ef261c3c24cc538ef22d53b0d0952a6ae254a99c85ce8a7ad5c9133e5a14754ce69e2de662bcc76184a86133ca354de4a7d24545233d292524a9a78bad24951eaa9bccc6360a9a2cb53117f332f29ea5a9cb0e1e26cc324455ef2a4b04214936b922272c710abf5790361a74a4a72a186c046095249896aa59e2e696ce5515c4c14c53a2aebeb1cb8ccccf8694b28463aa45f90d49ccc598c7adbdca8a62514c75499acf17e89982a8889db5674c68a728899665fcc56a9d878c14c64e09560842afcc754c04429735a67a17f71546669d18e2fd3a5499aa721aa7a9280aa22d662cf8dc2426e50abdc630d3a57d694de7a1667754d3333e5a14557b3e6293866d2551167bca92a8cb495aab318d811485a2de5591222bca312261a768aaace44e979a2cc61ad1))
(k 8 12 0x151464678549f56d62c048cb0489b44669a6638f74c5822ce02688b5344809014c58b4f8c9514c5191664cd8b01212c12368ca1a89b448b5310918a4eb04d1989332630f9690d43e5693931334a93448395260c04839315a931a7b1481a56e320663a9e329f0c71c6c1849a242513998c13464e959553d52b12aaac4e6233c5798ea719a63982e38ca34539314e898b8d8224ee310f5c52243ea298b163249da208fa7c6d1341c53e368ca5a95c3e02c3))
(k 8 14 0xd921aa3ab3092fa3d6b22d4f5a3c64308eac691b44d3a1eb496c9091527d2e4f58ca0444e128c8acafa4f95319c8a448f840b1cb2bbe321df1f8491b6cd44a996686aae2d67657a3e2cdea46cd344e1231cd316f1b10f436b249a8f036c8b531555292b310f2055951d6a46d8aaaa8ac72262d4c5204b735e370d5ccc48684892d4c697030c39ca5b078f937565475f4b725b5128b31899518d8958cb4442a3628c8dabe062be0e7b8214a75e566619ef1b237036c8a326cf71265ba8f1326289b8c51d5f035488da077953c51b0d8b01))))))
(br 133
(br 152
(br 92
(k 7 12 0x115124819a36930420696d464a1158a4ec22d246195667c0e2bad22a1cec710b03cc93f31ccc982b4c0ee22aa85689152d61b951275e5514f56a629556884d24b510aadc56b3d3160613daacfc5a946608ab69c0d5331a62d2566869742069199e5ba764a5449d0d19e93b5542886c0c2892260d262a8d)
(br 128
(k 7 13 0x6c8a7b67335d4348f9494e95a4346d6c8c73046b90dca8bad94add45fd95938a49748f9b275ba8a4c9eda14fbfad6c16942eb7f5ae4e8f91f919d49b987a989f48d4fcc92786e56bac52bab689ee942ae07753a9712549f98e81d74246bb0dca88fd256d4f4bab509f9671faea7af51025253a33d6a206c335d950928d0c793b14b1ad7320b217692b548899d2459a55b355)
(br 96
(k 8 13 0x15d92de410e694f8e72ddae79b14256bad914b43f1aaec543453d638b37185a947034b5b63acd738d6e49cf53147aa2b53166e379892b449397f0331d567522a43d472fe9eaaf1647c73c95151678fbd6a61b79b62d531f49d21e4528e879d5c7ad151928d94f5ea1f55d2a62a2a58a4555d5a8629536b9e75d26e3cea69510f3ccfa4a8daa9248d91a2f51b43ccd7ae952c522a456e247d7135ebab518e49ea695cc91f40cf51ea6d08aace7e818d7639b77124a7ab449298a49e2aa94ee54738b739d02254c53d4e727ea4ade6e30cb7206e7718c53d4b515315559745256e55873d4481a764a18f754f52a4ed0336448b9e2a8d)
(br 108
(k 8 16 0x10d28ca9095ca89112c6f123233a9534dcbab30ea4d9a6ad18a27ccf3155338d66f30bf2151548831d7e56c95336b9ea49533669153146398b950d140d7e5998a35d8e753789135cc513334dae7aaccba31c89bdd2626e93b3cf791aac48c5d5986ba8f2510b550baa793f155f89b49d8e35c9f13648accab62b9c869c614948e4e9d1af0d246aa9aec724ee3598939e66ba06639c6750ee38e4e4518e71a1a8d23e939ae5d48d5640d232750d31d46c309eaa8c3334a4e0c6384a3a93cd3928750962a2a4b37a8f53145698a7aa2a4527e6284f34d1522e5486a34c6974a222b4931c168baa91af0d209131a6527365a6ce2ae672526ef511a3ad55a2b7)
(k 7 11 0x8b2a2c70ab2de3ecd23e47e2640e4e9d0eaa8881b1c7520751caa54167aeaa71f15703085cacb6a236cab30c6197f9b0f336c752172b6715646ccd3b2514736ccf4ea6ea992355bd41c71f6698e12361a14f52d23c8bf489d4678e3619568d4e88199ec5aa6c738e7b55)))))
(br 128
(k 8 14 0x17ecf27eb72a646ccc31e1f2f27e4bd8e2b5671f04bce64baadae23d9e5bd8e28cb39b9751cf57a98c72cdc7270b72e91a1748d44e6616f639673719f3f8f8b73acdb15acf97d143acc38fa5e2ccb51665ab3cab2ae9baaab706db9b0e4e18a61c7c61895ce8b7b5aae55d6b2beb9e544d97eb9d958a64461e548d4ec9c5b98628c916288d4ecbe8b0d0ad0eab2ad6b5ae96ba28f336d435ad5744e6643c31d3a31d6a851569b98e9740e5e35d552aa39d666bcdcb3aaa1228540ce759b8c5f98e2dd862cd5a60d164e1825ad753358c49c4c819cf270c781b0e473d)
(br 132
(k 8 14 0x274591b672a2467a3e14e9d334ad2c88fa4ec744cf463cb48b8599b6756791f698b5638e361d2438ca2c7d25a4dc46d8c324ac79e8db34cc3968739871f18b2530aaa93a6558b45b89c4ae8c7a98936d855e2ce354c4a90493a4a31d175b9b638d8659156899e8b88d754e4473a265a0846155d10ae24132a9e98a2bb91b296420d566da268a16a22eb45d5942ea34b19176ba8e54d454dcc787adc4f8a945e8eab2a671a7adb0e6a58a34ba4ec3a4b044953a314d3a996f54d560b38fd253d718db2ccc31866bb2ac53968a28b1f13b25b891736d82910a9cdc55d0d8e20491729b61cad92b68a1ca499cf252771316663c7e7b51)
(br 108
(br 150
(k 7 13 0xab3cc51b0c7ab5a2e8e2a4a0454d375b953598f728cf393855acc833ccad89855a1ecf3cc9da267a9f4ad255364ec9dc9c7352d86d12e24ed133cda2698e72ac559d57e62886a8ab323e899365faaca361a4407efe72aa65193328ce614972d15371af53a59494b94554d3793b046193b35c9d9cede2a6c7434e54b9955949bb969751)
(k 8 13 0x18e33586ab28c43d91729912262ea4adc3de92b309b5991318e9b6792f24f3724eabced335b8733349b55899a8e9ddbce361b4428b791c6062ce2e176922cc89b3c5faac4795671b0da234cbf30c38d4565586e51cec5166518b32fd5675c8a4438d3689845a1ee545d496b94528a71acca3618d7738e558d4755b045998e16ee531d036b9434cd45618ad40ca1b459b511365556e5594351d866452251cd750ea230c91dc430c912363e91d468a5c6930d2aa2cd714098148887c958315))
(k 8 12 0x18f81e48db60a24a5a1eaa8639e491307425bd5dc8d9447c93206de7186f59475678bf559b69d08338e1eaf8b956cbf38cd62be87c95171c727478abc9499c5c71a6f27598b921ec38fcf4448f51175a134619733d224bb2d23eaba06574cd19e6da149340e862fccf2acb717e559b6eb28e569e6cd9b98b2ad3754e6648d1f066c7f2a950e361893214559e7035c88d66c949da06e59e805ab9206ebd68eb0b75ca172b251074dd0d19f13d69134df2ae505cc0e4a41d137290d2276d42d965b51)))))
(br 139
(br 128
(br 156
(k 8 15 0xb3057a563ed324e6b95f0313e4689f6391e2be6ea9c8c579564cd2359b9c5796a5693348d7b4590d4d95315b452469d436762bc58e5e99aa70313d44d1f8191f6b94373eac99a46a1dec1765e40e273b55985595135b43d91e2fcd797d554353e96c30ab6ba7691859b5e662cd7b5ac59cec9b20e7b88d69846b4eba869a24aaae26b712f6b92f61859b5caf28a86b0cee35cc39e8beaad45938429ceb52dcb3a9bcc9b96e26cd75596630cb3115468ea2ff7d18659a370ad69646385fa9cb3619b45bb950d4e85965eaf28ac3688af1671314399b0d5adb)
(br 158
(k 8 14 0xc720679a1e8adbc44d0346acb45167570d9618ba36c39b0cb746897a86c33ccb70c32dd1a2ed15563cc2cd1335e5e83aaec3186b7b784eb5cb3a9ccc2deb62dd3a59cd7555562dc2e8e735d1ab2b0e8a40d8f2716a60841cea46b0d3a3dd034cd3f11e59dbd56554819ce8f2cd8e44c50cb3aea66c3a9c8c1aef312260b6e7e6046b96765a28b52fc6d9e68f1e66093b5ab5c79d9ca98a75baceba31ac0dae6737)
(br 138
(k 6 10 0x11aa9ccc619e72714353e5e20f53236662fcc11867399eb57a84eb0cd39d8c71dc60a34cf578b333cf393d5430e6626caaa86c319eaf978c33ce4f45)
(k 8 17 0xbeb14b51348505d5abd45b966578ba9d495394f5568b362863a6ecf3ccb75a88d39cf3276b74e9e44b861b9575568cf5a8c34ec2431c6d216caba8d74ed274cd8a31499dd53a4cd652669bd756b811ca629ea1b77325cc3ba9274bd37b29274cc6dcdebac10c3728c11a23690375394ea29cb36290a2a647d2f55a6ecf102f35aa445a8d730d8a7a88f2eb5316e9d1b6c73c8579ea99a4f75c085ab5c4a96aaf2a6c33d5821d48519e61ad493986c5488d314b2b654d6fa5b5cd3998b533cd39db0c5598e99b6e13492766d9e70d0f32deca4f9ce30430cee72975a9df45d1865ba36662a646a76c38f8b719e739aec315ef393839cd35bc9711a6b9cd865f48d6d96f334dc25d4b619676dcbe1230cdb3ce1b45))))
(br 104
(br 156
(k 7 14 0x92d944e9b34713640cef55cf4aaa8626cab9e89d89ccc818d39d8488eb03a583f9263ad95d62acb977c7c4d90747c89db53d15f2515f553a859bdd07276a5c0d0a2bdca5f5454ab3c47da62e5135f84e9d71f23e6ca9d861d71f4f566f30b35ca1a44e9634cb39d9073bc8d54d2f558af4dadc92a6e868af679554dd452ae7a515ee28b3d44c81cde66db)
(k 8 14 0x43440d3b3d1454997d54d454eccc2ea752152256c7c2868fcf5a66090d2751f61842ae5135f92f4b54528b1f4f566f314552d5b26dee595755163eb7057d1d3d539eedb0c3a3a1e1b661d1e8a40dca127a3a1eaf15f7515e5bb94ea1cb3d17e9d928af4ab3c40cb713b81a0e69b0c29cb7618c359bce4a2cc2acb3819a6c30b2aad8659bcc2ceb69d956b79e869adc44d6e59bcc52d6579b0e5ad90ea33d3a3ad2713a9113ac12a461a4e48982548f722d145792764522609d46d9e65492285b28f505abaeb45d968f31e66d9ef472ca3a9e65bc7c819b6cf0c379b664a40cb71dec31562ced6adbcc25475478f359b6e7b49))
(br 96
(k 8 14 0x3acd31d69188fb5d0f69d9469a7c69cbc8d1ae8793d4ce063dcaeccc4893f1f758b391b9c2ac7ba38eb1ae939989ea675d204a9d1d8a27b234cc54cab59cbdee4dc526cab9173532baa392f458f86d20462a8aa94ebcc2767a2a6a2a4c9d998ab31c49d4c4ed163ec327a4ecd749ecaa3893998937bb6c919d647d334f5a63dc9548c469ee99badce4f48f2ad454cca2bdc83a8a969339ea75b61339ea9c8fa7a9308d9ea75870927a91a0614b4edaed311a97c4d6e4f43ec952d0ab92a5a411434be4a968ab9ede4ad925a5a7655d25860b35591327553d68c5b2cf4b8945a4cb5e6d9)
(br 72
(br 132
(k 6 10 0x30c47cd961c347399e6da3c215b235d7d629cb4527a3a9b2ab11f3a842d15b244c8fa268c91a3ab0cbf4e8cf2923ab0d8b71)
(k 8 16 0x4f4c50c33cd16b59d640cb329675b0cf339f0a454db810b59e93a4358b7116a1ee8511fb2ad49a186799747296a79953515866dd948d9e953434cd3a90d0b31b76f4795d395722a4e5a28db86d945c95227e9dc34b942843ae4a932df4869d58a2cab51524dc9347cf75a832ad75a21eb5394f330cba46cf4729267ba3e669d45a8f3549531cf37ae937c29ca51cf31729bd975a21465be8e53ab14206267b949204e5618b51b481395e673a77025e47516a5764a1d5cb3d0cf496fa468c0a9681b0cea9d1e6434b904d5ca145c9942fe069dbe8eac5b8c644f43acb6f21d4e24f50d4b6920eb2d214e52a72525e4690a72d1481b9c5150d5390d2fab2d15663955e226532fd3d55b0c24a9eaad456199af3c88af3cc55b9ca2b0c928db3916648d0f619e73d11657c5702d9))
(k 8 15 0x5acf492a745aafa2ea1ac50bab34b53aa7a5f492a3440c9743586754ec643a9555153a30d2d5158b091432fb67a2a7a40dce1859ca1b454b47acf58618aa2a2696a7ac379b6444cf74e8a3c4cf739c699ae34ea64fadc43a26c314735d8adbb28e5172b50d79eaa44296a54b14ba10a21d52c51ee9dbe8852a616ad461a74ea314a9aacb931d0d07905aa9628c518a2d3d53b7d0b59e98a5d21a2dd3a16861a76d22d461a770275b88b5274c693b490c34ecb4aa9ca54c44aacc7b28bb3d019b753d6938d3a9494646391430e32754edc61230c5b88744ccd61c94c29cac6861c3ce5b2cf47a99a93c541ea5d9e8f59690d4b42ecf4e24f52f27b331eb2da4dc5b281)))))
(br 145
(br 97
(br 132
(k 7 11 0x39c72cfcdb1ce6dacca18cda3a7ec70e2409230d15138899d44a893b714090d13387acd222ccdb60c944bce715a4eb1c1dcab71accdb8082b6024eb1c4eb6c739b6b33892339166869b67289d316e25bea260d148698231491604e32d)
(br 108
(k 8 15 0x3bb1d3f16755c8749d665794e2755369c3c57927495318693f8a845936a5acc4fd364fe96a78790d8fb8c27ca38f84ed9cb3a9f272aa87a72c727d6643ca5c049f040cf531496ce2463eab2629ca4a9d23f452630d538a59169d434b38a78f93d9fa4eab5fc0c5753f54d668f8406a69face2a2754529ca3818b8aa3454952d24a62cc61ae71c692a5a2744fd160651555277252868fcf4b8cb58e09f5195f454b61b07)
(br 128
(k 8 12 0x103206ab0b5a1b1c9394339a96e3073d76862dd0739e6753143638aaccd3b819334ed436dc545aaa30d15d2ab67639b62d4c514fccae35518e4e9577523e6294f5ad76062a248ad44eb161b3113a7191f39d8e344beaac5ab1e0661d336d8b533c6d2546396667e14819ead1a9857c4dca54ce320eabaece47a98256863a06b5304ca18f03055c0ce7c09eab2b04598c72ae06b5cc8ad16681ad50245436e2b9513b71a0e41cab54cc7819d47aa353b3d)
(br 96
(k 6 10 0x38d2d4f48f9674fcd12548a9458fd76c640c9528ad123e5392649ccd71d768e15e7324dcb191032f31f4ccaa9eb3d539034990f7194b1cd270878fa669ec0d3b31)
(br 140
(k 8 13 0x1630b94f9074718a5cb94ad206a293d0fa9d07d4e807021caa3b8ccf0e6a5a069da895338c4994e67d143ea74f2d115a6690d5a8d14353a3c9c4728851deb55c89d3e8832b4753948527a3aad4a2afa44cea9dc085a93b8124883394f53ca044ec5197f3381872d945d23462a2b7d5c881df55616a234b3712066d9675d1de21e066d966811633aa4a42b4473b96a62ccdb15e4fefe9f51c57b95c63035d2044690ad11cee5a2963394a5a8697dc4195651d58b9123ed186a445748fe556a2449f62971ba9eb31)
(k 8 13 0x2662068da290fa1c94878e581cf410a9d29c72b3f2a47c86b3ecb2d0af47dc64951f4e867c945154f3d18e1d5565968b1f818e333c750e32ae4b5110a92a8e71a3e4ecab99a760e47c4f55ee319e718cf38e3e9d89ce4544cd91fb390399a764a43dea27454cab31e7a66ccf47d4728f334ec0eab310e59ea5a38ceb21e72c0e4a167252d51522a0da9d0b59ea2a878188fc0d3f4f89d59a444e98a18b6516725a89c41c725396a21231f43c5f9470744d3a24ca71370f44e7ad19c95531c47d6aef175a8a7a26725214b54e98b030a3639671343662b9))))))
(br 115
(k 8 15 0xc72fcb93347597258d9a5c50d254e3510b96384ebac5c9d77162a04579725f99a49ceb0fa42e543acca4edf4759722e6fb711d75162a447a8f34a87590648d8d473ceba3ad47206f327d522cd4316e4f966c524dcac1103a886798b0348ce4205516690d5449122ac1579813064ed913a6c9194b571408429cab32d46dafd224e451afc52d3959946cf1b6cda88f52552515db29b3454b58309266b590331e9e2bea239499a7ea3a875d14336cb363ab463a745766e53a7626cbf08527522b393b16322d4c51b6a985ac258f853945a98b5d9c847a869dabc2fd0e57c9c5f982f59ec042e4aeacec736e1e093a7db6c58c88089b6cb1c315826c8952a746b39013149db66bb370b548aaf531265758ab98185d5b2952c645a5a2bb7dba88bcab14ba9992472a5cad45cc961b31)
(br 109
(k 8 15 0xcd4ed03266b99ea9da06a89c44f90a7aa068108d9d855b3cd3578bf81a449d9ea29e073101ce26cf38ca757a0641c5593a71c4d039c8b2a149510a4ad141d55f25a884ec94f50af81d5662d1050ebab3aa6235c62cca92562aaf22b038c871c4c4e9c70f13b0398b044bd43214950ca4ab046393f39ab55e9d9515562a868609a250e9eaf13eb2cecf59e98729c5989d9d765394f55698b5d4ce7215f574ec25582122bf62c0cf598c049d9ea3055e13b015445aa46720e35119a8115ec19284e98a91544c1a29911c65b09)
(br 121
(k 8 18 0x1d666ae6b293333e072512f81cf475cb415ecf488cfa88b3adcaf6082fd0b6516793cec12fc495b671c75db2a8b5710a75c7da228c5ca76d32774b49c60abdde6244dd7e93ddc69b222cda233ea22fcaf60d946997e4dd829f81851ae45fbacaf86c648990344d7e49caec4d6609d87867d953d27606d12fa44d03b2d448a8ef4549ec0eca4bc9f2ea45733904dd673d16e62ce455cb62627226e7ab3818c18ab64b3aba44d19778bf2bc5fcdc2feee97aac2764a5758ab981a1b3112a9e95d9c8b2cf44f967399f898afc8f15e9d1315faae064c61b01)
(br 152
(k 7 10 0x10343443ece7795568a1a0bf5cd2c809a25caae072f2ba44da23d51377901464b981845c0ce386a7c7b9c6899134658e778af23c57aacc710ab9818954961a8d1ea3662680a1a56d4b1725797e47a2c579de5faae0753)
(br 128
(k 7 12 0x9f13763c1c4995ef715e27d6ae340c63a064ecafa894faac547a967ceb0a4bc9fb6afa27d6a5388abdd0f38d03b595339612394b340c1d57d72a06691c631ce34decabea7c8d28753aece4599466389f5795550c4faa6b36c93b49caf5695327d6b3d)
(k 8 12 0x1911b55d5c4aea7e7796681d442a53e1e55a13f4739472ab4569c6a24bc899727aa7d022a48fbbc57a2656acc57b945ca4e57c0d231912a7aa72227531572f8aa1a40ce55c49ea4a3965b914885995c9f40815657a99399791b1320e87a1aaf206cda8b649f89f2352f59a1a4b497dc50238cb8cfcc8b9522273532735d18f3f0e3a9a7eb3091839c687b950da8c2440e7a2a71321eaf9289f54c898ca92d965a38c57aac24e9d2e5662e52771c3c4d956246a626e5e60c914689b2acb34fc4c9395e31caf5cc0e7216e514f75997f1310a4eae4819074353e2acb9516a62ac9b97abea215e5cd1cad17927551a3d144d8a893b073dd0357b9457881abdca7510357c9457a5632d1)))))))
(br 121
(br 151
(br 128
(k 6 11 0xab5fc0c1229d5f98a60b6c2c92a539035a986b31491ee5192f5359c642fd565987596661ce5a31f1b6688a32bd6713062e54754e96b0d)
(br 108
(k 6 10 0xab0af618af6093b4c5272a69bb3c4da76a5b0c96b05670f0b3558ef2cee2262ab51583151535153734566628e515eb36198313)
(k 8 14 0x559c686ad4ad1ca86a74759464350e4eb146da1a05a7918aa940886e5462df45d48dc44ba96ae8b52b5b627649ad5de2a671b0dcb5110d579a6435862b49d5f90d36d8b3113a6296913a91b8833ea6b316a8abbea221f51246721261691f13b03be8d32172b1531481c9481d5662b90b39ea5a0e59daaf3d4b6a238e624dc71a67559c925214c309ed24ee968eb25d2613af742acc2750a4aafe321575f94eab0ea5950a4ac663e4dcb91469fa4e2cd319ea74e32ae75c7e264e53186b44a8a3e89a5a13a71875d754f7b93d31692b328689966a9a6e574c34cd5629caf71b949392e69851936e31529d99bbc968978f85b24dca3acea4ab449b9c655b6e323d42a4db71861dc4a99c75d2baa955887244c34e83e98b5d5cc5434cb38a89baaceb81c7caa93a5ca6f0f093aba768f8e357c4e62c1)))
(br 157
(k 8 17 0x71b0ce70b4549f4779cab925a35d812a6668fdc4618d330ee27113713b535a9ae699493958614f2735ce747d8a0e354d6acf21ac334c2a64e73a3ec5c886293b3343d1322b1fb8a443165a54cef8f903394db99d4496871b0c5bd8a8adae4e54cef8f9450af779526db8c9d99b04a8ce45d495579ae619a623ea9628c53dc9d4dc89b8d821c68696629ecf81c548ca3e89b1489d55255ccc49ca4e33d0f21e67ccc4dd4e7193b278c8a2ce40c3519968a3a8b74292b198f9254b4a8a731f8688fa5b394c626d11392732726f2d878a9acc60cfd038a93d494a292553cd1a9a6f2d2a73189b644fe661af338c93189861c3429d865b95ad11469f95eb38f8af2a6b316ed11534fd67151665953968c7e4f01)
(br 163
(k 8 14 0x15d8918b5339c4ce06c314b818b5778c5728c56da44968d7206c399dc49693377913728ab52e066dd4452e4e4cc55a97277794913aef5489b2ad5b52e0649db6c124a596668f93361a262acdb9392524e38d8719156ad9d71fa48216ca61a8b3347c8fc952da8b444352247ea24347aa4f130f6b295b61c7da33925a93a3e496263062ad923e86a26455136c886b0c953d46db163247d1913b150ba7bc4d825548abbc87a270d18a53d338aaab035ccc416f398f82ae4f1947e066d851ce53f4c61b01)
(br 128
(k 6 9 0x4cd13113598b539cbf818d7344db99c64998b398c7c1874526ea1c6462aab314e566215396885ac660727)
(br 108
(k 6 10 0x3046196648aa24967a49e722e260bd4c349e5b0f27a2dc8b5465a30cc534487d464a556631311f49d1340e624cd270e655cc58315)
(k 8 15 0xf33d1c6a291f56e6e9e8ef36e663165a13b334b43ccf6e28125a3dca2a5ac5938f738cc5276662d4c58f89d31439d8b270b33be7a9bc7c2be06778c56dccc6293b2dc08c52744ea87254f52db8a4487855ace3e35d133ae6e4dd1f968e53bcdb99d4457a3e2be8649d5156cf738cbcabb1f9b9034de7a3149d2a452c9b7193aef394db99840b1454a765ac124e998f755d0a8189ebdc9d969334b4b59572728a42ae63e1277b92771c645c99b1fa493328b1f0a3334d38fc944dd4b899d72da8b446791f5f9a64a9ea2a50d36c8facd8a494f5555a255d4940c40a9286b144ec948aa27555c95d2a4953d4aac7c254a95cd558f96b55e6655d1f39caf93c548f91f2be2a4aaab1360cc4938f789a1a4c50d24f0f4557339))))))
(br 115
(br 151
(br 152
(k 6 12 0xb331d273bc80c34778c548a8f191665ad4b63c3c8cc7c6391977a1a43cef9d90d46686c317e4a9ea62a0249d1943d82db22a8fbac15eb516348b64a3922c18a8c12e61f03)
(k 8 14 0xc72fe2b19039c953b0922a87b64619ae7582d3c8eb548639869d849496ca0443d1f6c81ce4a9d849152de1ce4a8aa7483a3ec58c83dccf47d3b09093a3eb362c6487a5aa2a4a728bf4298ad9c8a44b78afae90a8a8db3bd9a1df25454953882d10ab9408e53bcdb48a7247c6dc946dc3e1249492c3db3512c66ba1e43d4771887b34d722a916d9471fca724c9d47d864ccc535cabd8dd624a9d0d758c4ec3e66b313a53a3ec33ae1238c4f61e83a3ec340db2c10e32feaa9e8afa78af36e0e7b859adcc131c38d4b5161a5562a4ecdb26e7a9cb0e1e0c175b950f18e6798af78c95313db799e6bab62a6b39994954d0da1b0c6393b52d66e316663a2aeb29287c0e4e31c7595399ace3f01))
(br 157
(k 8 17 0x1c73d45421d52c514643a745ca0e878eb8fdc44eae27117d23cab5153753881a8c874e8cd41d2747d8a18641d1dc6c10c596859c0d0f9988a99ac338ceb8fd44a893a14ec18a95112761a75ca334e3428cd36d0749c59c7d8a910cd30e7a4eae213b713891f49d5523e7b91f41d1c9f43d8230cc118249d869d488a2c7ea3092a2545733924e878c0983270836397353d3d59c7d8630d1518325183277192581b6462881b0cc54de32304c50b7a8b4954d6650e1ac318a61a328abacaaafe26eb6a1a6f031864fd0360b8e4e2e63ba9ec30ee8c98254d8654e66b38fc042d44db64c18a8489ae2cd374fb16322ea5ac34c72e61e7b87798ec33ac8cb8e3f31)
(k 7 12 0x8b52ce511f6392786d0c3150d9ba0e4cd394c61e2448cb04629833193b6c2e46db061e3060e1b7334dd318c88ca049ca8a26d5b52d8f010c792a7a10648b6e3236e1ec123331938ab3176350c98d2e3ee322a4e5314564e52c51a0f6350e3eeb26250cab1c6a1b6c335566dab7371954a89f53d8b318c8a31733109d608c598c6460c3e4e2e498b065b03)))
(br 109
(br 157
(k 8 17 0x2268726ceb1f4bd8e5b3b0b6554cc32a62a65e61dc44962a22b71c09c4698f24286bc4d0f5a95a2b4c5288e35119a26ecf454e35a91314e54c1d8a910cf35e06878c589cc496acaa9986276e213a62dc4e222733a8889b14d322687b0c89dc55148c2406b51d3e32923072a7136291343e2a51dc62aa55e8f07464a3c4d0f18a4e9ef2784854d8a49899cf53a71c4c4553b0f98b041872519e7bc9e0e33c93a761e30cb72ce1a12598abd3d2629cb8caba8e5bcce26d120e89a1e28c61c5440d3f55d5f1313a6095b0f97859c3c8796e6bc4e6619e4a98aaac4e6301)
(br 128
(k 7 12 0x15f7315e63c34b9a6e306ab3d10d2cd5e5698a2bcb72b4b3167a715e48aad3b3912a62aab310e6a58c54b90a10a4ba4e0e89c6415ec7122bf20683b0d3a5685920683a55831512ea5a06272af68842926b328cabadc4ba72428bf8aabd3a12eaf24d5b0f)
(k 8 12 0x22649dcd2d3d4a4a5a7aa042d4851c6ca3165b5122616cb3a495e968869c6b525a59b1722214af4b6a2910b52277357854bddeb3124e4952d31659ce53189883a3c9994eab15ee38c8f72ae6695a2bd8608548aaeaf59b8c4e531579222733361a761e1034ea4b314e61ad125a2cc4deda489c62ce2aaf1ee878a9c3ee643eca43e92934b63243d131c67bae6af22a87d5c71d2471a1e136c72bcbf8ac0e62c113a6298d2929d4084356638b1449a1a55ad44b6262fe1e9d113629134edc52255caf166aba5ac520e89a1e932929691349a75822bc928a9ac73d87d5ea309)))
(br 128
(k 6 12 0x16b26d4b21b3b41c9d95e2dc54d369dacdb25696a156c7838c52d5af1316a276b589a0ee316b53e7223eab28cc72fc2462a93a268facdb22458a1243da76a59e48aaae396d6a7ce48aa1e8fa456b03)
(br 152
(k 7 10 0xc71673b34c5492a2761e30ccd868ab275538fc0caea1a554854955215b951af755552b131a67197389c64778a4c3d1f7189392b75496263d52555606d10ba6291340cc52172a21e2bec75d20626e270d0b52172abea062a44c2bc9d48c0e4a21f0344eaab9)
(k 8 14 0x879ae43d7355d1fb48f244d531910f9e83eace2ad918a8c8c592a8b090fa5c8f25491963489a76124b49e9c5496ca0444d1f0ef89c55b241d0f21eb32debeb4c9da1e83a3ee318ab9a5b138c8c334d13848c521e43d86698ab276270921e28a54cfcef396264953981b649290f27ca92a671bbd6a628e31d4c5275cb19c8a4483a1e25dde43cf7ab899bbe3e21e7bb947ba1ec72768fbbeca2de4ba975396a7239447ea69bbbc89b1c47c93779ee55e1eb3848175cb3d4e44e49772cb51f27296c3c204e5a98409d565aea07256cd4452d3b8792750e0e0ab51c1c2969da74812e61eb39993b28c3d5394ceb62de76b32da3d9229b05cd6d3b266ab9cc1c968959cbbe2652d2720e4953d87a3f495449da4e8695787a3f3971848c953d21e8fa7a96d2443e7a395255965b510f6489669395587a1a3d4aa9d4958fce606d1))))))))))
(br 133
(br 152
(br 162
(k 7 11 0x47ee234b04285b63058f0913ab1af227431ee379608cf1ce7ab6c73956679b62ecc24eb1e12a914230e0651cd72ed8e15661c8c30d7e97dce5616e5da2d52d91ce6b9e6186d9284e7868c36390d27430ee254b6656b9)
(k 8 12 0x81a5630d3ad9171a494990b04348489a479366b23654bb8b44425794f552145591a4b9af3496889b28cab2a5b21366cd646ca849eab260a12809b2a9069ac93b8493d548549a5596cb472a950ab31d2b6c9535c579564d92123c8ab6ca545994955a45a217f4931ca5a362ee46db12b6d9e64f556d117e5d997011e655b655259d5316ed916663aa542f50a4a76020c773c84b5a6636e134950959524a4a7a950819e93b091b6a4c05521d5b523f3d2742accf4267a4eaa449d339e8cf36c33d0a592a53b590811d71a19e854ed25a22fcab186c74ac99aa43dca92856e7999e1d49555b45b211f284e79e93b2118e95dc5492922cd2b31ca93467a33cf34e8d16ca157355))
(br 144
(k 8 15 0x84b22a4b0468a922ecf319e73a565d9134ade69d0cd419715dcf4b8ab3515c8690f34ea7ab954a1430d494891218667a448984831cbf84a259a0b72ae3e45eae73cf479a74895c8b722493d2434d0228c2431e7a4eae542244b928461212176811a5715c8912e50954cf4849422ecf35c9a29d116999865486168e84aca9239ccf84c050a275494248921256489668619e50952522d118e49e9218e5184912a13ad544492284909156916890914793d254221a6952480ac2a4d6582e511218e26d76728f2669a54919a448f3590e355987096888952509608cd0ea1d6c280e54e55245d9992890309509010eb4f64e33e266918e55955b4b35594255295)
(br 132
(k 8 15 0x8130c5fb8d1b31c30e4e8dccd2f0d368952348b736d6b408cc972d1306f21a44aa06d2152692e6196ca7aa06c215355256b317202608b733da21eaabc9db649c50982a8c7d8f671426895239d1f4a88fb46aa586cb3f0d799a3616eb5e05518fd4c7399e558db2cabf998cf9d85fccc5b95667cde2e36c60c3d695d472cdcb097268bd64e172f51a2609ea2ad6f80d94489a250b965e21ec1254719a25fd544fd464aa5ee53428092fb8d963f4917344d4f50ee254942226a1dc467aa4a8a84ae9714a8c5ab31f1949554b06f21b6bb30c366e29d08aae8c34ab042fe5e99933b8aa60217389ccc6dc8ec345)
(k 7 11 0x9122444da54923e658891a6d2a4b0444a92a119667899afdd6605494ed334bdaea90a9bc869b4ab2113206cab9a8b444cd2f6b8bf57c834cd8660461a44b9a48b924695b0ea217e2464f34c5fa45869d2a430e8ab9acb64254d2448c1aca925c581257691af4954899a268bd64565122157351186156a97a8619e6855cd25a33d))))
(br 139
(br 144
(k 8 17 0xcd122d11ce2045d9a5719e94b39cc32dcf34eae44ea02a109d42512272c3425223ccab95e3ae3e73cf45b9e69d0d240a25721ee49cf4478b78fa748fa245996f016089ca9c206124ce729d0a240a2484c054234439cf330cb75c9a25090954cf434a1239cb71d6c33cd724254268a74668b8aeedb33ce784c050a2dd0113a911493ccb7348c7ac8514e86948b448491231cb734ae2a10d2b0ae230cb7ac8b718f595c6d2a4b04eb5510960846d22d1206b79095be7aa98c319d032133d4798e4eb0431e3e245765393aa13add4608b730ccf688a4b044257653a845d9ce67aa67a2123cb44c128467aa41a479689824e543850e733d1e212a12a55628503558091f33c66bcce744a548092220295245a222501509590d2aca2582e5)
(br 140
(k 8 14 0x40ae4678a2a290a7aaa44e8c310b653d5723d4cd2747a90aa948842d94f510a364f336deaa9275037118636ca2add12488853d479d1447956b2dc442a8a7aa0552153454ec041234510b652026cbd5521b35b51d655cd848492216ef75c8c33cce71047395c73aaf5f36c80aba30e1a40954a3a3e564817ba0265a29493a87b4ac4ad6623d3ee70d9a2bcc26d76c31ee809268fadd2ac109d74522848cf2dd722e230cd291304488d2b8ab3753a9033acef3ccb736c28e91ae491619b62e56f65428b736cbc9b38920480d64e0b2233d3a1e71fbc8c380994619015b9b685a2979565b114e95da4d8a73851b64193e79a57752ae8fa026cd152ad1)
(br 156
(k 8 16 0x19ebc93a9e9b21e6618ca9d3668a23f7919b3db2ae4799b647aa62568a515b2425453945794561b653a424a2b3436e123cd5566e24658a7678cb7391335c8555545799a5530129221b454ea126c861dc5551814e90d6cd1467861cf566855c8c0a024068a33eaa8554a4459996605455b84595e955158636cc3668c73cc49cafa2adc53d2ba2b0db22dcc31b69eaca72e06121b3450e7246c327ab7b8a1572a11720b9be9bc59972932e3234f9275155624e7f554e5514950951459a84ee43c8b93290ac28cd216aa4a9ca57d0751cf73668b891724a9134ed09b29ca3668b7120e77d656e255b905cc7d2b499075b93d366465149ec8d27a3e24bc965c292a274d9a29cb711334e90380a7a6cd65861e4952e2b7a6f650a2429814252a4ceb3551ef456d842484e26ca850915650b553125650b45186e52559ed1)
(br 132
(br 164
(k 7 10 0x14248b44acae2c1081508db30d8268a545b8d1266a96d8d12e586f50d367860a0499dc5b651cdb6186912260dc4ea16ea92e5ea34ca3b0c69adc3459940933b8b6d0b6511b9d8d317ec333c5fb9c28ae2b290d619cedb998a1304d1938e733e6f55)
(k 8 14 0x31cbf0c7284d1306761ef27a186092af79785397ed128666db077c7d825c9423a8d1143654286da85ca09380912c12852ab71a2345720ae57c0552cf1b6839b24083da752214469154aaa15422aa855c901195820d335e026cb052ac3091548b39ce619c461a45723bcf70a1bcab6b3a86c31a67badc99b6da25c4db30c2292a6d895738d161de58234c68982391a2510d3348b72ccc340da48f86db04a997a67711a25e583598093719e6cc8c6d8db44eca7a9cf33b0d146d8619b62cb5381085b29eb61202668db214f550983c1408b73645b987011ce61863903815bb04619b625e63aed275ba852a12a42adc31365329594a9012dcbf42b6cb089da152280b3d5228eeb2b2a3bbc4cddeb7156b09558db6c6db3da33d))
(k 8 15 0xe72dc5c9a2c31a27a92b3d172488c32dd42b2981584917a855a04a13052a1d4bc879ae4a947ace59bd43d502b0a55a2186955961b4917e6d8a12a4509527327e875b99e565134d8b72fcb3112bb3043294e48aa5ae292db276899711a68ab70bb2fd1248a74c48cf34aa46d9cea15792b36468d65496186894235d0a5847ae052ad919a579866b8d7428b736cd17a860c3d3fb2d2452d577a92266b52596922cccb19adb0ca53b5d6e738855549567aa426f65c08aacdd9a30cb7143374adeb6911348caaccedeb090f1cf339bd667b01)))))
(br 121
(br 140
(k 8 12 0x61b6430c39c48a240840d16621a545312349891a6ea751666197e854884b94731131da90395062126bb34d1479186d94ab44145221a48110245a285d9965fa9c5b9965fd3dea1eb7117e809b2691452a2045d92165a2c485965fa9c1a62648b450aa90c390a92245a20d13aa46ca042289027d4c52a20440989205175d0a2c49034f1022dcca4ab4428b1240b0e8ac116677952a491f50cc1244391269d68868e248110255152545a265a288b1b2c316ed11b2a8d145f9865b951344e23452365429eab9)
(br 144
(k 7 11 0x304a4880a448993a695490d44d728513329ca4a72c3508a4b0d82275633ad0d44d7234434a84c13a853986b914ea90d2d142d5429d42e51120cdb49a479225a26093d40480d2480ce54268433d9a98a27012255295)
(br 156
(k 7 16 0x81ccca708499843b962453a8a4292a7a9a55233542515552a53b1f116a79871311e2a5564ec8c225561eaab12a4e944225564ee26020cd3d7178917e59c0e4630d2b868b32dc1477248cb721b47c48cf28af7b8e2c4c57e5b99edb19e8389b44525a295a7e81903919532761ed909d2268a226563d5551314e913458784993a5da2d4f28a7a89e913891ef71c5906d130e26b9)
(k 8 16 0x978aa4ab0460942304f369069bcad24dd2f58425fa934da6ca1a9b48bfc09a491429891042dd9e5f9a52aa90d129f12b4a24688d1449892048fb1240a157351091b2d246c821572d110f7ab66a2304d90f59bad2d147d0fa4cf430cb31664ec4d0d6897115d4368a72ee4696091343472e258d1d66692223f451ee95216262161b7910e9d22687847e8b710af514ca69bc93ac123e8992a7a9453d6f210dabac74fc4c05525545e5caaab040cf3ce347aaeb798db46920ab81c7c26cab6889b958d1395424e8cd35d5229e91b449510e48aa5763bc4aaa55e1cb711a5825ac349bcb761c6c60a062ecb7305de54c3db229e585dea99a2434d11c8af47d3a346a22a5b345142408ef2cee2a48b32a4d143d1342d557331))))
(br 115
(br 145
(k 8 16 0x38d8438d44912a33d0c738ee228d3746d2a23771aa971a2cc5392aa4aa7e5444ac85130917e2cd86196e580872c251249ca72bcb71364194ec36ca7417695a54653d6321444d17e639845c46930a7b1915ed998838d7e67c24309b31948851cd24894f5790d849ea40d0d98afc4895ecf32e020eb49cd24893913b09aaa14567024f50134a5642a909b2bc45b1cb712ac398a7239459a0e6245126943a8b6c29c7722e1a4a966c33344a86d9dc9eabb1e122bc9c912db272c332e0219a69224a94e642a11191b3315468a486aa242719d6a931cef21e63986b3429eab9054c3c54c6c549b30398895098915525e4d94ad1612159188bb4ac9f566eaa29b2952b2a98c9192870906250aea9510150e12256b35539642c1)
(br 151
(k 8 15 0x159306b716e498d9274cf519652154516ea3a5450952e55d85db1c954dc6c608a13048daa57656dee395454eb6c8fa428dbac60a6290851d5b5457667c6cadaa27bb6c7bbae135d1014e8b3335225149524c9d256434ee8192ad912a86a3f01139aa90a4ac85424f5090ee71c84b2989145594ac65821514853a50936c727a4853aef13a9eacd72c30db8ca0e2eceb8f8e3406422ca7ac64719d71f484fa24e90b6c8fa42eb84851d0190a84d91598cb0486ae5874f080a453a0bb36ca35fa452154931485721265bc3c30cb998c6c5da371f17666c8542a729e304a1a48d94067a1b659c3e7250d4953c609525cd564333)
(br 157
(k 8 12 0x1cb0919633e12911476196ed92a29084ace3615444aceaaacc5b248b342ed2784a324ad1980919489011b32b46c185ea3d6eb199882ee7a44a029590aa493aa29c84dc6e629e8a5c7e0231ccd0af6d9866695763c6c9e8c3c0ac3278484f5515d94e80a54e590a84242c34cc8cd950a4c498a16aa4e68a4e5eab90954f5450515d5552569327091a4aaa4aa8b1b8490943c72c6e6249d032068da54e590871c84548eb6529e0c4d9c18833db0a38cd9baa5454d1632c1)
(k 8 12 0x236aac849d40467976618c38099a912c248aa25566254501186914eb646ca32424b8c652249cd90617ac666247d2b808938c7758eb19f09aaa1475a7a44a029590aa44ce362ecb731c4ab0e4e33498a553d6ca0233439145712145558e750c39eaa280a54e590a84485394648cd950a4c498a16aa46531a29eab9236a291f46cd94067a47e6223e8da068091b21369524893ad54405037198e8da54e5908b91d438d9a57986c2a5495d1632c1))))
(br 109
(br 145
(k 8 14 0x8115e891ea42913091024483b95e9115e8984a7420e89ce5ea42519429968188caaa750bf8ca12850f284bd522565391574ed3984d948490942d548493b9cd153a464891eb091e52ad1063dbc7d7193a8095b4cd5121e63b8d010af5d9a263a74a22bc9f29cc7108a74049d4081090309448c334521059aec9d28c2672a12068989144d039894f6a4abb52bccc4574a7c4ce6023dd2f4ec8093aaf2845f98e67d142eccf898a183ce61215548a12859094517e2eccb2fd4ea7bd4952ca9ea02858caa4566423c90f40d01485521ee31cef3b0ea4aa844c4ea4a8bb3de8aaf849031c67bdd54528a3ad9632c1)
(br 151
(k 8 16 0x4cc61a4453a66892ca0a7b2c6d5148513092922ecbf48912098b3dcaa2a448984a7420e9f206a75d9663d428a156e5588ca36f733c424eabb30cbf4889126c9c8f284b0d3a237092247aa06611e52ad10ab84875144aba48894644aacaa2c242756e43d66424d14cd56779d91928a2cd2b094993123628b013ed3d330bb8cb0c90875b292a46e8b095787922606c121a68a4233531a48bb4053d182baa8a46d45429ea7290d397122115e9da9252495514e54cd2641d0f8093a5127a1ed5729e0218ee54ea06121d4e53d512a10f52fd4e6891343e7229c9eb451343e62404bcce53d4c55f2972726229cd712abb2458f5d4bfb9abea5c6c4c68a7292a20ebb2fd0b0f84909254a78bf53bd4489ea858ca42a9)
(k 8 15 0x2624e9434929e53caf33d4e99a62a913a14e952ad45508bb10aa2b3cc754c249ea6253c9ea66ef31e12c11de679124c552b48cf4f531a4b44548c11533d2e745849a21de9ca8484b04a93466225cef2dccf1a339272a91875999c4c5558118389564306d287d2477a92b3cf6129cc9c609a32b0a15cc50da6ea285cb211225d54520e67a445b976956890f35ce312b4aacaa2aed825c4404897aeb4489a2a7d4c53d02b8d955319)))
(br 103
(br 151
(k 7 12 0x409130110298aa29f9de4c606d91514c4916ca748ca121eb390ca429eb09388b3488b3102c7a8853ce36397386d15559888dd5642b920671a0e21e4e4d9277a8e51e6262157241c5d84f472372320451d234294732ae491a1c9b4e8bb38c9ca4303176f748b448490980884c04809b331a28a4a630972848b44358f68da9c4068a1ef01b2c250a345314852aa9)
(k 8 14 0x205090af389027ba1e9f88fa8ca723eab819ded91195f9864f94e3955629cb3232ab819c6136bb2cdee464e520e7bb64794ab44439793c9128c8b39c9514e519091819ee87cc5b22a6b3b455148444b8c44c3ca2acaf784a748ca124248797645a2921244245a313202af1a2bc9072be02b2a8b094282fd224395f3105fcc54571899ace1f094e5ca40c90b3490abd134aaa451e3246487a965d9530915e8f93a6caa3311a339a2921aa8af4e44860ebb242910d1838c72cdee8321a63c3d0a345eab9))
(k 8 15 0x5395183a7e2bcab29d07959192673181b64910bb8ca72b290927275aa9ea46539a2881afc819c6a71561d54f074886699954461caa8b191c70920ed916e539e52ad121a1e5ca40875a4612554e520f450915160f39048d668b191de99a0e791d683c25a22fc93a1c53c0c34d0398a730f20693a73076ca744aa029e92f49d1f40d0f98895344b34fd2112aab94e55ca783b1c90a1e89b4c63a5eeb8486892a90e246cdc495a1255642699ca84202e598a7aa290f40db25e4d93c8a3a1ec734ca1bae121ec38cd94add477d1475a0677d9632c127221e7349cbb4e49c9568a2768fa755123365328e33bc286e2ac8d3071d677a0f3b20e872ad0a465eab9))))))))))

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := by
  intro c hr hb h110 h127 h112 h125 hneg h
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x100000050004000000401000000000000000000, 0x100a1119162151110000000000000000000) := bundle0.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, true), (90, false), (82, true), (97, false), (101, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x2040004010000000000000000000000000, 0x100104b1118400000000000000000000000000) := bundle0.2
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, true), (148, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x40004000000000000000000000000000, 0x4100104b1118410010000000000000000000000) := bundle1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, false), (88, false), (154, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H3 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H3.result
