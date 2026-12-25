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
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2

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
    ClosedState 0 238 (0x10000000050004000000000000000000000000000, 0x1010100a1118140010100000000000000000000) ∧
    ClosedState 0 238 (0x10002040004012000000000000000000000000, 0x104b1118400000000000000000000000000) ∧
    ClosedState 0 238 (0x10002040004010000000000000000000000000, 0x104b5318c02000000000000000000000000) ∧
    ClosedState 0 238 (0x10000040004080000000000000000000000000, 0x104b1118410000000000000000000000000) :=
  ⟨(br 72
(br 90
(br 147
(k 8 15 0x83a964a8b3abe26e342c83a863d91e4c93746c40eb2b595f1944de641c89a6f092b2bec9535b186de557d10e89d9444de6b1cd55a36c6dd95254d67250c84b8e8ecf0d64e519a189d5994323d8620c44e068f1478d8db4eab492a0e8567aeca68c33a8c31ece74bd234c89ac6d3738c2ecde9adbd9e19e71d25038589927dee2871b2f23ea86e31ce8fa3afc958ee4295e2c7673bd2b10a81d0e5a6467222483a766ad5)
(br 137
(k 7 12 0x5da170745cbf27665bdcab95e35526356763dd9655c6a986934ec4cdeecb25979544719349d1adfc4c8a535471de48d9c7193a8a535512176d54e9dc4391e8b8bb77852b2cd57b8858b31ddee9340d7e6121612e9bafdc632cbf7bd4c5566697a6e1d54d26f658c86acbc71a6e6acce7215671aa74b153a5947b1c6c4ece432cafbecfe4a46c35dcc5568f0315154e3699b2c6aabe6acf)
(k 8 13 0x739dedb52c872f24e91b466a295107859c642c8ca1c9567d3c8c8752762f5908db8c4b90af7236cfa7abc6592346d176a88729a951dedb6183bdb643a5ebb4cd0b19644bdd4a4cc8cb3cf757cec165918da4615e7390b1b1c9231de3bc8246f221cb2ba48e6ca322d4a937d11baa91e5d5342091b2cd44256db21d4b8dd949a0651350f4919e4ad237b8cf978a743904ea46c5dd241ab4b27a72354e65d9653a1b6ab17ea5216871a64dd9641daa4b14a38daa77107658f741daa3bda7531378db3d1309)))
(br 86
(br 101
(k 5 7 0x44c52c5c9ea0491a4a89b8c849176c8e751aaca7a122ce762fe271b1ae4d6268491b2be7737)
(k 8 15 0x4ec5c24e4a9a92772a6481a4e71a6e1ac89d54b38dabc38d1b5291a49d564ed1311650d4f276d927424359274251e6f678438e640d4cbe925a9a748588b898932062eab6baec8ba36217254641cea655a6f176b8679b636556146cf2acb62aca5969bc5591a8b1571711a5299e558cfa1a9c9a91b42d0792a0a52a664e33c930d2ab2648d296122ac9955c55e8654d376b9669311eaf099679c70389afc558bb8d9c62ad1b38ef20ca42a1d130a2b2c14b2af2e51138d9c6af268ef11f0733ce5232898cf29e36a31c641e36afa88511a441d2bcaa544ce32e50722885a21ca3afca372842ca36532c9445e6695a4e4ad19526ca1bc9392c141af0324e1646d2383925526562be27354e848d0ebb29c49523839654162e9d20e4951748edeab0d75d93567d4c8392d4ecaf93b8e7ac3))
(br 84
(br 68
(k 6 13 0x6788e863591f2728a9da948d9ef131ee23db61959f09156194d54990e21a85cb4f752b5c6b88567abc27cd6478852543922ed529556254a557b2c17495828ab20628a7cca1bc328d7169854abf)
(br 140
(k 7 11 0x19e5dc94bab944295d72e341eebb324ca14ecb4287d215cb650b32fcbb93925898e56b86597ef717ea719224d66368facf0db4092655a0a1954abbb2895c69845384aaccaf678ab54ce35d93b2bc55a6ed7658af32c53c0d7f3d)
(br 188
(k 8 12 0x50c1746d1a9272362ec4ca5328fb25055afe261a92b3524a20683c945fc5dae17e83cd440d7e5dc964e24c679760d4955fa0649cd44d48d328cb52c9626610b34294a29c2fccbba8ba369846a17f354a89290a72b2472afc41e6a92b3cfa390cf89846c4c679932792883c945fa5f1726e83c9c30849c6e4a24e1b13328be91b59192659750a4dc93c95ca4d15726b4b1aa9b9c733899374bd1726f256b867adeab38c6357e67cde4f3d)
(k 8 14 0x5f9665d1b45f9927d1aa2e94a32d0a3ee4442d0592a26226ab24e6ba2673a99c62cd3b2bd138d8af32c36afc32aec95a868394b2d28aaace45fc1782d90a5676dabeaaa6756d5f5556c9554359dc687d1b45fa96ca574cedf56d5541bd926a8da2e8fa226bb42d4b6514a6ae37526121a2ac810775fa672243782309b255525728d915ecf1b2cb42934195ae77854d378bacc36abd9e4dc1bd356baacb32bd961cc6b92aab22e91b5497b8d773d2eabe8bb416da5f61aaa8295965fbdc6597f0b24a368facf1aa0b45d52aeeca176a51f71a19e5f99230994e52149a15671aec96a0657afc918ab8bb2c254de4cb3c6591345d7667b567a71))))
(br 82
(br 95
(k 8 14 0x40c16699a2a1261c6c57c8d132328980cc6513dca069bc9c8b95b14e12247454251321289a4ee3117a2a2684d6c82a2f4730843a2e8296435a1a6b9dc9f37aec426b646c4cc8d277194530ca4c2527a3a9c3aa0a55927272939be2e24e6f848939d505166ab0d669b73173090949d4e0c29ca4eb31ce8ba46774cbdc44d2730e062ad76207277192745d091844ba4e997b909206a1c9d4f3d12e2ad17b289536c591a45db024b9dcc08874ba4e5a4d46924c6b9de924acd32eca3818ab45d970b)
(br 101
(k 7 12 0x10b1470739c8d9cb1722e35c3953958def5f37886bdd1739c495eed79f841bdd1739d1eab22e53c8f7bacc43a16738e745c8bd7cde59cb32768b9cf431aad7a788b39d174faec0e53d1d489364bb29e0e2ee2e2373b156dcc5deeaf)
(br 97
(k 7 11 0x49492a570b2ae9fc4c20aaf418d938d0b4794e15ee3364a71570b4ac1c496069593b9188f25636e714585a26275072bca7818a76d9ce6e48171c9c4f8d31767a4cd5b42d3d828bb34d0389903206bb1ce6ba06a742d2b170e324ea7578831ec41a142ad2a715d946ef)
(k 8 14 0x89b5cef2569690af72562767a276667ba17172268191322c99a7adb3bd561179ba1ad7266e713d57bbd66c91de08f6750c4ec3612298f739cef379161de6f184739de184779bece22f13bc9ac43917bc86fb3964438e73790944cff4309f3be768495e3de270d44840a668b94c9e9bc8b06f2c86f319168907128d3a45d021d4874ed178691345daa776b93d0b2a4c2449e6684a2e5312f85a2e1ddee4bdce779842ea2d6617471354739b296b3aa4a1a9ec243ba061ce7f2e9461fd031ddaa61226938c239e1240e2e530f640daa8b4a92724b45096468c30d0963091a93c6c9d95e14ceed50ee408733551b434b20963bc351b3543a36d0b44a154ebb))))
(br 78
(br 93
(k 8 13 0x12f49c59c5c11b252f2a4cd4a4c15064141d599254151233cd74a9ec19f7d92a6a4d4394a892a34ca1598cdd45fd946bc946bcd4ea7120e858cf9d9070c393c6493c95ce0cac936cee2fc6f14ca74ecc324f1323292b5e061dd26a31235252d24e1945183a2f0322eaf6184b08bc0cda458ee6f145416074725b35679232271b6d8771d5928f13955e5e27aaf99877186af0a79d93d4d6063b95f070ee57c264e50e3621281d9d432068f919791238195f3d20e95d262ed5)
(br 89
(k 7 12 0x5192782c951b12b170ee4da7b132b23cd0249c644961686a328b95e2bd03898731cb4b20b398489aa46750ea9915e8d93afc40d336b9237383a90b44c73592053536c89c8e4e0e4812069348e2ec326a9d95e52d3940e26d3)
(br 87
(k 7 13 0x39c8db3c8d90991afc8ba0ec327a4652520e6b9bc9929d9e51c89ccd9220ea8a5b3d20f3361c0c495c67b9170fa6bc959e225921c48ba4a5961ce46b889a366f51c8dcd4db3e93241d4e14ed723c6d9f5921ca4aaac8739c9eb6d7e4cd4920f7927a41dc76723d8727)
(k 8 13 0xa5c2c4de17031eeab21aa3126818d9287035594b4e4d940d471310b6d9795251913d969ce712469a8ea82a64d55588da16cf0ea82a64d5539031564f9332d1dc91b9d47271237ba36b7891aac91a8e9628e721ceab29c73a8e4f0913e0eb27425463dc3ea86cf226db1b64587540b5d56c9113a58734e5a642d3d81885a7b03938d719e6bc9c39a87170e693a7281c1c12eb240a6ae75586bd1ce71ae42d7e73c9c46d23186de2576f39a4e9c9454d52581c1d4620e734e52740c9e90746e4a86de4408699d9ce4f52b41e06590c246ce646e4e27b254ae07490c29391b81c654ec3))))
(br 106
(k 8 13 0x45ca31c634ca365aac40d46bf1238b87749e121129ea7c9ea049d9963ba06754d9095190745d3b2468522f035591722f3b22ecb2569ea14869dd4ebb12b0731b48ea249d1314e679bc89a2e44cc34263693d1c89d645dc8cea30d13127a3c5c8bc8e7aaf1275191b25d56645495e55108238a92754f55e28c95a7a4ad3d49abe6624ea3a669eabca3538cf903134bd2733e409e681c5c84a2e3094e61c1d76c903aa7acf578651035198489a4e750ea46cf57e99)
(br 100
(br 87
(k 7 13 0x1034251719f130c6458c30ea91a2f551866b368449acaca7b551eed74291313589ccc4b90a5164ef73eaac1133ad1d7625f5551489cd5ee22675595454d6670d2aa2cc86967651135da13553a92711a3e86a2eceb139a8a39287b9f41dacd0b1b1de84a0e3de3289a364651346eca44c84c6eaa226759a88d9d47d29cbb929ca1f444aed0a8f)
(k 8 12 0x9a9134247d3a90ab306f1f4ea4247d5155542aaca711b2379126e8dde48dd25662366553855136a48bfbc88b449d47b8a622d1b4793d3399495a7a8555b64287274ed095588da1727425664ec3ea865991f274254ee5136468ab369091534791386a369b236a708f89a12ab3a883a3c1971342526b321a9f2368691ea710d388d947aacca22684acc424d689a6c47906ab42aec46e12898cf236f742c3aa9e4e1ef13166a191f270ea428cb095d84352665a071342447c9d7e41c408c641cbf378a645c4c3288f3a93d42c24818835152542c9d5617f3f176538db85c1c5da1653c9d86a3))
(k 6 10 0x226ab14e46cfaa311e4f91744da624a3a90a81226934d59eb319eaf2924b53526a4d1f5491c622d56413a905117251ae96a7a5166b792dac89044d58693d24cabf))))))))
(br 64
(br 97
(br 74
(k 8 14 0x4b51b42430963544aa8db148b8f65b89216d0b1e8c2a509242ab43095a35d4a42cc54b8ad42b94525561854e126a72ddaa52b4c184856a88556a8c3994622647c5cfe2273d6283f90b9152532d924e91a5a48e6a44d0d12719a28db4ad1911349dae24e2e5bd3479b522ccd4aa4a5194b473cd4fa2dcad6a47125650e337d1ae35d765396f4d1573534875534e5514d584a746293aa887d94849cd329be8612e896a57072524ec5c4ea53273be9a1ce93a766ab5)
(br 86
(k 7 12 0x81a7439a46bb20e49e1681b1c256d73ce2e8194385a334b1767296a0cabb31c9d2d4d21ca3d2d434a745a2d612870e354ef638d1bb2a9e9188dced03638849d5515a9094ec4c24d766396a394b54e8b5208a72ec9d168e52ed4adb113a893d189296045a529133be12a3)
(k 8 14 0x11336c899b78115652d1336f02410872dd3e53913559a48994b92885b94d993a47591b2698d934eb34507d5b43ef0482a48d934d8a28daa990f340d3e2ccfe394c513f5914e694267a166d71765b93c9f8fe4f9ae261aa831e642aac1bd3617c6f3eadc8190349eb20ff2740e7aa7438832dc42a06a72cdb621acf1fc72a6a49f2224b0744eb27d1ce81a9d469d27e779c67394385a061bc238e6919fc38a3cef27e7a4b4cb215032923b99642a075f2da938852084fc1cef9eca46ba56465ca9909f4e9773b6d90b3149fa746c9a62651763d1c9f24e81cac55a76bb8991316d630fa9d2ec93c2d46a521a8ca1281a161263e9966296c659270b26693d3485acc81a762627e3793f0720f27166e7126ef6d95b51cc8ca4559324112b859764358a94d246797694c650e19f07127133bc43a9a85a3c83b2d46b5)))
(br 82
(br 98
(k 8 14 0x12e5d9de1d4fe410672cb1b910424f71b612168dd242284f104ea524423118e4b91b45cd722f4531ca29ae97738d525cd331c5d98f5110b44cde45da67631cd3114639a6315a6920451bccebb0ea7f1768b1064fa56736c95489a1aaca7a22561524aa3889dd8471524d2236c0cece7d493d2c236692551c4691082f8043491b3b9cf69544d92ca74a1a6689919698e7524a58fed934c4edee699b2979589731c9eb646bb4e8e1cea48b3430d71727a2cdce348ee670ab414631d8ce524c73dcef8badca792337b2c91a764eceed55d9844acd7515967389f13e77aecd74ae7605abb4ac4f88c8b576a3844e06572744c4f66641a26d705aba925436b345108208c23527a1af3b89a164522e899f71aa9)
(br 90
(k 7 12 0x6b2cc94a8e23dca4fb1c95b54a4912638856992b65949ac8595844aecac6d26eb090519ee6f1ef4f1064354e59cbc5990aef5d8d310e59aed3e3bcd534c7ba7ecb95853c656172cec6a8bb4ae7642a0627f2b10b2ed0e8bd1d9713)
(br 101
(k 8 14 0x1cc8b176970c45b9665d9845d842c69caa90d9238f74692e8524a8b88ca4ad72cd0da29172eaf739e7650d0d8485dd145bc4cb3a8686c2445e0a42cbb8988b4392a232ab7bb5ebe6f095a4a89966ce297176b8d739cc72b6860bb31cb36722ed718e56d0c6ca16b337861215431f4b32fd3c45d565ba8e72a3c8ba1622492b6529a29172530784863c8d0b177179d822e2ebb89a7c53889a2ed71ce6bcad563952b44c95c24d75b95b3f)
(br 93
(br 134
(k 6 10 0x27c7bcb4309aa3dc6f53cef227572c7496b9dc5590e6bb9c43a2e07471105664d848eb2291654e85)
(k 8 15 0x6127aa4c2477a9c19d2d448674b54ec71ce719ded921238e26d309f29e763190e8bb5431e5e226c739cfe1c5de17c93a267f0e2ef3988b29d3e1c41bede48e5e1bca74f9df630e71cd239793e9d1ce39a464fa1ece6b0592bb614f5b248dce96a921fc7bcbc9f3bc9498e21db26a9664e2b45f27c8bcbcef1ce17e0e4bcd5418892b5c6779647793a27d0e6b9d90336477aff3b89d0c898de7786f1fcefb2894c95171071322e89dec1fcef89d94622570b157899bc42c5522e4e57e56949fc8b8e2ef06f18889a2e313b8d2ab917739456c89d34e932f448d32529db6c9512f4f52b8588b83a1e9e037a9e979a47785a273b13653a15eed7106a7882a2643b5ca729ee7378639ce538c463d3d233de5e40ca7b5c91a9cfe45cf74f89f12b1722ee707a4690537a15deb3))
(k 7 11 0x7189b1f6c638d13a3a7cd7226226a1cbe161ee7d72aac3dec642d036b9051ae8e1ddcaa70d273a0642ce518828d1248e7ae327b0b0d23bca47a40c89c2d0aad12f42a064be265689f0b64650a81b5c7b88540daf2b69acc2327d23dca569174f94727c418fa59cad492564254e47a1495a8b2d6992d256856a8851136ca2c599fc1fd2f21626a322e45e9229c8f42b4daeb7)))))
(br 107
(br 86
(k 7 10 0x27a94aa449d335ba7453929728ab4a4ce25eab1bd3abb24e9494e8bb1c82acaaa9ca495490775dceccb1275db9eb2092bb13ac72a4d22d22e39e4e5a49eaa64a3949ea52a931cd24a494c9702411495d98e51adaba8492149d28d2a4adca4aeab09)
(br 84
(br 132
(k 6 11 0x39c2ccbb3266694a564a68a65126d5176e524e95855ea4b29378b855aecb73964e32e57619e893a57611c53a85)
(br 62
(k 6 9 0xb732cc70e74ecd431cb7252cb928899a91494a8a2266a4a64a6510b5bb9452d1741d139287739e32c5)
(k 8 14 0xbaa6ad9045148d50e8e29d14e8685d1164ac520e1be2644d03928e52762e8ccf423238d653a5f50d4658a94d147b9ca22c8cbdce5b29b239d334dd2b18e9bc950d629253148bb96524493d1e6c513799a5f130e7628c53967a9ac9c8688b3967b1710a216ca0b742ef4b2da67a49d4b62c96b2175614d49aa1b65224a5a265f4649764a4fe1ac518acea4b29a2904174839158a3dc7bc950d4285d0b7aca148d1a89acf4c50ba22b2492aea9a8f4ca1353d18ec50b73289b4290742d0d62d842691341d8a2ad3731c4698b9524f599ea5286f04822ae2ee765b61ac54a49d3888b3dc4693b2513a850655d96ee529a5357dcc93dae9ad5d489977020ce5767a452172a26f5d27b8d5d6b2c58c9a4639591e83d3268a44d2b0d66a2b23d515352748d2288caedca514caada5a6b33d14510ca410c358a2d)))
(br 78
(k 8 15 0x6929234e056d2320cd647d24e1892549ed230882c9f03a908b3092e42a4e2122e8cb94929a67b9258592f89a2ec70279b677338775189dc4d2b3ccf628a849dc9b42b244650d45c42c2d8a40d8ea711324f0351826d0b276d89b4a8a322eab265a63dd8eb30929254ce26d955ce7a588b28c8ba27330d697a2643b4ce624ce73092f21b2b2562ca93170d3191472542817ec3091a428cb244ec226cab44b6489d5c4a8958ba0f49232e793adc5b90b45d031aa49d294ad256d96f5f379174d42dd464ac9c93a2f292064670234875aca8b2567892b6c9521c6d90e6f16e7393e9e1ee86917679aa6dcec93a674922e93b9c739ee89d5e5ebb)
(k 7 14 0x553aaacb70c75396e8d1b23086126d762ed6e181208a6cf4d23dd331bc8b1b317ac959a2aac72976b71e686a2e24f5951616a742b142144daecb729d8a9512e4590a2154e10aab639556446998f493556628ac8909a4a14651f472b156e99))))
(br 132
(br 86
(k 6 9 0x16723cb322e8dd545753d556765569296b1c28cab2dce628c91d54b350d0e1615248f5550d36cb2aac9)
(k 8 14 0x10a9b13e53a1cb72cc394855b92b2aa95d25666aa6421a35bbd363dcef5b94e4f566c918e0c9ce9f4959ca28d93674356e4ad66254a718e29cb34325e4f9acb32cb0d5da742eb5a5567a31a4d2ab3d0e59ef048232cc72ec599554358d5d93418e649a505329ca0db47aec55976cb2cd0b3d274e25949d0c927a1e9a47db299432c9eb26ca22e95cf6aa851965b976e50f7b293a2753643b56c2414650c74d90ed544aa42cc5b96ccb41889963b39acb3127b1d0c7392665841da9ab0d5d8d332e560cf4197689146751464ad46aa555ca52432d2a86ac329095338455b92b65a244a94e9d3489f51ce52375528e24ce74f9caaab1caa9ca95b2c39965a5b4c4b9512eab2d53e84290dd49d4214ea9493b6110d51d55418ea32e564346b23d76892ca2eccf42cea4ed250eb5))
(br 137
(br 62
(k 6 9 0x5189d4ba4c2664ad932c31d92ab09f4eacc4d4451959232481d1c9f63892b252b3cc9f6582f98e5b3642264acb62aa4349573b86798f4b0f38ca6b5d0f367a5d2619f474ce0651d2b3cd96b5)
(br 77
(k 6 10 0x13ecb31c659b663b2464877b24d62769f6288532c9386aec34d0a6598e49d1b40c9731d92ab1261e642b149d265b23249565adc498cf31cef9d9616ca06b30d6598cb168d2ad)
(br 67
(k 8 14 0x24ccb364838b37b8ad63d3c34e0e3656e325ef5f3bc93a4acf30265a062a551b29b21dc5493a64c0ccb3645b6d19219d3f3dc8b548a35692a33cf73156a1524a93b170f76293b2518a4ead43219ead13aab9dc4ec0ccb3645b5913b24ccb629b210a6c952c52089d2a45b451465596624c775a85ba14951765ba74c92d6ae1569d2d606275b25513e4ecd934cc7325562ec358ee4aadd3a1c4830f78ca3d522ecc70d69d568cf0c254b1465c95354356a69)
(k 7 12 0x2dc9731c6c92e7bd7c9aa1a2b64acf0ee255266cbbc698ee22d2665a066c8c51dd0332cd916db46498a4a8a331d5a1d5513156a45c6293b251bc6993ab50c8f31dd03146cb19262b645b5904e90ac932d565b89d1650d5d92b27cbb32566164c90b264c642edeeadc958b450b72ecb34e885628c54a8ab9dc3ba4d035a9542ac9d5d89d5b86b1dc835484a984891264fb149d5a89d2d4bb31d5a69))))
(br 147
(k 8 14 0xaba924adce71aac4193e95acc3f91659a9ca49b2b70b52b6862d4ad59859bdd571563cd3f3b0d21c725c0ad34916671a56e7628956caec4650720e9bc2d6a2a5632b566214d95b88f2cd075db3c23e865989d2b5c677b1c2cdce778f73be2e23cb38da064f4cf2ecb783b2416a4927a62aa4822d4aa3eb542167d6d95623d5a27c264faa1a9c3ea86ab2ce1a68647ab58e1b69d27cad324c7598649f48f13eb35b8cf15a7f27c4f93a4a95a6b1524e92a56acc4f9aa6495a8f5d8bb2cc639766918e77177491ee42db633cc7232db9d959a4a147b98e2adc6d912b6d9c65996e4ad56215762ee362acb32dcbb8294353d2b8bb9d8a9b)
(k 7 12 0x8bb4c9718a4e992c719e48db6146cf36d922372f3bd5527a85b247ba7d8ea913e419ca9587baa5962aa833949f6391b32cdb3bc3db1d92ab10d4e835a1a8d2759219e6b1168d9ee8f435521932f1bc8f1ee8ba7d8abb10348dce8b98e2a5deb31925d93d1d5296385db958118e5dd645a31cd2ad)))))))
(br 56
(br 100
(br 86
(k 5 10 0x84a8ca904f552695664a44d1b37a2e84b3c6c43a925514258e4f5530b)
(br 70
(k 6 9 0x81a8c439454d84f9473b848cb40c493948552aec1b4e5212857b8592128f43576495453946d2159eaf20667a162947732dee728cb14b033093d4250ab3)
(br 68
(k 7 10 0x2145d88b21c9b35d8eab18e9f1263d90e4d88b2fdaea322e5198e2fc85b1c77a4e8983bbdce73be76bb30850c8e18cd6bb42a94628a542855565451e8da33cc53df6259535494b2db4228aa42d14a59c8a52268b1bea2af)
(br 66
(k 7 13 0x4647d257091ee85a124d15e556264ace55954d84cf451559928fa2ec5daac929135867aaf348b0c1d3729e53f224aec37d256256a1aae4e41e463be376506a12ab2b0d145182a10923c88d51291748eb355057aacea256abb2cf612c51b6518ef26ccb1deb35d8611bd391ab095752d15e5dab34506daad066591759cf5ee4b4308eb2515663cf616a5)
(k 8 15 0x1ce266bd1437927091b45d1ca7d06534a8a0afdea6aa2c4cf742cfa21a65356120cac6c24859ee7d3089437b1a168b2994d211444ecb353944793e72bdd0b3e86ad96124d26e3b92346ca999f13579234ac89cdd263bcdb33e7645d231569ba8b139c8ef2bcd70ca95a9f138688dea42bcd3595147d92b149396d18a6989889b146d5781a46d558659a66ec518ab2996133d15235d4610eab07d39aba93a72af04519526129174267aa9055a768f21cc2a315e5f8cb23c7d55a5dee25c6591759a4ca891b26c9272952830ea4f62e559fc3a8ca49e123dcde424a91ee61ce9091be5a875d95f12e5d9d41ee93308bb3a8cb9ec5c35d269689765a06ab18e5193d548cb5dcee164e4498c46907739d2e61126738db39e761ee9fa373b198ab2268dceed64cd274951b338cb39c9310e4992f3b9baa58aa5)))))
(br 84
(br 82
(k 8 14 0x139025184894a616d711242e524267a9f1ca4193e2bdee40cf738e7a2468dabd2d948d71a4772570385afc4986bbdc99a4d0b3089da126b38d0b18e59a4e5244c95c267a1ac94b5d12cb21244ebaa39de4ed130cb84a263be7647a18848fc466535d13b1b3bd663dcef4b53b1de8518f0332cd61de4a8fe439848ca2442d569da2e9d22e85ca5ae0c45d0ab37a122522e5590e612748b93b44cde8485d30e349ace61abb22683a568284fccd234ae7a24c6babd3b9283511493a761fd2fb1a7c7399633907472269d93d9391718e5e99a4abb1574ee4ad7055bbcd7579ce13f271af3f9d93f65caf1a0af9d92a4990ebb15e32cce32c9524c875dcac3e86a0d45a22a0c338b69f24ad710832c5599e571720f2520f2312eb2aae19d5e65a7713b886ba4c7b9b644daf3b1136babc4de2e41e5691b2c91b9e72c5)
(br 62
(k 7 15 0x226db0ac84b651c7353949a9493abf09a2ae52cb13a4a49d82a6ac709daaccb37889a12ab25865a7cab9184eecb09495056db144aa6a599052557e4d5056396b36d2339d8a991e639d7e639962fcc7156cb948ab3dd0b06f5786f59b3c55b2c9a2bce712b48d563db2d8a450e7438c531d3215ec532d3e5d)
(br 132
(k 8 14 0x26c7b19e87176639ce3950567a4c4e8ca4b52a1ded753465df50aab13a14c6f26a0a728d7394ca33cbb32d0a9f04b48c3290adb4f90e2ecc749841994951764f596852985da7c419263d90edb03d3292a1aebb32d0aab22644d1b49b3cde35cdb15ecf25abf08f329615553d4292abb13ecb459a42557e35d454158e2ae0a265136ca9318e254e643ced8a9915e12a42b6d0e31489a36bb236c739d262bd2d31c35cc749b153217f2b0af62a0c4a90b256cb256af6290ad70ef4993b595453284b1de8da4d234a90abb55821d0adb23689a4c3290a569bc5d9ce5790b47679144386598e44d76db498a32fcc74c8af32d3b28e2fdde4b9949eb9463997054f97432e5631ccb4f8c74189312637a6c7b9b6af15e9da5a875d865cad371534cd43948cb95a4f0745c4ccbb33cde4c9262bc9335abaa3c4daed5)
(br 172
(k 7 10 0xb31665dcec24e2e32d161768f434b34dc4c5d90aaba063dc8b26e763547ba5b2545c62a2e4e8718a599234650d458ab24c639969f0d2cf8b814c31a2d8a69174559164a17e679acb320ec50ba6ac34deaf25a26b134666625e99c4c6aa8b1937855aec4ab3c9d272c58b85d84b650bf2ecd29d2ae9db164ad7)
(k 8 12 0x1948519632cbf328415693463a762bb55898639ad5523d5f3d085b5d135f855b5d7663a7446d2722e8dced5e2acc724b1b8984ec95aec521a628499b632e46af9d8cf31c9b18e62abe4e0cb33d0a26abb4acf49285a2561ac510a9d8991309a4358a4ea4c2289d1158a4292a6f4d5af951762cc879390527ed52473b18b275790332c62abe2635486b15ae2eccf07743c9c62a1a33cc59d8c593abc86863a4ce640d0e3155f13208c50cf3155f3b0c54388f3155f2723286b5c4e89d4358b1334db448d8e17e6398a87938255742ed269a8bb919cc6389362a1e2619e89167291aac52524e8532268b1bd8a6909f354992e8b55e3545d17685d94378454a8ba894a4288e74c9aac505d354a6174d5378b32fcc74c864898ba4a58a4e8b5af45)))))
(br 68
(br 86
(k 6 8 0x63a950909db1d4a14ac732e13432135513b528cf1973b578cb2ec52b1e2633cc7849ac9494622d094a4735d8bb4e92942d8ed7)
(br 82
(k 8 15 0x8b9146298e5354413ebb8bce427c9339d2d5d87519c9f63c2439c6bb2c359af035d8d71d492ce58e27c835e48f434d718e751766598f3957924698c5338c76b8979de37a173b12d4a8ee8712d46cee4cd2635dce81aac4a8ee63c5c6290332cd66bea465af239ccb628e786873c352d6be349596d83a268696592ce576611064f9ae35d8e09f31e733b0559cabce7628c75e4c52b30d22ed72121b63f1ad1b9d86f559098b8846b8c284ea486a26818d719c9b40e2f395da7450d0d0c66b6d8636b830a2e37aecaf63847abd9685)
(k 8 14 0x177092644acc71fcbb214738489744d2743845b1c30aec308aa97212856b8439aed331cbf067216766590ebb4f9131ae851773b176cb518450b441515512cab69650bb6d2089334a8b391ae4189622cea0a3b94a85d07771a553e1159f091161564f99e499a67207331c8a93189542590e0e53e0ba41425266d3622aa8aa88beacb59516721d42ba7c2b8e6cf84a155ec51361a496b1c81a5abf0f63791abb6b8d731cbf09b9d9ce96aee12315252471710a9c85a6f26427ccf6292a42c255e9d)))
(k 8 15 0x41d2b46546c309caad6d515ae24ad749c81c4cfa1ae47d950584afc20ad730e8a232d744cfa27b651d4e541612b30faa2917425ca2069392b46cb27d17e69187093a8d723cb4aa27d2a2b4a73450c326c260aaf0c3126c7558f724ccf28a848f4414fa2572784a755e1263d28a414fa84a7566d50839deb9b0d3b518379136d89d91cec22e9d6b89d89a4ce7558c71867739c4ea4d66c525a73a066290b61842cee81b5c7bce58e39cc72fcc34b8bf22e99a16c316d03698c318667206a3a0c62896a5d2740d7e39d672b09d9cf695469639cc244d0b4b90b6646193a06d72128991744edad69254d7224955182ce53a49c4658eb31279ea32c372a94212cf579432cc84b3d0b6391303a314e42d4253aad))))
(br 40
(br 84
(br 132
(k 8 15 0x16d11b8d0da35d0b651aec50b75b65211a85559c73d0955a9ca5f5ad08594c6f4f8ef419b4952aa5f4d5aea8a85628b514d34a548dc6877ad46510e859b4899de85b28e5595570d24692aaf19e5158f3b1476b9ee8528e8db9d3a16e9bc5c72b1b2916e5f99e62c9c9d8db235655593e5bcae7b61156468c5434de23cc54986dd345b2750b4ac9617ea693a85aed2b338b72350624c42a7d3636c7724ce74b50e18ab2aae932172d39c4ac7e44d3735b2c32cbb5592633d3d42d6e2dc7ea38b777a15ae0bac541413b136b91e62a1465a555e89)
(br 87
(k 8 14 0x41d25634d9594c52ca2698b192aa4d5ae3598a890bb939ae2562618b255545b99e6598b3d20848d2a62cf46798b2513b35b084d12b3d0dec58c892c9cd718a4ac4cb289a4e89312a6f62c670227a2692b79237610d64ac677a690ba4484a9325d1b48213d44d2b7908f4ac6462d84d36d15d428ba46872a148d149171bd2a1b4952344a8da46f0444dae3598a890851b6ca6367a62d848ca0e81df4824f57d13abede481a0e2af3d89d843166618a538b8d7379171934889a0f3522f052664f50537b145b591b2b298a0959ac4c268525f98b074dc62c96f25945989a4aca49d15d8b8dec58c96527492b16c223cc50d66b89333d8a410b51345)
(br 107
(k 8 15 0x594c51749521a8523485b3aaa92d22e1a890c5328894291b1921a2364a968959a881df435a8e7795b658c849b148522e89a1a9510b44d56314e69b98e86904ab9b64990dbe89ea156e2766b6118a42c672a6912a396324f495316c2314e516db445c6f1150a4a845469354b52543489935938c592d844ea7a5cd4762c64d24f4c52268393d85a32ab22e898658ccdcc7434822b462a249d2345b592aa3164a8686525496a148d0c52e92d4290d4a8d9468142dbc893c1caac2d130b4aaa1a41449132570d4d525b09654a4428843d3963345)
(br 137
(k 8 14 0x16531462c643598a2148d86a24434822d6c23163220cb293a62c6702691b21bc5db5a466d86d20919584d36d09d1164a5552541453126458b8ab36c9f24d031761f16cde4fd6a32d175910d20c8f5d8676397e2ed6662d14b29b262a3211c6b3150d448930c7a392703366da2148d2543690a4a93db0a1a412062dac85f995ccaeb6513f032b2b6a1a4119e3beb2b6d846398b19348930ee49d5c63cec6397e59c0c44b668a871b2818b298a8509362c64628d686a246cdb48243486f1555635955b46dada415844adb61c765c0adb19348932ac22d969da069f206dbac86ca76c52cc4faee8a9b)
(k 8 13 0xd931492a2442a0673c6438c8327cbbbc8db1bcb78c98d2777f4aec241c62c943796f19c09a4629324e8da1746d20882de5192076134db431cd62fd1e27673c6525629254ad674518e228ef8b8db39c85b3cde4596b590bf31e8631cd62329ba7a95b9d8a3cd2b599034654520e8cd6495adaac907e0a3241e2881d844127b59c69079c8c75696b18b2336ca79de678cf44a3219e8c92a651746db6904638db18b6db08bb31e326918a27d8e48d77450f76287bc5cb56399622c6f67d66769b)))))
(br 76
(br 132
(k 8 12 0x729ce3565a59505499947298a395054e9aa7d18a5a9742e8257285d1e8ab354c542885cace55a90421aa3429aa1fc851ccaf5a8e70e627a4c5a9caaf4b4854e859a14d52aa24d2d2be5672ad43e9ce9692d938934b4af278af3990a9dec96439c93518852744eafc275064fb1d56214428855198ec506b8950a9d5b89d579270ef3995e3555533ce46997e6acad6a8916e97a6e4bc83396361b6b1a7d471aad720ee593a5a2743bdc71b18a5f9863156f2715671c2e5749)
(br 62
(k 7 12 0x10b49c34e4b131258290e8991351b0cbf20a72abc398435184324d0ab31ca1e8519563d394fe0c4e51ae618f4e60a331e367b9cab7226b329aab42b146388540d463dd5ed515e4350b6b9191ca95c6d0b939654e50d2cb254d62654539233816f48524e8cb148cb9472cd75a53485355511e6a4991525b1188b724aa22124ac8ce4a4b960a9d)
(k 8 13 0x9d314899365790bceaaa890b543927579256b85fd95055358646c8d16a63cd50589de431c9b9395e6b97d5350561d242755a2dc42aad8b1924e8985bb15ae418c72d55a137272564f95b1310ad712a42abd12362312ca33951492e9492b4c51282572863ab42cd8a5d1e889aacb30a3929658cb1462b550a2173b2ca62c9c679559a8c72ae4b135a886ad46a96a34a142246942b672a410bf3953a24e9d6289d568c32732744d6a30d0d3222cce52d1745696aba99457b546195e6bb9486b145a12767ce4e52723d0ca0f4bad920db45b8ab2cd8e2e3792254649441224ba4684956e61b5cb3428579ae8920c92a33754153a31cc32cdaa27d2b18e4e94719020a16fa2ccbb254358b45)))
(br 68
(br 86
(k 7 9 0xc70929cad40b4b2166aa478679ac8f938472ce6b18f5523e76af0e62aaaf15e399042d2c8b519e639cc4dd9eb38c74dc87aaabcd61b65f98e732bd1f1322685896aecaf274c78b82d3782d10b5f96e6395516d7)
(br 90
(k 7 14 0xdb276ab8a3196b2a4d039a90710e4db6d339c89ca06abe055992c4c2dd3651c3e9843e9253943c9c4bd2742d464e89d348934d90743843aee8e28c95146672faa69aa50ecaaaaee721ee872fca4a5ab73be5626c67a8ceb091256789399e8e18a732145fc9d039589320e8ba4b294cc19c7589b3e7240c67c4de6af)
(br 78
(k 8 12 0x19c45494415ae8b0db6bb02b698482ab235f6235d6d3092559702215b2690bf2bde66b8d54f9f4beaca6a995534d54a9515356582c24116b72edae2fcbb8985a1b313116d72fcfa10a313642d1f55e08539d464adc645adc9da5a7390abb04faed8a4a90aaf8496443842adcab2ee262acbb26ab76b8313644d2155e20673aecab18a82abc5a2fc39daeb70e642abcfa3dcc725a7390abb2fc6ca8a6a90a39e0ab7095c9cbb62a0a42abe12210d76ca5a7398e36471c0d7e10593c1c5b607132db2b4357649535414552ca82a4a8520a9aa555f39)
(k 7 13 0x2ec930fa8686ca1e4e10f2524a7d8993b0fa9da929305d1f56ed907d3b996611765ba1612a310a3fa4e2162610ebb1fc699b25b9768584a7c426927389f6c8b72ecc2146b70c6bb42a6c3e88a1744a1d47d0e69307349cfaa30ee63a3c7a24a450ee49d3e7d2a9451257ba27810fa37d4427e6f0942abc12757c247a428d328cc20c242d1442c25aa95))))
(k 7 13 0xa2a12a3136559a44f5494d9466118ab8925c68af3a8618ca42a3c4fafcaf0b36ba26215862fcaf34d142d0a32cc59a0e4e1064599c8f2788f3990b0914748e0e1864fa8d7e5991b14c8f5797952591534c891489a12a28d744c619472792a9b055b9f4b29d06d2148244caf0a637a1c4990421e4e57de4d2ad))))
(br 48
(br 84
(br 132
(k 8 13 0x15d5f56d0da394fb6505b9d996c51ab8d4f431596aa82d9ea1a43486aaa15ea9754a4c52eaaae373a5550d4f49a514d596f046b8bb256729765b9d86d2553d659ce3565a1763b89b3b32ce74b782291567196611ec51066d1f41f56e9525672976a5658cf31c67aec6299e638c5254a55d9a45d98e679dc7ba0e6399ecb9d84e8d44d0a739936529949549899a7aa516e5da55cf611964e5554acce1148d20e95a864ece7596c24b5659e89339e1aa526c3b926969ce875d88d4184e8b43796e969ce499145d235ae89)
(br 82
(k 8 13 0xbf31486ce45f98b2b26685b245b9666497ee505fc1cef358e73bd661deab997254658a39cef86aec3bdb209b2cd76c72fe064f49597719739254f5790475da265b2710392826d7693cac9eccc9ec0e2e39c9320e8bb2d038c92b17733869275144f50db1937a296f41e9f7915db1a9fa91276114f9ea1a8985b5c3bd92959333dd0b6b9762066599c8b98a5996e65b5c7b8c632d038b90ec910e55a0abb3593917e65b2449996d719681aee0f1318a5d90339d2f378cb31e7e2edde0bbae8d74acbbb2c3462c94328e3da9ab3d21642dae95846cbc6f3bd76728a7523bcf71768ba462ee4b070bb92c4d1b1967198e5dc2c3dd926ba565dc36c238c9d2566bb14a796d979debb8c8c712f638777b9ce77aec779cf2b0de629964a52763b5d133b)
(br 107
(k 8 14 0xd521a952342e91b190b72e91a8912a4682558b0d31f521354e914e51ca1d13386b1489a1a95bc85d9965ba5492a1ac526a2758a555354aea6c211a4eb9423ccf2ad961ae76c58c9a4b0a321749d16db48997353e1a2360e4d49d05249d2a8db090b25694a4f0726b134485fa269d3148d176322fcc7174c522e85a2686a54819ca94a344b48a89208890cb45a7e465ca8d112466ea9d16d142764a9a889b6d354382d25b355589fa4a9a994953951a41c838ff3f2273312a2fa5f2728d6e7d)
(br 137
(k 8 13 0x22d1b0ee49c64891124e93222495264836d065aeef2256c2315121acb331632434b31695731c672b699c6d3f22c83450ee2fde618ed940d062557621a951ac4af048211f254d4952d6c21acc523e32691128c89340cd9b682249d819b36d16881db4daa1ba91b2498bb81de49a92a5ad849d88f81c64d22173b2caaba4c1ad1ad91766397e59c0e8a872061b489286628d659c642e9336d2093d4359521ba90bb49a0665de49a92a5ad844ce7635c64d2324250bb499cd5d206dba2a6c2de8e2acdb958cb798b74190b275352f28c9948cb15927d)
(k 8 14 0x73c65251051ca5a93435254c5bc8952d473ea6c218e67cec6791f03106a191ee78c9a48c8c92d8ee969b250c8f2ce076d0bf256bb31cd64dcef41c72c951e364e76289559d1420ee54ac835f98a41cc54d4a3c9592639f4436da314bb31e8a324fa0bb0d18b254f7521b65d149252d486db5451927db085d448cb1e6cf0ef99b24bb8c903051d8ae78c8d94b503b69045aace3598ad485a9772d39c63c0ef240ec22ecc70c0dbd3b6291ee740e326918e358bb4789bb9d8a2749559d142e8db26b2f649f64e9b)))))
(br 68
(br 82
(br 100
(k 6 11 0x9d4350b45cb78d6af91b42d035590343877aee2e42d1431a2e2ed0e21681dbc51c1c9ea1557270bb28e0e3593d2ed0b132163647ba8d5628d8a3dc6f53c7bcbc338ba42bbd773b)
(br 107
(k 7 13 0x44d0b216a72164f5052321de275f3786fa7889b1d0d354fe45d1377895c2c95c3424cce4dc5c498d2a490b192af1397aec2be6f53d7655b2c99a5e4350b9593b32e262673d4e64e32c7739e32c523234e2e32c37a16262147f85adc3f8699ec869747399d7640d46bf)
(k 8 16 0xfab3adc659a6c51a6bf2d44e884a26934b5035187d59d6e16e77d24e716ed96288b214a36585fc9d6b2b0421e8aecbe76898bf1bcef1463d17e77877c2513d4837b1c7b672390720f7917e77884638f45f9ded48c732c7b4520e77a86b393a2d90f0912f4e90f3b2be31e5e58ddf133595b464ef494839de41d7f27117839a642c4c5f90e17f2744ef26b0de979de2fe4e5953d526122fe274325e77917464bac968a2fcef207635fd2b9385fc1cef4f549848ef89d9cb24f54932c41517738efa4c9d130ef6c86f65d1473a9e378e7979df3b6286f0e729ebb2f2c6ef25a62b2a39cefb2c243b92631d0b4544e1abb1966296a31cb518e5a97e39d8b6316b3710363a1c9d3388badcb528a93afcc520689db45b98b2517e62c34b22fc17eb0adb27839279294f89d9c2fe4e89d0c8ba264164ac528a89c357739)))
(br 132
(k 6 9 0x41465214d5043aecb76aa5421c37b5c9190e85a0d56276a490aab5d85d2c245524519dc4bb2c2aec69ba16855bb142ecd242a0a16e454a9053146b9ce63d967a9d)
(k 8 13 0xc9192ab0c722cef6498abb0a3918de6dad4155aa33d1e518774b56e20c5d9e641a74951eec9558bb5382398a6918a411aa551f56a17e63a742151e3eb2439d6e20d561ceb75db145d97e63ad537271322644bb24c55587740d3a0da4692a41206555184108a55206658bb499a56a08f8196e9d13aab13a5596ea3045209032a89d2ad0d34ad50e20cc910a49996b728c3bc8b64aec208aa1ad0d34ad5362ac51956c512b3cd5651a74208673ccd2b53ec4c4cc651f4a28fa8555885b1d4e28d6e15653b1cb74c820b552a12e259b634cdeab06f55aec5d9271dc8551add8a08ac50455ba549ac145d96e850ee4288d29e0696d1451935325564b4e75b9543ba5a7394619f034b4e75d94e2d05a4d75a829f53ad7)))
(br 76
(br 140
(k 7 9 0x39c638ca85146d5166398e34d90eb51a62dd8e29cb74e893a1c5f92ac312b135a9a493a266a82d4edb42fc2d6b9861866ba1451ced8a31ca36ad1489a4e618ea10ad328c16a75ae16ea72cc5391e23d2f5996495728d72264eedabed447b91399dd45fd1656a5)
(br 164
(k 7 10 0xc309a4aad486b1431cc526e4e1058645cc518a9d6be0421e4e0ba5a9046d8b5860b5af6d1555f895b94855b855a3685598ab1ee77c9c63c5c719df1b4358a26f7d39441e4e8d8b72fe57654153b091174a58618a7593892c2c4ec5c5bc1d0d6b85fd0cd717eb30bf85a2e49cc38db165614e59c2c6398659255caa5)
(br 188
(k 7 10 0x2dca718626a7437a4649d4e2753d5bb1493a26b51561356ab68b489a6e17485928c35d489c153a6a835efa2ec958b4522661a4e4f54f44c62c9cea2cc85afcb7314819b24b98e44d0d51994956b93d255caa5)
(br 44
(k 7 12 0x6a449a5b6d0519665ba158a35cc36b50518662cf53b090b76b986849aa1868539d8b4518a518399869d315665a8b4628ea314969ce81afe5620642c2cb8aeb3d0ef6d4950d6b9ca10a93a072b28a9ace4b2a776d24e40eca4bd0b3d16e62c97823147520e89a4a86ce46298639d035fcac89a2e24d0321616d739752a5)
(k 8 12 0xeb952721e97d5d64a216ab450c3328ea2edb49ea1a2dd7521b09ca83aa0a9ea72d9b689399cf33945b94ed7a2b144990ab6a8ad52dab51869393b40cc699c3d958b340ca2a6ab68c592a1a679c91718a5f96f2525f3d2170d6b9134346b913628b586d8c44d8b371af0b272b33a897cf5caa50a72cca39d8c70946bade3b18e67429ce22686ce469cac629667510b44d176392e69b5c9eb954a4354f1873b49cb19a67b86b2af0d3493bb6c4c86966a55a85f986a314ad32764990a81b1c52ad5aba9)))))
(br 108
(br 82
(br 164
(k 6 9 0xa7c2c558ce81a6f172c6a7b0c4be36315658ba0f272521a7179e824a538d604c6b5ac0dd64b3b1ca5da5709)
(k 8 16 0xdae34c6d94bfacea1dd4c69937d16e42a5e5f5655d67f9d20e9b905899df6d2ea5d71b3d1deb292dba965d892b23c85d3cefc0913b8851a0b811665b8eb755f64a26f0532abeca45d96f2db6889dc489a0e40d7672ec67a4acbacbcef1c683a3cc69adb2afa4ec75bac944e60e25e576d157979de47cf7825911741dae45d6621d8a22c951078da1689a1c8d21483a2e45ece45d8a599bebe3145991b629f4cf8ce9bc5c9320e859c646dcf6f0f793a122ce275f3f98b35c6bd9c5d987431ee89acc8291b4ab169e1f430cb789b5c5b987670a792b167e44cc6c2c89ce43a8cf4735a41cba44e7ac927ae5478c51aeb32dc64925b191759aeddf6126628e6bade6e2ad771aea38ef5dc4c32469bad14a391b5dc9e4a19c933bd434dc93c966a41d434965a30c83c9c6b97664c4e7b79))
(k 6 9 0x1252c29ee541577d92d146196e55c245396673889a2e6f48d5695149212a2af2a4aed36515095194e8d))
(br 70
(k 6 10 0xa499681a8c43a1221d46528a49970740cef4daec1a485a4d036393b21c9b42576a7097498a54250a44d9642d3381acc35d2665a92b7)
(k 8 13 0x1465bc4cd71f4c324a1687baacfa4b4ab790f73168a2dcfb1909ad849aa4b792a889936619336bc668a25b791aa348ab28cab190ab49c0919b6dd420661937194de4e24d03898c5227356b8e584eb4968ab3948991436b42c6ad2c534889d94c584cf42269339d3b7b833a4c8b23e1611f0b0751f5565fbdd2e11c6b3143b916499134d8f7439d44989332d3632c7b1268199d0e655d86b23c2c966479d47b9f5ca11eab1261ef3d47cec39d3b7ba1c858b323dee755190b1cf472932d24abc8e7b0a933518a999ef192268c8f64790339d47ad10b44db644d0b45dae4ed2d7b87b28dcf3d4ea942ed3628a84aacb34b94528709519790f7a28fb19044ecaa6d8613ad18a0fd6e55a133d4e884afaaed8549494859ee3e9743e89411e9d42d8623d562ccc31a8b32ccf54a85))))))
(br 84
(br 68
(k 8 13 0x1130ce470bb658cb129ad0d06b6593742d6ed710352b5440c8e6ba1a8d0471ad0d0ded7528a50a5378b633cd531cbe47136528834b55e6b10b17d6e3f8a52acd61cc67aacd531cded722a14848931bd5e0df134243782d8494e876a831cd53796e4713657a126b1e6c5229096051a6d24e1ce26849353541566a9bc8a1bcab1ca15ae21421d76d52361a4d063d0c5f98f552384d95e2da9a43aecd64249b2bc458fe4ac9633a958a09633a949b2be1a2dc314af2916ed510e469266db1c8590e4990b5b91b0d6b97484aaa3598a658b7174638cb959039ca94ce174439562bd6e450af679968d798b722685cd45583795c391756e8515643b14858cb94a95ae7d)
(br 140
(br 158
(k 6 9 0x6bb7b6553462d74315766486396e856be54cab22c6abb592ce59db422cf7329651afbd24e89d74659c663dd4d2129b2ae2bb5750aa5)
(k 8 17 0xb3a866ba1aa51ae4c99439c8a2fcc7718d75387739dee7d0af5d8d77ba141769b8d9ee579b4aba76738e718e5dced360fa59c9c59d1465ced5e5153b5282ea3452a8a651f5af29043ed68aba91335ca52fa6d702bad15322266da2c53a1c9924cb5276899ae4391493a2624d5e950ee1dcfea5349450996ba266911639cdea53289da6c49c4c4a92e49abcda1ce41cf731ce743c9d130baaf13653899328872eb5d0a2cac6a8b3b15d58cc74bc95a1e4e529aee718e73a76899ae850671ecd22e94aaf3eb1443a768993b1ce9da1c428be32c4c3690aaf628428ee81a268712681a6c36abcd610aaf8685b994499742ea6494a347b89962a15ae29cf735cc924a7296acf06933871a1cba428ab4cb14fa4d))
(br 176
(br 158
(k 7 12 0xded95352275531445d03579ae49535254c59384ab5cababb5550e27950b1aff9521683eb64e4cd578991340c6ba8659c9f7a554d5314e5c6d648b90793a276d24e4ed278b86a98e9bb5d430deb38989dd7e16a504baad378b842aad3731e4e9493b5965709)
(k 8 18 0x234852cc44d8b929f50d10d529091ecb7328d7226a3a167bb2485a942b31c42c81c4e6a333bd5664a453e8690b4928af9a914da35cbb1599292b3be124521aa53550a2d49aab4a514a6521257a1a6d073915ee859063dd0b439f4898ef848a5928a586a14722bd134254343484a86869b4a190959a1a851925a90a728bf324562fc79b3c55936c9229f49b651654ac67cce2614b45257658b955516466b46d21442e541af9542d14215aeb3a94438d75b87331dad18f656794a7d9285bc4cad17432a94952b26d9ab642bcd72962e2872748c649dea1a6f1b196578ef9dcae1215e9d8856bcac57c8e1a49caf35ca515e6d1ae57a142ae4e579ae46d4a7d92b1442886e352a32ce54343560e86d754d0db65848ae8d74371b950d792ef4fa32ac559436b56da41c83a16d720f2712583a362ecc785ced4b29))
(br 224
(br 158
(k 7 11 0x314d744c650b47795e42dae53575938a6e657589e548b95e31cd51669b2be4e45dae55cb1ef56989d6440d172be4e89db44c8c70fe494a5b53491a35c41f8a64c9cca32cc74dd293550aa52daa6aeaaa8dad550a214e526a5b09)
(br 108
(k 7 14 0x3e90aa518abaafa24f7d6b5950ba6d32a85ac9955a5593e86596e6919465a1471ad2ac9f54a565955d462df68b25064b2b653e822c9505ac9271a492ab22beca7d2cabea154a0c542884acaca3d113b2ce68b9d11746e7641d37a290589db45150a368a2915653e9659c8368fa42c4e0b55)
(k 8 16 0x27e7bc4c999767bc5c1f627051ae1ae64ef4fa38cc9116b3250fa42a761947d6ba8b0d14a3554528b7d5973a12d4eecf0715e84a772b4deda35565869770bb52cecb8afb4592ca48b84ca14b545f3a969951569b9c67d92959655458695543489a1a7d1aa72c271a67525436524d2123d852a8b652124d4c9672772b19693a8a9dcdca2c4c46e263266e2ca452d4a595e748b93b8493b4260b5506732c45caab21768a1fd4b251324990e21c359fc9a5a87f528d74ac34d2277372772b44dd559420b13b2a8b9d64484a0b551459d8f35789722d4565c94fa514ced9d371454ef3b2b0d25154b0d32884914d524e1bc7d89d942ed361bc7729d264a9a4659aa4d369132274542449caac26fa42c4dc4d0db2a9a6928aaca125d17d55612acb550ac5)))
(br 200
(br 62
(k 7 10 0xbf1cacf1c616914a519e859eec911b435ee85887718e442d5632ccf71a1a2ace34371a4d0cb35e5677a1a35e4b290c9959de14a67c1626294c6993655645b99e64d564ad90d753dde324d78988da0b994a64ac5)
(k 8 13 0x4ed132ca62b5c67a4e89db44593d3987739c936bc245b6126ca7a950559c725415b2595274ee521fc94a1a8b62893a26b31ac3b8de3fb5c6bb167aa506f499294351660484905b69174b54b294f452b652a35cc7226c525262a1aa51e76d1af094c97414b25536521746aa124d9ea344355e3550d4a49a08a2521a4db28899145d6c8579758a4f4c508a46aac8393f2bcf789b1c2d62683b550dac877a2686d94328bac506555cf6120f76acf493ca463b654a850454a44db283395e45175b249d13226af6289b0ce9f89b7bc4c3591362a1aafac85d10d9dabc62c9c434df13b6821d92c5087648cb2fe576518aaacf6126d))
(br 158
(k 6 10 0x12735d090cf9da2645c96c2dae196138b0b3658b36790945c7bc4daf371966786562b8c6291349d0a424ba368852976a1b45d1688bb5d0932b1c89a46b694ad5)
(k 8 14 0x350b4b5174a51ae529947b90642d0e7d0d6aa8fa869b4958d5aaa4a86a1411ece1a5ae46d179b884d9c649f4d79586d1f6da21489a126daa91b22caf10a36d543264e579f445d5663b5e4a3dc4d9ae6519e32a144da126d2167199e7d8689489a6a849130b389ce47ba2709ce91335c6b8d7cc9f64a132650dad519e858690924a7306b8fb2546aac2e91a598fae333ad51aa1f50b0dc69346a9de48e0e5942be8a6adb451d562620e5f6566d13241daa850fa1952665db43e8da46d0b558488d9ab2b2ca168ca3ee7489d560a0e69910e499322568b2696a5284b15e67266d74a9a499a5e918d739e56851174adae8486f22d4a650c919e122bc9b379b61a1dc93226939ae21c3da4d5e1fd4a6921a5589a2ea144ed369395e6d1ae38cab31f6a174a5a29f64ac5)))))))
(br 100
(br 86
(k 6 11 0x1a9b43d0ca17e8b1fcaf2065399e85b1cea22cda469240e65510e493a86389275194da469643a97d555595b4aa1554a1038994b99189134b702267132967289)
(k 8 15 0x25c8b3646395444c339ad164b8f72eca7439241fc338fe750ff3d249947ba166c8d92c9f45853d12831729610f78cac26c89486ac28c9d53d2481746e9d8d68b0ce2ea5c7a6916e174a64d455b145d2951618aaf369351543a8ba16b14a51e8af1165d95f59156a531453a5a7d1561298a31cea3d0ea629b44d94a9686d2966a556c85da4e81abc4d9ae578535291335c62abca5cc954579ae2a98a15581528f45595e3698a31d1b52b646218e25045aaca3899451d48391339a1ac5579b40875b8f6ab15c62a8a9aa4a96c355e22d4622d4a5515625d6e5390d44d46528f6728910957a06658579af811f43955f092c857b2cd212e4954e49d08e50f66a996491ee679764952e349371a45c28ca63115e529473910d579b512424a51b67a8d))
(br 68
(br 86
(k 7 12 0x5f94a57c9d0911757927528daad5754161254d3731e2659139639962fcb531c6397ea59391b0e652b1c2958e598988525ab54161343132468c718f3b52967117b3ced5e15ecf31c2d6b233a2f6719f438989b90e85ad485416126b23633cc79d84dce62b9c6cf27ac719e1cd8f430af6798e6b89873afcc722ecf84d5411357946739b84b62e22e4ebb28d5628e521564cc5cb2ca58ed7)
(br 90
(k 8 15 0x96a9b8ccf3dcc509a428ea16903215326a886d750315e354fb81188d52da992949255c6399f652ab3514a6055eabc36a21dc99b3ca99464d90e3155f810a3679aa7d2aa92acb5920648f0218a5dcaecb6d29673130e73bc96a99461255118e67ce62620d2b3cc49544899a66299663ce55e08a2d90e85aed2b4e54b3b26e85a86b38f33e87d1e695d9caea4a96d0c1d64ac5c08428c557c4c314bb33eca99c1e73272ca6a9550aa16a9bb5594d509a33c7749cd229ca31c9aa679c8452ca9d95ec516e46d0d4c90ebf236cb2667194ed5958cf29c9b10a6916c93a7246eab4d21d0b4189326c67956690d686a1d7626c972bc85a966b13657bdc4b4af39eda5361aa4cbc7391b49a4685a8c63a1ceb09)
(br 98
(k 8 13 0x24cab2dcb2a269d996a31466590e21239174455b92619d9eaf0518cea50cb55c24ea0d2b70c79ca4ea53e8b71f4259763ac24a52284d92eb70695b996ab368951f4ac925c091489a0a9ea944ad91263b9ce2dc93578933a8af2e95122f39528a313b126af518a635d6e4505b3b8eaa518843a8c499ec5d156750ce3a8b2828599ea72a56c9544b83d996751a55624c338f6659d43cd265d57833d5e939ae75175462bcef176828c72ae7ad925267637511279b857178a3858a319cb63124a2ae4e8ba0a89ce54a3d09b424ea798ef4bc639b26f6b8a326c519cc4dc9d0911951b5d6e35d0926d760eaab39ccf0de4996e6787d17d8c35d567399f3710dc0d355e85)
(k 8 14 0xaf6bb1cbf18e4156e7d174849ae7791635d8e8518ed5081aec849b4856aa546395d49c54c4b2345693ce5035788b2062f0fe871ae1ad0d378a65b2070b5d91749d4722e81ce457b2c16c7f28d5644d0b63a36bb2ce6b8fab76c87f206af139364fe578831664a4508a2da166396e532166396e8b2a86b28d2946ce30a76b82e8bc5b21d0b5d91740c55c4e72c71565d8c72ac5628c3acb167358576b833ce4d73eadc7a1bcef0bc559aa450ee5b42c2ed6317837aec37b5c8a0debb2d8d79b837aee16c72266987d35ec60deab2644dc5c8a9b8d785adc2fa7e3793757b2d0aa5))))
(br 76
(br 90
(k 8 11 0x20cad0c733c8a1e9a47b93685119c0ada4e52b8499435489a4ebf718a32bd0917e59c4d9e434b37b91326c5fa9463c2616752aa38e468589752c854d431cbf7199f3989875868e33dccf8cd443528cc4c67c9cd644d66186899ac61c34d22b44195a6b0ca42accc6aa30d849346396539d5753c91ced862ae732d2cab028527279a573b898596563391328cabcbcea9321b3b2aeb2873aaa161221cab8ca852473b39e4ec5)
(br 86
(k 6 8 0x1fc650d7639d484a3463875579648185957857965ca6c8945785f9d5b2728c46b86cb1cca1296199eaf0a79e8d794b1cb23d)
(br 106
(k 7 10 0xe33dc3eb0c9ab3c970971fc733a9511d4fad31ee67b1c0decf59852b4c93a8d863dd514a53d1d58e1de7bd953b276d325cc762a1415652b0cb3698839c649b0c2ccea2cb3d5e314b31de93b0d4628a5296420e527d27a6526e3e877849d58e3d)
(br 98
(k 8 13 0x6b9e67d194424a5da8ca750fa328943aaaa44d0b6b9e61f46212e442cc67226751263bb5d8e12a3baac39a76424eea72cda630c3e8cb1316c6b9dd460a71dd95b2c953d28e9c9e63adb46ba12348eb550b33a8ba32e45b23d2123a8ca3e8848f425e08db48e7622c3ba5c7fab9cee50d346cae236d3398ca63909212c8b649731d6e46d0b44c3fc6449d133998e7d24e2ddaf4506f398cb09518d71372730c92a1a9ec4cb28eb0930319559451ca3ac256685)
(br 82
(k 7 11 0x1fc44d0b6b9dc719ee3dd0b559f491a063dd3db18d79b83fb5e16a722642dca9c8a322c9ca06af1b27ba168569acc869c62068db64e3b1939394832d8af215661464297c6b9fe16c30d75444a34cd79483ee756d0fa32e443ed25b25bc6745e7ab70f75792ebf)
(k 8 15 0xcaad27d167beaeb451076b92a31cb34282be72ded958d3e9755972a5f57584e74cacf44250a3a91316e82e5484e34fb550c332837926b33a875414ba0eb656555539412b5a49f3acac14fb6d15e2266f24d66186750f4e5328b72e8c32aab74294324a9484a1ea4c6397e6f1872309361939638d75b9945b98635d8e850c76b8d757977024ad13186a317e4958ea72262e9134991391abc8da9aaaa267795592adcfa50c6b24c6f0de5b99495a267d20a5db6e4449d5e618a7b0cca30d0a35cc32bcba1bc2d1865d19461a16122bcc316e619945db6853b1cbf30c2e926af24aaaadcfb49))))))
(k 8 15 0x13d1055f557610945393d5588da16abb0a141dc7a4296750c7d286628944b8f6da2cb392ec9c8943d2173a45d0344cba894cab1a3d2167a67d0544c5dc1c5d8c73389b3f90b632362ec664d8953396cbeb3ac69146296f370de2ecff0bb0a94b2ab252943ce86b50eda2b2c6a167a0f485aa84a98ed71ac5fd0c3a90a4ad56c2ad073618a72cdce212a728cb34293d2eb9d0aa42ada26e6f1ef4f2bf3b8107d71aca216fa30c7512455ba8cacaccac1eda2db3949d032145190b2f22e49e0eafce8859ef044593d438973a8fa49d0a08ab18b643c1d0525692c2e5242d1340dc7910bb9d9862bcb33a8c34a925414fa42d254a214a3a6a73a1c89a12930d242adc45855438cb4a8d21bcea44c4915d1b42a955a59)))))))))),
    (br 101
(k 7 10 0x3945393d479274fb045f94e478fe24ea72dc7f40893a9dca0f2878ff274fa74608a529d3a394db102598ee4fcf4f239421535409ca4fa76425fa5c4b9334f97e29c729024fa5e1e25e3e21e9da7e4ea3)
(br 107
(k 7 12 0x8d17f4b4bc4694a7915a24a755086d2049f36e5e52cd645cdb4acf24d642c112b49e92a2a8627c96a3e87aae6ba595f27ca59ae7a1843ea9c468a5495327514edb2deaea2aa59ae5e10d3a8faa54d6425156f49c972963128ab792ea5a4f6527c733cb1c1f46b48479638ad4b449935494eaa16d8a12b4ab40849c84db126bf4588b0ff3323f2725d3e9d)
(br 109
(k 8 15 0x24c3bcac52e5e9b21e938429023eaed2728e0e9f096cbc9fd6d8e2af4f8785cd2352b1c8da743d6be91a8c3eaee0e8f11e4da7e4354326d2b11e59a564dd3e2e939434bc4fc7aada5e4fbd4a19ea66db49faaf59137271b35cd8327ada49e821828f26eaf4f8389ea9eb34ac9b87a5c4c95a5092b9f9494b463a365de8c6b27b218b89923d1b25cbb123afa9e97a7ea38392d2864ea711620e4ba4c4ba9693cb53abf)
(k 8 14 0x50d1f23435936852be8f27eb1a4e50e776715f9d91529e7ea1d643067e9da8623d43519e427e761e56346d51a19615467ecd22a54559525414fd4a49e6b2115da8927a48b3e1cb3d7c959369714aab9f92d2ae863d56d0fab694b3b49e832f165c38de4bc9f4b95649490a96be2965a918a5a0cf44d845a0e3e9588fc3d1e12b97a3e471cd0d2dc8fc3d2e1772f1471f23f2743d4e1dd7ef304fe7b5b1324788e5255fb2a471f0a14991f0725e9fd0d8e56c47d3c3bc1d6e4bd432424be2f07107b2c7c2cc588f28f2af1f8bd3d2e146328a33b8c1484a19ec7c8b8cd28e3f4f50c3593a484a349c1d3e25c90a2c4ea7d7eeb)))),
    (br 92
(br 99
(k 6 10 0x28b172644ad0250ac2566a3251714093db0892d654b4bea290b3c2fc53d0e7a2128b45ca716699526564ee6ef724a4954645ca74d9514ed2707)
(k 8 13 0x43c9722d1f16645cec90a144345511e4da04973b92142aec4d8b1485169d07f24d9a4845b99a9303da9dca3b9669b4b89b4e88d0e59ee1c72a4a7f514a2a7a5f9c43367a9097e7b17e855d87b286328da58a9c4f5ca9ac849993292a7ca79329aa4b0d28a4f4da3290ab351b9c9dad2a49435a54972915b294a8393b284599428539c73a92bf14fa1897d3e765acb3966a1dc4e5a2a92bb95808a81c09434512b458a15852159a145b976e5242a59e8a8c54a8ac36521aa53966ef712e5d8a8adc5391ebb728b14844b8daa1868ab21455a5c24d6ea311e28451c7d4ebb40823cda42aec46e4a4ca8c49d4e4c9454ee4a97599371571f1264292e66946b333c4b94e47aed16f3))
(br 82
(br 157
(k 7 11 0x14e4fb2c2ad5257445a5c86916a727d76f726692951485c532901266b1544a7c86ae485332434fb68cd2754e0f7334ee65c34e50e597a969ed2521a0b3c5393d4dd435268214f5f14e997b849a84aea9254d060ec7)
(br 102
(k 6 11 0x4d906d9152908833395a4c9dc47e42851422159f0716641a664850a49942db12642935a8a8258883d750d4d542f70772159e5f92ef3)
(k 8 15 0x12d1dc54a14cb0d9214cb9ba0e2ce7a2160212ead956cb1dc8538d843ceae1de3e2ad9647d0b2125a65a3e6cac4574a4d94c5838d932e6e1dc59a14cb9ed0436d4e4f9b232d2e63a844f51f3b9b22a280a43575050a585414865a29d9d0a35989eb3cbf0e29754d6c4b946ab6597d09754d952530a25d5207142aa4abd76c25764249d2fa09433d17e63a2f2b6d8a90a1be8b0e155d2a6cb2b0b992ea9576c258454d968225d433d7bc244e98e2ecc71e628d9659c286da7430aecc7a48c717e63c6c45c776793e639ac36ca34f5963b92697548cf126db146cb9a853b3ccb2ba54c9432f033d13a277032b30a4cd529ac056231ccb2ba197819a8c0d767af75094f176799963dd2f2fdb663cac2ca9325a88a918e32eba729532b4968345)))
(br 77
(br 157
(k 7 14 0x2dca712b72a423b94f43c8f4593e22ce525c58aa4a35990f27d7643c9f2c651cfd4ee726e50e7a4f6421469d4fc51b947716e5d94e8b868cd26e93a8ca4aed661623d9578b322506c280b14738ee53a65330faa2d25075490f22cbb4fb3c868c1548267353eab2a2aa562162a921e9f9e85db3d27908a93949994f0d51b2c4359e4f54343451b9d3233e9213f25504a1a9e0ec7)
(k 8 14 0x12b4dcd92ae7724ca112b739b631cdb3a850dc481429711b6810ca9ba56a98ad945898236cf3b18cf39c87a66dba7c94545ce499b20a741b9cf336ec620d0733c4ca66f30eedba7cd46395739db645cc73cca18fad4942e795a0220450dc4a99ed144fd8aa48a2a3ca128a97b169e4b454b9ccbad826b87a7ab6e70ee50b6c9994ecb86853b2ca29328f1ceb328460482aca8ac59e87d3346d9d4668db3e9946d94e4ccd4c08bfb699b150b329db658b94406b655b166e23ca10991f4a76393e6dd9450cd4c583c9c4953726e808839e9deae6c93d4de5a515251664dd538b26e929042867a92a0c504a19ea6e92a65ce296a094ba2d6ca2d0c5497e53d3c6088513a39d2742d9442975525f94f3d1ce499432514249cadb628b4f56d4311e2ecad45cbfa194262cf52b1cf2517e51cdd9709))
(br 102
(br 162
(k 7 13 0x304bc912b110aa1162286a2590d924c832b48a928ab2b4ca2850a810ada9eb32fe7a2ccc78f9a9112651428595a4b5d0a9db4abe465639d574eca19293b2867b710b18f93d7389fcade616693285b6a916250aa28faf335)
(k 8 15 0x9dc1d430a15e69e5f5799bd042673ab6b22bc84861a934ed122f2a0aecc750da4c8991be9375ac59d3edb5102d9b23ba2c739e66da4d5224c799b68b568b327d534ad1a1b69f29d123dcf308b235e6b30f344c345691a44b1cdb3a8799ee3cea6b31164ca82c717673941639e72b1075095a59b6d0a204c114ea141ca0b02a8cdca7cae2b651b62c2813047987724db6b1ac8abb6cf3b1845cac8bb3c59bcc2b4a13b90a4988329dcedba78f333c50a82c79dc949eac22cd074dc9ba86e7306538f3abc7c36f16bb8e6932c2d9ac925434bf2a31f17e8fd0c5d93d7389f6dcaec62a2bb10699a2c3d94ea316624d76f717e5d851add66f32e2ad8ee6c95b8fb3c3b9731552550926dba79331ce638b14855167a9c599765859f4f322b8c967735))
(k 7 14 0x1524eb1453d94538db65d3c5191e4b98f5b50c6d8b332851976b330232d422ce438542859b2cdb31ca13068a1569d0abb0965a0aa5ca32d8b3d22e9f8cb7298b3708342945638835d8b729c51a4297658b31dc9727cc76dcac14753599962cd9e638cf31db725060976db31eca53e8a0ca42afc2fea2cf32e3e394c59b842d94aed145fb2c42942db958792fc5498250b6e4a7d))))),
    (br 88
(br 87
(br 109
(k 7 12 0x4348cc8d0f46c8da1e459327d10f46eae2871ba0a541dc7d529464f84f9f53a22e6b24a7d50d1245c86a2f5722f41232a1c552acb12a659c62767732e1e4cccb8bcdc275254d491a4e95868954044aa7e321ee9f8a83e9ecb590d1333126a7daea4b572669293b9bc561e50c49e86e543e2e9b26693893bce46243434362e3ce36a7)
(br 144
(k 7 16 0x1352cd9c4a94a9a8a339895559ac4ac34c513f530a39189561d0c3d68e25587332025dc6c998a1aeca391a36e716a4aa6a06b50eaf014364612b234349a9014ac1e4e2a7078fa36e314e65a02406b69e829e4e97c0515a18b51068b25aa78fbcc4ce1a2eca322ecb46e86f7)
(br 139
(k 6 13 0x2b2a7cb4a7935669394d6b3570559ad764193f45107531565d89561d0c30d0625e669f50d50d762eccb4fccc5dc6c26c835da8629e668db9c49d4565a6f0f08332e86f7)
(br 154
(k 7 14 0x91c348ab9c29e462aee3a98cb4de7699c3c4ac6c51d0f2ee76938a5ac90d29ea9c7d430bb4050fab9a68ad9c9994f4ceae6994e8ad6493cf52a29e92a67571eca7266a1c555212591a76a1a67571ed154fc1ca1a6691a36f7)
(k 8 17 0xfe5d1b448d4e15791a1ef338d1628c97999e45654715323459c44be66a0a243784f99cab94ea09f543918a75068e4cc4fb4c7b9e67b1a6659c7575044a1c41bcba22a258b2506598b5951cb79d8cba98b743cf3998f3a18a1bcd0f91c547b8791c479a247d4589dc8d3eb51962d49d9d9254cd415482264a404fb3b4f85d93f0724699bcd0f196f745a941befa2632fa3854b8cf3ac93b263335b8c329c8b2824ee66a95293b49d312639124ecad652f629273dd2f0d35929a7d4c56a1c46d0de91914999748d8aa5493a3e4c53b8784aa3f3b56c8a92a9b27698ab2cb79850ccb7990d71c8c79c9c869e71f11f4dccbaba2b0f4f94747d1b39c71a4646ccb53a2b0f23646d254553643d965b48d997578fbcd533f25e3cce3918abb8e4e7b8add5c9b106a74de1e38c3b9129ec3e3ee5)))))
(br 92
(br 78
(k 7 13 0x43c87dc42de4a8a9b48a93f3f20e8da2aef0d3454b23694516e91c94a5b8c5c85a3e9694f30cadcce764ec4e676d310baca7698d5c7b9283b8d33b8ac3485a3613383a2e87aed1b1768795a2ccbb4fc2eae4cc87c2d1b3d9173bda642d3b8acd44b53b3d54a2169ed5c8da167b34e6a166f54ee2b21)
(br 93
(k 7 14 0x712669b27c4ed4aa292783a3e2e2aed16360ee815762aef1715747ba2d0f5286d11666a1e81246878cd43d0236dc55da28b09634bee35728e7b928773d62b172768f9634c53b276d32ba4e6e253ea298d5c7b9288d1dc46cee2b0d1de4ed1b50d33838ad8794f4cc468faa8ac68d9c48f2b61626c9719c8bab5a62b49727cf53d841eae774ee2b352768f91f4ecc245dea42cd31ee6a4ee2b21)
(k 8 13 0xf330c9b27e77a2e9a885cd515368ef49545454fa46a2c1169f858b3456468d9fc2ce1e515ee45c86d4490cfc9fc3c59bdd1b3986f1f49accd173c885a7d474e48a93e4cbcd160991ed3e56a1f0b3fb3419d4a435364391545d0d469355145156353e2e86c94b8aba92a6aa2b66ae29cab1568915a55a349aa663e21eb314e29d6341a1e9cc3452c8676314272b745a965ad3216495e68d8f342db245d474e486a42f3698d3455ee97)))
(br 122
(br 138
(k 8 13 0x991618bad459a34348736c9467d14759499a8f59c08b34fea2246ef143b595f54e8299b6c6dac6569514fcfcacc5f32591668b899234a7a746248d17099599256da2e8f20e59a7e8b9cc27723b291a9d2cdc449d231164d94f3314ea1b6c49d46b3798db45e8e1e48f1666da2e9d02d1e5b659a8d5a50d37246ef2cca1a6e59cfd174fa045a8a0a8a5075adb5d8db45d2e4c49d0b5a0a66bb25c4cd764e92eef28e4fcfefa11699a7e8bad4b5a66779664dd458baec77a2e972e848cb78baec9746a542ecb3a7e6e3dd071615dd9cb3a784ba548d11a9d11bd914f5b6b222edb3ced2a89c479b1a56d868721)
(br 139
(k 8 14 0x16950459905071ee938ada5ac622cb7496a625453cd481619668312e598b3b588330cb39a8b35b8832ccde990e7a5b2c56eae9f856a3c3949d47a0e96254812ac9d23ca58bbad9ccbca0ec62744aaed66db282538db9f8b37b96732cab2ce4e2c64e84dd5d63458b1d9d1f0d68f4a9634fc1c58d164a9ce7ba0c4e97e9b8a3d3d1e59b6d77230973dc6daee9632e4e58c66cfd27cc86d96665bdcb1aec2049d6dc9cf63dd4549cc999b3fb68ef32d0b0cb7b9de52e168306f85a469909527cad91c1ca599a4bac62ec97a7a4edbab86dd953d1b7274844f54d6dd2e834317627d472ec5dd6d61838c08adb0dcd191774b2db41a18bb2b452a7e6f33)
(br 131
(k 7 13 0x204b50e69d14f0b2d5d45b8d064692aec4b6c65da8c28d5a12b675dc9c27699aee4eef28e12350e9e9298699d5ca1986999ed765195751d3b350a7a7aae28e8228367141bcb6eb6a994128cab16a2ee82db11651b0e862d4cd28cb39514dd2d506862548947aee6721)
(br 140
(k 6 9 0x267995c449d464b92330d3a8113a954fc9393e569763cd012eea64067eb314e544b224e2b66659ccae249cb525d023cca08f6bb25d2adb)
(br 143
(k 6 11 0x49c4c9ec93a9c546f625ee3571574193335157729675315729d0629d333f0812de8aa6855d06bb25ca39a8b3a9a7e5b4a77385b71641c85e701)
(k 8 18 0xe35853725f4326f9926e7b29693a66a714e208a326ef729b274c927af8b329e676713355cbcac341a794f146a72ce7a9bdec53c47a866941943af8a1a7b4b4cdc49b9373d94e4f58b24f5727a7b29c1bc994e946ad0e64b89d93a7c4b9470117e5984ad3d3747aeece4cc2ee6f85137a094eabb945a9274592e4dd5b6553a9513d4de825669e99a06f6103430a322cb51ed5729d454f69625e874f12e51cbee2db137478f7a1893a0d5f146994cd6653c5da97371cb276dd4c4f8ad40445a664ca7c66aceda28b311b62cedaa28b3a6d3cb6cde823346d93e97ab847b94b327d4f3f1068093ecc93d07d4187d6d8b34cd3c4fa965d92f2527ec329ea1cceae26f2553ca7a6e994ccf63349711e6d966a353cd45a99a5d8a7518b6ad54f29e4e979ef21))))))
(br 97
(br 154
(k 7 14 0x65c3d4b2873319b1b236339329711b8f89ca034558e8658e7a36663991c616b0150c8bc953d8585992b3147d254f61e2d49d484a2c5e0e45ddf5711f4ed2d5694628b173bc954cb4c8f93b6591b7184a8fd2d32c5d9de0e779ec1cd9a1cc796990b43d2e4850d3bd46a7107a7a8639d0f3be6315)
(br 82
(k 7 13 0x13d46d0f08357eae53c7c43e7eb314651d274e8c08c29c9a44eb2c779d96d34ca78f8811a65b0d26620d012ee9a366821076952d2dac8cb87896aeca299b3346e0f1713b80a864ee7a0ee833163e27693a0d33798a355d1f4b60f210779da3eef)
(br 163
(k 7 12 0x4f52550d1f0b58fc3c8aa0eaba768fbbc2da5dd8d311773bb38d947d2d97999364364da1356b7d1ca8aa3432d6b4dac86d1f48166c348aa0e41d15c084b976952d51534834c351541eb24559b21236516664b57677a1f17)
(br 145
(k 6 10 0x1074044092b0f12abb28649f3269a8243d1fabb9443eaea090f6c99a43d3ab319a2b5394e96a5d89286d20495a2aee0e4f61f1713a5189d28d96aba5a38e77211164e9469da3eef)
(k 8 15 0x43d1f2cc8399696a3f0d1968fc84ef0b39f9ca52d2d9095747dde4cd2741d0f21e839073bd5ccb21ad913a4b8efc2a8a62a4b1fbe90d2ae8fbbeca435213bd85242c52d487b9545a6d6414eabc7e168390d878cd10f4a91b0d11f2fcd24ef022cf1fa2b949da3eef23e9391f9d99b21be921454ef27f0b166909df1f243071ca59c3eb26f098c7dca5b47d4c493d9ccd4be1a47cf338c5dc1e4247dde274cd2da349519899b0d143c094347cd247e8ae5266aba768fbbc20d6a1552a8ac86fa21ea1e04d913b172cc56976ef21ee52d2a5a5b210951b61a55d3b47dde275152d6424350f72df4274568d62a5a90f72d943662a928d94a8d972a348ba0e5163e659b296d36b281)))))
(br 82
(br 157
(k 8 15 0x7bc351b2367d20e4bd0620f0eaead47b8978dc94ada4a8c8ef83a63332629ba7a48c6f25a9a9f69e4dd314f48dd3c989b25d9f6ba27a8cb2d431973738c9a9b7075a91b41d0b928ef3dd1b24b0b464a3a6a77c1e6757242779ee36e0e8d93f3bc7b9218d8c536e7e8b11b6d9de9f9f69e22c45c2ca78fb1bae90742cf707783a36db1968fcfc4f617215a84ba8ef33dd0b236ef1c6275df19216ca98b311df0799db47188da6ce321e833491946db253d252d63ed30cb50c72b8e363153328a62e244198a99df4484b34198a99ade16202cb50d377b8ad43519778b1dc5531770d3be0f410b621e839e5b20690f6ba30a969c9e42d9cda646c85a2c9aa42736690f23687e945b485370e53bc2d2e22c7727c8ca0e8db6d3f13f3523ee54856aa7)
(br 152
(k 7 14 0x4bd3348c779ef191ee718bdabb4f6dc6c9baba538db48ce35a8e392c3c43d167ba365a9415191b4e91b2cea63dcb5266bb28cbcb2a92a761a237575048da1f9d2d4a321e9d9f8b5494496375729e6acb13f4d6164d53f15d5f4ce364cc9ea4b3f4d61ed90e33beae574b5b69252d5a63bd4f1f)
(br 162
(k 7 13 0x4650721e538de8bcf4b89532526692ada5754f45d25aba8245d355d96d0816da7f415193522e9edc5394eb2c27a92c5f224f7525044ad4632d92ae27e9aa2da61f5b15c6ba4fe4a42c85b4e2e0e6d33349753c7c9a8bb5c4ad8b9178fa8629c69967179e9172b632179abd3ca7506032d)
(k 8 16 0x15d2d4a745c8ca6f331c654ce385907999e7591373990246c537191f6316385a3642e6679d3c3bea69fa2e9ab641e7875453fab92545da653892a2f5722ed329ec6435215744f6429fad4a745eda24251d8d3f46c839c679d5cd329e9f1f13d45a2e9996a519334e883a175b46495b6887a0e9aa2d6346cb1a36bb23256ec68dad434ab68ca76ae53895a08db08f2ce7a55ca786a3283146c50b545edaab90d5393d41e826922e2796d22f5729eb629e32282a94ab2e5a4cc99db4586675720f4112ea76c95d29e5aabb6d236aea9e3949f5ad5c79a9e3f27))))
(br 102
(br 143
(k 7 13 0x1510ab25eae4353253dac3c912539324fcfb5d2a642d1b9fa434f45caea72a8837a2444a029ea064224640a7c53a0298aa420d03219f8bb8bad45750d698ef1579154531ab91b53c94778812a4a7b15259f8d348e2f450b5cc887c2d4346d23ab91743c469323cce547698ad43d3b50c519572346d4f35)
(br 157
(k 8 16 0x11b42d0f29e99ada53a82e721e464b280a72771a643d1b6d8dba99de29e7e690b3114f24c98a36951655653e8776d94fa9898d3e7e90c54b19ee6991b7787d4551946c9ca2a83a328d9a483a36776d8d346ea6157234551928e56c6e7f25087d65615072a1a47926489be853cdc5b21e776d8a79f88122642b52b6b3a86d2ac69f9de46567452168da1e29e3391e56d5d1513ea77389f2b53956c56a72ab514ee21f614c5b335)
(k 8 15 0x11b45c4f61683a2f5921e80a0e9ea6f6323658e1642d1b79d3c87cc441d0f8691b9fa428bad451e1a9fa2e42d3321ee3ac856c2d1ba790f98c944de1699a3653de71526e9e9374f6b236d33a7a6335098b6d471bebab887d408a95c48162971204a992a2a9ad1445516a8a3621ea3a72a928a8ca2a87a7e7e24b5b25e87d4c97a6ef350c495024deb30b09f51d639fa4e87977238685697759177238b8a3a2444902c511b159083e912418ce4795b5729e99c542b616998a391a36a79ab9c99a462b63610b45cce1a266b3a98ab2ce2e4c53750c8dd3e7e1526d06f5484f937234ce1aae9f4c8a629927e51e9eaca064a2a48115240c5440c968a43c9b8bb2b6870b21aa1a4b3346e6ad9)))
(br 67
(k 8 17 0x1f5430f26cacc6cab23e8d30d10f46d164548acd4fa42d57454d3928d353e2c549a64351651a642549d86a862549f3bcfa8326a77c1c459a632d464bb145b8a7918d9ab93548dce3953516715217259d9961473b32d8a2549f394ef4187f0f73e90f4aaa4d328d33310fa5a85d9467d53c28d163ed045493a51a64b5918adc2ce346cde22b4f2fa91d04b54087d53cb59a8812dd1b42ce32ec9bab648e825ab9c26ca79bab6779c65b9d859e7a9bb9485cfc859c70d0b673cd65a264b51ce314b52ddb416e6a5b9ec79921348f32dd5c79a36a78f84a9672de2a3bd45256ba7d16651a629927e4aa8a72d0451a9db228e4fcd44ac84b316a53c359727)
(br 152
(k 8 12 0x4cd2f0b356db62a5c70f14fb596e9ac6c5d93a3953554c8c9a96e504a79194511b150de91a55259987d116954c8f343d0b41b64a085d2b4a3538a79288db9497628bb1caa34184aa8a8aaa4a34cb9c458f2495ee51854c553a27c29e1e80aa67e1f48d274c51524ea544ec961a22ca74945193adb20e6acb232434db2ce1e8da1620c994cc4fcfc4ca66b313387b6e2a43d1b21e80aa4a3628bb45459c2d1b92853c3d1b728d31f525216a720c87b6c6995251a666b3b)
(br 157
(k 8 16 0x41c6b24a6da66b322a8f316839b7431a651b1453a824352a29d339a899c364a4d4b336e2a54c44b958a196712549d1766992477a6ad918a99a4a53a24ab81286153411a75d869437289d2b4e592a2a394d36286b23c22d2a4ec3469b1752434a18e586a5483a1b2545469b1702690b348c6f2644cdac9ba9e9ed75330bb85a0e8cc96ae4351943da61cf1941c599b7258a89aa4a8a92b0d0a385a0ec524f4353d643ccbb27d598692136e8659b0a264388826d2549d4dd074662a46cd328d8b6d216466ce3bcdb4798a4f52559925a1d1445a367b9358088b3dd3e4de1e13ea91e5b22cd0d36d355190f20d3a1192a62a92c348dbbc54ac68acd5767d)
(k 7 15 0x8db1545236514954d4e546d5262c835d92e4ed5c9bc549ba3671afa4094531646394c5a3d049fa36a290f8aa6a4a89aa2ca0bdd1b5d886a5499cd53a11654c553551b2c8da7e46dca4fce5a28b34352a29e6ad910f6d96636caa20c991124c9b4ad729450fe8dace7187d45a1ea6aa49728d8a404e7364cb2dac0a8a45176739965d20f4d4a95729e6b2d))))))))))
(br 76
(br 128
(br 98
(k 7 13 0x93549470f1531712f0b3cc5a9164b9471b1e68d8a343c9c989166992e51b0c6d931a5a5e1175910a45d2dca52d2f23731639a64c42dcecb2a9b2d51a6c9f8bf26eb698a6e4fcdba7853994772fc28cb3ada6e9b8782ea14919a6938b8a5a5f5b0a76dd3e3634ca345cc783c248da165191b0d22dc2ca33c90f45c49a5a3497ea5a5f1b48c26c8b348b70b10bb5881a7bcd52a5)
(br 90
(k 8 13 0x51a5ec30eed725eaf0a5d96168f89f9f9271bc21e7e8148d1927f1f598b330d238bbd4578c0cd432d95866b859abcd716872cfcb345deb5927a56d4f47eca1c4b695bb2d4d6626eb347cada1767638b330cd348d1b8b851c7cacacc59a1cd72be7e86c2438cf323657b28e346cf3a9859bce5e4f52f2fca322e79618b345c1e4874593b87a364b9dc5f88b449065b1274253b5990644a16162db0b0b23898e8b9522507154cf682a513d5742bd0a5b5599eabb3f525665b53d5f447a958e42e1a24d1f2be6b31)
(br 82
(k 8 15 0x55c25f321929693c25391172c8a7728c79a849a5ca324e6babc7292b810c8a345d0f47e7212e590fa8fb9481848f430c69a4a3e498b32dc439eec745941518c74b984618c32786188b30ca734d2461cb461c7ca5a4d8e1954622ec331d2e13d22d94799a48d9c679cbc28d3d9ab0d5e790919e68f3492f3ba3e1363bd24934b51f638a59ee9e91b11cab979dc45e1e6d9e65b28297a4d661dd2d47d7e15c9e9a445d674123679cbd5ea91067190d5192e548a95f885aace307281093c2ce6719278db94a359943236b347c51907919c68dc9c8da3f31638db46c8fa24a711b97acd5e85)
(k 8 13 0xf328c25636b70e5a2a6a4aacc5b9662144aadcc72fd0f270b372846acc653968a14e3eadc6da7a3b8db71881438fab342c244d64e4d6624f52f39535126951378488148e4e98a156625498a15355fa6c2ce1e8b90749dc63dc98cf498b6e464bc97d146d8e397a14505b65165e958d91b3dd674bde6af1368488ba558609f9aa2ec326d093c8fe56443c9d0908793a1221c8b451ce348e747e4e47d4598a54aca4e98cd58e0b393a629b4255250d1f1668fa86e51b650dca1ad434c51f32d141ad1f3483ce56b21ac8dd0cb347e8a516629507939a7293bd4879598fa2f355788dabd2ead))))
(br 152
(br 92
(k 7 13 0x35cf310f5a9a657cfc34caf43a5e455ef4919a7bace9f852a6e9248c2d613634192514b454555a20549a3b1c539518a89d5992342d8e9f0d752a2aef09d2bde69193b39e170d24646e9221ecd4f67648d1b4991b8f8874f55f35)
(br 132
(k 7 13 0x73accc71ee739de36cc741d1c5b4a7718aba8aa95754b598c32ce1a14ea5314b5638932bd3b6dc3c93a1e85945314b58d945166b531666d705ac9545b8aba38cdb48d521a74721b2312557a767ab6c3bd522ca1a5d2885493b253d4b895286ad448e3e9db14e231c59ad5029f0a915e54cfd662de54c95452958ead)
(br 108
(k 7 12 0x3ccad27ea6b31524fcfc9293ec71e6166f725d276b8c72a4955684f1ecd32553f351529a93d52d66255252a6a4a7ea5187356b8a54953556c6c9f8b34fcd2b1d4a0ba9facc9f31e4a12559c2c4a87359b0c9292a9f9ac3c25eb379906234954d55a39cf33bd3e296b387c5427e1642d8627e470d)
(br 140
(k 6 12 0xe73bc77a0c5798a2a697a949b14aaf5493af32669d826dc6a92ce7e25eaf4edb652c5ac6d8f0f0af12657e94f5528a9a298a46d6ad71ea4a9455493a39d1f628e343d6a9f0f34fd66638af3d5b6ad)
(k 8 14 0x8f9b6519264f4bf3364e1a48fa770b10a49a772f528db25e718ee4d67ab3578af12a52a4a2f2ae9d9264bd5e1ce9dc2d1b4cc5f7118e22d1b62923578f5370f12a3591b4794647d7e5b85bd3ccd938869a43490a9da3f0b1672f5290b46d7121643d0bc6acc55d0a73afd3621c7347c458f67192f3ba9eb325e6da9c9a92f4ce2a455254d61a8da6d5ef32664bd3387a3e3ccab26c598b326e92770b33bced1f39c9e897a79354dabe3629c7739ca094f3b0ab29e6b1f85b5c6b9362be2a2bc79a6691a6e1e35c79a1a8593787a6ca243cb523ec740826e2aaf38a7c51c652568a26e4a1c67b2349f9a8cd26a9b8589336c6515e4d88da2a54b515e4dc9457937358d89aabc1e4f746c5a9aa6e2aad)))))
(br 168
(br 108
(k 6 10 0x4343e94aa2d243691f43dca3961a60483a96939150492a0e8692f30cc72cf52434e51ca11c88d7296c3336928108dacdae24ab38489aa1a92accab618ad35cf326b8120f6f1e683d753925d5e71)
(br 132
(k 7 14 0xc718e6dd6c85aae5394b4bdca14f3f54d664bccd638d346ddf1f0a37298e83872ccd1b77d3c72985394aef64b24bc9f2cd723951210e7ba3cdb3bce5172b3308af1de6db5a72d5c651de6d9ec4995ed3388ef13f639b6599de72d5c6532ab29eca740c949193f599de294b53158e28d4b4bdcb3710f719b643e665bc4fb36470d)
(k 8 14 0x1b76554d4112da5ade4bcbc699469b1b65751525e9eaf0fa1c54a12f2f52e7639cefa7b0c54d655054a455411c55e59d874505987152ad4ee25ca37389d498735749757b5c1c78f21c8333aad18a9f35ca228a8331e9bab4d730b34114da5a8b5979ee46d0b66861a16c722b354f827abcc74e4b52756646d1577885b361a294854d51510b478a2cbe3e4e686c70a7ad65e7bacc7b99b0d308d316b591a663d2c10eb35a90b1748da1d8f2f18e4b9a6f707b92a8a31d0d5a98a24e2a42b3502166d315a2e873c951536b1c86a768f90d73ad45fa7431e5e7babce2b9)))
(br 160
(br 108
(k 6 9 0x20f9d1e672903254f440db4839024953d7291742d074a8610c4929b4928859eb9483a548387a72a0423912161f50b7286ba7b1b322cca6f0b41eca14b1b41d0b9294b3362b49)
(br 132
(k 7 11 0xdb4bc102b56d893b6d2f28d8f67165c8917ceada45cc7838b2a5ab6b15df4f2a69d9c638cc319b5b5b666336470d0cd2fca3b39ee97cdc395655b4b6f64b2448a929a1b685b2b94821866b8b34e94a5696436d6a52a25020af2fdb6a394b6723c7294ab328e9d8e549b14e33d)
(br 84
(k 8 16 0x27a4a83ba95813291ad72da52c9d4512a254da46b346b8950b55e216d75296492965b68b2b5c85b954b4924e46cf36bada2359a13d5992ae55289f394d73ce8b190cd868af15a3e91abbb346694b3b5164a35ce52b67a4f52524b1724b0b15b074372221ae50d73e94a1f59b2519b15a49272bc5964ea2b9428e3659b5c2cd5e515aef38c904969ce1a56d0b38cd15ae5b5452fcc74d8d716a5bbcc49636ad66939166e55298439dae568e7394f31caadc88ad3ccd7a49270fad7296328109b1373b9385aa733b528b339c629673b24dae48cf321c8bb6ca7a4e9dbdc3eadaa294b2f4f55e71)
(k 7 11 0x1caa5274669154e9442d5ea812babe8c4669ea738b5275062caaea8aa57282551e59bbd0719ae756893986b5275e625ca31669d22e3b8d2b5335ae6122e638c74188db6ca1b1cb3568db1c4814f8ef16ab37991b3bd1716ab36b94b46d455747bc9c3129645db6274b57b985cb81))))
(br 64
(br 192
(k 8 13 0x8a9a65aa1c4d5175a89f2168763cf446d8e8b91b77b3485a3631cd359a2e77bdc30c8b1fda62e52730c3ba958e4b94631d170b46d92747d668bbd49e8ae61a956a34c59a8cf74ec646398a214e70e562a6e4e15d0b528f3166799dc9310ee76b873ab47995a410c58dd259aa90c72ce6e3bd695764a3349d2b45ab0eada967a25aa6eb45b98e5d11787a6e5369696cf752395251cba92087bc5cef1675a94ac75c8ad18e6da2eb5448f54944116bad1255a9741646bb38ab8f91e295673d38c244299a4a87ac68c727ab2b0dca31c9eb0c3ce7ab3d48d727cf343c43e16b731c1f4e6bda9e4fb0e9235cf343ce513d515ca110b78b98e1e925c6d272230c4aacce2d9)
(k 8 12 0x1f4738c5208c5a4b343b9ce5147d8fb5c428ae47e5ea518e1756a1ecd36686b21cf710e7beb48b9decd2a63ce5e2b8f385974c22372f10a45cdad310e2ead469bdc859a6cdb4ae41e5692a54a53ca798572184529e43cd3d862e47d23ea56b9657ac646b99a3e94a7a87a94ab331c668fa43d4ac3a487d3d4e2d923e86a4a2b7524fc4fd3d4b21b2d57483a3fc12c97d2944116bad11f5a974e24bd4b3dc92b357309))
(k 8 15 0x8f9079da948fa0e46d1f41e9e59c8fcbc8dcf68aaf11b43e4a8389ac2e3ed71869aa2aa28d730cd248cc32bdea41cbf26cf53eb645a95e5955d7794b18b590c34bd8b3914b2fe4652d94b3a9e34f0a7ad144bd8a52d74516ceaca5f6d8f9592cea32fc85cbcf70babe93b4e6ca52b6e4a25ec728e2d676db838e328e9db6d23097b2cce1b0921e25caf27c7b8d68b8b9252971f1a73f45d6625c9d7786d2969e8612c8da8711b2e8612d46d43cbc52a4af76388713abf3033d9a8f786ae43e8ad4d8b54954a5c84ba973b6189b294c324a5a94ab9a783e97325172b50af3293fb691baba95ae4556d11736e968ad95eb19))))))
(br 70
(br 84
(br 144
(k 7 10 0x6f9991653ae44ccf653abc4f67653c9dccf0aca8b8a0395ab8bba0a9445a66a08879399566853e1479e555e951168ba6653c66c5d33ab88bae479b34af3d8f321cacabccd53cd453d494ed725259a1c6b93355f15)
(br 160
(k 8 16 0x36491cec8091653a1492a2a24d2a394a4c94951ca45e4a41c08e52551549472a4a8117e6f24b473e89529315217259888bd2cbf24b2fa2b5c4e64a45a2e1773b30a623950245d07809494eca317e53d274c53b7bb2c85a0e85208a69048586590b01938ef3de776523280d144a276bb22ed740498a4e9db949ca03454a86f45c80d949dc967aa510b6ba024f8859498aadc8a9263bacde6cd11728b074a8f36690797a7a11241cfa28a0298b2cb37babc448e342dca29eadc0491c353db2838e034f4c68b09)
(br 128
(k 7 13 0x59a1b0945c6594f3e86b99a57dac5fd3d1649caf8ba126519a53cfa2045799a6545866c2c24d4a57c6d238b82be7e9ca7b651c74584e642bd3b4c44395e66c9c42e8a98a7641e4f6b458bb1f441cee5fa2e9e334af8b93f4350b0af42a8ab384d5c38c7d21d6521545848f3579ec28a98cf56666927438858493d4bd5ea7)
(br 152
(br 64
(k 6 11 0x9ecd52510f9aa8a2ccbb8ab5c85a1e5262acd1764ce1e8ca947b94aa2c24ca949334d78a8cb62d3321638e1f4992e3455976e524a495336ba12ad)
(br 48
(k 6 10 0x651c6799ee4961f5722aa3a1ecd15d1774f496ae8a94e87133ab88b4cca4e34598a835acd4ed72baa69575293b24e4a39e8b0914e51612ad)
(br 40
(k 7 12 0x159254a33dca2b34668733290fab8f62bccd8a90b14a49c3d1522c943b97e1ad2a334bf1dc3ba5732664a2ccd25278a59eef3395191724395e59ed692c3c92c36ae2dc933d95d16f4917e6695f711662a8b09f92925575ca35cbb3968b09)
(k 8 14 0x656ba9ea94579ae85a1255d4931e1f451ae84a161afa55153f31e1f25053a7ce787a173525e7b8f343c9f668a7495336bc54ca831e1e85e552a2fea1d2479b3453cbfa4b5c31e1e7babe2a1de6395d332bc38e1e85d264b8d09ed751643e668484f55f2a4cc57e552a19a57a2c7d12aa79a89794a8499a9d8f757dcc55c7b7b9463cd9b4f15ee3928f72fce314e4592ad73340a90a4aabe2a5906f2af3352853a555e1eca784b9492a1299949c69094cd252c8a32ac8d9573316655c2c5166692b2dae19b5719b15166578593e94937d3c6b95ea728b3317e57c95e60de455174f11b5295f3317e6b95f254257655c7b21b4f4cc57a9d250b329e9a38e8b09729254cca2c255a41))))
(k 8 13 0x1571a45f92551e967d0fa1667d6ba1c9d8ca21cbf24e496774baba949dc248791579b341a8b93362a4246bcf4cd9290a49cd714a7928c52a2b5924b3d14f8a90b92b371a425ca35d0956853b5c6b8d46686b452124f4426ae3dbdc6b2510f9e9ee84a14779575290a2e429e928bb5ccd4264b8d14a84b946ba12adc091710a7911b3288bc3cf653cf4b2a4b2f24af725e7b90b3cc9e467324beae46cf342c39d0f45acd4e0fabb2ce2ad71ee278794bcf7abb32a5292208b91e687accca494b323c739f48a52b34b09255cc26e281)))))
(br 92
(br 144
(k 7 12 0x61c5c91c1c50e0e8bcf461a2e45cca46c9d31caf3d8af31d4e247074f5ea85055ce49f2b499aee0e1571f4ee1658e37350f34e97627d8e2ec833ccad2091f27a7aa6b5734c176a39e7953d6ae8513a4b897279a6793885da147940a949994383a6e22cbba79374d49ba9f95576ae2ecab579379d85d8fe55d2c668f38d5769315)
(br 152
(k 7 12 0x3bc8ad245169286a6a2107bc96d284dc4639254561a690b331c85b8887a1b715289f9a84f8d2218a9e44f8af2749f9290d21b95495355289d2bc9f8a96486b2a1a6a7aba8b9a887a13712b68a2bc63b34aca764a3bd0d8a9441e4638c68a928b33bc42b1eba22cc31e49d9a8b3a1c2b29d92bdc92cbe1a711257b8ba2ec4f17463bdd0a34c2ba92c73c94f22d2510bb8d144cc8b49c559a81)
(br 64
(k 8 13 0x2ec79b4c525763686d6c92529d092ecf4aba2a4b98e698d36c884a2ed314f5d9e7574550af721e8a92e3cd0f20d3655925154f513c654553ecd1a63bdb22ec8db6492a125d9e88d9e73d15ac734cf243d0b1253d6ae3d9a62ae2a2110f5998e77e359b6110a368c72ec8bb4c34e2e539767a18e69da47aacad90d62ec265e3bc7993c7998e5a5775716686a86d37b8f342c85a8e4fa1ec725c879e656b4cf245c4f29221eb34256992a8683d5c4b9564d9ecd366dc445536a39068795a136bb34d664d465107669ee97d5ca74553e22a69bde1b51)
(k 8 15 0x21e8acd4274f64fd35526ae69acc6190b3d8929b535526ae30c8b699438ab1c22d339aa4a8ac343da2a1e49eb666a455ad4e4da59c92d2d3dae8b33bd1710b0d0c36ccd41ef0b46e2e6521646d0742d8e4656641dde21f2346d3342e2e2fd4b9a8f74be1b571162bcda3c8794e9ec43d8e50d1f8b90f20d6625f252961ad3b888acd48d8f64bcf7ab8b8d9d3f23f5d69a2ac72e263a7e456ba9aacc21434ee367439157bc36a271))))
(br 68
(k 7 15 0xa0aecaf049c6d0b28ad38b853a9642cd1764394a57ab423eadd65415464240a9a9eaca176819287aadc8f8ef504d39d9217aaec3de4272abd4a10d3da833b1215dc2c664655057655c8d1b4e95104938a023091459141545eb212055b09)
(br 108
(k 8 15 0x1151e49a9de176ef31e620dab72ecc745e826128a9a86da0aa25111e4d8779f4975b88dbbd3507d20ddeb727e9ab0d4655a04728c72bcb73c90f42cb20d22ccc5412890b41ca321c63a2e77d2ccd0ca43eae26da653cc4838bb7793341d498bd04c23bca5ab33706b1e62e8dd0cacc1cae907d491bb8cf48b9336a60f91083c5d3561907638831dd074f5765926a35d0f2dcab20ebb8b9de51cbb43d8f4911e979467b89baed2a5c67a3cc6502a50e6a58691664e0d3410f3312885b9e44d8ee41d251914e3b9064d0a3539065940885946bf2bc5faace29d09522e84d2cbf085a8d2f63917575155152b4128a9a92a63cc4c231c989354a93e77ccc6b95eb0c5caea7aa2c24e2ad)
(k 7 11 0x672dcab214a315638cf35ba5c6b9ee5a5092a8cb309575050abb1653d487d1487a3f49109ab9a6a0cfd6626ca4adc5250a3b9268faccc38b93d254caa9642cd07f1847a9e485698539e4855189b42452a126121576ad)))))
(br 64
(br 128
(br 98
(k 7 12 0x1165593e4bb5c4853e4ba1c3b9561dd2e49b34338cd398c326cf23f8e74ba542cab52ad9a49ca716e34d668b4da144b92653e9246d0f9da5e4c545a5a424ed310a798d2d2f4853642cf32769b29e4dcc44d96679c9d0e2928f9f46f11b48d27170699d92653d078fa2d9aa91493494f8f8cd1e58e10742d174f21683d048fc5d52a5)
(br 86
(br 82
(k 5 8 0x732928f9843990793a967921226cc2bb28284a8c98a929da3ecd08fb34bb8b92d5161231d4e85)
(k 8 14 0x15d0e5ae95dcc92466da424d17429ea72c24a90ca1b7954a81a8db0911ea1d65ca3324948452d8e52da61d121b78a393863a3c9328e96350c734ca33c935ea45cdb11761a5458d864d90ee50611249a28c6af5a2df48f92f3dc8784a6247c619a5314a885104438d342c270a27a24c9b2788243c24aecc5ca19b61505494b46698e69db5ea6643095284db442567692d23095284dc4639520a4615a4a911f8b9259b7d2126190e24d3b47d9b95a2914beb0aa48c323e872629b728db1b9beb94208a90d2a49259a45a29615054933290db4699466688b457a8b422e53c9d36504498ca2cc7bd0c9f24c8da3d0b1709f28d0a3b92641e3eb5668a2b1c8798e9f2b291c5cb3618cd49c490c76d9ee519844f91e5191f539e5eb6514e4393624eaea435928652da65d9474523e87cc58735))
(br 84
(k 8 14 0x13e850e5514ba3690a8f29c2cca7428da0ba5757d075a9cc16f657296a1768a7d1765b87b9f5094c56a16b090c639a86519f531728b70ba3e8dabb2ce8a9ab5c9a96a0db59a142ccae83ad61223ca71315150ab393a1c1b47d1968a9a8328fabb7288b89099516bb22e45acd0a9b0b311293112b2c7c71a16775a865a2b3471a0e16c8a47e5e5ae164f8712af274c50a32cb31962d90ab5458bb16e5df159920e6dd5c719e76da792338c5d99438d6e638db59d5c167659ee66121b6bbaa68593ecb524a28f793a1491c7e2e4ed2d10b3de7693d944ed765bb9483d1452cf7659073b90b911574ed2dca8717286dc5d49b2cf49db3682a5)
(br 82
(br 66
(k 6 12 0x5056a8b2acbb28c71262771c6798e33cd6e55a3c4357655a6c0bcbba9884a2e3922e5ad5e160e557424b6aaf1797949425174f8db3de82b310f41cf33590b4bcf243873236b338d23639caa7)
(k 8 16 0x93adcab0c210f1b3988722c9f2cc7b90ecb1972d0f290bd490ab31f9391f1e67b90e8f07915ecaa9986a0b2c439c696b50e226f0b50d23b792d1c6f547e4e2cd1f1c48fa5b1c30edaa088f434b3968c32acb36586127e909cd4b13f277a85652193db63ea3123858e2339e619d49136839673b1672d2d88b93e6555d6d8f84d8ce3d15461348a9a8245cd2f721ca313f2165aec61a2e5a8aa146c331cb72168f9b663a2e3d10e7bad6d211e98cf4439ee8fd661231cb7186848f4799eeb5908db1b6afe44348ee7aa542ecc39d96e45c84c252d2119ca331cb73ca5c479b69090f59859a0e670aeb70978da3cee2425d9873b079b2a8b49348bb2acb30cef30ae97adca323e3ecd))
(br 90
(br 65
(k 7 11 0xe70911283b34839668fa5a3ccf747d2d4b8f741c83c7d2d4f96c9090e5054655b2c9ea5a484b3519271e74b5388b28d56335274f89f31d2145d2ef50cd8f90b30dae5393e30ccb38d2e771862259a93)
(k 8 16 0x28c4799659b0c2cd86871ce7ba2e5653d5b64259bd4479653d566cd19a3ea622cdea1cc8712a32c952e94b50efb210cbbec341a92a1ecbab34d54618ba5bd4a590b0911687a1d4e10e448facb18666a3ca74b84859a9392ef516c5d8e2479dc47a153e5709727e123d59a57497a436de2897a9cb6a5a9f168f51eb2d09f9fa436d2e96129e39e8fb9093668c4acac2f5be821cf3091eef531c91a7c668fa7aaceca2b2c321ed79ad7c2cd1948517398fa42c308f25b4f590c9d0e05b59216f526a7d26b316b9593d53126a7d6196d0b40f67722df4f523f6566d24659124a909559274f94e59d1f50d8e0fa9529c9f8ba6b07))
(k 4 6 0x15716661ced1f117bea9af51566189347d6745))))))
(br 84
(br 144
(k 7 15 0xb91b691b34a9a869994622c97224424f51fb888b46d7162865a830b23e3b889658f5715290b8a83d5c66ad72122c244c244497243a8f2711245b5d6a1956d50428daea18a38f8f48fdc54a21c9b2e62a2e4a59aaec2256a50d498aa6a52bcc2e62a1ae55a2cc725c5cdc58a25b074f51f14e3b88448cf338d72a490921cd7388f56a11fb8ae4cd9a83d20f7152a7c84884e156a5262a2768fa5ab93366aad)
(br 160
(k 8 19 0xad39441d467baec569762edcb2716631cf74f9ca568f75dcc4395762ccc5988ef18b1915b152630b41e4e8714529f31496368ba0e316922ae9fa9f1b41e7645d261079d926db4391b41d4610e519b71b42c6dc5e962322dcfb9518b6d23685cc492d165e07d4c5963bad43293a3eaec3eacdee31431482226caa6e056d23685cc67ad735a5367a4353db293143416a9ab2cf5ca1ce77cc68b092e24c58d5c57645c86a2f8d5c5ae1c5ca5c4988d63d51c8b91b45d07b88b71eb5c4650d5d96ee52089f16698aec5bb1a2931bb8b5c1dc8238b967aa50a32de3699a162d4c74f8d7a38498ee4c54992a8ab3042c52d5e64fd0b45ca19658aa8a1af659293d4956b1b4255acd)
(br 152
(br 86
(k 6 9 0x109136848459eb945754e4ece7cac5431d4e3366642e13452922124307b29f5b6151c8a46c7bc272b251815256a27d0b9288728d4f35)
(br 114
(k 6 11 0x9dc6c8d90e13d4f9cf0f46d36c52a614a428ca8f1f4d23da5eb721e8fa3655c774ed1f5290e4954d29b3d84ad45290e8491b4cd36bb)
(k 8 15 0x18e6dc3c4eaecd71728aa8a6689f4bc65629091956a29cb94250a13ed74253b7d0999973f5261e43d0b48ccb4f892ae4cd7984ed14c5292b56b91421e8da4c43d3f3b6d93b47dde35c38cd297a170f3cc9d9968fa7e7e1370f1819298b7d22b6d32e42d1fa7d16925d21e6b88a1af5327b89349099791f32d0f4253ea50f66dd8b47ccb5261629dce1970f48d1f4fcd4ae8db28ccd9998b4cd49a790b2dcb331d4e3350921f47133859b691a7c43a12bb1b63de66a4b5d6a19497c341f48baea670f424abada36d335aed44eccb86a13955297348d0f126ab8f765d846590fc59b7690fa66d74b996755e1e2294f576fa3354b4992e342e886b5e9ada90935f2a1f54f4cd092bab6a7adaad44f67665e554a524cb2ecc7a2865976524a75c9745257263914a486555e3e65a964a2d44daee6a3d)))
(br 184
(br 132
(k 5 11 0x2ae53ccc53cfd47b088524ce25cc94929ca28c874bce24bd731f1724cd47b08852d545294e307)
(br 102
(k 6 9 0x1072ca9acf449c949e90f499074f5b24f5ce41c9acf57391286838931de4a24a45314a59e9048da8624d3b9290b9e94743c99a7e0f6115a4ce2a4f61e36e2e276db38e0f49)
(k 8 15 0x31499a4a314d381266ae91592a6b592ca8a98b6d2661c54992d144f8a34bd767d18a5f56a3de4a0f23523eb59a9652929fad487b147bc94a58b59ecd6761e679107aba1cabbde9e5654b24b2f246495761156585cf68ab91ca494e52e8e727e6a3cc9e9147996c5da1c9d24a83a7ab6ab36117625d6a43d8a7116a8a98b49349615953d083a3f0bbe8a72e90b9ad6442e4ab293d62a6b8120856a6a8aa4b491c445e9e8fa0ea48a79e90b4be4a41a28f31170b1ee97c6d7249453aae316da3bca7c7d07a284fd262a5d14932db647d6f65296454d4fad713e97a9e47d231b67ba7a2ee5f1b23f0f21e4b5334fc1e764ccf32967b8f246e7a4513d1e6365b666571079da928faaf2f27dae3ccdb45c8fc3cc4aa636d3e97c1e8aa5)))
(br 192
(br 86
(k 6 10 0x29c46e4a99a4e9b12d4391b9e9257bae413e65166a1d5e4a1a4b95a90f5389d46ca32aef799b5c4f5ca3be4b0928a9a88599cf74256a4948dd14cacd)
(br 114
(k 6 10 0x12542484909cc89326d09328a7ced27ab8f6bb27621e4e8490b6badc50d5f36dae22f612261221cdb57e4eb515350e3635e761b69ea6c53a1e4ec5)
(br 198
(k 7 11 0x3dc7b9b6bb26f0f27c42d274389ed8cf76b9633dd9a47d3d84ad49993d849472670f27c53e1aa1a93c53289ed8c86bdd09ab917b6a94439575b54a0ff0f51cf35ca143d8abd3dee0f6abb3453aaed7b18d74e95d4f61325)
(k 8 13 0x6baecc72e4cd06f25eae3d94f3509347ccbab94e335093dc9429c979a8ab25e4a35035b5e7a2929d926d76d89b236d714f274388b1e71b133ab8f6b6d8d9ac50ab9390e0df0f51ca59eef35c86f2ed4727e128512d439ee21e4e22d633ddae1725d0ba71112458482f9744566ad44f492bdc8716351e4e42cf79da6c2b943858d2a516a4294a92c257618ca338c519c67d2b2a599b1f0cb29e46519c76719b0d8792d3dc53d3b5a8f792ae47b97243c9c4593b1fec645d33969eea51167bb34295255c88538c253e2ecb92dc22d142e49f174ca2e48b251765bcd4a18f799a9418ea651a861b7631ef4999ad5ae1143dd72852da5754f4ceaea529e719128cad5e63d))))
(k 8 16 0xf327cbb18a9a8f351d0f2724e215252d4429e6b24ec9296a871e6967b89f2ee7ab90ba1145c856ca2e66a25c150fa459295908bac9e48752c31926a1cf58a27ae72da39c9fab94f3b5ab5c2dd0d27cbbb286bcf5074356a13e7b29e4b0926a928c8c942a069b68f73b2669339d8a2cc89107739f56acd2164fa1e3dd095d90913e85b123bf0a27d0fb29948bb2a43ecb5722f6d5293d4249ea871730b0d10e6bc656a21c9da9487ae50a26cacae485b5c58e6635e9ecd8a957216cd4ec45dae5c99b4f0f635eae53c264b8d0bb9390e43d4b29d576b8c52ec53aaed71ee4d90f273e93b1339da4f57528b2ad4b72ee12e513321e4e5b48ba168ad65ae42d5910e3cd2c92bdc85cf572236b54cc85a37256689ead49eb949daae65c9612ad))))))
(br 108
(br 78
(k 7 12 0x21e3792e954bc8b9e44193697a944fa6a86a8cc70f528c878de41a54879e4e63dc7b92b0f3cd0a11b4ab5d0f3cc4ae054193acc1ae41acc6ba8e41b2dee3d48ba36d74a946ab0f73ea8e12f8da667349dae35d27879e6b7)
(br 74
(k 6 11 0x42d1b43c85a1f3f11f1727b3531c7992787accb8aa2a09173290f4b8a341aec85aac52879b0d4643c8ba1e651e4879bc87a0d6645d56cd)
(br 82
(k 8 13 0xcb21420949c884164696aca1c859e683a96aca8c55d6655bdc52507428494f85727d0e1a49f7b8d35b5473d352c896d665352091ba4b348b9de3d5654969222f3dae90f46e6a4948bd0d3d15f9ba4b8527b5d24a87a2e8dd271a1e4a33dc3590ba19047d72d846b9ee7992f8793f4d53e27c84a0e8dcbdde20e9f51d0f6391943c53e16879055972d4448d3e45dae4f51b799197b8599af3d27a43c7e1e19b171234fb1e0f711ee8ba1683897aecd751c8cb9482495375259a23691bbcf741e7b41)
(k 8 15 0x2869b1ea9f29c45ac669d641e75731ca39e73345a1222a9a9ea9f26ec68db344f93531cef439634251b66d2c6989f2aeaef70c73bd53c2aba5369243d1b9acf429e459e83290a5d23ea4a7a4514f8fdf68a08b45216ca21691a7cf37a87ab34aed6435e1e8dcf66b7126ab289f25cba13eb31ad436690f2ed0a3d49ecd49f98e4fd3e8bc97523d56518e4fa2f25c684f9e6f51eb654d6e3610f7565654284d94eb331c48d33ab94e3da7e4a30aa4ea571a2947232f37a94b3366b51))))
(br 92
(br 93
(br 144
(k 6 11 0x2ac9323e9ba5c8fa5a34956978fe9f0ca3d8975aa14a4a5a19cad8f8873dc3590f6d42a948d86d3289727cf642da73510a9da9315)
(k 8 15 0xef3ccd31562ad2e15ce742d361268b136558ff634253ecd1e6a18ca45cb3698ef5750d28b49ab8934ed492ca858abdcaba2a1cf495987123caba2a85868d79aa1cc2a2e2cea6778c72ceba29545496922367b34e6b3d296515ee34d6d9e835cf49d9aea7bdc595354d9354fb3445cef3289f3d8a569ec4621ac329a63589ef710a47a1c559254db344cd254d974c23bc77a2e9a9944f4ba668d67b276b1a9f5714f8bb4ed22a6a7a8f2f334f752e137122a456b2495654559a34d157b8f72324dd4c5293e4dd256652c5987b4553ecd9a89799b6d20f574558e5153545442a2b2f52cf777d44778b324a9bcd48abbd9a29f57454b345cef7b892acd354384f9ecd3052c9692ae96334e6b8126b694267b612be41a9239cc75256626cc727e6a1dc4fd3c4294a9b4661a4cddf31))
(br 75
(k 6 8 0x23623f2185b5c8da2a4cdde4bccd2d4f786bcc30d1b63a2f0f0d71de1642d0f7183dccd25242b53dde69f)
(br 105
(k 7 10 0x8f26ca1a3e47f1aef13649ac31711f4991e295154d5372114e5293623e859ef2145d5a8308742861cf4439132f5383d95b494ec59cb53645d270f1ee0f2c78e29bab5de2aca522aad1ee83908c354e2f4725e528a4c54a54d5364bcad2948da6dde2b4a526e42f3)
(k 8 15 0x4f52f55ca72a23cc543c88b43957455ee4bd5721ea70f27bc567e2152f10b3d13e4990a7925e9e97485a36873de92b303f9e48721e93cf53f3512346c5d9ea5e5c4f27bc5cac931979ef0d1ae38e8e24de642d3f1fc398fe1fcba1fcf3331e6a3c9cf74f87a9157d4d55b210794790e71891a3c7b925a4a0f434c5362b68e5b46289e3da2a9b22a4da4c47d319e879a5a5ea7878ad26d0641ca5c3c87b0c1e5c723039c95361e47123d8645c2d3ec70f643e5e56887a661cc7f2e88b3390f3db8c9983d9ccfa9290d45bcc7ba4e4ee1e3facd3e4cd2522c495092e91e3da7c1ad434c6164c5438dab49988dd5c7b4564b0f16d13d1539916834d89351c90ab4830ad7b8fe4587b2b4b3999c691a7d56cd))))
(k 8 14 0xd711f1f4d7279b624dee43a5c6ba5e35db643a9c6b8d76d86b954451f5ca24c43cb61aa324a1df25434b2c69ca17659634e5a8ac21dd1f6685bd9d8b47cb385db6f17411cb619e85de2d674349e9de83c7e42a51564bc41dae86b6cf721c6ba1ea5a4ea35a87aa8ad743d6e36d995b47b21b612da3dd449ea1b4125a7294b215da744845a16d90a82486a2a28b5ea72893104b0cf42fb41545eb212283d4853d3354aad)))))
(br 82
(br 108
(br 160
(k 7 10 0x7b9f48509442cf4358ee524ca2974923296b94fa20c7d4a904104ca4c52a3129697a7a6686239422e831f47733a54826905dbbe368ba165160e23c3f8ee5da8e65214a21ef1b24b0b41c62a9056d2d2f8da1235d47424a19aea3c6dee51c4ab5cf78b86594b4bd66bb2928bb5ca489b9fc774aab616254873dc54cbe0e61)
(k 8 13 0x54db4d32767aa9e84d5c216ae45d0f465074a94641c49507abc2d0f670c393a76848ef45cca1e76530d4e42da659492d4cc326e92c2eaf4b0ef32949266a9b69955953529325ab94ecd0fa3bc3127428c9d979ee7d25e7b99a852c9714fd5d524a4a7d3528e87b1c8da12ef3cd449987d7b8779675d2a5e61ef534bcc38d89f3de124bc92a669f27ac387935292c72929aa7c32aa6163cc5d92f799ef1b24a97863d9d494fc3ccd5870f292638599a86554c2c8213d4bde67bc6c2b93d19695335862749b9793d4fc3c4a8956bc9e5249faa535329a70b188f743c7b9a47b9e68da135313b87a372f0b34d61ec30c74a8c7a4a6a38a6554c2cc331))
(br 92
(br 152
(k 7 10 0x54cfd0d4d4918bb2b6364fd35878e326b0f4995d21ea91e70d42d5c778c7b8857315525c4ad9ac7c9f8c5638c7ae8ef31d3f549591714dbdcb689baecbe1a5654b4f4ad9acec4eaa228b6d55cd33c8869debf23687d2d2f3094b1527793ebf4bc6349)
(br 144
(k 7 11 0x3cd392ba93ad42c91223667174d2bb272c708323de65ba747984bdeebb3ceae53a142ecf346cd23cea641cf361856a929de148fa77953d65e214d73ccad859843cc8fc6cd241cf3a989db2a629eb3329e5e1165690b073cd8604bd5d0abb3ccad859042faa241d0d4f5373b9956950a4251b27b0b9d90720fa520f95315358f8c727dea71)
(k 8 14 0xa93bc43d9cb8aba45cef31e924ec652ca85d5d534b092d5ca98c6e2ae93b4e552f7176272796393f31d354356a1e42ee932f4e53a25cbb2745a8bb34e9634c9d2ee5e7bacca595d7b93b5c55d5265ec715342def0d30d44b689fcec8bce5521ee9ed5c9eceeba4e4ad9a862994d3125329a76529643dee4365e2372541d19434ef57063a1ad3b2907436ae8510ea588cc3d0746e5e435ee43e7b3b21e8d93f46eda4bd4b46eae25c87328ef2cda71f22ef5b88ef31c639644f8d377887cbcf752c62a0e590c58f711667788fb4d6d63d74564bfabcd42cb3b7bc36a271)))
(br 84
(br 160
(br 56
(k 7 10 0xb338cbe8b32f9c692a4c4f612a2883c9d31516ae49a148d91b4cdee4c53d406162d4c55160e48d0746dc6cb0d738e362edde24b1b7b9314f45d80c72cbe1617662b6cc73be0f3b13348d3b495ee35e36718ab4ece3315454960eaf)
(br 128
(k 6 11 0x123112848b74ec953e8cb23d1627b537b85367f2f4f5c71b15e2b69ec2457d3d456d91b6bc5ca49459687716e699d8a32fd3d65898cf4559050b0b27663a2e5a98a45e8b07)
(br 48
(k 7 12 0x41c22e67170d23b92165c6c65aca92a8b0b12642d964365a53c77c1d199d96a3beca4c48dcee4a4bd71a2aec6591b6b8cb2d525515774709dc960f390cb63565514fa1f7222dc821ee97c6d1742d2ae5)
(k 8 16 0x3b9368b24c979ee908cb3167a8f065926579ad163f8933b87f4f945a396551576650ce3f8ee19e8e30296cf4b5595455d837b2c8ba8699abc7724dae41d175954549672891175d90b45c6f6b98a4e68a1a5ca951ca212bf216772c8592774343512851254490a10a979ee5fc1c7e778a2a248512889668a393e5d9949d176890b2859e88b1ca6f4a8bb0ca3e90b091c70d1766bc2e6231065358fe1a4953b90e1bd121eea5b2c99adca33e94f10757a5b27217311de83a173b29e3be4e42e77652462fd3d8da972522e77ae3455d8ef41c28e36d726293a4aa2aee8e24aa2c1e720973b8fe691272333bb2a5aa29f44c63685a15ca41))))
(br 144
(k 8 13 0x276b545c21d76a393f0926e77ccc809e62929ecee165265e1c53e47ccd20e7babd095649ecef4a42c9f2d76a51c9f4058a4244fabcaea5a42e7b3b2ee85a5e22c38ccd3f8513d9d86927d5e25c9f8fed4a3a024fb14404f38593f35d7994ca96a2871b4cc799a6ee46cbb32a62c04f3a993b45d339781ac9780a2c32e0f3345d3f6d1e6ac883ccdae35cafa791b42e764ec85d3c4f6a61c4d24fa16b5da85727d2f42d8a4f49ba0e4de7a5926e9e8f435e0f71137b0ada96a9a9ec072a2030b2668ba7e6b57)
(br 152
(k 8 16 0xf354c9f2a64fa5e7d0e387a16b51968fa7657c247197f252a68593f3309722cd24f90a09f9f9a479a16e61f4952170236cf75673a38ccb49897c6d5e1c627e670f2670b46e93990209f64a1f61238e662b26d91b3eccca487d65c9465c27323925e4f90d16f0f16f1b0e38790127cbb8592f25e367724e924f5b516f254d45ba4a4955d5a93d62f16764fcef2c69fd24a4a6baf8f91b4dc3eb8ca9a5eb31e71f5799443e9638e7a31e9fccdee3bcf71c70f2b8e310d47e9e535458496a69c48e33bc46d23aea1299bdcaea66f3a990943c48d3b3ce1e3112587a12714053e38c5798af31e671d3d092369d9b6b54965f5718a43e8a43c27e7ea2a767113e30a2eba2770f27ea4c6d6a4fcf33dd1b1e686a375307187a7e676d)
(br 128
(k 8 16 0x10b2732b3b1ca38d07a994756d3d6da1b09212a287393c5c4f545849492bc8524e2e16a7d4244f92657a93171ce6442e8a9da4e35c42c9c9ea0ec3ad73b5a90747cbba5e85dcc4be929fc6c97a7886a5b6110bb0ab68f87e8d92f6526e729b5b2d34b388d9c5673d21683a3f45848b0a7b0953c859b74549e2f570af6da962be5e7b90b3793b28a93a766b51d1b0db4fe3627e8e4bd3d1653c2da3f272929fced6a4b53b176932bc9e945cc945abcfd0d848a18af97b6c3592f0b48c47916a48ee4995f1b8b994526ca49ea64f8cd07142c9ca4a7f3b5a86da9236d3d9fc6d2347d07a7897b6c7b9739eaa6bb8d753e5f1b48e2f6d)
(k 8 13 0xcd18d4e59696c9c8396a99a4b3b1cb09216596e2650f7bb92724b3b426a625d1b1e6efb290f3cce585d5c597223353bb8a736d1095790b9d90f3cc9da7c77d950b328d732a35e4a9f2ba4ba4b0b12e77d96ae43d0745eda4ec2be4e9d89f42e9e4f61357728cb4ec6b8f74f6eeb28d74fd5c8bdb6724ed092139921e34887c951f466ca5146dc96a621f2526b074651f4f887c951f97d5c28a92b5cbba98bb23f0fb2883abc5aced1f9788fc25174f9948b93f41d1f6b89fad5339d917a2db6e271)))))
(k 8 14 0x69d744facb0d21a47da6abb949e93758477cf6ba3361b411ca1df5d3950da890da09844f6ba729654e4e58695d1a6abb945da7272c36a22ceb298b3d436827128e18f6747d0d5d88fcbc7f4f90b728832ce35a3e86aec978fe9f27ae5288329a6bb394ad3089f2ec47d778d1de85b94ad38c848690b9086f20caf216b7ab8b72bcab3290d31c436da329535950b5b96d1956527d5e8b07b8a51b5d8f71b72f579f69e0d62a95a49e36bb28a93b1c8fa9249b348dabe2e18f4f1ae9daca45146559c6571ca6385b09e8545c2c236e363cbd6a1648fb9521434adace3ea1a5657d51473991162bd3e869946d8af72a4286d5e123343b916b514385a4650d1f8db1c2b92134a5eaf5386dd957d332b4a5a185eaa2a54be99d1849fe66cb490af4ed9a42d6ab2c368301))))
(br 68
(k 7 10 0x3bcc72ba7121a12e6f24c45a1a7731d6a1235dc1deb210e215b5d1b46296b0da089329c9710a05abb7a9594f54d72a74214a0ada2d282457a9375653d72ab643091eaa28f518f45a6863a9c849ac3998e55c7c8ba8253d0c2fb217a90a72a3d5b01)
(br 92
(k 8 14 0x1ac7d3d94fab83553d24b52ca3ce93152ce2a6967bc5c429658abbc1f543a599a2d5eec71458d8aba7cef9f8414f448c8bad0852d57e35df491d948d8fa5d8b93d0bb2f3dc85a3687638878685a90a8a8f342f1a45e721ad5aa90851f4624953d54dc4b397ea5a7b5db09c40625d5f64a6285da29ad8a91b2ac55b8d0b9f8175e661c3d0b1e65da168a90b9fd253e46cc5152a4c55de0419157da2dc48dd74a6d258e2745493b2525ec517eb586cc4548591ac8f4590b638f3868970f68b1843cd26790830c5168507bcaa744f92e0ff954e9c56a30d5313f231364593f331235d987177a959277695246196b6d574b498da4aba0de49da55dd69149d8f226e0b4422cda5614e8f315ebb42e543c8bb428c34edf62b21)
(br 108
(k 8 11 0x3e93666c9457ac27124ab6a7a2c925b087d1b6334110e29d5e454af1769b32891a6cfa26d0b3115223c6d10a9e964611ca3686db08872c9068227ea927cc7989095653d1255493e63cc4229536138ab46695a4646b94335d5a4659a41a089b35c879e66b9363110e4d984ad9885fb5c99a6c2af954f515b093398abc998af35e2ead38a5435e2e4f5197298e22e639648ba7e63c64a229a3bf2a9512b0d08fafd2fbeacb713893d2d3455b44ac3448e1ab6eb44f98e77df4605caa2d36629d)
(br 144
(k 7 11 0x24e9b12753abc7192626d761c53e56c244d8cb2ddae236d72ecf34055e3cd9a26653b5c8dabc9bc2a546684ab5ef250d0db08358ee8b24c3ba1c6b90e95288cd21cc222c9713e558ee3fb5c8738ad45d8b7286bb6b837aed3621b6152437a2e1ad1671579615259b15)
(br 152
(br 87
(k 7 12 0x7d8ab6c53cbcf71338a98a92d6487a3686a8a9513348cf310ee3878c5515258da3e21edb4bc4dbde2a45053c6d236da5e48d1fac9ef7d1494fce52285dbdd2347c71c3e6e1f4a74bd3d2d90e24c9ea5e9b0ee2c8793ea7c37956951884ce2a46d2f4ab6c87a3e8dcfc97c34e25d10943d1f72a8b4d)
(k 8 15 0x5db9c5f9c7491c71f0ab36eba5745d863799e8bb2ac9eb2e9a32c29d264f8c44f9334b9c56a36cf74bc32d3e5d95b615764a48ce747c8fadcc72eca5ace53db69eb2e8a36d470e3438db4f52f49c3c87a169f21e85c058b092ba62a2a1e68727c62a4cab19655eb48a4949d13e439262693ac510eb521a22a572a314954345b97650c93caadb1512e49846d6e8f27c931888f29cc238c9449a0220cf4ba47c9327686a7f631263de76a4ccca4d0efa46c952d4c5a6b5c7b92a4f495515154955a43c6b8f4a2a7aa6b9443ee24f52f1e8c4379446da5f0162887a364aa8a92b2c8db9c3ce1e515258586f8dd257e29d8e46cef31d3328a5f64a8ad25769b))
(br 160
(k 8 16 0xb1a46a1b6cf320ebb28ee30e3a389f2ae462b5b62ecde116c531c91aee769b1433ceca0fb2516f15126c529e41e76c78bb3dd2753e8e4556fad22e45e0e86a5480a2e77cf72a5946125492acb3d24b4924aca893b28c5bec6465a76499c702435791447129a4f72ab5236808e25ad948db16dad70c50d742d8b4f1b648e96b3a5f5b808711aea798e9390e5fa5ec52d60e9ba1a0e35d534499c7650e2b514738b167b090b7caa8a439230958ca8629e4b1b136539336ba87176d90d214e51ae72a551510d9dc95ee24c4d9c653b6c8d9c692d1c71ade5e212e5236919c76523725246c59eabc8aa8a9286716ef345835ab526464c5455454a856a4c8b32a2b4d7bea54a2047c95375bbcc0b71b498734aab4c21164b926b72b443676951e685b1485d1602cd)
(br 56
(k 8 13 0x2ecc72ae2ae854ec93928db45cc78382ae7e8bafd2f21e3f0920e8f93f31e7647e1223f2f22f3da2abc4ee4a46d0f45cb58c9178394b8fb5c39d0e26e763dc41dee9ec9ca7aba99a4b3b579712b44f90e4f20e16af786db44995eb2c5483a1a46e7e77d5dae214594b5c695a6513db28db4f4872fcaf9289f25d6b5718a5a95a7b21a9edb613612128b87d2b457a4e59612852543797ec50938495f45ab846d8551612851b6c5b689f24c49c5c25d3e55a2c49ada57936849bcca514c521c9b2bcf701)
(k 8 14 0xbaa6e0477a0e86a7693e5429e7649907436aecd24e292b72b59b15195ab94e55cfa26e7616e56d5c7b29e121e64391e49adcad66c944992e3ccbb43ad449a862dcfa45eda4d91724f796044b9ee979f55e27c8f0f35ba2c93668ab2bcbb8484da135708f849367b0de8b9365794d29b3d8499484ab421d6e26d76578f67d7284ecf69b276425275f8f3668ab1ee968b2a6a19e6336468f11b6d909a591b3ce5e9313b6d88b27ea78da1d8a29c29e7e8694d72891afc47adcbbb299521e4be176562c24659769d8f348d4793a6c9da9e21e1253d091b6979ee15ca91f213653948aa6abd0a5358531426e4e49d5e107a7d5ca76be544988f2367b62b352a29697a769b17e978e3b386dd6d4fa596d4e67b0923623ec743ec69f93f52cbf2dd16cd1176d99a979439eabe8b01)))))))))))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x10000040004000000000000000000000000000, 0x104b1118490000000000000000000000000) :=
  (br 97
(br 88
(br 133
(br 95
(k 6 11 0x8793ede25b41a58cb8a92d47e4e9d26649a5a799d69709514b5ba2c778f96f25c8fd2e5ad325a87a564b5163d479a1e95c7c87cb52a4052b3bad45751525e56d9)
(br 83
(k 6 13 0x11743412717434e51dc47d5a48d32953989355d1f4ecf21331f4b4fed309359a1a47dca0a4994ab0449a0279a5626b4f4bd2b83839a1af38f89da3ee53ce4e87a5c4ae1a43dca49db6a3)
(k 8 15 0x11545c8b1770d1a6952564850da7a7e1a7415cd4b27b3f1fe2e53c7f25a9dcfe4e55d2d3ac55d3b95b4c5ab8e5e10620c9b28db72b1024ab2e1e23693a0d0f10d368294081a54a4ca0d1606941aed4b4a8ad4f65a1ca8ba64a5a54eed338c3fb2e3eb714f4fe9652e5e8f8994ce4e2ec56b8c4e9462df4313dafd5d2f5db6e0e36ce327a4d9c64f0b571d5d1587a3c36d1e4d8db958e39384a8954b506d338e3e1d72143447a5edb055e9f434bdb616a959ac046dcae0e2aedb26c4793649d0cab8831dda71f1424984dd3eae28b1f69c0423e9ea1a3ebb03bc7cb7ac841c7d4352bcc5daae99cae2e4acf3093404a2cf525ab95795b8e1e97)))
(br 139
(br 109
(br 147
(k 5 9 0x50ace8d947ad8c559e973d14fd3b1a52d6328f5bacc346595f1914257a3743)
(br 162
(k 8 15 0x3e9643ed74c4b32aea044f477dcb3e4d8cb40a5455caf4eb9450ef639a9e60542578496b74143c92ab34baba5a17e9d2bd979513a368c5b89153d4c540915ae9437286d21e80a055d102f528715314ada86e51d93d202813955dac93d50e7f6521e4e8fa3c965508a11deae2547d2756555d5e2bd964665aa52b659ca12ce562f27d13aa159cb34fe9e6557ba1cd420f1b48e9e41ca0c06b652e321f4c5a84b317767316564ace52ee874d)
(br 172
(k 7 12 0xad43d572036517656b9c2ee96f532ca1ab658d5b0fdfc4fcbba185dd0e964fd47adda411eb3bd69e3d68629e5fa3ca726e1a2874b56e4ae5176ad91999853d6d4f3be96772ba57e7253c9996a7e15e5dd5d3fa1ab73d)
(br 167
(k 8 16 0x96c6c9ec8d2b2c2aea7297a5a9ed2cb19854f696abd0c4b6364f646958eb2beb655e863b1473347d5a9ca4f5ea334f5a68840cc4d2051e3e9660a5bcace59cf5419192f1eb47506c659cb395859ac697a83652332d2f2b39673da587a9ce972bd57a1e3427a8f50d5e15e87a3cad7390f254b5314a6b9535ab8204eb3d5349ea9b357a90f2bd9617656bd41c4a134cf519969548c9473ac9eabe463aeb655e86395390a772a0db758cabc3e9773141586968d89ad9472dc561ab8a5624d3aea725c4e52b68de24a1b4d07b4c94b48a5cf61e12e9ea4a8f31543729439c8bf29d5b3f)
(k 8 14 0x13abf1154e96a66c6c959438d8a1b95474aeae9715ba3cfca3a56af08f2be86bb29a2ed194f6969994b535579585da2b6127e57d5e8626773494a3cfeb795143a39762be564ace52ec5245420c8a8ad5c7797f4b257332c95752d1b257334ce048da7e9996a51d2b5792b50d764fd1b4343c91b339368f256599cc3493f148f28166db40f647c35192feb3c957e30566838af4feb62dca72fcaf2462bd425dd345397f4b0af9cd5e5639ca722a2d4d3a5a72bf2be87631397796625cef1ce499fc4bcbc9eabe5625e57cac57d1eb6eb)))))
(br 119
(k 8 15 0x52d3313a669d699bd4aea4e50e7287a56af25656a8469959a5c7c49ee6495735084724aa1ce6ae53dea8f8eb28a334be8a8cd49ee67aabcb99eaa108fa5c7e47471d613a7d47ca195a66394f553d45a182ecfa8f8bb50cad3317743139331d699bd51f08f4ea8447a86af91cd42564c9074b459761deae17687a75428f90d10f91a668f2755eb726622ccd2eeb250d339a847d5cee1fc4e90675a668b7a847a2c9d13a79508d32ee3e8104793b4b4597622cee4ac248f21ed742750687aeccd49d5e0beaf1e5422ec91abe3ea51164e850a3f2b28ebda5743698699ca8b2729d336664cd2b878e543c672750d23d5e2851f25675d4d5b232adccc92d0d7693)
(br 117
(k 8 13 0x60d4155c5b98b3d2b30d2b6a74ac246835792e2954753c7c29e3e24d2b1271f2b2a7869b4418af65841abc7f958af0be41a5e3e272b74d51e8b12e9f8cb1432b4fc4bd3cbe14b2b978fe29ee53ccbb4788723c09e83388f647a5c60a9e3e8117620c5aabcc59ea1a8c84beb699aec47a0e0e56d075399611a73a0e53d8c29f0a1d4a14096b5b12f4b14f238f94526a48e8a8c9354ce454b18a50cf52f95a549f886a9e3aa9a81ac94a4191f4f67225eb72948fcd656b3)
(br 131
(k 7 12 0x46c5aa733324a45a3447d7657c8c99d6451656256864fe67350b7294a6c8c2fd164d97747b18a3a6b4348c408a54ac6e9e1dca7a7e51d7ebda2c9b2ac99aeeb22fcb708da5d261b56e48e6a7727e978a78fa0429f472df2a46a9a1cd1b529679aa568ad314553d3f2fe362555e5145aa553f2be66cb)
(br 105
(k 6 8 0xa716aa7d348f94595adc4b91f53a045f895579454b91b26d4ea50aba2c9b46d7e58d459594526ca2cad4f0f)
(k 8 16 0x2ecaf29f5746c6698ab0d0ca1ccc57961a1a3699a349f95b93a6650e3647d76256e514e95a555f2326656d4b2ee46177434cd035915a50f322fcb312e4797e4d9024a96743ab8ad53a2a1fcaf2976353c5cd1657350ab2ee3e9592b4197e434a1c54794b8975392b0f2972fca7a689b27eb329cbf2b65dc7c52e9e4ccafa2cad6e2d50d29c3f91e8fadc4793647d2e5389b23c8fa5ca72288fa5ca73a841a669729e9b59408d94b45652e412369393f5654549d2e834ccc52b69589723cee458514852aaf52bcc5784aabcb7a384aabd3315f275290227e99a2d1b2369327e99a4f5924e99cd5cecb2562cd4f498a2caca72ce6aac853a4a86a334f2fc2de9f4713653966811662bd4ea579860d1499a975914aa395952d3340bcd970f))))))
(br 109
(br 147
(k 7 13 0x50f3256d43c1939b6b9ceb3bca73063dace15e7b3be9e17ecb284af988508af3dc8d4b4ee7b0f28a4aa826595e50d0f3ae5a5b4a7506771915b8695732caf98a87151ca29d5a5d8bb8c8bf32caea7f4f15e5fd9e7a2fca72be871b0b72fc97878c116e9d28d5a4ec50d2e53a845f94ecb12e779c97707)
(br 135
(br 157
(k 6 12 0x116b714b4e9768f136839669714f2cc9ac1d1e295457782751f072cd2e274a3b2c4ec1cef12eb311e0cd309d2ce631526226d5d40457bbd07a793532d4f28aef9ed5c5b9de5792f2b)
(br 162
(k 7 13 0x1324bd3c599c646d4b11e0c98c549ea9f5712e0a5014ecaca78468aa563160e5e495cc443316ae53e8e4ba4c398fe23d824c491cad3d51d3a23d46cb0a35b84aa751e26ce32cd2b4ba84b396e19cbfab92e2fc8ab2e8eaf09741e9e8c859d4d1b48e7b2d)
(br 172
(k 7 10 0x1964b496728cb51ccc8a97f396ae5fd3d28d9628ebf4f55e1333d96c8c4bb3265565c19618a96127f3dab9572e6a7d1c9711e5f92f07498ef38cbf579191673d96d4c455ce2dd476593158473d3eaf4b)
(k 8 17 0x8ca2a1bc4d9fcaf95b9c4f5965f899a8656b729a9fc1c8397e23c5aafcaf3d9a6584a5dce2b4709ed1f0224c9ea563d2959a8ad5c28d7bb785b9456f99a9632d2d0cd47b9c47c1c2ddce4995196d1c8da66971394fca120e934b6a61456f99897a5e0c4e8b332c9b5ba0e274bb46d0725ab7a390752d3346d2faf2787f2fcaf1464f65a6595eb716e47c1c1e65a4995e973d9a6167652bc4e95ecb39c274b3509ce57a5e562d71b2d72b48c4b96e73d2eaf4f023c1859d2d2358eae8a89b9585a9829b254a5a2a4557e4551e9d28d964cc234545dcac19d1e7794b4adcf570e32fe9699d1c294c5719575f96697498ef17651adc4d53a51a3c5989d95a5d421159fa7a692dc8aa755f31))))
(br 131
(k 8 13 0xa71595157e53a4c5b94f2d55c29e565ed4f434a0c568e22cb59cbac66a728c8a3b34a0a4b3918a47a871545965285574b5a73f1a66088f39856a8e8f668a724c60a3ede50c8f8ac6c4bcee4053937897a03474e52b5b881778932054e56c9329d3f46c8aa369fd1c39c043b8f33947a8ca2869aaf4f4be421cc539274f8d95712f758c517c9da3e374f17eb54368e4bd534ec86a2b439c8eb2cea1bd53b516569716e4b82791bb7adc30506254be97a795b50d2b4edde2dc419dc5092a9797830a7a8325c20c97a1ab7470614f4a37a8ee58d4550c8ca189355e9eb7a42b3a6b1b28246d57a79df3b0a14bcbd1ebb)
(k 8 13 0x2eca1c544ed769cc34aea9ea3a4251d578a88150d4f8ca7e12e40c645b95e5fc565e0faa1a629d0fa98c65df2b051e2c53aaf7950cc5a794b15f472deb18a7a5d3e1a2674f8c8af55e2a15b5d2fc95c567e4ecaea969595b1908b274a37a89d4e52b57c55df231c6296a6945894865632cb5a18a1c8c3fb2cb5a385fc9451cad5fcf457cac23c7fb797eaf95f43ab8af5b4a1d5c57a9c57caece38ca750c4ea432b2ae539ce23d262755a2be565168ebf9f8b316ae31432b27a1267720e56e729c5a92d4b94b4553abf1c61f4a195abe5f1b))))
(br 145
(br 119
(k 8 13 0xa5a2c7f664d30af9d9ec186dea5abb410cdb98af24e579ed6d29e768fd1c51672284af698cd0adabeb2a2a7739146ad998af2b64f07131958a5d65318f89ca74a3335261e4d324ea2a8c93a75420da459ed2b57866982579ed2b13d595456095ea734e770f24ea58ea49d06574812555a1468fd2e57190fe459822977f116b723d3a2748f5188b28e95a74a37a8eb34c43eb25fa429d15a87a8d2643d273acb2b4c266ca738b67aa42a31ce93a42594e7a5a75424e52b43d0d23c95a7441aad5f15)
(k 8 15 0x50c4eafcaf12b458a32ed022bcbb4ad3d1f2b65068656d43177354aa431b1764a967190a12bf221f4a1316964ae4215f2b4a8c124e9d59c545b94fa0a2a51c66ab27f9f9994556d93875404e55192b578578ce51d0d770d10da7895578bf9f829d2aaf26a59c6d1918272a8ecc9472eeda3d94f0d939198fb8cab91529e1a15ea74a8d928a9d27ac15987f2c26694d5167aa5adc5d99ab3a975732e5612a59a3c872fc4a967571665f9eca727ea58b5394c5988a7a2cadc70f1369d8f653ac6a38e75d90d95857a9ee72be5f95ecb14b0d0e7a7abe47a06421ce658af39ccbab89d3d94f3513a6097649ce732d5f211972b4ac1c2fc8190a1a2bd2b43457a9ea2cd52a095dbd5d5fb945f94f0d20e72a1a2de569587b4c54e9e4fe8610653d3e56117472baa5a368ccfd7e196b719696afca793872cfc51d7e53cae3eeb))
(br 121
(br 82
(k 6 11 0x48449dde95c6420cb312f2b16b218f8af12a59a96bf9fa4f1b2769fa5619a96cfd471dc51d5e9729e3e25ca797c34516622be7a51cb725ca78689dabca1778cd275670f)
(br 64
(k 7 11 0xfe8fcac8fc8497a3f0d1ca9094353d2b47e1b4722a72a422c69fc7e1b5925699a4e46495c0469c363eb70a3978b3395214363e93a9cab850a2ca3958a0a855799a4e49c83277338c93347e1aef26292a3e16e7d19d2d23e65d661a176a5d651f4ec9292aa177896adc36d65670f)
(k 8 13 0x3bc3b8a35392f1f14f271de86c3c8aa424fc9fabd2d868ef999154864e167012c69fc363e4c48fbbd0d12eb387d6447d2a17e8fa565629f0f72893b4e474e54f13349ef6a7c649ca9f0f7794b4fd2b43ca127e99a5687abccb2b299a1f2d1393358a72a4b1f8691f17e8fa545791f49c5ac6d154ac8453e1ee508e9c927a7899ded4f8c8bb87bbc52c5095f734b65e4fd4b5cccb958cb8790f4e4cd25cbb8fc344f47059afe7e53caf22a2754d8697f3f232ef9584ea1a12a9d8cbbe662544a966bf17f7d4b459c05191a64acd34b67f0d8f85fcf5311169dc7ca595e50a3e9dbbca5a76988439d565536b30d1254f6de358fe1186b1fd1fab94b4ee2a53ace1e47d3f23ee54864eb7)))
(br 154
(k 8 15 0x93c34a395b071cb1b0b712b079d9968dc3c8fa1e1d76350e1a54c4aab73350e0e27a958de6416b43484988ad9ea563646c2ee9f3b27aa7d2e1e20499a86ef2424ee1e9583d5c4360e12a779673b87873484958da9c183011f45999c4d9674f54b3898224d5b5719a9ea96b712acb878a2c3d1f3bc4ba560e13a4d9f44b95b1f285311652d63e988b9a1b9439996bd96a958d96352e1b2b0efa7927868869428728a3e97e436969d2ce56277912e69f9474b5666315)
(br 172
(k 7 14 0x519764e4bb8693354d43315152024cd435da56430710151d990952d4c5a396e255038312b6d86a322ecad8ac9c758ebcc886c0490967392b7060bb2b5025bced43b694f1f1152ecb339666a98e332e96254b514ec2a2aa2accc2a8aef29e77b96770f)
(br 163
(k 7 11 0x4cd3b50d39097aee66a1a774f23653e1ee528653cc52aea0902b517695838a5c7cabc9e0253e2b2118aa19154056e4c9822eceb23933a78669d71b0eb8dc7d6a23e8b255972b176254bbb1896c9eb6504a732e9656d5349d1f7591f35e8a94f0f16db0c9e764bcb0c9e8612e66bacbb52e570d)
(br 73
(br 190
(k 6 12 0x2628f8bf348f24c91f598872652b2b2568d90f2571b8fb944c9724ae0e4ae1e16b633363f0d0bb9590f99a86ef0f525eeb3be568d94b1de3f21)
(k 8 15 0x4c4c521e952cc87b949cabab6c3422e0e8da3f211c699a86ef0bf83963604bb52d2a43d664950f2bb1f7289792a45c1c5dc6d1f9090f86883a1f4f435df951431df33839071ea8ab1283a55213963616b5d4952d8f933267630e665a1b3187eb43e98a47d0f7290f5990f86887cad4321f3377d945993377a4272a1a39499d3ccb4342140886a8a98c9490bd4869b23cb9459a1b1516890a1a4f0bb3b97e578ff2b1cb5712a86c54a28d2322432b4cdde12f2b8392b1df33878e5486360b34bcae3e2cc8db9499bbc8ac850d10d43cef41e562972b8fa36394b33be67ad1684ae3ee523eb33bd0db28ef395214345da1e80906458fe3ba569a11f8db9499bbd21434958463beb6459b286a051ab7))
(br 64
(k 7 11 0xce80897759662d49d28a98b052b2b12b8798329d2b8fb94b792b41d1943ccea1bbca5867b19414590f9f8a74ad4172883cad1f43ea30d1152d6565d9ca50e03210b3116f512e4d8fe9d9596f1167d19dde254b30d23ea761a2ec4bdd6584b93ecac9ec0642b7)
(br 190
(k 7 12 0xe504e9655d1b51647d1b7291f46ce32752b2b22a87a3eef166ad91f49e96536570d10d959518fc84284c54c51f1154e982b32ba4ba2a959592b256a1c7ca1c6dca2ba47ea33b56cb68d2989732b23e93d0e1a1773b4ac33915c297f3350dde4545a9152d50e692a2abbd4cd2e6426f)
(br 226
(k 7 13 0x5b499a7ea5d74484c5aecf47292b450d341146569421fd3a2435d4f5454a84ecac8db95335315d9fa7a46e96a293f52d3d1cb45c18e5434ef97887acd2143495b94efa98b4a5a66989259c8f59eeb44a91f5991f43dca4ad4b869de53d2b47d3d909d47a90f47d6647dca7794b86d94599de27b1b2570f72852da395c6d0712e8da9699c3d2a52e1a394b50d280a56434d)
(br 217
(k 7 14 0x46ca2cad4b0ef95d04728e522e42869df83242599ca869df2f1423953a25687ad54f32d0d4a90d3bc8db9533531664acb39091b7294f77a1a2d0aecfd314f6564fdd643e963be663d487a6cb6e1472ad551a98e524eb3434ef16eb44a96647dca41d1b49d1f908eb52e1a26333779d47a9ca47d0f598a2ccdde52e1b65065a56564cdde729159092b52e1a8d)
(k 8 14 0x7a9664ecacb0a970d2762765699bbc72a022749795c848784e9ea8b9592b2ce427292b7794f4fd4b868b495a7a98a961df2ba094b4f551bb859cad0d3944ebbd219d91b2bb2b087a2d0d3be57712369988b25e57771ca868f577cec879253d656aba2b5316eb446dca2cc72bd4459ca4aa76564651f2630f77896a7b074564221f4f5755124a8ad4d5b52c4ecae1a750f53965643d664651f43dde12eb317687a569d86d9487a0e43f5e46f32486ae5390d8a895394b33d486a7486c86568d))))))))))))))
(br 76
(br 128
(br 121
(k 7 11 0x18239116304b54ad1c458af4aadc8f9595a93a812948d8b58faa622c972be2eb308ba391f5b91f4094b2b09513ea32fc4a9465fdf52d8f8bf17f4b0f22bd2a5fdce2f35163519394b55e9989d306970d)
(br 133
(k 8 13 0x41cabb5c55ebeb9c5d1f1c70f11753db643d234b50e5190f53c87cf44e96abf13a5aa1ca330e041a5ca31cee469460c134b94358fe77234a33990743c31d2a43d0f6716e52ad72f16abf18ea330dbc4594695a6a638afd3dae1a663dcc5ad062e564bf57d238f8791fc8b23ec728cacad61f5d2be4f8db4349fa788b36cc734e2e35cbf292b9aaec7978c735cd38f88b31cdb38e1f4b12b8388f53e2e879073ac5294229d3a60b6e5e0ee49acca72dc4d54231c8b498eea53c8ac96e49a6a9d1d68ba1aa52d57e3953d2350e43d46971574b51f2856a5ad594d5824b91f4b53a14a792549792a51c1d8e20f594bca326abf53dd6294770ef574ec97a85c727)
(br 139
(k 7 12 0x4bc950b5998a7d2c9cd6457afc93cf64629ea2cad430ef33498acad4c725e438f23aa7502e70f52856a3d4934e98212b3349e860d23bd24a18db5c0611e526a514a4aa7aa1638a529c52b1d2e0f4790e650e72ad2855e1ea266970fdfc2b51e4194ee526a24c823c9842cce652e9e91a733d4e8b328582db095578955f91f284936b87f2bdb62861ed3)
(br 145
(k 7 12 0x3ace31426093a518579469527e6a9589e9e45092657a5a9528d8f0712a5187f2b29eabcbf719d72718e1399ad6495a6abf75c7c4a94653c51cecaf15e51a85b64f450a3e59cc36f26ab296a5098b5d11e539cd39699274e45292aa128e9371c3c5193a26d4347dca23ee554d662d48fa558e2ce9ed753921f4b958b52761ae7)
(k 8 14 0x12b50d8e69863cbcbf23c9f4b89f51945576330716e5689d528a52b45b9d8b792e9ca9b4f29f3b4ce5a31c9ca74b32b483a8d264e497579311c50d20e718b6a68e286d94958a3b59029531457a95430f0b338e1e6b8bf8394b978aba5d4bc892f0bf83a5fa720e97e34a3bd8c72ba2952f072972f25e83e3425e0ea317eb7881284a329d2eaea96d7a7851d3c8f2fcc69470f12b53d2e31e972f2de538fed7b292f11f072663fb5ce71b10d9595d1ca869673b09351e9e36c815667671d4c71d2c7296733062d154f4c5264bd6e25d032b8790d0950e61b4721e84a1ab7232274a386a064e24c81102868b759cec31d034325e5f8c51163ca0547a5cae3ee7)))))
(br 96
(br 145
(k 8 14 0x4d4539ce4112b9a9ca3948287256a323ea1a5692919a28e53e935989e44ad193ea8a39d0f42e6284a5450a3246473cae96cd21ecf8a19d47f8aa164e850b8c9da5b6c2c69db9498cd69639535b7a4e43c4c61e95cd4519b72507d43946e52093b49c5adb428dca7d4c4f26689f43c3eb94b5263354ad9c43ce56a64ab6873c954347c9ac1ef223e83a1c8fa8d7216b472044fa5449b963216a38e6b0f98d642855d1b4813a84f9b481a2971574819295d262815a83a8ca2bd6b0f20e9f4ae6a2630f2169f2d442d1b452f250cd52a2b2754d45cd35cb3d)
(br 121
(k 8 13 0xef4ac2561a98a574b0ea72a8a5a92b6728a3a96a7292b3d33477a56b38efa599a9e8ef59c77d2d3d334976b1ca4aca1b9517bd9173969e2561a5ad1c2329515ea492b157792f43d0b10e3be5e4ac556614f2f43d0b7289d12a4ec653d0b5b2c7e2f5909f328ac9f49d2623cab2658a86d1f5ca5a8bed25194c52a4644acc4ea812f286afa8790f1c695a1c989e6964c450e62a2d9d2a53c9b4ac87d9c95d2d4638c7f669432f31f23e5ec9f87cc6b242d17217731278bd2c29cd26c95e50c3e7b35)
(br 133
(k 8 13 0x2dca713d31e9224db6514a5c94b58b9252d61a25a8736e6a284a7a1a934ab5c24cfa5ca8645d2f928939e849d2d2f28d3d8fb948f8b94c48f9079692eb20653c92ad73ad075b8b94c5023644c6e71f2852d9a92d0eaa16da7c35cdba79368f86dd3c9b928930d64acd424e9edb34e7a25c50a9dc70f0d26c94222d5f263695048793e728a75e2848120f6b143350b39799a9321824d35508d698b4ce3bd9572b)
(k 8 14 0x43c27b1b43d4ee512a45966a693b2b143638a772a563bce54ae9e5ad1c52e1e72d648798e2670f778b943c3fc65ca1e53d254cd95a048796623ea1c6dca41c974553d22b4b336569324e7291b49e8e49cb32d4a18792f3bd0f95849542869170f1ce97a1f1b0950b6755090f51c1d260fa7f08b87a4c28cfa4a966758a887a36b329273a5a59a3c93966519f53adb1d62b2a28fa7920ea19a68713550a55b22863e942751de7f8a89e8ebac8d23a8da3e9e4a3a6a3aa2acd1a67595e394da3acfa872565b8cd565d63ad2b8fa554e10647915538fa871ce96b6d3a20e75d1c9788373a0e6dcac5652f759b6e529e95c3c438f21cd0d4ab5d2717))))
(br 140
(br 152
(k 6 11 0x579464ebbc40aba4acad0d28e499eaa297256886b349762b9c7784cd2bb9a4caf0b54998b3b878f512b3b8da4edb0c736e8e39cef9595a3bd3f23)
(br 160
(k 7 12 0x13a411c44e89d2889d4092491a2e41d6a56945668b571834e2e91a9463ab54e2d4ad8a8a53d5155153a6107a31d3a5a8f5294c22d4cd188f531515a48389661d19a5a8c6ba24f3d2ce9ea1c8ba4edb28dca2ce8716adb28d3d408cd2d45296a611252b811de594839ae77cec77abdb6514a6b35ce515e751)
(k 8 13 0x13ab729b4722a66a4c13f1f7587f275de838bf59ccd73c8c429c6334ad8a842a94cd2b526db1c63f8ef3950d4ebcc5368e335260b6a696646d4e71a94b190ea6b35b61c6739df2b1b7472b4e5919472dc2750aa5799845c94a1e6a548ce33f831d1748cc23ca94ad499230b2731ca6125d0d4e852b8c25cc23c95a73a46932469da89c45a93a2d4855c94a12e8ad94957a8be8ea9d0857387f24e2eb91464e9f43bd1736d0aa5b483a915b6a742d0b326d0a2cceea53c8d321ef31c72313a69cf42154a5696adb10a6295a5a93a870ca3e94a5a8a74ea8c1fc85698a5639465aa57021dc8f9de850a343897605150b53ae716d16a8a528fadb10aaea2a3be9639ece6dc8ea281)))
(br 92
(k 8 15 0x1471fcc516a459a69790f9e9ac4ad164f9debf1256396a10991b150b69a1c738c51df2b918c785a8c45887b9cd75a891a171f6988b10ab52164ad7187b4e7a1263fd8c49bd4acc2c6990f5a9ae5e0ef499ea8b2e2850ef42b1c629263fad479a1e7aa0e43e5645d2377b4d0e21ea721a779fc86bcc53c8c958f327d2b43ee30b51a0487a3646e965197e5b90fac8ef31e8e2cc5aa1d024548f90a73c3d1b79824e5627cd72f21abf12634cb5408932dd353089338a1c4fa56a3858e727e92a162d4d316a811c6b24b43fb9ece8725641eb239ecea313e3addebf91d445a9a634c5ad9d0e1ae7a1ded31263590eb59783be572342d46a10eb34cd64357e27cd734d0e5188fa747793ea3798b528dce4f45a9a68713e77afc4fa8e4731)
(br 132
(br 152
(k 6 11 0x12652b1c979ae71cac8792721687dcd425cd5e3bc49545b8a9b2f7a91b49c4995f0fab90f9db6c498c7238d739a1a5ab9c4ae9618b276d8e339ecf23)
(br 80
(k 7 12 0x23c5b1c4872e61db0aa1b8c5bc51d0d2d83a4e35e36a703ace4d7838ef95a3612e6bcf61e931026c8b72054e146752d4878ea9549b9c5b94a28a85254f52569ca1e9fa954e2dca5628c721e1ea7239ad4cd25687a5d271718a38cd339d2a3ae964ad0734ce76692b5194331441a724fa56a76dc8c8ba8627cad16ad79e8db9291f09353cbc87b8c24e1e8bb6c3c9165a8b54bb5e570b)
(br 64
(k 7 13 0x4f5ca7aa4a3bef64719a5693a7303f9471f4a91f92c8d0d0ca2cd0a4a89d2b5ca47cd74364ba909d238e62550f23c7f5aa463d53e21f3d5375221eb4c955d514aea8ba9b888524c439664eb9c21ca3ac8e72152a66c8c718eea187795a4b0ba8895a1bad2545694a15b2f1fc9f4ecf6825916a3a94a28c8736d0bd68821d4a54a93d36ca321c5aa570259545494929ca4116bad16a95a88b52768271)
(k 8 13 0x1cd1c9313a6289d3168e2b5263154b1720e50d2520ee35293b6292b22e29a570d4eb6c50d0d4a9811dc8d4394621c9528ece39e961d72b5f8c52569d6dc8cb5a46498dba1a4a95c2cb1966858953948210a9d12b2313ae729666c2c9d9ce1fc9d9192b85f64b233472a1a1ce77a175a5687712b2342d4a6696421a9d429854a9ca41309251ca86d1c56a4c59a1a12a43b8ce7b3a961d72b5fc8c24d4a4ed8a41d0d4eb6c31e3e9289795c2ce351095434c229ce342cad25686b5a9ea748593d628c542d4a4f53a16a69946c518a85a949ea1a9dec944b212b670c54a9cb432da5c55d396cb2b18a316ba3152a36ca6add4772cf44ec348259c35f3a96a9a256db430d77aa7657cac2554a6293b0d0369ca9d315b645d0b52cf4e341))))
(br 152
(k 6 9 0x2551513e4fd3559c3c45a1aaca8e27b2b46d26e70b387a564f89527de627da631d2b13f3529f0d6bc2c22c9f87a8e2570f699cf23)
(br 160
(k 6 9 0x2049eb94950956b9254ae36237174ae0e41c40cad252567292a4185e44639664953d8b857c5d1b12a51c2e56a128e5b965495ae739654963639e0e8a8535eab75ac6ba4c9792a51a961749)
(br 80
(k 7 12 0x979470d29b470ea8112b4ce1e8da4c4a9668a8b387bcc494ee83963959ea27ab719a6a475a48d34aa9469a4f2211b453347d166a512e6bbd6e21e6cd21c49a6a2150295c0c5c4a8ab0d64aa9696668a29eab727e95925546ba43d2ba492aa524d6b979470b14627c27d2a43d9d4b7190f52da628d4b7390f38c4ab9e7b23)
(k 8 13 0x18aa29ea34cf342c97590ab8bd1c51a4c8590f79cd457956698af28e0e73c8c519564345bd283edbca2ab34b336c659965859177a81f696d741c3e92ba2b9c53d4a9a92b8da2a87bcc5b95651c2e92216a33893d494b792b879fc39a471f29666adab2a9a43c59c8e7ba912a54d2bc69ca45d533944f6db2b20e446991749d1f43de68589d13a7353dcf4914671c0a04369ca8680ed74e50ca3ec348239e9224b8d394274872cdce798c70863b956d7859043b946799cf49408953153518f2521a410c72548216e0416db43992f45246799f4e351)))))))))
(br 92
(br 70
(br 144
(k 7 11 0x77a7441a92c721a3590ebb1435262e1764996f1748e7af50efa18a724cbb9ea3e24ca7274bb838bb2b6363ccad2ee173508b25d263f8bb428859e64123ec29ea9a9c53a29c77a7433a4c7f3ca94938bb2b52b859492af07176f58b849942ef38e4715)
(br 95
(k 5 6 0x24a8ac341de2e25c79a753e275de710973ad3e524e7869df31)
(br 67
(k 7 16 0x22b230da1cc972ec85d2d3d5644d8794f884ad9a8368e4329a479a286d1675b23e3ba2d0d928d95652f8ab0442cad515254550d348f228cc409f1ca466d215761ea9f6c923165352466d719c46c8ef4353a41c2cd2497c350aa1)
(br 60
(k 7 14 0x1a7253d5151672f5648592b6c9d66988f2ccd71ea21634ad9e8d72b6b21cc852c64516cb312e2991e5690b0bb88c71d74b15a919cf59a8a047592e699c624e1627c591b5354e93d26c854d5b25746d125b8a6a36d649aaba36cf6c21672f0d39193585d66a27107f408da42ce32289b0fe9f2b66a13e931fe4a45cef5652f8ab0487a5e9e9ce4d52b5261642d594f64731)
(k 8 13 0x43c69982ef0c787898cae1ae724e86a3229e1ef315f4cd494287adc4da13a6cdc561388b1ad29ca12bb31cd92c2b8a75431715a3ce1e435af0b0851b44f9c42cdd679a862e2cd1728a60bcc69c8e1e4c4c18c887b1d171ae639cc8ba1460c9e173d13a275de43d6686869d8c4e9c42de8a92a2ac11155dae260a862e1bc98a95477987727cb321e8b88595a92c714260c361631d1943d0d21af30da1a759388d35c5431713f63a9295a2e86c2cd72f)))))
(br 82
(br 145
(k 6 12 0xeb276aca7eef1a677cf432a56539a6759de5c42cee28118e77d4477cc6b22cc7126aaed844fa84699df319e9e4435354ae0e7589377a8c4fac2394ef27ea298afc55d2d27d8e859d620f474addf21)
(br 133
(k 7 13 0x34d0921f3d20e95a8c428a5a4ead214f24ad4606ba4a6b3d28cbf308813953538d849fa1e564f241d0f5193f1772b16b4958e2dd664fd265e25d0d5fd44879494d4f254495a04a8d250d979174fd2b0f3494d67aa10c7a4a1a28cad9acc44d69e5f95a14e7753c9b2fe1a2ec9f2b60e20c9f2ecad17ef316e56b5e7a1765b95ad73ce5721)
(k 8 15 0x2cc5dc854b24e9596614e5dd245393b3377c6499a56485312865f0d0a35c502214d9a893bb085393a833149dccc5197e97d266250c3c3bcf25f9491ae599e4bf9e877a74c525e9e9ac4998a792fc3ca7a5fd84e210b633d47a90a47cf56747ad5d43b88853d6c22165e15c83524c55c46c97662d867a6b13db0842d8cb31d62ccf5a58d72ce7b61538d73acef3f98a79408eb3ccef126629e4a49a67989329cf33d1a6759ae778ef3586b9de9329cf32f508ab13a851f44b9566118a81077bd51f4e98a710c725c855398a1f526a125e21722bd8a9b4c6bc6d43a791f9c904a18f54f6922b63e6b1a64b8fe12ea122d2647c4297c42d9cb74e98a790fe4eafe4317)))
(br 64
(br 144
(k 8 14 0xbb4b53d434f32da51ec2acc5c5d9cb2325a2476d5752d5a9ea8a8b51f58a20eb51ca8a9f4c5ca8b442742456b226c71aac97a1dce7990d4553d5764626c86aac43742aca1cf3159b6aba9ec5c9f91e7793f23ca8ae9595ae934b22e315cf5f10a4ed5d5a98a8ada78a4523e8a8a4a2abb3cc8fb950a214f5568c7292a1a568faec73a4c739fc8fb8d6b7d0f325a53eaee5428d741cf313ee35a88f2dc19da677c5d2362d345d90b46dca41ca793f1fb889f28c871c7433bc4fb231f3e828e7b1f146551f56a1273d126969eb4347d5b35)
(br 81
(k 7 10 0x8f26c57e371f1263fc3c8da86c71a53d666ef176539d6a1c344f91f21e8abbc998da42c354e4349f23ed2a9aef5dbcc9aa565693e47cad4ad0f699d679c2c29dde39cefb38d339ceb3beb231c9f3be7b23)
(br 60
(k 8 15 0x72a146c98a3fdbc42a5c798e391a2f5d1df27093284a1c7dae4ad4f47dd6778eb0aa9fbbe462566b95b170c149d66b190f0f18f1b7389721ea127de643c9f3acd33cc72b5e174b10e85a4a23c7b16685228b713f23b28b1d766a494f52464512eb385b951b27aa934d2d691d94a18da5a95b35b08a6a14b55086d1544d92e4f994b56084298a5a9154d2173598cf4599de27c9b136871d677acc1b54e3f926c110a5aa862e16ac12146ba3c4fab616394ad2d44298a5ad346288bb4c9753df54779cbc48d0e41d1fb191f4961621e8521e9721f4b49cc6c56c2495152d582574efa88ef9883962e4790ea71669727c1b582478f642a6c8a394d703d3296ac1546ca54531182651e6852d69a3cd0f14e4bb949f15d52c97b890b729b4ad2d66b59)
(br 67
(br 172
(k 6 10 0xceb2a9a651167d01a5947a22ab28f55a25cfac112d39ed223c676c8e73d6a208b35494e5609b45998e729174346994f436fb714c6d21670f3cdb22cce531ea2851a6799ceb5)
(k 8 13 0x5946c9834d16b351a66b863b8cef91886cd45394323738b4c2d0d24f192c693c3de7ad20e4795a34d6e47d2728b0f799955f5357390f236e73bcd716ed38b8c734e479107a25c9b29cda29e91a1a9b1ca69a9c63a850a412a2b28d92d66a1b3a157cc5a6887b8cef135435ae69c2c8497d4953587a1ae7142338faa1bcf5a0a147e2ed723ee33bc6996a5dbcc8ba3e87a1ae7c883d216699de4fd257390d79a143bd36539b4834b1ae778c716e47b5cd3858a1c2d170c52ee2e85d2c238e64f96b0f22e599df197982d48ba10da5696b357396d0c260caca734e473d12b434c76b8c7719a6136d33bcc12862e2d22d48ba10c195a8671df5ce5a45a8b44296b4d1ca699837d51de72f))
(k 8 12 0x13e47d42eb35c5d9a6ef1d677c8c8791e508bb4db9c4786ca2cb52ed3ef309f2b63e879254351f6bc2c87a3213f0f79877c66465756518aa4d343296b352baa4a6b611ea4b5677116aa18b90f15a629cc879af4b18e8518e2856a60c9e173d17d2dd59b19824254216c50d8c50bd5ce25c9b12e9f798c14c44fa1bad2a2989834d13e6387123f2226c837d24cbe9575f6d26caa2989835913e6bade1629cb30ef5595a8f0eb3be2e2ede69f0d34296aa117669a6cd72f)))))
(br 144
(k 7 12 0xad23e48d4d8da1611473a3ea4d361a9d1f45090713f1f3e88da173d2730729e9c93f1f4e9074f44fc7d5b3507993e4b9771718e45c6d3a3cd1756bd41fcc727c79a2d3a42c6b21d4248c5665ab6abb9524649d3483cd4fa1fc4fa7433a4cf2b516a3c95a266ef3acf342c75c8d3a20f574d4fb1522a5a94724c8aa1b230e73be47c518e779cb9522875c5d0b21b23be896b1c86a924b90d4d956e52d69a85)
(k 8 13 0xef18e31c8b959df4b08577afc569ea5a90b3d13e1fd0e22aef26a91a7d0d08b85a2a869ac8a9de21d3e86cbd3a0fe9f13ead13629c7f4f9b4b53c89312e5594f671ca638a777d64539566b1e44e92f2f3eb04276fa0e44fc8c45a4c5953a4dcbc4e95b3d358559f45f6726ca150e1f44f90f7789f3be6a9d5f89c9b37117e9ed742d57e9ecd6c24bc35ab47d609c44d9de26d8e29a858689b21e9d13aef13a8b16e4566a9f435e60c11c66a9f292c713b0d8590b4f4d3a4a858e7b3ab239e7a872163bd1942eb23bece31cef27e7a791364593e869debf91cc43e96a27492a2a7d13a454fa4d56a8704b48cda3057116b319a9e6962730d24ac124ab290dbedc531979171355a9eac727e7aa1)))))
(br 80
(br 70
(br 144
(br 154
(k 6 9 0xe33bc49ddf1729e9e91fd48a31a47d38880d5c7b4551693b9c8b85dc5dea46e7693bcc8b8cba7a7647e4f0b)
(k 8 14 0x1e6568922c8e34aca72ae04a0ac2a8883d8501ae9074ad91352c8c069a1df233cc79a1691e7d6b2061a107cfc8d6b2067a5c422cd30127a41cfa2569d996a49246d34ea48d8938be070a950f320e9ec5d4e34ca710d97aee1680917499171a65dc2d012366995e63a9c63a4f0a085539271717669c2f4aa522e8388b3cc24e8717b48a1b9ea245d07a08a79265bb9c73c8c2edd6739e7179ebd44e87d5d83e9eabbc68bb27672568e34349525645d27c0954a4b529cb34a49794372a2ef0a7d22e45e46f51492b4ec9398e57d5ccb176579467d12b73a468bbd4a4b34721472b24f8110dc09048bbd4a8a92cd2c895a0f6152439cf51e64acaa1a9eba906a7adc44e98275b0e54b88f556a922e3953d6d248e738528639e1a95df49588b304af86d74d315))
(br 132
(k 7 11 0x1266d574812547192fd7895c1927abb1c4aacc42a4a4ac3451883d34f54a8e7a58b34ad9b232beaea7e4bc87b8c4ab5e570b12b5b8f54990d528d311f5b92652cbca3cf4d648d0d4399a51cb728b231262bd6e918cc39a052b17)
(br 128
(k 6 11 0x8fa4685a1e48d0f73a544bd0f95acc2cd0e518718c24c472c120e87b4c87a7aaf0b2a34acd434cd66684e9a735438c115ef315ee732a9a893a2b4c814ac5c43946b2893a1f674bd354a94b0d)
(k 8 14 0xa2a6a5545487a5445d79178e285aec515319294b4f4219a92f8aa741566a2470f4a89196f4b4be2ae322e4f83ba0e95d9c95d2d2a4365e4546a4c2957192f4e9249aa1a1c7354349aa1a6ba586b9e86d4365e24a6d2e335669a49899a49c7190b35d2ca313e98cf47796610b366a45c1092b4f7522ec511840b453344ae17314a8a5a5e951a531868e487a2a214a321e46136668d351cad0f858870af669472b45879a16cd21f3d1ea4da569f8d6669e72f21d3e43c2630f4566a5347195b9c1a72b839ce4c53d87c8c43d8e35e6a35e570b4a9811cf3112a7d868f54f45b8f54994a35cbca68b68590739d0ba28fa20f4d16d0b528f37aa541dd072a8fa7aa1c4d457d1de68597183b362ed9))))
(br 82
(br 144
(k 8 17 0x49c23eb61ae53d3c8f27e8612e9f95a4e23ca73167e58d4f3d52d5265f0708b49e0e86bbc9f91e4fd8e6b8d715f2b97c6c53da6659633d49ccf44b97657c05b634c96a3e97aedae53c96d85493d44f9769ccf45db3e40c7dd62863b35c6ba9c3cb149377c5c27d764988f4d54e6999618e53d3c8f27c53c5c4fe7b1b6d91749dd624ddf2311f2552f4f8671e4cd2d48b0b7759b665a5e024bd4329c9b10b1f5d8d35691f1b669cbe5624c9f25e8f91f1be9ebb25c9788122e9e4fb4c20c72349b63cad5ae14e49b5cbb4066b0b0579e4ea358751ae163bc9b5d8bb23e97a5c93abd4ef3)
(br 128
(k 8 12 0xc7116919e68bcf4a4a5686a2e3ccd72f12640896926409cd8e15ac70f6eb4587111e38b1c97bad2e1165557b6c2c685c354934843c7a2ada50940b342a879956d216e38aec97308af4b67211642cf345ed29c95422d1e3db34d246c47abca08f68b2c8a6c1c95c3d0b0db20f674369b2320f1784a54a599a22c63a2e9712e932c825d8eb713e4b95e711ed2a15a33b1c8bad50243cf30676392f0b0b75a95f17a4838b6c9eabc9ead66a79)
(k 8 16 0x54d3f12d4acd45992b1b12e47897669494fd35a596721e59d244fcfc7990a5b92f2b97c2c1ac7a87331f0a3d50279a58a7c1d9a1e49534c52d273cb5d079e897214b8907a499c4b9ae8393d69a065f17095a2f0742d9a42e9634c5358e8bc1e7b2309da8695a7c8f13e629435388f49cbcb0aa2a0cfe0e4bd2b77a4e23cc749d2f8d85d98a515bd2d11e4ba4e1e59cdb2c68795b3f0db0a249cf4958785b90adb9792f2563f2b8590b41cd324e87d2c5bd2d878af93b6c3394e83a4e8f98ecd91895a872f0d66dcf4cd2ca5a4db9eb03850c0e1561958a5e15818f85b2570b2cd81505619ed749784596a429ac5db6e7a6155d27b613c99a810936d99a36cef97c3495a3e9ea1a2731f50d2b062c1966c8b033dc287925cbb40a562f09)))
(br 64
(br 128
(k 8 14 0x28cd33a87d7a96a3d27a4d52a553349e99a290f5168c5514a2a54f5be9850ab4519a96b14f5a685a9eb2f131629eadb15d515313d6fa9aa54314ce69b3732490ea154439467d4c48bb356a236db1b666cad8a1f44e9a42c6e7bea9b45073caefb313352b690b221ca3146592a99a5752d3e8a6aed2715d5372a553358a0927d0aa6553a693352a117b6cf5ea274551a43b9467d1eb7d0d222cfb5d13a2a8fb4d9ac842ca6d2b439a964ba75ea1cc975f54d0db653a8d699b410eb3d13d8bda495a2f655a94523e87da43992e4e9474d1d52b090555a98a7a8a30d2988d41d4a87193a574cd49ad49ebd45a38d091553126295314f53a893a12753145abd6ca34cc72746998e4badc66acc43d2aa3a68d332a9d21ea324e98ad66a79)
(br 132
(br 139
(k 6 11 0xb09d4b0a42bea9a42c95d0561b293d5068a8529646cd922cc73990a4b99af504396e7349c974e92b47d7650d474ad0f49ad44bb522c89eaecd743c2ed0f9ea1ba927a7a9669a274793d4ea95)
(k 8 15 0x2d48790f5a966930d73786bc1d1b9792b778439cc49a5a9749c8587a748d8831972b27e0e93a9c87887a4f4d1d52a42a4a4ac52ede49c3ee6274a1a14a8ac275b288516c23e0e93d8c7794e9d486764bd0f49e5abb12a928d7b38ada872f263276d90f2b67e1766bad6421ae5163f7d24a75185576a2a0ac36595c2c4bdde16abb35cad8f8b5938289269521525197458786b95af52d45a23e43ad54515b25be90f1ea5ab5c36d0a5aaeeca4f551505613d43c9ea9509d27aae53c944398e59a1a90ad4eae71461674d0f27a9d52a42ca721e9d12d83a8695aedb649d0f39e9650d0b36463a564aaca92aec51a4d9a0ea95256b53d64323))
(br 144
(br 154
(k 6 10 0x4a8a55d22aae89528c391e56a551154e92a50c1ecf493a7b1f5a9a46ba4e38e867786052a1ed6b858f9f4454955d91f49b3438c7d8d9614f62ef5)
(k 8 15 0x1234f44bc4e926695a89d34d2b0d0ef9592b7992b20cbb91c54b19ae7993d5dc5c8f8bb38eba24cbb868f32ee5a2dc96ad58a7a8b4ca8b8b2ad4e152a164790338ee591e52671954cd0961a8bb38cee939a56a5b4c0859b6954b69a436b362a47ce324c1ae541e526539dc4994ea37adf46288236acaad5152a8aea5ab509d5b8ce51c54fa5047d7a817cefb6c5425d0ac503d5a8b43992e41d17539c65862af50a38a9154b56a7d1489d10a41038b6ca35a8a38a95451a7a2a90af52c9150b4551469eb2af53c9d44acf32ec8220e9ec5c0b381208774f527349270a4693ee152a0ea49954cd0fa668a43b8550d67a938352c8bb38c7a691e56a124790b213a5920e049582d6bdb42cb358b4d))
(k 7 14 0x47c6291f43e968721e4d6ce9523ea329ab2a6b3d18a4a9464ad0d47e5e9edb4439153c94625b174a851a5515068c54568222e7928c9e9478192954a0981314ea9a87914781928b4496faa6a6a24b2b3145b4511f48d173cec6a6a163cd662568f90ee755946cd0f38b90b48c6bc5e8235c8bbce4af510e7ab1ad485a02b153d6ca0a3c28d7a2a5479bd69a17635cbc8725486a8cea7d))))
(br 52
(br 144
(br 154
(k 8 14 0x5797642cef4f49c49e9eef12342c8ba167749e9f010c22d4ee93c7c32e9691cf41ae5dd3d27838b8d3d634ee862bc9d15d5c69e958098752c8093e5dc8e7a53c4aa7ccb22eb58fe545a93e13e5ac7ec647e7647e4e50d332e25d8af2edce77c8d2747ca1a9717246a5c2e9f811766ba4e35ce3a194f50dde27c4f95e7515e958083d94f794063e7d29eb084aaec9313ea79eb3439d23838bb334a1b1e2e48e36f5)
(br 138
(k 6 9 0x176b59265bda495d74479de35d2bd48551f71b6128eada1a42d23a18aec8d0b95df445c79a2e39a38953cd0b45d6e1ea77c5c4a93f0b498308ee93bbc86b9e4675)
(k 8 13 0x32cf345c798972ee168badc8bdf45da4c57977231963792653d0d32d6e2ee46330b71c4cb858ef91dac36ada9e91725ab75ac5da4c45ce7809764fc8e9a165714056d256a4ea6fb852c2236bb2b45ba46caa745a2ec973a8c70ce4daec9713a3e866b5936274975b8b65a5844e96e2d18e53c8f47c9f5d9d67a1cc9fdec9f28761256a1d06faf51269190d18477c2aba35cbb3ce5a5856d38ad4cb45dd7479ac224ca7d0561b6847d764fd1f49965a99e8932eeba15ca8af27d2f47c959c70b1079f9174f8e397a3e932d2254c28fa4e9d13e50e5e8faeefa0d73cf522ca729d0f3a3a46e316e3ce8e3789f91aec31d0953e0e32e1671a4e9a1b691c2c4fa3ebb0ee4fa3e9315e4193f4bcaf6d8e32ec934f8e347cef9521649e94eab5)))
(br 132
(k 8 14 0x40479514be89a3ab144793ea28939288f25d6e25d4e5789712e9314e57b6e5e5844beb55d3c925669b44acef9289d42d1762887cf49da7aa5e156a1b6021b55d0b2b6d6b3da08874bc5acf5ad57662592c22bc9d628a72764a3149d24c4e926b3a1d4b1cf2f3356b0d07b1c4cbc6849cc4cd1b4b2276022465bd9d3f13d9c8b3173bc5ac369a11ebb25c4b95e6d21a65a461990b48ed67aa743156e579e4ea95)
(br 128
(k 8 14 0x9e9643c9b41b46b8cc9b15e256d8af2d64996e91b1e7a1b663d246d3c9d4668cd2486d0db2b436d253486b36723cb143a96b24d23b289d2dd392cbd4d68c73c8c12bc6095e6d176579f4a9a729d0664d9ea1aeb421c9d87a1658d4f3d62e796d84eb6c6b13a35aecab21fad21e79a581ab2a45d0baeb048b887b6d3a459842beba799ecd4698439255e4e883c8d0b15ec71eac2c5d0d15e1ad165a53925eaf2a9274e9c48ba1a7b0c29c92e46caf25c9d1e6ce53c9f4353997adefa30b231e63d96f2b0a749a465bc5d0da689d15e793a95d16e614e445d6e790e62dcc23ca72db21f4b4f66a95)
(k 8 14 0x4542176b216499c692b6eca2ba3eb6caea7ab2ad515263253a8b5a683b4910697a7a3c88590649b6c793a88f3352f29c26c39955b69327424db63c9d64a6d1c6538c74e89392f0f2571b2621f44abb0bb25e1e8b9318da4c9893b51527839278ba369d302a293f49e62209313cc2db621eef27c8d92b38cbb256938793149616db2c62da9a859e4859ae96246c724e9db6c5aa7c6393e358abd3d3b49db7811b64f96b319e83511e4984a6d0936d8934f9de550631aa2a7d66cd424d9a09749c3d6752cb6a632f5a887a4c9d29e4a0b54399b4b4be2b0d))))
(br 108
(k 7 11 0x27c3d66ab31dc4247d4c646629ea287313d66a951ce86891a6b674aa8c4f98e12eb31dc9f4390954487dad2a51849cc5093d4f34b10d5b8d338ed620e4aa1a4fb4ce34990d24e8facc49a55ce7988386633a4e2f2f)
(br 132
(br 60
(k 6 8 0x69d2d3913e1e9ae971795a551b289392d746d8de49a461cd4b2149ec9d6a3bd8b2113d208a625d5d4f6567187b21691a8dea34d8a95)
(br 44
(k 7 13 0x4f49eb2298a02db574629eb2118a4aeca92c34a894140495ad4b5bd525cc8b531642ae92b86cbc938af36a422dc6da3c87176936396615e478ce2e36d2f4f8c50da4293b6525f258694c2746d6d8b53164223d461849d43b5c9189720ea3cfad6a899f5ac9e8a4659053a5753d3691f2d73d1474d7a98a95)
(k 8 13 0x36d2322e4f9dec549424cd61045124b5d6d8db3bd466d2de4292e9689f9e87109f9e9456a5b52d4f58b211b636ca6ada5e48d175b52d62829ab64065edbb2a4b0d0d36d92649cbb918db48f7224d1742c5b65658c872761adb20e959b6a5c8f3e41ce32570b176a5c8ed612b98d76a252c5193abb25dea12e6d62a5423c85cc88f214d623cc73bd4613e8513e8725c6ba5e36f6ad2ad427e7ac59085356d2f314585b636d1e4b87743d944ec961a2dcc0ac2db48c275b6918cc5d9c691a176b2db5112e3889d25cf648d46f509736b152a29)))
(br 128
(k 8 12 0x5993eb531490921ca98a4f4aea7b219a954638874f90db28614a8a32be6a7d09728caf9acc44e4555784ccc29551bd41e98a5a89721cc51b65193d1a721438a313e874bcd4aa13e9aa1c51a5dea13b359890d1b636d4735051dc54d9ac84fa2916a4bc499aca3242c51a66b93dcacd4aa4d4b59884babca3095518cc51dadea59242979664f939b282ca439514db794f4eeba4ba4f35314aa5750b47c952d4c598965146592cb351666393f210af478f651a55ea79)
(br 96
(k 6 9 0x1212ca8a90492a2a1c73d23f6d286b6c564210483a3f212ba3ce433d9a9548aa4a12a51d9cb5aa34b4f45ae3685b6e6b310a1c2d179aa4a8a890ad565456da12785cd4b549497c566279)
(br 60
(k 5 9 0x1174545a98a8adb435db67194e498938386f24d238a8eb67c6726e2ef5)
(k 8 15 0x28c8725c7793ec5146438a34bcd447897518772cd0f1522ec09616344b961c0e54869de2589537a476d8a8956299d4f66a410da0ec6327c7a1556a34c419a8b46d9234a8bb29e0e21c9525c1d9aebb06633a9e2e2dc6f12b238abd4919ea1b65ba47956956a1bc4a9e685a2eb748e2a1bc9f176ef47e6a7d0937198a1de3093b152089338c8fa7ac523e83a2f35276abc5447d17ca89762891abc9728e2b6d2a88531ca32ec2918e599b7791354f5b691c1c1472b79a471517636c5323c711988f21c9333c5dea18431274959c6656ba38e5ab522ef51175ba8e4987b28e47151de31cf535d278387b28e3f353e8e49586d6288be0442b14cfad6b6c544acd4821c48f25c9307628ce671b1428c51b5f0335123428af4795a31d47152a93d4d4bb38c931269a8db48e7b0733e35d7649c5c79a2e91c55ea59))))))))))
(br 108
(br 82
(k 8 16 0xd74b13e599e72f11acd2baa49e62ccc7919e4959668d93f13d4f92b3510ab387895a6acd28c728d731c8220f7b10c97a96772c887a5b2f52e935124a9593f4ae0f61858f334c83cf483b346b87b69a0e9526620cb28c897035b11f6921ac83314956982d93a7ad2d5d2edae236d296d633d60f7113f799a61276bd2cf24652b41d2a3ccd341c6ba0e792567b618b82558f070956393e53b8c4ab4e468111e2566b286959e6965199a2bea4a0f1748e7a29299c6c59c3c2dc97a4a66698459ac459e4956b8cd83c5c5199a337030b18e53c8d02611029ea5e4a93d8389ec1e4612b1050272aba38c6ba4cbc9504acae0ea3336174125659897acc958d89dd654b4bd4d4f426d67494fcaccd61e1a70f9189798e53e7f5d27e9512a35d2b27cc73c8c349059adc8230cd61731)
(br 70
(k 7 12 0x1233cd6e9b25e5da7c48c919c5594a884a567a9783f9263aa54f2af08f7384fa57078589b79a8c1947143a7a97aac79a163ccf22551722cc227cc7505512884dadcab21679a8d02cd0f25f53d4254527a8c9a68226b0b3ce624d58221679a8caf0da86aace210b3d1372f14ea31964d9e5029d)
(br 64
(k 8 15 0x296871a56d22e72d64525599acf426d66519e4a5a5e518f25842ad26b2752b29ea92389b426c6b9789b2cca7438e742cf3519f443a7a58d9ab893d336c2a88e7167232e2b0c5f2a1a4cd22e4f9ca79d645b96653d3d27d8872a1c73d85519290b39d07a0b144d50ea69362ed3e1cd6642d46166710a39aa2b4929238956b23cc599c48bafa9ad268a1c61229aa712e39acc79a8cfa26cbe88a12f1748e9a43a9c4292e39aac3facd8a2cc73aac83a1679a8d9a9514b4f5961e52f4d8e73cd2f29693a1cfa3cc79cf479cbc6b92b7389779a541cdae738f5799e566236999cd2721ed341c8f88325e2e958599abcca4a325b8973d90d42b9c838731fdcf23538999cd2710e4aa5f0b13d1fd3f8ba5e939278fbcc1cd0d4a90ee755853936e713e95c2c85bcd469d)
(k 8 14 0x535411c421a41989614c49f2561cd7db8a62ab3894166a54b08f35855e5c5564bd3d2fcaf18ed6a7b191ca3692a41a090d27c6b4bd822564f89f46e6af31355b9570b98a74a087928849accab28ce21e5410f3519842ac84ae2a88f3988c44c4729192486a5698aa21938b14bd996918acee43231ed639ea248d355652f57885cc5094f90b51b052a1f5093d47917e3e9195995e51883bd4858bf9790e519f509288ab2bc2ca325134d044d44ab2e164fd2b21f3579cc43cce72633524eaf1ceab4a9312bcab9790b48ce75f89ab9cf324f0b519c4b2851d264a254a39ab053a75))))
(br 96
(br 70
(br 145
(k 8 16 0xb0aa2a0c945864b65454b0a6335352808958ce7caba7616ee33bcd38f99662c6d4cdcf4b0ef42ce74394d3c94621a87212a3202cd13bb88da75276e5b290b9282ac9b3e8e734f0239c69e0662871e4a33366a45d7d4347399657d34434fa98b94a88e3c0cd52b670e74399a3c97d4d54515e316052a0b39a8da72a1ccd26a953281e4e3254c450e6ab2c07323ac63b8c56b9c4fa2e63c1eae1c70f45c4d92a669250915a26aca793d83bd5b1f4eda615eef50d198ad6441cbea9b01434a6b952a0cb83a2e73c04565ce65de66a8ac842b4652e3994acd228caf1892b0a7022047515e6695d5e6b335b284d9666d2f2604e33535238a32819281c85231605354a84d9666d0ca2aa042bc62c0a568b3d)
(br 133
(k 7 14 0x9d27c972ecab13e4d58ead12e4d9564857631d5a41c5d95ad743cb73b15a52d6e254adb58d2268e35cd0f52c53d0d27ee6b4cd46693d2b507c1907abdacb9a964f871a569eb2d672a2547d23c83ab4862053555c7c35d665689b2ecad34925117a2a56121d66bacca33ca4c43c975988f408ad28d2a12a972d69a87f40c9d3ecb)
(br 139
(k 7 11 0x484951e66a5b9d44d5592de3e7f2b2a396e1dce72bcff1509aab5ce23c9ad0d0d5793320427cee57adc668af4acd42be9e4fa1b47a4890cd458d4ba19d75913f478faec26d0e90a7420f1921aa2c252a08335454959099a26cb32bcf293)
(k 8 15 0x12b52c83a577b1df651d6a5a574f12acb20e5eceb958ef41d2b9992b2571fa58a5a665eccbd0a4ca59b3a790fbdadc3e91eb3a9e65d1c7298e4cdde83a3f5904ea495a0e254e58d8acd94cb53e3f5b19a368fa26866c54c22890221c3ec84922bca322aad3c8d2256128b15a4ad21808ef4d44c55a55cad215d87b2bc4baccad498a34853a7115a135c2accc2a55218087332cfe146ef485764e899bbc65cc62b2715e43d2e5b897c650d19b0f16ee33f886b0a9551459e3e90cd6023bc4355e5193f1f23e2adde7d242ad0ee9b5d9354e93150d2b19aa329e8d89d99943938cb87d2d2f4862af3))))
(br 64
(br 140
(k 8 18 0x1d4b50db49c545a85d94e314a8a335adb08a954f44a927021d649a5515b69548a95d5352d4a872cb55a4556a274b521e651965a8b356e56ca254b52770a0ea4a95a7712a5693ae724efa4973a495154b48aa5a3d22b8d22a92ab44392db1b96c218e779ca872ca1ca873acf43a91522afa9528c56a2a71926dbc098559449c541d5b725396a21cf43117b190ea6a3c4561eb32baa696b1f2ad641ca7f328a31fc4fa46bb534499766046a604caad15a9d13a55ac839703659e83cf02190bb22e546d9432ceb239ecf7d5352b452669da3e6590f1273b32db63be464f51551421c7949a55cf310db8a96a72886a5a870a35b8e324db691d94b50ee49c975a21cdb12e2ece329cee275ce36d2619ac8f32ec29256879e6450ee49d348a9d52a7d)
(br 152
(k 7 13 0x9d65a7632d3b4245a976691e5270f3bc27676498d749d971b2b243c699d8c743cd74989f51525126b52ae3e0a34b94f0f47c5aa8b2765c2c297351de923bc59c3e7614e4fc3d9656573095acc3e3ef313b879de18f0b8fc8c10e95538691e52616643a9cbb26a2d4d23ca4e1e334b5514a2a561212a7323693ad40ea76b7d3e2ae7)
(br 164
(k 8 13 0xb54975a909355352a7d13526a7d4ad140c245c8a7747d7671b344a855b68799dc4ab9c3a92acb12a55ac92f484738ee871961dcbb4b936db26a953e8658ee874bcdb2fa2b66a95a283b9ce8faec8f9fce3669246b69620f1731c8bbbeb214e56c7c5ab5c8f9e9252d4a296a92a1e5e9093d39c4fbccd64951515992a8b7d125569145b75a9e887a2eadacd95b627cab669a4254658ca350ca4a96a45165454ca5a9a41147592849dc4759aa2a55ac8d2a4eb5196739b6938d3650e73aacb15b68a332c5986d22917b28e732e6aa72fa196ca1e697456e2569fc4d52a93a2859b8d1524d9a79)
(br 56
(k 8 12 0x16d1f4c2a1ab5394a5947350ee21287a59095187513a85ad4e5127256d8e52cb6d43485c965fad0349fc9d5a8de9f66b210655153583851d954526a328a35ae156d8f835cbc49b6c3ba1c3be12a392d646589388ead22ecba189b32cd624c3baed1e15a559ac55a1c65a8e3e16a92b6c425596d8d63959cf46153d9a907248bb1ce3b9264527a750cb9ea3e86d36120559d4f509a289332c451ca492a8bb124fa95)
(k 8 16 0x10d23e36e1bad1e46dcf46688f9e53d32d14669853e822afb074ad3da2a54248ca168d22569d38cfab529aa290d3eb9442cfa3c93f505455459a16b659ec9477a4a9ea0e21f233cc87aece31ae87c2c29ce342c9edc4ad9aa4a5a9a448cf35d9c6779d90b27b2713a53c1c25c9f4ea46859e70f10e909592b275859212553b176589ea1b0f286518955dc1c4ad4f6ba1e5660f0b21e83c8c594cb2b67a4f5b690865c252a3cc5d263bc4aa6a5ac1c62d6750cb3b2cf65a4551750c5bd3f8d96735cb3879654d5598bcf4274b38789d2ce468bc943362a8b96d1f4cd87cac66a7aac8ab29d0e51cbb4ae42b18954943e92a754ec1dcf61)))))
(br 58
(br 74
(br 138
(k 6 9 0x9332cc3310c2ae851be866984311cc641b67d4c5517392b0fead29d9629c9f3b924ac927545b90c2bcd259a21ecb39caf24e6279)
(br 154
(k 7 12 0x101287795853d2c24115936d4bb590ba88f31b6579c7722bc4e94e6118cc4cd0ee5872aae8a1de46755f011976152480ac2ae906b24054341c5ba966de0480877bc907b0a93593e8a7c7d4320e85d848fd259a2f69193e65c3d1b05b8f9970b9892496845a49173cc79ee52d1e7490c9496690b46c8de7485d266279)
(k 8 15 0x15d4f52d2c280944b69045f53d80b34dc90fb5aa3312b26d8aea9b6748646101b3af37b32c9f2f323cf848ce31f50c56cc7721cc9f32c8f9970b28683c8ed7090611c51e399c623c7338c73190cb258c7486466d873b1ca19232de3f1723e47d5f2136f3e4c4cfe75816e44670290a832d16e919b74d08298df4324fc85b1c65b6d21b58410e31f4646dcc6a24933a6742f33d4665ace866b26e59a2b4bee76627908ca86cb09245eba46543ca866b246d1f48cb5cf54d9892d14e47d17578a796924fae5)))
(br 78
(k 8 14 0x28d2f07d32db629e5e1c472310d20db3e92432c7d6d9a46d8db8bd66ca1b64909722c964c6a623ca79e9a64a33a23eda566cadb28e2b492c2a49a958549208539a449929b41b48b15b232ddde638564334c4ca8f11e7120e11f073bd6e3bd767d6d8ef27cc71768b35825d6e5d9f4ad2765b095aecfae712e93b2c5691742e9e958d74b1de5391e568ad1164f9df072d9678f96752dce65a1c921b651af238d64639de32db632d47311ccd43e8e21a559107349f66a41c51cae2b21)
(k 8 15 0x55a3c5b8394fa59c3c59c550b6d86990895a0f0b16641c550e9704b9f4d293166478ee2cc77288651dcd222e91c049193d96a770b38a7c84a8c45826a2ab34988cb95212cc49a3d3e23d46790d2ac83adaae2a4a42233592f2809a57109f248f21248223c91a7c93349b419ab6825b61bc93012dbacd26ca1a47908f27db624c134908f24cd23cc862a23f7f1b65d9dd53262848ef27cd24bee2451264f823db64f9a70242d17aca63491c63f8e349893595815448bd7549a58e63bd175d9b64a0a5a7c9338d646d93f3133421680d6531216672169095c77c9d1e56c711dd261fc8f24d3e6902beb2db262aca1c8bb3466c851e52c8ab6c98b3466c853e491464f89f348a4a7d9a2028fa7c96a3e57a3ca3ac88f28c47de69f989e66aad)))
(br 78
(k 8 14 0x2475349c32c9b4593e6395349ddf4b2d231ca5a2aefa98ef93d6492a922469f9acf4195019aa4a8a9254549ea769699576389354951520e4d656b526a4ee4a8aaecfa45d4727a92a6283c3c8ba0f2b2ca4066a41e7696add3610f4d8cad750d311ec930579a8bb1ce4a32a2a8f56b6c93ab21f49b10787a564fad43dab447aedb63bc5da2c73b1e965243296a8f9238394b85cd67a6b1b626d3d564beaca93d268a26d6a2ed4b25cef27d0d929714362b2f11fa58e626c7d4b8ad939595c4ad2b2552d66a22d0d4ad2754e2b21)
(k 8 14 0x14950c439b622e8f24d9a4510b6da424392336d214d93e4c44f4846ba1d26e511e48d364993e404e342c9b27c83a866ba62936d89327d9a47ccd90cd48b9b64f838c7349b6c9f2289372c9414e8312785a2a7f4f83fcd4e51b64fa2e1fdcb6321d21072cd58f0b47893a2ae30b6859843d9ac65a5a7f4d9e44f87727d26710718c73fa6c10c619a8ee9086393c773fa5c41a5636d4b4be1e933e87f1163f9c69b1314d86a3ea4cf2b5)))))
(br 90
(k 8 15 0x27c5195b1f1c72d16e5258e27caba3dae25447b1c9f839dc8f98e55cb3a4a56f50b793a3e83a1ecb21e83a4c7188727d2b4d60e1c693878eb8f84a9dc83a4d8f2311e47c9332e0e292772664f696f547dae1dda7170939e89724c9d0599ecab1fd3a499ae5e1dc7d274849eaab1091653a499ae424b496914485ea98df496cd52a26a9516693274f20ce7d3d44593a29143afa0f09109a5ab241e5e491e50e15d330aea4c353512349e9e8fa5f2151b9c96856d24c50a55b93e838f8976585b93e4bc5d1f7a847c5d2117693c7dcef3)
(br 86
(k 7 12 0x45adcc727c27cb78fc5c8fb2ca293a5188f47da70f13a47ca723da623c4f9458fa8627d1f0b25b2363c1c4599a31e46e304fd9d43116518935da3e0e23cb746c51977079796728b311268f2ce1e25f432cc5d9168f8bb6c4863e8b8699764ec7d6e34c8fa4e9d28d3ef310ea5a4e47cb190f235d86da3c9522d4f12b236394347c61246bb2468794f8fd2ca1a3f274e91f21edb31c47d273ccd546e7)
(br 78
(br 147
(k 5 9 0x2766947d2d21e3f93ecb19696c8c27d971711747e6a47e42f32322ce7aa78a298b2f1fd36e7)
(k 8 14 0x1f52b32d0723663a6c33996a70db878db8d98ea51ceab062b4879bd53590865c84b2a325e16c678d98e6987b21ca72cc97a961e1bd2f47c4ac3d4661090a9c871fd96388a73d83ca9c87acc909f56e4cd0f51879c7c65c3c8da1e69c5c53c1c99a1e21e591e546e7b79cc3989b22c615291f5594645d0f47d4e47d3e1ea49a5a672467b28d8e23ea30f651a9c97a3eab73d2c23f173d49b3c879c5e421ec969c5b619c3d9a486b9c47e2e1fd1f909b6cb5388f89f210f69521d564d49511743d1f6590f339e43f8ce38b6d6612121e0e8f9f439cf245db6b325e41ce787a6d6e9720e9688ca129520e3e41c90d24539372d13e91c7cd24ad21394d49234850d4f6b284a5495a9f451218394b95937357383ec1c38c7c2ca0c38a6d26bb))
(k 8 16 0x24d1f15651bd4598f228cbb24e3669d148b91f45deab285bc5cb3a2a341ae798588daaf1727696c3db64bd2747dd645c42d2f0f47d2723e93bad1648490d2427e0e93a1f2d2929696c839176b9dd1f5d91f19c7129283a3c46e9646c77ab91b19c8b155211e6922968f50e5adb12ea58479a69241e3f1707996a3f23638eb32c51d2f8d8bb83a1edb18f231ae8fbcd461454f91747b2c63a0e23e2e7710622c7f479a447c7d9aa513e34ccd398539dd2e124593f8f221690a5c8b077ccad253642cd0eb4590b484774b9e54ac5))))))))))
(br 109
(br 88
(br 87
(br 101
(k 7 12 0x13709513b154851995850cad399bbdc8aa1b2728e2843795695276569f86793c6c28d3da7a8a48c54a4e399a437ce49d3d89cd3c79d7449e9eae9f498a6e9ead46f15b4e5c691c96ae2756b28b2513b48cd25bd7498a6f338a8aea67312634f13f450fb3b95c3c2b68f285e63354f516863d55953c99a47453b846d3f43e4679a3ca1273439e8afa9eb3ab7234cc2768e9cd0e4f17)
(br 105
(k 7 11 0x145284a2a5492a2e4c9424abbc295674344bd0e9e5e492d9d43a293755e62bf1de9795751c5a933378793d8ba6c335365f899778869434f17e2c943458b82556a4cc3d179b9dc8da7e28a6b50ca14362e9b91746e5ea7)
(br 95
(k 8 17 0x8acdd194f6baa0c8ca1cad2f27aa1c6c55d2a72a6ab6ab245d4a22e8da3259b388bbcc91a57571ed2f868abc3c9ba8f2346c4fde64fe46496371747846e8f531dcfa4bc9ec5c4bc651ba1d3c8c890aae99aeca1a5e2e4f49ed9ca39766b22e92a3c7d1175dd0e3650c9baec50647478abd45beba99a5697895b9d3f14a5acbe362567aa5453a94b58c91b4bd2b8a9370733cc9348eae959a4aba568aa761f3120255e564f68e48d2b8c95b59c919ac7d2ce2ee4a8f50e2e464c5acf2b2573150e2a4ac255323ea2e48d3192d5c95a3298c561f4511b50ca94587d4cd174a92e4e9ca43515157a1c5ca1c6e8e50d0d9c91555e1f27)
(br 93
(k 8 12 0x43d163791b92a2487a66952a63ba4e49d1649d2a7d0d645e8645e1a2871b49c45ccc1ae87174a94246c2ae3753156771c65593b273ebbc256328788ac9d0f45dde2335348cef43c99a47173bcdc28686914a19284a9ac778b8de24ce321e46dde71d4c4f8291a52a19c7b4e9dcfb2b0f74dc1d6ba99c3d1611b4494238974a19d49d9290f25e3acef43e6f5321e77a6e773e891d3c3d4e599cdc515ca9ed0e2e8f)
(br 96
(k 7 12 0x1fc2e9a46d22aa18d622a5d0da494661a7110f93a8a9a90d45e4a8a9e487a2a4551b28b0f3581a48b35494e51615053534ad61a45ce322ea2cac86bbe868913621e9b3bd461def3a98f31c70f9384ae2a928ea9911579a029b22cee7d2da46c4ba4f0d45eae1f48ca37315168250d378a96d1f5310fa98a874595a5445e1e19d0f3e88bb948da2f350e725454ea5b48bd5d414552a8f)
(k 8 16 0x9911c6b50c3a94b0d0b23591ba18752952186b8c5a90d4ccac1fc6d4c86b50c1256b0d4488aa65171bc37a7c45eae8aa2c869fc4c9ecea38c7311243ea62d5354564f0d3ca6c12b71bbd462372b3cc959c64ad370fa98ab21ee3939f492a6a52a028d8b51bc7d4061e4f62ea11c638ece2392b38cd638d2b8691b43d0126f175092709f1d9c6ef21f3713e26e7338cab4ccacfa264208527523238c734c9f42e96e22e73339e5367722e8d92346d173a90d4567221a8ddbc6b4ec8dc86560cea551602a72368b91b45cce29f1b4549ec5de64543bc5e7245c8ba42f522ea55160209392a2e3ed5c3e9ec9bc561e8f))))))
(br 82
(br 101
(k 8 16 0x12745c4fc1c4593f5385f43cee4f9e4458ee43d17479cc1f67e4c61e4482bc3d2a216f726e1ee9bcc6ba3ea664c54592c3c46e8b174793349c47c6d7e41c4ecfa4c53b4f5170f233274faa4a7a7e4353187849cc446d13275f90f08b34a32f72fcee46cf34ad3953ad426692c3d1e4ad074fa8c5b97e4793e46c43525153354f4d25353d496b70f988ab93e95ab70f13f079d84f9a55b93933494879ee93c2c7ba4f1b13e5fc1c5b97e47c5e8a9d)
(br 98
(k 6 10 0x1e441e8a75a6222f45b29454c4ebaba4c53931698971de8b75a8483a9eaea8299907928a93e87925d4f3b24e6992e519274ed532d)
(br 102
(k 7 13 0xa48111e6916e4f94e891162b4674d8674b9e40f70745a4a2989b27cef3b87b9de7b3f8568793dc1cb549422cf3174b875a4e49cef4bcd2830f2891164b8fe7b5389f22e4b8fea747a8423c86bbd1721b0f348a74486743c75bbc4bc5c19e5e77a168da1e8bd5c8da1e8bd94f293107a7aba41cb1a6f0f5a945a0931466663bd1b46450c1e4a0973be5e93c351946c50c1d4f3b)
(k 8 14 0x1124197c41bbca10ef41cec83a6f2d28a16b5f2f9274ee5e4c53b8785f4bc95c3d6e2548b20455275de7725a3d65624f1b1d75124e8b779fc3f95d5043fad4a916aa0a74fa3bd0f99883bd49322424e7b839dea145907515314ee4a9f236a0a6692861205168b93326b2545d5a1de87a2d174a92f49c97c1d0f45d2509243cd28b41a5c9288ba3c9b27e662371727d7627d6a1278bb95511255496b3f0e253a2e99a4b1b1e52e41c99c6c9ac2c1f48f2792faba83174e827a829d22e1df1b43e6245e8a22e9d93d5cee2d492a7446d764ed145a8694e8f3314988ba5c85ccc97a0f1b16a9994e5baa2eb141549764ed142a53614ee350d2e4ec9e5abf1392d883adcb35092628692a7aa127a8ccb68a14f6f50cc0aae93988ef4651b43e76d3))))
(br 122
(br 95
(k 8 15 0x22c9929c9888ba1ad54109724ce22d53225cf22cea1a62b526241e86719568b0fe3ba5d2a5f1324f835a2c791fd3a0f69ac6d2a1e45ac6c7fb78b510b4ea2c5053a5a9fceba58a3c6d0b1571ed5ba196723743a7c5c91906498b5a1c1d7642c5f09fd0e2e4ce1628f434ce374f10699bad2e2649723623a869512a4bb8c4593e4cd2e3fa741fcdeab939a422c9313f674c48f388b53c8973a82ce4f1b4550716db388347967174a89fa5e93c6c22cd6b391f0706b2cc8fab88f2782d1cb65a0c5c798e24a8ea3cc553a730731fd6a3948f1cd1622e85a2c85ccd274e933286e528699d1d014ba6c2ace314f41d1c8dbcc93a7d5245d271153ad1c4ce2a9f236f34e893a7c96a4aa6d1c8dbcd6a2ace3236731568b0ce20ce29d1278aa0e85a7c45a4a9323d767d)
(br 93
(k 8 17 0xb30929febe2753ea7cac24c67d6754d212435147c6e9e53d1b48d66153a0a3c54d474951f1b11f3b48e86296858b38ca434f27e56f71314565624a99cecb68973da565ad51abd3e36ef1334b58511e952a63223d2b48e2a1415ba3e17372da1ccf6256822a74f8d93728241d0cb38a8b385c9c479af2788f3d87fab9236bc546876d2467b286a8a6f5729e4fdad1653c274933e92a9f27aa38aba19fd6a48cef4ac919de95a54516477116a5693a3ec86820e647863712a2abcd43eaa64b0712e1434bd3c20c894b8ef2777849a66ef1dc3ea0c4baccde4ad432dc97236ef3f9074dc4b8a948772296551f70a9bd3ca7a6eeb15a8d9669b923839cd1f17)
(br 101
(k 7 12 0x11227cfa41d028b1479a88f409e483a4e7f11623cf227d0223d124dd1726ca7915478fe8b1e695a249f3e9473cd2b4aaa41e6b71fd0614f3f20e799067fa388da7f3150e56b50b33b813d164dade7e256f716ab73f93745d1e49d3e9d1419fa664fe468d92b7ba6e13e7d59e0e27e4ea3)
(k 8 15 0x404ad0a3b5a2c7d2d517169d8a629902ad167d3488f08f2e9347511b519f53209a5a4ba990fe23d3245a2e7508b4f9f4b3711121648b23c53883a0c6f1cd1e6924aac9892037da2aca7911e89269592b3252568b92b8dd944ad5914783d864a46eca5ecab51d65a291448d578090742d3e7991ba389f95d34faa908b505de9384f88c5722cb5505ee4ad6e28cab256b78d8a326c598ad4dbdc22d254da6e28e56b7859371163ed3c3e943418a32ae56a3ad43eab254c960e24e9b12eb30ee93aae2e81286b0b1a4cd6956551506fa284458fe23cb222cd27529e4feb2a8a82810ba287955e4ea89b684496b9509b2ae2e1128f2cd4e759ec84b895a95a8e286ad4ac47d1e361c69f13ead29f2b858b1a56b8a42ad302b8d1e2f35))))
(br 117
(br 80
(k 6 11 0xb52554513e46d2ea2b340a73352f07808ef418a779893c352127b179c8a722e8da5e56c522e5a8b54cc47c5d2a2568abb)
(br 150
(k 6 9 0x53adcb320e23c9fc0a9627e4ec116e27ab7a59479389ec5e7228f6d565454bb14a3a6ea592f4dd2e93a72bf10623cb639c52255452d632465262fc8ba3c4ba0cd2bb)
(k 8 16 0x11e449747d236952621ccda104694c4ea4348f4a9473ea2c44834c3531458fab5116a78b545545a0a664ca749cb264cc99be83c8fa9b5a9314f49995d91c04a7a0c93d1c8bce516256b3256734cc834bb1420e9e59ab6a1a0e0a34cc045995651a0d4723283a7c9e28a9f51eda50d3d46d1741eae1caa2a0c9fa08832cc9f95b04a790d41c9ad0d3e26f0d46d07a393d9c89b25c9f95b341fd7e13e7d838811f5661f51741aec6999a5d866a9c978b8a3a56c52edde20295b14c12ee0e2d48b25c599464fb04cd10683aedce26f1534c8ba0ec10a723c978b9de83b1486a2e83aeeca22d5123685a2ecd3044b93ed320ebe99aa8aeeae932322aca7628a1d8d214dd9a20d761f48f13e55d0c53906d313ec113753b148caecd213eb320ca7a869ba3cef26e938ef4dd27629a6a72d88f3bc29d8a5dc1d273b)))
(br 102
(br 157
(k 7 12 0x10d46451d1e9fc6d370b78dcbc97897286ad126bb8d8a951632ef12b58d37929334de6a2b2a0cbd6a0a74fcad430adb1a56a3cde2a4c54f50e36f704da7e1a8cc9cca8baa78a92050d1dc4fb2c8a28e809174a4344bece869432527e97ad56bb19632024b8b55dd5d279bc1c56eae28e564dc9ea635d4c8699323eb1455cd3d2a6e59cd69e16783454d399895ab683d8cacac298cdd6b0f)
(br 80
(k 8 14 0x11716b83a1e8bd8c778a6c060e2ae6f878774f62f4f21f310a2a1a2f2717691a367ba2e1fc87a7ca70ee379072f936f7b182661a8dbdc4fc1d172569ba7b0fa783ca42814364e46d0f98ad48089a29d4145cda43d17b8aba0de939346d40d14979653f90d43d074f91747917538b8d443be368bd75a521a40b4a5d10f27f17b8a1b9521aaeae26285b4dd6b65a785918b9557481a287943485a1fad98c9483a2e4adce1e59649d914f531ab90f45ca8ae21ad3c1acc64a24a606f243e7b4f21f3149caa1363fbdc4e60e1fe1e8bd3c87cc4b2c9d6b35)
(br 73
(k 8 15 0x2d5154c485d647791742dcf451378a90d21a8ba1725aca624ad43a2e7c29c9f1bc9a966339768f7ba2e26e9f0ce51a3e1e4351b2d54521b1532d6513e47c3d1714e4f976e72fd8c8b87d2661e45c86c3d6a15ce30db7126223f5ab2d743ca163be368ba047993ea9073cc4f24c82eb14b544c364a2021e49998d74812a471902c515325a288f42d1711247c366b4f29eaca8a5a8b54d61a494b54d62e58cb315b378a88185917698990de5a8fa9f0f2ef39c55cef3c82b72545eae779e48933a3e1e05a43d17479027911e993fa6c1f486a2a8da3dee1fc4db9c1f4f29f25c7390d56eae455359ba3e1e1f46b1365da3e2e73)
(br 101
(k 7 12 0x7f0fe792469aa421fd523c9f4515ee3fa04a30ee3785f1be9e102b729e7e434813fa2c459431f5365196750c7d53a249b8a3838999bc3c8819f9f61e29c7d93a7c8d9474cd377b90d4dc9b8df4f09b1846f3c902448772249b3ec948acce1e1e74f2669b27a4d9ce2e8f)
(br 59
(k 8 14 0x9b316b193693b8c9589bb19c6732364aca7b19c68313626c3bcdade1ccfaacd4c97a1e85a364de4ea30e64dec6a7a4f330fa43e6220e7da294b42eb21c683d6487cc48ba0f45398790839e521bc93342ec280d648a8b587cc42661e83a2e85d153626e95a2a8da16f741c47c5c514b74d8378fb252d53e1cc9945d1f0fb183726c8ba0e1f61ec52c699ad4988a22ce2e3eab32521e62931aeae34521e838b385a2f35a787922e83b056346e4f57)
(k 8 16 0x85a2f3f4cd2746cca94f506feb494193df4d2a4e604429c92b5c72a58d3153c4faaf273a93153d5928327bed744ad43b1a4ea7933224791f7725a487d4f034d11753c87a8fa53a9635652753f2aa6cf450d0db18b78fb0f45e9e4364e21e8dd8c87d3d592732762d948b93749cbecc6824dd2b99c544592e28d1214f83a7cfa22c97224a3538991fc95a1e89112458fe7921e959f536b511e288bb27cfa8ba8614613757a9eb499a96a8e5487a7365ac85687916eb45d98c94a1a1a9e88323c51a7aa7143caafe9ed5c4bcae9e2e2ad9564d0fa54e06622aca7e6515143c5ac64f69e23cb72b53757272a7ac886d951555e4f35152458fe2a4d2455250734da2c4d9fc2ca3d320ba8f14f5393645136c53c82c91443d3e4c68e95aa4989314ad25d4d7571263353e83ea862ae62451564db150345))))))
(br 147
(k 7 13 0xa7ad70f45d0728627e1a59d0d1f4b33bcec4a8691dd2e41d3f2d0a75a9ca4b89ea6ea1ad44c4ce4c532a925dce27ca716aa0b9c4b946779d8c121a4aa8eb514ea928c87a5e5a50b14878e73b887a756e538e729cfe0faa94fb2c7296a4e887cc460c34ab1cc98a75964e448cf6ab93b0f51ca1a5e5abf)
(k 8 14 0x1357b92f0d4548a9164bc1c595358691f0f121455ee8391555d2b879dc55e1f2d086a7c8f7b88f87a4c28e0e53d1512f2b87b1428e0e53c8f7b91516b574ae1ecb2864556a26e9f879ded32965b9de1f56f1c659d2c978790f8a91942d1522b570991fc9f23eaf0f49892a6a8abdcef1355acb5aba2a95c3e761524ba46e70a5b049729a9ead449a76a9ab8938a89ea9ab51f533266570f628a312b4ce3227ea7cacad85bdcb711e1fc8aa56e726ab75a895a2ae70ba3ea3c22cfa9f549461fc8aadc8f4ec3d9616b3b16a93284ef12627cef9d9430f6984a95248d335a92b4553b0f39c13b3787a4d7f31)))))))
(br 76
(br 96
(br 132
(k 8 13 0x21a9325f3b0eab4ab29ec94b8d141746518a759ea1a9512b07b42e566bd748a18a929961a42c7b4aea49793e5596a27a75286b513f2527a83a8695738752544f87d95aaca1a1aa321ab59d90d1d4b55148793e43c94a1a1a955790d2ac87abc879aea349a244f559368611ad528686d3a857aa41289f2eab245a292d25f3b628a930aa98f64fe04a2b2b9d4b52b012ba35d57499414f55d9d82e8eb0142c933152a2544ab9c4b92673d5c3292aafa28755f44fd754519b699293d2556b31125074ea3330114324ceb2536843974b58690b1b480a1e3ed3435c9f39a9627e4e5d0b59cd27629d52aa1)
(br 102
(k 8 19 0x5c48690254a936d13e55cee9d926189025490f46d17a4d94a4d3455946452e21dd79526ca1170d34847adcf22cb494093451b2ab68895e487d26ca1dcb2d269a7d119a4917b882dae3491a47926281268b2d2483a62813e931217a90848b450933ecd4408fa14f5661e6b93e353995c462a494954d94479c65595b3ecd44a2a4a32bd2b15e51b5c579470f27c8b250831dc8f11e6908a79292812249a146770ee49a6c5195683224ba2bca30a333d1c49a0c4ee1a26e62a1bcc45cba54c559dca3b2cac44927353ec542867a86840a8c3cabc8a2bc1509471824ea72a6dbe88be05492848da1f9525745a690743c451ed0b1129f9aa5429e3b3ac671f5ce4ec8aa6b493484fc54ee24c8ab9c8d8e671ced462244d4fae31cc4ed5b87a3d5e22ec5171204fb1512b3ecd55675)
(br 147
(k 8 15 0x835f92eb527c629ca3aadc8a9ca4f917559153943cb147d5b93741d0d4c56a9b16a5b9caa39e64fbac3156e5a8bf4fa1c6392e4f9d64391543c5a9570d4dcec4c53e8da1e8b9632cca9cc5378588cadc9f28d124f5374e84fa8f311cb37758b1a7ce543d0ee7133b68a32ccf6594e5a0889275ce16a59db5419d8b34350f41eae0fa3be368ba1a83d244fcec8da2e83d5dd62d439e1e79a8cb32629f4388bb14729fc87a2e839c62d4ff5710f629ef3b4d9dc3aa9a56545d894960daf1ed6dc0a821d49bea4a0d26164349a90dd48eb79147c0a83494ecb451487cc6924c61a26a6926b315a9311f52a20e7331c3b91283baceaa10e754d2f29f57879473961a8d8e5255233bcf3434a28d6a39357792f0f13677c5c3a9e71b4483eb94b51d49546d171ca4fc35ee50d311dea1d1c4ee1a98a6f0f26ea1a7e2aaf)
(br 87
(k 8 14 0x93075168fa98c646b849e069e39d2facc5c23d0138cea449271b2328b90d3583bc5d1b21a8d9ae024351746c4f64646d475d4491b45d264f1454c656999de798959192f4cd3b3bcf348e1a35c98a8b2b12b018d81d47f24cd23ed3d5912a3f927458b9cc43d1b8086b4651b7189523735395253f9251748da5526a925e9588924ca2b8c8f8794f2da394fb3b4c61a1d4b50cb45153252a6a2a63358d9435162e9718b113672ce5692a8648d4725ef327d0f9d83137355d3b97bcc4ee5f0f2d699cac18e754aa7e6315)
(br 77
(k 8 13 0x43c5d1ca7d27cb721e8ba0e86ad4628fe21ec51ac7f34cb47b8fe809dcbea1e929669322e8796a92a843090d72aa63147f10762a03573b87352e5a2d52550895c3463c2c3bc5d0749bac9b8a3918938c8c72df6d1f61a41c7724e2a53c2848934ab2b54ce1f3b10d4550b2177f258c2a99159d90f4547b98e7794b8790f8ad5c8790f455ee809c73b3b9194543d8b318eb597c3d0b4990f4944ae1687ad54331)
(br 117
(k 8 17 0x73aa63da16411425596a6923285cc4aba2e57dee51d17c1d148393f46d57bc90b3148924c7fa78e5516828b931104509265f2daa2a62870895a8ea6930dbc4bc95a468dd3ea20fe7d5665a4bd59a292f45e6641d0b45eae246a2a5a99c6441e9e2ceaf1b0fe39501a793f0b11e59c5f0229e83b9c6292a5aa84478fe6393e559a46b9ca4193e7724ede730a10a3628d650967814c56d3a886aaca32ccca24c7719c37a7e979dea31fcfa1ed0b114652365245aea62e692168c87728c8cb9752ca9f56d21692a6b31d6839a5f451ce86a168ccc4399f52a24c92a62a49270b15651c1d17acd749da5a31d264cd2b48e1a26eabdcc891ce5b9af4f2fe1639449956599dca2da62f4b26e2acc78da0e8b91948cf72a62ad16c512a7f275ce41d199d88f25526a9)
(k 8 15 0x39a2c8da0c418e67f133458febf266b313341d163fa7c3991e418fa5a90f46566971120c30f46d3aa321e9aa4a4b98e106c715944a5d6a4f4b539439886a39d56e52d574cd0d41d3e21e5b5318dadc972664ba0e9f7389731c9f9d9a43996a4fa0228c9f448399b4814e87343d4b4cca7adaac91b98ad497ada46d0f3d88795a82a327c8093ab3a491b43c87ab298ad49f21e8da02b3ab898ad44f931b6a56a0a8cb39d9dc45d0dbca322368b9d54da4853d524bc3d0716e519671b8089713eb6907ac9a4a2ab24d8588ba1b794049aa8b494ecb44a92e3cd0d0be3fc1cb69534be563dc3d4613af725d66930312558a1d49580912524b51d43a8fa310ea6d0ea5acd495a56164bca2c6c3ec960e13130dbd4b08b9aa5e1e6047d5162ea1)))))))
(br 128
(br 98
(k 8 15 0x4ad231caa99473f51c466561cea9aca9cd664653c55d6f5985cdd2f14616e54d3e361e4a98cc1c5381cdd6b72ad164b81f54ca7ada73d253b11b42ea72d1ca42ea6935497f54ca7d253b4b455a4c5b956774e90f51b5c2861691a3613b0b43d1b6bcc45396643d0732a4bd07b28eb57428539667728d531075594e59d955749859c3c51c1e7628e4b9dd5328e5a25ca310aa710aab50c24738fe8ba1e48ca12aca735c3c8fe39c243ccc58e0eea72cda64cc47bacc72fd1648d0b12659a470f25a4292c8b9574ae1ee520e2f90b41d164261e9dd4d524b45396677285469b131398eb4583b9642ca92eb4b9460eea9d2c734e48b0ee9728cf24ec43ea651a4c4b49631ea6695488111687a4d490813b91b43ea651cb497ced3aa5)
(br 95
(k 8 15 0x11b7197b2aecf651ea2ed1422afa29e9a12ef538c849aca7b284b54d3d2163d9ce96984e329e8a65087d4d3d32cd422dce46dea96909718a0abcfe4c54e951ea0fef5a986b2ce7a8508b548874b84b10f4ba727728a98cf55ead0613f898d2d393c90a26a3cce43ba7a85579530ea3c90aaf1e699bad2e4b430b8c8d8f516e9212d3d5790f9693d429ac1a5ea9695e429fd52a51379e8a9ca859526fa164ea3d50a524bf91b43cee39cc37d15242e542c8af54d368a0953d5048694587d4c25e2e226362261e86cbc2cc30aa733a492648d0d96c2d4a4e53d54c4ce9249a5b0b27e6a9d)
(k 8 15 0x614e4a111e39d2a2372d2bcd6538a5254fea92123c95253c893088dd9c7d236e529b4513f353990f9ca748c93d8b83dd6d2b87a360f2691f4852544d8af4794348d4ea526aa914a9aa75d6236ab22e8da16a726a4aaa5ae13dae86d1e5028693a7530a53453cb552950a75788f435260e659204611e54229e5aa5848e5254eb10f2552d54b5c87a36af1529a90243d2b3491b45d2b43c95d94f646ea64ae8245d1b2570f9784990aa927ea7142ad85a968a24cad2845690f42d2b450a185cd49192f878a124e1625e36a598b1c5395e2bd5a4e884a14950f28593e7515ead11253a6247a756e1370f45d66d3)))
(br 132
(br 152
(k 7 12 0x5ac2c23dea57a749ea9a5292f54ca5929694f54d295255b8812aca69ce50c2c50b8c935ab344994e29d422568a2a4ab29e4a1272b38c49a6d255a90f0fa499c64d94f2b52b1c5a96628616136b54989f53b4c495c653893528e324d6a13ef525eaf24d3abf16d868ebae89f1045113e714a88da16c729cd721f57499530b387cbc9f9d887c343aa5542c5)
(br 80
(k 8 14 0xa3112b512b4f4da3e90a9292b5292a13f9114681434a6a556a55b345767a43722a88c0b0aa0cf4a392e49cac35c5d1d67a4f6568129a268eb0d5a87f24ca714e5d27a86d34754a83ace50f07134a5e85cad4a24c83ebc97a175725e4fa172b29e4ac714e27a52a4a7527a956389ca1f070874494e1cc8785cad6e0d72b41c8389f95a04955a8a742d66d327a5b4d342c7b14e9fc893da086b94b3d20e95e0435c9f83d470a4f4c0a7a1dae8b4e844fd449c9174be564fd061a58c8742c710e6459465d0f2a51d52ac5)
(k 8 15 0x9d92a5a92b4e9534bd4ac713e8592653cef14b2b13936c953abf25ea9a1643d0b45d07b285594a599deae20f2f20e9f9d90d96b14c0adabe8c218b3d5156d25686df4bef645f9a663984b22fc4ab1cb28ef9da8e5f5659c92d6b90d72b148692a4acd7629eacd1072cb2b4357e4ed0725f3d4358a3958e9d208c518a86a74daa9abe93dae92a869445f9851214a9d1c6b512a3954a59cd712f0d5ab1c41d7d38c5f22d2617cb2a2e5a3bc91a36c79db141cd6ad338d045a889505ea224a0a74ee09544e05411064a912b566895a8659ad5a639c934b438dc450c8f35e7b4163a047290a6559a4e8499cf0d3944112a72a1a52c85337b2590c522aba4aa1a72a24a2276c72fccd0852957e9d3083bb5cd331cb31064a96639c9344ad5020e64bad4ab34c1dd6a1dd4abf12a728ab2cd264bc9f9db14e351)))
(br 84
(br 152
(k 8 14 0x145294b535c53afc4996a52a8ac71269db142469d5f98e628af3d826d4963a4d3b14aa2a4aaf97945126b513f22e7a93b15ce1fc9d3153f0f09329d9a29c3d6288749ce3274a713a53bd44e94eaf256e75f857b5d0f12657cad8e29c4e94ed713a53afcc756c6c9596a5682ea6b5349d5e21f716289f39c978baaf5f9494ec9324eaf63c542ddae14f4eb5cad14e9f5f9352dcc72bac51aef5a485d6540f58a2d4bfa36c5cad74ca92b2ed1421b2a628bb3d1ae95d35ce13d6bb1426ca795b1d270b)
(k 8 16 0xf54550b15e529ae75a7424a936b9257589327676c722e8593b7592d4ed0745d4ac504122a5a94b496683e92f42d26d728a3ebaccd2958a1ce43e7696b14b5214a5638e70e2a4a3235ceb1cf271093b126d71ce42c9dcac51ae314852d64e52b1c7a9ce39cf52091746e92cdc0a048394e4b61625a52d1ba7a764ef2ab6919a2b5c928e78c88caaca7348facaada4ac8b9ae83c668aeb232aea9a969ca466ca26e9eb9d3bca896c1d17b6a8b271aea4a7641e5aa5629251d65b47d5164ee714a851366b93952cb429e368ca2aaf5f84193e95bac5f5254995ed712d62a2b270af8ca2a8dcec646564ecaf9293b2be3345639372568ddb49d95f252168bcf4928958da179115e39cc37923646e4a2b62b490a731545455ce35cad49a764951557c659b41))
(k 8 14 0x31c2d5a62958e31cd30c4852d58a2d4d731c52b16e28124e6ba8a1eaa2cac9f35d9a5a89da9cb72ccbf2b4349ea52ad45588f35d6e51c5bcacd75a95acd308cd0fe512045b9665f95a5a8ad66984921ae95b1cbf18ead1ae5f8e240ad43d515a481d1b6e228647df4a54aabacd085288cd1ca5990462214b540b1703410c72bc63a96762d42be8224caf978f6a5758b2a823da9463ab68a09363a9444ad440b15ae35ca695a558c538e762b5265c55d28a8aa555e511564dd4d505534bd6e5a877a4d5a6166d4413e95174755794d7a8af5768a15e934ecf5528af454a711b6697e93568e329af54ec6997e51c2bd3b97c3cb9a772b63902935a8954fd5146ca72ac4f956c71568b25c6b9ce93097336fa9eced8b31)))))
(br 64
(br 80
(br 84
(k 8 15 0x95a7ad74bc5dc1c35d164ae670f20e1e5639585d9ec5c4dcf31c46dae883a37814b42ee0e95d1682210a79d64d8b6da5053b3ae8a54c4b266459746d6688b29c53c6d0f98c046590914e7d638759f475d1531263095d92f19aa2c5c5dc1c3c9164ec3c2e97f10f2ecf70210fb8a82c09768a2162c9497a2e87a6e939d643c83e542d1ee5d9743d20e43c9c0f702eb348318d63d13e41c8e2f8d65d668f71ee44b5c8d94d83bad273e93d5346bc3c62a4b1b98822dae31074536629293150656350ba4ac6a7d06169b072c2a0cac5d9af3d494ba4f5251a884838b0d9656283650dc7592c879e94d9883d93eb2d8531928f612b5125568fa10e9d2245a9fd6e2746f13a56c5ca72ca4e95b250ad1a85ab52365b94692a5aa29f54d63bd4759ea10139aee1285)
(br 144
(k 8 16 0x83cac3992f2fbad77092828b92f27d4e569091f51734c51b5d6e59bd414e2e12d3d90abb176538482492e4ed0942aec4790ac7538ab1ae7995a42aed161247b9ae5b31c8b0bb24a5cfaa5083a2e978fa3983d34aec25cbba1b1cd3848b793da18fb072564fb9d17668ad15b4334ccd7a8c73349d94a66aee4e42cf5286224bba6abb07177371ea3de12145438398515b43858b72b62f3d6bad42eeda107021cc970b72eeda2d302416b9172ad360ab811776d9388514d2e90ab529aab6683cc5ca722d4ac5)
(br 128
(k 8 16 0x3d4429eacd0aa428e48912a6284adf68a5154d7a8a2e155d15d6292a515eb7d18a7ad9732490bb2b69e28a98c2cd72954e1073357655b1485295161d495294fa2ec5db5c4ab362f6911742d2b4b83e94a3a93a519a6735744e99669a5c29da6855b85d28cb710acb5584294acd22e87b4d6616c89276490b68593b3d12db495d25e96d370a30a5d5368a9527a4b4f61c4aa66a942cd07978be41dd60bb656684f964cd52a15770914b25c856394a4cc4a996699af0929c849af175b88bb34cb34d6614a8b45d5a79)
(br 93
(k 8 16 0x13112fd699b0d2a250c3fd9d17b08eb1cccd86c1c51f4a86afa436e652c979aeb6d45411ae52f0b61b2859b02b0d96772b16da09615a595614ba21f73a68d70fe3d2741e93b41586cb3d1ce9da5a1ccd79e8398f49d54561b29d41cc7f3be82a889d9892b4c48b961cab0b3d4342a96b2d2e95b584a993fa52a78532a50f0a54531504a72cdcc83cb69a3aa5425c7f4a90b41ce329e7a0fe2aa544b8554fcf4e22e61cc591ea5a952868bb34a1a2e75a5b3d3da945bd4345eca3dd3d38c38e9eef2c64ec1c7ba0e8bcace611f3d50cef41c2a8e72b7590b3345065f3d52a144ad312e8e7275319e81cc925d5352a0f6954c53d5292b25683d055142d142970a48d072632f13b47758352c2a8a8a5d2a2b0d94a51d4fa2a3655168613c7b2ca9dcad2725)
(k 8 15 0x16f256971ae4fc9c839c6112718fe7325e561fc45e56972569d658a29651e4ea929cd3324ea36b887c1c858f5448a32154f2b69adc1c50643c49cad2e21ee31272b39a4e2b64a8931a4ff0f09752cd2ad92a1a4873fcad96126a320c71a0e9f0fe6387b2153e51cad9a21f070be878a33f8a74fcada610f65895a7a3c9cd275ba7449d6e63a167b9fc4ae167b9d44ba4ea70b71eca3336560ab4d1d67a896bad409345e567349d8e6692b27d96ab13a9389d11795a5ca3658e31ae4c5512c9fc93668a7a5e8bcac97899cad3185c3da6b3)))))
(br 84
(br 102
(br 73
(k 7 13 0x4547aa2a3dc61a9947331ee639533033d28c4d9ae4394c4c48a329861e1847b8a2439145d8590f31e37251664795a17ca615b491ea32c048930925456d2515253d4c59ec5c134ab09ab37a9614c48992c2445e023591245ce73dcef56a2c41a863596627d0f2b662b5)
(br 122
(k 7 11 0x12b116ad27c2b51e459848b884a668f28c56a2cc30111e459174cc8b8093d49c9b22e166b12e438b3779ce46d0b49d8ee30f340566404f3479fc368fa1b47d6386f1fd6a42d5a4f6421347d0dac72b60289)
(k 8 14 0x1056121e8b96e89157010a0a16d70df5b1fd12b520e8b89f26c8b2244246d634c4b4aa74f80b147ba164f52b41f22208c5989174cc8b80833a863591e3d18f0144a948593f848f71fcc5a7ab241c41ec34f26759c8862d3d09209172945d448ad174a598c941091b808c51ae163f90131422e02a544d14809c6134b731d1e1c69f56965404fa31d8a112a53149994f8d94f565278bd9430a7a5193153e368ba0f2511262d1597490422d4a5448c5809c62944122b4938c63b1462c04d222c8dd943de3684d043de3683d4c87a7d973b1c63f98d2dd124dd1715b338a93345c8b1f47193e4586f22d124193621628719ee7d15a95a256a524211fe8ae7)))
(br 101
(br 82
(k 7 11 0x31c9712e25cc7a797c8098a45c80c6eca31cb7a989731cb70c583a2f914868285cfc7ba02628808d22bb5c6b966b7b28b725cf635cb718a9785c3c84871cf52119489308f738cc515c90a24fa224c545a3c2251649cfa0a63ec252563899c058a9f)
(br 77
(k 6 10 0x1173944ed144ec941f4f5a290a2748511e4f9f64ac720e20c934ce1e2670f41e7627d1942e622168bb964ec5133496328492583a2eab037c3dae49662ad)
(br 132
(k 7 11 0xab2d48509f59cd645cf749e862d49d9885d2151e690411c5665f45f495563943951345494ba22d4b395452c298c953a22c4f52b25a256ad728a72a4a0d6895a8ba429cc57d2352d2d535ea174ab729010ba894c68a1c5312256a26245112989764a7d)
(k 8 14 0x2328b883812027d22f5921e8b8fa53c695b485a0f592a67d1094f21e8b92116db446ea67d4c602c52328b88b1bd1723269c0887cf48dd366243d0b2cb17ac8a7d9487a2f374acfae505a3e90f41d0b0d23ea631b4b9461ee69237311f516b508a73aa68592b466821ce79c65172670b43c961ca809944597445a8ead2f8ad394c5398a7c6d0f42e6253c44a932b112a4c1cfb45232a4919ca94129f8120899c2d5327eb223341a288f13b0f42d1741cfa53cad98c94568ca194ad274964fc6f1fc9f10a8f348ab2cc22f6539d2e4fd1649ad419d264f93f27d16ad08aa6a14be0d4ad2149d39822c954526653d338d86f23e2f6522e83d34faf5))))
(br 98
(k 8 15 0x45ca721f5717f4f62f650fa4f5ad168b553efab2b9c87cecbf90ba9a7b4925e8b89d5da8e29c9795919419e6eb09e9274939dae39e622670f9da6c83a9296a943bcf3acadaa284bd65451a86939c960bae711693a99595167a50c832ecf328a3512c6b97679d4cac85da2cf5d627c2dcec5592e4fb9c4b976a39e6eb1764fa8e2ce1e79a1e4e12673b5d3b25a429cf274d88445d4e42d1b45d0f22e87a4d3b6b8d72ac9f10671a5ca793873c9c93c2c32925aba570f12e6ba4f174db9485a46638e755d3b8390b43d172da29e8a98a4c43eda98a8a8c9aba7aa7492368389787cedae41c739e647b5c838e64bcec85cc53620f3b4b54b01)
(br 99
(k 8 14 0x26ca513653c244d94e6b2127587a86a35a0ce34391722ef522f45455254d89da254b431655349b20c6710ead28dea146f59d90f3d5150da4e90653c9526d714a2d5452945296a5b9d8b5738a52d65a46d1742ca1e04a7c04a390749d3f6114b4909651d64606cb45535ea7d24a24c9b3ae2a60438dc453a9e8bc04a7a2e92ab453912718e27d7a880bac92bd50a27d0f35c8bc054a8f13a9ea9a29e2a39d152faa6bd68a236f521e4ea4e4a4ece721c9724d6a42d1b5248dced4b31)
(br 96
(k 7 11 0x1592b2eb1f54923626e1e84ced2d2b2989594c6924cd419d9174987d49d0e49d3b22e934dc548a88ad26e235d274c55b4507d6b9d64bd071af1b1074dc546b96e764246ba1f31136ad0e298a75272513649c9b568892e93b4b4fae5)
(k 8 15 0x10b0bb15494a510115eca24289406a623ca3979274ad3e106a5a6e4326f6185bd429e021f4f50be39ad5123f9334eb9c4ae2a28e3611e29e9f1b41c99c3e023d5123cd334ecec4593192a2a11ef7275d610f155164e27c8352841b5ca721c9d20e53a7c41e4a8a9d684a3cb19ca4e8ef43e125b9d872a242d6ca729338aa8a8b1caa2a744493e4ebac8d91672a2a53e8a75a4e8707d449164f9315a883729014c68b0973907514e510659a948096a52a8b099682f872d0dd61ae12a71d60850184acc729013ac8784a3d0a22e72a3ca2a664549d3950f8b916605595153192b5c448a2a4a5d2151e59c2526bb))))))
(br 128
(br 86
(k 7 11 0x7311763dbc23d8e65d2c9d8491e48bdb5ea50d4114f429ea49c5c8bb29072dcc714f47c5c99c3c5bc2e8acd063b368631d1e598aeb954542e629b08f14e47a87454c58e0f742c5ca2ccc2d90a8b6690f50cb34c576a5)
(br 78
(k 7 13 0x19696d2c972144b90a13c7f27d96ab10a0e6d726d5652c730f29752b149d9ea31e1231d364cca36b90f31c999e651b5cd33093f43c7f09b1ddca5368ad70de458fac534ce6434c5428cb2669b4badc5149f43c399fd9626d8a69acc7290aa2a5e4f8a4a5a9dcbc9f2630f52859d149310a50cb3a2cec4a8b3a2cb6124ec838e74ec7e4ec9f2f12a62a8b0f18aa29bdaebb)
(k 8 14 0xd8d345351b7ba2eb32ac7a93d5f67613f3b5d93b21e8ba1487a2e935988dced5795141bea9a5d95645d674515639cc70963bc1d4e116ab6688b4d84292ea7334d726d2ac5116282f74b8a0b2ca0cec97e9420d1f652634566933266cd6b88b12e7d2468f0e64bcc423685b2c85a188f4253171a46a76384b946cb196cd0a717e7e3f92d97b1d5627642cbd4110a3dc8f3bc5c65a76a2ccc4cd9a65a8d661124392e6148422cc2908310ab25e3661484ef490a7978be8793e41c5f53d0f12e9f3b887a0f094ccb73b20e4196659d0d2ccee1f56718f4334cb42ae8686966855d8cd12e42c7b459e58aa5)))
(br 96
(br 132
(k 8 14 0x13d0bb9eab2711ee1673b5dd8465a765d95689095dc6da4ac49b5c712567d28642c9f95dc6c250c2af033d0d34ad4655d85127527a25ca327c95a1a9d3881f4eb074ac39d3b4bbdc45946e324ec22ac87a8e95a5c65a76a328686a4d12534b6a9a5d12625f333d98ad486a7a27ab321a9ea8ce20ef3b39c51b2c5d94693b083aa8d122ec9d24e6239c774ed2d25b4b13e731963ba5b275a83d5c49ea56574e3a9584a1a270a950fa09738dc49da86a5e06ca0bbb28bb229f45593e2cc9f499d424d2eb5b08659267507b51966559f6ba2c36507d24ec24566838912753522d702b0d967a08f2cd773b1ae599dc9316a2acb51e8cb24cea891ad3aae361acc9425abb4a8cb1976d4f5592551255ccb4f4b8a566345)
(br 77
(k 7 12 0x22a92b5c30aa73122e8aacaa2c9cab24aad115ac9153e95656cec45666314de3dcc53e89f2b57d19b65928c52747f8b8b724b0f24a99c55071d693c5eae4cd251667d9d9dc4cd258792583927859175590b15ce32755acb09d9d8b5a2d4145e4f2d12545d195688b9e56693)
(br 102
(k 8 14 0x494953dce328a9292ae709f9292acb0923c8eab8862a1ab8d3c859763a97162ccd41b29070f2c54a9335062a4fd5319649c357110b568fa1e4ca62eb43ac93a7ab29dd964b610738ee5d9bc92a2a3aa2d3e14329ccc30c94a2a4a8a8ea7d0ea8b5191722d152555a8910f1bc8b4f956127338a9332ae7724c87b2e8a1465595a4592cc4a7a2e2b33345c1ce5d1d6676d8a90743427e670f45c3ca0e2573387a2e7521e8bb145656349e668bc56ca2aca32b45195a2d14f4ed5958cca1247967487e648a5c58b659290f45cd495a21e83ea422ab762a8ae365107a790f456668b9768b49)
(br 147
(k 7 11 0x9f4ec4e8892747f5192e455194fb9c3cd2e568975993e21e8927546cb0b34e83eacd2e4f82aa62b54cc779f5467716627cd2254b3968798ea9d27c3ea8ceeeb13e27e9227c9d968ef2c687acdce1de87a8c9f3b82fd3c518be27cfc7f27d9687)
(br 117
(k 7 11 0x23283a7c8ca0e8da8c39976a5a742ce2e3ea544e88cacd2a41d3e46d462749f34d2441d3a5591b1770773883a749f34cec2ecef22e83cbc7f4e91b41c83a36e729e9791f3b519074f9dca588bd65451f4695dcb441c8f519075592b0c2391e56693)
(k 8 14 0x564839f512a314695286998895187559a5c99a5683a7c1f6c2388671a45522f591f5129d08a8b6da254a33e9650b47dac85da2a620fa9d2b48aa1a83a7cd34910f85a9e98ab20e29722d3a21e974a83a90b3fa5c9f275665689d20e87a2546cb0b34b933495463cc51bdcef147075168213a7d56545b28ef41d3e2ecac8fa8921e9d73879a6689274ad27cd23dc43d468921e9d65cec8c8e219d17448839bc5192e4ec9517ac91922f4922417692449568a1e69d27cd239d4910f5a8de99dbc5aa669299c87d66620e6799669d1762ec758c845454b51d4e544a8c24a54fa7721e1f50d45492c1c929170f3cd460c3332b29ec948b115aca8b175693107d0cc648b9e56693))))))
(k 7 15 0x18e2d89f334c73b9ea2ad96a512712528e7649aec3d946cd34ccba19074952b197433e8e754c53947651cf611ce7ad444ee56a3d06ce2833b04aaee0e53b9c66a4e1a3d47120e9ea56cb116ab1961ceae1ec8a951eaa707f83907659077aa8daeb516a28dea4a89749d8e0d727cfc7f43ca70516badc958fe4faad9641ce527b25254839de28d4e16c3396e6995ced769d)))))
(br 82
(br 80
(br 144
(k 8 16 0x12b405071970d0ef2bcf35d9968b12b8387f2be36b5029c6d76638af659f44eeba9ec2446d0957a0249842abc2b8e67f5d91741da66598a49c3ec1d0120e6bc6c95a4f09c49ec435ee16a99b5e3622c7b926b51ae7d83d4c35caf9e85dcf5374250d14f3bd7707ca92d22e2253f35e0f7d22e83cf5ea0f68b1c58b411ee93a023dcef8488b126b529c659767d83a7c29cb52cda621af70fa53c1c9ba871746d8e257091e6a74ccaba929de7c95a0f6b4dca1875cee5645e6f950612165a53d27a49012a30946e778524e9dad5764cd1720e9ba9cab95e9de54b56690945ca762cbc9e8bb7590713683cbd176684592f011165396b3d12f2b6b94943429d3e56cf64f0b)
(br 128
(k 8 16 0x19f5a46127a2915e7933e216d6998530af97dad378b863a144b9e54e2ecc545863a6295e7c6395f6b41d0f12bcfc5ee217c53cbcb485221489848f45512e6135c56d2b57b2c27a5645a2e25e7953b1c25ec73cb170a59137578af65845d8c87a2e91c24eb10a5796f4f4c58e22c796284592e611d69d91722f2f84a144be127595e9da25770d1164b84bc6d2d22d7621ebb2ca1a31446cc3655148ba8ab2cf4622b4b312f8b8851dd4ec73acbf8c73babcf34910d1f517b484b4ae85aec9730a7221661336122ec4592e1cd8e579543db34d225caf22cb21ecb73ca544e54e4b95e22e539542a8c4858be3fa1e614e57735)
(br 74
(k 7 13 0x216a728b4127b2b10b2f87fb18834ce5eb70f5a0897dcd3b4353d959c458f1a7aae68585d1d4458e6591e9ec4ac3cc1d6e59b4c1c4fe1e5a6458d33ac794bb1421c4b9f4719cc879dcba27a4f5c61e4ef2b13f073890f47b1c1a4593db344ad2e4ad5ecb)
(k 8 13 0x2f227d53506c3070b39d93ba8b021e585696c32b22e288af32cd232c8b29d12196292250a04b85145173af023ac9b5aec24bcc5596833d1a565545b7cc441d2b4c5764ad316995e25692a159a334af3c8bb2be7a312865957d9c943a68b59e95356c4bd5bb292fb4ad4b2a8b9f143b4daf225ac5d92b63bd449ecb911664bcd331d6b3da089edbca6d0c5da4e622b7434ed395a4a9ab73d27b4d30e41d2b97ab61af50ecb2bb492f166a198b659e89dcf4b9a772b41e8b91126a2a4a61d457ba7e1766298f2b50c5d98f259795327d2f83d470a591761de5641c3c92657a9842912bb20c1c54d21cae59a090f11f631068796c71348b3334cb314298713faecf654ceb4cd0f41d272c62d8e26908987a0e5329a598754e4e23d90a7f4f8af5a43bcd331ee74d296a1ad39122e17765839df412ba4da1e77cc65f0d))))
(br 84
(br 152
(k 8 12 0x1176b2d44ea924995f252de5ac4995f25c49ec578932bf36494a22bd332d5253888b4ce029f04da4caf92cbc505ee629ea22d261f48b57a77191454f69e24c511864a5a81864a5ae24f64959f15f6b2d6a609d9fb2c7b98e77cec9324aafa09412d65f1b1766392709d4fc3c95bdd963dc3d93e97c3cef4992f13f254f44bd3f5d9d87921c8b1263128a9ec045dad6339c55f0913e6b895ad525639274dd7623c7b16eb1a0cd729e9fc045b9ae7ba7f2b266928fa9f658439374db1cd7499272dcc72ecc516e63976f509f93a6e5167ecb24e930b)
(br 144
(k 7 17 0x6baeca7aba7d2d509137524b54cceb49c95c26fa669161165ac6d09c49ec99a123dc999734b69ed74fe361ae62a2e0f530eb3de6622cb58393d4ad010be9d9c6129f2665761225ab58397d17cb7334c58b92b1ae7a9de95d3e372f2da4def210a891848ba0e411c67a2bab1ae33d2776d5e49dad76a4ec969047162d0424dae4f9765f52d4d5498089f2ec96926d79e8d753e570b)
(br 160
(br 56
(k 7 11 0x55c71a4aaf2ce71cb43be12ab9264251b4955e49cd7968af27e76bb10957a5a4267649d3bb292d4ed6a4ee4ac728695a7a8391b2be9e51c9f9390746dae46d079db2c2f9c69292735d965965a0fa92c1e76c5)
(k 8 13 0x42e54e510a59065cf54522a248da1684ccc6595e968cb4b58aa29cb1709d83a368590742ccd4f48a3353d8bc944293d27bb549512b521620d766684e9eeb72bd968b0e51b943298cd19a3714cce0dc6694d364e53f9b91b42c779369bc5e665a53d112c68b29c9144494e4a2dc41912bb1dec54592b3bc6bc9492a6f1724b0b0e5578c59dc649da5a428bf65c1cfa410bbb2a4a13a719ee7d1ec8b1ae89658459a483b2e762fcbb32e5a0b26bb1cbb499848b8c5458af3e91713e579f4851c91722c7d07db281d1f68a62894cd4f4d21f51241d2319b1720e3359f8b8fc8ba6622945174953e8b72bd171b08b8da464f62f47188669572be8b171765b95e8b18a278c7978fe579f48255c84a9ecb1af2d1965dcec96a76e510953d9649a5a9dd9442ca797f0765a5a9dd14c301))
(br 128
(br 153
(k 5 9 0x2fc43cd635e362fe8e4bd4c53d7e6691b5d98b2f0c587a7c4f8bf358b72fe362dd2f0b)
(k 8 15 0x97c6d0b0d72be36bb16b8db1c6395ecb19641e76c52724ec4ad57638975fcfcb98d64bbdc12f0f42eb6a7a872fb28a32c33915b53e1e85d965a50d4f56ca9a164fe0c59d7e652b6519ca31ccd32ea6214af2555b4bece7b2b757a690b0ba6295333b65ad9673169f0f14697aa64fc1e8a38cbb32ccd071b1ccdd7a3c659774323685a0e6594f6399a20d761970f3dd071b93b32cc36710a308e2b39ec240c5b293f3b878e341e3685834a171b3348db2c6599aaf106bb13b8793b4b60ec5a78bb18a5dc1cf784a2c5fa0e41ad64da6e19473246571ae57b3e24c9b348f648cae6b2dab199a50d4b84a9f730d22b8af33949cf8bf2ced71b31a4254fb98bf3167e97b2858d8e458cd9f9ac9f94f5169219d6b9ec6c49a5e1615e2df3e6b19a2bd7e62dcca7a7b1b25e5f17))
(k 8 14 0x11b0fb0f424b89ca4ec93878bb17771256e58da0e2ee135319a4b6122126b41ea641d1b427127b29e3be4e5253d1df4f3344e97677a7b2725677a7b3b878bb3944e97696dc6364f4e54e52b2ee1246da54b4e55c6336526e9e9576b8349271b5d893959cb0b19626f2735d3b12b5d9970941ea64ec92c1c959765f997094f92b4943be570917717b2895b1c4fa566bb2cbb85884abc215124eafc84a2e85aedca1ee2cd2516b3d87c25172a6494b54fc1e723d4af21e8486baec6bb1ccb8d8d783d4c8494f24a2165677c244f61e8da333b22ef52b84953abf2ec84a2ec7314d23d4f765062aa651cae121f6321f60e9f13a2bcd74ed764ecabc958e4b53b62cbee271)))))
(br 128
(k 8 13 0x52a0ce43b93a519842dcad1f69e28b6542ca1cbe2e43495526822bc458ea9318ce348d4e14747a1b391ce12c70b6a5a4659c87a469d5b95a1473f23d5648c1f69e3de244e4858ba1f6527d4157b2c908854ee1a59545a488312a5961a90945a4b1d4e5153312a86a428b243092667ba3691a9d5e50ca2d252156b34849072930f0e5849ac3091653966ce0fe4fc1d3727657cbe8629ea0a2d1729c4e957336b88b3acd75244fcec978f6af2567190653a146b9069386899b5ca726ae329243e6a4d7122910f9990f8ba126b16553545a4a431b3eaeca2933504c25150d5392110a4cd2357d9c25f571edca2ca428f15e49c3612bf)
(k 8 13 0x4ad5720e77b4c869ca5710a452ba4aa1a72a7caecbd0b27a4f6ba575454f52a2149386d046583be76bb396a627e87a7ae51770db28e58593d2862ca54126bbb2c368217650d7e5908b5d254b2c3487b96a26124a9c9391d61a1e53dae8cb2ec7b27d0b4a92b0bfa191f3d729a94e42bccbb391e62d744facb0d2ba86a5487a5ee5a88b298ac6cf42ec34d49ea62a5682712faa692bae8af2fc5f91cb4a9abc9648f196c59e8abc354d0531f6575d0f55355da0a164fcf4a23949daecc2177a93946597653176612d4e321))))
(br 58
(br 80
(br 144
(k 8 12 0x7d28caf166d3246939434f6361f4a7839371ece78baec4acbb24eab2be123e8e74be2e53b1c1cf175d98e4d8a30fac114ec722e4cca7349073eaedae0d73d9cf1746d5e14f0793cd40d33d34a27c699ec2c1a67b170fab1c1dae13e5510760976691f64e41d2b2973d12d5360e16ed72ec83a7e7bb52565360e34c34aec63b5e7ba584ad48b87b538998973794e8b954416b8d74ed362d4a745e4e5a55125ea5a775d286b0ad32d0d7a987f23cf64fcf612c5)
(br 128
(k 7 14 0x36b1cd30b3664128af2ccf21349b2976b9ed74639970d848c1212af35cf58b84fb1ccb53875a7657d250d3ed9445d8e4d87ac5c98a770f5787d4cd0b15f176bcd42bca7638796081e72b0969a5441d4e16bae92ab710ea720eab84831ca329d3c37a2f071ddae2ad36c5)
(br 96
(k 7 13 0x2ba42c9f9a95462a6692cc450c9392a6631c63977638b92518f353e89f0fa8ba1e4e1658b89898453929b45aa4a0ed25d624e5dc5d5e6922e4c6923692a21e4e1b4957595e791d6216a4bae4a292eb49e2e24f491176b91793cd56a32a92904de0b08c6ca92d246b8ef41e4f353ea2418aca9295d584858b60bc5b1b8dec511e1a52644c94da2d73d41d313152b09)
(k 8 14 0x49485a568bcf432cfe29ab68529a9e9542cd269d165958735a53992a7a2a887429254ee4424d6a4953b312ca5195e302b0aa36514f25638c721eb3698ab6289d27a96981b2a4ac712e51b144293d3992ed3cc9b4758e663969699960f34d0fec88f3612c2c88f369ca89593ec713ecb2d654d4bc896bb08532ac7fa8aeeca2cc4bb1c38ac64e966bb20ecb928a72ad630d25b1c42b8f64fa1d8b0d11724e7aa88c7176311632cd7665c364a45c27da6ab1512d8e285aec8b926a71e58b5d16317c935d8a8a7b2b29d8e2cda6274c734c4fb2c29d8e6986115e9d5d9979f18e4ad76698af65dac4b976a692b41ebb51ca8d325c544523d1e58a95))))
(br 68
(k 8 14 0xe70de8b9263dab49991645473a1c7b3ea8c1ccfa3b92ab71169f0fa4650fb6917ac85aa4b1b1770f11f17a78d72374323c8da32879f676af13e518958b89f2bd3345cde24c85a7d162bc90a6aa33eb344cd3e1166b13e4750d5e28d171bc4fa2d9a146b54382d50ea323228d0eab3ec9c22e8f2555e0ca5a9f441cfb2522d4641c7d50c8f5586f22d3eeb151388bb15f2b5f4a1a0f4d0aba1af22bdaf3d9095d1269dc845747b4bc9f2888738d458a07162d452a2aca327d650e7a39474af4224ec32512b5ac842bcabb28b5aacaf929b48398a9560c24579090de3e88a36d74a7aba8bd247588bd747325d5ee51d625d1743d5f3519a84a55823d46b15f4315e7aa3d5b01)
(br 78
(k 7 12 0x3eb9c3d93e770f64fb2c8ba663cd331cd6a42d1b2c717b28999de2a50d331ce659cc5da4e4a69135484d2494821556d20f59bc869389254ce62390ee23cd22174f4cd17b785991f17a590711f175d86939bac45a2e42d074f9374c56e1ddd632d4f29290ad51743c9cb2a4a35c871cd2b09)
(k 8 12 0xf28490645a8c34a16738399a49a924f621e4e2328bbdc34c555e84a5c3ba324b6160e6698395e1dcaf1065fa0e3ba1e4e1070b75883c86129f0fa75a12930cd998733ea2e564cd1ae7595f3345c72196b327c43aa69793eaf2488bb5ceb1168babcf206f9e8bb299c6b31263da8cab943a9a5eaf27a3ba0e9f097a16931ed465992d4fb1612951431e6ca9a915595359991659447d8c9ad3e2e1bd250de45aed1542c4952e4592a479ec22e2a32d2d85a7c4951747a4dae1169f116cd1213dd0b5aa2e879395339ca32548f12e4d5154951e7b08b8aa7c39834c951747a4d5ead))))
(br 80
(br 144
(k 8 14 0x558ab27d4e56b1c23cbabe847d8c478569d1f4ad0562f9744795a23d3b7d3d847a74ad4f52d13a3ee548b91b9e88b9b46196974a0df5260f46d1f53ebb04ec25171f45a20c891f4c734c69a5cba58541beadc8ba124250dc2aba2dcc1968a7ad2b0db4a7a82b4cb483d7454c86da561b683fdbc6bd3d3f2be7a35cafae8572a38c5945ca1c2c2be571b0bb53d5f37a7e42d3e57cf47a8afd484bc24d72bcb32d2e85ddbd171fc86a0c971ea1fede1ea9d9795e7b15a41a1c4195a4257693143858f54252783a7efab513329e7b2669327d7624cab27d8e18f170da3e9524e9a6a75b8872ac9339d0b0b72be9e6f22cadccc6395ea72a86f1a69327c69adcc718e55c399ed762ed6ed710b4987d2b4f64fb349b49c6a41d3714f6b95e27e4e9dcf56b35)
(br 132
(br 74
(k 6 13 0xcb106438e22ecf643d978d0e636964438e23dc041cd56578d72ac935488f12447954a91ec9f24d76106bb35cd35b855124a9628af6589369455124594e56a5d)
(br 134
(k 6 8 0x8720e9f10e4eadc4faac41ec62d90e4ea9c4f9565796e2a8b729d8b252c2b6ad25b4668f3615a72a504a0956fab5)
(k 8 16 0x1ec9347aec7d10e09693df5654f837917534f4ab10b45a7c8789b809274fa1c7b2e821405394eb1418a6596e5d97412a742e9f6c24e4bfd953d27ac5c08bb0f54598c94a192d838739297d595959585b8f43d9767a50cb6cf742097b2adb2b1164983db2cf70241d2b2576d13e9783db2cf6825052507b6d4f662b509f2ca1d6289cb5a3cb2ac52a8fb5d1564789f35cd35b855b1cb73d4aa24cab0aa9f2bc6b9a6b79289d06f2ad1e4ccba23d4e932fa3beca20c932e90b47a7c4d93e539ec1087a4e89ccf5314ad8eb7629b427785838975b65613b651265d9e84eaecb732c24ce64ead4559284af0a92d956d5a45396e4fcf58a2dc550aa4e8da27c7b54b16023d45956a2d58b3d16e579b4b6a7a199b2cf56aa9a085bbd45d997250932eafa54ad66259)))
(br 128
(k 8 14 0x9b17627c45d264faecab2e855b1c42d17b4a72bbb291b45d392dcb207b4e95a3eaec45d3a3eadd52f50b729dae5791731cb77a91731cb70f61eca785a1ed71acd443d1713345a368ba1e53a7a0e22cee29e86a466f20e3ba9c8b758a714e27c43b2a355a55329d3d2b07b45c1c4dd765587b539dd9a10f398fe6f10e8b4db143992e57a8a9ea1a2ecab21c9f11b45d767b176579c446dea579aeb7be84f9ae75aec5492eb71d6c52e86396ed72be6a95)
(br 84
(k 8 14 0x13d314b519a1a925177617a98a4bd7b4b4d2a5b615056b6505da75ea35cbb4ad2a274ad929254ac4acc56b7d116538bb928935a92a5d12a5acd41ea7226d1e3993a1af252d4950b5586ca97bd56e31c9d29cc543895a7a929259a92ad726c5dbd5264f426ec6a2c95352569516ef555c5c628b531432cc59fc95450b72a27cd726ccd095b0a8af518a585815056a4ac9efa4f52d24ea2a7ac517725254ba4ec5dbd4d726d279ac1c6ba6235ccd515310d64a4c4cd26c8727d8a27cd71ae4dced27137315a981585315145d127354ac3c479962ed2b5393653c92a6a4acc44c576eb10656b345dbd43796a9b498669965dc949e98e5dad44584f6628b6b88b4db14f54f899a6325107352545a92aeb095a0d7620daef55b84ad6a4ab1cb707b5a98e56b341c68b4fb150f0b)
(k 8 14 0x10f42d4943486d043d90f46ed6a0aba43d0ba490f86a2c878de43d17331632baa4bad7666a4f171d64d965136baa4917136579b4ab45185314ba5c43d9f56db28719e443d2f27caf9d9d7ad1314ed274fdf61ab50ada5976b283515415107b18b62ec930aeb44f89f6b90b4d95f7d04f8959a24cb727dae5791b9dd94da19a8343c368532a96a9f86c94a7a7626cd72bf029893b4c4fa35d314e89f24c378d749c946b95e2ae4f1715649cccaa2173149c3e90f98b5c42d265593ecd1a91709ec2e9ed70d34ae1e43dae57cec27aae13d575b93d3d93f2713d38c9d13e938788793e95a6cd7858af8dcc56b35)))))
(br 68
(br 132
(k 7 11 0xaf4ed5957457c345792b20d56434559b53f252bb4525490921728579ec28a7c49596ab22848576f54945a58541b2a745593b4f89f274e22ec38d3b95a864ee1a22e7aab12b4f67665ade82c512a254869c68227421dae38e5686914958e586df53d9089ec8457a7649c3582b5)
(k 8 16 0x2b423a863ea1a9727c3992b999e61ccf3438b73d93b43c79a74934b88f1ec8aa4d5a22d3ed70a9c3cf64f90f5b8871076ba8e879e6b72ac45a7ccb939072670f21e43d0e49ad4ab9da6c33a567996a41d0b5d9564991721cab1ae959e6b724d3624e8b4fbac2ec531d6339768b4f86156b343e87314c9347845aecad35c3796a471f422d171f57656a3e2a17656a3c43a5c47a4e36136499acd709b499f4439268f87849d6e21f273da6c87a3c971e687a4c9393537a4a45a7e1aaf045aea1a10eaf2ac9f7289f13b5b9569b0da3eabe6a2be8a29cb72bd2a0f695395452b22168de552a21eafa28a72ac4851ebb7adf4578bb7a8b425cf526c9cb5d6e3ac3d96ed75d9335585312e6f1f55e15ebb25d4f354e9431ac63a3c7a90a4ab34a18a747abd5b01))
(br 96
(br 78
(k 8 14 0x530c23b92522ea6733cc23c773991b7983ba2c39a3c399fe66b70c25d853a18ad1c553399e67b08b399e625c7f1e68b99a7c45d769a8778a89f12ea912e98aee4a930634ccb52ac3ba7ce61567d2d4611ce9659432d15354955224b0711f17093478fb0b5dbac7988794cf31cc87ab4f62b5264cd6e1845a956732a5d62b4b520e909654d61a8aadcab20e87a4e7616a7b4bc9ac34659270b1ad5f535b895b1598a6c9e8a90148a1ccda86895a637da28c69157d929215a89295385434778ca5aa4b7121ab8de492a1a71b2c2439ccbbc8734ce925957d4d4412c6a1a67490b59acc4423cc4dccf521315aa2e8710f4d9ed5b27)
(br 86
(k 6 9 0xdf2545c5d8d68f26c1ad3635d1e7b136ab10142cd69f28299a2e0e3438f645ce6459288babd4315f312c2988ae45ce6d73689b24a8babce293)
(br 90
(k 6 11 0x42d1630835c2cf71fd0e1fd5612f7b9c6613da6c3cc9e458ee971d610f4dcd662931ee7190645843e6ea1c9ceb21e6595f313d8611fd0e21f312bd26116419ac419fc57a4d3e79)
(k 8 16 0x20c8aa9265a5a7f17645e0272a3c3dce33e91e971d666898d152584a2c3787f4059a0b4a4a036515e595ae66cd4fa494da2bd094b8e51653f994424fabb25b0b45516b71162f8e5389354553652498a03574ac5d91422d1445d369b91b98a56e5116479371527657c94fa2ac809ca394fa8f2168aa2e9d84596a6d8a3153140487a5a9b36a1c848fe3598a368849d6bb184fa49ccb0d6af4b536194358c27d4b85da3c7d196c5459ec5d94541c4dc56821067f2ec93a2a83a1ec54590b1371543e661ef0125a9db141960298d16123dc7f2eca48fecd1b4a4a76c592a7c4c53645d0775887d4e121cc298de9b20eeb4249a10147925419359a1d6c51ac3590998a6cba43c6f4cd1722e9b22e8311e98d15352c298887d1d314d89f41c94da93))))
(br 144
(k 8 16 0xad275794241ec7126e8f5d91746d5a2ecda4517623c710b53b951162744590e4993e451264393e2d5d85d8b56e2dcad2758f2d0a75d87b27d7e668da54c2ecca4e9ec25e1245a7c5b3d09327d765b99a31c4fafc47aed3a4bc4fa9d3356df48488b24f955f57e2bd966393310e4fcb53d0a745afccb14ec71435257e27d9629d8f7d7aa1432e869b8bb31ccd10ab8e543e8c220976c209f174fabb0fac73885d85bad2da5da4c54719764987a99a9dafe93d0efa2da969f49b2e845afc5f8d66ba6ca227af5334499376115b493085f9769f2124d9ec8738ad47a89f2ee0e15b179b86ba9cb59e94321624ccb4b60f4f4dcca8a77a99b3dbc8bb31ca9a737929f712e33d17eeb17e1f49d5bb5c5fa6c259179eabe020fa5ab1c73aa68593ebb0e34f8e33dafce335)
(br 152
(br 154
(k 6 10 0xbb2d4b724c579367b1165ab9c579369f19629d8e29d77151162ee4a538d75ac6c73a9227ce75257e26d9629249ad4a76384393ef524f4924d770b)
(br 46
(k 7 13 0x2ec7d1965da2c659767f1965d9ec0bd0b4dd1e459233cd2ab70fa3f916ab1de8787a7290926d96255769309726cf6314b70f353aed0e46d5632cbb499045b8b75a90b29d7e254935d98443d1b5b58a32c933ac9ba29454f52b011562d5255f93b24d8a27d3b22aaf24d7671)
(br 190
(k 8 15 0x109292eb26caf1ea6292f5aa7c8daac4e93f52d5dac8f22dcab4a8ad09b0c56a8095a790715a98b591d642d36951ae545d98e6585aab48f40471439235b865cfd2f4acf748d3e16b1b48d5632cc713b28a0238a1c2886280adc32e16188e280a7c84aac6a0adb0d8d33116188eb3bce280a7c8da12ab25dfc8da16504de3149d45856c6d0f9283d9564fbd485a1e9b2bc6222d252168dad4e280da45152556897bd5154e8f5176932ac874a84990e7910e955a9845592a4393e4543cab2b521e952771a12ab721c5aa7cb22168da92f55155b27)
(br 214
(k 7 12 0x8ab2c32e3287a2a8483d406da43e4a10e4ee126726e7ac510faea7a7aa2ac712a9287d658f54558e424311c4426bae54058a5850943c8498b6d21e84a02628c52b5cb5d15a4ec542b9513d7284dcf58a29d415762a2d)
(k 8 15 0x22c9551c53a8e8714e9f2ac2acfa4ab2caeadab52ba7a8e351caba28a78ab1c20a121e9cab48d0c0471bc90110495c09595764a426da21e4fb2d3b21e6f0e28b29e7ac510e739ea1ec49a547d0f64fa759610e49a551512657d158e0f6931368489b4252655b2cbf5a909109498c4849043c862564e23d10f426bae5212b6c058a18b5d5144d97138c548a98b6d09a26cfa569155153a4110e2be324be1e63c71246878489332e162e691c250f466da29c45a4caf32e8a95196b6925878c7314bb8a892aba9385d642a13b24cf2acad40fa4eb2cc72ecc5b88c72ed5a2cc541856a5658b6d18a4990965d14a2959082388f57162cf45b95)))))
(br 160
(br 56
(k 7 14 0x12d5f98e4dc9c455ce65a5a939194967625a8727e9ed717e6598eaf17e6396a4ed8aeb2ca2374f596f226d3b18aeb22eaf9e88db173a35cbf3164b8113b6397620f2722a6298e65ced56277154f8f67d062a1e4e5785590f1746daf6d1762fd0a4f5ca1aec71263d90ebb3952a18f3b032f2b6183a575d0efb0d952d23671db46393f3d6292b2576d1676398a13f95b0adab2cf56b09)
(br 128
(k 7 10 0x56d4f4f484a775d2777d15dca895b6b7d84b9442d9a8485d9967d2b5ca4eceb17f0942d94beaca424eb2373b1969ddf49dd972a45d1b236d74eeda236c745d9ac517d5b6b6a793b4d8bb31dd645d1b57857c5d9b45)
(br 48
(k 7 12 0x26eb68ef9ea8a9539525196a790926ccdb895a3ac596871b32b075a8cd8a8cd92d8431d3625ab721c63a4dae7598d2b59b792362d6ca3ad3b1f4cd928cd8ad24759ae38cbb5589b3d8bb3353b39d0e2d4c72ed2719)
(k 8 14 0x594c550c62c1d3726e41e8ab298b6d1aeb29ca4bcef62cf475a76a290b66c945f53d6b8fa24f6d2ba1ee558a4f4a1ace3ea148ba3685b16ca2c74341e2a1f4cd92d84a190a8ba161f4cd929ca3362b490b69b92e4a8eb2bcf626c97558a9b5d261cebf314c726c628faa2bacaf35d0f191254f6f25b63245466c948cb975a0cbaeadb1924a9e8d74a99b7924665a9e5aa2a9293b0747a56d84b694519b5d5b632254cdbc8b531a6296b6d4549dc96c215ca96d5e48a9cbad28a5e5618a96a72e545a4ed6d4254515acd11e22d6e42d3e3d92ca28cd4249655ccb2c33bca8d457a7627d96a4c9c51632a4b96fa51))))
(br 56
(k 8 13 0x8f2862126f47a4c849d6579ec47a1c41e1243d073ea7c4393e2570971a1627d3abf1655590f41d3e2bcf6cb1ae75a76a799317d0f8b84bad49584838e56872ac7b3eb1c57656838934ee4a4ad07495ae55d3b75b1420e3dca8ba9a9092573373895c6c93c5d19456ca1e69d2baa7a12c70d63f93acb0eb4251e38c533ccfabb0cb4b443eae32a573b84b153e4ad0b216718fec72161f4d74593e4247d1bd0b47aec73a5a424d721f574ae76c54388350c37a3ccb22e92883d4c4fcf61275b148b93d3d49584b1d263bc3ec1d271063ec244ebacaf07323d0e49dc685afc3d62e2cef55a8958489d3eb1c8495ecb1d693b14f76111e2bcf623d26255171f48b1bd0e4f88b1ec8ba563da1c9988584a7d7e24c9f2ca42a6aab65853eca7d22f350d78b8fa57612952158e5b44fd3c54d2696c253b13baebad8b01)
(br 128
(br 98
(k 7 12 0x54cab94f952668bdb453bac87afa72aa7090be4261e9da6c45d8e53b3441e1241d1699a2eab2a67296911753394024ec84a147994c8499c82870a4df48b7599a7b2666b851e9e95c3d078493f22d9a9f)
(br 102
(k 6 9 0x56df53d22e5588f22e8d9f56e45d5a0f6af11653adcad32d94a4a7a24d7d4f72a950f52556e29c956391b4fd5a43c652555f45)
(k 8 14 0x830abd94faf51ea27eca6508387cd420e9e9ca548495e424eb2bc14e8727e1257d9cb225ca722d333ac42c24438f6af359333acaf28e55ec646dc699c251e1748b274952acb6aae8727daebf11e3e96b45883c6d4e998b721cb2c6cad1ae2e23c9d254ab1068724dae48d0b758852554543ca2c5c27b4f4292a4be8b1b5786bd2d5b54c196caa2e7c558f649dcca1917a29ac42a76579271b08f4292b5d84aec4d91e3d9175691729d3a53d2d3e92d3ac8babc2aeca2b6faf5a284796e579af17126a79a8579af1728a7d1ea49a9c28a7b228bb094a8eb16750e9ea2abd0ac708b5b9565693a5153d4287b27cab3e89d2144b93a7b24c9f11eab8483ea2c9d24c9f0faab6b899aac9f4d935117650faab28a849ec87a7d5ecb)))
(k 7 14 0x1e4832165950b7aa6a5950b928eb3d62a8f25c2e90b4a8bb20e57124fa8b2fa0d68b2ca7d7a8959a87d92a2a9d06a3586d2745f99aad478cd42479bd4fa7b19a14e955f96a5244eced8e1cc8307b3ce36a3bd437a17273ad095da1c7a99a5a8d726a8aa3d8e10992a3d76930e7b892bc29179a93b335099286f1fd6a3accd49e2aab))))))))))))))
(br 133
(br 88
(br 92
(br 98
(k 6 10 0x1cc791ca599c675a2c719d6a321e958a7286a7d5c9f43d2b7391775a5c1065d28c995391723e8bcad2ed3)
(k 8 16 0x13d22e811e6485d71518d584b8da53d95858f2b5986c9427eae959c62edd7350e78b859cacab9cf17b888bb9ce39ad1427ada21b4fab9252d291d1656514a2d3c16f2ba2a6b3321e4355345f0651561546ae51657257392b1041ed2b92a2a6d25645c8b5995683072cdd2b5bccde62572571b6445d334e93d5353226f0f20cad2672b9a9174cd4a2cc4ca672b23e9ea5717a28879cc2cce76f3348fa5f4b9293b8a8b31fc59a2e8a8b3a29ddee257374bd0728a52a4af714f1129ed14f32ecad8fa6e2af4f95c5d2e20e8b2af25257171ca994386b4c4959e687a84204e549925514e53bd5ca69d645c4ba96e5a284c95a7325e6a5290d45e4b1f0a58fa1e4f51529535a791f92a673b276a2a6a2b54b2d53b4c6991f3dd2123f2b459352a22eeb3252961a2ec27a568aa74799c675a5d3ebf))
(br 82
(k 8 18 0x8b9ee47c4356e4794e4f9a456a1f5b2564e092aa4b55b93e8357c4fc1c3489f1e92b339d90f1042a4b55b9ee831ef5f11e2556e4f94f339885b90e4faec24a8ba0d07257335b9274faa49aa564f95f43e2e9d13ea3a2b2c4691243843ca340d153e4354e10449cb345a0c4ad6f337995724d3b32c9dadc97a8ab37b9d625c86a9dc6cd13f8b89da9e1e12f17494a720859c5cf725c9593b87a9ebe08b8f93d4ac9e9bd2525a8ba28b54950f4be7647d2f98adc2d48b95bdc9292b8ba5c1a8964be7a468d24b4b649a9d064c453cdca2a632b998bb4ae0ed313e4a93f549412d4bb2764e236a92768a13354cfc7bc5c4ecd5ea13a3ccc49abd52645c4e895989ea938a775a0c80a575f41e3e4fd3513eeb22e53a832722f4596afc3c8e33ad1627cbf5492e4acf33accb518f343c5a53d5397e4bcada6c5)
(br 117
(k 8 16 0x3dd071eea329e9e9eeb308f41dceaba5a2ce76b708250d3daca8a1cec6dec54cfc49e668b2ce021cb352d50647de6a727a47d565b93d59a7c598a32acb341a0216ea72868faace328a8aa6ab34fb349992a2ba7d45d339a93545e8a2665a9339ac35172cd9abb059a9e3e23ea7799ca23ea7418b338c53c7d3ed30955b9525849b598b729e4da9e42116b311eb722ea779824d16b329e4fd2f9ea6eb716e8ba5c209374f4934b49fceeb247d434f68aa7728b327e4f63e93a2ea725d06c526ea0a8650d5359898aa4b327e7e3164223cab454a79a84fcfc4a966b197653d3329d3f357a84fc9c4fd2c972ee5a264a72466921c4a953633ccbb14e25ca73490e29d273ea7e3ebf)
(br 122
(k 7 12 0x4ac99cd427e6a54a9c11f9fa8d3ee315295895aa5e64adeeb71e6256837baccb889f3de6a6caec7b8a30de5a89f9994ea924eb39f9071f5251664a93f33146a79a827576518952cdee8357c4f94f339587909f3e92b4692aa92d44793e9d11e4faee2ecb176b58971beb2498f75b8b714f50deeb3a989512e9f2cc4f89f8a94ea99f8cb38c80976274974f93c659c67b29e6abf)
(br 102
(br 162
(k 7 13 0x3dc29dc669996575712058a8a8a73dd153156613e53b2c53b151554cfca7a3e1748124d23103152bb252e2ae902c54f90f13ef759883b2c9fa1e99b9d532b1364b8de32ed628659cad3d47d261973dac92b8a83cd1b5d2ae65dc4a992869996739754d62c5c47e2e998e723ed332ce3a785dc7c5dd0ef2196a911649d4e4ca7e6335)
(br 154
(k 7 13 0x55d2b107ab86d41c834ce56bb2ae95aac4fa1a2b556a7182569375589b24d6e5988313ea155d3b5dbdc5693e208ad27e0e29e7d494b54190d29f2b99b2c45e560da419329f8f8879fd715cc509275732c5e69aa8c7e9e56d0d24c32ece59a1b570812ce1f1fac97313f1f9889f4dd1f1670f9db4c24ea72ce1e56a5613d4949987a0f712ad3ee3)
(br 146
(k 6 10 0x3cc32c8a5c561505512ea7c27cfa50912bb2b25ba3e43ea6b31a671849bdcb739e9e13eb79dcacb8834eaf71b4abab19434f6b317)
(k 8 15 0x24e0df8f5ac93a7d8424a76c8ac3691675117352e1b5910d48571a0854cc527083abee7868cb54a434fb08a7cad21b48afa0f6150d31ace3429eb22ff4f5aea2196832dce7a08f343c26f95b0aa2a0a7e7e90850ed22aea2a74ce577d1ce4fd2f50d37a78f332ed639d31566668bdb486a4225d339592b24c9b5392b55828e56b72cde646c95a2f0f28d96116ab21c51a1e9f25dc622e9f106508f24ca9c95a5da6c52da26e99d3d3b1ef5325e3fa3f4bae9275756d29f15106c593395ac849902f72de8253cafdf4574eabeed6a20ab8fa769f1c66596ea99f90150ca6c1c458b7409523cce334d3f1f09f3a8bb3ce9b3d9096d27ea7d754d0b724d3e2dc934593d54e544fd1f1fd161e47d2653e25c3ea7d024f53154ed464531b48afdf595a8c56562d66f204b714280912931369ed662eb5))))
(k 8 14 0x3dc3991e4088155b9c4ca8253b8c20dce3cdb2bb2da8aa8222c9771afc599567989971b142b48baed2a1015a92a62c850d45d022ed662ed1729d3ecb17638c5496a4bb9d8a2da8aa82e75f9070fa86a0c51b149ba1b33658b70fa47bdc4fd6e53b8c349e61bc9f43cf36caec13e3b9cd6a4b8b52a6faac85a946b72cde671b148694f43d2a23ca75493ecb9d93b0955bbcce301bd52f72dc9f418a94ae66cb0d93692b41a66bb26a13ef7498bb2d45aa6aa973849d524fa0c5493f3365afc49e1a32d3b9f8cb95b16629b))))))
(br 85
(br 76
(br 92
(k 7 12 0x45d2b435350f76b9356692b34cc50f74b916d74d6e2810f738dca1169347de628ae59584b8ba58d3b49d02e70feeb23ef34fb0422de64f9aea11ae35d663cc5ab5e1a20447e7e86d64b895b3548d3e34c7bb5dcb511ae17ed78688b95881565234d53f31)
(br 84
(k 7 11 0xc531c6692b27d8e33466b14314b56bb1ee281093798cd49ef227c9ba4b049593b86a7a2fe4a24ad74acf3c882fdaea5a494549c30b5ef22fc6bb1ce3411274cc96c6e5e1d72f28d8a48c4dcd48da957e6085f59cb763c047396e80841bde563044dafde63044fd0daca469aafcc74f85f96f4917e5a96f3508b5fc3446b1c524c73b9365fa7b414adaf31)
(k 8 15 0x25e4bc49a2ea0a558e2572f2558a27430a2d7e22d6ed7095646826a591a88c52b5424fd4512b355049ac953398b34d4b22a492528692e4549a08c7336a231d42256c798a944fa1a4290d13f3126e98d0497c958e31cbf3fa6c419e6514694c53e27a95a7d9a1d69f262f32632b4db044e85bb1e5e31cb534d2a5193d13abf28f0234c22d2ac50eb35d2ac71236393abf2489b17ea512f6396e5fb5cc228d2f25e9b60c045f8f715b3f5984dd1f49b5cc294a92a8aad2469f15f47dae3dd5a26d3f5313e56cfd8e34c51b1cc5728285af3d1d62ddaf1f0cd6bd0c569d6285ae27da7378b9312ccb72fc7b8b7978d2668a72cd4ad338c4088fb1c9eb14cd2fd264cc8b5bb5e5709)))
(br 82
(br 108
(k 7 12 0x4cd4327f2b1ee9ba2f2511fd4933c88f75c892aba8728e9222e35e673750c9fcac7ba2f25b0a044953340d447a8812a722b087bd866ea192b176a992897a96d7a4d044a8b325659a55494d4c25c925177414cd53310ea1886f22d0252d2fa487bc5d254ce6a256c73dd2aa1)
(br 80
(k 7 12 0xad22e59916408d33348b25ebb4acac22c6111285639764359b011012b52b63899b5d76424c3a1299ceda6256551ac4be5683a7b5dca86ba56c71aebb20e6bb345d9e64253395b4f4a25e37aec8b629274ee6b21176b9)
(br 92
(k 6 11 0xad35cc51ae314d7408e3611665f8b56bd4459a5622c9794e9996c4592e7724dae6297f210d79da9331)
(k 8 14 0xc72d46b98e46d3f65c5cccad2308a34f4cd148cd34d046bccc49d1f659c7091767288fb1c72984815687d47cc59588fc1cbf11f63946cb0c25a8774e89545b5e02892665253d3083291230862d727a83aec84a772ba087d21499a4a410f34acce5a9853d988cb3346397e24c9d659072b2ec4b92b388f7585024ce42585792d5654968220d494ce62d70bf4fec29093398bcf1a1aeb51e6195ae4fd971713f659c64b5496bd04146bf658bf57d2f25b416bcce023cc84cac5a89ec6c978b851b2cd799c044cf2235d12a48f34acbbb09094ce028126a25ad72ee0e5752d4d63e35cbb9e93b42657210c7808b724a47945496be6f0ce9b97c7bcbdae38cd7958d75dd04639ae32c5dcedef311e8f711e27b4197b5dcaa9))))
(br 70
(br 92
(k 6 11 0x1b5494945fccca717e739d6719e61fc8b95a0c2062e549165c61abb10d2cce6368f7425522a50d4b916d7109a29ea9287aa4a5dac87accc35eb3174252540899dc66a91a7c4fa42ad)
(k 8 15 0x11720e9d92545e3e49bac4091645d3ecd131659339d9269b22e26e662b432e2ecd40853a74ad44c0492a668b8fa4588519a95809271078aa6acd90a8413e959d44fa5745495821269196e6d22e2a90a4ae4a81484919eaa2a554227c92a845ba74205236396e5fab5130911e4f88547d7e6395d46d3131cbf2828bc9d0e285174cdea45c4ce568313f47d6e409264fd2fb8842f32668bc043f93345cd69f669154ac8b1495850250a63250a1cca2a95c5c4fa5f331ca458e540872a372f5b872cbc8f49d05ae334bb24295afcc71418b8672de56d784aa46689b35c8ba08d73349b1848b9984e942d73362e54ce54fd170a1b28bfa2cae12d9))
(br 64
(br 108
(k 7 12 0x1a67bae447e969792ad709dd8bd450b3413ad786a863d4d73366e27ecd28e57331aea18a2b5c9b9589d285eb41161aca8a25e774ad3a5089d285ea584c50dea16689f18f2f4d89f13ef312ed738c959666bbdd732524a45d2b27d724a9611c53a18e9f2ec9793f2b2566f50c24739e6718f538d0e7b9468b)
(br 92
(k 7 11 0x27ee747cc534c4bb5c7594e7b95f315ce20cad27e0e47daeb51d621dce7b841bacf3628972ec7ba7cad6691b10e8b6b92b4dcbb126d7394ad69c5c515ee3ccf726ee7668e73cd8a4dd2b698a1d7c8f27d2f6bccc73851bac72b9ce3aca7a1370d1c72b0bb174d59a13ee73cce36284bb951b10e8b25657e92f726b516bc944f95a668ad6991f1dca116597a3e47a4daf09)
(br 84
(k 8 12 0x565451f53110f274249b20e4b8a096a8ba1e4e4db14909ee3e8e5398f74d9eacb282849763d509958cb24a91a6d3ec72b2909ee1ac4598e5da1c7b9bebe0d73d21321176873dd1e5c53116b2116f4b0ba659275bcf63e22c9732c39b1d3e3951b0eeb3a2e4c656bb29abfa4e3b8ce515092eb1c75a4e8da66b797b5c4248b1bebe24e3e978b735d0631cf735c7ba0e561fcab94265cfd2f26250c7de6197174cd254ec628ca7ad84939167aa8471cc53e2828ba6645b14b2ad48ba66f52362de7e45d1602cd)
(k 8 16 0x41d3e5d3dc7997672844c7d074fa1c2ec9f47906a31ee5190738d1f39ca0a2ecb43c9c9288aa6b33496c249662cd276267276592649e5a9b0e2989434aeca928714c68a515250bb4ac9ea56d7af92b99906b513e728cb2ddae9d23ea191e6b91fbe8eaad44c241ead706bd7d3320e12424497a8b32547720d9a7315d4b4ea13ecdb2a6a7d0f51757d1ca7ad6523afa9283906875a90918e8726c7aaca1868acd56859936e741cd318e5d899cbd1f5bb5c9084fa3f1743946cb4e9594852f13a4ab5c3ad27b4a42871164986b1dd0a4ab344ea6d8b0119a3344a8baa6f249229c66d7517b489519b1508266b146ba4e66cd64218e66c5c6994666cac6989db29d45da1432e9a4adea950d3599966392b5dd14176d795c9612a1))))
(br 58
(k 8 13 0x1a5274248ba2a22e6a25c8b21e4e49612ad23698a4e84a741c57d0df592dc8b916932bb2322e99cd55a22a9a92345535569849998a714a9313042fdae4d9c53ad915a1164fbad820b79ea564dc84a1a6e95d044055172ad44fb0492ab612890d71047d90a021047d4045227a4ac049ac84d2314c1405123d43085dcbcf737b5c99a6db24acc5494146891fd8e599234f9b5210bb498a35b8bb3d4c591a5612a1)
(br 80
(k 7 12 0xc3170c3334943b92a63a9d0917648509639828b28a9b921256d22a4bb334c72e8f7116cdb285cb5cbb31c4ab2ce3be9bc3d55234d8e32cf74352ab70611bd52334f7459012ed8e24acd8693322c86c045da02a692b2ec252a5f45d176639968aa5642930f795a1a9084fa558f2324e7a99a22c4a9f6ba12a8f12b1f27a4aa429f4fd4e25495a1acd998b93364b35)
(br 92
(k 6 11 0x75a7c3de4a99aa4ad08b79a567d125224ad4f8a922cc36113eb88d7174934ad3f5483edc4ad9aa1a711ca13ea78a9434f453c7e6a1c6cd26ad734d6b211168687d2b53f31)
(br 108
(k 6 9 0x277252c3410bab89c499cc4389528507738ab42b484dc4e21068222ca0aa4ad98a54a0925424e2256629d)
(br 68
(k 6 9 0x27c4191f4fbac4fa6c759362dd234e95b0124a27b416287bc8cb74e89ea57215a817d2538cde3de46499155b09)
(k 8 15 0x18c8b1164fa742fcde9aa4621d8e72ab466ae2335094a8bf2ee4a3362a194e549493a1266de4329174ce6a8aa4b612669da4f496086b99a8b25e63a7e95c249a8ca4d4f695c5c1ed2b1178359d7ea5a5e24d9b33808bb0d7a1a664311692bcc43a0c6b87a8093d1763d404df35136585016b86f5f6125d1ee63c8c4948a379169338943302a2a1266ccce318e6b8732e8d7b286ba0c6bccd43be9bc848cb2babb31dae5e463d850166a4c66a1223ca4cbcbf6badc7599b23a08c721a95a7a32f0a951163362e50e67352c231ce2a4c548fa7a31ccb38a92b5908b748d351265ba469a904439ee22c9b5fa5e5d0d72ee4a35d6a99d6422a6a208b5308c7106cbc69951777d17535b890d48e0295116a093f5acf662a9))))))))))
(br 91
(br 76
(br 128
(k 8 13 0xe703fc9d1b549464bb8c28d524a93e4c48f435164bd66eb12d5f8b3aca5e43a124bc4abcce34db0448c7292a59cdeb29785997e4ad64aca6dce1469b21ca579b14575274a89b9cc7f4f87312a9b20d6a27a1de5eb324d5227c7325eb324d3a27d1b0a9418773996649c3c419664b66649afcb191f359029893743eba4dd0f39d647a9413ba5a998bf4b6376745b5c1ce12758aecf479255ae22c952cc84c5d0ed314649d319e89b27b095144b90e2052aeb4c6b224ee33ae5ec7)
(br 84
(k 7 14 0x12b23f9d4f50d49449e3e4992796de428a956b93775d2410dae6382e93dc88e5196e2d731c8216a52b5e928121a35e4a9e8d741d0d4f525c8849b5cc72c8d7334a5bc86b9f4495aea5a4d04739ee8789fa6ef521ca5798eb4253e959454f5354352b66895a558263892a8b4914a5ac3424cca46c9d9949d24cb22770f47ee253cd499cadae18e6ba3449d1b6bcd55b31)
(br 132
(k 7 12 0xf738ceb21e5687921c956b97143cad9facc6bae218b3da08d7a8b9498a4a38cb1a76d38f95143c9f19a4aab66ec71ae28250b5ca0942d39e850b4e3e35d41304a19bc5c459721262ea6d8e255825f82fc8e2fcd76710260c7c5290e5cacc4bd664f8a52e487408874aa845a94b31698abda45fcfd377195127b694dd411670f2ae8b12a5fccdaf2b)
(br 92
(k 8 16 0x435490da9a98b25075cd53e1345b4599515106438fe21c8b3288722cda14c6538d2b3eb9459a5647e2e2572545d8e6292b4d59a22dae18b4f4946b8851891f1948531525b486bb94c25d1ea23f4b48d2dc08e535cc218b4f45d25b4d946b98e66cd6e21744d23e9ba56868da4acfae54542cd2b7399582811372cc9f1666bcad0da78e71ca4593a9318e5998473b04639ae819289341c63c7c6bcac6bc36d643466cae6751117879173049db1cc59593e6ba84419ae6393331c5fa2e561ae653153e2961b31)
(k 8 17 0xa11599b8bf988a7a2e97c9447949aca5f377292517f3141d3eeb0a5a8287a0c8f2251627e762b29ba4a8b2a6a4acd2b73827cb393dcd0f1a737157459a74b8f82ce7a8ba1a9ade4892daaca8b499689f255421163d1847349b5c728e54349f31e4e35cf327dd631e6227d42256f73cc719e7311ca458f74f98e6913ea19d8d718e7bcec6ba5731498b33ccc71ae9d8a193cdd0d41e5a9b1318f8959a840a548b958951171f8b8c52561acd2923944ad0d5986520d0d45904959595b47d3a98b496b94910d20937a4cec86a93274d8f56044d9ea528874bdaf4919a21dae41408a517e97869d64a5a5b5c214a540b36a20f5959ae813948ba0e35e5692e446b8d77a8e335d4b49a087d5152725ed71668ba944f9aef5508d75c452d246d1af351356b8bf24e568b052cd55ac728a8aabaa48da35e6a9f43662d9)))))
(br 82
(br 84
(k 8 16 0x9ba4af32ecd74ac525ae5d8d795e349ba569eb941072222e959dd125c887a484cf22412e496d271a1ae41728e331ccb3343c99a43a7a95b5c3e91e4f4cd21c794adae3d1aee5b0a0497a7a4248b45c66cccd628c3796abf3352f22e4596b3d8d85aa2ec727ad708965b350219a9eb2d2f010bead2919a55b2559610659cf549266a7ced2d32c2ed06a4a67576b93b35e57211ae71a7e2d7424ff164ac65cfd064fd3b999634fe920bb2ba929993c391ee719945acac255764cd3a3115d3e9161f64a5253f4ae66410bb35cae4fe9299984b236495aece30fa4593f99a4a412569fa6621f1b4fe92612078a38c99b5e03310eb9f9ee5160e4cca7acdae196daaca92ac69f2ec4193799966d71c66bcac4f5aee52886b9dc851aed9438734cc7b9ae832ce2f41)
(br 92
(k 7 13 0x28cbf1ae56cd4a59ee9eb9442a7a3646118e69a150e364c77b8c751895bccf7166d331cc50e53cb5ec2810c73984f194d3a5895bdc99a12d324ac735d0225ee531cbf35cc35132231ea231d3f1a64bc5c6990a4bcad0223e9bd2c95cbd3da494b4f66a86a8453d276b8ad838f335e3e314bf24ed72867a5bc7d2fe572126a4ee1a38c95b4cd72b69331)
(br 108
(k 8 15 0x92adacd22e928a3d4904a2a7699e4452d0e51d24728a3a48a33366a0f2524c54394666cdc8bc1c63a2f254ad0361083378f73e95d848cd3dd16575351af493c837c9459ccd0910647a5a8b29e92a6620ab27d40d442cd17a59077b949293a15465ea10b3979ee519632ecd714666cad0258497946b0cad377292f41d37ae8d71c72f52ca3a4d0495a7e35c62b1c4fcfc27dee97caeba35cc74ac50a7e921672522e6b31)
(k 8 13 0x274972d435cf44ba1d2112f28d3da0b1c51596799d6cd12e63869759e6c5097a429d2d64e66845a0d335db5c5f8bb26641a2c22e66798b5419dcf56b88f2428127d962d517149b391e86d058e890d2a29d6718c518f3f12a40c5c20cc59ea3f2106b47c7d2b8659646b47d0634e6662cad13090d7978c79e895a7d1718eb30ae4198b5d27a34cf2811175d871cad2e9584825e4e25e76cb12d41a7a959d64ae76d309f3f96a0fe815db5c46d764bb1642a1))))
(br 70
(br 92
(k 8 16 0x49436a93174cc4b9f469a9c26e9e29e3e8b13345c9e45eae539633ce8a107499424f1ee71d5ca79286c98e81285ea45d21116c1116bf329a92938d8aa7c3dce34f87334c8b79a0c5fa7a5653d7394f2fdee31d1769c3c4e9365148b45d4f4cd09608d314f4eef62cd0d2ebdc71cbc59a3f3d408734ec9b21c71cbc42cf542909494d51598cac9584c53e53b3498afc53cf4879a84fb34a493e86a2f4b08b4f926731428d902988caa99283c95429d0250a625d26277a28814c4a16a452d37a4e362ad70c74088198a42ad)
(br 108
(k 6 12 0x195150a75256545a4a629b1464b98e0f3312053e8bb343d4fa4787d6b81f6c2cd35d02184a29f435d068b4ce6235e82a92626089b40a74458c72a48b30ab4439464548bbd65ea1)
(br 80
(k 6 11 0x3dc4fa6c5152aeb12b0904f92b2b4851784b4c8b8fa07317c7d26e56572566d84b1ccb15245d2b978a94390922e9ea0e9593ec123615cce84aa52ad7)
(br 132
(k 6 12 0x2b45692a42a2e90a5666895a558e54d174adaea912b928814968a4ece747c9d9cf454ab0422e81274ad2a5eaa2a4a35c56c7cf55152a89)
(br 96
(k 7 12 0x3cc87137311ca5493a22d3ed709f5991e839074ad9a4cc951169f275aee716671a0e1d6b366879224cd4c5362a4794c4890611f48ba5957aca7b610a6308fa45975ae9311e9fa5e458d7334669ae759f44d90683a2e9e35c6b9ee9b3364a33531524514e54d9a44d9ae93a0897a1a92a62d72830799cec4951722ef329e92b9d9a1168baa49d11693a7daf1f)
(k 8 14 0x11722e7a90b6509b8b967451ae9d2b44853e4088bc7d2a4e95a891317b92a2b4458bf011162f8fb315f98e3cc9f31dd64390f4ac9f9064fde61339f98e314f93395cc420dea20c95a2f7132a044aa2b2113e95d04418f33ae8a26e91cfd2b45dea29e44bcd2b01668cd2fc729497a93b92d2c7acf44399a22d7e22ca4a9d179e86b46e5f012b27aa7a3c99a22b1721f251bc7d3b93d2b2a2c951511665394ba8108353895a1a570ef4920d1620d499290d4ae673128a8a91b929155152a52d2f72d05aea9))))))
(br 64
(br 92
(br 132
(k 5 7 0x5d257250da41a5656bd425cad699aee511725f2b6999a85)
(k 8 14 0xd734ce31ae7f3dc8912ec50c19aa2aa298a728e57b9f4568d74f8d73fa1e3ccd78f8a92b44991262bccd31caeb12b6cbde9e8b26a8a9a6629ae4ec931cae747c42a968ab4c21e6aa2a2a72b5c759cac5a792d47c87b4c50a3ed7316d6a728a72853954e5314ba394c5a68e52b266a7b714866a514698f5298d3539748a98a4295b6508b25d8a669614850b4dd88411ca569b507314520baa91aea725c9b2b4c212ef33acc73dcfb172b2b0ae2296e731cd7c28d7ce94b25e7a12e792c2516e26d1496c9ae6518a63a14adbe8b328ce7256f338c3cce795a2ecd12ec52561f53ec7236d72e871b642a67a43b5c4f95ac70c74f92e4d946545eacd9a841cac7a8ca62a7c45a36d72b6cb2512b6099a27dd6495314dd2b73873cac62cdde64dc90cada627c930e53cd643966e24c8b20cb39294d98d2d214bdaf33))
(br 84
(k 8 16 0x31caca9244a6263bac2d4ac9ee909cc7d65c2428d3e15a95906f765bd422f254c5374f931167378788b8f86526ee52d4928ca5a9cb4b3c828a3ec95352d4f5a49074b21e83906729ea5ad650e2eccb0772b5ca5a9ea7305d929ca1e4ca7aa4c3696a830ca7aace7a4cceb21e99a4c75ace5e0faaccd484ab2b590b5c3e95a282412836122501107b895b1511298a0345082b091222c892ec94ca1f43e95a90a82892cb010fb315a8ad191c09046ba5689145566fa9aa9b312ca1f69b0126a9fd85eacd)
(br 108
(k 6 8 0x3dd27125acb5d091ae26e4f4929242b143d65e5192f28cf7378873dca33ea84849ea21d2f0f24dcf54349f4b6b9174cd095064e9d)
(br 96
(k 8 14 0x35c34a3f3b0fa66b9c84cb44f9766683e9a4796b9258494f505334950924c62a4a699d93d56483baccd425ce3ad274265b6118e799c64dc9f26ebb75887a5a9b21e8fa1e4e1ce8f9241ae7a9789b4ad0d438b5909a4b69212ceb2a29e5af4927a45d4532a4a0bb3d628d75a92a4b51f39c6b9364e92ec52d49510869134e719a8aa4a552d473a547a35c6ba4c759ae84b9c668ba51a2a92934ea891ee9792b31c93a489aa546b9369f31c930d79a9a67627c849aeb331d2b738cd35e3f31)
(k 8 13 0xeb26c315154d53a0b4695d9270b48fa7a959a56a2d4fad722e538fa196f51ea75a1c4392f0fb215092a1cd3ed75a9214bc5a916d71164a8a190a5e9b0b5b48f290a1d8a25ec524e8714145d8e65bd4639969b1a621c5a9e521398c214f99c852f93899c84875db5d3a21c9b56879a2c419464bad4629eaa291f3d69a3aa547aacaa2ab59b010b2a9e34eae4feb2574cc6ba0d6a10ecb0ae99b5d3a28b7d16a7556895a4af72573d16b2124a53487aee9da4fb72b92b36b1c1b58e9093747e2e514b51a44292ef521e56d30b52562e2d642274b52ee56d75092b4f4369d5251a66bbd47aa743aab44acae999174ad06b50ba3aa551309)))))
(br 58
(k 8 13 0xf20bf3ca2e621a6825051731c5fa2cc2ad1ea848f21f5092126b90469a09254d6629d0c23790e5049ac95177a92f6b90d3e89f13e4ad8e3162e6d1419ea4a62d74349ae439ea62a561225463a8c6393e4acf52f808d313e274bb4ab5c6ba12c590a849298e424eb4f8a325c84839a3dd69f31c4c4f23ad275253125cd284a2d6a334335ce22ecd8f92427dae7927ab09c662c252a2549f2965dbac4592a285d643c9d094eb04759ae35c7731c63a84ad23e7a95a95808eb1e627dae24a9f75a2cc723e439ae75a558218a92d7431d424ad25609b462c8490a025698262a561289)
(br 80
(k 7 13 0x2ecb511f90b4c92a2a2ec8314e936b90965aa425cb52a46b1e67a34e5e41cd37b93590a7c4ad721b4774dc3454a42a08f58b8571ea6d316122429348cfac71316b92f1af3d80845d76d73ae4222e7720c8718f4d0831f90e8b9761295)
(br 92
(k 7 13 0x22c3698e45a6c97065458654554e9f18e45a246392f2fcf74fa743acf34593a4b9f44ace59a835a2c7d328eb3dce392a2aa922a4d5154953e17e9e90f174ad166380d64a7aa2aa90fa8ba568b31cc36112b4f5ca47c8b94f3d9aa2b2111553a4a9992b4593f17e9ecd52b4f98e4cd3f35c9f4ae1b31)
(br 68
(k 6 13 0x6b93675a7c29c62a2a9f6b92d3cd3675a2cc70bb1fc971553e638759372121c26c7d4599545214f54e9674cc30a42973352a56c0436aba909011752b09)
(k 8 15 0xd70d64b95af519a0da3eb5ccd1a9eb251ae66c545f535535ea176121ad9a9510e3ad0921cd71af675f8832caa6bd43cceb32d1491a559a2ce6b23c1949d9a92ad79e8e397c04849074ac6bcf46b85d84ab3854a81f5593292ad73366a1af795256a585498ac845861224a7d2770d668a5a5ee5292b517666a1295454a59768dc95af41097719e64593f2569fbd59623e571b5496389314e5ae846d12a830ba2fe6aa6d250d4adaf3111e10ea72e95729d2b3e9ca11e6d1c67d928439746b9f62a1766ba3c35a2e3eab29899a75a2c973284da7cc71274b53b4da2c49c9b25d16639f56a4546d12b5f92b4350e90a2c3597e849d69f136c74eb04929ea56841585820414e95a5915361a089aa74ad1ae43aa662d9)))))))))
(br 121
(br 76
(k 8 14 0x2ccc514627d3a698b534c52a74a362c04879ae5194e40447d4a4d9c692a1f315057e4fce72571f314ad2045fd059aa912e12e5d12e6fb5931408b345eb236498a866a284b32a5262cca327c8f8fe4fa9c54ad6aca6abf7588b26a40a7c50a9c54a5c4f94eeb1594c5026c9425194e879385fa7ca36693b4b4d924ca138c4faccbf4db040855392ed3408c518aa334dca28d160eebf8684493b3518298afc3993aa713120546e34f840b9ca112e4e9169331445b5d66b9)
(br 82
(k 7 12 0xc517e8918a2b4b32ee42a108521c9723d0221c8f45890c3438a6290a7d7e24e8b26290a4e9d09d4fa5dae62ae427d9620ccb598d7116b35c9312858a2048ba5d76d910e5199a24b8b17f491773331a711ae629665da06c20d645e36bf1029f25e023144f9ee2ecc5ae9f4599768b18a2fcd7a4c9426f495f97733988bf4ae42a9)
(br 79
(br 70
(k 6 11 0x41a92a08d749ceb8b89b99916c12425995a45c4aa2a6f22d82a115a5db64242cb609763345d19a6f5faa47592e20493458972756626c8f5d8bb43c975f94eb9)
(br 64
(k 7 15 0x4cd1722c98845ad466a63353491f2c33d4c6b225c5696a8b9db5c22dae93a1c47cca262a72ce7a44bac6597659a6c5a95a5da8426d76334d75a95b0107f1829728d665db640ca8aa8ac12d43348745b15ae485965daa41e64e759ee4b849c5cb515b250a443a2a92d843590ec5458731068b152e7538a71174d94f371129ec7d76718759e48ba4a9729e92a8d66b9)
(k 8 14 0x121404c118243e66629079518a418aa2a6624b9b25d0eb3358250a036517e66866aa4b93648a3dcbfb28cd2fe9a0eb44b0501127b98d64ba62a936422576b92edac314cb2ee62485315c9b2314b539462c7c9f9cb3d4c58280d6420298a42bf2ed521c4651b48919a4dab4b51ae75a75826c85d887d257e53b043054f3123e9ec85721a653b0469ad4b912abb50cd432cbb548eb26d8235c9b3ac66a5ea912b01485426c87325c90a2cbb116a712ebf5ca4c4d490a24950fe4b935568574492a1c5314eb5c3dc8b6ba4e8723e9e93a4a912eb608ad12a43b05b22d43edac3ad826f11e4d9d67aa4c4c48760cd54275)))
(k 8 14 0x17265a9cbb2fc6ca035908b25582509b2116c1286fa7524a478fe8790126e98b045aa4ab9be8d7334cb1b2bb17653ae66a53c5daa45d9aeb9176d9406b2810a3275822fcd7335522ed426c8b329d721464eb04a11765f99aa936429d5286966b937851b04d9176a119aa9152b92e86b9d6c12e5028d04059a90b2ca72ed5216ad327e7ba424ab2c7aa9cbb5092113a4bc346b976a939453a2d722b4bb6c82548b399c64eb04a11665197622d5ad93a8cb2cc71a8c21eb332d0e2e4ee334fef71728f066ace2e7b8fe1827bace5e45e3e87a5c47dce5998a47c8f6985f47c8f759ea4da9c2e4c5978d325e3e1164baccad3f91ed74084b9466b9d64db04a11ae32ca32cd9aa936440a421de1a548cd35d6635ca745ae51a93))))
(br 76
(br 172
(k 7 12 0x31cc50d7b4ae4849b25c8b9d68c533456b1f02810a708125d72b34f853c5c2d69255ea6b36b91f4961e29eb329c6b9733d1d66bc95cac109b5a9464eb3aa685ad7459dcc9760821e4eb31d64ba9c9b6284ac2440a129b13e59bad8f0118e6c8c75c8639cab960d4429d7e6398a45525315b216653b16025244fcfcc7609253157331)
(k 8 14 0x1315747f22cc746c638f231d7f3d0ba3a915468c7b38c79ea54f722e63a1acd19a2e58ea30cd255ae1d6c13154e3ac7d334b90fe4793e9b6389b1f4c5304b90ad63946cd2026299a4257260a1c6299a609095ceb46b94e5984da7d2b146e54058e5dd0a04a19522a4b9868f79588fa1c8f0b943a7ceb22c49c92cc55a4ad5255d2b5ca6d8e434c75182550ec730413ec13150f273d45f98a9b146b9598a94ad0d53c8c6398231cc14a8a7172d7262c79e9467b89b35d7e35d9a1ae5398f4b0b96bcf4809aebf10629ca38795a6bb37662fd3d3dccd14e69282388b99898280a1c7aa62848c14c5724359bad0a728e1e808bf335ae5d0f759aba728bf95a1b951ae9e9ee5f99b4dd08b92fca3172b329e4693))
(br 70
(k 8 16 0x56a028908b6b957205d6849262b2a5a7ad74252e21ceb33422dd64399b99166419ed15518bf21c92a2e45bac4b97ed724aa2c253e267274253a22c4588b59926d74255ac10eb42566267312cc9e92ad76588341ccb2b2a58959e91b2b53143b5d76424d710e6b8f5b39245997ce31273ad096083f574ad80a422143f99c4fcde628b5f91712b096389727ca313e6ba56bf256c766aa41014252ad711590b35764544cc75c5d095d9469520e51a2cb30de849169f6092545d0963863a1cf728d5aa115a2a49d19aa326d7e2b4bf1024ad1750946cd21d0926d76d91ae4d54535d66595453e866a1e21542bb26c609aeb38b8bb2b45d8ca42d944c6e22fd53458490f19435d6686e0c59a1a7b18e6bd5cabaa21769f2fe8b2b92890aecbf2566bace66262bf35d4eb9)
(br 79
(br 64
(k 8 16 0x18e628c74e8c756c0417656b1e122d57d48d3590a845a9160b39e9cc518da41a1e121163fccc9749dae26292994aca469acf48941dd647d071aead26aa366b04424c553845926c108745b1429c7f45ad5ae48462a6aa29eacd1ea3ea8d9628c875d8524c54dc5cb519a98a8b4108fafa8a5ac258ea915212b071dd274249b5d966d912d5a94e84887aa3599293d484791765a94e92a123f12184a1c9ee3c3c9827b9cb5913d5a94e849494f50f52c6695b5192eb48a2a35f41d494cc639823590ec539498a0e95d14f5056d2cf22b5ee38d0e51c96fa31c6394c3d18e539a45ab049289b5d92b5994f451c6539fc25d2659b5cba18ecd0f266cf484a6692a8cf719a24b5f315494ce96519ef7d1ee29cb5495824cd25b0933a8d648494b92a6723b28e31f4b529c5d89759c5c609ca1aecd52ea32524a95cce6ab9)
(k 8 14 0x2c32324c574ad5fc04b995a4b9c49aa2a5ac846397631445aec80a9d7f310cdb98c5ae92e9896a24d5a494d749ceb4eb042b612334eb60a2422c9b5f976d914e1fca9274897597630492d84e226ce527b359083d91e790e27d2b662b92c6a18cb999067185ab34f70cd3dc5a5d21a4aa427bdf4de19a3c92b4b0a9254bb3d3dd21498c532cbb31e4632ca4b1c45b5e6aa109519a426fa6f1d684a4c6b9d63ae621cd9b350896692584c8d8227438ab5b2242be9bc7ba7a90a4c6bcd463c8d4275))
(br 73
(k 8 17 0x971521370f5a8f71dce52555acb1b2196f748552728d92852a35d1f41d16bb25650898c3d6a1dc9b5d90f45d72c72fc32cd72969eb148aac24ad42a0a42cd548892852a868c1314bf45a9c20d4e5998e2ed82404b32b4c1242609b2bb0b52eca9af8dac78489eb952127a929069593d87b14a30ee41aec95acc87a56c75c9012a472a56c77a90f1fc8f4d8c52e456912c10a72e4b3438c12e4f229d2b591764b8c1315173d12a2ed4b8f8fe47c85ae0fa45aec242a195a1eb513343c83659aea907f5da6c3f9764dab487a8d9a811665693a2ccbb7599a106952d52516a56a261215a81226024f4f71af21508d7335b275)
(br 64
(k 8 16 0xde53aeccb1074d901658cb3988faeccb41d8c2a501ab9964791f23e9623dee90acc808cd548cd609b22ed734329666a42e321e72a02a307122582225526c87aa63254257232cc580925166909cb0930eaea4a5752139613c5d6853aba92acce3166a1dbca19c6518e3af94328ede7f1ca80a3cb3a969099b1f28aa4c3efa284a929c50a125aa4a4958753c7c84a4a5a94f0f1725a9fc5ca3cbba10faa28eb9899a2d6025083ea8a98aeccd549b212b5dd3c51c94b529d7335136518830fe9b5d8c5538d9314c159901284c165c8c5d95a2b4a31d64f5af490bb6114e51a2531608ad43ce518ebb14341d7659b5d52314d72d459937170c15d9af4f04baccc7609ee72aa3255c8b335c51936bb6c8ad14355d9663ad453b160359)
(k 7 12 0x80d0ce320c2ec5dd8d43419c66f1828085cd0d6338efaa689b1967350c8338cde26ca72d4bb591495d99632c7239906494b5a989531e8671cd43145d4d8a0c052b2b57e16a56a5483a749b5d93f22c954354e65c8c2558225542448c1284ba1662b4a32764e275d666b04a1142d99a8ad15a9527484a242b52a5193ad91664aa864675))))))))))
(br 121
(br 76
(br 96
(br 92
(k 8 15 0x398bd648b9752307a47d718b8b748e366d25622cb38d8bed261e2cc9f2049d08143a2e2e22427d46399749d86b144f9494ac9798b1b0c5a4a7f0f5988f9b4810b39588151e3e450bab293a45b162f4514e4e8938b843cc6360844693f71878b30af5393b1712e27cb627cd257c3ccb351270e4629124993c4bd261cca325dce57a9c13edea58672be4e4bd5ca7917a2cacba25c43d17bea6b9d12fbe8512e93d5153587a37491a4ca15e8922e3ba3e57a9cda16e49d9487d453509e3dd2f39a4e4b97411565a2a6a250afaea8a87a2f593eb9420d662753e21d1639c9340ad44c431ae9470ca5aeb4e0aa36523692262bf2ce1a50d2b434accc43e8166a2927724d0315)
(br 102
(k 8 14 0x1511de35d957d1163c88b349024d13e45146958bf54c6c77a361f6ba1dd27bea7b17292be8451f6da9ec3c54a2e8789ea3f1762d1435cee24d361fc933ecd45794231692136af126bf86a860c5492053515ea49de9aaa497c349f98851d3c266b5cc42a6296c98a924529691a2eb5a1e57150ee448fa5251722e3613f498792b43c40c5d8a22c9f112818a87715e51a7abca247d9a9d4779459587b54e6a27ca993f3587895a3f4513f358b85a42b951144fcd61a2767739c930fa3c8eaaf2862a95)
(br 87
(k 8 16 0x26a8aa3472a6a8a97422ac62fcf74f566751524b8a9938ea5a93b49e2a2542e8ca3aa7693c54836d15d524ea7296a2849e97f819aa2a6913343d174bd3650519958958d9154d4f64d49a8f74bd3527d74a975875255356b8ef47c54bdd2f9d855bdc91a6b674be4e7d0728b47292a7d8c87d26ad72ce2e4ec9723f278783d9f549464b350e2b5923647e2e8789392eb327ca93292725d675653d45d0f728791cc8092f02aa445a372724e399f52a2ce59cad438ad149d93e2b2ef22cacacc97aa4a0ad78915259cec59a7e2a25ea92cc9fa283dd3d1ba345e54fc49ed532b29ecec87a7e6b31)
(br 147
(k 7 12 0x772771f12a29c97548a322c9759c6c3d917171ca1de928da2e26aa32c5598fbac37902918970a48dd25316c88fbdc9f3b94220445b8d4623e772856e1d677284b70f6e353a1c8da2a87a761f51746d1543c59cec5b9666bd5cee134979de5a4550f6c9429b)
(k 8 14 0x43cf74dce334c2a5deb3093364c54a90fa2854c3c54c6e6a4cd2b3dd2f1670f2fe2b311461b549b2a6a4ad164ad354a89f984f722c97598ef4ac2058a9acc55216654da44b953734b44f967018f87509319657450a927e56c52d632594b526a2d4d3811f4a5a7e99d646c88a2a58a4ad1f4ad162e13362a6a5a9a44a9f4498934aa6b3186b5c598c52cca1958a92cd35989374bc72d4c4f97e979573ba761fd2f49caca7a6e5665f498c8e51cc4f9036f13e8da335d27645aa63e2844129616b4bd49a472a6a4d52a7d26b318694b1624de96979a459a9658a5e7d0d72ce568fd146b9668fd662eeb)))))
(br 92
(k 8 13 0x184ee4556228c9726a6d98c34275622bc9d566a24d4a327662ef1315196a9f11b262a4c55de1164c53f15958a2a4b71574a116e818b8934d4a8c54b516a499128586b3429d3d28e3e8d951204b18793b1437352ca7a63230d68f91e98c6454d4a2766b0f2a25894f5094998c55de162ef1df151cb0f45824cd6a18e511655c963eb123e810ef4be9ea18bb4c4088b58a623342e99b3d28c51ac42150201067021ca43ee28111f5184d45ac4aea1b3125686a86d2146b121aa19c92316e5393f2b4cc8f9cf1945459c6ca58d358a5f0fa8b148f95e4c53e295de24a972bc9d2d566116812862e14a62bbc579de8ba2c4094e4eace3624c9d314812ae53a6e53e562be675118a52cc61ad7)
(br 102
(k 8 14 0x8baac545418d836a6b318a94122d159590f4fa2eb724a525358a94a1e47d4a92b13f0f46e621431746e82a8abc36a6a4ae6215f1746e82a8ab493a665f5694cd6b95892a8a52abc57bbc26d5f3f4d61e09b71926af25e7bafc55b149aab636254a53161a1048ba3687d248de045b95b314094924a62de4349025a89bb22bce552b0d061bc965a492715f3398c549292598925bcc6e82a908fc6d52494c508f579a7150ba919261646d574a95b95b2bce35189369c6dde22c9196e9f2a45b8af2ad1654c6e564dc7a9268f47c51c937784da3d6eaf1de4d92b4dcee8fb4c47cee176b2699d6ab8b84b23f5311626a2a3a9dc8f9c6a32465052b92898a6d2b8a96aaf0ee4da5647dc675aae1ab1)
(br 98
(k 7 12 0x50c22d0eb30a35992a21d2554afc8ba0258adc5493a8fa6e2c62ea726e8ba5e9d8b7146bf1b2699470f98a6c458fe204958d89f45e0213b99a573145d1f05fcc6d6a39031b54898cac516825147d4092b98aa632d71662cd375b94e3ac8b28cb729d0e45c9baac8ba1eb328ca74d898aa51f46440943176bc9c40a1e8b9312063211f5f92f6bcc55222c97a8c348f697a7602a5)
(br 95
(k 8 16 0x4ac759aea2d442cd0d4e96b41256868ef4353a56cc457887c7d153f8d73adee4950f4e91f2364fd1b5288aaad5ee315e47d4a39d36f711b53d2519d6b4dd6647d0646d1f55a74214f6525357a9d64d8eb26c6230a9e621155ba4aeb35ca2ace7196b48e4aafa0aa45792f4ac38ca2d9e5e958a0ade7f1b25613aa5b396f1f2da2be8a528d7b396f175489fa571b2571f15f174a8579464bc7d1722ea9a7e295ae75a622b49d2968b1b5992b45d1f4f95935c9b07b75a9452ab2af14b3186c04574a96152a5a95d4e4a99292b46e2a11792a2aa925695a2895c544555e69a6e6226e8fc34b315e8fcadd646d53021d6e91aa63646e2b3f15e4bc5deab1)
(k 6 10 0xa352c8b282b313da0c5c8d853d2d0d9891ba0aa45a8b5b888728d3da096752ea298c648da7a46ece21a9dacc048b93e13f2b45e3245e02588296568b9c541205012c56ad3))))))
(br 88
(br 98
(br 139
(k 8 14 0x4914a5bd4c55d164da56e52ba15d2d43e733d0cb9c9528aa3c47d565991f4ac95d4c296ba23d4f32d2b9ccf55e47cc8ab37f394564a5ae8952ce72a5cf54e53d194ad372ba23e72a5cf56eeb136958b72ac9587efe1035951ca515e8fadea627ea3dcd414dc8fd8c579a74f26ea5d64ee1265b9b4aca04ac982c0a835d5c67acd28695939454ee2dea64e67a25ea5cacbfaa7194f5d62a74f282a5cad3d6691b23c669528152d1423ea7334f2156932845bc7d16604ae99a8a9e4a396e137597392b50e4687ce55eb915e598cb282b7586020b91ecab77abccb2ce863accd19a4db045bad41fca791a8e5296eaf9e8c114ea92d4479565cabe3327)
(k 8 15 0x14b166e726eb716e5fc945fa6eb529c2b6a5d3d3b7797f3303ba2cb59fa9616a53ade6e5fcac2baaf928cd5a89dabd4f2f1d69d972b58b7a7827abca31ecd3928a9b356a294b95392b5ac5bd3c4aeba7d256a717e95ad6031f26e29cb58fa5e24f53598b3a5f5d25f6f266a952e571917e23f5d59d4e11f579315fcfd5214b2513b549265196e55a2c2a527579275c8aea4eaf52a9c8fa4a55c934ee9e7d778e71165bd2a4bd52af0fabf0fa5aadc39a9e5a87352ca9a6a9e560fab72fca759c6c32ca928c9e698a321c9b2e449a5a2ceaf54d5cd34584c4cd2e67e7793c575df573e8cd4ed275a8b92bd270a59d8932fca998c3498a8a9da4eef53c3c335312e61e2fe5e2668dabc50d5f27262a187d49942abae5de53ca2a765cc9416eaf349433150e7e15f8f1c48715e5cbbc4fd5ebf16a53cbe5633493aa4eb28d6715))
(br 87
(br 83
(k 7 12 0x395174ac989d63bd3147e36434eb46d2b2e92f3ad1b2432b338ef394a69d67a874779cb6f2e5213dafc3bd2b3e917456864ee622fc41946ef8f8693ad3b4c61ac125675943a292b988439b48d5c834a556ad32468791f4a9523b93b4c61a2471747e5649e42cb)
(br 90
(k 6 9 0x12b45d0d23295953868691fe42cb23e86b04419a620d829f11743d7e23f4f4eda6e50fa1f4eb242f55f90d16e919212ec5d9611f34d3d594eda695)
(br 62
(k 8 14 0x13b21f3349d1f46c47c5c9292b5762ab92ba8684dc353150d2b8a88da2e4f09b86953151ed2b15341929714842352791aa5ea1531b45d0f262a1c548baba2dd53252e254bd68acd0ef0ab779568a4c498a1a55bbd434ae2a23f6f4ed21614149b34509b77a36868e7154ab04958ab1524ad2a8d246559de2e12a8d4b63e405434fd219385164b1711aabcfe1ecb24277973496564950d254ef1de4a97477a96a62472543c54a54ef4688abbd7223c1ed2b9289d8a9ea4ac8c5d1968da563da94eebf)
(br 146
(k 7 13 0xa91530f0bfae8bb54c6c4b89d936959e59a4c57e65c345493e8c8a98d923294d30f64d956bf32e1a5313f9195d58541a391f4993f0dd6e2369faa54a2833f7a8a19eabfb195d1966697339ac865a3c56e471f1ce8c91949a4652d0e8b171425c91b47c26d1f170da52c359a1ee9fc5d1f43d968b)
(k 8 15 0xe54a94b0d15977a571912a77c6c4ad5249d2a2e50d23ca0d0dde50ca14fc5477ab69e891d1c65a945db385cc8ca517c753349599659a187119a5f9744ab0459c754ab2e3e12b2312b4724ca58689194b671d50f0a2a833d286f54a923174a53bb2c778eecd478bf1eaada32cb04d976bfa797266c354305d294ea32d6e66c7c5f8a1bbc7766a3c2953e32d2aa1298b70a1d5d41a7b945661aa1c542a59a5f996f52ce2a4ef4785f3355951c932de3e59ccda1d142a4776588f6691b5fa946f1721e8fa2e4546d5c90d1338d88f8bbd44351246d0646d171ed1ea50a94ae368bd145ad5126c8fa789b95a871566844b95454545663e8691fa2a62956092710d8ba4e8f96c9388d8fc8c23e2e4864e22e8ca9545242958fa0c86c3d968b)))))
(br 153
(k 8 13 0xf74bc5dbbc6589343d765b854b2d7f310d95d997272368b8b527ea922e9f29d9625ca78ef39537470731fd3a5a977232a292a4d7ef511747a9e9f91749d3e29c9f6089badda646c8ad1c9fc8c3599696add7eeb2368b85ba2e8f29c9ba4e9f2768b8a99fc3d9614eb75153b16f31698b3c5d2124b1b09f96bac4ad9650e5b4524a95a7e4651bab9eb315fa9407d5bbbca98d848576ef262b78a87732cab1465dbbc77a6eb78695b50cb289b5a96552cde2e53c2a67f314dc58d9650a770d87b343952b39d4e3953f4ad175b95646ce545d7646ca32acb76693b455453dc9fa5e972dc778a14ee1e4ee5ea76989d2ec9713ae70bb3b8bb72a2b573d57eb9)
(br 65
(k 8 16 0x236e523f2b09722d6f1704f49c815288b3693a29e9dcacfab325e93a3e87886d5d2b45430d048aa8295c9410f4f5062a4ae4a4ad217a9f49587f8fad56e3dc3dcb730c9492a8a20a5649dea7d1de7ba2d664949f16af755b342de622ccb726e4e6688bacca775b0454896c5d254e89b9884dc949d1524aad45493f5a9fc8f88726e2e977a91729cf713e8691b43e2e3ea75722a27d29c2a4958fad5d6bf0a5a291f9893f47e7613b8fadd4b3dd161ef2b47cfe2fc4f97f2b0fa5ac7c47852a2c9d4fc5dd623c7f2428bb9c8b9318aadc458fe9f93845a4aa9274b53344f93b86a2e9b87b2c879de9888fa5ab713a9f88b95b2c4956e47d6b3b4c54a2d48b29c4f92e53c5dd611f4fad447d3f2522d9a3942946d2361a90a9c1b4ad3c93aac9d620477a2c5c25cb729a90a9e3e87a2d72d3)
(br 54
(k 8 14 0x304d30d95d8bb6987939d7f3102a9cb4516e95276969ca4aa6d832711722ea7a292a25427d4eb769827e3ea71f57eeb10d458b78b92b50d4107f5987914c7f1a5de8b12bb29f62a2ec2a52691acc49a3ed31668fadc438fe48d3e5bd8c8aa373b11ad2abb3104fc1a2a3d9a75992859c5c7d2631527725a2b349e8b7b29162fc3ba3ed35384eaccbb4ed3156427a563db344b92b4354ed309f8fafe4a2ae770976996e2ac9759b645bafa2deca46a862a24b5d12ebf1166956353853c7cee9db4e8ab9)
(br 32
(k 8 17 0x196771fc86adce719a69bbc5b95734dde34e1f6b1ce3963e39cfe878cd77d7425d762ed6e6084da5c7f26e7726eb70a13d4fe3b8814baccab668eb0eb2963e77a874528acd6991f43d962744eae44bbd57f171ce1fd6e22ecd34dde3d57f410eb28745698eb6088fb4cc12fe562fcd31a71743dca34ddea70e3205de5153b49ceb6083fc35963d4eb5f8205deb71de771567f669f44d92b5c91f26c77a95a616f63152f50972de1a87cdd9a43597251ee8f8fe878cd34dde3bc3fa3e34dde87a2cc22fc25cbf2edacb5a048a92a7aa4c5fd1d598b8f52e4cd928e51d7171a6ef53887c55454953b1df273d45fbac26c935b8e73dcee2ccfecd3e8bb32c4b20446c7f25d7ef521a23e7d45dea3d48bace2a22a8b126559f44bc5e8a152f54de4acd14f45a2e2fcfa47cbf53bac928b32fe2e53ae76e57)
(br 43
(br 219
(k 8 12 0x117039aa4b58d8fe46d2ebf32c27d9612c59a04bb13ecb43c9c48cb7ae8a325e1a0a68f2567d10254a256a29e5ac6c599565dc5dea4ac5b9963dd1759d3e2a405155048da2a879f45596717a28ef45c8bd741dd4244c345baa44dcb33d4ba25c8a46a064acd2562d682224952b2b323e2e27eb323d1611eb727c2f96ebf3e84fa2d2d23e4fb044fb4c95afd4eeb10f5385d2762e1665d97f177a95d43c6697f17a2840c5c5fc364a43521364d32fe2ab9)
(k 8 12 0x1eec132c77b4c5b9454551621f15514fa43d4e92cc41478bc6c8ba8253a5d7e65bd4919024d8d95d96b51d5313f2165c9c515254ad218d94f54d214ae2a8794f1134516655c8c9ca8b6b1575991f69d6453d77478b89b224576f24396765159a5aba9caa32512f59c561acd14e8f92b5045b9f495a9d7e2b28f27d0d484a7d4d9611e59aa695a1b4f4bd1f66827d4f1f69bac2ee2e87a2a494b8a1f454559a25d7e22a47d43a2c5c43e8aa7495a6b9))
(k 8 14 0x117262ef13aa6cace324ae725e25e2e48e368a88b25e1eb32aca9a2ebb0ef29c9b938934b51f75b049091f868f54854d778a6cac55d4b7a90ea6bbd6e43d461ee93d3c8da4eef2964bcbd0f5992f47d56cd14e4adee4aca74f8b728a92a9ceb13ecd8f8a787845844974ad53ae492b35ded30faa18be24f4b50d3e3361e8f89dc3d1f8692747ea627d1f90b2c50d963e94e4ad1f4bdd614aa709d529f6622cf170fa53a8321236ef7a8aca5c9d12ea71f572bf))))))))
(br 82
(br 80
(k 7 13 0x4d53f1667b12a77a352f12a398c54091e2ec7323cab17662a04f62ee5e4cc8312f5d93d4ad9aaf46c5c9984f54e57aecc53d91a45d3397c6c14e99cbdde4bd6613f4b13f3d3dd2f8b8c58688d1ed2f314d387ae4698af6b9492bd9a1024ab4c49b36361a73b3361b210d2599024f89f25c4cd763f912af66855b34b76b8bb22d8b01)
(br 128
(k 8 14 0x1af1f2caaf18a9f25e4ecb73363e8c8cd8d8fa32cc52ed174f0bf3da5e4f8cb236bb316ce315162a68d27d6e314b2a8b491263fabd9b1726e7ba2e93893947773d85fa2f774687b96f2da9917022389ac974c53e12e4dafc57b14bb97ccc42996334e31fc934187d214790c497986924d47b27c9ccbe66b523e3491a4f89d2bd0d0b3a2eafa79ae2ce5bc5e8aa915299a2e53a549f5f8bb15e9f22e8fa428b0bf3dc7e4cd1735a8ea96583490d4fa9e8b1651534557a931734aa2cccb566a245162e27e4e5244ba0e3e2cc2349f93952b76b89f53c20a931726e5595a5dccc4199620e3e42ad4a4a3e8dd159a22cb729c22d9a4e821d16d754a7d8a81)
(br 84
(br 144
(k 5 9 0x7f2ec8b1534bc9f6b99b33272b513557893b2cd7336865f56d696924cd499bc5ca4a571b)
(br 152
(k 7 12 0xaf15e659f48b0af97c944dea63d8e54686f1c4814fccc4f8c51f6ba19683314458faafa782bebaa2d4c8d159aeadaa28e240a7e671909ba793f998bb315163dcbf928c524abfc48af22d4f4cc57a93253d853d967d1968b17f330391ed97254686f147251164fe6616d372764a311c4814f857c965f0f10a6296b458cd2922ed5e6f0855f98a7da797754e662fc5257e668b28d2927b54e4b1b)
(k 8 12 0x3bd0f0fa35e2e3be4a45f424113f5f99ab390f0bb5f99a69b291b1eea599a69116a62fcef3d8bb2dd1b3317e6687b6255311ba7a7693d96962ec8de0d57b3d2459e2e4bce329f678da1e0f697abd339292513ab96b90f6598a32c7a9964523645d1b43c8b650bf43caf6598a7b21e43ee29c9a46598a9fb09c45d8b76b99646d9a32cd7149b1b371a38cbb1eecb728f743466c3c959de8ba1e8d8f465b96c22dcb3266bb13b7bb2c8cb5c8db3432cbb4fa3287b16e281)))
(br 92
(k 8 14 0x46ea2b0d944366290d5c2de2ef50f7a79de4ee1ed30c25751b43e6245c3e9534bd670f25f1b40b644ece290b5c6b925288d335d25388ef2fd0fb08c0ac2d935d0229c8b90843d0290a9c87a1b5d242486a697921204f71721b25d090438a421f4a7988714c5214f91f4c50d3b8a720446a2da613e18cc4a99c669966816c8b348497c3445c5dae83151585267a9195855148486cc6ae46c7124cf514e5b9024592f77d5c77ceda65447b94697a0428eba87a37316c895a2e8db6449a328dd5ca5a368ccedaf3314b8d96554c7b8b87b54e1e35cbf2ba5dd9c87d2c5da3687cbc43dde868a7bbc8b699ae61a890f1147b2352f21e2ee2e9f08d4bd4e44976d329e4f91b1a497c7d4e44b5d0245c8bafcd7908a7d2c979a627d7f0f17e6b94e5dc36634925e4f88f13a9f3888b1d6699e5022575d20487d24b8c3662c5)
(k 8 12 0x8da1f8b0b78da1e2362f4916e5dccc22a5e4f91a2a646a2e368791b3cd447292fae92a5c4458fb5d2884116f33308b73bd3f1767b1768d0f22c8a29f4be1e17662aee7b1768d4bc99a4a3ed4e37311de19b811df6134949266a4d4c9ec650f4f88bd24a9ccc834688fb2d5608243e9241b343dc8b3db2d6645d0f46ca8917b0b424123653d71335278bd2446d173ea87335d84f9d419b174f8593d89d1d6a695e0497d4452cbb3362e87dc58a81)))))
(br 70
(br 92
(br 79
(k 7 12 0x48c7115eb193d939d7350a1156816697ef51ae4ad1f4f58235c459ef8127ac140d1435d0250c947a83ca7ac14c460903a92b68a102d792c6466a7a5f94e22c98b345d936bfa28a4afe4b0f099b05315f8bf92c3450902988ab3396e204a14793152c874bdb21169294e99cc4398cd3dd164ba04a16b895c5c66ccc4399a90a2d821bd49176933d57f15)
(br 85
(k 7 16 0x938fa8659d153545419c853b8da599c47b856368cd3dc8aec55da49068126a8ac844e62aa126e40897a731546c95c5d5286ccc40a1a598814c553250ef435a6435763dd314852ea70e63392e869de335021ee811c56645d33495527d1ae3dc7b94e874863e484f7364e39f8a7485de8b)
(k 8 16 0x2a4b09234d44ed1582216422eca7508bb40c5c8b95259c642a576539670f43477a1a25caf2fcd72cc26d0290b350f1eaa18b8d7152869bc50c5e66434a912e25daeb392842b4c40cc4a117f215388a897669aeb30b34ba0490bbcfa087a9da61bdaef70a73c9177bcf460a363bcaf8ab34699832145a4c59a1a2cd0d92877c5519434549de869be6613b355151527a26d9a7b8d9a9a049ea84a9c862e35cd3538af25c8938ca7594a88a92ce6240d15251de24cee4850259a73153e8669ee51525454a331126274ca24e2ac10f224d9a24ca79e9ee8148516b7)))
(br 80
(k 8 13 0x254a34f4af26c153155188b93b8aaa50e2a52ad71178093b90976d3092a2a42aa4d97ba7a4392a2553b49e42cb0f54f62e808ef27e4245c8bb2d562a52111545845b647f8baac45a2e879173791743e6a43c95a4b1591a7d5e4843dcef54a4c1fdee4faad66cd26635d278b8fa1a68b4cc6ba4f171f46a15e6bcd4ea19b352a46ba4f4950c5dc9d6ba772b434505664586be34ad5488b4fcc62a202bea9a9ec5d0f434208fb852766b87d93a6266cd46ba4e668932dc9f98c552ac1)
(br 84
(br 102
(k 7 13 0x5954f0b72be9e8b4844f8de4c6824fc98b0498abe66262609034f29f2748c3bed640ccd164c48192c54359ee0e66f1f512505b21033373845adc47abc40acd2622d33495571b29253d272922dc93b287b4ad57a6bd449a544fad2a5d16022551520295d1525a0949255154d64216e4131a196411f6e34916e8928b0140c5c496c211537d3d331264fc96622cd030f)
(k 8 13 0x34a3e2dc9f3bb043070213ecb306766064e2dd4140460cec4852f60c9cfa25455afd2fa2865a544acab6593360bdc998ce49556bf4be62af12628e622542be2f216581ae36b722e5254e99c043e8b727d4e27e8f9571b92a67312ce5b89f53a67215fbd43d53127c924ad37157335ba4a102691f53116e4fafc4e9eeb1a7f4b0d23e9eb216585b9f422d3baea9b31262650fa98cd5450faa2a629560bac4490e22c8d90ea7102a09f56751893a2ef511b53a4a4666731117b88425691b518f2811318aa8a9292b41a585995a7912555bdc98a55964d4a5a5f450a34be8a267712b6631522ea2915988fa956087a925672828b94999adc47cab27e62a0c957ed7))
(br 108
(k 7 12 0x26c28abc2053613651a2e568788127c40cae2a8badc8baac09398a868fa0c7d578932dc3ea8dae3bd2b12655c6d0f45536c10c2c08d246449d268a24d439893d2ac93658ab24d761856ead19626d829d)
(br 96
(br 62
(k 7 11 0x19e464babc4569e35e66a30f79d95e3b857bbcb322c81518af0774d95e490f757c64794a93b116af49d2eb70eb72a2e26caf348d71364badc8a91613d151cd2aaf28cf244a4c116afa28af1de9b9888f9dc8122cb3758771468b2043face4eab)
(k 8 14 0xad28c9d0ee579464a86d4eadc35e56254778692f598a34bdca93095d163286849b361e3352f8aa7c8a8af939d6255156b83aa6a8ab5c86bad273491f50cd73ac598afa19af27c08b326c2de3e1fc9359abc52d7159bac4d53e4996ed7a281e56657a4c408ae404da26d2b5785bd15152e335a4a7c28b1f27d7e4d94545566ab66c5c49d238a93b524af5b869225262dcc2395151a4b2b35458bd045b93e2fe629386b4c5436690d24e4668b434c55e2ac9f2bdd613f1516f0d15e5696f176bccc72a2a28d4b4f68a28d4b4f662405156685ba549e92b4510152d3d4392b31249152ce9e8d7a5d148ba2acd3c89093e9b20cd28b))
(k 5 8 0x950b72fe2e9f0b74fa1a9d2b45356e559172ecb34a88badc2de2eb3a28b32dcbb4e95a81))))))
(br 64
(br 79
(br 128
(k 6 10 0x45cf50b323e2e20e3eb523f4511f5a94920c4eccd6ed708fb34f55a976d30855485da1d3a21d5acb0772a62e1de3e2749fa9697aa5ae5a4a9439594bd36c5)
(br 92
(k 8 14 0x115352d4928b35ac3c12eb34991226d77171765844188459be8b72ccbb168b59ac54568ae369062bae74ee66256a722d3314f0f093599232de3f17a293314e5d92717093b8c366a24d6a126b38ab04454aa14c57524834cc8f87bc668a27b0f9a9eaa721e54633252e91f4f48bcd4f522f25454da2334505a2ec95153eb6495a6629d6a4ae4a267354961a2c649912eb1268b8b8652d4369061c4c123ca399914418a3998b4998b256cd62ad724e49cb738d1622f275d8939642de670d0c12ecb745c5c59c3d9a23e19e2ebb177271c68b43860943174cc989432743e5e0d72dd171717645c667ac5)
(k 8 15 0x8b916bb22ecb10d4569e28695c550f21e6f9991624e8aa8a9ad248f8bb2dcee47d96898bb346296a4d45124e1a2fe3b947334bd278a93f4cd2707921cd266a2e2ed70b554d66958f747e1a4ad0d1565dc7c4f64e5d99ab38bbac9991614e954d61a1dc5db2c934b62e2ec8ba66cd16e59c9e1e1dd3b24e2a9b10e4d917147151ae8726d8235c2ee2e87b346b936c14a839c5d273d53ad90e63e915494b53c9464ae4253d2b515253d4ad292b5668228cad70cab705d1a8cb4509b1a8cb35395820ad4d9e4cd4859625e90a6d761cc7d4bc6ba1c8792710b358aa90ab669ea87859b34f51f62a0d7a5a5e1750ec51aeb5214f5548cd3d50d45642a1)))
(br 85
(br 128
(k 5 6 0x2d45ab4c7a91f5a8ad2a68acd0fe2851e5267e8fb2c2dd9a2a50e5a4494a8d729e5ec5)
(k 8 14 0x9ba86e71dd1f32ca18f729e3e41966eb1173dd2f7594932d2d93a6c8aa6aa2b348b9493d51e9f890c5d0d8f94b4f4f723e47a1acdc491722eef4fc45d9a8f738739ea8f4fcef16a25c8f8ba4b1fa983b9ce7aa3c8bbbd1f3d826c97608f590c5c3062e1ccf7436baa70a7628f5a4906b52a298c9486cce5eb91ea3bcb3939ae3dcb8cf52f1cea9a5f590975cc9cf535c6292acd8b91f2ccd73d453a83273363627e97ae4c12562ad905ab5d0e7b93f47d9a90835d2cf748420a92cdc489719af727e8fb5cefa996752cf7484cd11f8b8fb5d292b516f47a7f337387ba3d1f3bcf635cb79fcb7a3c39d1766a4e758c56bcfc6bbbe82282c52ec8ba66c108246d0da4a62cd97aa462a4a1af27334f51eb2124a9a9eaa910a7aa6a92ae62e13162976a93643da5e9aae62a3361aa1))
(br 73
(br 128
(k 5 9 0xb52ec8f9ea4db2c4db1423c7f5aa8a4fd331f5411a56e2d52ecd0a95b966d7)
(br 80
(k 6 10 0x334cb2ec2dcbb8a92f628b328ceb5a9eaa91362ccbb668b77ab6499a2e45a6a1a47b4be2a7a835cf6539764a34d6a35cfab9)
(k 8 15 0xe728c4daec3d89743cef97acc99a2e47cef25cad26c7ba9789348f629241a66a797b4c5a97645847a1f4b1a73d13169cbd4e4db14459464552ed710e3f88cacdce5b90d17c225ce348f71f5391f15a691ec9f9178f85aa6ab387b9c39ce3539465d945455672f5c8a325d9a1f4771fc97a1ea710f34a82b74d93f21a8bcbc22e2f1f1fdaec11350f6d6a6b6121f513289728c4b976b32e9431ce3dacc8f42859c95153e8b326c5653d4bd4e4da158a114599747d35c9b6086b9eab328d2a4eb642e84797447a15b26293531412c737ba9690b2dd62d43dcefa08b54965e3dcf6b308f8b92587b2ca366877c94bb32ca74d85b966cd32dea22f3f4ccf724a7a917c49a499916e718aa2a4b4119a29e7692cbdaea9)))
(br 91
(br 160
(k 6 11 0x13f3bce7115a7a7e77cec8ad252d0d726d824eb6445db2a11663d62f010c1759252d59a5f41a8ca5d0fab5514c5a9241c95aea9)
(br 169
(k 7 10 0x1272549714b49dae9d1573b9339da5a9b1213d59623e7f3dd9a16a89275aea90ca7a9ee7188b62ae4454c1518c14b8f50bb7126a60d2b9285d4d62b61548d749cf54eb643d47d6ca421f572a11367a9a62d5455a5376685aa6aa9274a16b9675658b01)
(k 8 15 0xa325480cdc9d2cc72bd45ab4299c848f8a7998d9305162864a3d56b7d1b260a027516ad290f435019b8d7909662e5ea5d2baa78fa47d4e5a90d99d347a8e5434ef21a77907161af4b4f4f7484cd368b512a5b3d521418cd6293d334411ea729b466a427aa0c66b14a796a928e5aeeb45a242d725c9d1ee90a6cd919a7aa62a4aa4a111543e969e99ab94066a1054920cc518a3df0ea712a256ce7b99b4f0cd54982b50f75c99aa2d769a4ac6692b0d39445bbd210823d4e536921998cd6284eb047a96aa928501d68b486890a2d524b8c12e5364a9425d3623c8be43716a48e54058a436674dbb9a48c99a2549d6b89d6c88923c92a6c975c8d708fc5a9241d3c8a9ca42a6b5d19a7592ba2a6a7290b331aeb55488ab5cc536542266d731602e7)))
(k 7 12 0x11b1365cb147ba1e47c7f75b0462972419d6174a5b05164d92ed72366b99a46ceb35ce360a8c6b8eb22d8a2e445c9ceb60acc53d668f93551572758378e642936b9136a94058a2e59a2149728c9b254a96caec29c97276322d49d2b60248542cb)))))
(br 58
(k 8 17 0xb712655ad42559aad2625688b1f55e22475a7698abc9ab5d4e1bd354b9463ad274e822d5ee3072448f2728b52b4af459cc9d4988dbacd72bc7d14e3c95d41116b51de28c974582095d2a8926a4a8957592193a756e32c45b344e912eb16aaf558531bcd73ac3162e45abc53a1c12e77abeb26689722cd2650b7a498a7290f45e6a8a95cab1494848bcd5ae116d721e4e0a78f9671775ad41a4daa496a4862a22ecd35c8aa2eaf9aab43989994d9a29e62951179a927439d69d4fb040c2975b88b5588da1e8b45d2626ac10c19a9c53e504c5428bb2bc6297657946569829313160a7c988c238aad2a262b71418ba1ecb26a93b053ad91962558a28cb512a4f96a5db4e4226a5526b310871ad3e691154f8d24ce62791de4fa258243c495664f86f4ac544bdae7ac5c4a9f5b2a1)
(br 85
(k 8 14 0x4517e65cd4ad1d64cdea23733496623dd2507d4e926b76b9273ad7124e759af41127b39170126621d1692cc58a49c7bb5c5052a7ba42af3d5964551b0fe46d272129218b6586a2a8dd044589322d8a4a9eaa2c059aa925e46d154491b4548da2aaf989150893eabc8da6e4e13b0d27ca92428b7588b3148dd1535454ad66b048ca2a24c8b4cc8fa368aa1a8913e36ab477a6e95a368aa1a7d6091946d0d18a5f912568fb6111256a665a8fa45b04e23d44fcd495a3f1b4341f48522a6b159093318a5f9f434cc238a14ad98ae42e4f535c56d84e2586822758258499cc45495a4ed06324c5412b4851164d66230a562a1c531504ad282852745d99a958db649ea5e668cd86866c5ca78f866a2e3622c4f9162568b54975658a88b27c46dae98aa64a335ea5345d197210cda68bb014a88db348a92b273d453cc66aa1)
(br 79
(br 80
(k 7 13 0x4948ba1eb53d45a9ea9e9ee1e4f7c790f1eb6b3dc6b1e5265b94b3353d91d94314f5256d69196e4ac4bd8aa9262c18a88a95443a9697b1495869152d4a92e61e29697b149580974868871ac87b358a4a9eb4d0d75c86f29c938b9878d429cba56c549ead5824f495809014564335)
(k 8 16 0x3369ab70d7629965f9c422a9a9a862c542fd370f188bb2fce3311498a84553535288e321095274519882555ec510a4aaece2d90975f9ae8ca1e86843b5cbfb08c551492a6a2758a2ec972757f0f4344996e9ac566235ccd2571543642b91765f845bd5456686f24c66c8d8a16e5fa7490ab5130107f24d6a3954526e95cd445b15523dca71fc9356856cd54531425c39ac8de9aa465b9947298a57449353145c9d71f4e88b29c53c8449e6aa289d62c5e02116c539432cd4b90e6a5ad452d8a9a9ca8926a759729d8687913762a1b170c5a4a1a9ba633310e8b26aa290e2a4ad22536a72d61e0de5b8f244d2457d0c17465549124ec34a5cac14e5d5495a4ecc62ac1))
(br 73
(k 8 14 0x5d94e0ff4b4849dab290a6cf565892b14a593590addae4850135c8d91ba091b90a02b70955160290abd9aa90775f9ae22c459c6c2237251f5332a42fcfa53bbc629ae5fc346ba2e6222d0d46d1539c6b9ec8acbe42b906d5492a568d72eccb314629965dd84e23bc9a8954bd5e4bd370f1164ac545b9771b988ef15f1719b1b45682d915a25d3a2746d8683506b4522e53b141749d86897a9e6315548eb16e9b07d86abdca48435b343eae453a2490a2a9d2d516c11d67a99a34dae2dca72964551766a42cb2ed522d45d3ac9b2dca70b93096e539dc6d86829d725dcbd217786096ad321ea707f47d9a75b2cbb458a72dcb52ed2aa1)
(k 8 16 0x20c9b32cbb22c395215d8d9304cd578b9404c15f997232422ee624c5722ed316c8a725d0f4558280d644ea022fcbb549b22ec972bc2ecaf53c6d0f4357216aa72bccb50cd43b85fcd4cd4a95a0fe9752d5927f21095988f7a0a42af3d48d92e50495c652146dd6bf2424794112b3129a9ac854e4d499c8492d0416a9a9acc53a10f351069580b5c9592ba09413f88b116f55149580b3552334ad152569534ecc40876bd2cf733552568a6c5d1b4ed05b222aef22c4d93a2368cafcd7549de32aa6ddd534585186cc4456a7215c89b25c485164b9f414e7945ad48a92b1749aa8a6539495c5516195154baa44d85aa2d2e89266a288b15c3e905339a8aa4358a5a9318aa75824846b92165aa42e69690c342ee9690bbc6b8d3908c580a5542b7))))))))))
(br 139
(br 91
(br 105
(br 117
(k 7 11 0x8d54d2f40a42b9119a0a6413f2b4de964ae5e51d3911a4fcae7a3dd3d4bd72273374f642a11414be92968a5d3d5f4be562868e22450a9cb34ad3ec11194dd4e4fcaf5e4d607f4995f2b27d398693d4e440869295454acac9f508a125b3927d66b1)
(br 107
(k 8 14 0x50a34608b3255432f27a409429f2cab1a725b6ba4be8b4129eb28b2d3cf64254546973334bf4853f17f47a08a115e50cae5f1b142609213069e848a11d4464fe8fa04f6116c11b28498281284609027bb286ca128112aa10874e92a508954cb051a4ac41a2c84aca8112aa1143214f8aca8ac112a9ba5692a865e0bf9ec24525826c9334f516834b1821436546860b352152cbfa088b52d2b4f91997ccc264b95c45cd850213ad92668290881266022744e9d44ead4a7ab32524b4523e96a55821b252a833d28b4b296559772f16a52c854353)
(k 8 12 0x85514952d450982284c1a2899429cc8708f96701305024c91f58b3447c999332b4f61221253932a1504afa3292a56b1a2a9422cab9ca8e424609422cd634521ab396650d3e56b92363048525460887408874cad4505533da5e12aa146a96120f645a0c40a42ad4ad721dc8f90aa4a2c9523e81668b116379163958b1a9c7c608cd2bc4aa9562296836712a58a5e2bcb92967aa1a2c1c25ea13992b4dd0e1630d2cd9a204b128aa1529375e50d2568dacc4be56a15c897a855f0f)))
(br 117
(br 88
(k 7 11 0x9f5e47d23cb321a4653d0daafa672b4f9769308f40952266752ee8e41c5992b371673d9c95f266af9595f2bcaf8af91d4c932cc13a59a94958ca57334fb2c4faca4aeae23d5e23cb396b04a78932be7a9b9634cc918c67526ee5a38b0c343ac1ca997272cdc296a691a9659cf6721fd2f28497a7aaf32e56c5)
(br 96
(k 8 15 0x1cd3324c99941a399ce515f53c7fa599a1ae9397cac4e9424946554aec2251e50a7c339764f86712ba98f6a0a5ed713647aec868d741d1e59a7d2654c99a0f650f6339535d93f4912f99d5cee2424392abb1669f96a045a889b2aa61f4cd142a5a427b99a69a08934ccb3978a39cb37126d712a50cacf625a3ba3c4aa4aa12cd3e752b27b99a24b4b1d4e51eea5caea64acf73368224b4b4dce512659cae5e29c7f2749b22cb34fa6439535494928ea26c7d72d9459d5d2624699aed5e255428d)
(k 8 16 0x3149d2d56107b6294b2112a5296a811ae5d94a32d3d4694b3024f6e3651254993b532e28d4bc478fa6bb9497aec6ba4639a669f4088f0fa53904454b56b9846685322ca227acb30a3435f3e5aa6ea513e119494cda5a7acb22b496ba06825052f4e457a92bb29e9ea929f90aa46b87b5948d54c6ba7c27d9a6b87962dc4079b2aa7594f5af614088d4bc9ea929f90ae44ac4eb5e5e4f8b54bccd31cc542424e5e6698ea9a0a64658cb3169618b2b4de5e204a55057310223752a0a4cb39e8a5a5e9ecac9eb14d75c89eb5ccb27a27489979764fa044f9ae255968d5483a95257b5ca48a4a5b639ba7abb26e9ece49ea7e42a1)))
(br 101
(k 8 13 0x1735944192659a354127b532c292ac4424a7a4ea9408a9a09422cd5357c93a0d634b2a6a08f505aa848943c2506a49475cc58d4d5f2b12b849199392b5268b330ad5492a2bd765158e14557dbe565cd650d649a8f53504a7a8a8d0af3594d3e99aa7a8ab18d8b1564a9c2458d16670716554d02a0840a2612235531894693ea9a04a993f2124e5dd055243d425949ed048d2caa091a832cc398bb41967538d94142427d02a0aa4a5a86560a92059aa5d0422cbbafa7e57d4ca2ab28d08166a969092157a7e66d7)
(br 89
(k 8 16 0x559164ddcc2aec71f2d658e97670a2a930140a8227c6d5884ba7ca52c44f962cd5c8b190e4da9e8111aa158497a9f41638a7a8ab96097f2b101a49279ea4a58ece2b69e11a58b347aa6ca50992965e46962b995c6cb394515652a125cd8c9b95ccc2949b8794f515092b6365149b99bbc60a821debe5fa3e24cd91524ed8458d45a4b0497a861e274951d44094b6554c264a5548a52653b2f081405524c8ee275428d0996c89d50a5b418d8a4a332f08b499428d13a3fa7e66d7)
(k 8 13 0x2e4bf30442582ef09383b1c97aa6274809aca7398a7418a199b5c498af26ea61635155e84b05ee41d8e4bc1ee967327a47e9643d4b2969bd8e5e9308150552515824bc9550d4dae2ce8fbde4629697ac68312f878e64950753182f71ae15f93498f536297926a4d349da9bbc83b1e361835915e4dc2495a32a4d1425521a992d484cd52e82102cd08fa4a551a4b487a974997b5e66bb07b2363e595531828f9ec8d5057e2c6a9ae6bf8da660e6c7334365ea21e128329c57a6cbf9589eabc9b46d2383846a3caf20f2f15b526022fe4a20c218af3593f539cee620c276de2bcd65d9cea6406671b133408d91496ca329912f4f55ea9a091b12aaf4cd432b6b88324c7bd4c4184e95ed71ae6315e83a99271b0afa2c8ddeab)))))
(br 101
(br 88
(k 7 12 0x772554f1bc9f23623445c84954992b9a89f40a748d902a9296a1a6650d7695ad44d6be8f86f5d9594d4b32a672565354fbac2b456a1fb34989f2a4a98ba3a91a819189350d339a8eb2ec469133943cadacb3435adeadb6e2ed0662a6615a8793f234093d9a93d50eb327)
(k 8 15 0x66d0471405212429f08f47d269aaac439562b602890ad6b89d2b50e49d5624c972249d2b53ec127a9aa2a5a890b3509638d74591b485094a88b2550e24c4ac8d354f956a120235ccd4242cdd666a1293a1cab26a6b9d693a129f60855acc9f255427507abdc879e52121e56b35524acbb4243cb5ccd60847bd49b35e02242cd508ad14e2cd2a4e88b6b8a2ab61266a4ec115a29d3b0116656a850e0a74e95b012126ba4e2b59ac10f29099aa9212a14f8c11ae7aa4e6295a0be3aa6b3f47c9f4ec0427e427b99aa918e66952a155a044095a27ccd13eeb19a80a7b276083cc052108b7b8f2810be45bac3c92ad711290902cd54854a5490bac4595290b3486c9d428d))
(br 89
(k 8 13 0x8f304c526c49d578093d5161e59d59b1d6ca1936849ea4f49f4e5734b09327d024695750d62bb1722c57668445a4b59a9897b04bb1829f18b39a589c976c72f2a485d93e958ca6ec1272c5b1bac235524c8b16287d17d9793f45608609428d264eb1424cd155e15250aec4d4fa292812668ac16b850952c77a89f4bd4b18a7910e97d8c63bdc53d2e4f94535d0ec11426b893275828d0932758e628611cc9760a64b15ccac95a12579374add6256c135d72254930d94aa7cb15d84c962b9628a935d0912b46abd7f33)
(br 85
(k 8 12 0xd752d7311f6bab6205355666e4dd1f11e4665ed7498178ce4793997c7d07631ae41c5db5d0235eb353054aee861af5358cb1aa6831762b742bed0d021ae8358cb1d0e6a50c830afa1aec3368650ab5271b2928ca6e50e36157ac91b49a6abf2028ca872f2b235d4349a6aaf26ea1a7d773305546c50a3e7320ec635ccda18d7998a118250d8c60962928554955e494ef394a95cd14f515ea5a66d7498a91429298a4bd3d609eab90a15d93346d72d72662ec4da4c60df65e3f8bb4cd7d4f8a12c4c18fb35022e3490672b56263bd45c952d70aa6bd166b2b)
(br 77
(k 7 12 0xb1d5d5b4dc50cacb513ea916ad72c2a0a42509ae256b162abc2658aa70b118a81102a1b1959a98672ce4969e2c6b7572c6628b12859b0710256d0e460ad66ac458902a9102b9126468cd3153ea195aec1bc5da055250853a0572424a928526242b92851a0e240aa440942b94c83395abb29cc50a1aee8a93afd631b)
(br 117
(k 8 13 0xb5153390d72b095b05421031f10f2b54a0c20e56971262e641d8d4b8fa564d4a11264493ab92d5ae9f14218ea1ae92e3a83ba844f296286c691c7c7f40840b0440aa50e0ef2b41d3e20e9f2a420d333792640a46a146962bb26e26e95ac58a6b826ee547875234b141d74234b141aa4bb60abc5d8bb2648d505210934fac59a1528128450a1c4191eb12658a48c40a0c3a88fa0cd74ad029326a9296a0f71f1168f4088f284ea9f0f64ad2641a644f87541ac582a7)
(br 153
(k 7 11 0x6ba5460c8445afc50b34509d415a956b99a810d7424acabd2a284c197a4224667c93671824ad528b1d4a1cdd7e2859a8d0c16692a2e57e304a13a8b912c6f24c60d64839273548d1a335029f236a18a1d1527579352fd722b59ab1)
(k 8 14 0x14320c549428d27c2928d2c6c6a181eec635e868d27efa6f142469623048d2c68a20ca1d155e182a98adb19dd9a7a850cbc3fd2d0f6ba4c668669ec5ca1c66a4c50a7c5cac6c652c7b19a936e458e14b5a1cd47b9623045096363a295350ca9a345090e4aa4dae2e41dec69ba84c12c59a8106b2b53a424f51dc8b53883574ad364894a8bf1dc57a0d261b4abac7072bd3e13a4993ec1284ea07f539264fae4cd408358ee539b45c8a166c1c849ea2850f5ca0c2579f19d0653abd1a17f5717266c1c6c90256d0d63230a791a6a1cc8337909364ea212a720ea940897a84a196350f1e6f28ab1cd43346f1fe86a9ac68114f23468a12bcf50eecd4252619b2b41c2be8a93afc5ad0d631b))))))))
(br 76
(br 141
(k 8 14 0x29ca326c2e50254c653d4954956e314b9558b74db5c4dab45690f2ba5aa046b95b312cb41a48a4d04a0982a39415b8b540b5c519370f2b67ea914e2548b2a55e2bc58a5429d06a97585f9ea579ae8b19a5796a9515e3d5066baa5562dcaf2c4d915eef17e8b1026297ea94dcaca48e31031fae91f4fd491d428d9a758c55c87f4da0e8e0835cdb47b28c499029b87892ae4af0cd49906eb2ac4c4a149a862a4b941a6e5612b092e4ab28e408b52551591a6d5ac716228e49ae54125e274f5359ee4aa04b1559410faa294375b049d8b751daeb931d4614340ae45050258b1536e5)
(br 117
(br 138
(k 5 7 0x66cac9f095cc5414193ea926e5395695891c34599472de632b5f8a9cad8ab1)
(br 131
(k 5 8 0x54541284b1159aea7266a1a9f232574818fa1a2d692a91628fa4b2b)
(k 8 13 0x4dc2cc9527ca96099b330c55989563881504c716655b05ca2a4b36b8d72b240d0d3b4cd3f2710a6692e5489725e2a57e58df4de137531625f95d25e5eb319a58ccd6e30421497599532f408c11ae574a960cbcb118ecd49cac549ca13653b3454afe5629f59254cd2fd8f2314b50d3b6399a262b92a463d2cb1143bea8e5bafc4296a8c95258b3656314c72fc51d8b311476299ab12864e4aca716a5490e4aa96c713a8c8952d5625c9314ac8327d52bf14ea39064fb36470d29251d599fa562cc3ba9d8a4ad7e2d43dd2a5fab35d53d8e2b2c52fc496a250ae4a917eb1869514b53f13118a6fbe90225e51a5d3149ab291d3c49a47792b2565024bcaca5f6325f5b498bf91d76331f26e4cd7e54d824bc9fababf1024bd26acb1c4a94b2a67ec18f95918e5494b86ababf27ea9b064709)))
(br 145
(k 8 13 0x212255154daa442536b510f4553623e9543ab44fa1e84ae44d972b70ef434f6959093d48745afc77a1a30447ded5b4593f4349395745736256b6c72e5361ac5ca6e76304399168d1578ca1a87d4d3d2e656af15a5c97e60a9c26e4e4592b579314ec21eb645a7709276a5c9c86a128ca2a49a6d8e10f0912b8ca2aaf6087322c93a629b628f713ac51ca95b0572b324e849726c87d2e43a90680a6d7e4ec730bf3d9169dabc8727624cf6b90a98aa6d8e4fc49a2ac716a3a96341a1e4fc359aa3)
(k 8 15 0x4ad9d3f54d1945466a328a8ad77cbca898a609724fec6304c52e6af0715a2cc60aa67e256ba304c7a99011de63d1e3217f012028318b3986a2b2716d6396627d391956d51865a583f97c51ced275596315a21cf5b1db4654594950c2128163cecf71f336498f64585ca6ea609a40aa2c719a25612c1314b918e5c98a9b0876398231cb35c9ec5793643a2eb631c8aa8c60a9e970f2329c95a8793b2acef4f88b15f49276459573f548a9bdd2704eb5cc593c644587d2bd82629730f0c157c5567331025a95a51c935f89351d4e7a953262ef1df1511b0d1270f5789f0b5495265794e4fc3d722e41f68a98c6460c54ef28aaba67071726b94e2e56b1f558af262c72fd0d45425e9eaddae126c709398b15360669d8f6671f45a93a4c58e609ae935cc3c6b8c10b7a78f6c75cc7d672b))))
(br 88
(br 98
(br 92
(k 4 5 0xab15675a36af08f5391b92a6697)
(br 77
(k 7 11 0x8aaa44fc34a1c84a58fe578a0b95d72313b14e8acfd9659c3c575163e90f5a88b2cce5486aea0a2b2717e5394b4f4a094e3ec852f5b875cfc7f1524c53b5ac3d965589759cac908eb51454cc65617e53cc52b495cb1b)
(k 8 15 0x12a7323e8dd754b2567292347c90c6c91a3e486364f256729ceba41d0d9c92151d3920e2a8b12347e1a21c932969ea9e56b528e918b32af26095539672bbe91f48d39236e530690a7b2b14e91a568da0d162acb32569fa9e76a925628299cad664352123d4e55a5c87ab69592ba2a62466764844592641cac2a61a8ca2b2375845952a2a632b8d92b256a3c6d56af1de90a561172b25ad20eaada770743ea69e83c8fa40912a929687c3486893225524fcac46cfa40c859628e812dc2a6569092b86a9dd62a50d2372111b40cad56cd21a9097e5b890a2ca3a54b77590d485961f471ad440a8f414cd563953929ea0a1d6727)))
(br 102
(br 134
(k 7 12 0x2468b1174f16e91a9c44d040a353bac918f73e916bba785dc8d2fa0c5447d163caa24ac7722c95a0419e8e95a1f8b2b8a3a862de7f615460e32ce34aebe57ad4959275794655cb19ee579f495a2d7645491a879930ea7d5ca8cad6a14328dd655e1c519d74f5e54f352ba2d90e9b8c790ee334a43a6ebba792f2a323988ab94ee332c9bc8eb325)
(k 8 13 0x4e487a9c8da6c8790f8d8b914e8f20646a323250636575419d88b2bc57a771b54666bb14e1f5760fb1b4d8b557d3f3bc9a8da6096eaf2364fc4dabce640957151338aa4aa2c649296a99c1d172b1333ae0e8a8cb8793348dde32c495975729c4ceae53c1c98c566a4cc32d4298c5492c650f95a7c48d1b3d68a8a8a3a1e7ad1465c544c61eb59f9073d499c54afa6683ad65651d2b14e136a72d6622d67a95c3c27d4e5a84fa9d574ae6707263159aaa4585515b6664cc91a9e6a1f4508fa9f2a49ea056a2a33314f352565492b40ad63616d99cdc48d76285d665d3c32e9e99cae2b21))
(br 101
(k 8 13 0x48d0746d533f0a983cd420d3345646504a3152a39064f97733838bb8dc844f9524c5435a8b52cd432367d4ecac9a84a953075e56a47d5f2328aa0ca9c1e9e23ef746c8fa468de2c4d6568dd7c454752551648cfa83ae87d3d4b5167155168260c8ca4d3b27e4f89fd592c2ce328aa7e909849f850e0c9395a344c547549024a9664fd4e66eb13f28e468d854a9c53cee1e21a50bac50a1b3b8388acc413f314ed162568aaa4793ed74514f595d052541a6c484aeaf89b21c44881439367d2da8a8c1ababeb5ae8a3c555720d5fa7921a088ac866727)
(br 96
(k 7 11 0x48c809f487a474f22b412d477887d5ca79a9274ee424ed3195893a8a6b26692cc54312a54a6a909de7d5d93328b2b46d5648d1b51abc4a845d74b52fe47a8651a9e3e5155328b2b8c84cca74ac845ac7e0e47d4712a8315e20c9353cae36eb)
(br 95
(k 8 14 0x21a90c9d1f2b6a58832bc4f8e22ed5d0728292d0cad5d826ebaa0c9d3159c8c5791f48d1651cfa48d1541d1f5a9235392712a4f8b55b88347c8d1f4beba49c98aca5aa428ca2b23a0bac5d97213e8b26aa3d3c348fab55045396aa0974710e61f6461f566b77595d504b9232a1abe8a544a75045a99cb74651f13e538b320d3657c56632b1ea5792b8c855e56eb24eaf8a89f0c23d51a5caecab83ccc928bb5a8a1aecab9988fb95470953ea3ea1cadd64ccb911654bac4d68e1f54395abe8a08b2826d4db945793691bbc7594129cb54da544add65793548d36a99889b1f477a7f412d64f1b)
(k 7 12 0x59a6e8b1f55d20e8dc95410faa0c9c9287d57541237253688b1f54149507312562de4637abaa088b286832866620ca19289d91ba2cac19eba92c34faaf26a46c839895e1f54193a1c998e553c40a0e8dccd5da28a74ce6a55c5da1e8ccacbeb02b0ced59256a8d148dcc64ab9))))))
(br 70
(br 153
(br 92
(k 5 9 0x4d4812853126a40c842fd2f48576ef1c6256c152d212fd762425fc1d569f1254d61e4bdaeb3)
(br 108
(k 5 8 0x2fc27ecd918d733636a323687a0e4d52b66850a548da0ebf4bd5e39612bb097b5d092be36ab)
(k 8 16 0xcb2b44e95a2b6028910f77a5612b0749d961764993a95c3c95a4f15598a38d82249bc547b77a42a32ac50d315d9569f6681f5c61f5769527c90a1e4ae2ab30c2a6ebb3e9ae989668b57961535352544beba2cea69f8cd95c651b13f07758a32cc9f25450d664fd9477d1612c112a979464c48da4ea34bd762cd1b1454c4599c7594a895909ee5165eaf0a32568b090f246d074abad823dca311b98a429529649d0746d4641d2ad70799092a46deeeb65883bd50923641dd646d07579454fe12c120e84c048aa0e8d8b722dd64551b57a13212128a8a6a156f8d91533a6f315f90f4ac83a56c117d8aa8b3113e95c84a4a56b0a43b92564fcdc5b92b55a059aa91469792f5b84594695277213dd2f14697b5c4ac244abad8225490bad962ac90aa227e6ec10ab90aa2247159babd9aa1)))
(br 83
(k 7 12 0x2424e95a80a242ce5620e36405312057641d4f3ac8fa568db5d9642491c048f9d657a132126f315f857a6f3126f2166aa44244595256cc4c240b6487a1a2ce8a928d74085fa153590ae457aa29b8b9109b18afa6a6ebb6c8eb4ac4d52b5d96e5cc6dae40475c8596a1)
(br 146
(k 7 12 0x5fa74ad0a38da5622c55a7d9a13f2313f2b1471b41dd61ca36c8c91c550f13f0746d5e28cab0ad40aecaeade4ba1e56b1c5da7c28d02b384b048db32ab9ae6695d0ea6d5253560a841771b3d8569771bab88dd0ca19592318e5fb8c87cad3e35cbf1ae5faecab86887a1b2b2324ae1ec135d66b9)
(br 132
(k 8 18 0x91cdcbf26eb3b1cef17e6bcfc2ed520c5729889f2ccc7508a1142b9b48a9b0ab33d1422c250b1d3f54d344ed5b7188b2ecb391a36284a97591b43d79564449b2509534d4348da4675d74909debcab243d0746d233ae9a86887a0ee346d233aeba4fc195d47d0f46d233ac55916ada468d9d64fcc85fc9d0743c304bf59c8cbcabaa6c6cebab841d746694254c8471bbd0d3d8acaa42ed8ea11534d7aa5429abb4488956827ea5d74abd34a6cc6468dafd52e52de8095258d6e306b22ed1f41d0f718beab31f41dd65c59955cc710aa9396360bf2cd0657cfd391667298f4391d949188db5c91afd521825fb8c43c40dc6369daedde38d3b48d66364a97291b48c718bb8da47831c62ec978da4799081549827b55d8f45)
(br 174
(k 8 15 0x51515136669729da562a4b91770143515759c6831c695d249190f719d6af08975c1c3347b9c65dcc5011014aa2b211ae66a055248c83a32cd0a38da56d7232839991ed4655966eb12a48e32177238a8953be0e8dabd822ec40b8db215e878eb83a02c2a54808ab4508dabe43350af35d826c8eb0ce51982af90c55421239894240d142063687cd5727d0b30989fdd64c55ebf13b98902d7102cd548eb0759f52b211d695859abe4719034b5caf544815d9c649c6c3acca25732516562bceb35eaf0712b6b8a91e46957c55822ad3b38c5793651c8db226c5516641d82639969521452d8232cc190c55428b)
(k 8 13 0x5ccad2328cb32028abac5cb8c48d2b5d9662a45dc050d455d622b2b47d0f658b971a0c8aa42658b9718d795d24152bb38dee93850c35014564638e1eaf049aa5970712b6b9d617659cac5dc8ceb578ef3659a27691aecb31ee5d8af41d12eb22a83b2c8a90e668bb22b3b57b8d522bcf721a59cac609b241d9ae319b2316e4368e91bac8ab2d4221ee359483a33455c9f44ac43c9c9da562ce46af334eb60841dc6af3ac176af91a5675afc4c62a8ca0e41dd6cb1d695b5c499eecd548af2762be46bb13666b8db231c4aa2ac124e91891aee0ecd1078ab2d428b))))))
(br 64
(br 85
(k 8 17 0x72aa4d94042cb15514e554982485427d25635e3635cf583a2c3ac2ece322919b29319aaa462c0490a8472a8ab2a6ab93e8d73ac8da0ecd45d74778ef41a0e23ec7305d6334c171820abe41c9cb2a8b1f27707658e523ea1d7c2ddae6d2faa391f5ba0d078dc24808eb609b246cd726c50982ebae8d9a08c12ece332d1b84a9c21a83a261257d493150780871a9262c9d1f4aca4c6c438e31fd9b075492b42471a5707087629524aca4cf52d5753590c6d72b519627c4fbaccd6089d6c86bc6d2b43483a569f2cd721970913e59ae543250bb11ed790850973214f86b9752f28ccd54a563344fd52a30fe479ea95c852f8d884b04cb335ee32c9bc5459c64a196672c264f33)
(br 79
(k 8 13 0x36441b3441b1c5c92b2331f107231370f638b762b8c4dd21509072670f60a4e2ba7d13b83ad491a9c2d90738a6e4ad0f2523283ccd7238ca19c75f163a1c1c93a4272cce1224e87a0f3b2024296e215432dcda83c8c5499a989732b4daec99a569387f2257216a83ae45baa59a4ac5c96a54c7d8e29c95c948b23f091265b921539770760bac3955a17653a747a93643ab60229d0926a2ec84379e421a8b629eacd0f5668faa35488726647dd666c1c92c3c91acaa29239298e90c2582314854044ac249ac8542cb18a35d72508b9212bb6c8959d6bb25d271764ba4e43c3c48666369070945582b3)
(br 67
(k 8 17 0x2e4ad35ca708926aa76b92122c49a6a394a9485ae84916a76099a1064da24f763836825d6d1b26d06c791a8c23f015a952304b56b847c047291941e56c153bac425524948b56866ab487b054653b8c72a42242869ca898489b09aa9e3684b9453937210a791a570d5c860a8c86a6aa76c8b513ad72d290b16021c691872a8eba7d0a3378ad41a9c93a2c4c62a4291b435caa2d043948b46daeb510b0954aecaba5e5186521ea78f8b59394b1175b12a4257254aecad405c61831f1772775836906c70369070f5ca4ec13164628426d8aa925e8c89b4650d629aeb91d625d195cb0656b306b9cb5f41d6a0ea9528ce556853d7495d052515aaf907090a790c1c929ae93c65820aea4a0ea324c95a0e970975ab148f96a53a7472a5659ab602166ad257212425395a59c0542cb)
(br 73
(br 58
(k 5 12 0xad0a7274b38ca0e4c5190fa891e5ae8499ac11095a93a56c0435e022ec3e96ac784a846b99ad9)
(br 40
(k 7 12 0x10f6b9ea668bb21eb330ccc2cd72509832519a4a942608f5394668b5651424d9746e40489308b93048b0921e6b9824a936598d94e884aecb32e5427d08db1d721cc2bb1cc1848a9236c77a8b905d54a42a11770966ad4848c77a8c12edae2b59a8b)
(br 22
(k 7 14 0x3969e2fb2c7baec5a9ca7316a4e9427d05d314c75486298e45c056a23e3fc053a404832ed42394832ed82eb1ca909255993d1ac3ec858a4acbb425596c85098a3ec94afa92b563ae45c982485764cc9ea432b59840696a1c7ca4a670f2432b65b5c2d63e71a568d8a9274ad658b36bbd43e94e9b0a35c94260a82998f5849164acbb2c622c3d6a4cc8b3bd5acd)
(br 49
(k 7 13 0x1cc8098254bac4aa6c9595ab93d44ab5c5a8a92dac62a6427ab345d96620eb93064a214378487f4cd250fea0c24c228c97538f533516202eb18e60c24b9212cd5adf422cd62e4d73d4eb519093d5ee424f535c9b3c81ead486d8c5b3d59b6517659886ae64a2a4c128237848a930839a84c13e866a12a94594e152cd2e431ce5afa67095a9742ce662e4fa2b516538eb2e56b35)
(k 8 15 0x2fb2c3592a2a8be3ebac9b15a3e96ab9196f50d64ab5c6c87d5cb34659761832b4045aaec8fb95d614f2515b0918eb55c8e515280b2dea184a74d859caceb12a90b2dae424b522d9b7d03d1e4d9508a2a2a72b5c9b4255214659c946ba9c6bc247d5c8e52ec3eae48ab5d0960851c3cd72ed9a1d63ec24f510946d8e60ae487b356a5d0823e87d26e1227aacb2dae2baa749472c24b51f57231dea4ac5da1ec73bd0d66d945487d31cd95c9ea4d86b28c95485ae495332d59b35)))))
(k 8 15 0x4bd3d13a1f5432126641a54484d94bb3441aa6b190720e46486364dd2139667091424b8794e8732ec4ea2ea611995a0ea9aec54a2ec62549d25ca1116809ca5daa666176a711e53cdc9fcae46eb10f6b99a41c6bc249aa42cd99863ae441b36463d487906b923ecd099a75de4a8c12e4a1908b522d52d78d87f46c45c9c6b8fa98b0454b35d6a313a84972495092427d508a118b232ee029b095908c5256b1aa69192199a74ad808f71ae790653d512cd24e20dea429074066b215485492b63275372024a90a75a4e255ae4da6b2150b2c9290a4a8a120d01398b5255253e884aa454b2dea28e834acad5c8bb404ad4db8c1f499ae49b878cb29697a4f336b875b044b936b91aea99595a13a56942cb35c4db1602b3)))))
(br 58
(br 80
(k 8 14 0x448fe6740491baca4a6a4d6427d246518da3bc3428cce1c74b4bd213ebbc759826b996b30f51a47d908eb3d6122ce02950b30952ce3f0122b21758599df6507355d8e7796725256122cdea17665a54b36ba4c5a95a28c6095eeb278ad2c9de304c53b92b48c42642c132d663acb332d2a8724a48486d9486c9465a5612424ef18e77196952ccfa53aac848f24390952d2a2acc12edee18e59c267a1233ea12c7316429f)
(k 8 14 0x1314ecd723683bac4393f270b390c24518b36b87d28ce357895c651b41dd62bceb848cd1d657c6498935669e4909670949845cc47d247091ae75a12a71c65d9d648e12af439331ae758f2a74253e95256594b5496fa4c4d749ccd9a8a726aa326a8aa564624e84b2cb34f95627caf35d0949ab44993e254349ccbb52dd63bc6d48443a56121d684a7cab21e4e9d07d5d8e328c3eaae76254538de9f12623d3e8b6684990ebb32dae21c9f2ae4e22cc72544592a4fc644953e4ac1dd639463c8424293208a32bca2952ca18e4f9b64a24c8727d2ac118ead848a32acaeb2a2acfb352ba84d9484a54498774387d55ad44aab60289082668c118448cdf4f4cc49a2e2a545992635d27698d264a53c66cce6a21d090a238b150a26ccd35c72c245683ea132359a1c38a7c308e2ab4a81a682511c493b053ad9))
(br 85
(k 8 15 0x564b74d48fa7695a368b27647ccd7191f41d962ee37090ba5b9261268b6290927f1b72919a286122e2b41086d04c246c83d85499085d4d4e246d1f98ad4334ee2d4c29588ad25214d64e7b872dccd716b3f8dccc4268a7287d4ce6a8a96a3ad274e863c24cd56b04939d6182a38cb2596e9d2d4ad8489395e72b04ad80a249995a4c43de368ad04714a884d047142838c6d3ad92622429f8383ecc52116aa914eef8da1ab9196254cd0e6fa315453d69a424a749495953330c25054e8493f4ae6692df4ba2557d21292a665d1eb4d5b9254cc99a4a8494e1c5177d0be8f91e779743352aa29eb4d4985d93aa74948da4e7bcce6aa1)
(br 79
(k 8 13 0x4844ed42af1b2b908b1b484a0e468f8b587b1c98942c529695a6613384aa48945afc10e4d93384afc4db1d52255b2465314857220e6690e849728927582212cd3dc95a929acf49aa2b212129550aec4c5211169d5f97647d8e6689d4484d60f214c57223ec722acd5093547d0926a2264a5ac1d82eb17e9ea823893d2fe6249d071ea854544ecd642274ad40512524d73ad092125397e6391e890ca63ab49d6090752d3d21d4514e99cd4a590e41d2790c552525542cb)
(br 67
(k 8 16 0x5050928425612ad12b3e9161bc8ba0a1292abc4055e56afc454ef22d825f887cd4ef48572a71266b94e5f9092b4b9315c69b11f574ad4c6464d46f8d898a6d2712324d2aa2c258e2bc57cc4a4c9d8a26b1b4edae524e551535454ad2758226aa71f4b516a8cb943eb1d722128db95356c909254e544aec45866a4c5fc8e8220241afcbb538bb8496a44829e6a72909a2aa49d60862a9caf50bac4e872c2501448ad14e8b25542cb)
(br 73
(k 8 15 0x424a12569c9314261eb5212b72fc50a127a972a725e87887d3d454c6564263645abc6398a212c7314bf8da6c549425c85794e45aa4892858a1077d2dcb92249ba568fa858e106a92859a31c54abc45a9d82eb0a13e8af4588baea829296a2332b41c5ac7dd61432f0c19097f0743e664d441936c748646137313d448542cd24263c2636bb16a7a856cc5362d61223c9b4246bcf4ba18a26d6b31404f24247111f5b895a3691a6e1e47d17315052a2d51518a8aa8b41669231ae66d1c66a135d25c5dc6e42314cd2d49d2b582425014488d9d698a12b516b3512b4dd9b1514f505216693684b1c75a126ba2c20d0f669ae9090f84a5542cb)
(k 8 13 0xf54e501214ad224505092248f6398aa110963a5c5f98a951214593320d2a4249d639b22758224263c244ac05123bc84b1c424ee3d90941a5542bb13a4b8f61fc9d13ad7335165d88f1169d6089d25d7231d0d2bca725c954489550bac23d2a1762a11ebf4f6023dca714e26a6e8f17653a028b25e62212e519b451ef15a09354548fa548f2464292a8aa6a9d27295a5e422546395b0144820e129550b2c4e8c725509449721f4ef435429b)))))))))))))))

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro c hr hb h110 h127 h112 h125 hneg h
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x10000000050004000000000000000000000000000, 0x1010100a1118140010100000000000000000000) := bundle0.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, false), (144, false), (88, false), (80, false), (160, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x10002040004012000000000000000000000000, 0x104b1118400000000000000000000000000) := bundle0.2.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, true), (148, true), (97, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x10002040004010000000000000000000000000, 0x104b5318c02000000000000000000000000) := bundle0.2.2.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, true), (148, true), (97, false), (117, false), (107, false), (122, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x10000040004000000000000000000000000000, 0x104b1118410000000000000000000000000) := (br 103 bundle0.2.2.2 bundle1)
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H2 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H2.result
