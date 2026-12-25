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
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4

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
    ClosedState 0 238 (0x100000050004000040001000000000000000000, 0x100a1119140111110000000000000000000) ∧
    ClosedState 0 238 (0x100000050004020000401000000000000000000, 0x100a1119142151110000000000000000000) ∧
    ClosedState 0 238 (0x10002040204010000000000000000000000000, 0x104b1118402000000000000000000000000) ∧
    ClosedState 0 238 (0x10002040004810000000000000000000000000, 0x104b1318402000000000000000000000000) ∧
    ClosedState 0 238 (0x10002044004010000000000000000000000000, 0x104b1318c02000000000000000000000000) ∧
    ClosedState 0 238 (0x40004000010000000000000000000000, 0x100104b1118410000000000000000000000000) :=
  ⟨(br 78
(k 8 16 0x774657d38c398aba5a4f1b14a4f90ebf19e8793377b0c7b9a661841b8c2792a1f4ea349dc3487d3ac659e7b10f819034f86f4d59e08781b0c3ba06cf3a8c352a3c46d0fa495e33e3e33c2d15e5f90f6794447d9e81d2828902cf92843c0c579ef1b19f0f14e5d97e619a48794e7ba072a2fcc311e1445940b3e6aad0aca4e279dc9b109020b481248a25f54d3089f11e4d8c40ac4f18d064d8848117693cd447936750bb4193640924511262fc8f3b9843a21e4f52d3949c85d64938f790ab34d4d4fa1dd2b5f485cb4289034d4d413e771a45a20c8f2add4bea6a46d13a6a732129e8586989d64b2d5)
(br 48
(br 168
(k 7 12 0xb451eea90df47b9ce5fd353521e4845a154651ce951cf21be90f3de9a34cc39aa0446cfa3290d5245f996ea0e655b2c85208cf30cbf909d44ed75395356d94f38d196784ac6dce5d3422aefa2ad3bda98972975484350ce429072a10ebf9aa946794e5f853a04538fa6312e58cbb4ad4e778d87f4bca517ea78794d4d61ad5)
(k 8 14 0xb32ac9b0b33b93643d1b539044994d575716d9f4619aa479947b9356f636295a6295ca2068fdf426abb8d9a629ce7b1d743a94abedb6424343509b23c3a7511b4d9448da94528773283ad5ba89726ca71c6479aa4f09a3e98c0e89ab32e84398655df54d4d424235156faa6a6a691862fa24afd19439752b7908f67986698a76a8a71266d986528a76a9dc4790a6a996e61669323689a5c89bbc81b9c89bdc33db681a1a85a9dc614e5d3541fd7c6d85b3b966751664aa1d7e17429cf76d9d537a136a289022937519642904ea1b71b44d1919e29d0e4912e36ccf53a04ba36d1f1b71911f5fc4c33ed6175b6a392453a069a1c647e9ecf19ea7033e3659a1cba254a2bfbe85d164779054b8d))
(br 168
(k 7 14 0x1873b2ea9a9cb4d04bc6d7ea7885d54e571a32cf2be6787195aa7b3efa25ea9b3c38e6ea9a46cb30f2a15acf9a89319ecb4b51fa6a0434cc39d956a509f1f4655583ee55539d90f47e9a38d4f67b542ec5abe8db655753969a9a89327c8daa6c3232872e93439d8611952956f739d9647cf742d7e21687b6c6549624d233baa6f73bdaa0cb7353c8da26bf0a3d4f72a6c659e75)
(br 38
(k 8 14 0x2265d12f538fa659869318665d1c3d976619531a53965b6c3e94e478ca2148f3b97623c7d1dc9b6188fb8c9b65e8439d962329336d470db188823ca33991259e21c791dedb6194d22643c6c49a46ab434126cfbea9a791135373244efa86d64d20eecf30cbb2aabaabb951cf4d1b6ca8db51e9bb543436c97a4d5951d9f7d288633952723289b3c678e7531a73714f4659e43c6c618d34f90e8f2ee343ba9e8c91f6188f5d887658a6a6b1b4346190d65d643d8ce076ab65c84d223c24ee67753c651ee9b32a32e6aad28861c6d3729e5329e5d9866999461a6c47d75a6c64bb79)
(br 62
(k 6 11 0x27cdb226a99c625e363386db8c4718cf644d1ecf11346dc66788f1ee3e85b0c6d986678f733d5e24e3e46d1f23f5d11f5263755d091f2c687d754dbcb546d8775f8bf8983fa5deecb)
(k 8 12 0x1dcbb1c68c8eecf0af71a32465660c4810766a8f4513bb2c0f4513b8bba78cb354cf718cf8ca3c298973d8ce0ee363986751cf742e1a2bc9f6a818a94972bd1ebf0976a97636cd52e9b5434d528a6c6785f0cf8c9ac43d262f9dd9621e77b0cd54d83b22c6732cd55f86db2cbf1962e90acf0ee6db554e19ee31c6cb11b40dc6a70f738d967706732e36868776aafc619aa9bd08529568fb2c4391b4354a61afc8c97e19c8532cbf2f867214ee17f1b53b3f1a4119e4d94e29b0347d7e30cbf3390f4ed1f6a88b20473d1ca54788dafc9b186670bf8f8ee8f1c647d7e4794924d36d5d08a726ca9a6e8dafc6191f5f99c28e6b44c876790339d7e8f19e6db56f265)))))),
    (k 7 13 0x1090ee394e621d0aa71c6498bb2ac71926539984faece3458ae8b2811cc7953873aba86cec632ae1238c93179bf8ee469ca104591e485caa9c8690e558932992353c2473511ce232f739ebea78a78f851c2e1e14e4a8ee875f91f282f75588f43d1f599848d9463dd56097a0a4af728d7e26b0d23ee323e87c6d762ac22e3ee3579d48591944c5dc2dee3dd7e14ed523e1e0de30ccd091c68b29e3f3d),
    (br 143
(k 8 12 0x1172a44993d53d46264a1338a928ceeb320e8f2ca1fe9e2a49d55b5c35c55e9f1759884c85175d859c5d569704ccd53f2a349599491329fa92a910a62c8516bf17e549765589297455cea359777b132a4d9566266861dd3d0cd9edec3067a66d942aec64714255a25264d53f57646c72429a9176d4d61333548517b992324ca32da32aaeb340860932cd1aca307d5d8d6bf2c6ba20cabaccb99669310255a8d2e9f)
(br 155
(k 8 17 0x47aac4d8b14bd1eb711e3dd594f69e4f6be5f8abbdc97addca2af5d9f84cb94a517252d94c54569262d492666ab32f26b8594da4c93dafd75354fc456d6a0d25662aca52ccaead6a0d25354fd262baf729647dfc9e99b5f2973f2feb5afea617f534d5494fe862655f91b1c52861c97a7a5e7723d7656c3bbdc8f25cd75984e9467ba0e8f25d6213ab10eea55fb6c9f933a48a0d3ca48fee622ab33149b26a8a98ae74ec336827721462a86ba267612c48518e930c7a09dca1359412c4848fa710ca3d94f4feaea0d8466c049ab027a8fb490faa14094924c5598e5f9dca14baa4669b6336824f54b36d6d506c26086b52d2f36c60b354223c50adc50a5d6317)
(br 146
(k 7 11 0x9f146419765fb6c3e8c15d92662acc9aa92d7286ad86dd654b4f5661b68f53c4993a9f6bd5c525529989f9dc1cbd9ca55eba5f541a4cbca99536b8ac9b68f4beb623d2f27d662e6812e2a13046d99b415869f17)
(br 158
(k 7 12 0x1431ca6dda4939ee2cdaf731af5f2a65989b25eafaceb6296b72e6afa9662ace9e2a49d305af1719a7a9ca2cca93954a334f539420b14599caa5378b1167873dce51ea72a94c58bd0439cc7a18bb1eeb32de9e14f59b9cc7ad945315ae6a4b75fc24ad87f12f4f27c73d7dae55d5b1fd3f57c46d6b55ee6c3abe55e834f598c735e8623cd72ccc550d7e8b)
(k 8 14 0x27ebf135abb5c2a55d5996e6395d93abe23d3fab94197d6c204fe5cc81738a0c5d2e6dc3fe2c995b93e10245d2eb32ec5996297add1e4d57e45cb0cd5536b92f4fc6294aaec853580d3c97aae584abdcd6616e995048b5f96b5055dad854b5cb71524f916bfa796527d335ad4f266b59aead8c0accd7a7a0435d5b8bad6a7d842fe66a7d445e445d956d4c94b417ad24506de5245b565a0b9ebe2ccf731cd7ab86ddc5534d46da6aa9b9cd7a79715265e2fcc79f84fd5c54d3c28d524f95f4fd66e727e97b1e034313e54a2e4feba31565a083ea7c9fa6a99242a9d06865ad172775d2422fdb66395341ad8a113e54ccc4cdac6da5f1714b5d22a2c660b1ecb41a489f13a4b936a90995187d2653e314974db6c4f9528baeca0a2e24ca34f93554ade9f07))))),
    (br 99
(k 8 15 0x59683271173b0f53647745895ab4a929d364bd5615253a6c4fa2caf93e97aaec6730d91dcc12fcb94589d17e8b25d562852d292f54d84fa6c4592eab318609728b07f569529b06b4faace75314a18d42968f53642b5427a9b2cd2ae9713f4b1b3151ea6c9cd1623c9ba7cbf2c6a5cbd3627c53c7c66cf466cbd2111644afd57431598a92b50d3da288fa348b2b855a2c971428d3683dd21508ee8b10d37956970ee8daf83dd428b15a970bab08ee8d117978fe9ba48a5dbd3b515350ea53c943ba9532b3159929574aca79a8436552da2a2a282f71e41b5611dd1a44afcdb388468d56d2742f1666f43c53c7c599fcce2ba8494e2fe838113a399f453a5cf61f49d0fa4ecd44ec9444a1a50551ae9b24352ea51565994e52a6a1e64a754c82e4d66c902352ba8adb4a0b023ea2a9d54d1e93)
(br 78
(k 8 14 0x9390109755d061a7711e5392e1214ba959632d061fd0f3dc95a5d261e49328290a95361ee831ee7d55aa48a98ac08faa2a6a9586b2e2b09e62e3de1a2b23ecd64281132409254988f2669b1254ba4d5a494752a49aa4aad509335383c906a94b47724d4adb2be8fa7a33c7f14a9aa2a4f23e6b908b59b273a5b3322a935f8ad29d2d1dca124db60973b9b249c352b7ba2c55a4e3f8499acbf36c909b65fccd274592130452c052e24dee9f)
(br 84
(br 82
(k 6 11 0x651978315f99a4aa7d5d2b0cac19355754f496ae959c4879162668b35a36157334bc0425d96195574acee55d2b49c841fcca1ee773e91a26e9ea5765495453089746e029092d46ce341)
(br 98
(k 6 9 0x20432a2c1e48b40a435929e92a7a22e2e9088b95c243c9255050236d2b328a1204db452969792b38871a088b40a427d)
(k 8 15 0xaba973d19649b6c22d9a17e7be04faacc341c561878cd1f50999cac4dd69565b69585ba043ba369253d875c44ddb753053ccd6bb0d24286672bb28db54cb0d265a52446d84938db52696812867af511a2848d668a7ac98355d2b29cfa2046d234bcac2cd0e240a435920e1c84c93e7f1aeae53a567d229010fa569c46694b7ba047b9b6a17a893234990f7388f740bd42c2f74098290d6440a427d32cd443f22a493b38849de4710433ed258217484a34559f4c11574989746e763e94baca1255d4b7aa04a5a7671b092b4f43eb6d2f5088d9f6832511a1b48d1ea4da9e7d2291b36cca9a845e3e92a5771389174cc3bd3d251c4459572ae374911638a938113da485d6da6b014094f47d2b4d4808e265495822e32550a8345142b29799a8a1a09ea24ac1486b23d460cae8b15)))
(br 75
(k 7 12 0x20452c845ca84999264593e5f8295172b5c8a4a56f545413e812e6569ed1440a424fcd5664352b4849f55bdc55aa62849927c7b97e8b9589922c9f9aa1ad926a1be363989aa84ad6da1a5847121a90a9d022b4a72851615499a97254542acd53ec1)
(k 8 17 0xa890250bdd1b43c29d423b92608684d8c49bdc599b751998b38da1e732c659525848b336ea207d59a1a4fa4dee7f0ad4050236cb2cad0db0aa27935ec18f636d21aba2a434db203b121a6de04794870e53d1fb1a1236ea21565d27624d1246adc0b759d3cfe1ea81484a14f97ead28250a66663d4e71367715653a864e4ad3b2a2a089f40a4ca09dc9aa56a17b91f8da2c508ab2b4e65841cc9f95d44f203ebdd264dacd0d27cfe2b4a52847bd24284a523f911cd4fa5c5c5f9ee8bcd49aa7c4cd7e2fcab7bcad0d45b646d89f29e1a43d339595d2043eab349142db4acea604cd1499994e45db5598a89f2969e9ee6d8db2ae045089bd3ca7b0a1a24d1fbcb3436c8b5094e7d166568b3539333dd3f599a840c3c1fd66285b62967f4fccc4ee6655d0f4ceb2848fa8b9289f2924fa2f1f2926dc953d1ee99cae8ac1))))),
    (br 99
(k 8 14 0x13e47ab4a922438dc4499561cc9b49d66810b3c19432ceae50edb6127a739ee6da84498a1469b72b89712e47a8cab24cda11ea32ac93af895aa5b70905736d49b68b347eae8aa561b45736e122ae8aa92cf36ed68b15a54830a12ad2a5025dc7326d6317252912512be6d9c46da9681a8859d5ec2544206bee736d432511e598a52b489a88ad2a489808a324cb340849c1cdb50a9c39a4e41d5fb187333e33d8cb2a3424d4e892caad0a739b669398159545b1e64da20e8533e29ec641e766d1665913b83a3458d3b369634ecb2adb89ca2ccab2c69da4ea714e8d12623d4e55a24669436dab5024f4c0df42b4895bd949fa5ac0db69341)
(br 109
(k 8 12 0x29693a2c2053e338813d845a7ca726d5a2b44f94ea159b345096253d27598671ecad22e93acd9a50c8f2cdca97142284668ea810ea52a3d6240541286712847b93e7319a29d36810e6529368f56a8c3e91b25d4a61453dee83a2f7109f2f89f23ec623d266d2de4f91f35508731944ba3d12bb17e4794e4f8a51b47d4b9690e64d9253edc4e21f46d1bc9312ea527e9ba0e8bc0423c9e3292553cf627eae71b083ca9446d1e7d588b0a924f45bad0fead8712b761aca8a2b485a4df4a7a66605717ba4f654087317c4fab43fad2a2a14429f542a9)
(br 101
(k 6 10 0x52912e52042353d4b840bdc40c9d46b30a55192e9f27e7b9469e853a8c4294b3d8088bd0c99a2e8f1ac7d3882f94a8d236479567d58847bdd271fc970d65690a7326c7b9f502a9)
(br 103
(k 7 10 0x8117650d2e8b04da82995b8811e489234a558840a8258cdd4355b944d8a0a64a4a95b226693a2dca194569cc8f2825389ba48b749cf7a987b29e6a8151976b31021b2bb25e2e14e52ac5ca406921fca30fe9b22e7e102cd3643891e3daeca325e6a9f)
(k 8 13 0xb5ac2a8a834913fb394e83cf47288b28d52293732934b28a584fe97a0c8a949396829759d3c59ee225c3eaa5425cd69a88835894fa0cac4595129f412c5662c53e1c4b154afc47853d3c6f14e9f2a9494aee62934f29e3645d355252b4baec5d89b29e9badc40a8225d62a7728b71ca45aee5625ca320e3b936bb2fca74f826b875c545b9aec53d2b50dee5da5c28502328a1205724fd4553d4339936a359859a04a11e4bf2c428cda3290a7333446c97205167d21253a6d52e71465d83e99a23c5cab2ed2e14658b944b8fe49d46b327f2b106398faa95b89716e59a56a3136a92ed4e12eb30e253ec258aa57ef3))))),
    (br 160
(br 133
(br 108
(br 138
(k 7 14 0x26ccd30c4fd034d536491752a916609a641e364d517a28cf39cd39b9cc799251459fc4d4341d37679a64dd0773a0412e752343a91a40afa6f2c359116b72269bcd59e45cb77989b7389bdd45fa0c9bccd968f09fc4d434dd9e26cc332d7e4ddceab)
(br 154
(k 8 16 0xa510e37a4a99b2c9b9376988dacca12369b23dee5c48765adc30c95a6ea56985169eb724e9f65c5ca7a6ea197356d615e48f2274f0a989a9e3dd4f65c944fd96a7cc48bd0ec65852550d3753c9fa3731bf96148d4318b4cec31313a89a3731b889d2acb3996a7c9c93cdcac99a61c94b09594a9531318b266de54ab331aab3c2665f1a53a1a45f55832e4eab20693a74939337b9968f4891319671c9d0e53c8d95647bdc4ea3647b2d362443464f5551d2b61afc4dd2b938a1d84a1668875c4cf24a95aae62e7)
(k 8 14 0x554a2c8d1346c2fe460cba7966cf1637aa8abf93c0c49dea49d2a48c5b9ee566a6aec9eaad10a5599520a9b0a0c9957ce30a3b44b32a6aaa2a74aaa8aab938bf39c54ade373f1564bd2738c9d5b8a6d14e3186ab5f8e32adcf2b0c349e8a71ab6394d14fec2204b0aa6b3176d116668953caa54b88f32ed662ec9554d1459952a5898e7344514a593cfe621fc93a7c3f840952a54fa7eb71865da5c5db9c558a938caba2afe56395534ae872d13716650aae2e19f633ce069584e88f3ab3cbb0a19da6c2ccde2a69bac96e609772729e8b96ec37293713f2b0595299d5d4eb1740c33e0649e57ad13b4da4e61b95021165d9d46b58d2f6a9d550f270a393976146cf39c4c93a2e8396e5fb0ca59375d88193927a9a0695a6c5bb35a21f46d095d54da4ad033e9142fe265d24f7d22e95a955325)))
(br 84
(br 144
(k 7 12 0x91295962949181c9471cf473a072b13a9f8b71deae4993f96849d4d5632d2d24cbf33e1a2dccf2fdc71319e5b94f50ca1cf452cadcecd21a9e9073dce749a06eb16a628b53173a176f729c52b3cb7928a52de7b3b)
(br 104
(k 7 13 0x13f40d2d14d65a5af733c2b2bb7bcec0fb3123d964ad3196a069d871cb5034ed0f2722e8189f29e76eb25ea68e6559c69b85d1f489da8b54a851e7ecb169b9cb66a32d3b8a8a3d64694c64b1303fb2cb37b94e4ed6ecd)
(br 96
(k 6 9 0x92926f71ef3b25a9da0640c9ba7a95b9d0f2718aa28a3b9e6aeb125ab8bf658594953531495968b79dc4c39e629e931a294727d2b9a87d2362a27e4acd)
(br 152
(k 8 15 0xb32ecb709599ca9c6c52a764e2766e51c41a8edb2c2a797f5319e55cd52b7b8f729cb719e4da26528ab14acf2fca7d59a4107154adef9d9fb2c5f8dbafa6e18a41d54f39f836e649be244a93fc4895d4ad39d0cb33cbb4d8cb2eccf489a62a116b30e36dd7455cd42ad966789baac9b3f9385a92b7128ac0d34994345d59eb8cd47b886afd16b391857d02718bf55c9c55ccc40881b08b52961a295c65f54724d573f95b9c4fd565d8cb5388aa574f17621c99534abb1a57271e7370ce8d99d1a53b2f12b34cfd7e29cb359ce313f5a92a91334ce8d24893e49d2f5da959f0308f29d965d8b340cbe94b3f678a50cbacc544fefa52cadce2b2cd5bcec4ad3652abe17c9344cb3a6c95a95ee26ca53de8e2ec5fc0c5da8edb0ab5f98b2b938bf1566599e9508ac517eb519e5fa967f2d)
(k 7 13 0x48c73a5a2c29ea1c3ea8ae74b59e156e74b58a2d4c526d97270952d4c5968a286b35314b565c4c5f4de5b8cf39ceb628b565cec659d622ecb314bf26e97a5acfa287396196b3cc519e59cb78bb2e4e5a4e52d54531462969a2b2e76a513f4f93b678cb314b5538a2ced6ecd)))))
(br 68
(br 128
(k 7 11 0x21acd0ab358b23e935aa91e911d6556da11ebb7a8f56685948924992263364693866b3cab45d1349c6233466bd42eccd7af249227665c4caac9d23590d127f5d7a8d34a94a0b39925495d768a49c93c0c9e927aec5c55cad6b69)
(br 104
(k 7 13 0x33c834ccb528c19696cd515157255d8559f48726d6a4d5254554713137479562ad6a4dc8f2ad46f50e67a9334d8ab43981484c0a437917679a56a3da5595a8b51ea3d10e59555472722e21c9f8388b28d4e5fbac34ccb7b91b4356e4354ecd)
(k 8 13 0x16d494ab38c67c3450a4a9ec9c44ca5678bb34ca36598b3b18aeb27a86b345d92e2ecc57588f18aab38e4e4359b7920e4950254d1e19e5fc4d56244b5254beabb1519b253155586873ced273adc75912bb6a4a33cbf559c631513296762ac51b8e4e2fcc57599b6920644e5a38cb22fc8b1bcd622cdb3e93d57d0736d1e4f58a3aca2ceccd868e74b50314bb993f969971312573a072721acd1039a92af5bc90327c969ea73a074715671cac2de1af34c93723c93aac718ab4f8ab38d236324e8b93d50ec6ad0fa50ce6558db47aec47903559c74727a9fa0690bceb23d5ad0c549626315d666c849ed7432d367583eb2e26a299a11e9f255037acd6d2c1)))
(br 76
(br 128
(k 6 9 0x25c698f47aab2b50ea9d2b26d0cf5aab225cb5275ea274d3a28eb25c89b4c7aa74ac9eab5e492467935574cf7a88193abf09220946cf34cea2ba9aafcd333d6a4358a91)
(br 104
(k 6 9 0x4de26731866981b62b0775a2c4dd0d49d4e46dee5bb3441d0d46c81cdce671956a303e8da01c0aa20e2469233abd73227a968f524d2d9ae0551ac8839cc7ad2c7aa6b270f5a3c56d29d)
(k 8 15 0x5149ebd4868f55b4c59ee24495cb5927a92ea489893b946d2567a3957192871bd48b97f032872d9a8f355ca598689cb50386de445e1a40ceb1ce81a1e4e24d3b8993b40d862dcc316e61a3c9aa745f9cee37a9641696d5361a3368a30d3a1b467cd7022d43a9b433deb35488f5455451146d16b0d11e9ba3686a54605457acd58215686b347b92d4f8ab958eab50cf819ea96a744b93a21d6a49d862d59e2346d669a649091b3ccd7a8f733ce75a98a911278184557449d3b35255ea16a5916b5d1b49573b07323d4b51b69f92581dc46d1036096a9520648dce16abf96c3467926509eb35bc8e73d52d0ab48dea73a5a4918a5aa444a8f558cf3aea6ac1ac89524f03206f32269aa07470a14b5b644e7e81a6a9f1cea99c624d35559274ecaed331)))
(br 172
(br 44
(k 8 14 0x15a4091e8391392d4c17d54d972730e4a3cd5724d3b1975389a7489907618bf75c345f9139389da5d8675b8c92892df53a494eb49c7b9258bc4ea6395354966e4dd25a28c19d472b068757c72cecf371b048a95f33db613a9b9c73f125bfaaa79d4d6639c9514e3cd9e73e655d819551978333e6a25b992461b3112d40d3a40caacedd627449cd427ca324ce72589898afa9d26b0d38d860b540d4d3720e7b9378b94b8992d60e469d7ab4486a8a45f3a1b47526983176aec4c4e8eb177a91749c6220673a7665c9d132ce2f90345a7717488c33ac8712e4abd47af2475a26ce8b526a449225f1718aa2c9ed301)
(k 8 14 0xc3335232ce47aab2731aaec4c18662b955d4d64e1747529432d8693cd62e89a4497a4f6911586a6a5bd0dae8af99edb4d50d1e65dc0c30d3a1d56a6997619cc9031b481a549fa075d1157bc3473cd52219edb40d35b4cc432d3b8996f5f64a554e58695338c44ea6718b441ccf3958675c34c18e76792555df6f213b67c4d072faaa8ea56c945559f0d38c8492875728ad5166a24b2127b5d15b3538845ec65d6ff35b095d10e3a90355cd662c1036a55766696a1888b23cad1f45d96a19c0889aace31cb0d9089ee647a9ca2d0e592df6d2d1))
(k 8 14 0x45cdb294c513a95059e8abb95a37711378ba56e519a4fe568d91b4fe4f5d2ba404bb3199e44c67b6e7e18652b3cbf818b534c55aec24ccb5fa76565c4619d48717eab9acc47196f38e9e0bb92a7aa59d89d1c655ad4a9956bb9393d758b54956d19f5326a5ab8c6599e5faae26256ab66c849a9ca26a4d6a68126a92ade496a68f1d6254e63ad2747cdc98a7650d871b19eab5d839bac55c4da62051b0b733ce7371d6e320e67aad6a3dca72dd9ad1062e765a36d0392a7a40d3dcc86199b2522693ad6421172b36d034853dae9311642acba5a9c45868e2ad76959f42ca748188f4f9d66a3146d1d5cac1))))))
(br 139
(br 108
(br 115
(k 7 12 0x2574553c8ce84a79194968a9329e4ae8b2329f351029aa0e2ee7b5917e495762fd0e53d434ad872714f4985d94345918bbac8bb9aabc5153b5989dcdc48d3b4093b9ba36672b5765151b2368f2c24ae8a8d99d86a50779b89ba84ad9593d4651e2b54ecd)
(br 103
(k 7 15 0x4d5432b626a9db19764889ccd5866694b250de4093952a8f19176939862b59a46d5352a8f3d14724b35b0aa658e8a2044aaac4a94f4093359d153769c4c9da6e40a3669869916811354894b1b4dd662269155bbc5588327d39598a2ce4a7a874765bdc6597626ebb23e2622632d1b31a46a9d153b5291b579592945da0447d1d8707)
(k 8 13 0x334af26f13227a10f544ccdd0a0432cbb93a263dd9a2751b57c8c11eaf6588f0ab47a36af25d774707d5d93d9393732c9bacd9a32e2617665a3d5f5913a27481a29355166e51420537a2a94af13f898815295ecb838938b34e91f611a64ad6665d148cd4d1b7b80fa50a950229636bb2cdde11ebb25d3f13a43c9c92925a9a6e1cc8f2768b1328a4ce6e8db348d85d99a4d47abde6b712524aa708b4788f29ca14092b8d89cacd3ab70e52364ea8a955792e53d1c3448192945898ab54c3f967615967b59798799ca9cc94a3cf51914e59a5c5c563489259cafe064aca7c6c27672a3c0c9cb2e0ec3)))
(br 140
(br 134
(k 7 10 0xc3073b34ebaea944cd3f579964ce764ef6ab52e2b0ab214aeb566ba56e9ac5276668a991a67abc67a8ec34a8e74ec5d5358a1646693b390d29152d1475861244ea2a4579869da45592766195f45628ae98439e8a3aeba912a54b65)
(br 78
(k 7 12 0xcb49ca2bac24d5951d7e4bbd4659a6ac8d3a3926af10334d0725c4aabea6b08d12568ac328a9395b24f334f5864cd3d6094524d59166a1a0490902a565b9c594b5b68b2dc4957aa8a636b21a53b0ad9dc8d59378598b2bb27cad40892d9457ad4f55168e152658cebfaec4893f7128b4724aa2ce54acf165494fa1d4b5596da49565ac83591e59b2d3b2bd4a595ea1b4810cfa6a5475aa68ab7)
(br 64
(k 8 13 0xdad314a3aaec32eba6194f6a4a5759eab517617681bacc33d56a310b525c7baecd3a985296abb9b861ad5572103db3c49aa655b0c839eecb5a8c32969392ec57587740c9332da624a4192a599ecad23ccb5da4424d8632cc54892e156a9b0ccb33d6a4eceb30ca5698f75d4246caba9d41be7665ad5252a69ba9452aba4ad1576612ca6296a3dd4d595ea1cf272ee8a0c53d6667bdd54d90893b1448953acad4739eea3bd47a99673d16ba2bb591f4912baa6bd4aed152ac11966099e12b7389b65c9c24ccb41bac7399f3b6293b49e4a32d273ad6a20673b3cc513e5b9ce1145f3389f51e7e7bb2d4aa9)
(br 85
(k 8 15 0x99ab656d8667c8c9e93fadb6c9298a7aa4c62aae499967ad1c5a9279292162859c85eb6f2b66790139cf3ac8c53d68e49d4c6296a2b7217acdc9eab62b76d3d6464ecf54995758d273d68e4aceb16662cec65982f5b787ad1ea64eceb286f59bed428e91b283acfa34ea439c933e952cd6295d595633ad6a48433cc3918916d9275d7ae64315252d5b649a8e15325de8952a6b2595753168f674b3b692516a609235d0f748a55eb61166628cd184c11ce553d4b2b16ba2bcd32ed2a22cc14fc65a5479a5680a72c54955227ea91a657ce5a345)
(br 71
(k 8 13 0x18adb12e6698265b9c406ea9f9eecf1b675a7653cef93857b2cc17aed4b1aee66a4e5969e1b76753deb9920e759de7992556493295ce1ef2329547678910cf5a9ee57a94575eef5067ad64651e4f6dda94d1265b88d294cd91dd449d4a669eb5dccd4c33eea9eada202f5294b5ae867a94b5549a22ec5b9ceaf3ad3fda8cd2cb1318aeb29a406bab2bd733370c5579255d96a2d48a33c4eecaa6b14b514a48c9552103b6ad454a9451e4e9b8db99bd6ba49cf533d013dc4cd274ddeb5d24e7a8f5c59676d5352b61186659766086597739184c119a6095e3116e59ae85d3346593f67a944edb6679e6c528e67c95525653f25ca3b045ba76bb266338bb32e062ee6eaf4a9a345)
(k 7 12 0x166972fc9fa9c97996a1abc899d6f30bb459829f95ee715e9fb3c7a96a928b5586b241cad32ce727aadb0d4a196a1b0d262cc5296a7ae643e8d659d856e5745296a5756d7aacb3356c99aba59cf469a7ecf9b8a52dc4a9a2344aac48bb304cd2deba619f4ae98617cb7254a9346f24055b3dece59152334af998af5d8a536cb7679ac3d8e7ab9965bace8a73))))))
(br 96
(br 84
(k 6 11 0x55abc75a26830a2c95152555ebb15ee515e9da5b2b1334ad374f5d61f5455799ae7145a39ca4aa429690d50e2af312d4ee2609a9ba3c735799ab7)
(br 76
(k 7 12 0xaba770d4f4aea1a72e656927a4f7122deab54d45ace448d93a489693e84ed4d377a95327537ac9371278d93a9bcf5253130dd487d3134556722590db9a872b6e4a4965a4b46d96f35999257b98a27462aac3169e66c6d534de7b791d64ac836d9ce1b495435e689)
(k 8 13 0x27b2311a9318a86d1c499de56d3d759a6435e6b708aa8eaf3b8339e67d3351a938c59eb6caa9eead893abceb3d4cd9eb9c8692646d0da38579474ce267726a44e4a4aa346292b3d157276d8eb3d52773839abc47a4d2d3d56f790e24d6f250ec24d5ee2c2bccd52da39675e4a1af3813d4cd9e87d50cf70b79aa5b471ea66cf513690f7928b73ab5a275459a9534dd45728ab2aa92d4d371659e85d90a049ba7b5d0b7aad37aacd4e2266938c52eaca36cf5ad127aacd6c2207251d66dcf50724a2ce7a83a7492a7a39cb7479554f5254093b530e75d9964f5d6898db57cdc56d5583a269ba4b452c8ad58c75d54b7ac212abb9ba8adb24e4dea650c59315ad9ebcc6291e2ecf339add1359)))
(br 144
(br 84
(k 6 10 0x25a57cf5074942967a92a7483879d1e4a33ce79e866cf525b7aac62aaa9ea0e3ce4b5316e244f3668bb9d9d71b2369f8bb7593f40c93898912ece733c4eadd5e22abb27e7737)
(br 156
(k 5 9 0x928eb8392539d4c556a69d107998ceb1b255768e496dea9aac578cb39d9a39547455d737)
(br 68
(k 7 14 0x15f3d3bc81c950717e5555b24f4715f3d6d9ce2bd9e4f507496deab15e488bf09147a8697abd762fd5a4cd3d7389eb34aabad13798972bc4b97669a043ad76569e6735b899a2cd34fcaf67cdc25d6e678b4aecad9d925314496c6a7de59a2356975c6cb18cb5d875d66aa15e5fd1c92d65e651cb6a4a3d4e7aad649194b790f752a8f69678f30cdb3b3a62925acad28115a56de67346d6f53)
(k 8 11 0x24cdb27a67d6c389a250c5457a4a36e9e838a732d074955641c83b2d3b6f06dcf4afa785dcf67675c6ca78b589a4a454cf83d4cae86daeeb6344bf32ccd9e85db6cb78a913334af15ea567cdc5569e3cd03928d3a9e91aee0e2daaad3cbaaab251d62356933d8633cd3074e9690cda3ab67728ee528ed68eacf20e32e4b6f558a39cb4f1ce75d543aeab130718a8f3a3ab725296ad8af658b775c1ea619a75bccdb2dc9d8e72bccb99b3c2bcebce8ebaaa4a0b2f5aed1c396daaad6e6f59))))
(br 104
(br 84
(k 7 13 0xce41976b793b5b5591f6c2ab125ac93b3ea747599b1b25a9c8359a92a8aa4b452569c93b8097737096d9c5f4ec7326e2626a8a9f492a2a6d32aa6a6a9557b3c4962666bcc26eaf4789296b13334e6b7)
(br 156
(k 7 11 0x9da4e9b16aeb1561de1aa2a6ecd1452c84ad14ce44cef4dd7619745b494593abca2872a8b597ba6644ceb3368ef328a9a84ad55453946595e4ecd66632ca79dd6954e2a2ec9724aa1aac57a7496c368ec320299a2a3dea63bd074791330ca9abccd869131b6af9badc4e96a2d4e64d896aec9761886a7483a86ab54c6da6ab2a9b454dd5ecf)
(br 172
(k 7 12 0x1ea48d6a728db2fe4ca2a1a968f5394b59ed9c1eabb34e8a7296ab7334baaaa3368a2ec9d335ea2ed033356a3113b4eaa656e1a9b9254d68a13565a74621b4b51f4950c4d2495072deab54d3728e79aab4519f0d448ab54d375143de4a9a8f39ea7533812b69e92524b8b59c4cacede9b925a995b1672ce03372b67bc968b69)
(k 8 14 0x534668cdd0a4d471014f492a6b615bd5649d3b3ae3658d7959535a28b3a871546d454fe6edb27a8a94546db6455264b68e4f5159ab0c9aa9a3368a16563536a69b88ad4d454dce609239abe36334972bd1eb713e4b96a57b3c3d4ee9399e514f5cc8339067749c66cf4a2adc9ebcc47a1acf08f5d90679953435455b8b521aaf678070219a169459689ba8abb20cb712ecf9a9351d61b812aa3a8ab54d2d7ae66f24ac4de2a3367abb27a46e6b47236979439bc045a9b633526a3bcc93880a2b4522b534dce63cd1e1a649abe36b712e5a86b50d5ecfb4a24baaaa3d545336f213b151ee8a99f3513b3d1378a8cf9a89d3367a0119e9682d2767b79c08a29ea97115394da2dceaaf0fa4568a24dea9d21a9eb373211a36a5c7293e49e56af156a9a6ea2b34455b636ccf9aa76d299))))
(br 84
(k 7 12 0x10d25e95c6c6dcdc17e5dd8462cddb632d6e26eaf67c4c2dcde32ccf448cb9f8bf31462b2c57b3e2639c4dd16cf2dd4b450c513652b2dce39c59ace45c0d9e3cd6f2708f5794a2049bb6c48ada9cc8cb71369b9664ded251672a5679451ce95a36b48b3b2a8aa52d59613952b6d8b3b09bcecc5514a56d8a2c0d9e276db3cd6ecd)
(br 76
(k 7 12 0x4d58640e2693d644ebd54526e436da5b49ad16f25145aafc5155e5ab3cd3ac9030ea2085aaf2a65757e4dd9ef51866999f45cc92427626275862764e0ee46a4ec32fc50d0755a8a5166ecf57ce42746d73a068a8ea5a8b55f9a606f3ab955d1b455a8a9bcd59e1d58a91)
(br 156
(k 8 13 0x4aabb553945e52a2be6a16645256ba30dcb4505a9773518ab6d74e5b08af2ec57a5499d745d95f35206e5a295d396a68f1e65fc8d395b60a72fd5edb33ce7978a5314b5396562bca530e6b0d0a1668e75282ed1e97a865bb6ca1b3ce757cdc257454ed5e4acad66a4e26aaf34ce5618c326aaaabc9a92a915b44deb237d14aeb3492254a28af62aab5d434e50e561cd4d212a5ac4d3b17f2744aacaa818b0e6a4d5222b2bccd54da2ada43461b942fcb73b9ca93cd4d22dca2b0c86a6e2354d4d68aaf49c3968a207799aa94b29d)
(br 68
(k 7 13 0x2856d3d486b343e95d7a9755759b992ce478e736eaa911455799a2d49a4dd457a89aabaf549c9726e51537679965fabc67ad457b4c9b8daaea1acdcc8ab19e66cdd0d48d6449c8a8a8ea1b6bb5296a29527cc87aa269384adb6bb34e8b996b4b2515ad36893d9d434a85ba86db46c5b9cf2b49ebb69)
(k 8 13 0x30caf294b7aa60aa37dc450b968a8d965394f51265bd36bb2b113115766694a13adb2dee22ec5fabd2a2bca1b0dcb2f0cf2fd2a2debb270af294d35d8aea3d7e16eaf678a2d759b372ba72872ccd274a8f53975a574e509c72adcea1cac32ec3ba4ecb9a8952e82968ad6a546798a51586e51766589d2ad4561cd42fe5e9ba6b0d156a9a8a868af9bd752228ae528b2728a9f8e5596bb37b4881a74b50b7359975b033b396ebb137b396edb11e868da34cea4689aa4ecb24eb74e8c4ae8af20e87cab1ace9ea30c8705f21d3af50cb47a1a9ba8aafcc9249995e89a4e32d2744caf248be2ed5b36c93b2ece49d0d20f454dd1625f0d515379da442b66dafccf9bda4b359))))))))))
(br 103
(br 151
(br 144
(k 7 12 0x20ec326eaf294cd22a2de9d38e0605aaf2961a41c38c54928e3a1a9f03294d3590a3719eeab95e5f44f9675936d1b266adbbe762b2f3266a1966bb29f4773c6453dce53e7681ce481a4e14ee740d9a36ab53157515986a07259d8f341d037aa244e9ce39c8dc0d9a53d5e232a5315754546692252c9676a9)
(br 152
(k 8 14 0x40caf207152069dc4c6661a38caf4ee2643486c544552581c4cd359157579ea7393b166e73093b15edb14656cfd231915e6992a3a89f6688aaad3a1a4755a866c0cf5226af39c923d4b503b5d11b81cd5223dc5bcec8abd4e728ebcc0cc240d1b20713b4a6479a4646c8db8c4d94ef33dc79d5d5e27f1b738beaeb9914a9aa4b790cd9aa4a2456a4d1134a93a36cbb529a466a4b9d819a95a4276fa46c55250b79fc4d199daa412a4c95ab32fca755877aad378a9231ef3529e7ba94b78d8ab3453f8c89bdec7348e26d9)
(br 108
(k 6 9 0x4650710389a748aa322b30315951e077d89aac53e2a839034d477a079112a9ade44e966d189d144fe324d62640d359ec6caea6b37)
(br 104
(k 7 12 0x16f1b1c64dc9c51966718eaa88bb4389d46c51cfe762a5352d49521c9b96c4c56486ce6069d93996b0c6653a44d51ac8a32d512f509d2730d4dc99aba4fd33548db26e4ee3899ee51499a46ab5c49dc341533349d57358384bb6ca29c64ed1d2749450d3b151396dc3453c8e06254b5515472ec71d5636af)
(k 8 14 0x912d2692063361a1666b3927645495296061c7139f889a46e32de6a136950b646a961aa9054c4e7e664a981881c4e6a86a248aa1a918a98da9cac857947359cb0c8684092a9ac0d0d44855cfce54d672294cd14b3b2069dc4d52b50db5792e369ca5a92725cb524889cd522095899378aabc72a8cacad67227646e8aaf26b271364aa76968b3d1e071354a6499aa27b91b107ba9a7675ee76574ab46caecdd5e2ad3755c8db9c46ee254cedde2bc5d93e9c9533b8682b5df3b152e7236ad94e27ca989abe7f19)))))
(br 115
(br 144
(k 7 13 0x2870341d1520e49caf8182cea5791c42996a2d20f7d294d35914fb797ea193b5fd3e4ec8aa4b8d2777f5d88113a4ad65e61237a99b59159574aba1c9d4fa3c6483a4e5794a41ce2bc8c58cce412a52c65039388dde4714659a50d3753d3d18b199daa424b03669197a8f340e4e4cd1b40c92c367689)
(k 8 13 0x4953d2869b9274ee7b1b24b0724a839359ea6f15057c34ac95e9dc0e46938c32bd274d62b01059bc94714f3bb38a538cbf29cfa5653b276a529f273351e53c52ceccda18b797e204ceac9ac55a367d2ba6c93323727518a3a949554a3dde4e54514b271394eb0c273274ed52ef08b939ee99d4d6653d454e446d769ccec57cde1a0cb91cec54c8191d3c4ee467b86594723bfa7c93a6f0122a62ce4ac9ea93d1c28d66ad9fc64b088fa98519665daa499a28a9a6a399357bb6448d3628d22396aa79891996a52d576a910391a663626ad920759264348a3915353e9035a93f40c45207354aaa62a2ed154b44d99a57c8c9b8a991d648da46998685da8e3d3342b5462cd7661052a8dde59859c554581a442adde59a7ed9123205e62953e2557640d3fa3aa63331))
(br 145
(br 108
(k 8 13 0x13f1379894b3369e4fd4fa28b79d8ab28e4eef099932b32fe62a1bdc46c93a04ab779ef191278d8b71377aa8a93a8d025588114f495033f79c547b92753d370f340a6e55cfd662cd2a3cd522a54354c54d14ab77c4c5857168881778a33bcd1a9c1c359253e95729d2759853d3d27988a2aa74f49ce649d671f428b4765cc4584571deae9fa4eb34e87d13a519976713e5dac6514cd799de3d5194967e4f64eb34089fc953d24ea3cc55703)
(br 152
(k 7 12 0x2bc578f4a2a74cd176b50f52d5455d945a39755155a610af6d945819de91096e5e0624a9ac0d2221aa9afa5d4d30344f335915e6696a4e8cd27481ad49224ea3c0d13c095d0ef81cd5224ecf54b42b69e93a8f0330a647b9e638c4dbcd9638cf73cd0d465135797b6a50d44d59466762ccbf29caba4e5f8af6596f4f5664049f53d3c2456651956ef0baa8acba79de53d1e0653481a965aa9)
(br 144
(k 8 17 0x6195f6d276a5123152766357fa7dd4c52aea9ab654d4fba94fb6975146f7286afaebd428dea6195e57535315558995586a2a53e063d5152d45da4e6195e89a1a8aa077d1ea9695e86a268aa0644d6e7522686a94d25f58d31479dd45da8e79bd6335910393855aec40ea655a8dea3d575316761e6732ec55c9d03578af40d9a891969d8d14641ae4e61c1d1557a073913581a2640d130c58dd3d5e5d5159d99aa9)
(br 104
(k 7 12 0x9d1eea322aa9196968a9a8b0343c9ccc8698188aa753240d12f51ee548f75a8f54b53b5d8cb4eca2cb547132b29c881a651912581ce53a273075d903265194e546c329e8c8a3b8e3651d371b7272fa225b73f89865a769d15593aac27ce65d9530d27254dc4ac9459c86b46d533515951673538383993a7d55441d0dee13bb3b0658ca2df6b3071074f29e06af)
(br 128
(k 8 13 0x2cd3f16b0305799b034fe4e5d55736d3fa7e64ae9663de7e2ad150d3408daaed9606911ca2c8cb2bc47aa655c0d223d4a9c0f335919a249354893f33248c0e3221a58e079920691aca2416a72abd03ac9ea1eaaf1eab52486d39481cd522992c22068fa993f49dc641cf740d569bce4969354fd5e254872bca58193f2bc1bcb552cb62614b0308196c4c8da8eafa789515ec537a7d20672a4462db48196a629caa59d8af40d9aa9)
(k 8 12 0x5a92249d4a56456976a3d3d456184fd3cbb2b54766c0c40e8e9c881d75534fe4e8990d2d4a361b2cb38bb27e1a24eb52a4d3778a53bc5499a2ed874f49e0627d39146ad9fcec40a4e5a881575462d4cda3881a74a35688f40cb35d93f27f5dd8971206bb1465a93af3cc9150cdbeaeaa6cfc28f034e8a3cc964459479f93f0e8b35d15a29cf727cad3cd4632d6a810ce2751e56a5522f50de538a72c88994e5f454fa358aba18cb29e061033ce9f512a61a2e29f153474e67eaf))))))
(br 154
(k 6 10 0x96c4c49c54d1d392ee268dabc122af40d3215f1b13f57c4c89c0d533122a1531396c048995e32c89abc1c743a3c0d1240c89abe724b55321)
(br 157
(k 8 14 0x4549b2bc5b93e56a731305794b89548a911653a94c5a86afb49134365b0122a13d5295ed4aa45495f698d94f8185bcfd3789cc446e9e77a0e5c53e46d0721b8d5c576103b7a86612fec6a44a1a669bd455a53ca2cde0241d279cc642b4bb8c99a5794f4fd37898ad4e6069391b7bc8453d138da8a718cd8690d4866e24289226b293244da490aa53924f196d9a15ad4d20219d2d2276990a2446d7d36d51a7a6e50c914864f1924e456629089b44e32a923245513b5925456fad9409150a993a671926f2108acc5219f93f485ef13ac8cd2bc54dee4b459cc4adc867f134dc54d218cc9c8c99a57ccd6ef3)
(k 8 14 0x4b4a3cc4af242cd054cc62b3f29e53cf730c9b988d96689fb8ca757c6c688a7d4c2a56ea3cfdb21456c95f199c854cfca3a7ed90db9fabe620a3ac9133f27ecb27eaf909532d640ab35f0dba9a1b4f12e9c952a58b7ac8976dcfe5b130e625a8123ec2255c62633f4e865a5a56b468a4b4af1319fb663620c4ea4459b0c81aba274f7a9b2c206ea28d164ebd44f4f740a8e5bb64af8c8b7232db0816cbbc205b33f8a85b53b192262762acb13aaf13b0390c9c4c4a3b0caf1022064e27481a3bd6324852d8685ba3c6ca044ea1a98aaa4349da1d1c65c9c6ccfe2a2bcd98dccc66822c9d546671927f137a9531ee9fc4d0d6591b1669fc4db337))))))
(br 115
(br 140
(br 98
(k 8 16 0x48a7323132a69539b95d97bdc4fa5e2653b91ccc4bebaa995341a8f1b041d7553b1a8e9cc9c91a4e1e6b1a73274cea6b327253d314dcb7a2b3b4e5224bd1b66829d0679a8f1b5492e4dcc31bc4e4ba47a9c8d98637d4d5f0d1963ae5e13ecd516665654f28f454ee4614a57a76a983a3627c20d474e5c665aa49cace4f3f18257848d779f97eafa2c98b04306623068aafae8af9c87f32aa2c3457a9e35a768b1454c5ee99a7d9a46c59902eb4b886902eb53c9fcc44ce62a7a8a5113398a7c9fced521449f4056515f332765717e57b8c4ced66da8eab12e609528193caca38af2a5a93e95d08124eea928b40c912751eea8d352246d2766897334af102a92bbd5529271236351eb321)
(br 102
(k 7 13 0x12b1df711de5c6066d33223cabb88a9a3cab9089f4e42ae626d2c27d548389126d27627dd6b79d4aba9e56d4fb8ac2ace342ee6e97e561b15069226422e2a3a3d52a18b6d8d3f26e97d761a256a9baa941123a8559747548df56d909274fcef26ea99572b089246fb21aebd414b3bb888da07716753d90ac32505648bc5654a586860a727d15a993d4a5ae89f4ac4cabe55d1d392b3152955345)
(br 101
(k 7 12 0x23d3150c4893b52aa448b044cd23a9acc3cd474893a2cc6d2762a9289988f2cd17274ecc34a88dd7d4d27a8727a99ced4b2114a4c4c34ee2a4eeca4dd3ba2c34a2a4a484db5e4d628f45869279892759cfca28bb14aa99894f13a54cfd6626295176f513aa5496872b)
(br 97
(k 8 14 0x534750ea4ad39a6a951522af5125a99c640e3640d7511e59c55253d4637109d8192e40cef5d9339388dc0c971b327236bbca9ea1de8f4c44eace2a12680df4a8a034d29498a466c4bf4064f991224e9b25df068a950de479365387a92a636d9034fd6629ebb49e5624ea32edde8124e8196750ca2d3455bd44aa1e562ec579468f2b2ab77849ec679a56c128ad959d748aa8e455334f48192a59a74489e69ca8e8f27e81a984b976952af257185d205152b29dc9495bd457976955589da54a54944ad0e37211765285dd8d515744ed2ba8abaa5b28912bab29f434a622ec2926469489d41f5225da549d8a857976952968b0d)
(br 96
(k 8 12 0x9512b1512b45132b28d91ef754a895a289bd74954862a9282acfa45932f30d98aacb634ad0f271024a8bb2aeba2bb6354d660ab99bcc55a776316399aec50d57479089dd8d479f82ad666724c2ecabae9f54395bd4495453693746c6d9cc8f27e959b7454a8bb25cbc91ea1c9d4f143becee4225f214fca9cac1f716a1c9c4a8db311b695d16ba4c499a8f4545552af24295853a04b68fa48a2499081b6a9a4aebaf5594ea2a456d768aeb)
(k 8 15 0x8a9b49595a6113e59899226ca485ea528b3435218aa448aa8a529217a86d2543891e5bc864e9d08f4593923715bf88191b4ce2a9111b4ce2a399b72a40c7328e79c5539a994f4c67a51d2b4e4a191f2193abc4fd335d6624052b9392733b318a89595399a6251e4e9512354d5e93c568a57c46ecb4d21d4aa914545447a6caf988a3aac5ba6e4ed90832cd4a22c9da8c71276b73e854ceca1bd4af15e7a9c4b74a91b5689314a4a8928de45c850d4e9274c4da2955214b313acf53099c4853a4554554945494da514f5309c44ea36ad5f9274c53b0a598a7658e4f0327658e4eb311b5295a5bcadb2bb))))))
(br 108
(k 8 16 0xbf28aa99cc9d27a812862acaf0f712a735595e133234dafc4ad355792b4d4e691aec369034ad2a9a9033992f91b0e622a62be56bb30c439365ad234d60677952395552bf354aafe4e0fa4a95abf0f798942aacac5f9773718640c968a2bcc32ee76103034fc57ddf3526a40cac9aaa59b1b0bb9d9868da4b07057d15278da462be662fcbb26d3b15653b345fa9ec3818819373130d2754d662042fcba4fa4aab4de7e46d4f2be55cdcb8abe55cf66b15)
(br 144
(k 8 14 0x50d3b3ac619d6a79c630e7b070b55bd568d8cd9b927335c64dd4f4f68f0319a65c544f6767594f3ae0e0ebb3b04bf24acd818eb28ef541d254f62a22a62a4acd868a1d8ceb29f071d62fe4e294b54959b0312f669d70dbc89ebac315d7071d65d9275f9354959b0324a9ea9f15b4a2471a1a819558a8999c70728f03bc90743465c54e2555374bc75986af8e343c1c9282ee058d1e77daac54b19e6a3c0cb25552515591a5f0d15e21dd7071765fc0d13590af38e569782ae8e99b0e0e51e064dc619d7558ace481a2a4dd3d197152669ea9448b15d640e4e315159d8aaa8f1b1474f53b8dad49ea953526e9ec559aa9)
(br 152
(k 8 16 0x17e97cac6598a7bd6c6596ae31765f8ba5a9973d1971510e79a7624a96a4492a5a59869274cc60c0c40ea64be1a598ad6427a99a3d7e669434dca9a6abf25f2b0bf9aa565cd3f629775b12b2ee6a4fd8a4ad4a4ad6ae308b2d5731bca3939552eeae2fcbb97cf45f98a54d3d7593d5794d57d4a4fc9fe8c9fdbd3bd493fbccce3629ab54d4a515e2bca78d945181575ee71a8fa96665696b1448e024ddeea3afca28ab9ab361a4ec32cbf36e243e90236e645389b2369ba45965d982690fa5a9454d52a32c7d136952d4cdcc8cb3347d199bea6a95276b5d491b4bd3bb4e762aa924aa2854e068f207451d659a07370da4a952ab8a8b8a4481bcc30457afdde6dd54ad12a398957b833a54a95acae362d5152e2aca4a0c245a2b3430875488a754b145a8b5548b530afe1a99)
(k 8 13 0x13254ab33d494579862655992c1c50d86759355784f66aae92b274eceb4489399b3d495322bccd19b3d4b5531b27693891a4ed6a049e9129557535ac83d527ccab25912a894c89babd53151869d85666e8f53cbb2b227532c38184cafe4e294b512252b15352c2aed144e5865fa64890af4ed8a4ed96a910e5567652cc52fd32448c52bc62ced53230c5b694a53cc52fd322bd5244cb61a2cc489334beb2a29ea2b29ec8d3357a4ebf1554f54f1a6b213a49245324d672c3054a764699a4ecb2b297a661533f93b162b01)))))
(br 121
(br 95
(k 8 16 0x15f3312e5dc4c818af9194599c34a3aae51e469589ca62a5aa3475da06ab26229ea72bf5757c6c1513ea364bc4cc30bb25e2693ab8aca029ecc4c38192b21a9593731236c1484ae9523061a72d942cea7aaa77869ca90d5cb38ea909824553d98c0d5e29f0d21ac1186d14865a13a55c848aa268ca4a990af55925466de71a8b597acbc4865a12136abecb15f55e429314568a432d898e51252d6272128aa7cad5e24ccb1ca95abc4cab32d98bdc4ad2f5792f4ce2a4365a23624e1aaf4cc54ad6021870d46c3ea1a59c4da24549695f132ae57a071b2376922a89d6440d5e4552565a5aa9988cb4b454a2aaf2b2c33ac2a713acbd6433f2b286a425d4e5514b5919192d545658932670324692b2e62554b293f486ae931ee5da7ecb89859264adad32105ac0c5abbeba40d2a2d47d23c5a93f6712b4390c649fc4deb37)
(br 119
(br 140
(k 7 13 0x2ac93927a2a629da9cdb1136ca760fa8124ea9aadeab30977aadc2c95d2a4993ea6228a7d4c63628a7d4c5565161aaf266498919d8939f55e2dc4d92a4e51e55a6f47205b218448a2ca3902578fe5b9f582bb21a2ee6257b4c16b3b4793b13ba2c4cfa5953b34cb743b445b96b2df62204ce38d0d2ae7ad1c5ae76812dcfa15f274bca2ccc93ceeb2c3)
(k 8 15 0x204ab182b32bc928cd304d32ce6e55c84177456c854b664a365553167a254ac94d44952b50fb2555642495552af4598945242891775927ad92a5022ecc34c45d96ed94789eb049cb0c255552d6422be4a97a62bb31557132f62de9e9185d48c9fde5c62a46c93293ad8a9266661a25d9a6d9928b7b0457da4891269196ed99e89d8b525626892a6431b16321cb36c881974264a95bd3e622622cd648924e4bd27609a64cd275d9234cd6ed92066caa50207d22d765bb645488b5d98a6193f31478a93642ed129c953212b24c95249d2f4fcc5571527611254c542d51254c94abd559a2dd5961853a4299abc62cec3353357a7699066a8b234cd5e9da2582454cd31499566630d))
(br 91
(k 8 15 0x1a2514c59fcc43467f2514532cc59f945a9cb457d9668c848aa33232be56d5e344db39553a7c6c7599a1a6a597c7fa789b334598c51f8ff134867e26d3e29f4d27441a1d2157cac8da33332569f8ac9b254a048fb08db4ad3a53cdb344b2a8f3fa28e327f0125a57bdd47a98aea575f256a9d3caf1b33f8d8e39095d16f53d67530fea793e3155f2b16723d5e7ac863214fa9acd21166658a9a7cfe2b2709f4d9d67a8a98094f575212ae6ccfe362cd21242a9953486be7f2a74f16690a3c93953486ae9f2be4e53162cfe26284cb26cb2a8f1312559557499969db361b37)
(br 87
(k 8 14 0x1594952d46d3329e53a6691b6ce51316294d21d8246d4d21d9b2b09296b474ad334ed972112b16b1310d5bce6466ba51552e33ad821dd132428f21a46e42e334d9a1212d942559dc81a34a1ccc90c957629c2d52a72a074711986d658630ce52732b4fd8b2f27aa191b456628c94736c61c651b959ca12aaeb0cbb145a7c8d1b81819747549b71346c549b7159f8a99566597661c6459e4a9e854a3c9d152aba194f15156b48ab6088b4955f5d88f6689561c4e4327)
(k 8 15 0x314d11269da6427e76891269daa49b9454da63254b49f93e6298227cc53055621ca9a9e9fabe7f23d9653d5f5d95f10e4bcfc9c92554ab27f23c9f59c4c36d4655896aa460a6566225771b02d4e5ac9529b9d8831975f89a372112ba2a628997d5448b2d513b2893abea79fc93a2699a3d963ad4528b31ab92b54db31904db4cbb9d8b311eb0d0d4f49942047aa67f2765c545093765a5a4bceb9d94f27c8da328aa444fa9e97a6e620d9a7b2cc11866d9a21567f53c9f95c646298261c6c7a94781c84182ab90c564ea7)))))
(br 97
(br 145
(k 8 14 0x15b514553351c9cc8475a26d1206d927234ceb4c85db8d133ae9a27f194351b14d6dc4ceb2565653953c0d5e46d133acab96f4cece53c0d7f2f20640d5640e7611e7a95e751eab288f57a1d4d2973b08aabd03a394eab8c8989152d6330d147819a2988ad246328f11926303a394eab4c8a2c64e32428caae72ef17e77903206bf29c9ca32ef5595d344e51dfa708aabddeab4c8994e4d9a68af3be772708753443a9b4f4ed4581a4e514514db4796f4f4bc81a1a90abd7649c4bd7680c0c40d76206bb8caac81ceeb240d711df3b28adba034d26a929452490380a428caae7234ca30ea9d272938b581c048692b1912b81a4ec14c95314e5fc0c5fcadb307)
(k 7 14 0x4548398c83871c9ebf592e249ebf391de83a4e9922a8da32466722432d55d031c6a2a1b5946481ce6be23283b8c81c342de2683a744b57e57c6d3244d074345cd65579eb192428cce69b2f1694663613b1340d1b578bb274c1265591771917651ce44cab2346721c54d8ca5c8da7eb729e0e4351927307778b729cef2be4f3b))
(br 157
(k 8 15 0x9ba87154842754db3931306ae304379a2bb9bc4ceb2aa669225a5192a5771b139868c1a29d615b131534f8d891bac5a4a92b3575d8bb69c4cae9ca435215d95b1b9badc9291234672ac95990901264a7a4a9b8afd4aa45294532ca1aed5f698d8698ee7a95e9194f5b32d432024c847aeed226ca732d53378abdcac9524598a6588aa36eb1765b93f13688914e4d132c7589f52aee32264a94648189faba7f133ad8307113909824c89895ebb2b49e9124cc4d07b48912ec8da7e57a671341d522ae9f965c6aab1341eb2486720bb8da576f5942ec7dc58c12ed3747a1a59d444e6a25dd6c97ace34cd1539395bccc2966259cf632ef165838a98a89ec1d03455829089ea7cef1a26598aa7236b7316a1abe3327)
(br 154
(br 85
(k 7 13 0x11345489a36c115e5fa0e8aa36d1226929ea274a19ec84389791c6426891598a03591de5fa3683a1a8aa0234c93b44bf9883ede45acc58299071898af285559389392a3ec4d3e545699590619681c4c81c9d82206f5142aac9c7795e5fc4e422fe028923644d766099a1769898313455219391346c8db2c9bc0d2d5f9ee4fceb49e0ea90ef2fe2686a2a17f1380893c4e4339)
(k 8 14 0x1033d451d5568de42ee4240d076091b41da2304d144da4809ca4550d1f8e5406ee4b56e23c81b8c89cdd45434b23450144d648a9034b64e9f91332c9340e6e83aa49fa0e93ce48da268a8af40d2d1135fcfc8abdd0725e7ba0ecc8cb40d2dbc945529cdc447a3619649f02668fd8246d0d689150cb4ec84c122a8db444b5033d4aa46e4a9f98c44d824ada2344c689b492111e9ba8a2bd3f25b2771c4d15436b226f6f555074544ec8444d961a260c6d214555e44e5a2fe066322a608af4b503bc907456b251549219cd7c2bdc62bd3a49e0e4b52525636545398693d8a93934c7193abf8091b435150af8aa1ad134c4793d38e3686afe6224c44a624351bbc8b9c4d0d46e6eaf0a3cdd5f0322693cb58299))
(br 151
(br 166
(k 6 11 0x28aaf4f52d34501226406073118280a42890bf7a84fad4a55ccf55955f1904a94b1346d21578d130531486061a260c4e5aa9103b694aa299b39)
(br 85
(k 7 16 0x2329b1cd315949bd5ca14b4f527e4b5d67ac1cab9427abbcaba06969d640e627aafc2fca7819ea50a5b271278ca1a2fc90d0c66aa22ee4692a433781931304a916b194ac8cce41e97e66c044e6ae9fa4e9996a1f59a60a7c3068a17d518a92a2a64abb2462626f2328eab92e9bc4dd6335ee55d272fc2a577374ae36af)
(k 8 16 0x11313b1515f1b21a495ee98a26b29ea226e32e6b2c6d0d57c6444d1b57a069688dabc83c0d2d28aa468ce466a2633513b29423dd1323365578bf7a886d65392a65a13738eb254a72af1219ba1abf818e343519206a9242868f540cd240ed240cf544a3240d522d2064b55789903668f724f03227571529ccb55e7a91466a265095e7aa5a436ae2be065d1529c8f58cd94868f58ca023d662a51f9452273720ee325b0d1eb1908f46d0d909216890d80a2457aae81a5aa925b3928d7caf8af92857a730d15e3ea762a7a92a13a492a5391d63d5152555ebf316023dd133ac8692a9296aaf3d6323dca11ee24aef3dd2650d5c5f91b3dee627c91ababcf514e153014f57f03988bf41c899275710d455ee75886a6f731235789a36af21a8d8e59b97e83c0c8dcb58299)))
(k 8 14 0x40cf5207790bf2edea65c649fa0e4548a9655e65a5a41e07591155790796a06a926e83a4f39066abdde2ecaf7ba0e41c7ba0e6354913335459cdc489a7e44e4e7ba0e7787b9de28e4ef51ee2ee4eaf8c8839a265bd51310390a3327448939de7babc4dd5e83c0c839ee57cb55244ceb33483a33279caac24f1313b1546d5e345ea435659690781898a02af4b5033d45f98a6690739a363d5c62fcef41e1a5d115689033d6323160365dc93f1eaef3dc5399a5f98a2bd034b5832741d563d445525579eaef236f741ee299091ae88f27cb75d97e6584fafe0649c66bdd5e4047a98c7aaac65a067ac64aade51218268a023d6326f20e8ca7c57a5ab74c90728a4854a72abc5fa0f0320f2d54852c4c9bbaccd516734d))))))))))
(br 154
(br 156
(br 115
(br 108
(k 6 8 0x1592e34f0a79da8656c66d46570d12b4be1a91c0ca79438692b17f4321b71256a7e068a4352bb0c5c8f8af2ae5715)
(k 8 17 0xa33ac5a94675a8aa522e559eeacc9c528b54cd5f5345154a93c5d96bb12d4894e53e568a89d8f91f4548f8ec86a06729b6b394597dcc8fd66be23d0d159a2879b0a762e47d2d29d5721a5153a71cae9a2cea5a5f7322b5928d56c314e2570d45495c7ebe435458b8c35169a30c8fa2f2755afc2d55dac96b45d5d9d88bb0cafa784f244a7d5e4e2bc57924579e493aa68acf28683a4a19e5fc051541c6599e929de83d84a1a0e92d4d1e41d03718cd13383a3ea1bac8fc9ca1ced5633c8f8e3ac8e3a7b0c57cab80a3f270cb34a0655ced3b2128675ab6558a353907ab8a7d45331ca75a5c4cef6b0a5a9d9588b9552221b570fb2b1d69120686a2e9d20e8ba1aaf5f896d5c9115a4cd25ab9229d1334fabd9e13383a7c8f94599c5c95c359ab9))
(br 109
(br 144
(k 7 12 0x12519f1320e4eccb898ad1d43a95b593343aa4489a0ea5b08f72af07a9a3c9d869c08af2d4adac99ae30bb2fccb349133aca1abeb241d9a1d4b548aac93ab2398bf49d5957893ab2af20eacb0c921c8509965fabc9b2e2afa2e9db0cd2604612d5222862c8c3389a41651ea18c54a9d)
(k 8 14 0x1cc8ba3cb987158cb39d8b3abc3493a2eab13a15e9d4c90738cab43457a74922755213ac32bc44d17579274d89d6192493a26892a83898744c34ab66e041c6a99a63dc4d3a15a4696a79224cdb08f719f6f54489d6e1b5911744d2650d131dc89a4e7613ac326c55255422a49d28d962549d57d143b9c655847d853a868cb29e4dc4ca38cb9da9eaf3ac83b0c4d94f579d645c3b1bd866922644ef22a64ec4e9a55c082ecee51917456c230ea68f1961a8bb4ac3422e262ee76ab27641d17266269d489671678799e7bc544ec61d361e83cac5350f57a06abacb2f14f57a962bebf17a2857b2c579d6bb29e5fc8d54e1e9795383b0c47a1aa18c334ca1a267595ebb22f3429eaf6797e43c4ec1d86990af8b87b89b44a1a9f5dac93329c8693b1715e4e88babd9629d9e2cce34349d5d9149191353d458bde54b01))
(br 103
(br 151
(k 7 11 0x24ea7abc4e8e386d64455074354f47d5f4515e9191f53e0628c55abdc70148420ebb25cd38f89d13b1f2d654576a5d3e062965a47c4fa2e6894f0721a839144fa063529f1557ae4698d3bcaaa53dde3bd795563e4ccd340e1ad9)
(k 8 17 0x57cecc349c44f06aba2a7d083d5d3a13b07b0d6413aaf8f87babe87451035584cb4c4894b0f40d3ad91034795b718939f4b5abb591ee9155c0438d962ac9d19ae35796181c84286b32869f8785d9dc2453eaf839438a89dd6cacc7d2581ae4839033bd07b08a5133ac8fad124a77b6469a4a77a0f6f4e96310312aaf365a62bd2136523131a634d3f6190757936225224eced27334b9aaa34e4a83dbc5798626cc32beb2113013e8cb2ab3b484a1b6523615589b196af30c1573b50d5e6191350e027d15e61a26a1d64cd2961a13656d0ca7d2c4d98657b44a1943b494fa5b668a2b5250ad559144dacc9d8a5a474353db2514ab8fbbc9189d9da3e9693350d3b57c1d0f2c2a7a765654f5163e47e862aca7a2d3b8391f302b8d9561928bb6654552c0d7317))
(k 8 14 0x23c83ac693a74e312b81945839c6870e34ea426c9075c8e33adc44e8d9719071c70143d34939de38c4eb44b983cec404d9719013653a494e5455729911540c7749dde47d275f903538af19a49264acc0499c84b983aac339365797e2ac9d2675953cb4d160e2fca7879336588fa9e53f32b929f4511e59a2623ca15e60e92d8606122b0a748aa3eab28ab091e2bd56d108b4ed2b2ed2650a2a226932868e2ee3eb977886b445392b4bae5d615e5d9a683b44d91d63bcebb0a8a8f1a6838d3808ef6cc349d9b252e8e9992b8392b879de51d1575ae451c821b277579325554b99a1e14ad9485ee53d45242cb838d977a756f17))))
(br 128
(br 172
(br 76
(k 8 12 0x38c559c799107819c69d1230d0c38fa76498bf23ec381887b0481afdc647da70b0d330c81e6441e069d4364626299a5d03899815962adb13a55a8a5142dd1a4de7aaf186e51ea57a75b60b726caf9bd14a2aac57a75a67bc5c5790391a5e8f8b5268af7a8af40d1f4c4f52068f93713cb747d5e395ea19cc875206e52d45195ef53c8c33dcb51c647e6eaf3d457a4e2bc323e857925eb9922b45c09032bd1f23d372075351522cf)
(br 68
(k 8 13 0x34c5f85bb04bf718eb6988138c8f2ad4565c2c52a421571f32d03938a5d145dcdc8f0fa4d9ea9395eab15f0d8b84dced27146f505f1e5c686abe4614f031c6af97b3c45ca79b9c650c6b558af33ccb234ad4795554c3e94e2be2f3738c998cb7a9d6abcc832c93aaa87130a547a2640e4623d4390cec91a2aebb08287375794b1715f8bace4de871315715a285794b174561adb1c62bcf52be38d5799276939d7616088123cab65853bd471abcaaa3f27679272bc93d8457c357ee7)
(br 52
(k 8 14 0x3953a34c91869d4b095322dc62461a8720eab05593b6f27abcd85458197f21a77395a60bb89b4cbf9ca93bdd6f1716e49d4e30cbf818c17190311793a069d13abb6591f23eeb4c49dc4da70b1ea394ea436e240ebe41e7655a5e4cc1e55e609ecd318645a6691899554dd0d2ac609221adfc579a63daae5389ba3d0d489dca29562ee6ee513a9b9573d8b871dfce554c1c6c334cea4eccb569240ee752972a62d55bfaa7610f7458e51de2e618699dcfa9d9099528b7f1dd532c2a99573d8ab6c7295e60845c9d53658af5f93b21c30e76a6abe3950f214bd2713db0a1b17ab825516bf06a52b2c54d615151e4088f2b49b4e95615e952961ac348881b04972bd4e20e8fa74af2ec4eb043acc34eb2e2ae7)
(br 60
(br 122
(k 7 13 0x13a207572064cd2e8f206c29bc5d1347c45d0713ad132cbf6d8972bd9e55ca592ea773c846199e6090b2bedb33e0630c5fa7445d136dabcc1b796138cc1216bf2aecf4be648986197e7ba5cc12bcab8f69d8b8cf8fd149b9c6a98af304fa28c5fa5d5b5d)
(br 178
(k 6 10 0x2268192744ca52be4697b3c23ce34bd9e11f615162ec30b0b0ccb8b85ab0c5ac9caf678c12c247e8a71b0e76e7145294af44e2e6795d21a47c5d132a686c5676db)
(k 8 15 0xb59da6c47ce75855338d3ac31b6eb08f1aabc568d33ac0a53a451a6e50cd147397e6999e6186dafc47936c33a8bf30dca5aa44678bf148cf36c7e618cb4095aa513a718d31489d38d9f1f8452d4d638eba23c9d38d867d27620ec38b88ba4ca591739b2c8bd5c30ceaafa2f0320e1ca9b2943babe2f3b6d86d89ea599625cef3b1870347c718539cc979b90325e1aaf6789d99f232762bd9f2116161c5c4bc7dcf9d05aa45ce2d6162bdb61271ed16a31169706a3aabc48ad59e36c7720443a744b90f818e5938e51d455409572447d4ed844e95e97a2659e4e8fd149d8b567d4c4b95ee3618db0e424d367595e4f1d636d5f570af2a9eda23ac40ce7479d6911268fa5c2786a729229d0e7b093a86ad41d5b673abd7e4d)))
(br 134
(k 7 11 0x60d5734d15115388fa4aad438d2a3d1863e9b41ad5e1047d6194a310951e8da1c47d2556a2bceb30ca518e646588f29c531069e30c4aad48b29dc614eaf3b9248b84794ec334e9e32cd330cee53485a1c85c5d7e91)
(k 8 15 0x7b29c9110baa9072f9553a873ccd0b5b93d2175587e6436c531de9e9e9ea30cbb33e0e490923d64248a049d90e8b883c84a7a77171a7132770f455b649d6366487ac697a4557063157388714a4393c87a769155c9db4e169d1822bcc115f071d70b91856d5f6f2ed5d1ce97dcc75d2c39ccf57d564242cdb8990b15ecf2aee793b8c6990f6d843f2ae721f0b438cb36f060b54e91561996e736e7629eae9879913e4b9242455745646aaa968f12ee309241d2233b2352d5590a059f5317e69a2e47caf1c61b6168b97d634bd9e1224922f9927445f324eafc9395ecf739212448b94e4929e8b94f9907da78d38b9a29d6dcdc4dd6e2b69bc5c4894f1f49cadc55ce30cd31c647afccb858ada6f17117afa1e9bc4c4ec55b745))))))
(br 76
(br 188
(k 7 13 0x818ed7328c83869514914c57e5b92d4bd318789be04916a5319184f29c752561adb12d5b9c66d84b5d68f2ac81926e35f9a20e4869564f29c5aa45865155338cab69c2c5792e3c849e5e30e46af34cfa2172747c7a957534dc8fa3d2242d1f1472715e7a8af4acbe8a48cf525e91abc9ba4697c7e62cf0fa49c9d26e4e9f7022deab275ea1569b93ae50af47d569b93a869d52242d0f19e34ccf57cde8b17)
(k 8 17 0x11f134ad11495137aeacaf526e911c79d0f567cf49baa671d546199e2ad378b875cdd5338eabb52568a98615548c8d9f7d155536168ba744dd0f1872328b156d8575eab196b93a9f236796f58c48dd4488c12b5eb5d2ae32773aed161618693aac9d19f372be9bd162f9907ab3e6e3d5c636ccfbe93dda93a42c85afca2b3d5236d0b28ac322e91a16d329e9eb3f33a913a8ba1642d7e6789fac6536deab256e321629696a1ef5b79c69d437123ace327461a2e15e38da651c4d4f679f48b9131ca4ab0e1630d9f4515242d822fc2cb053af5ccdc4609225cf325192f21b4f5ac53d6b5f9a609db9cbca361e642bc9d28e5e6996b53d7fa96d8db2fc48b0cd308fbad7e49d8669e642a4b52757e69ea61625e91c0c51bd497a46af15697a471f0f21e9225a8952d553a915e6047a5a8b54896b53cb554e259f31))
(br 84
(br 188
(k 7 11 0x55b2c1ce64998ab65a44a59965fa9c2fdc6658e3b88e30fe9a38ce72fcd1438cb2fd570b20e2bc91879131a28f227450f69db884ec8448c4d0f0febe2630fa692148d56db1222be9e6a59517e83936912964e4bd1f14e73a5f27a288b2468fd3c48ad44da9e62cf0f61ecd22dd4a32d2258442d1aab0b76d8f69d7a93f5bc9d4346d99f37a7887a96db32ccfa28cb196e728a52b3e4f17)
(br 204
(k 7 12 0xc12fc47d0d5f9962fcc75f14e458a72d48b5fa1cae96a99aac65913b890e4ccb555c2c8790fc095d29e6244c8f51499a76e21770f4543faf956db286a78cb93a8a32cbb44d4f167456d852b2e1636cf75b858d574ebd4a7a26a51cf45b88f728a276165bb2ca1a6ea7a262368adbc0c5c574b545e2645c9122ea522e488953e94b819392d45c89dc48be068a0fb5d22a8fd3c47d22b515e4da9e62cf)
(br 212
(k 8 13 0x87a7aba8b29d332d4486be3d69a38d0d275459d956cb11e23c9d2ad0d515965bc5c7184eb9ce35f8ab435751569dd8c792473f22e99a75970b2ce28b172cf334796629e624ec71a3c47966b8b0298d148ba74ab658f54ec3d46b9509d7aa269ddfc7aa34a36888b23c7d0fa47e7444d5e45dea9dd9cb3116a7cc576db22626e4e22a93a6c9dabcfa44c39e4f6124f81a283e91eb38a759c9c5ac4c49d134791f9b8af39495a2e0444e6f214889da8b8311748676a2d5c514ba915299d5742449a437034f302cea9c91ad662cf)
(k 8 12 0x12b29caba574f24e8aa3f5d15d4594e5aafca796a53d5d2d67623f4f5769a55b2c146e324ee7a7aba29eaea2cb529d7e38da213689dc489d346894e5acecab65c2c7193a17f4f29cd19b8d11c6b0a3c9db8896a2c659f4a73447ab235da683e9315d91365d3c65d74a720e87b467634556db1272bcbf739612ac2be769d29e9da27376d846d8481127b0a749daad0d65c5c4d95e1ed1510f2724e255159da6c559c6af3e8cb40c4dcec8b96b132bd222d4ab9234f5295529cbaad449d1fc0d3e62cf))))
(br 68
(k 8 14 0x2be9e75dd439dea25475488f54086dbd48fa46fb5d0a59d8a5246274d1a28b9ce44d9e5acd139c5bc5c68c2c3f92acf398a7b9c699a30b29e68b3c345b61cd9f37a986db048bafc8ba16d10f76db3c22fb5b2a9a48d139edbc568faa796a68d4d1e45c8f9765f996e723e2d47d89a4e1047d9db3caea7aa6aab0b5594d554a7a76db276e726ea7aaacf719530ebabd94608b545c8234d54abd34a586e0467ad65a9a28b90b36ce71a25aa2e6bb386b2ba5aa4595aa89da2657e0425caf3a9a442ccf1be9e53a2e226cf5aa44a54786de646d8aa5a8db210eb6db045aa44fa45c691827d2961b61)
(k 8 14 0xafa1d4d12eb8853a0c973a8f54388fb4ccb398d111671afc43b0c5ab2d1e38cd332e1b0b0af71a6e25d3a52e1a1cd0d27452946e24dc91a2687a74a5c3481a2687a1a3f2ba51af92f48c9b93b2da682fd16539a33716e57cbc7a94a48c1c98c3ceadb10eaf8bf2bea6b0c93b2c295313d6be294ea30d0f992787323c9996abf11e4eb2ca6b0d22534988c132d1e9ba1a751c6659865fa1d4ee722639e3e39e4e2068b186a325c61a62b534ea614ea314eaf2d4d3718af47ce79b8c32d4970989d5163e98640d6a911ec9198698a4ea747927515312961acf286394c134e961ca60d2d0f0f56092e57dbc93891728e74b88d57d851e1a67399eaf9b8af49ca5868a2b2ce72dc24f61b9b0d3b17)))))
(br 144
(br 84
(br 72
(k 7 12 0x1ee4f94ecb156bf0f55583fa7e8fc6c8fa6685a2e8aa3c99aad962ac45d331988ba54b545a3d7ee70ab4588f9f9078d87323c839ee57c6d9623d760e65597d7d1568b5fb6c4a883a3cb3b08575d4db2be622944aa3c4aaac89cdc2fc9b98a7689c6f5223d1b05dbead43fa0696a9496a56f2103612acb1aab534deb2cf)
(k 8 13 0x156cb45c2dc93abd9629c93a5eaf2dd9a4c5822ad7edb14acf0b5aba2ae716e7b8eb3dccba38cbaa8b78b8a72dcf719a898eb44e367193a55d1c1f48d275ea49a5b556d85f99666d554727aa38cb33569aad5ca3c545f8e346d9aa773a0c8389bade2e858af29531678295d665c2c49a069695edb33cf6262af262a513b6d9cef524e52a6245deb891b693a6240d0b9dda483a1759ab86a73a7d33b311b6698aaec2b21fa76bea6a7644c98a871555821cfa5a94a8f17ee31d632c7b4562652a748f97e7baae1647d3d41c53e0e4ce075727a9ba628fc54479c69ba9dce19639d1f6108ab9cb7b0a7455d1573aad378b81368b4fd02cd13b3130645eae96a959e9f))
(br 92
(k 8 14 0x41d5f5353b20eab096ab4a330c27d56eb49d4e5c469d3487186ab8390721c93ced6e13f1f4b5035fc2c294971ec96aaa40c8b2952e5fab5a641d1315a53e8f0308d9757b20f4f4bbac91959a7bbd86226998e68a93bb0a368312696a76ad15eef12657bad6f170bf50e3e49e069da5a4ecac9a65d84fa2d334ec0d2d206af91852a2d1b4b42ad4b48e06cd1554de3e9d94752d2381a5ad313341dea9da3e2965a4b6069d14348d2d81abe2e13a41d771f29e53efe53d43b1943a3c0c4ebd452cb44cd1729e06af97b3c2cd06728bf22ecf4f9332174f19b170ab57d176189d2bd9e668e73228ce50fe9f5388baeca8a369693a57b3c8191719d7657afca390641d0345d274fb36ae274bf2368ba0ec309a4689f1ab3522e7)
(br 172
(br 68
(k 7 12 0x2ace31024790b558af335c628c859b6ab19e8138ec69f1561b68f1d689aaec69126e2c28123cab858b0a04e32adce204ab23c3d55650d0247d8d9e286ab0af3a9ea8f38db6bb0ab4ee164eccd58d9e1ac8f1c7436dab483a5e286ab23d378b907277136d9077392744d2550e16e526e44c3d50256c1d9e3d5071967ac4db658471c1dce32c9347c8f9cf2711f71b348fbae1755)
(br 60
(k 7 13 0x2744e8e740d8489d4c89b8c33d3a33d15b08cfa98db33e6e4edc624a9d13a40d8489d4d3738ec611f6127467b8ee29f1078589d23db61dcbf27496d853717f53b18cf42c5296ae708195e752d6c28f115b0a76e29112d8589db6c9dc2efe11f612743ab8ee2ad1612de2e2273338db636c49ec29bc5c6995f076784091e71c9c7324d1f12e619d72d85d549b8db898e783896d855338e16e5)
(br 52
(k 8 11 0x10740d150ee729152ac9db7915b089d1ee99a2b614dd6f172fe3dcbf3b9ca32c7b97eab0e22dc81afe629db792d1766692696d56c247d7f13ac18f755d54e5a98bf1164bc1dc70b22644eaa989951ef7f1dec223d3ba99033de6e4ccf745556206751712ad167d7190724f1340c93adea9cccf720e81b8cb8a2f0b4553adb1ee8f9611caab54c57b8ca9c7e0e38e064ed4319b0747c4894f318593120e98d862ae7)
(k 8 14 0x29c9115a7a838c1d0baa9134c43aaa271cee643d6c629d25bf9ca48ce736d0baa9247a8eb3d51341f3a39e4a42eaa811b6858e58387a8fb9d4c73215591b3c569a283c2c98aaadbc1955494294e583a2681de531488cec9531aba2a9d2ea4c525419b633cdb15ee78390b0f6db89883a4edb15ee781b8c2ab076795f1d4cf0bbadc5c71c4c53ab671c0db640dcf371b613b7959ec62770b14f2d525679039db9c9db6efe41d0b7288760c898c383b3eab53))))
(br 68
(br 180
(k 8 14 0x1d7611a6779d7372771b1ea6697e65b321965fbad3b3354e20e8bbd481ced27ab8cb8ab9c75a26c093b1a713106eb3492713f133acfa2fd4a54c4fb8d9b0b2aa2069dc4caabacfa23d4a206eb2072719645e071313e56b1615a5da3d1b2ace3a1cecd20f68a9a713206eb2f2aac9cc58ef3dce3a1cef0226ec099681c4c8ba0689cec55c9d4222f551479baa671b34cb0461c8230e492beb3245cf62b78b22f43556aebb7ab6c9384d4b67634c5789f4dced27c088f91f3b49c81a4f814b54a42d17117b1a7781668e70af55c5deacf)
(br 188
(k 8 14 0xcd719d4478cd71a1c8f8cb47cf72fe2632e4eab0cb3ad27559614dd1b5bc5c47a6e3d5c646ca140cf52362a33752e06508d17ae54ea1d67ac6c89a068faf8a7cf5131d7611d71b206ad9039ecde2e1a648c4c81c9c248751f52268996f555b6caf956b18cd1f4f5aa9ca0faeb49cf516a8bb347a99a39cc83ebac55996f522e40d5fa39064fb354e2a67319a334bf32dd71b19a49d7e65a3c93aad22e73022d49bc5d22528912be9e15f812068f88faad3754f029111ea5938a1adebeaaca1d4ce37a88babc8ba9e93b9ca5c0ca9bd59acf)
(k 8 13 0x16146c277671a6a1616266763e52d7d928a13accb9ec2c45ee69192545e6e2972517352ea2f52bab0e74fa584669349ea4b812ba9ebd47a93e569cbaf14f496bab0e751e1ead1276cd276d332c89a6e9ef046990644d3e569cbaf2779d50b6c5f9252c2ce9f5672aea147c48a2a53eaf7f5d8c12fccd2ac51a073b5368e4550345d4f47ec672b9c9bb3a7a8af4b4e73d459226669ea6bb389b244a52a29ebd47ab351e4b63ecf)))
(br 180
(br 60
(k 7 14 0x16e75bcac24e8b513e9dd49a45b88f2768eaa8a14fcc423c9d4189d4f9f427506a5106569cab88a388f4f95a728febea68af14b2d3d4ea49e76db13e2751b4dc23ec28da6e27d3b953489d13a8327cfa25a9d529472fccb13ac37ac5c304bf3a947418c113acb4f8c372b9c72a5a9894a07f4ec5deacf)
(k 8 14 0x13d45440d564edbca3a2b6146c27ed32aaeb27b3bb08aabae6e4ee36b70ea4f9ca2ed0740cb545c81a2e5a8e73251c9da2e8396381cf4f7ab86097e66a0c9f538c332e2ae70cb8991722e8f9b91341c2d6c229e6f175597b2d4cb8d91316a65c5d3a585534dc4ee2681aeeb649d7128e27ce5b7b0640d0744ee27512781a26ab4edc641c83d84e311347af224d42aacdc2d4e255ca73a8af50aac899867595e2ed4b1b186898cb8da0e9d9e8af344c132ca1c5d077b832e622ed63a1aac730fa3aa3c61a762adb2ea6da0e5ecb53dcea46ce323cab16a6998266d8d0636c838da4b5b6751a666a0eaa2048f1966997eab1164bb8c8994a9d4f96f54c96907b0aa68f2771b20e5faac5aa4a44ceb8b9869d5d869c4cc34edcb0b))
(k 8 13 0x57cafa1c83a061cce327451b895d32c51e3689bd52d266a3c0ebe2fcd128489abc38d7f034b4eadb0ad989d63985fa4ed49a47d13e50cc5c60d2989227521d1f0b17e666c6728c12fd4e30d2217e65a7ce54394f1f4a533223d4f310754793a91b88a712eaea969141c30d3351d2303afb9c4b8977a9222bc7d65499a8e6d9cef519691b08b1b0ceb8d8eb9b81c8f6c332c2b586659a44193e7d1963947561a4451d8665a953b17206cea5a2bc81c4c4ec9d2232d0347d2d52873a076f2074312381e766212e8f38c279223da75eacf))))))
(br 152
(br 103
(br 84
(k 8 12 0x10f2714ecd16a928b54973a6ca946da0655ca771abc4a8e7978e3276e2aa873a552f1787b0ba4aa9c7a9b22640e5e73881cbce787d1c4388b2d54a578e721f234db941cc874562660c81a3e6cd5d4a44d1f5784f21f5705db8c5536bb0811e4994d9151e4816692744d6a1dc81c7d2727681c4c9b24e91a3e92a2aaf3e82c9f492a048fe74d9528a513292c4d3a9f10b4554e32d6a9291f1b2acc569e32c952cc48d0f8da9e7a2cc73a46cb3b844c771b0e747cba3d9967310345a4a8f11692aad7e2267d2265d454e52553691)
(br 76
(k 8 14 0x40c951669127e8f97324f69b193747efe9f0f749e969bab451566688b924a93a753e4ac3c7a89d6c9a234d2544d274f92b5511343e767a8ac92750f029dc4d5e14f3f53c2d6274721f2781b6c33a34ee70b12b1317f1b6c9515e5a91464ea4a3a96a4d045226251d53a5a9479d13e4ab660613e489b3131231b3dc53c0d5e40c81d64668915a6067d12e58e06bf8f92726e71c3c2bc9d81c7deb2f0a7818b1c0c8d93ab89d481ad52246d0d2e4e31b6a5a0693a761e42c93a1a29d1f85a27632077f172719274ec3d3e206d934c9d5684ea3e6cc2c4ec3c57c6eab23)
(br 92
(k 7 12 0x13b29e9f927818bf26f598f90f9ddd49393f9da0627e3e8321a7793eb995fceaae2ee3e1255d93a15dd49294e5719d9294e838190357cbc8989f879de38eae8f90f9d90f2b68f9075749c2b906a78189f40d5f230a7669224b89129f575d95ee7)
(br 172
(k 7 13 0xabb0caf1ca47d13cc92481a1e8690d618cb40e2640d5f5110f4e90f44e6e42ea69104f55c72a9e3ba7a5692732106bac2ed2275370ee56d4d224d097b8d378795381bd46d9378791f2c2a9c8e061ec9189893a7d0f868bf54d611c69bc3d0d15f1347f3a48d1f7a9e48fa2ab1ae287aaa21ac329e5e4dc85a06ab2969392781a7487c364622b534dc4ac35ced9)
(k 8 15 0x8f4349d15e1d50f81dbc4793a87a8e488d126d3e7d19648d5f43196207235792343dce2fe3f9d04ec3d039187d2fe3ef52067383ea86838591f7ada4818a720d0f44cef3de465d441116838594f7384dc2c3bf06abc8c278f6ab9831ed573898355d4a1bd2213c7b55c712453b2522643d6648d96c320648e1a8ad3c9790343d0d91a9ede2ea41a3c5d916ab12761a4a9d0415d55f6189d9294f2f23624f033dd1339a1a2ec8b558c353c38c953b2307323d2248d864db9d7e44cb8ac687c2c51e4ae715a44ee27284dc349d87c8e86d9)))))
(br 115
(br 92
(k 6 11 0x57d3b2aeae48c9486886dbc9350e36a70959f69e10e55a770323e9f4354e40c9f92b342ce9a43a762ac95a7a7348e362ad3b8195b51d5186b0c3f976435033bc9f4895ebf)
(br 84
(k 8 15 0x2168fa449e90f8fa172b1971513d5e4a2256aa9d8914ae16878958a848dbc21dc62463f554ecbc92aaca570b146659770f2de9d93f153ed744795323d374369a2fd0e4567623c8138c8ad7c38e1e81a1b4d2b33b19a5fa1cfa5c4874ec2eccb3355f21d22abc9c48c7c868e35d6172b10e564a24fa771545d3c5196e2049b658af6097e47c8d98ebe32d0b4351f236199368189b4dd966097e63a68a313e958b322c71a0d2b3e92ac12fd0e5a4d9564b4ab2c11364555948a564fb2e76a725623d22574912042a4ad1fc09762444a9c6479448da1a8fd7c6265648d345da561dd5348cec48a56ab6589123ce318c4d922c0d3486a2b5f21d7eb5)
(k 8 14 0xc313ebf32c27d5d458fa6196a1ce64afa9a30c91a3f6f50ceb2fcea3949f43a9c868ae5451f3985121c459664f9d51e912debc86596abbad8b5718a7174cb14eb59e85acaca78f843a76bb8792b29e1616ac38a85ab0ccb2fc6597e4ace5caa1c3a8479d48734943710a755d2b87a2b5f0a16691561cecf3690ab2eca21765b956cd339261cc9b2bd7e456ba1265fdd447a0caf0ce21d262bd7e8ba7824d435d881aad5f5fa4486d5e4a4ecab136519576f156932374315ec120657936bf5395f22aab4ec4aa1e81a2a22c9543d1540f7a7329a9dc8c81a2b4f2c24387521ee24ad27af86f5cca3a695619a675bd439dc3586d921e4ee166661a42c3bc349a15771c3dea4ecc321acb21e8fe74b0a16f53c8e30db48c2c85c0c5fc3460977153490342c245865f9764ac3455a161370d2ad539dc55b359)))
(br 109
(br 84
(k 7 14 0x32cbb14e5aa4b6134457cac5295ee3053abe5e9fcf427da227d7e5d9711ef4d659270b1375f8a793c0c26e81cbcc0c9d5e5bc4c5f96e3dd47b8947af845e069a2475749d375e4f709989d1c68cf55e55cc132cbb4989d5c54d266069dc3c5792681a7655d3b16e3dee255a76cb304bb34961664aeea73b15)
(br 172
(k 7 12 0xaf22b571ee52d37b98f7abb2c4b89d56ce312eabcf57e49d375794f0321f3b15e5cd969d93d5447baa30dab8669770f81934819513dce326f2f8787b9e4c132aaf9564cd464a2162fdc7372de279d206f5)
(br 76
(k 8 14 0x3e9270f3bd273367593b3d4f2076af28a4e9f4eb24ea2d11672cf5187951aa90f1e43ac92a293b51688c34345fa756b95296aaa6e4dc9d87dac4ad2787a0649d2b86d3c51d5bba903a8c9495a264de2a8792f13b0f21f37b990f13787dcd2626e87dcd4248c9e9ef1b16b0dab89f26f0f24629e7e87a6ebf2ba2fcea4ac9e0627b1b42deb9921e5084ba6f0f498b52bc93c089bc3c53c9c5390f9ba4ebf8184895b1b7ade48aa1e4990fab90f8190f9d84fc54a2c3c9321f571ee87ced03c087515e952d5424f4a393e95c2deb69)
(k 7 15 0x43c4de1e930b757d4d1d61ea109787a4e1a57f0328e9f881afcb79b9ee93b2c3963691bd4b99967aa065ccf540f3632d033d4592b6fa3dc7338c8aa3c92a76e243ca155ccb3d4457027a98ebe26e93a5e859274be7a2aeaf7bc6d132064f5473deaf0f09d57c54ea4f51317665c55563dd3d44c5bc5468c3e7640d5f13a55d5e2be067522a87cec81abe2076f50cea9da847baa285bd4f369))))
(br 133
(br 76
(k 7 13 0x23c49d3a5aafc51a9c23c6c84a275eabf17e9f1c8bf3d8bf27cb7958a93049728d4ee31237a86721c978f893c7d3e236ab2fd27538a724d3b5bbac28a5593af55f87323c9d5bbdc2493a5992b4593725c5fa1ea78188b44ceb4f84f8964a2fcd121e8b2cc9f8a83b9429f5a92ad3)
(br 92
(k 5 10 0x43956bf23e43a9a9d92e1f487906935654e5c4875357ed31035f94e2dc4bafd3ee30a78fa76eb)
(br 84
(k 7 12 0x2aca690eb7106bb09d4d96ed916f3b0bf7b94e27cbf47c4ebdc8d9254e946e214e410f72dcfa6896a83a68f727d564fc41a1e8f26eb727c8da1a9ba9e76cb14eaa8bf29e8e29c5108b5f94e870b529d074d878bf29e5647cb72fd3ee314e2fd3e48976eb)
(k 8 13 0x21eb3434d11c69f0cb34dd4658cb3488f38dea38d42830e327d0d349426d0e332d1e1c669c7d3e13aa794749d8627e4acb12b61b8c61b4d7e13ee311e868935993ecb5b834ce6478bf4eb4434cbf6890f555662fd3f2509b5fa2deed920613ef743e7632cea21d3b0f729cea43a76837a90f27c69996831866d5089f1a6d110465ae238cea40d0e27d1f43e76304b52ed56830bf818c1274bb6595b8f852bdcb79ddd489936619b4d23dc4113f2517ec31a292a0627dc66989d13f2522dee8313e459866d18692dd5b36921eba87bb2d0632cc3368f702b750a771a0c6d2c8cb40c4ea1b951837116e7bcef3a38d531047ba0c5f906797a90f3dc9d99629ecb47c8fcec2b7515a41081d851ea99c627c918695683276658cb4aa1a29cbf819b4d243c2748f43596699c6bf21a699c6b729e275a245bddb359))))
(k 7 11 0x81ae497b645160689c7c6c90dac8ef5cd7c40c8f9a4f5ac9b25cd34759c64350314d819e49ea3e719a6b240db2751a68f8b759cb977cec819276c8bf5caac9e9a629dc640cd33ae5e4ece32073d7791329a55c0e3e3664e99)))))
(br 108
(br 168
(k 8 14 0x12f27689b4c55d7f0316e9b85cd653b879de29e53ec687a9c8fa4b578190f46dee176d346c2ee269bc3cbca4a25ca755e7aa7c0e5ecf196295374bc2666e97b8c9bb2d6e1725293ed315723d86e31869db2e1e29ab940c4ad86e3186cb5f8619452e69e689331f29e3465e2664ca467f1319a9f955a7c345650fab8b92ae5e52d55a7c9453eea36933376784124a834ccc9937c0959aea96564914bc4d3b29446c815b996cd7bc2c46d039594b8688fcad5d29c86b0d33668cf1724ad9b0d18657c3c4ad9b0ba789155c61cac8fb0a47ede96a9e764954f0b391c0d0b14e29e3e92a5b0dac90b46c61d7953895922956195fa7c368ae7)
(br 115
(k 7 12 0x43472c2c9d9170f0bb2b6e2879caaa85da2f4f14b3321ac31ce64177179b9171670f09b9dc2e4a5e4b98f85dc5c6f22c9da2ec31869586a44598e38792338e1a4bd251472381a9c2cb254f62e50c38cb9c0ac33d87871982c089dacec325859655bc45d77612df7186d5ca7a3e9e93f54d4f4f6c315)
(br 133
(k 8 17 0x1575d9471f2971350c45a962d29bd5d4b4b57611e872dd3751dfca792f53d3f899458fa1b712f2b0a4aa7a8648d4f9bb9458553a1a6f0f0833964e999372c23923e4fc1892c9d2f47d4f3d8c353c93ccf3229f2547d3748d54a79538f96192a1a4950d47d870327ebf94fb889d4de1e53d33aa8b0c94ab275374353e5549f125b0a6f0f47893a7493c3441a668f5f89bc3d272ed335bb2c8f9171dd3721cb72c2a7a5cbf898a7a7e97c4c4bc7c36cdd724953747d4ad317223c61a5e1e49d6e22c9749d1321ec32e57ee329e9b84e956729231321f3759896c4c4ccdd1e48d1313bb0c9436cdeaa5853754ccb2fe8627c2454b92d561af7)
(k 8 13 0x43493a74b92875309969c4c8abbc0ab59a6626f712553eae27d0f53a4f030d38989929e1e7b893a64a781cbc819531370d8789d2e55314f0d14ed30b769c4c4ca2614f552ee1ae324e55d275f90f53c0e46c31762ba4b8531bd76a5c4da65bd6123f2328ab7973691cb4b81899a46b334ccb7b89d0b3a1ae50d4de1e2864e9733d494a1c342ee26d324a89889a4566161879ca5dcf5251771347a3f036193b33c2755a5dc4c89bdc899135dbbd6f17))))
(br 103
(k 7 10 0x579f54524a97bd42bc9d3e84e9f68a991133e885a25ea4be8b691818987da79ea4bc53c8e8b791ea3d5123d4f22bd8355c991e53a44d1f26e5dc8e8a5bc972ee1b5911b47d2daba2a4b65e456463d51f4b48fa5b2f22b234e8879768ac8d5eb9)
(k 8 15 0x9d1f4cd1d7451a6519762ad4d4ef12b95e457d3b87a0f5907a4e90d6690d274fa4344e95b152568a1d4550ea4dec2157375361a7d33a3361b450bb51d558da26f5449653d52d5c47a8f51fd7c89d348a8b389cec7a9d44549d3ea8a990faa291350aca1575dc6dea89b492d3d47a8fc7a9d4c094596a64c09967aa26f243d072264de1f452462d65b0dacb6c36e26758fa47d3b28483a3f81668db32ceb7a89d1f486b3532334f51d67a91f66a2466a66f22267d3344ebd43e8e36691b23cab7aa244e99a99b491f44d4f4ec5392d5fbac4f96ee35c8e34dd531ca87a247917e4c92d1f4f53ca744ec895dc34969d647d0f71ae6b30b)))))))
(br 166
(br 156
(br 139
(br 92
(k 8 15 0x15ecf25ac8b022bc9bccf0a5927a4ce268fc8430e8e39e465fd075b89348c679874711ab71d869adc87b3cde4deb233d122dc6f5653a13a6914fb8b644e859b4eba2667be45795b6e23117e51d86592ad1430d2e39c91a8ec3388e74493248ce72dca3b0d3ae512e24c72b6215e8fadee3652ba72b42336e2693c8cd5946938879448712844b8f3579a6792469126843d1e3dc8c619e6931bc43cd29691250adcaa0f2cd11226971396ca50a5c4851238942af2e8590318f91f4dd2bd0d747584f579194ad9b71484fac521e44cb37b9d63ad862745d8c489a569bda441abe62d3cb379861b949f2cdce20e87a2c9f22687acd9ea5)
(br 108
(k 6 11 0xc359493986e5073aecd332cf3578659ccab66883e9c49a8e5b954b3d65874519632d0720e8fa994f1e6659432b246afc1cbc9eed0c6483a3e8a39461632bcd4d454e8c0d166ea5)
(br 104
(k 7 14 0xb347d5527693955b7a742deab5329f371ca5ac3467a02999672868e16a2cd5520aac5549351d2320a76de082729d4b58694f3ae6f6d2aa4a8cf5a9f4276aa394b5555562d61a3ae6f592a69b8ab4dd53b2850cdd535ab343095218667abca93e83b5646f1e6619f59a36ccf2b2c34e8c31869d7291f15e312852b45)
(br 144
(k 7 12 0x25c67a5433f0ab516a2edb624d2336d866599f5527a46501da94b1b719c2901286aac5071405866299ee50b555596554a7b958641c839c51967a746689126caf3359e2334748d8619b3d6d88fad46599e61d5457a7e7bb14e5b7855224a1186b523250912c539732ab061d3ceb3367a34cc0a441d4b5398a155b36ab53)
(br 128
(k 8 13 0x2bc955945492b55152c5186e51966192aaa8c372a7415ecf4aaaa33d8a72895152c5396deab1b669869a7eaf67895abe9e574a966cdc4a98a9d93b5295553c67ced5e1cfa719e7293a69dcd5961c34294b79d9232dc72a95862a55d66d4c12e5fb6c4ead29badc65b3e26122bb30e51ec6a917e67b9454d0d2a5969d5292b1075bb4c799cebf3146db2c81b3d5e1b6595742bdb6a9669674ac21ea5d9d6fc2a1a36eba52dcba708d3955e5d895574e53993a555658745)
(k 7 11 0x4ed4b851cec515f4508f2a56a2742770bb95298b3d12a5298a1856933e8b1f185528e747c89aa669b2e8a2a68f2ad8af70abde68a095294e648d4b4ed1f452ae3e2ae7b9114a6687ba94cd14a66dbd1e2956f4e89ddb4cd5596d0eb34a961b7126e4ea1a1f4b30cfb7a3c75cdc54a7434c354a3dc7ba74679ee2be3e4ea543dd3b0d18a33cde44aa68a54d455c4a2aa59ba1))))))
(br 109
(br 157
(k 7 11 0x67c4c96a570f157230ef89a1f3113120f855aaca436aa48d132568ad112755a1a59c9929c8f14a57c370e23c57b8d4543586515a221ac5a7c6430e1aa993a435312856a18638e9fb5232b79563ddc7856292b44dcb21)
(k 8 15 0x515a3131170f0cf489a6aea9e515a24ad4e29493a456b1916a72aab210b789a428791343c86a4230e1f5721f654990d0c398c3cabc854230c61cc42ad6aa2b445aacb192aa799ee4dd473ccf7b98f33deaf0d4845a92b61c3d5e30d310b557b452743d218186194ea55665b2f10f98898a4ea7b16323dd33909270c5adc644349d38e9f21a3b9c539a29990f44d8644d8124461a66a5334989d689a3ea620f27186688cb55ebb131ca688e5bc8e5aea67310c33462683d65c64c4e732d0705ad74d15799650c4c2be6229dd7039b8aea64d1119579de83ad475a9d3355887ccd270af68c4c83a26345794cc9239551227474ccf24cb0d3a1870f17f0313239caf539871913a4c4a14ab468b23))
(br 115
(br 157
(k 7 13 0x394a7986999ca5aaaa9d232ab23231606e30ae94ea52d555678b716f552d42452b4596672a958630ca7574b5555962d472b0ec31d6265525adacb3ab6b9d7451f0eb9a1e8cd3d8b0d21a9faca5a893c34ef2429f9df855958a435cb6f2665a9caaa8e568cb557533262396577d52883a338316aa7abb2b2ce98d5d6f53256599ca3954e21f2bb5887ae501aea6745)
(k 8 15 0x1724c4b995c350f10d40d2b5297328c5510657a968a244af13e294fa53aa58b19133c2aaa7296b2114b9899aa296a0e598a8b2b52c56e1a336da396629390dace8d862b72714f45bc85dab6e34aceb40eba2ed5b2428ca3f2b242eba7883a032143e672f081cc46057eeb49c75a4e8fa990115962c0d079b86296aaacc559233277196b4cd5949d3a41d72153599df1941c276b6b2a6703a2c8c81a7e574a730e1a40c22d870dc2aca0c32be1b215a93723e93c353f3bc3ae1a5597240dc721628a59d6a51d6c50af6798a53d8703171574aa62bbe8a49d1f485cb47))
(br 103
(k 8 16 0x4dd3b28a274e328e52ab345619221cb454fd5e668c527ea55cc7c8fa631313b54e3289a1f272a64fe6f2d1856194e9984ee152a2276756d3d5a9ca2beab211a2909e62bdee47d3b778b530cc184cabedad1306489a75d898ef15e65c84898d944d3b5155e5c986d18389fb8c839ee71aacaca633754e028793113162d8632d5eab24e98d4c2bd3b8c8a92fd73346634581c8ca595641d59294b79d881cc49dc856a40cd90ab81a76a5d649da9481d1c4d976a5c8d8625481a9c40e62b516686b0ef23cce340d3b0b9516462d545ac9135bec42dc95a2de5a215e9b10657aec81a2640e46a3aac6ca3f5b2268f91f529135bceeba2dc89aa651e06bb1b296a6c699c75b0313652d528d35bcee9e43489b442ce8a6294ab923e81c86672f)
(br 97
(k 8 13 0x28b0146499a7f0d49c4a945959ca0d3214661a274ab2b3458190328f0d9791993abc5c8a551cb75668a5ad5951d562ac29676af97a4ea724272a065997d5acb751ee63452dac8b2a955951d2d97a7ebf21a2e50d2337d2e913436b244c57c342e6262d63228e1a5d2328689e8e435195bbbca29de53c51cc4b9868cd59c3c484b3405c649cb72fcd3898a3aad452572f49c4f64ebf29e062dd272ca2be8b192a6a2c0dde38c9540c5cbbcb387953514c3a66951732b172ef18a3170e554c599c84b7aa6aa92a1cc8d27495a2b460f23)
(k 8 17 0x6698a4fa7eafbdc9fa3eb723e93abc69bbc489a70f0d30ef5bdcca35642dee6aca5455a28d32fd4a2a481c65012e58a19666a4eaf09f54d218c945808d386bdca2aa69b91f86adc918c54996eef18b0f45d7481a7ec2869c651343e8a436aa464b962834e8a62c6447d6e69c3434d8b0f45d3c3c91231641c4d3a4c51a105592b3312da47d9b65554ea2aa7d0e589d64aacc52a36ef70fab73bc53db77b9de2b11a388fa5b9de4120d5f0bf8991ae522695a2b444dcab48e0626f451664fae4e32acd111e9b957033be321caab908af1ded35648909dc652b62a8e1a3bc8fa5f0d87a9c89a1a24e7d5b486a5691296320a765c9ccd90ad42e5123154612b3b92b469471f808cb2bc294af8f95791a42bf81945554d90c577ae61f33))))))
(br 144
(br 92
(k 8 14 0x14f116c308bb5a9e61d7c2fe5733045ccca730de6a38cf39d231b122919e71323e23ef3a38eb39ccf2fd3e48c5c5d9e68b8b714ef311f29e165bc5da648d1711739d2e519e446dce8b9c446dce8ba458622cc34cc61c2d23186e70b7699472dd2361c5d3ae502d97a7685a462ed478b93b1198f9cd0d79853c7d2342c4cc9fcf5428fc5da624e4cd76e71e68bd5c97a168bc7c8bcb57e25c3bd5c5d9174cd3a1166969cec22de6a39335d93345d3b1f176a3cb59ea521a8da762cccf9790733ce7918cf1ee6999e19a93e1d7156ed6a7122c30a3e056f49c48b370e245b728f811236f336e2ada5f4f0e74eccfc38e733ee255a5f33858c30b74b91657b944586152d5d6995e3ea0c57a7c338671ec9a3ea462ec5)
(br 84
(br 98
(k 8 13 0x42c6da168b45d332ae2045a52d6480a561145d40b342c8c2164515a8514aa44b0aa6559c61c7032333b6d9532acb0b8e167d1573890249d133ac579d693b9c75a26db3e87d2b27124e75a26db23e7b94f0b202cf9883e8ef2351c67232cb11e5191365c2c899024ed1347aa68db6c40b3d224d1c68d92720649f0eba99c98a1aa9893c0ec28b3dc556631b85852d69b5ab246e8ee7296db9d93d54d6119aab155b0a051b8be0445e26605592967653d59466632d)
(br 90
(k 7 12 0x11729485a441e48b58d97572163cc0d1f19e65b9c65873b2c65a3ecf5289fb2e4f3b09db2ce38595f20de63cc8729491679436dc4c48a5e38ccf276f70cb41abf89156718cf26a5b598592d6d848b2c48b3ca3afccaa9f8921681a5b5973cc43cccf818e756666216e32335307d73aad1630eb1b8c79a3c49d16b1aacce244813128c9a63614ecb47c8b9e6679a67ecd)
(k 8 13 0x33c86b2d5d0db9da4641c8b85d3c9fa7aa9a3632a91b0c5c4ea1a61c48e96c220f61acccc1ed574ad964ad7e7d2d2ac8869758d9f6ba2569ec2cba92b4f752acc8c67cee9e1e6a3c6d0d21b850bf33e36bedd559999612eab4cf62f810a7a673b6599a23e66a2cacccde607da7a66cb266bf858cb26c859964da2c98a3e86ab333678cb33c67a7465575d0ad35317e67d84b4c6e2e690db33e9e999618bcb48687346d0d52895bac579a265cec1de1679c4cfa216cb27689b3d225654732c44d9668bcc4c5e6266a529e9156646cf11b528fa48c5f0253caea67234bcf30ab98a4e81a3f0b45c898f785a2ed123e9f9312673b49dce46e2e4ed271ef1385b2c2ad7644d31808a74cde61bc8da9cb0ccc8dc5d22cf348cf14b3b19f132b28ccc65a95)))
(br 180
(br 139
(k 7 12 0x57982952d44b627551d64b626e5052cf56a19e619a6aa72a74b5871285014093d4993f4ed27448952d63227ab513d8992744d5483912e5b7aac6790758d8619ea53bc52cf49eadb439d93d75c6c7b981294cd8091f40467a028124cb7b696b2dd6d60497b36ab5320293a7e287474f56a25b134f501529274f52daa99528eb514ab6b95553c8a1a54a3ad452b95554486928eb527696a963361)
(br 151
(k 7 13 0x1272cea1ae6aa973c38959e4294d4a5602aa9a44a9666dc64e6256b6c051961ef6c30e21894241f0e276cf36e3249ccdaaad4ac9d6254e52d67693885ad59ad10af6d99e33dc62dcdb33ea74f14a5a98b5d)
(k 8 14 0x56461d3ceb33438e07272da46c9d5288d9cc8f274fa1ce65aaf3f4b6b25ad4f3455d27e3467aeb17e678952d60ec311f9fa7b270ea4fc55cf56a52b34d23456b53d5d27b272a631495ad5c6cd44c2c52d574b52b5ad6a68aba1598fb44a77591314ec094b6b4ac89ab32d2973f61834ab2baa546194ea52deac91327b03a1ad46188385d564e30c5658668d540ab89cfc55cf4d242d0344ad59af311233d5d29cc35292b4f56a728cf3dd27c591f19f3dba95929e89629191a26194e6956420c65abd8653a948f9de30ccd2b9614648ca7ba50c3348c35299bb54191346d0357ad430cd161eda9eb949e91bb6dd5e653c6192bc3a9f6d1122754a7298b0130ea7cf41a52d13b754a89d4b54a53d8b1973903207a514b7518651d2ba7b148992d8ca7ab5395b73b)))
(br 172
(br 150
(k 5 7 0x9d2deab1b673b8c859954e95671cc48fa0e59e26344895591371d5419f1341eaa225cb61)
(br 192
(k 7 12 0x66abccb39c4a98a1e6e3c2866d8c73abc57b06488d29d0c3334ee67912ab1e6e3aa8cd1553b8e7ca9435559e69b0ccc47caf39eaa12257d54c53bd1fa38f339e872718a7297353c5a98b753961a47da711f71e2cad95b5a9ca62c370a294a1ad4c5394be8b5d294bc29a6c33b)
(br 52
(br 114
(k 5 7 0xc322e3cee6af13150d5630ccf86cec30e2683a9f570c3869564053ae7)
(br 170
(k 6 9 0x42d173cc435e6678f3b9abc38e16434e37990b43479b8d9f1f113799272eccd5cd1f859612ae2ecb13a6685db0d3149c5fa4eeb4a893c356ae7)
(k 8 14 0xcd1964f8ee77995614cb40d849399e4c72a1cf33be8711f4388e73ee56c29d1ce8599e1a70b186f313acfcac343cc4e9c70b2590b45d6e263034ee46584caa7479a170d529d47991f464859e7131cf3155897b3cf339c2971f4c5070b7194347c2c8e2b0a639523242ccf98dd53a106afc2c42d3e5754fa3b3c28eb1a0d5f859ce4ede7950e726e76988e7939473cd877586ad438d5e38d2e2ad0d38c40cbf32d1e1cf2740dc63cce786abc25a4e3cce75f996eb0e345aed222eb01161c29143acbb8594b5cde633cbf17eeb2edce5862f951562be1b5d2482cc9c258ee9391445c8fb9d22798a4a5a06939f43ba4e67893b0d33798c34cd4f739618be5473afe3b8af30d316785d9e6c345e4f754e999584938f3b0a0489a8639e3ee3286899198fa629d21644de613ecf39cf3bac356a95)))
(br 38
(k 8 14 0x20640e26b51c462aaa7d2b672a34aa897809d43a881a26911c4755a871a35ca8f0ea72a0421c9e1c922555315a9ca9d09197ab618672aaa493a8c30f6751c440d96915a8813529162c343a8ef5a9ca47eaa092c53960220277a0ec539489ad6c212f0118b614095539457d2352d4e39c9145b144edb6799ce67ad61a39c39a9656e4e4ee06b54e9e46d99e4bd434ede62062e1b6559036f38c30d230d1174887236d0d204f361628ab1e667b8c9d986679e70d19ebaa744ef0acad856b1919e93a760f357cec50ec22fcbb86c9c858916793b79c4d6a1cf2723f13aa89dabd1319e5f95467a45ca89)
(br 24
(k 8 14 0xc35f6029d1a30d32a3a9ca49d035ad84a1a7e33cbb9d8910e733efa3cc56e2e799cf85b0995868642bcd37982ab2cd333d22294a88b927799436dced3f1c72f5ac6483907aa90780a3244d0739489d5501464839865a9a37d4e8898c12763280a5427632b523e9395e75a2755395c62bc79b0c61a446790318667cbf2aa51862d72aaa9d4ca9076599e951a239d86e5869645a913aa9ca23ebec9cb7afb3b558e50e793a76ab0cf3367665a0681b08579229519e81a1689ad44995e73a3f55395c6344d315e4d88b0b2b552b3e1a89)
(k 8 13 0xb5654e521689a0f550e7aa9cb012868998a41d2a7290b654e5988953960232c85c7c85b9eaae313120f7d38d992791f41d014c6ae16b55093afd864c56b7d16a4a9cae348a743cd222fdcd217a94a92f36ce73cd6a3529518693ad6ea4ed3f25e9fad70a12a91628b9e15ca4fc73c9eab0d21642d6a7291faa8e5808839dec5226b51cee512665a0681b08ba9cb015544c47539586689035adf4ca8ea40d6a72d853a0ea629cab5a9c678ea0eb73d1d8b4f3443990b39e4e19e65d1d1f81ad439e8e79d761a791e69d9176957507240d849d079e55230d52897bcc58522e70e348983a51c6b0a0238e3f85123a1a7e9ddd52a15640dbce343449e8f61629473dcc34bd170c2d1e76db04b9dbcd6b19))))))
(br 140
(br 98
(k 7 12 0x24ec320657aaecf1036794f49db73b13b67cbc91a762bc1f522cd6192f51eba19b6328e97cc486ac33b538a3aa6b0a3d0da7b9c20666dc5223ad274f52fdc89a96aa628e6da44a5b095324e7594b614087d3355717)
(br 90
(k 7 11 0x27f5728eaf12250ccb5cd5e81b6c5754fa3b0ca39766194728ecf49db73b12d4ed9e4b53b6dcbc50e2636caf15bb3bbd2f47e762deab342e354c57a069dd864ef30cf4e93b11e8ff44939867f335561fcb8d3ccda989dd1ca1d6ec317)
(br 74
(k 7 13 0xc42916423d43c2aea69034a2eba15f2f49cef6193b0c52d1d65757c61a4eaf5388b34c97275a2f324e4ed274594e688d3274539a22fabe464b4d129e5ecf262274ab938ab9f475a45311273e92740d22310af93a064b976692632d6190318297538eb11f34cc4584d327ae90d1968f2769ee72e2408915d53a1547d5b4915bd562eb71a996d11ea50aba3e56c317)
(k 8 12 0x3cc67ced1713bec8e74fc0c8b33bd49f42ee461dc8be556e69332a893f4f48b99e6dcef52911a234732a8861c8c61a76b734db448976609a23459e2dcd296cc48d9474f4a1a7b850eb49e7b75918a70e665a1a0cb0de6236868ef0cb0c6dd3c2c8faa79d8cf2744eeeaaed4c4ee8f618b93d27a2768e978cd13ecb9db9cae94e0aa7332d0d61bcc459865394714f3b738c329de697b3c59d4347c8f1a681a98b7dd53a4fd3bb0c5cd229cdb276e74bcb0c5e5aa5))))
(k 7 12 0x36c96bcc348fad15748f98a50a7e96c5c33d4736c95a7b875a885a5ecf36ce7ae93d47e2e16a6916a7d68cec699b6678bb36d2b73a2619e73c8c859cf734b6774f079d9d0d5a96747d0d4a91f39dca528e50aa3e922b526886a3f3b2c255cf7022ec9e94acb50c9ca794e4fd4f41c50976a3cf56a6058acd))))))
(br 152
(br 115
(br 134
(k 8 16 0x6ca545d5b275152a530631522958e356eae2a559798914ae169d9270d9b6e0c26ce32fe46939d75717e6598a914aed68b17e6783ac9126aa58a2fcc53a84595ebf33d2a991164b95e2444a8ba69605525c8f3264b75f8a909b2e932af28d9e12aa965a9ca884d1a5221642492269ac9472bca34c852d45475c88b2cc4ad221232351cea4ad1ae528f4525ea3a76956cb0c254e515e8ca568b6c9720a5396ba2be8a1cb0138eaf234bc85a8f2b0a58595dacc9d7e12a529cb5d14a72d8c5cd14a3c9d860e593e0ca72769ba5e93d5d9e0abe253b75a2c7b9d697127ac972af06f5799e5386f2cccf216a726b02a962d3c2fccf91a5e2fccf21ecb10f3ac916593495a7633e4781548b72ac4ae8ec313e95a8edcafccf4c821e69ba95156dcb2331e1770baec9eb2b5)
(br 114
(k 7 11 0xdb3262d6cea8d64a90a947d4c5491f4503cafe662fcc5a796b371b6b08a9a28a7256c35cc3c5c94726ea980c7c2fccf30e46246c34cc9da9db227b234ed5d2daab92297a76b51e69dccc9da9d5248d3314248a9d731b)
(br 84
(k 8 13 0x48c80c7c5dc649994f399c6939275152d8c96b2662fee291107552ee3616ae346d4525b6718a5ab035d87b6c366168c885a7d89a2857a5f0f14f1942dc65cc5acbe3646449c2d572b1553ce465a88d2949514f458c8c123c5ac6e1eef07d579d622caf46d222bceb244d2c083eabc91968bf33c53ad648d0ba790f48e66c5a2819c8b2bd2d479c69bd3c2fd1e9ba1687ccd4a19e60d3cb0a8aa99cc93a33372ad1b4a82451e9bc8d0f46d6b03)
(br 74
(k 7 12 0x81b0ca729e53a373723ea88aea8b2b5993d6da06730976d8c1819de8f0c348aac858ab959de54c8ca4f3723cab46e06d90bf818a8b0ccf5790321753515372071b609036c92b40d6a9921e779195848ca4f372ae0759)
(k 8 14 0x1191324f8b959cac43d328cab2db2465a9674ae1e51632ef2b246559d28cd14ac3a28995656b030d94648ca7cb395919694a5132b51b24cd160669581515de40c792446114f48896984914cab2f5095984914cab2b50b99591b779596dd545290b6c9323bd73452cdc477932aca325c8b9d2959ca86d8fa3cc65591b695a65ea1e46c9f469528db2471920685b6495a1697a64599deb9a28995656a0698c88cb6ef26c861c64997a9d4266f21a6321de69ac972c51722dea1b64ea488d2a50e9194ac91a9e4fbbc46dde959195659581a942893e4652b598cd30e06173234bddf451034c903acad4b35d)))))
(br 133
(br 92
(k 4 7 0x14f4cc5298b0d08f9168a528f75c50d62cacd1)
(br 108
(k 7 11 0xc325c9f2c248e9ecf11a5d4ea27d2aa2afc5f99e1ee9bc8c256ab2729e4cc7d67530992e88f3e88f4684793c7b5d4ea2345b64ea5ae2a99d6aa48d1f13e7b93ab6c9d2ad10ea46d274ac3449d0f4f9ee515555f9534349d38d6f2b)
(br 76
(k 8 15 0x6786292b4587a6f0315d5a98a4aa56599a31f12b3042691a912c859ad65b9b675256b5ae92a335a2f52562c8b54a9a32d2a6959452d60620787236a2d3ee22d52a40e1a33466bd49568e2408b036292a4356a4acdb345ea10f4692af516a7599f1f4b73212b4f12ad130ea7ad712a91ea968dba98a2dc43a98a5a9b649d7467aa4a3a560668867c0e1b7925a1d49568927274ab4dc2d63e93b8e0624f034ee1b59)
(br 84
(k 8 14 0x23e24606c510dc194e95922b50ab51596718cb4ee1a33cc529453a54b5819034ec81a55a269256529034ad0d5a893c0d0d1ef2b62e0438e564dd2f3ddb646c5a91a4aa3cab68bd4344d2314b5c0897afc97b3c4594e5ac3e0614f03176db1572b12f4692ad17a8a72d55314e5acacd18f8db1ee5f99e5bccc4ddb6b52566da9c1a52ad196e648690d28e6de556a40cdb0cf81d8d0f25636e0629cb565a3f270a7819534ad967ad169e1f48d8f23ead48d87d7aa55a3891b649d2f688b743d2646d534344ab459629ccf1830f8188354cd18f8a716a53b6c5c56a5c52ad196de44b93e2457e4b59e538b525a95688f524f2d6d90324ecb4ee1b59)
(k 7 11 0x10354c67aa66d98a5adc4629b646c5aa3e075d16ad117e67893b99970d14e2d495968bf29ecf4de4662c411c68315d34b163e38c71a945aa044cd3a3152296a5455a6e71d764e1379389b032269389acb3d438cb32d6d8690ea2756a79545a224f0324ecb4ee1b59)))))
(br 151
(br 103
(k 7 13 0x912e4c3122548b539453b6cd1ababc5a90f3b8a957cec68c7c628b51e6b22d552314b54cc0c8ca1a87879244a7a6f575784a98a5ad645aa8a9981959464b99d8d140e3fb921a878539ca68d5d5e0f248d64a92b291a66062ec246ab52d330339457b463e14ac353cd11735d9d9a45297b54e363de1a254e5878c324652a9cd126606d90a5b6cb38c9038fa1ef5)
(k 8 14 0xf531462a4c8117ea556434dde4f95e5fd3c4f8b328cd37b9595fb4448a4e62972689c657872ae4d16991f40c8f95e69152f55fa9c599a2758af2ae93afc4c98a57a9e0640da63d44cc0dde18a7ac64d92e471a1b5979b0c6897349a06574d1579427a85752a528e32ad6a306e6af1a2a7cec27c1dae97e61bd6320e36196a68c4d0d16b0f46443586688d13ca324d3d6b244d0d43c2d536489864d0958783dd6aaec3eae932aaa292a5a945b9955514952d6aeaf1a2a7abb3b0e3878e35f94f0312a6290d5aa8430cbf8da32f54c8af179344bf8d8e351cbf8cbd552db))
(br 157
(k 8 13 0x44ce32ba6c952e534469bbc2ae795f69f0329e40e1e8f83caa243ce55758359464b977b0c14ee523e7ba54d18d91f30cabd3c86a5677a9cd18c93739444ec29bbbcd1123bac36b22046cab24cd3ae519ac4ab28cb1429cc34198a99a95721b2acd748f8f5314fb4f1b2acccc7a92ad123647dca7a90d4dd1b62a9d52f30d1ca90fa78d108097672dbd3d8da1f4f13733cef8da1e89ea55243496c3c26a5b13ac8a3a9ecf0f5a8a96ef16b5a986a7c3e32db)
(br 121
(br 92
(k 7 12 0x24d5747c7123e8124447da261a669d24e43eea5755339493cad0daf8a9acc93a3f2b4350614f77a571b43666a529e9b97e8787ba6e9399f1b6c8cd154a5394a7a1e9b9de93366ae2a6b34acd121e89b963e3955f4519a49873335275790f4dd275092b0e693b963ec51663bcb3b890248c5d728932058a5c481314e587a2755)
(br 172
(k 6 10 0x27d7f3726e3164f190c33bcdb7188b1dea730ec25748b29e6f0f2fa17ea79b8e32adde255a31f071a2eba6189568c4cbaaba22653986c526b730d)
(br 84
(k 8 13 0xa9c7d0f33c1b8d64f90f3dc95c7d175d3124faaa2355333d174f23e8799f331ca4a9ead126e2be1e8fa9c8f91f1ea7dae90f47cab9ea8fd754e47d0f4b4f521e8fea6661d64e91ae5254f568f0440c918791f23e6c9f6ba60d4747ca99196da1a7da78cf19b1f6889bc6d192070f26f1f53dcc77a6e1033bcdb9ba5434a5ac58c8d18995d2baa7a2cbcccc71a6ea787e348f9b23d4c5a786cd746699f4f4591f3948fbd5a219f1f36666304cf3154ea3)
(k 8 15 0xa9bd4778bf2c98b71266619531b74523e8dbd48a514f52cd7469a661a71b47d4e44d86e51ee918a38f851d1626d11462268b346e70d0cf48903ab8c5959a63147b9453163fb90af678ef60bd4691c67b8d324ceb8fa2eba33c4995eabbdca9c7c5da4f471a6a392b2a6b38fa7a8ba78af2fd0d24f2b1824eacc5177249d2bbda1aa7bbd86182295a651a04a8d74590c248982951572bf8251c3493b6c9395d2ba7317e69c6cab8fcac24d1f519a657bbd4e11a4ed14baa8a9687a4ea55a3190a7779a238c9d2ae5629f711172b2a6b8acc29f3696926e50cda2823cfa46adca77a84d93a7d3ab442ecce344fa96926958d8d32cc9f07d8fa4ea706e3593ecd87958cfaa1b3e062971b187614dc3e8bb34d1653bbc9bc0e1ed9))))
(br 97
(k 7 12 0x2ce8751cabafca717e53bace344c2e5ca959663944ccada613a86ac3592660615e3cd645ba65b70f14e32c55a9e8e29d5734e9e71a264344ec0e1ecf05cb94b3345c625a996d9d629ecf196af14fa3a1ea7159365ca87afe072704cc9ccd6055e265197a92b44d0f8f9191ea339ca87d644e9562761e95a6606ef)
(k 8 15 0x44ce31332d61e89b945f8d932caf4da2613acb28ea7abdc70d2aa46d137bb44aaa32869ea8fbbc295b249c87334af548cd2bd321064ca1ca39ea22ccb46d2266d3c878cba3c9caf3c854932b53448fdacacd7422d673355246d334fb194f29f6723e5161e46e9ea714f5dc9cbc9a299a9f47bec0c65945578679360634542394d1969037a853bdcef4dd2d32c48abd133029694f57c3c5794e678a7afe6e53e1f03549333442753781a1b4f20640c9a5865a7a9e44b61e4b606a9ac853c0c5a94fa2abc4f976678bb4adc63beb651ef2a7bd632514f512d62881d1d0f5a94743c953168a7ade45091b7aba2a9d748195225ac518b453d6f2acccc7199e40e6e778b787d3d32db)))))))
(br 128
(br 158
(k 8 14 0xf525491a977526644cf58bd8439e2e22e8fc591759e0419a4968ac2234679973b44ccd3444ed2aa71758d98b557034f5481692b3a93ae5296aba54169526093b714ce2419b71346ea2452a12a912a54b190db678f55b467a962e38d6195889a7666c5c8ba9d4f2aac099ad19b88b94e61a94728c352db4549a2cd97da42054a0352a2fc2cb0c99728b0b94f2608a5394913071a38c87cded21b6899378bccf0359)
(br 150
(k 8 13 0x43c5399f2f25eaba9ef3152e71527adc4a794f7389ba9cc353de76128a514cf2293a19e9f9b745b88c339d2372945395a236cd139d2f8c8a2922519ce67cbca28679864ba3cab89c2c55a37234c848a54c52949f9b61a4594a94af51138593f798a73465f451e69196797d3d537910b899d632d793ad3b5391925ea9152f309254b02cf12a549cae7a786da54c10c14a89172a6587892063463212ad153ca754854d3c44d2ad12363452b8fa9c40d2b8fb0de6514eb44c54a8a75a76a71ca2252ad11a240cf2c38595725675947a2a76a753cc3738c33446898630d4f4514e61a965f69)
(br 140
(k 8 16 0x659cedb2ccd152d1b1033d51b6d889b45537994b0f52bcf62bd2253b6c5150f57b3c2dd5ed38b8eb5155773cdcab95e3455d5a54750e3e9b8c39182956e6d8dbb4ac3454dc4b9525da0436e8aab28a9d8b89f4dc55d0cabd1dcf2b15e66a26a790332caf6d8b0956db1565bc7c2bcf56d99f378b8a7aa67193b2351dcf3f0255a737678a58d338e7ecf2aea5b0e4653ca7b3d0f0a7b3e7f2321e344a7a28d129e97374adb629e9bb3d1f7982cd14a5314b4dc4b493a2ed225149d60a548f93fb992ea3aa5cf3b29e12b1b6194b53871956c329e5614b599b6c353ea619a61d2d578b91729e7e255a32f)
(k 8 13 0x13b2349d08dd14ba33cd2a519e953149991742c4ed8ae79589531647611a9ae84894a34d8aafa792f394c525e62abc9ba968a1cf1f296998a59bc8dd642c5769e3ce668fcfc2fccf4a98a52cdca7cbd521d72315e75cdc85ccc4a8752555e61cbd3379113174816287d19e629a52a5287d5b532254a51b6688927292a52cec9fd85138901c7a9a7acee5316ba18b5da181cec5a7a875d9f8122c5ae877224d1a2cec2484aafcc548cfe3e3cccf39c728d32bd8a15ec4b1457dd6ae9fc8ca59764ece74d94a33ce757c5e6e30c274a32bcf21c634932c348d165f59))))
(br 140
(br 115
(br 98
(k 8 13 0x20c91a2e9dcac50d3f4beba4eede9387323e0691372585a93492b256a8d1d2f32317ae991544b251c9f4bc55caee2cd24e23c9108f48a560649c39a4e6697486a2e8f2dd1645d3eaf10f4893e45d2f958cd3de8e970e62294f45c45cc8eb49d2a0c495bac95abcb1a56a3891b0c9ebac125e8bab226ecda7897d751b25c5754fb0d1e4e3cc914add62b2f32e68dc8cb0d1e8a4ac99236c3a9c4bc5cb0d3e76a9)
(br 162
(k 8 14 0x2066db0cacc5ca3de423c59ae4f21e4d93e8c3389323d2d64acdbc3af233cd98bea42a979d88c3a886de1d17c8835a0ec322ecd3ac4b72229ea2a5362a8b2255117d8aa2f5cc9644c8d93e85192e5d984958615db651a6449ba57a91653a1e445946d48b23498465859618d29152c34819e69d903918a8ab68fcec6092b8699747177236190325d4e24ec14c891e4491d869e3044bbdc61b645da1ecf13b5d92f1f8ba543068e41e469d8bf33cf5255324ec9da6ceb254a3a3ef553851bcd47a7837a7ed98baa4959274ade62ecf34ae460faf51473e95491a4e95247b16092b1639f8f3a190d2e4e395c8f2230cf515454a94619969526e959962114795a6e91a46c35d)
(br 74
(k 8 13 0xe233aecb7304cf206304b75d92f48d2dac88f4349da7b0c47976679360d6af2ec9d618cb33c8f8522cb0d2222e61e847bab361348a3e5461a95b21b6912955996c9c97aa24fe3e9e87d2455925f9519661e146230ccb348912955996bac5b5572459e609964c98328e5ddb45da072b55caca8e4350337a466da44969b2a5618cb3044352ec35395b4f51f8b92d55e9f3b1668fa86544e3a986b47d438da6e36d1e244a95593b5749919ea753c60b0efa29e61cbcaea9e5398723cc93b22f270e647a37234dec2f5)
(br 122
(k 7 11 0x18d27f990dbb0cb5512d2a88419d47d1e9173091766845e7696aec50e5697b34637133222f99d8aa21c6731b677c6c8ba3ee2591c68ba6e4acb322edba1848b6c51ace5e2a32b2373f137a8ac2dba3d7451cbb122bf23655b3429d7e2dd4748d822d0e3ae9de5be379914e4893fa3d84fa45cbf22ecb5289143d472ec8bb2ca3afd1aa9)
(k 8 14 0x1474f4cc94f45edaab94795aa45498551362cab4a28e59ae8c3186591865d8688fa2d1754a4495a7aa193d4bdd625f715869e21f2f187a128f619394f45c8ba9ecf14ea7b2c3c92240ea2b4b0e77650d2ceee2153c2e4571544b24dc95d8d27ae8a7a2f3b54b644bc29dcd1f50657cef4a2a6ea3bd1740c77a068b9648baa76222ea9437422ba4ad523d15291b09a4619d69d93bb888b29d172c8b0d3d3b54cb4ccb4217691c89996849de4551b6999365a11ef915475225f0d22e308823eb36e23839923eade455129e4bdd621bb16464fa922e97b36ba164c8d74646ba4aee3a90b1b0cebcc8c3a8db4ccac2a88db51ee249d4f3aeba91b28b0c9ceb322a887d184a7a2f65b89273aeba59191aeaa205244a477234c354a75)))))
(br 109
(br 157
(k 8 16 0x10f31686db48d93e57a44d323671a1a9931ab4b22a885925a81c28f56d4dc9eb614a8b3db4914ad5251e1a15ee346cada8f0dc393f4ac93a0e7d12269a56c52e2b0d9d43436d6b518aa1a1a27d3724f474fc8dcbc4fc1f0e4b53718b1b4aed6a70b35d90f256c5b2895b1443c626688f59aeeb62cf695c43167e69ad361256c1a39372ae7b171de979c64bc93b8c97b16ca12d97aeeb621f1b54e7a2bcef43e8ec32ca04481306959ac40d9d0d2b3435a87d4a8549f4cd28695a2b4479976a38c5878952a4d196a7f4f)
(br 145
(k 8 13 0x14b4fca312bae99e27d2b71ab6143aea9f61a3b3427f475494750d6abf112459435a88f8b947a7aecc3068ab6a7a38a8a7e6e0a7669871b52d5158e7a51e7f0312a3356a244a95454a23d0d50e8a254ae99a39ad4a5256a1d16e63dca2b3c586baa2d1ca1d6dea4fd3d8195130460aa36d08faea1a91122b5286f52a245d52a5516caaf14b2bde6b19792b251c34c54dd3d0e32aef262cfd43a394f344a74fa56cb)
(k 8 14 0x594eb44c27c8bae96750d6aa794ef50a7818d129cc1286b565853d153d50d5f2719e698a3a06b8de4c524f435a927538956890f19f032deadd4e9f2d26e2be4e77cac1976140a1a3d4cb0d686a86af558a5d1c56d9b0f15e7aaee6e28e39cdcb38cfb0a6e8114e2ed22b48913b99e8f28eab968ab0abb2b1462d6c868af335574795c5c628c58998629475b16ca4f4acb8c29cb229d1ea1a1a952f219b99b3a8686ad4a50b589986a7dccb697143522164d15a8a89650d2a54b65578a9dc44fb8c27d6a53d454729629771489274fd3e5468ecf14e418952a5224fa8ebf106a3b0dea13649ad45a95240a542c90234ca71652a5522e4c94e899d6a7889b8d869119e61bd49b93f71d64106912c95240a2ea798653a965b2f)))
(br 139
(br 103
(k 7 12 0x4ed4347d2f2272d27e97a3e44e5a34c53e469da5b0332efe9f08f9192d3796eb8b1a4ed3d4dc4096f2d2295d31b4b49c48a969d9a72dcb91356433a94b797aeca590393a5a4fd1f4b6e2254b52064ad15a249d37b0d1c56d2d819595168628b430bbadace770f)
(br 97
(k 6 10 0x40d075e4818f340cef5dd6c4b89348da65796a58d2b3ceb6c504bcb5e60a54bbacef95903207714acf34892b50d3b4b5771f0bb559733d1de2046ca5469b044693a4ab468a51572869274aec347)
(k 8 16 0x2bc8f1de4795e8b17e49d5e5f14a434d12e90275137a2c3c4f51f659a63bd5e34caf538cb2bcbb4784794e1cd1c2bcef09d1632cbf2311687a4c7aa2629dd66997681e88c4699453d57e1d50f22d767f15286adaaeb1ac48c5bcab22e7224ad374b6c24aee21d495515a34f25a2bcb96c9453d4a2a9497abc9bae63e57d2b49d2da38b99eda42fe5a0a52ac9c2ad14b96c87559d0fad8eb2e63e12753baca9629272e67ab32465d8934b6262ecb3778a28c5a5cad3723e478c54093b2d4f5e643d2727aaf14596a7e95bdc5dc1d9624caf334cb1775b0a7a5e812e656c51773d7596521ab5172aea1a20d0740a944093a9513a899d66688fa054a4ad15a6b7)))
(br 121
(br 104
(k 7 11 0x4ec9d95c8357c1d9466120477882705592b8cf3bd0649ebe7d12715875dcca32babe28ca941a3425b598fa761f56d09d57e6f599393b1ad7959d4389ad4348faac9a91f56db292744d3b5a9d46d447ea56d16a30a04d2634d4a74309b2813eab230dc1187735668a95)
(k 8 14 0x26f5d31eb596e43cb724ecf45d3c4bb0c53d5751e7a12e53c7c4394f4f51e5a29ecf9d875a1ea714ebf9b8c325c9e98a3e96a9f23eb39915869ea1b3c3e96a61abc30c81a2a6e8d8c315e51b151e30d56a793c0c29c564a353bac62ae66e47c9ba3e47ed6a726eb521ea3b0d4f9d85cd3d3b276c397c3467937ab9a64bd2724e8bae9272af3b27a8ba78bf57d3d4bd2718269ced6a33cb951c93cf493cbc2bd82698c134d6a2ce9f3b5392f2ea4195f2761bbc818cb9389f24eaf2be8fadcef24e0afa2add822dd8a2bceb6997e7dae8b72e4c52fcd313e5795d49d6e77a2e9e297454ec2e58b270c593dac18a57c7cefa285bb04cb3164f5d1727bab6286b3d14b3c6f22316c240ee34f53893a76e30817a94bb6adc49d6ec5276cb29e9db4c89afd6a29c81a5ca2d748f9465b89557c9caea972f1278fbbd872b))
(k 7 15 0x43cbb0b530d76a3bbc9dc34434a98793ea3cfcb292a5ab444ee0612f5acfa4c94ea7e449dd84a2b448994b97913a1a7a3bd039ddc53e27703206b52077912a5aa8ad1145b0d7440ec268d3e8e16b0d3442ce77035d8ef41c9da1a598eb20707b1a44838cd2774b49dde6887d5647a94a6717d67a0e9181d1c97895157034bd4e5b94b40d7e14f1f77cac699c6759456893d08f6795f3b818af95aed8723)))))
(br 168
(k 8 12 0x15920745061e04b99d8e5ac8bb40cefa2b3c4ed334ad86187455cc2c9d89fc7c53c8c394959da8b2b61b9c8d91f738e733e5e394cd1cb3b566473d1918f9434dea613b73aed4b95cb413a85ae63e9589bd66461f472d64ea28e72b0c91b6c4dd5f395720d33e91512acbce8a2241fd758fd656a25f1321697c6c6691a3a9ca5a866a7cbf29666ade164bd9f1f1ca5ac8e7a1b2564d93e9ca4a9595ac2c5a9b62dca3c7d1b67cbc449b2acbcc2067292b79a2972acc8e5ad1)
(k 8 11 0x8bc9c618792053a3442946c8cc88c34e91b2f10b9395b918e742ca3976c322d1430e2e2f2c39192f45c61af2c8c8dca199604bb93c2c4fd4b61c8eaa7508bcfcaf8f8af1caa1a7ec39182ee4687b0e5e39d0b45c42d2361b944fa8e5dd1473a175593a5429ce74be1e13781bcce78f82ad9e738ab61c0c61c1e46204cd234a19334794323d3ae50e5b7927b0a6e9513349cbb5c9819b859ccd3f49ec2a58bcf4b38b94fcd18fa9e2cf071529f9a31f1cb37bc93f346aa22f4f16723e2f070b38bcdec32d)))))))
(br 172
(br 133
(br 108
(br 138
(k 6 11 0x584a1c0c2e67633e87532c6978bfa1a8f0d20e1148998648974952361a3ce8745073c95274be1a4cc93d3e7f5503e91aa9206954793f55972173a7aec9f29ebf2dc598bba7b9e1b31)
(br 150
(k 8 14 0x155394666aaa29cb2728a72b0c7195af54c41e6619168a30cb92f2246c38d09bc4d1fa57288991761d144798648b952a27ea9dd443c3f9dcb98b937728bba9e944a9036d7a9744f9762ace354da2548b1977915c4a9a29556644951f41eaad12a84e9474ff16ccaa6d10e33eaa5ea1e499244ad1726d7291f0e654d555e6f665c4c346a73107ed88e2bc8a5b0f2298c352b950ba2a92259d172965dd4d3f7a8084baf5332645312461b954a8992445c9b4868f59ba55cbad26618699ace7e44c5dcc45dcec8b2645d8bb2792269b0e1a205132273b21a4096ec349e2e4359126f792969b88f99d85ca752a69f88f0fa5ca044b88f83a3e32e6e9517665aa62ea5)
(br 152
(k 7 12 0x2ab4b4cc49d33aaada3dd512fb831ecd392d9c49d564951e71d74689521a3253a9831edea48c48c7d274a8a952c0c918952963e938c19a725555a223f4b4cc79895aac9d67531275b4ab24e8f5d52a5d54a2eaaec7dea05cdd69f1f186a7c9eab3f12751c67d8c3aaee4a5d52b0d)
(br 134
(k 7 12 0x55d5d3063d92227d03b18e72ad0334e96296afd85912c781ababb3b1ca5d94b575579d9b1a7a8f2f0d32ec48d445dd5d722ed9a2ee4f370e52ee96a88bf246c628ecd44cb9abd0c3c93a20c9f2ecfa13ea3976453972a58ca8d1c5c986e50d330d4630d2644d164c914ba2ece546891b0c5dc9d2b45)
(k 8 13 0x186369373cacc60d571ecba8f157c0aa2c8d0c4cd3b59995aa87b55d1f7b0ea4195a28745c89454def22776f51469cdd724ed474dec3670e33ad744dd664dd1ea188fbd8a3dbca3d847b951c18f7ab9a737b397d1c675aeb44619764b8cb2ecd319669c7d3e4bca7ccd3b10f43678d32457e4dd3b0a5409caaea44879ca5dd5dcf030aea44d37993bbfac6287912aa47933d8aa2b9195aa91f617282e4da4ccdd4316e55dcf3b4cd664ec998cb9be0c9da4e659c75734da3532ba54ac672a5e58e762e56152d3b49e8e2e5452af53a1983334b92ba54a966f17)))))
(br 152
(br 92
(k 7 14 0x4ce7eb3266a7c844863e9db4471ade4984fb3e7673825968a8c7d2d0f22eed33b688cf1a6d11ceb3a993b39e1a3cc9f2ec679eca717687b4c96a46072521a819e628d3e6e490a3f9520686df522c52064088fa077d0bb9d9a456cb6422761aa521a11e4cafc698190d1a67715)
(br 76
(k 8 14 0x1e669c7d273dc69952598933d5b63d5a21a69f29e07371b651ca3c9e06688f724eeb1d6c51035ab3c759eec1346a64fc7ab6c60c0c75b466e8f0db27a92c0cb236c1a70f58e4a8fa4f03ae95d1a4f52d525549a2e31ee6991f22ab32a67e47c9296a4ac9d23818a968aac4b46da7c7aa2ab30ea46c0cb220675454da24a8aafccf548d691af51d5a29d14e679262de7612e549225a92b2737315495ce0cf30eea750755fad49535a1ee913ab165b0d)
(br 84
(k 8 18 0x40c29dce81a768fbac07d9298a5abdca7658a77391529e061e65db3d0f9da6c27cbb65a3e9dc4c65b2a1e8a73682190347d177d4a84d99715116952ea4447c51af91f2ed0f2459e4cde632cb72ee76a515d3e8914592349d13999274dd0d5391f1773b13ca72464a47cbb20d0f23e4f21aa707320d963dd2743f2a22c7d2ea456a4d09dbe8cd4684a60ca72289143d1f44d2a07b92a9190a3f7d10d1ef7d48a1e89e556a2babac7d2552e7427446d847bd4cab8a855696aedc55f2ae462fd5336c4eb464a3445f94f3f8fbd47a89d1269505b9b6158f27d16ad72a3cdc50e44a90e4d93c5ae649ba9c8a12295122b52e833cb248c94af99e9d85d48ad4a993a9bccd4b2d)
(br 52
(k 8 16 0x4544e9c6456e25914e3e8c55aa043a98a8a9b4538d35aa541cc8fa9a6e55d745f45d928e35a8b0e952552834e264893725197151c6b513aa54f873d842ad0699d4ce34588123c5aaac5b8b58f9951d59e9d4ac8471afa3dccb3d449efae709d38efb713189d4dce3af89516acb3d4ea22af512a3a94b2d67b6c7a8b53d6fa528bf47ce7186792a76924a8aa46e21d49d0cf21d6a52a043a93a528a5489673213a5dc951513a55ad4a59096914a6296a91176698c5488c322d3a2ad6b9915633d3b214a89fa4e73aac8f9ce93d4c39d569dcdebb030f52a633d57694857669840cdce324e67a42ab5ab444aa2a1e4a5698f713b5b94e5fd1ccc999248cf19cb73ca7d6a34cc324a81926bf4b8952d45f879659d496a4aa54e8659264fd3796afce70975fbdd230d)
(br 44
(k 8 14 0x14f25abf2b475cfca7b6ca3a4e73c0c5196ad10f51cc8f68aba2ccdb34457d3e6d8f568a046da3e7e3cd3b1cc6da3e07370974dd27678b332dce494751b4499f56e7b87d3444129e3ba7a7a9a2830d1658f733d67330cb67b6d020b55f9a28333a92ccc67b6d1f53133598933d5b61dc65a3ebf2b64229e3bb3c43a4ebf8199960cc344da23dc4f9673f186b5a66a7b6c49d9e49d7f0333249f0669adad1b791547c4569e8fb3c8fa0696c9c99bdea625ed116a68cfc6dd4c48d7e4fc0e6e9d166688e7819032089f23e65a7696c845757187a8e51d374fc0cd1ba8b522c69a5a97a2653a429f0c69d8ea529ea92c0c3ab450616aaab46be2e26325acf09e3d94e7514bb89a35f6db8c9697d5a92a18639d22b52e6a7a5493b3a22ca796a972a126f70f2a8adcc1b9c4fa9c53a464a32d4f1dc73afe2b0d)
(k 8 16 0x10d2c2a1e94a1a5eca90339f8ac52e6a1a5e23efeae881d1e1a43da240c90b9f8a62d735753d2772f50f4ab51ce4ccb52d2b99cea64fd032d2b9d4c81d851e24c59cec4bc0d3a2e29f16a53d1cf386c54869a239d534ed43908d1b497d54d37436ba27c71bcdad43493b472a5c44e9a6f358f4b25027a053723cfe266a9bdee232d26484d18fa775527665a3e36c40dd4a9a6e71d744594f0d628c1334618e46092e4e93c439ec61a449b9c686a9e4a16753484dbaa8819b75d0a77193b21344ba8911d64acac356a4d0e3618d12426d9d6aa30c970bf3aa74c1928833cc5192e7562827d1e7193b210c371a7a8109dcab443a947cac356a15a8132b0d52cb4a98c347ccf819b638c4f9666d914a99b681ae85aa04539165aa3c81a75a2f5))))))
(br 128
(k 8 17 0xcb50d331cb3b29e3ba0e81073a0d1313f4eca6a7a79a214a72ced3f3b97f0d28e9fa764eceba98d12fe1a8f25e1ca839db8c38d133ac872a8fa2d495489072fd4a9d093e553a47c5bd54ea23e619a6911a69717e9d2869daed2a4edca116489cb0d0fa811965fa754a6914a3a9434eefa4bd3b868cb47eaa3944ea944da269d986b518873b947510e89a7661ad49a1cee523e9d9d4a5349e4aa9532ace732d579f88123cab99a86979850a741a66afad465a94679cee59da2445e6e32d7514f615ac66997579389929cc397d149fa8a59cb3ae85f5dd3b26ca528a9b956cd143a2b0c55a6f139989b8cb5ad57a28e5b0d9c659cf55206659ce2af4538cb24cace4e49c7aaaf0f2ac3967614e97335eaab8c32fe07454de5e1569bd74930bf29ece59c0caa94a5ab2c93b9e473d)
(br 144
(br 143
(k 8 13 0x1c6872fa5cd7cf311254972ab0a55c8aa94a62ae4eb30e972d0c3868c33aefa30cb9718cd3acb9a38e3a7cbc38d5366957618a35c8c314a62ae468bae5f4324e5d448c1c69922539d6aa2a4c33ac34c9d2a18693869224a966a0d6a13b854b57528f075290d224a92e4aa9724d1732d62cfc60c7b29c91938a725da61ecd32457630d753a96d5d5854a853a248f54c9d2e45cdd55f528388b725ca744a0c52dd4a59a6c5973224d1beadf5f5a9532447195258d125ca7cc5d1d8b3b)
(br 161
(k 6 7 0xcd30d570b95f8b967c0c52951929d618a5fc9572e71172fe2661b2c58c52c0d9e2bed1136cf32dee2bea72d4529732538dcf3b)
(br 131
(k 7 10 0x13f29626bac9f8f2c32967298a4fc7752ae4998c39f8679c6b930e5b5712d45495122c52967e274a991254aae66cb2661c6b089651cb5d64bc9fd5c52cb57245c8761a4c2accd156b999955314a518aeb2e67ee7)
(k 8 15 0xadaad2d0bfa589355e9f2f29e2e65a2d4c3335961cf6753cb9abcfc39dc629cc334596b095d30c1b58bbeabe96a9c4a98ac2a2acbb385bb0cd1ad94b5cd5fa7cec5cd5b38d4f9782eee6ada9ecb156e74bc2ed732da3893986cb2a76705cb9ec2b7aa74f998c31ce9b048b3d375b103be9562e48926cd186983334e7b0852a1ab95869e0cfbeae5612aeb6a7186699e673acc27d5fb9971304abb3ab6a7b2c538c55b89f3cd4773b8e772512657cdb31493a2a54cfc2eca94e91e55ccd960cfb0aa74b22eb789134e962fd3330cb54b9533f968d310e47b2c49adcaf8c3344b59fa9ecf2e65c8cfb7aa6b0c5e7713))))
(k 7 10 0x2ad6f38c7b8b92af1671aa74320655aa7332ba4093a2050d66881e1481e55733711247c679a72539572207257187a99b1fa985cc952f48c5a9eb1f9bcf47a85c9322e5124aeb5ca1d79f51d990f29d08972ae72b2d)))))
(br 139
(br 108
(br 150
(k 7 13 0x16e56c8c9bccd3b13b48d76c313b599770f15e5d93b87b2c99a9625c255769c92e1ee96cf28ab78993787b4c92a1aa7899acc93b2d6ef70bcadd9653913494fa2ec8b2de3e2c24f6a6a2a04ab598e525438a04d123e49d399eb2ca7a3ebb4788faeca2a95139bbcc2969ca7abb919071733d4de662acb31669baee76e7)
(br 156
(k 8 14 0x8fa4aab275374344ea1bb11255bd5628659cf6a641c46afcad0952a4e52acba529068a41c3ba0e4186e4432ca2b3ce757a4e595255159a13a86c944aa1b45619c4b2981c29476761a0ee5f9f4adae8c8d74a1b0a1167b714368a6150d8a836a75ca275634dc5d0379dd4fae9f4c2aba8d52ae44f5ca6b4711325d0c3ce9d64a50d371722e8c338c9475b287113d4dd6e8d5968ad120e2cd73898e72ce7a44cb2c1c59cf64616772cf50d939a56147ba8e9eeb47529452f0a68953659294319e73ad6bb22652d2c57b2e6f61)
(br 158
(k 8 14 0x1a6e551ca294a93a4a97da4599de4ce0e294af69c8c99a7f37137358b9a195b4ed670f19a47ca52bda63352729caf21e5794e8f65889d0c4b95f1f23d7622c9d24ec1156adcfd66f314a1168f72a8e5d865a3c9dacca993a5cb3e1e32cbb0bb47a2659a3e97095a1a3eaf2b655a9de61ac89d0c245569d9771f69891aee0ec31de4ce0e177136993713b7959c459965dc7c45acc689028f79adc2ceb630d164fd4340c72ccd5630c8795ab39d86b12541a0e5fd0d1f172b320699cdd76e7)
(k 8 14 0x9baec91a6ee517e83a54b3a861e791606b6b0c544e95a3cc7d1e6cd2b72a6a50d1e6b1a042e50248932e516e79aa4ba20eb0a055d2a54a1e6ab0f3b3af2bb29456de669d2d4f978d133ce51cb452c640aba728c333da2a2ae473c3439cc3878e75cd0f34de656dcb53a18516d291aecad1a65b987632b6e59d861abf9510272ac2c0974ae952a519e58696b9cec65a1abcc9c346a743a38cd166b929487b3c2ede6658af295a653adc57606a5b9e6f25))))
(br 156
(br 92
(k 8 14 0x3148f98949d1c2ee3e314cd57c8c5159ae70fa47e8e27646c31d634ceb578af3aeae8fadc7b8f751caec7d9a1e74747cf73e93b39d5a2643693a458a84ed1cf772eb4229a247e423345db0c189568a15e30d76b8c7c4d97655bdc699ee79d1c9b96622cf64a0faaf1855c50d579a44b9358a15e73a244ba6e997297439d1fcc91f909a21d6b723ec311f619ce47d6e55a28af43c2bd9f070c38fc0ce71ce5bbde4a20657c8c6f10d49b0cc0ade2a8d33268a7ab085b7331f8a9874dc66e059d26e4df02b0e147b9e61ab443dd5a48d534df635d9287588a3e9b43694b4df024dec3852e64f6469b95348d37d8d758a266a713aef1871341d4316f3772d9433d378fa06599d634dca21d375952d1c45f99e692352e30c8696692a6c699866b1ec69ced3a0b290a1acf17ef330d76a5)
(br 104
(k 8 13 0x33cccac2c3196f30952d6aa72a4a49cc32bc59e7aebb08b0b0cf3a9a3c5aaaa728c39288d103168fa792a6c20e25fa4ec33cea69d2aa235ca2747d5a8c33364a335552545793ae52df2524b534c8f315edb448b54ec49d3b2533552ab1ca53d5e0eb552d455c959a36dd73719a32c8f5b90332db60c5816189b19adb24e47adc33499558e61c53a274cd18899c0b0d1a4042bdb648d865bcf4c395e7bd849bb96cb450aa9cb7325dee30d5511b452d63e675852d4e55168f0d)
(br 144
(k 7 12 0x454e520e32c8a3e96b551e7251ca3ae2a2bccb39eaa6164b612aaaea4a4951f530c5ae8e732d9a2dd4f3355e47d4775cdc65a066d9e654e7675a4e0fa5ad556d576021d48d18a3364a2d07d2d6ab99388839d7151335799673d54a3c96c2ab1ca8a838e764a1b667a3e7536292a36aa9d)
(k 8 17 0x25d654548a91f530a55792e294e74517737115468ea52a7411aafa2a6e18a61abc3eb34bb55861c553a6d0c5a98c5b0a6e11e3895ac33345d11e4ea6ea5a289bd14c5e691531532187614dcb193a9b9656b852a64c89916515b29372747d5296126e595aeb42ecb52e8d32bd1a52b5a950bb2dcc339cee4699e2a6f311adb978e7938e72be6f0d1a650d4f6198a26eaf2dcc529ec34c903186e75ab9489ae6b4aa6728e5268cd254e518b5a137e2b146daae81a76e53a8669372a8db4ad141ceaf9bb951a23e4f6deab54d45145578f366cdecb5d))))
(br 144
(br 92
(k 8 14 0x2ab3319accaa67391f61d0ca18b7a5a9f2f1ce5bcdc5685b9b47d2b64a1f58a7293b4fe2a2769bc947a98b5d2769fc548bad0d11c8c5408999ef2f54de673915334c52747d5b866cbc1c9035339c456f639a9ec3136a59d69dadc8a0fa1bd228f13a2aa9139586455e67b2aa27c7d92a2a629c42b9518a9689bea44926f671ea62b3461a5eb7aa85dc7d5b3dc79d1e4a5d0ad15a41bd6aa34ce73de4a5552320e75b0cb78aa345f91f188d339445a76bb3493723e9bdb46993a5dc6472d865a1476153abb929531ee973ac9d8f724aeebaa5)
(br 155
(k 8 15 0x14b4fc6096d5faec4da8eadb2c5f92f1314eeb266778f524d2ecd0afaa8f5316ba296770cbaa94a8d396662264899abb25ca73bcbf0773951e558e591a9e2ad6a65abe8e2bca50af2957769176a3a4a3aeaa8d276e5adb6c32caeaec629965dbac54c8daab36663353b3ae3ee71de2ec72abdb619733758ad0af4edb7014cd1f398eb56d334051f4085fa5c5794a54d1f405336b475294d28caec4cd76a94eadc4b93358d7625ccb2df2d47e262c6bb34e764fd1f4ece766835aaaa1b6d0739d5ecf)
(br 169
(k 8 15 0x6b4751ea80a4aa52328d20e818c132dce276f7166eb5b9432ab3f52de62d27ea5a5a918b332dce32ceb40c9fc1d864b55552de644d075b92449d23a18659d7554b5239f883d552399e644feaa4fc4fcaf65ccd3b35861cfd3b3e96d45555a1892b9ceb59d842ed2e584a92eccd67a0e32c65b3dee7590120c32cba47d2552a44e57390351d4b23f3319657cfde68f14a8989f7a99a699ee838f7232eb5b84788f4bc0d073ad8632c8f976599a697266b73dde623ec323ebb12e549d65dacc8f9eecb73a0425e06839d644c96a46a5c0c61a8697c1d9e206cf30c67a3c939d6c114f50f26b3a4a29676cb738228e47aa4a228ea812ea96a4aa57988c9b49fa76af4cd075ba7450d138193b7ba0e2270315599a7f073ac4ee06839d719618adccd4b10392d0d3f7991f41c8fd2d3b20f3f50dceab)
(br 176
(k 8 17 0x32c1cf55609ca1ea61d5483c568f3311a7299e91a4f430cfa5cb41caaf6d9e675cfc5ceea52e4a176cf96cec9d9132bc73ceca53b95f52d556b46d9d4a5939550db2dd233a94a8f6784ba061eb55a5ccc56dea89a0f3f175457262bd033aacf4317591cec2959f2d3c82cedaf5277754963222a92e548d2869dada96a4aa554a7452d3b4fcee44d259389f9ac8f29743679251b7131cf3b3ad124ec67cb49ddb4a3c96321cf27276cf0ce48a3552ab0c31cf4b99927a1a7662483a32c3266e79f869860bd4e73ca3254afe3520650dcf270d32ed86898c17a9dc2ed864962625deacf18a679a644b94ba40c67bd4baa4b19224ea50c659cf3f4ec50cd27adb43b99e72cb525528f511254c54659cf554951a81)
(k 8 12 0x182728c13965e186cf96d2c196c3aaa328994f2bcc396a4f470ef3ad6e44cef3dd9e56d4f44db627d0158dcf3b2325b491898f38fa0f3f0cf2dcc13952d4be962268cccd27a39bf2dc83a328fdd52d18667db467a448fc567e4b48f9017aaea72db48fc54e08e268903ceaeb259da744699e728c3334eb978e5968aa8cd97a4a91b3cadb968633ce54cc75cb68e3367e176569c467c04d115b6d9ce891de6d9cf192a6764652d24b27107979134965b4b2b6928b6b6cc389a3f3b09ddb49189a0e8fcfedeab)))))
(br 128
(br 158
(k 8 16 0xd32bc478cb1c55b2953b0f1ea5799b3f1962bcbbb3a2643cbbbf96f5588f2cea75d2aa5990755d1e2ce59e4c6d98673d0c73dae8a2ce59c0cd32dcf339c69226c21968f59cb5d54b3a9853d9d551cf431e673a3cb355ccc7393a3cce7558cf19657bcca1b9e8a2cf033cce7b0c9c89a0e13eb34e93f2ceaa9676f558afaaa4898240ed2db157afaaaf333c276c333ca7a19665f8a52becee7a28e73cea72f0d3679766689995d4fd0fc5b6ccf39d1e2eca519e69abc7991e53b36ce4fd33aa8cd2956737)
(k 8 16 0x18947d4d711b454e4e8108152a744fe4e9bd8447956614d19bac21e49140d944e88148953b4db49993f5bd560cd91cfd274cea60b7578a77a96a2d2066f5d13a12277868d2434f22050d4493b2bc97a66c31cf27229692448693a592a6b0a1a4e9e4891487ad4c799e473a256a1a647d4c9d0da4aaad0d4cc542451a43c559776756ea69f96747e765fd5b59e4e5a473a34cf2249f9b893da44dd4a62a444e92249ed3854092711f951748d23e93da4938ba52a452a334972745526f6968846ccd272cb37ae82eb2a39ca1b0cb746aa7331762feaa30ccfa1879b34afb3cbcadc9e2a2863cecf2f1cf271a6286af6d93b2bd9e73cde1b45))
(br 96
(k 8 14 0x3cc6d9ce2dce7a9a3c614da4feba5495db7845bcea6ab2ca4693d115a11ea5ad7462aa45b371b67392d2258527f5d2a4ae9536f5587995a5dbacf516f139b8a3a1ec32fe5da8e87adc50eea9eb0a64cb7ae952f3a9a0439c93adede25ce728e40bcc5da1e798eab7a99852a66e9d1d669aae49d4e2748d174aa2364a49d8a25dea1272c88a44e5425d27408e65d2352a2ac93a04d48aa62862dc85d334c5257820f3a9d0e54c8a370a27cbb43c40bcc799b7475491f19673e54a3a347a92762d96bb450969d4968f47aa4a3aab479a8e7b98a792250221eb1dd54502ecb4f5baa8b5b51d2a2543d6370a0ee46e355361)
(br 84
(k 7 13 0x65ae29f22665a07472764a96a92a5ebb1965d9670f0a558d2224ecb4f820676cb8788119c51502cb5db9c62902245562ecab19e46a3ec211e40aed0f9b8bb17668ac3471230fa2b6c87a6ea2875a7d0f28abb478bb3ae1a33c899d67ab2d0227d0f4eadc478a396f535849d2bc5290f4955f4544d7e24ea9ccd1f2e2b0d1d966885792dde93e35a2ca2d9c40c958af3)
(br 72
(k 8 14 0x18af305a5c8caa948da2d74528ba296ba4ea548f9ef0d1024a8752d495163ae92a8f0f396925deb0a58eba81a989296b5d254a9a0556575722ec6294b8514b5d17623d5e95a2879c7c32d775b3de1b9116a92816a3cab0bb34d86899d68117681a969da98baa4a8f24aab24a9db79724b53b86dc4928c3a1e1870fbae94a2a4b950c5baa4b711655a8a39a5655298b8540879c94a1966b89d4c5368a29632e8c53a8f343d4b331169d8bb3a8cf87d6ca2d1d2a3dcc551e1b61)
(k 8 14 0x4dd5e4359a2d15f612743aeea15f1f8693a9521a156ba2bc9d4ad14a2a6e479724ec94b7a3e4a9372e545aebd455ac22649519a898693ab522613f0349c61a5dd639ccf18665c3c47972ad1a2b8d1d9a1e69b8d1a29cc4dd45ae8b268a3cb90f35298b0d57849561a995da29cc4195a515e687ae462c3447d0332d4a5d4ea62a05a6075d4d375b99e8f08fb8d8450c8f316c224ea63ae6e812b632e8f0d5a82cad45ad94e28f75964a5a9144b6e224a96dc4b22ea96dc5025161aa50cb87a3468ae232c4f34d02869d53a7913d9294a4ed3f16b3d5582d2049da8e9faac9d94a7aae4929eab2a76de23f5d24ad2aea4ab5ba12ca9292a5ab466e23ead25abb12f7bbccb79ee3ceb70f58c96d1ea629cd317669e44bab8a2ec7a4ea5465a068f91f51f2a46879276cad121eca91fc8e149e9ee8f91fc8d768b69))))))))
(br 151
(br 115
(br 108
(k 6 9 0x12524b07123728912ee4a4b5314ac34556629c8a79e90d39453aaeb392c3c495390af5dced23868579c486cc6a61c457e468a644712069dcc55715)
(br 156
(k 6 10 0x199156ccb6cc2acc47da361ad6a7c34e521a87ae416d86ee62a8fa1f3114ea7861c56aa09a5d629ca394c28c54a61461aba99df45d2956b21)
(br 152
(k 8 16 0x55c911e6a755481a1f250de9294ee50479377d1752253d373beae53ad42fd5e5a9823044a9cc57c34579cb4f18af721eb518a5f982451325390f5a8b72a2553f3bc8aa4b033942fd5e48c34ba22ac326436d5ea715f251154897687ad6fa1c65d936cf1c75f1773b14e92bcd4a690bec0d6a55d03928a8c0e468f9a58c854b8e1f9d0f34d8b94655653cb57588adb45a9cb3d29f55494ba2d4579cac52fc579d6c124aaab824a915cc895869ca5d0bb9d8b5819d62dca9532ad0d21f2555460a54e54691f2e653abaa7c5453b14a7d54a39038097687ad525beee427ea755e320eb4091f53152599deab8aa1ef5)
(br 128
(k 7 12 0x24f43122abd2d3b0e3aaa86254b38fccc6193ba989571a6f4f2965da7652d3b26cf215ecf2fd12b51ea579039da9c30ceb8facea789d2ac81434db2ceab150a56198a2049d4a92343db61b6a9cec53d0d3714f3f59c64aaa3e11f48b0ca786d1487a46b3a8629d1948c99c3db67289d25c61ccc9929d673d)
(k 8 13 0x914ca76b7a3c4894ee315a5dcdcab09779937b197630e1e43db6b31464b84e9733322b635d85ca76bb25eae23cb393bbc919d614ee32adb651cad7789143cad59cfc30e76a78916286194e9152853aa452a452b0d107b3a3ea1915aa8511d6832ae30ca741aaccfa385a8b44aa4b7d0c192a3441d1947946a50eb4a98a30ca75291f5ad8c7599e2d557470eb838db3ac898ad55224cc86a3e2450da1aaac322a48c94a5871226764dad4a593630cc19da9c4358666a95e630c464911a5862bd3b49cfa950c386a0e13b1947d07348c396a942ae2a28c5d454a5488f75c547abc9454a068aad57651c53c1dcb21)))))
(br 121
(br 108
(k 6 12 0x57d66698a7559314f5395dc7c5e6eaaaaba26f675742ccf6489a75392a5a26459c9533166c326ea79ea730f17658cbd937272773f67861a5c8f8795f1317257533a28ab516061a6ef172b3a9a7f15)
(br 156
(k 7 13 0x2fe624dd72a713b1f6264ed36555455c99a43d0d2db13d890d44f46d10c539662aa8b98993b8f91338c5cafcef21aa7d192d47da2c31038fccc2aceb2ee3e1769dc7e1a14ab989a1f5d10d8fa2633ca32747bd4c34ae62b4f)
(br 128
(k 6 14 0x4cd4f0f555495688af2fc4ecaf6797e8919e5f9e56a50cbf276af618c349c86a6f3b53c845a94e6194f6d9a2344db2cea7191322fd864dcab4354f310c386d1468986a7a673d)
(br 144
(k 8 13 0xae9f4d129cc315b9d95f2524a3e8af53986f507338cab619023444bb0d3a9512730d024ead461972274b9348812765aa517e618f532a3bad251e2d6f55892cccb530c9996aab1876f4e8af0fb5d4ccc32864d97eb5a99331f4a730d731514a25abb122af17e4db4c26da6451a65f9f64a0894654a579373b5a8b92769b688b909b699a33b53853ced2d05d296769fabd870d1a62e45aa66bb2cc5ca1ac37791f2cc5a9a343678d1494b530ca1ccd7e51c4dd0cbf57851ae4ab4dd4f03)
(br 152
(k 8 16 0x40c75c7c3de7644eae2549d5784ec553d8195d8f95520725394c51687bced5740c86b3e4da06af47c8b95132255a22e4e3435863450d539032be4a5d1a2728af2461a2be8e1a253cec53abdb647e467510d61a4a53a94ae9a22447986886a64a730d8a23e579ec81a44a7928c329dcaaa934a99323bcb3435863bd0da790d538575864c94ea7c552a54ce35f5712049ba550d628c329dcaaa834efa3ad75c923f69103cad464bb913f5761e8f9635755192aaa654879d5ca47d2a4944bb0c7295ea752e748f8e34de1e2ceabd4e2a54e32f5)
(k 7 13 0x44d0329cd326e919578995787cf487a272d15db28ea52847d4caeb8d370b557a4eab16838ca7331ea9929efa14f3b4b4f54089929c9da5a8f9eb535989d9d49dad45f49db4952956895124f3b176e324e9ea96ab08152ae425cd39da3e7ad4c34e765ccddde14a57cec6294ab912d48b0e1b19))))))
(br 109
(br 156
(k 6 10 0x44d0322686a1f6b1cb5d53c4ecab9990315e83a1f3b6194e5ad4f15ebf31412aaf89a1ec34cc0421e47abd3bb290f436aa57d3b15e552568a44d0f4356ad12ae57a764de0721)
(br 128
(k 7 12 0x11343c344a74b976176af91861a5c9383853abcc32fab6bd49994ea531607210ca9334750d865389d2ad5399c542ad375790f9dc644feaa4cca7b3a8643d1386d14689862453230ca78aa3213729ece98c0e464ec990624c98248e54d115e9dcce1f3d)
(br 144
(k 7 10 0xaf3bc96bac93a46e30af7b9d71515e244a526e762ecc548dc64eddf0d09d4dcb899f532adea96c1c14f5138c4b94e83dc49296a53d8d3e41c8adfd634890738d375d829cb59b9c6b8956af286a7b3e8f03)
(k 8 15 0x44c5dc0cafa6e91a1f3d22687acb2d0f53a915314f5b28f5528f5614a9574ae94e689852a55d346a68f16a688d33acf741ede2bd2d3d6a6ab1ea3dada2d499488af53b8c7a87ad470a6895337168a18cf2aeca44ee6af0f254aa2f520e4fdde93a1f3bbe8b743c5f4a5b89a269226879dc43e76932766795668875296e254cb43c986f540915276579e49da5a57a461b1922a187474f55f2661e89871a6f0f0999e9712ac99a3a6f1309987a4eae26f1343c44cf78adcc5753d496268a93753e1b575790d3dc5b8d34fd5757c4c5bab659a6f0f9d89f23c2d68ea1a9e71a6eaf22ab89564f4e34cafcb9a7a6890f49d2571a862457ea7b3c8a93791a9e0614f191ee81c55eb31))))
(br 97
(br 103
(k 7 16 0x2faa9c650d09cc35a71329e4e5018990d514a2a1a7bb582367a98a429151c9e93da8ce49cc05564e52d2428fcc52553e960d1b3c4c86d3e7615e4892a4b90f1f1564e973132ea44ebe99a3d77030ab56d3b57b8c5c943409c6819317289b52d3b5989b2ed3b86c3c4ed014e6064952d0ab4ed8554eaaa2ce5a225aa2b65398685d95703146f54b64307)
(k 8 14 0x10f2bcd317f031035fbac81bbcb5ab640d365dc1c818bb719d67795b2ee0f5f10390891305011cb21348e324268a74f238e724363238db220eb7a750d1d65db8ebe752b6a5881abd075d9d617703296e33aefa10781a3c909ca9d2070d17675b8cea09b031d71f10790bd4819c6d9469452066ca7481ae447d07819b37d0e620f034786cc0d3a86883aed0f719d4819ea6ca36e240c52e066b2eca29c6ebafa1c1dd3f71a067586c8714ec0d7e40d4e1729cc0dde2e5190c547d3d81ce60eab15b5788fa8dde698d923f3927b0124abacc60640dd699))
(br 90
(k 7 12 0x96c3486c7c8f9ea2ed0d9dbbcf71c6699770f09fcee628096d1eda31333258ed24883de6491227693487b21f4b4ecf24fd521754748d325a4912969d9e4991573d809154f56b5754f156436d6a7c0457b467217e93a44cd28ef513955a76af09da59769da964303)
(k 8 16 0x53d2d5dc0d1922a8993b81cc4a9903aeb642ee063bcad2ed478c8b99c90744d036cccc878939a73b77a1a9fa724e4aaa7296ccd4f15228fa16461a1d4a5aec95b215e6c8d315206953143c952349b2a514657bd440d028690d40d532510d81d3e62809f428e466990d3949521eb38984acf525818e5644712e6723d4952cc969eb3f436324fc71c34574a5d3e2a9298a7a8af4ac0e62206a32bd7953e0299276999c608357b9493a54f5136999c62ee064fcc9331334b8f5519662557627c55ce4a9839df1338c258fa4957228dea20d5f033d89395ee51b29da067512d8992381a54f5b693315ee31255c9eb03abb4448e1a435c6242d38393f28c9fb4c9dace1e14638c8d17481b59ec38cb63dd2c334e693aac8087ac850fb89012437d1ea5d4f8f54092152cee06a7))))))
(br 157
(br 115
(br 108
(k 6 12 0x12d246e51af2455793a3e91c945da3e93a545bd5b9289b24b4f4f647032724365a2af0d3964a8fc1c2e51f989539e95396c3c12a4164531618b35d84d91e55cc6061c531a98812ae7f15)
(br 156
(k 6 11 0x1a361957b5aba87c9c3953a71c8c9fc7c818a7937038aa1e8fcc48f95b48e0648d1f83a1eb930e5594a5a98a728a7069c2a94b53163e2d4c539602176b5316065b5035f56f54e2b21)
(br 144
(k 8 14 0x15128ea8ad4c511a5f56a62dd4a3b9434956f7143a39ee51c5d922b53149571c9c27f062eeda18a59224b94894f1f1de5399651cbb28e23c9d2e666a5176953164650cb326695143a3a94a3b164e5b4a7186a794e9529e6184ecccc34894ea53163f19061a94c50f2b5c291f29cc595e47ebeb52ce98a3f33be96f52cbb1ee79ccd2716a62c7eda19e60a54c51123cb5a4c6fab5aec048ca62928496e72748d66225735bc28ee6ab1ea9d2feb9d4e3e2eceb4cd23b382cc8d91c349d54e9f1515e5399e53d865b461d5c9118227cbaa7629514cd0109b2ce9e9be0ca7d5ca7a6661aba9115ea75296f13e5d9e733928e309b3c913011c6a794f3309ba875d4b522ab8c153d1d6a2acb314e4d96627d47b793aa9d3e2b03)
(br 152
(k 7 11 0x59d5d2ea92d853724a529cab915e4a96a30dca1ee91b95759689192c3414f952af7534abaa54a88a9d2aeaa5818a52e3753d6471909b11e55a9ca9ee607151deae8a52d4e58692d23d0d21b3fb09730f0e317271acca99f9df1f)
(k 8 16 0xb949c27d3a28c9d4092a53d52a524ac114ac4a8ecd1562dac659a6ec531662ace2bd5fad8952c371a7b0cb8a666190f2a571a791f1870f59d4c51495455966698a4c98951d2d47c819464ba1f6b5394513a66d444a8b352a4586254b2a94c5a7c341c5634de065bc9f53caf918af9394f2ce1edb2da48aae4c94e3d4679ea57a54a5998cd2ec57953a294b27618b348d37a7985182815c64aef23e315322b4b1a8e56d9cb68c5abd84b195b5b9992347c1ce8a7197255ccd4e11f48d8ca8ac34743cad6192347cbfa7c2ce668fc3cada7cfc5ad4f86aa622a952949bb1459d4c9bb6cb6cfe321b6599024ac65371034fed699abb2747e8a465370b3819cb2349e7b01)))))
(br 109
(k 8 16 0x28a7acb481a2640c96d85534369e28f139fa6e0d32bd9aa58eb2bd53232664b95313778a3ae3a5147969c454e9675cdc92ad66898f47abe77a7f6383850cb3c6aecad1df631c662966a1bcca1d1e4e1539be2c9bc342465a9ba3c479a2a7986b387c6429f1910faecf6461670f99c042474f29f478193f89a6e54cbac8d0d1766995dd2a4aaac4dde455ee5d51526668a9f7d1a25ed5db7a3c4b4f28c952206792a53a254a547d842456a256ea5762a72c3481abb3787cc4aea6640cf73bcaac3e621ee99913a3869e16b72511349cea5ad9486a1f5524f4568ce48989b9c7230d39ba8e2d67f13286ad957a7c0d9e5b462d743aca5aeade26d2e5dc35157b852c8c91c344b96e1a655df499aa35fabc4dde38cef15e77d6c40d9e779034651557d0c8a8ee65acc9b89ac0b164f21)
(br 121
(br 147
(k 7 12 0x4b503454a997292a8681c853915d5a94a8aa8a47e729ec046585ca9cc38f8b0b0ece33cafa18c35988f4dcb350e062dea2d9da213acf186af40cd11863b996b3a986195f6719e5395e515871f2cddf19)
(br 123
(k 6 8 0x11f404a7aba53cc44e5318f8b55b55789b442af392bb3189a1ee525a34ccb8fcfc678a58f88b29448c9454ad6268088b494b529e2b21)
(br 135
(k 7 12 0x1a6abcb42d465dad4f25ac3868c3778ef2ea75254b56893755ea719068c7d339e8e54fc9bd4e5ad9206689553957d5c96b27f33b097512257773153961a4355d9bcc4515a229ebec5555989452957339)
(k 8 14 0x16b21394d15751323333246ad961a1c0c689ca52e26998b910f0d22a21cf55391948e8e276ce8f23292d0c43923ab8e5b3ace074f22a90868abb3116b214549189cfc55e1a8990d40490b4ca31662ec97a5c4d9f3713798a724948f274b917659cde422b691c842be4731868b7aec4bd2d3f263578995b4c52516737296abc4c579a723262b3a8a2dea62bdc61ad3159d3a5c8d130d1f338cbbc2a6322cea6146999d67b34ca7689695fca316a998b7b7a74b7946699d73715e89b8c5be2a52ae44b99e34d6e59cb757d4e4219b214047795e2bedebb14e5d85ad1ca757d8c30cb35393eeb23246456e4a3a92a7712e5396a89909a218668a5cb71a2a79cb4e1a16990db46caaa91c54909b291a445ba8e20d5b4bb4e7f1f))))
(k 8 14 0x40c2755e5ca1e1cb6d89a062d4e54b53d516a2d127e778b920ebfa7ca7d1c47966bb81c649e8e54360e4fe26779ee4356781b6471ad6aea2a40e3240e7b010aec3d258690f728f7778ef122698a353aaf4f81cc434c9b8b529e7eaf27f27719de3bc2ccbbb7957b09734f819157bc841012ed1e59d3e064fe3e2bd1914f0d3ac5795b53c0e4e2bd0d29f030d3a599b190f64cd3f3acafb6adc9c93981d9c75982699194355ea723327779431ca8b2cd3f34c4f54e59c0c29e629cbbe1e51455e7296d9cef1b30d0af5d9a2809b25858b2c25cd9cc59cc0e0ec3))))
(br 145
(br 97
(br 85
(k 7 12 0x53c0c8683bd1c87818e3679033ad7e1230353c7c4349cc855e538af27abf29e0675c9c8ca264645f94f3d819d73f0a3c652112272cc53981853a7b194e49ccc63e46490ce498a728cc9d5eef0a2a7b03434ef8c88c9733350e4254c992e4ef1730318aaac867307)
(br 76
(k 7 15 0x1254f52d086a46c638c9d244a2d44c1a389d56c648c8b7a3c93b8c3aa767b010af718e3a28754e8e31ca9d808c5454e55cce443d1321ea39230309eaba96ad4f54960753478db2ccd1718db2ccb88db033453a495722e681a5b754961b3121e81a0ea28b340d3a22a4ab9d0740e1a435c6d9)
(br 103
(k 8 14 0x2f2b3a3f3d12d9facce527e23565a2c344e9254f51f3bcb35cce492a7a9694539483db492a868fd5ca79c8abc9545a8b4438e7211f03344b39ec0413a8f2e477204951ce8fbbcb3488812ba2d502ef2ccd13c8ad19a81a9747206bba8c64274b95746296aba8a77aa4a8111e4ea560621ee37284793a5cc0d1f778f5494b8af755688a7e648c973512ead986cc449d3f28d164da9650d764cc89cfdea454b528d9653ce317707ab89d1274e49145b8d5e28e5dccca3977310c598ce60644c792e65b21)
(br 67
(k 8 15 0x758928f125819de72a754523241db30d2723ba7a939cae31de719a681ae44656a4b5ea365398a9034364a2747972eb49f8b949e862e52798892a7462ae4e39c881ce68b7d11f778bf49c4091eef27296c7e062067abbd2747dd64850d8392124b0d2cce5719d498a023c8af1cc9d9c9255ca32494e5269014e4b9c0931465ea435b28d16a365ea4fd0f7291992a2a1d68f38c819ca71a750d1ca9cd1447e72b9e2862d2c90afe51973434fd4524a2e63e83ce6fa40c81cfc7589d819c71f1393660671c3c9cc1cea4e5190f29c9b28ca748fa1e839cc8cb8c8cc34b946dc481903a5ab640ce345903659035d91f49dd64c487a0f394fc81c9efa40c47d84939ca9d1032c9b28cc34869cae33a91f36472a7ef511947a1a5cc0d1b5f)
(k 8 15 0x19929f6d55d1513d496064863286a948ca1a23d0d8aa344f6326884952272c0cf598a72ef147615753d495316328984793b194e4d98acfc5b9035f931173397790d73c7c6885a9ca791ce919893d4b5156c84aa8ad1364a2ae6730f1764e4e3514e628cc12ed1e5ca1b072068690338d139f823e0671abc4f54581afe4e59d5749c23ec271a8aaf1a6b7879391196055e7a9198f93981d1c579ea8fadc81d9dde4344e6068f20693afcef83d7c21ec19893f41e429c8ef47c8fa44c140483c8487a43393482049d81bbc718d1578812760696c3c68c7c4b643073c8a3c0cf513a71cfc869c71f27aa1c1e3238c9cc0d076c9312070134440dde4c61e8fa4e8392741ede9d0d14fe1e43cbf81a0e3d50377d849893134a326cc34124c109260922690a787a267998a722ee326cb8ebe75)))))
(br 115
(br 76
(k 6 13 0x334c113d4793b151b7250f26087d2748d54bd45c8a93064e75b1460a548ca7b01173391156691593b6481a1a5c862a4b0d2e887b6c7592a5aa4b0d24ea5a72aeb4aba92a5aa4b03be8953d51b31)
(br 67
(k 7 12 0x10f49d032729892711db432d4ab291a9113f9bd5c9ca7b151039ba8a515318690d7188ab650148462cc5393ed7490a1a8190d2732140d3fc392140ef22630d2732140ebaa716681936ad99622b2118aaacc52d3e8cb53919233374f52d1c63161b3145d3c40c81b34a52bdb28c8a5aaf0d1b2adc0e632512d50e424867212586a077d29662b5)
(br 103
(k 7 11 0x13766972a7a4ed912786845c9dde4f54728f45818a75c5472b67f1927a9395f0105d9be9e274bb28ca793652c9c71abc26e8f9993fa7abacd45927334af5a8a32bd4f210795a94e8fa1e14a4a98a8b29c59d4cef8c96154cb981857b14b516ae54961b31)
(br 121
(k 6 13 0x2870d17e60c0d011d6938b95f85ac9d9666c8429eae93c2cd8a4a9ca9126f57458c53d555152a53e857c34ef254a53d5555390d40e4b312068aa03390a781a2ad9)
(k 8 14 0x25b4f57525136579ea75a8c80cf45ac9ce50d91c94eb91764cd4e40d3140519a79395a8e5929744c69e928a2d746a1cc9b2bceb519ca4957253cb593df449e32495156cd94279228a9153e921465161f48bae8bb2ce664e519928cd53a34728cd3d4eb2788f274e32e50db68f52d52524b7f394b9ab8f58a872a2d252d47a9f475b32254e53d6da3d5255fcb9396ae2750d8a9175a2e5434f45ccfd0121a7295238d0d48cc5390cb4793a86c84d9528e30e671a1a8b233252726c9727d468aea2c7d29c9cc94b514f5155e1cce343545669ea23c9d43545759723d4eb18a729eb991ca7adb486972a74575a451d6669724cd795391fae8a1c64aacc69e0f254cc5395aa4b7d0cd99847b349e489813d4d98a8cd53a34c771)))))
(br 109
(k 8 15 0x10f51483c9c93a6e83c4c90a722c71353d9e28b19455ee4e45d6c286cc61e1d6a2c650d28b139b8d111368ce486a268ac87022a2d115d9c90f9ec0439a4a8a96a7994567915494b555c66ca24ad122629ee387cc4868e589a2b21ababc9385964f19435c653d3715f3f0af1fd6aa7c9e262033916e4e68eab8cd55ece86abb31878a349e0ecb15e28eab94f31a789cbac7995627d33315166e29ea2afe7e4e4396ce53e8e586af318793d5160e2ad0d14ec559c5a94a62c85392fa52855a9cbf6294fba9cb3193c0c41d819e83454f29d1e3eaab3716aa7d0ca7a268acfe423dc3c952a9a9f370813c953450cd2edef4316a2bd7e5754f669973f8c8ba87b29ca91ee79aec644055b9bc0e62f514f939278187526c53e1a71abe1e8990f29e87a4f0344d4a6894f4fcf741e4215e75b46732d)
(br 103
(br 144
(k 7 11 0x12745b8d0717265d5c7ba96ab8bb28e6e988f717651c1d15998459a29d2d4a33367ef520e7987bd0caecdd33c08f33dd077a90d14ef30d6a3c1cf7ababc29eb6a78d152d512bb4f9885dd3e662e67303054d1d4b838a3d3e072d)
(br 152
(k 7 10 0x15d44e4aaab44ef057aaee387b94968ef15e96b8c4ac3eea16357d44a93664a4b4d91e6af72c34a78aed3eaea394f9398b21ca3aa7272b65d4835da974fcb8b5314a7a8ea8dd454d02f52a6e53c8b0cf52d2a3795ad2516f53ace93d76c653d672a232e9ea70cb29d5ea7d1cbac9efb03)
(k 8 14 0xb5abb3f2d6999ad33e35dc64a496bb03266ae8e51ca77d4c9ca8b03928b92ac2e5df5328a2cd7255cfc92a9f038a92754c2662687b953f2f21565c9aece2e63e172a7a9d2759c0e7a515534fe5a4945ca2646acb452272d86b6410640e0ca715f579285cc3c93973039e89292a5d5965a306b6c4c83a0660d6d899035968aaf2aa40ca755e4ab99c9835b44ea8ab91654ff06b697240e9ea2abea2d12e2435e640d765683157293a8b03489031ee44e869ea6e2d515b8a7c77a1a68bcc86a0668d1c68ab4f219b1f32c5c94766c0c6894781abea215e585234723e81a7cf3206bb54c64204e39fa862ce6e27f03488aacfd438a8b529d6b0cb47e2666d76724fccb2bca995662d1e59c0e7b01)))
(k 8 15 0x50d452073d4b4a2a7a29caeafe6e2ccaf938af2f6b3abac134dde0ea49d6a79544a9688b7294b917e579734386c649b9a2aa82ce59afe073715f3f9ec045c8a3a7b612e61e3d49f2fe6e2964e544a926ef5555a25d4a549454abb1f2baa5bd5de43c9bc0dca5455d0ea4add4e53bc49996abcde1b31196939278183dc7d2d32c93d5e2640c68abb3f8089b94725344ef396622bd572ae77a7f0f27f1518a29caf699252957f035cce49f9024c4af49d3a4c4b8ab73d4e5722dcaf3bd3f898b91fc98b4c69a1e9393d8fa7c32e3e93a9e06116538fab91730307d5ccfe2ad9272a183d4a53bafe72972bf2aeb79b8bf9f849d5caf4b5ee454a755ca1a7e4fcab6099aaf40e4f21)))))
(br 115
(br 163
(br 108
(k 4 7 0x1ca9fc3c9292aa1c3479a871f27e99c5503)
(br 156
(k 6 10 0xa7aba87c9c9fc7c939ca92a2a1de6dc9492a94b587a3f311274b61a8793f3be3eb929e529156158a7294f45493a3e99df56a4dd1f455079290140ebb21)
(br 152
(k 7 12 0x629e719454464a5c35ef370b5be88f1deab8a8a592dadb8cadb6ceb31e496e616b7558efb4386896a5479a949fb1633271ca9f8ef4fdc629edb395674786dd6d4b17743869730f12a8a9ca29c4d94ec3868e3264a74f8db3ac4c9e667a54a539515a792d43cbaa5b212b6a7c556b031df1f)
(k 8 14 0x9fc7c619b6af99e2a4892e55727266297334b53f146e2af848aae53ccd561773350d4b67c1c3ce4a8fa9e3cd5553c4e88955c1e6659d1f9fc5449ec2a7a86314b59bc0c49cbb61a4a49d37ae8c329d5db190dad93724327798cf2ac5cbccf729e62c9cbd852a74609f4af9acc5af7675dbbc559973f999271274cd4c719ee93ccc3164e9bd6db629d2523e93d750d36e8614f50d76559b73314f4352a52a8662c9c5958aa2cb462cde071910352d5d29e36eab151862ad5f199985a98acb2fd1f0b5beabb4319f4f0cf90d5481a7f1920672d164e4651f9ba7b01))))
(k 7 13 0x59c2fe431519629ebb56ddf191868aa42ab9de1de47c669e9fa8703206868cf3bc22d4af740e333716aaaa063bd4f8a89ba872126ea1a9eb3262ef8cc9c93976266a525642186bb7785bafab3aaa9fc8459a7f313662a8695550d374fd454c6031f0b3619434f5824f52d6c9612e6730f))
(br 163
(br 147
(k 7 12 0x197131cb0f21f031a298a7a4c53d4b61e2ad3f8aa06d90d18f8cb36e1f394041fccf2dca76594315f2ad965d9b7134055e2e45555f538f8bed0e07210cf2dca7658e32acb913a952a55e8f8c326cab21e2456d5794ecb286bb818a5de53147dde54d6f515a2286af4b48114357aadb719)
(br 143
(k 7 13 0x4645daf73115d6c973390a9deda62d4c3172d327296abc9ca8ec6ab9d721156186ab9c9394f5729b8b55e55d53ea630d5da2c0c1d7374b6428087733ca31470118aa2ae6730d15653d395d99640eb62ed577a8bb32d5b07b5d94763263578985faec9ea7345554f55c8b7668b9434b3afdd6d117b558d1659d62d49cb0c4ba7269b46b73f)
(k 8 13 0x57cdb19e4babcc334461867abd6aaece49f93224c9568cc49898a57d9e122ef57d7651865abc9caa6b3aeede196cfa5931484e5345ef25090b2c52cb61a2e6320bb65c853189cdc2e672102bb28629d1eaab44a9395b24de3218653e1d7953c2ecef29edb3955e654cf19ad136d967ac96620a753d525dcc44b9767a986d127ed924aa79873996c3c658af98a722a6c3b44a9395b22a4d114f54b665a8094336c4e97255e629c8b96cbbd3f8a87a95e50d865cb3cf7145579eadb3445a95260aca176e3274b95794babbbe33330afa2b4f99899c6521a18afa97332671926f21778584b9a7cc49b84e9739d0c15d9976150e67191a24de629ccb61f03)))
(br 147
(k 7 14 0xb0aaad94b4719ee80cc4245b325202ab95e81c84908b9a9e68cc468c86064c6031f1965982ed9681a2c81a748f9c72d678cb1a32d7b96d2db1f4b5575b91f778819b677ccd4523e819b74357c6490a6227e6db3cf72dd964c543516ae15d30e869fc849f9b63bcdbdccc55e2cd3f6cc54578afa2a6e96a8650d154b5b2366730f)
(k 8 14 0x4c54f1b2968c333e433f099346622d54f96bdc7792d9fc0c59d4f1c64097357779ee9082dece2e6aeef4fe2b3315114b33819571b67799ef516ecb2ae7aa62a79722e5df03172f78c892d45013bcf78693f0b5266a34b0a5b3d3fa89c6bf14f659b2f73061b24bd2d3fb689731e7f2fd3fabade27370d330cf59293730cf59684bd0c7acdc7a95f330fa47a1a59cb63214f2a367a1a7a166b93366f2526e2a69f2d6c8af1a2d915e6ca2b331b32d9cc3cb392eab8b777a5a2d76755cef2ce7a9b83d4f64f52dab8c369d45a225c7a97266cdc25d865c95725e065f5558accc8acfe42207454cd3705baee1eaaa6f3d1a32d0e25cc55b22faaaccc8ccde0265495157aebd4c51525dc4c5f4f5a8a7e5ec9f779573d4d959c545face43925254a522b7759d2eab865a7e6f0327ea7c06631f)))))))))
(br 178
(br 156
(br 151
(br 128
(k 7 11 0x6691f534dce322a45d4b4519a2ee8a45e2a6d13b8b94e61917528ab4dd8a2db0345d6b8516b6294e5a94523c6695f370d64baae2ea90a55a9862bc47a94c38bb941d4b5718752d5562d4fa2ac579d4b56687958cf719eaf15b153968ad1)
(k 8 14 0x7d22e54a948a8991848b9148b91736b14a5c282dcc24cc5dca2470314a5bc5ebab9226aa8bca331754889de6bad922e45d4a30e2a226a2c5489a2ea5cc91722ec5296ba16f1722ec3728a52a43ce26e56cec42ace3759153144ea962613aa52da52b6e7614b133353b515b222f3d5b47ba06465135993ea52268c86f294b78bb148fa0e89b9573712f2aa8b35548233c752d4fa4557213f54e2f152d59a2cd2b1673747c59a3f3d394b6c568a061c1eaaada976d22e8a9175ab348aae49ba3e44d2bce913b6871c0caf47e7a33dca18667db62b45d885b9d49d9c76d0ea5ab348f92bb68f333ce59ed1489a7ab69cab9b8b443ce2630e2a2da2d55d52b6caeacc146b5b0e2a3ad3b5abbe3233c9d8cf3ccab38d3789db48aae483a26619e6cd6890f19e79c4db351))
(br 157
(k 8 15 0x28b7157471cfc55a8ae518b586ceadc0c8ca06ef1ca779660fa92b44e52ccc5ac303172efb38ef2cd9a43c92bbe96c3186b5aba43d156c92b16f532c2a2903a9a5677d9e3212591c0c3170ab8c6572e70d1b08a52dea6394d11a28fa291947dc6133b895319113b68fa44e8ad14e834ec2b89a2a5c6448aaf1330b155cbcc2a6c2a2945b58b9528b7ac2a2c8c2e70aae9ca51646a52deb0a8a4e973476185caaaaee2c2cd562d53a5cd8450cde44d14286ab2e6c250e8b6b07bc8f16a2ac251561479451bd3a515615cd1c5151e2e254c653a274b3246a3dc55d5ca959e14b191674510eb19668f1a643ac659ae4a29615c4a98c8d35ca756f17156c2aaa2ad9a226752d6da4ac89db47bd8515a28e31618baad2b4b602266a5514b398aa1966e330a4cd2545d5268a3cb6922a2aae32db)
(br 139
(br 92
(k 8 17 0x79987472ba61adca1ac239cc3498ba30e8e5756e3b2ee738d33ad6e6f2ba8905fd1d3a1e4b4a24992e8d97388b48cb9a7f476184df4e37d15275bb9467adea9ac24ac8a33c6a48d6b51cb73cc79b34c3b19613446f51cb793c94c0ac248c79dacb7d88b72576b34e37e04b24ad3752d4354c5793e4185792e5d1bd472dcdba1296969139be0493d870a2bc4bb9ca3b0cb77284f513d0a4c39587230eb6194567d1cb195789a8ab7b88739872351c89a4c7badc514cf39cc3919265bec4499194ae46a39635156f71aeb145b9a1346c6618593468a75c54939d6604d8e64b219e5b9e7133ac1167a61d69d38df45b885fb9cb707650ee69fb0dca5a5372569bd15631cf273ac7591f4de8bb128a75dc6baa5)
(br 108
(k 6 10 0x5ad2351c47a94f30a54e91eb72a647956b1b0c58ea630f819b87555b344e8a3dbd5634581a98b71a275294e5b0c9c72aba688af39457c54b8aba54a974e20e9bb3c4eadcdf45)
(k 8 14 0x18a3ee643e89d52e145158a5a8a29cc43d1237a3c9d52aa414a9d11e4edbc9298aab899532add7712da9294a2a56a1b4a9938ab52d5375833d4a62aa68b6124e4acc31524cc9ceb55955a9a6e2659d155285564edbc50a87614dc28ee52d55650ceb9b906da45475a4eb53e9071b62bf16ab0f355cdcb1a4f53668bb3acd333433cc3a39032bdb62bc8f5be9c7b99e5b9bc3ea24679865bb942dcc333edab0c568ad112252aa65b4913cc48b6d563cc52b6cb74798654c47ac73716ab68db3dec6ab6683fa06a50cba98cb2eec28f0f7918dea3aae4e18b5d344e51b68a9ca12ea93954a478c5294cd1b6af9b879d1c9336d57a70ad454e5294e632cdb479566f12711aaf229ca07323cd6a3aa4e552a268b01)))
(br 163
(k 7 14 0x1a3875e55d334628f7bcaba99c9c4cce5455a34519a92a2aa2945464b9778a2cf54b81913405cac31152d6da66a8a49d458c8ab80b6c93a0644cc349dde55cc33ad272276d1275a9f4cd2268f9cb45688549a272c4ccd1de72a072722b456c8db3450380899c54c5344e523e93c0d72f328a23f45809456c972e7)
(k 8 14 0x2b773364529735d2ce5bbbc5ba6e2e6dab1b34b988f2acb9aebacb993f40db24feba77c9c45571584819cad1b98ef44872b44d951d145aada8a8b39f9ca778b51b2e52af034fcef9399a3948fbbc22515315725295f03a2b3c2e5d62af03938b92e2d9a2b9cb6a4e7599a40d15a283ab444899b5d8082ad5e73bad271a3458cb6c465c64ea8a1d6e358441e26b91ca6c97345b89633ac8cc9c3793db98e551d16be44d6313a5cc9c52da345679030ee53bbc89cfc89a3327206959df0755b0c41d866d8db0db83b0c83b36c639cc37585aa455739c466ce2ae2666b0cdb9390f49ce736c9eb3e8a5aca536cb74b5251df2b1de75880ac2a52e64e49cb9b18ae987013468b19232968d193a8b0f1b675ac6a2c55e753)))))
(br 168
(br 108
(k 7 11 0x2ac3bd03a7a26cf39c5cac689a8e44d63a9bcc33da2aecbc2ece5678a7c8dcf4526e2ceef28ad1a38b350e7628b4714b3b739131d43be9e898ef9da945ca266194b4591879a56b3296aebbc3ab465f19053ede5da96cf918959ca52cec86d3c8da47457392b345e72d)
(br 140
(br 151
(k 7 15 0x574498b74dcc33ad4f579859d8754558f58c5aa9f3748854ee27513bc5aceb5b691326eeb53cc2ae33b528af30c7bb3deadb0972edce24687b3cf3a989344cc314fb8b0b3b3d5b6b329e3ad1353c5aced7639d2e1b679ced1fa58479669347ce7aebbc3cd6a3a97230ccf1d49d99e79ad6dad1)
(k 8 13 0x575eb331039992b68d15431a25a95d7aa273714f8694544cf56d94b81925297334ddde688db29e7ad9cf773d1cb5a1e27537baa9630d4f54d6633e0634d37959a230b9144d4b7789bac64ccc359c3c38ac7070f5a3868aa6b59ba9ecf09b9f50d23cb35d94fb7a96ef6d8a52dcb8a1b7560ca1b6c95b0ab8e5443caf95a3e53e1c286819589929c8fb0e1b6b0b94de56778db86ae34f18577ccdcf3b256819666891f2de6e7b8c1345de4eccb16e45452d75de7babdb64ccb53456b17236d5f4f44c86976a39a3456794328633d5e5cd3c62ada5c93352cec99a9f45738a395a5dd3d634ac36e2a818cfa591f5dcec9da27430a55dd158723))
(k 7 12 0x54c33cc35cc8c89986799ea33d732f044d6d4e87d55a64479568916d4c8af5cb3e5e11357a7681943625860faaf67a6457dde67ae6471511f26f2b798e50cdc49ca990bb5f96e6199eb99199d225691435b532448b6a659f2f1326189967c8e2b4512f729724bed32d)))
(br 128
(br 158
(k 8 14 0x92452d46d22e73b94679174edb673d74a9a6ed11a3611e64de2e147935d4aed0e465b54528b13182f5b88b51b4679869d8ab54e2e73b94305ea7289bc5d6b5d0dad103a8f4b5c094f4ed8371c4a64738db39e2e19f2f27e33ce797a5717b886d9cf17b093b103b38e71bd1f1712fc5917b3dc459e2f610f52962eb3d4852a7697b3c2d59e2968d395b71722ee7c4aa420643ebb1b21ee73ce7614b4511254aac598a955cac3ce4e36ccf2dcb39dc6c6796e5a8c59cf0344cf3478bb508cdaa8a559cde2e1a21838b94e8f187432cc8b4522ea196643d173a96acd11b6194e2cc8f4dc4794259c6e2e5aa965f6907a3cad245d523046911740a44ea22f691668b9e4149029129e23d378baa54a59c30e468ba448ba956b19)
(br 150
(k 8 13 0xb531462d14db1693168ab7046d5286a2e9e5a986a5171868c38f8c387a3221a75186c52d48da1aa579d1c226db5483a98a244a952b6c3a98a244a952b9e32514a52bcc329f1b0d19b967130a752c645161e295458cb9c89bced33b2c211b72e0450f03994c92706296b61a7e25521ca5aa4449dc68ddb4a521a50e369927e8991ba7aa6f323145cc9524fcdb14f0d3441b55e6090d3a98a5aa646296a2d54aa9bc8a52ccd18c85a8753177a7d322bc8c37298b4516a538e52cd0361a96d32f)
(k 8 14 0x1375c49fb0299236b08d158512605338926e2ac97d4c2c6db8bcdd9a4df036925e6a473a2f615488bc9c4c9ca6294a39e8f3712e6095e092af3053253d8a52cbef226f171a997dc49d92fcc89bc5ec2a92562dcc30f795ab73b15e5b99f3749e2e276a97393b22f277988baa42ce7655a2e67b4453ee25487d2b5a3a91a250e2fc11a2a7e465f698a8d11a22dcdb3d4a5c8ad32b26e73d1c7a94a34d02558b708110f046f19e79a264e3d4af0cf54a966f172d229c6dc5d5222f6968cee3345)))
(br 158
(k 8 16 0x13b30c369025a98adb514598a52ddde6d9033bc614a9a9b6e76054a96a6db0b347af28fbbe5e18a1e68b4953b52c0cbca3eb19e6ef0c5a2ada184a952b6e460eb4ed4a3cedb531e643936619991e62f96e87d745da1ea95288f62d14b6a8aab15d5298ab98be445c875317321a44e96a3c8c2a514743e2e91e642e5cfad40999c29133ac45e8ac52d4978a993a9baed0f51e2ea554e846d92f3cf5e1d4c5cc94e276b522e753175222e13bb1a3d432cdb67529e758db9dad471b152248c69a068d9634cd6f46ca957d3c54e2e36e5e38d1b91bac6da2e7994b91c4c679e6739b61b75322e9db790336dc6166db8dced4a3333318699cb49994ee31ce599de244612a5b71b1b673a2e58f3275266b1a36cca5ab5b690323eef574aec5d250af8bb1573710c32dc6668ef322e9db6c2fa767196f23a28ccdb4ea1d434db56ad1)
(br 150
(br 151
(k 7 12 0x49caf09133d02c331461a941d75b9d8c3a5a9f1705bc3d9e798a58687d2444897325314879e6a58bacc13661304ea26d6a1364fad77a0ea62dc4d22977128ebcaceb5b6875a27713324ed13b8982752e240952b548881434a90812a50d9ddc433cf3a994f73e454adb0679e67d5b56ad1)
(k 8 14 0x915b5450ea9296a5d1522a60630d255994f86a94344f7a5a6e344a53168ab7143939139bb6c58dd62a6b733c6dc9ca9bacb0a1a2dea6c31714354a62ae69653e6e08123c9d5bc4c6d96eeb03d2b476c311e2dd2b43c8f92b1877fc88d3b0f05022461a32cdb21ecf54a945285940b3233cdb54b168b1724ea78db618a553c68c9cc3798db3057173d1c5acb4ad6a551d9e33d073ad6e322b89915c6da489d4619225cc94b5a8e5bb14b88a7cad174098522f712c85d946612461a197174cd52a5738c5294a5c0cb34acd17982ecc2609d4a1ad46296bbd1713a96a3177a695b4b0ae2c4887acd635858922e2d967713a96a9125669a267598629d2b34c89aa58b4508f408a334cbb868af3c86996a81b48b332259322b0c3522314a3b3cbb54a95b73b))
(br 162
(br 157
(k 7 11 0x2ed0f678ef33ceb14ad35bc5cb4b224aec260b6cb486dc5d33c892bb0b9c6d987538db618db314a58b85d742613648b98ac1c4830922a50c2c5b0c3459dce6d94e1de6cc8ccf2dc87b6e2e29c6799660c5ed236ca71cf332ea5798317b0aa48b9e630e593c8db3cec63ccdb6982bcfa56b6e2ad1)
(br 139
(k 8 15 0x1a116730c73ae65791584d09132e722b09a10a9899739121a54d86565866e17d0f2de4fa714e3acb995a6e939430d6b39862dd7275cad371d8ad2345497443c11d62dd726f2d23c9523ad828906092f0f21ec88fa3048bc1408b7274b0a35522dcad16e6d92b56e46baf52869390f9b897274d91e732112ccccd2b2da95cdd528682dd0fd390f37867aa49144cccbf9e687c9cae95232cc334d022a49186881435732bc88ad24439e569bf044cd230d21a57aea1e8af48aa6c2a517954927608bcafe87ac7331e727c8848a045e4b399a4e186570d28e95aa6c2c5)
(k 7 13 0x53cc3132a7aa460d74d10a9d0877a1aa5326adb6f2268cccb484d9eab7294dbc8b4236da32b0a74cd524ae1a49da1608ef256a918695c36c21ef27688f759cc126e95d85cf470a5bbde62baf329e61aec6d9de46d75b187bd7553bf9075dccc599b7431ee7795d739b661caf22332811b65ae2a62c34b594e39cdb99aa74221adb3bcc9c0cb59872bb092b3bc3c9eecf36c67b0c33d866dc55a323)))
(k 8 13 0x2c65869f334dc2ccdb3464ea7d0c5c493a97616d847d85de6894f73d1ca5a8652eeeb1895a8791266a1dc436ae254d869e50e27230a9e44c16d881575de50cc2a04a79835d598db305521eb4750c999734fb888f654b968cbcb085cadcc36c97662a5e574f553cb098abcc9e8e3d4912e4a7a2693d4e8653e6f1708127752614a94888ba96a7aea812a5ea4aca9528b91e4a5b65916141e572d1c48c16a469322a52e4a18db60e146da2e60aa45cb46d22e46d8489f56f738212b5751b677e37828112230481c6e1414a5dbbde66da2ea9b095746c2ec59529723c92245d537515248c5439eae8dda6e33b)))))))
(br 156
(br 139
(br 92
(k 8 16 0xb72b49ea747167aae91430cb79ea5a5d0711e46d66891a1f7929f915b4fa4f56d4e87d0fa210af4c8fa3c8ec6f0f236891189542f9865bb94ba334d921eb590f91a8e47d6fa71ce3ad6e6f23e50c579b33d645612291f52d0fbc94361579586c634d6639cc348d471bc878ce79add3a5546d14668fa5686d062ad28e8f9f41e4da4ad3a3ef148a3dd1f1bc679ee8fc8c6191f67d1c9e99e7b93b8fadd1a2bd3d47c5dd1c2ee8ec327a8f9eeb712e2ad5e48d76cf2ec942c91f1bc61d1d233894b3ac578c4c2aba4d3c88ca575d494fa132499fccd16e971de5b99eaf2eb142fd630a12ccc59ea3ea3d3d3b23e92d160675836506af98b4f44c23d162fa1e92d15e625c5fa749db65ce44d0f22659bdc22d2b8fbcceb5b811f03a791fa2a2c4b93b3b27643d0da290792aed9ea5)
(k 8 13 0x16b3d3dd331333dd4a6152566852c96de16a96a4aa530a5adb6c28f1855749162947244cd5a94b51db54b43af4b5d1d651e778552c34628b1b364a3356aab24a5b56a25a92c4c92ced4a9d29e8a93b928b5316ba1747d2448c8d254a96c24f55d11333d4a66c943ad139eaba2964a8fa9850b349298a5ac64142db3a96d24acd2e9a492aa55630c929cb134ed3b2122a51c2e8f254d84a7a96af96a72c36da494559254553a991ca92aa7020ef0d54c9eaacb521b25668679358114b48e26619d62859a8da2b44b093a21acd21ab0b0e2a605ca2a6b0a3c96a7a9d52866e457913b3d0555b94748cb76192316e551ce6f5799a8d16e51cb748d866153d57c1fcaa3795723578451bd9a5d123bc94218723b08551bd1e4ea968ad9))
(br 151
(br 115
(k 7 13 0x24486a94b920e86b34eb21a2970d669d76d10d30e8f2ad865384c9d4539877d628c55290d152450bfa3a7f7d2956a72cc4ababa436d62d4c55b97d235b6266b32a4e552cec4844793b15a99c630caf2d457b14e523ea586d3c6690f2851abe94a47d2343d72435b345)
(br 109
(k 6 11 0x53ee6af4b46159ab69332d4a752cec31487d16d6ae90f21f795756a5390d23c87b8cbc90fb5a7586a7cc42ac61c34b5cc457aae4ecaf47956cd8a875cc4cd5aa8ad115e456ae4567653e0721)
(k 8 14 0x3bd0733481a1f311ca778b969c4ceb1a240c69285726cd148794529e68c35a12e915254e5468d14ccb5262a71854aa8a15ea74cd8a7296a5dbe8b914f4515671972a29746896a53df472a364630cbb16aaf3dca743c2fca7559c65c945254c53961a5d2263ae9e2eceb8fdf4a7a663bd0da290d4a9ca8da390d40c8fa5abf43ca79f4869038fa7b332d44c53b86a8a71a9d4af31315e5864c5795396a5b56351513999a24351318b191731fa791328cab9ee7121a8f96789df471a1a7523e89a1e7b976d641ccd0c3b3a0f1310f5a9cb311c666d16460c5bc8e3b5cc46ca3f1317d4ea1a71d3c6cb346194ea78cd6c91f364beabda3452fa47d0f3168ab9a393128aaf334b90d94ee8b135b90343c96c350729e516ba7d242515726cccca28af3361aa72629dad54acf)))
(br 157
(br 115
(k 7 16 0x2d4989722e48b2539429d4f30e1a4795647d2b4e823cab8acc56a53c87cad2347c5495e2659a48c6457ae58a4c58119e62ae64a72a8b7d0a72d66f36cb786aa653d8db79215a921465a5629812464a729d45c85b9b7535bcc0afa92c362a23eb9a29ca8d11f40e4247d8713a71dac7193b3314fa3ab68f86ddf667a5133bea5ac51034ec9632275456c862a7c29f0f4cd3a5d946b339572a5)
(k 8 12 0x2076121e7790fb7925b0a747ba0eab2fa40e4a52ae457b8c5f5a34523e34caf46503778b9878d140cef83b0c99a068990322b33a78b6a2b139f92b0bb45932515a313455ee24b0d17713465de23268c3486ade9d22652b8c44e4a528a562ae444ce34ad7268d163e2a681a7e54f4aa5172c52d4636b651ae64793aa9c554587bcc8a913679de23c9d8782c707668a9c0c944ae1e334c34ae0f15256bed15a244d3f21b4f21a294e227ec70724aef0e22d9663991f0f8c9134fd4f18aef2568abde42db))
(br 145
(k 8 15 0x24acf23ee72c223f190cf034e91955972ef11e494c55cc1c909b63bd6a23f5d5f58a30c2acb967d1c47972e709d2ad6a62a4aef818db55d432945e76ad291e36ccf4ead47192b5cb161f310beb14e5ae9324c4b917ee5255a212539706b6a2ad157457a659e47ca113f55abc43d3f2655e5db8ccf1472dd3a47d56d324a5298b07618a127e8792577abdb7130beb15255b49294b137187b9ce9ea4a2860f630f762a1f3144d1e558e749572cd0c52957223cab6d93f47d860a58ca3e8f2e5ceeb19e6185791e7193adb878a5c3d571874781857b3cc32266d8996058667a346d8af6798161df5a22ae77c0d0f19ae71a2778bb2be06cf28e1a4a128cd32ee1e2ee0e47e26c35c82e4a5818b983b3ce723e7392b83b0db345)
(k 8 16 0x1a2f72aeef14a5b9b73f1de9fc0c5296a39d8a92a4213aef8accc5fa9e53dce77cac968a52e5251b333a7a8b0f1212a4e5929a217e62abc92aed6f55c50d2dde2fa65c967e2e4d927ea5b2d9e53cbe91e4e94a4357d4f58a2bccba2cc4868779b69fcc4b9578b9345421dc8b36d3f345972518b2d87862a2b4f5152d25a90d0d3f818c2a94b5314508d1465972514a72ac6669d72113ab38cf6597e2769f1599868c4c5fb0c44ceb909a30d0bb898cb2ed86a7b8c7797e53a624fe2675aac3954a28649b464a59d134f58ab91de6c8e53bd722e4eb5f5a3458f9214fc4852d61a9e92c1c614c58ca4a36cab2762b3325a928b5314a54957d16a52cb61a36d1e5c8c54944ec569e2e68b0f10f4fd4b61972a28b975c7dcf47)))))
(br 168
(br 108
(k 7 14 0xa7dd4f50ef678ef56d4330e76c2c8c979039d93b9593b4bdeaf327653d3b52861ced2ae719e57c7b9ca4aa36164adcf452d647d0f14a5bb9e7643c8fa0e43d6ecf16e52b9e5e172488bae525439e0633cbb45236779039fa76053ae6069fd3cc31c6a9ccf0a30dca30ab9186290e781b0b79a2a96473d0cf3de16919e6738e54ad0d28ad1b7867c8c67c2c68bcce75d8e713299c2d2e44d3b3d6972d)
(br 140
(br 145
(k 7 12 0x4bc819c71f12b57a3e2d676ef2065dc1c4cd4741cefa785d4c5a7ab7033be7689b3ca7ae665a0653c3b95eef41e76db077abc62ae69e8994f47cef9dbcc66975454a9972c5758b7a750d18ab9a784854a2ed2b7508db0d2266c5457b1676e7)
(k 8 14 0x1d689cf487d2c89d0c8992d7a92b4ce9e2dacd16795a1e8fbd499d3dcf4729e4954f11a3916471b0cbf7a8c30a55dc4cf59691353c719b6f56794f13eaf29e6199ef51ea52cb4a7d5de6265330cdcabd48a9d67a8ef66d8c759ea66db42ccef5cd3dcf2f1a22edde51c2d6374f2272f12f4b4e2b1c1cc591e29cb759a1aef0fa2cd221671b23d0d52c3db66752d267850b755f3a50d4fdcdd41cccb6194e36e9ef511b43586a7c543e91e868a70bab751e3e25cbba1ad44f63e97b15e64ad0336c62dec628cd8ac34cb16e6d92bbd997951727194347e1a65e1c71a1a2db0dc3a9ca1943314e65d61a22ca74f8a765dac5d4c586adf4f12a5d44fe154a62ccdcf3b))
(k 8 15 0x32ab531485c9446ce361d3c91a1713153ca92f6292f5bd4baabac89aa6494718d9255290b3eda47b91b978f7a9a7654d4724a8da0f2f678b68bba7c1d1b54cb1a9f472068dcedce1ce67b142ed9e6289dcf6eaa53964633ccd19a2876b51e9e51e272510769b9616b9041d564793a2759f2f09d95c2c9fb13238a84ee256d514cd9e8cd24745928e5494729b667d165a45492a8a451d492a5a668fa36ccfa2da44b68b793c9232a64ce1651d0b15ecf978930ee49c7d032be472523e63e5e47e7616f2f678a2aab1f23e9db0ccf919550499d6a1eb63ee511af585cf42ecba44f2aaaa4a28c81275ea918f567cb572d1)))
(br 140
(br 158
(br 115
(k 7 13 0x1171de91a2f9919b83236a7332576da53931ba8ebc2a54aea5a6c92f45f3238d1b2e52d2768bb66da2e51b5392f45c9795d91a2f9913391a2e9795b9de0c8da9eea3349994f3bc2a944e93b3ac579d69ddb53111ecda995d56d478d9474ed5715183456a6ada8e33457dbcb9a7c944b95e3cc57a3c54a06a658d3b7193b55972c5)
(k 8 14 0x13f3bc818af4edde978b938e3e11ea99565cc0e0e2ea62cc4b3a8e53953838b9365df4f44c2df4f51e0677ced9f230a7c6c8ddcd5e294c33ae5a1870732c9f973979deaf918a7c3cef2ce43d66a1a8e334c325aa5a5c6c839deab1de97b8c97a1e77a0f539db6c77a3e14a62ac6a7c7c8fbbc5bc3ea60b3a7aa6ef29ea1c7c539535bc3e7640c4a96a819b70f172909a31f2dea9bbe8e5d585494b517357a5a9db6cb3276ef97bcc6da96a38afa793b75a26226a548c91b0cf30b352a4a5aadc33ccb3ce9e25525316269d8b73cdd68f22630cb79d967314b375a06a60b79da94488a7b3d4b6f4e925314cd15bb7aa73b16a62bad5615f4f4ec4ef0a92a94a7a7675b157317))
(br 150
(k 8 14 0x8f91fcaa94c52c6c33ad4352c29d4a62963619ea34a4a98b312daf573d1c51ca9d6e1e44c86a37472c638c1c54c8fadc3db6152c53d52524b95262263754a9ea9298a7515b6194e56e6692a95cf3b15352d476d857cede64fc52cedce095899d79516f38d1b27676a52e6d32f276a38c33074b0cf30d4ab596f3f4ed47a9852cee1a28e90a1aa55c843443d0367accc5adcec4ed6d44d63276b1c3cadadcfc7a8f53baa65c91367d2ec206ddbd53adcec9dd1ed317)
(br 146
(k 7 13 0x17297963a9ccc899b6739335e5863d65e56e2f3f246a7a26b1d0c978b98baae62d791b7437a9176594f73d1c20e779cf4f918915dd6344c99d3cadc5e7e44d4f30c57996db3cd1729ee7a3865b1b4756c13f4756d4fc6aea7d28e71ab660c8ba47168f2c636cabb9e6645cf339edf672ae718e7ada66b31ce8bb167761)
(br 174
(k 7 12 0xaf36c51ccc8fe5499a3e47f2a95454a5a86f529e8fb147a8bed3d437987acfd4f50d9e3ac733dc799ef4321a5cd3dcf2f1ee5a89f628ef3dc61c7e9615f033bcdb19e2e54a33d1f3652b7523ef519eb519e97a3ec5a7856eea7a98ae7a1c8c58ceb99a860e7b7b3d4b0a9972e7a7a973350e4648c53e5699b9e8e14f91d0e2e073adccda9a365cd3c8f9eb4b1ea39e9f470f345ec6a7d0e5f21)
(br 176
(k 8 12 0x1cf4f52d2b11353d9e61866d3dcf3f19e73d0cf321abe9e6334f553dcf4729e71a26798bbd3d476d8cf1a661bcc5baeea3b6dde5ad4f14a4a98b3373cec56e7e56e761d73f2b73bbac5c53e06899134adde5f45bdd61e3bc23cabc698d868c558efa4cedb4721e2ea953d5df3b7996d0c3bad3c99bdc5a94fbabbe464cc4ac8d0cb99e562a18b334fefab6d1cb6899d3eeb2313fbe94f2ae2a54ec1cceeab6cedcf31)
(br 115
(k 7 12 0x50d3b51d4f32a3d6d22a7959093f28ea753ca3a7733d2a94559472673bca8ab54f4a951439997f3273b4be7ec51a5664a7e34a7dbd5762c3453e5e4348f2ae8e29eadaa7952b6a7df677150c3a1a9e1c6869975b30e61a675750c16f15254c5869734f9d95b21a5cd3cadd0e47751579d8aba38a39339d92f9fe954a1b33b51d2b6d)
(k 8 14 0x34d3b3dd0f2368fb8d1329e1970d2ae8e25e67c351b9d82dddf3316f4f23e2a59f6ba993b54d4f18d2e9a4d9133b6a1b95277754a8b4953b1df471a5f757a89da86c3276a74cc4cf4b6d26697dd54a2fb034bc869c73b2d6bed4d8af3156a98a78b527f15b9abc29cc353efa2d74b50d4fbabd65e2b6af1039f90344e8e46e9ecf2b6a3a66ef0b751cf24896f47a370f9db6c629630a38c336ea733d2a94c5be8a3ccca72964cdb651d1f61ad6da4cd6b23f3b0bf2a5331df6f67a3f4f50eeb23)))))))
(br 144
(br 92
(br 139
(k 8 15 0x49423f4f4ef5a2bd3b2e8af90646a7446afccf32a16ef32ec9146b35ea57cafab76992872a5c79a8e9d2ec50a068fa76d31a65dafc5db3d4a6056f52ca7d1c9127d8b3d27ab4b2a30cf5494ba584679cf3d5a54b2d1ea62a4a1f4cd0fac52047ad1c759ea66adc6799a3ad136285497a7a75a267a9172a244e511f4b95e66b14a7c94f52e8eb44c66922a18cd9fa5ef54951b55045234f5aa8e291497a76a3a364a1a6836284ee8ed315f52d2330aed4b5d)
(k 8 12 0x58e66a1c7cf72273f2f633cba869ee2bb6327d0d3dcaf99f4f73d1cb08f5aea7a5753dd493d14b5db486294b031ca52c6dcf3b2aa28f0346eba968a55547a94b5d79892a94c51ea52d75554b59f2f1a65f8ab13a9fced86314f321c62cedce5545d93aa514ac567c8c7b97e6199e66873abf4f28f7928f611576a69f5508b3d25e9d96ba1a7b699291f23ec3728929b47d1223e8911c47d16e544f925b091f9e8b7c7eaa452564fac2aa91f9e9758b0b))
(br 84
(br 180
(k 7 11 0x5bd7d46cf31566795d2d52579d4c7b99e75a264f50733d3f66c2c8a8859b6b5bea4a46cdb236e71d666c2eba36e7a3dccf96cec5aa4a334ebaa852c6eba96cbc54d1b9da5e1eb3faa89d2deab0bb52c6e7a4fd134ee5b17)
(br 188
(k 7 12 0x73d1c62a4b0b2ba9e87aa36ab2309ea949ea35eaa79d7171953e91722f3d4692d5287d10b96abb313356a5552d4f58a2d24a0ba52c8d25a192519a42f2b559fed47a82d67ef5aaaba0cd26e162fe5e91ad42d61695236a525f2598df412faaa5a9ee548d8b9554f69e4c53d4b54a22e97e557d4a9174be4a9d)
(k 8 15 0x57ca7c8d1516a2966633d0b56e764cc91a16b5a59330cd85ad67f7d1134ede63cccf9794785c9492846c557d7396d5f64629e75a273f8b8136cb98a2695315258594f40d0b48cce96662db45a8a599df4b9afb259dd848fa364962641d1b73a4611ae724d1f26ccd23f133ae16226235eb3f8b8cd3acf553e5f5511395a5e51d2fa79334ad2fa58b9d3c33c8bad23433c8fb2e36a53168fdf6775d2068d8db33e460de51b9cdb9d84fd1e23ce62953b612aca5aab1b8b84a9a446a44cd85cf419f4f91abe2d62ab690b15385d7e4a4ed174549fc96c2314a74947399e9fad49fdb49fd865a52cd495b5b602b0ced2fae8b529cdb14a29d1a2968e9db9c274b23ac5998b3b44ec223d672ce03172621752266c2e7b89)))
(br 180
(br 60
(k 7 13 0x14f44c899d7552de8dcb472a4a10357cbd3b6d93b13657cbd9e4bc97b8c8fa075346dce3144fc95551ce679346999661a84b7cb617310ba4edb64bd9e16e752d5ce1d4b5276161d417475aa93b5aa4b1b16a42ceae3101228ea9dd48e52eab511e4ec552516a50a032d1d6989421d49d80d555dca9a42066292873ced2f45e364c52d4ea949d92d2375d7388f46c9d858a9a3d1b2762e7d)
(k 8 13 0x226ef33c81867c0e76e724af322a2ecc12fdce798a72949b22ac367cbc5a8b5256ea50d53928cf8ac2c8d91b7392b4fc6196a92bcea62de44ceba58ab66cfe2e4fd2b858af53ccd29e8bbae5f5516a8b8a14c5862a6e71870b4be865be7e1176daecc3304cf9dcb446ed65bd1b7391314a9d2acbb8af206c3a78c132dd71b8b84e9576f38ca7a9653c6e76334669d42e8eaab2629d94e4d9d71b85cf42edee609175786095f432178b2177d558679e673cec0a76d9df4f3ae7a9dc5c4d9d70b14aaacbe364ac7b94f6797d8fceca7cbea75d))
(k 7 12 0x2e6a5b14dca94a1a5e316176d1532df434fc39e5e91d2d6b7d25e7394385c944cf1a394b5bea4b612265285ac2d239889d4353f50edb2d11f3cd174b917a589752dd64bd6f25f4ba7d544ba063cd17b79313ac4894a72a4b13b09251cd1b38c7595ebf32c8ba4ac116852c5c81c8d3b3d24a25ea51ee8594397ad497b16620e791a5eb521ac55569e316275d))))
(br 128
(br 76
(br 158
(k 7 10 0x14f2064bd362372f57cc472db4254e56195f45216919e68bc4c1a24d4685f9756a234754e85d1d582f517e67897c3c7ad7c3d636559c723ccea4da85a369b55a9174e84e9ca2e8da19cc82d2168b9747aa26579d48d6085d2355389)
(k 8 15 0x4fcb69eb2f27f892aa8a92a27d0d2556a187153693a2d49d095455864557e6dc085d1d4951b4b68b49d4348fa8e40e465756d859034565f9912fbeada1ee8fc8ebb79608979148aaaa7517986b142bb03228cf86ad4f227473c549511b4aa2a5aafca9956c5226cf54cc48f91339e8e08a7923ec118a67aa6160cf229e4c10f52557e6299ea99787399f2f45c959031eb5379873a067ab6ccf9788d1762f998a8e531497b0497a168be661b4525e91ade1d4799752e818a989da2c2c99c8f022d56d1f47298b453c91332a2ed155248ca29453c952515834713a569ea3052a5a8ba3acbef2274b521a4eb046296aa9181a59536d0e58daa686d57132d))
(br 84
(k 8 13 0x13b13329e3ef30ab2963ee725e87a268f8db1570354e46cf2ba2369e5388d2062fe5645a288fd4c95d158a4fd2b4a92b5ac2ca79699d88d9fa6654cdb13b55897bd49ba9b9c55aa6cf9887399f2f1cf3b21f170e7a38e733e5e23f3f8be649da5e4ad3b8bda68b1516a5e569a391f9fa9621f472f32314e4dc2e6212ad14ce2642c85d1c53cbe8a29cb516b899dcb4839562dd4741e7629e5e27ebf17f2f1970785843a772313146c55ce25b3b0ba4694b234bd9e42c2e8732bc81165152551a22d4adb15e32cbf52b9c2ce4697b3e2f3d)
(k 8 15 0x10b14a62cbc47e8a62a8e314b585861d7472a94aea1a72ad4868f7a9b164611440d86a53144fa1ab597cc4a5abe1874b9182a98a52d165e2cf455bc759874b1d697a3cb479aa61ce79d75559d88da2639ccf87b0ca797889b6d031764ecae16117532748d8a9bcd17958b9b349d2c65d2cea7ea44ee165e98d143465f558a885c0c859b69594581b0c81a9c255552a8fa3d45aa2b465a21e679cf3b11b2e8ab46ceb0b19e6594a46e57173529899a117a2ade8daecc12e8cd3a94f29d1752cbe7a29d4f4ec29e3ef311f97b3c8fb9c06d20e5645a29532048f62aaa5ac2c8d93a33ce736ea614e68cbc6d9cf3b25659e7717a292f2a73baac5442ce322e9d959178d917276cf22ee797cf497a162373bb78619a3452771b1a3538192b36ca9c0c85a9cd14bcb4f369)))
(br 92
(br 133
(k 7 10 0xe799caca38eb8f9699da5ad127e48e0640d1f39cd9958d939e1a14e99c0c6997f2b13381cfcab452068689d2cca2c0cc225b03434f22c74f51d53206a9d171254ef216ba7ab70354ed32512f47e0647e7e28c970a76692e79244b59865be9f69958792461ac5)
(k 8 16 0x46d3f3dcb5a26818a53e96b5fc7c174f72af0d898819765d1774f8fd1c89868c6dee46e1e495552950f44e3f3b2aa9298a394c54974255525315a1408bcc94b4b16fa44d0fa386992ea74954b2f2d6aea9e4f55d228ba1670f44ce5aa87d2fd436252f28e9994e4c97440caa8d21e97df68a206611e4a2e2579928a314e50d254f555228eb50d995e6fa792458a2fc790fa53a66d95285fb8c5fc0c40d7e53c7c819d72f14a5092b2463e9dbbd87230a58d8c58fa4a23e89a94b4c9676a38d1206578d1204ab450c248c9440d3a5d8a7a7a56c0db2a50f248b16463349d2bc5ba1e5509db461f5517d2ded248c9429cf2b4922c50c224b9db4887a9cc36ca965ecf18a92b5a496fa4694a4bd3b143729df238d8e50e25b9332b1de72a7f4714a72cec599cb2f87833c95d1c8a46d1448b145fc9430a961ae7))
(br 76
(br 145
(k 8 15 0x40c86984a2b0462a4a5a9e487a3e53d256d881c7c47c3cf7858792459e5d11e5590f7190f8d9032070b39c5a40ccd19a618690b1de5796ec3122cf4e9d41164a43525554ea7a92a8d2362d4c5868d15ac8d8e733edf4f21a68ccce64352b0da5a9223c982750e73dce77d0ea39a36ba0e7ba9d473b1486ad4f56689d4f5473d433e9e9ea8eb50cd3c9eb4512260b1607991a281885a54c52d4ba2751b28b03be85fbd51a5150b28acf19e5d0e77a92a33e4a8dc4881d14baa7a92a8a5d24a4a9ea8d1452ae0639e377dd4aa4868d381867aa5a221ac14a830a74ae95d5fa442357ea9206c17a8b1aa6abd154750e4a36cada9e8f97f0317dd2a4b0d5a9032065d15b51e077d1d6519827562de41ef0b95a1a818c333c2ec2dea0c333e1b751a3553a877c6cab4352ad9)
(br 151
(br 115
(k 6 10 0x145126ab1de8f14e959ee17f2b5ac6c16b034ac48b6dc647a370f47c6696a5e4c22bcf23152245545255b30d)
(k 8 14 0x1deab23c7b9de9d2070d0ad5b8bf153555a67a718cd305ef1b17e12eabc55252555e2bd6f1312ea39ee509472e73d5784ad144dd2eae4f4e32fe0646c9d9dc3c4f8ee4b8d938d1f5391f7b903344bf3145f9744b91547d4e495ef7d2fa2ee85263d4951ee53b15b64951f44ce32068f2262bd1e719754f3dc81aaf0da3bcc344c17a8ad2762a9296a5a58a40cd915af531454ad45a6848fa1e7bd1c87a3f6b1d6b7228b716e53b8c81c6cab1a28f434ba40d1f0a771c3cf721ab73a881afcb59b70f3dc7193a86add1b0b0ef4352e2071b47d0d539ee226e35151b43453acf7d21a751674354e4b90f436ae5db59692a49dabcb394f033d486a3626e1f576d8ab2744f96a4ec3d1f0ba47d034fc4c18606ab9b30da391320cad51c86c3d6ecf))
(k 8 13 0x25cf71de8f9572edac9591f3bc731df4f3de3645525254c589a1ab71de7bb6c7b91e4e8a2a3c9d8785d53e3e15647974f7899736248799e33e2b4549481b14958690f47c92a5a4b606366570d73d1c2cd031ef253d477a5636718c52561a1ef1b44c2d61a8dc3c89a1e4693a44f52a923689a1f696d871a36869bc3063687b6c8da1ab773cec6c8afc6dea969254ac28f0d5aafc95b0422a5a92a56c57394516e499b239c34a98dba3a3c4ad26ab1a29d7b96b13ba7a7eb7678cf34d5f1b71b0d19294557e56e328a9dabe8f12b619229d8789faa64fcd18d93b6b1a24793a55d1c21c975f9ce53a4c6894e9598689ade3f0b)))
(br 84
(br 133
(br 70
(k 6 11 0x12b7bad63dd2f48c5fc7cb7ad26ccae9e38c8123d4ef50f5b4af3252d653a4a4cdb31511e3995675a2695)
(br 46
(k 6 10 0x13b3644f8e35392e29d9e5f91b2adee9b23eeb26692c4c19e693662a4fc97236a73dd6a46c8f2ad2a91)
(k 8 16 0xe32ac71b14669c4629e46d11e2c8e29522a5a93d628b49fa0695a049fa069592b668cb2fcc13692b4ad1413e8f1ccab8aa4a454da1ef974bc932268f19e732ad2a1c655a769b3ac97a2b996d56a254913ad1362895a54688eba7a67154e868a7423cab3e87bb45334ec545f87965ad426e5689b145a664364f59fa0668c54b0a8aa713b2b22e54899ea9289d8a98a4b49d1564ec545d4fac51689f9a2952365593b154948bad28ea28db4fc53a672b25645628a5a769fc6ca3a7e9db8c9faac9fa56455a8d11ee97a569b3ad3a32c3991e4e8d2388b2f523695b4b9d4a93f1ce7599b4716a32d2b1b2072f145819a3232a6719564ecac4fd231fcc848ad449996955152f0e32ad6a1ccab4a98aa2c8d2547ef21a247e7e956c90f47cb50a3bde2a87a568fa5419f3b8aa5e4be4a276569b2368fbac95b36d37d)))
(br 151
(k 7 10 0x55c334bf8dbd44962629e3687abc8794f0323689a1f3b29e43da251451e8ba91b652afb695e64a46d4ef321e91915a791f46d4e43cc52ec8aa3ebf5ab9c9196ea78af26da248d0f47d6a47d232370f538af4ec8aadf0347c8fde64acf)
(k 8 15 0x27ebc9b3331a3134944ae9e92a67151253467e5e6665ae9f1f14e68a8a4b53f5854534a99a7e4ea8ba90cbb0a8a4ede64a14e4092553d3b0f4ac4e95632f326ccce2a14a75974cb53e3e21e5d32cd127e7b9451233f65c96264cc2d56f5165b0f47dcf472268f8a7976609a31f1a26ccce363dd6f4f4244a57b99e9eea4b7a7b6919f1514767c4c478a54e94f4f6370f6d8a9957151962ed895a56b1b2fa52c7dcf3b24a304bf1834528a4ebbca293ad18789d28eabd14ab8186ca66ef3de3629caf276ef44d030bfa396e2965a8193d13b45579899dc3db638cbe94b450bf728bf77c6c1157d6294a5ac0dce286f739cab94f4f122579366893b2bc9b6dc3ca3872b6945ab97d28a8da948d4899a57c0c689a95e49192c4d9f23)))
(br 108
(br 133
(k 7 12 0x2be9694b51eeaf54544593a899369530e1b4834d99b552069fa1a51da36b1ce5b85fc7d0f25691d7d16255a35d27e23c978796725d475f93f5bb0c274cd68986574954542cc8a8692b452563dda355418cd4acb5cfd5d256952364e9c6d12468aa8a4ac36ea22cc334486a551523671d54da54c73c352bafd3c4889fb3d0f39e2a136669168a4acc344c7ba6d2a1673f4ac3dd3666b46ab33)
(k 8 13 0x11f45468c4c4e9c64fc5856e528fa49d3cf78dcec5545bd14a589899adc7d4b6361f62b532faa394a51c2dd47a79f4a394ac323686a1ea767cbc898ef14ed18da062fc8dcbd1f226d312f5fc0d861a277aa629e0640ce71b13d5d54581a745bcbf81aac26dca3bd134a8efa2c359f2310da384ace686b0c399ee86a9c86a3f4f9791547d1b2d653d2d4ae8e5bc367654ce31de81c6c2dca3a7846d3dca1c52a16e8da2c3646e7))
(br 180
(k 8 15 0x45513226e322ae7092c4c5f9eeadc6d1579d4c55ca77b99e8aa2646e1e4f4e354de61ee5a9971b43c81c55cf3b27a4f6364eca9d5d0314eaf8a9255761e12795174db0babda9e6894f4724aa57987b93d5ac6c62c550f739151864d95f1b13b0f0fa689871367cbc44cbe98c89aba3692a7533db62d489b4c26cc38daa655aeda21cd531ee5faace31869d958bb3ac9b19ec381c2c3de3638c8da9453e3f7d9788aa0696d168e574cd52d031ef1b456a611346c8adcd5e46eae81cbc8aa2687cedb6237532869690f44db73b13a89a1e2be361f63f2f678a98b58da3e1ccf787cbc8a8cb8dcec87a3f47739250e31cd1a3147324a62b8efb451d63adc647ce75322a89a4a8f13675c6c4f9b69d13e54c9d959a239ccf81934619d64b9a65a93a6915346c8f2e8f739d1fbe89d3aa8454e0630d254b8c3b7cb61679)
(k 8 13 0x73d1465c4d252fb1f21a30e2692a3e47dcf471474f606a58c53bcf747eba296a2c3db616a2d4c53a90f0f10e294b5494eb1f618db10e2fcc53a93d39c0c779cb1b17e2974762c35ce4344ec0c819ce8fa5ae508f2751b4374a30dcab521ac51de2948d729a25be1b4567c8c23c732c8b34348a23d0d6289154c91a3ee323ca3c356a51d5350e4b0b29e61857b3cf3538e742c3461e6696ecf268af274d2344aa2cc7bb6d2344d1f4354a42c679de68c7caea7b0f2baa5a8f0d5a9131b659c3c5396b0d6283ad5d03246c309f57a068fbcce742e4b2f))))))))))))))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x400000040004000000000000000000000000000, 0x100104b1118410010000000000000000000000) :=
  (br 82
(br 92
(br 152
(br 115
(k 6 9 0x6e492d240f632ebca730de43096a519ca28c61b1d5b5104bce691c6d4e48d8631cb327e4ad910343d0b2165757d6a2ec67ad4a346c2bc0d8647d1b1fc972d485a3656aed4f3d)
(k 8 14 0x43d5b36487b8c89a1f3d24a619a75ee3627d2f142c334e1e86d7c30e3e4994e2fdc628c4f944a16ca0c2ece330861c6d0f6c8308e451204ad396a3490a7c7d3a9912f40d3e6991f5f93224f1346c9ea26d33bc47d330361c8c40b12274d9618a4c0cada98d94f53e62447d3d8797656b0d5313b47d3a29e7a6ca7e4643c43eae932f24eaa22ecab18c0c46f3b1f14e61b6451e1e35e374997b3c2ecb5a8851d248114699308a31c4499444987123ca381d646912f28d5981a646796f494e8690a72659e61c0c931873b2867a08f45944899a5b202b52469a674261276566062b90341843947815a53233e929d29e33e4a28d86d90cf30e069d8f3499433d10839093699765198445a9ed91269dcf55b0b))
(br 144
(br 133
(k 8 13 0x1031844ba06712841890335ce2509641c53a1ec719e9462127ae5186929475375254ef25e435e4a35e7b6918883a7435d03b4cf77240c81a7c4f884e528eab87128c4272ee473a11e6559a130830aec79a2cb544827ed3255853a2c2ccaf37313f6952c52dae81b0c9db1c55afe7a690a7b4ac22a64a5d48ba8654da56a61525246a6ac2b4cf4c24ed1f1aee72d30318e699a52d448ad394b78fbb92848fcb6a2810427295a2ded4883e55752cc9472d853a33c56ee585a886b154e52b48f9ce72a5a391ce96adea9d46f359)
(k 8 12 0x99a745d91f23e5d986f22ec7aa0649ccc81c7d3a23e9318ea71034f9ae9d2ee7a13a5d94f3d91b0c206a7a391724b3b24aa1aae6609f35e2e22ed730e069d2365c481cc88b9a481abaec45c9dc0dae5fa9e7a4cd071af1b11b4e8ffaf29e3ee71a62a4bf34c6bccd261a65fd7c3d6e2aca0c6992545dae64481ad47327d873d09eb5e068dccd3a4cd3d27aa3a670325e61c6d4e56c44d7e69d7c8dccd76f32f250cd7b489d9c93b49f021cea9a6f3d2beb4a6e9ddc9ea13a710972d4e25911b9e93a211ae9db727a8832769bee4f510e84724f49d3cd235dc79a469f1e629f9955ce255ca747b9ca79eb2fb888faecf335d392b492ab6584b5496664963e9d0e23ccad448f335d714ede435e0751ac8d73ccad1ce8fa067aa5b510bb27e3e6b8d72dc4256a2439d6a3c8e754cf502cf))
(br 156
(k 7 11 0xf333c2ed3338dce799634fd9e610e34cdce256bf35de61e52f09f1367a7487a0e48cf3898c33cc8bb3ce36121e8f889a64ac932712b29da26cf919031670f2570d7392f565230bf8fa570d071ac9038fa4697c3c2091f365064cc4de751226a88bb29cb748c97b9cf3309131e65d14489a35b2a1)
(k 8 14 0x13ef342c42e9e6f19e859cf330f21e4b3251e673a1611b155cf713ca848592317657581cdbcce733b0a30d0b39c5bb3c4b90b518e619146552c87910f44de64bd9e46dcf3db88e748d0b72a5a8111399a4a35d0b44c5b9e71722e2ee27a932ae51e62cd1f91a2625ef3878479af25859cb5122e2a9cb8105767b434b45da872f8783c90f3d8b85bf2b3d8f8cf3ce277140d6451a7a27b1b43c438c3e94d36667b17236699179e8b74394652c8f9e68bcf7520c287216a32ce046792f8794f33ce78f82a67a6b25e9e9e4878bdc50223f4f4cc4e8f256c9433a5ab890f42d1f2283c9664a81a891b47c87bcd0b13db88a3171ce85a3e1dd4f4f62f79276b090242d812cc954349))))
(br 144
(br 84
(br 150
(k 6 9 0x644710b5289222369bb5cf530de46b9e63d585d08b4e8463a6f5922741bca24b0a9e5a86dd3cb8ac2b5c48c74dca7d86f30110336ccfa791b585595e66619ec1de49bd862e44e829d)
(br 122
(k 6 10 0x202af2cc4eafcc706321d173d87bab922bb196638bf32cf653d1717733ab8cb2ed22e7099a757e5dbcca7a4a459ce7998355c5f91a7b1ae9f4be2eb7)
(br 52
(k 7 10 0x24424d0322e85c7ef26118e5f9762aea0aedce45c55c2d6e3dcbb6dcf45597622eabb5d6e4cd175f98f011ae2ac6badcc72fcbb6d8cb267571ed41738bb08501166162bc32aae3b9aeb72ecabafde69d)
(br 220
(k 8 13 0x125504b50f6d7a822122e5aa446bc7b216918f95353d47819844dc83a3e9bd1c75d0c4deea0e76b41bce849194148d6e33cf71ec9da4e6bd5c2c8cd38d05ce21d3b33ca39aeb71ae24d22ab8585d8b28d0cf2ecbf328af2ca442ee8227ee2716dcf44de9e2456a1ae93ace9dc5c5dccc088b23ea76b51c88b96a39d08712acc7b88cf2ad3731c1f56b8940c0442e2e33e663cc2c945011c4ca2a6db2a6cf2a64dbcd0bc19254dc56666d726f4f1ae9c8b280c9eae10238b2cc73d87d6a5710fa288c2591a9495b685925679c6829d)
(k 8 13 0x6a53747c5076b251e620649c1f6a61742613062d55d488c741c6bcdc4260cb9aba91ac94f4947b99f37a0de4738a0b5d47858d711e59585316d8eb35c2c6d7a0c6c4f9aec758435dce505b737d489108458dae20763ca8ebbad06f222e5ae849296a738d78ba057124e42c44a05af41b4cf454d3731d6b2c2b5c48c718f89b8c041947b55e2e45ccf42cb8b6e9e36cf3189d48b30b9297119e6ba05794e559999272168bb5c85c94bf979a39472cb529cc1c6bcde829d)))))
(br 80
(k 8 14 0x2dcc31eec723e2c9ca334c73b9ea296a0aecf31ea3d2b4c229c73c7c4dc2ceb790a77991b40dce3dc8193f8da9db6584c72ae173d0d332e369b8db0ea43e24af8ea49e2e690a76d9cf71638f70c38da9c1d55140c2ed2791965d8c727d6e2ec9bb5c92855aee83b50d75d94f3d14f016d887534ab20281cedce2d4a719b25798659ea6d606db39c3d64a53bcc5a99a639962ae1632de615ecd32cc7738d31a6c75b9a463835e36bb29db62ae16334d773d06f240cf339d0b1a627abb3ddb623c45aade646d037393d859a479a163352773a043dc8da2ebb6d90373a1741b4a2430d5636ce7638c762473d051223e8f246a394e7ba3ec71135d9ee39e3eabbc8ab31d7d1578915663d360339)
(br 64
(k 6 10 0x5ac63a9cb519e639cd2d445618cb2a6c323ec718863b0c457a873e5571614f52c82ed6ed71e62adcecb1165ab3cf54492712e5689755b2c7289b154451f53ac32a66b996bb21673b1cd359)
(k 8 17 0x6d99e8b1b67d0bb32ccf45dac638c7c3967b5a9c63aeab093d1e761c0ad48985fa74ab31dae1946397d6153a69b0ce4679e66d85fa74ab1cec70d7738ab798d750db63fb98452d4aa31c85b944ed0b1af33d6aea176d7caa7479ad455063dcd378facfc118e52d739be170231c550ab611030e8aa584b0a6f85382b0b53952283f1966b3ea74d214ec71e4e50bb31f2a9d7a8859e64556d649b8694e85da9c9eac25865ab5449371b6659869d17e838cade5314e88b30c79ad6a633c9892ebb9b9645d8bb32ee62a95a2edc1614b0ad7028914e2ad962ac28a757623cab2758669ac8558e46589d5d89d619a5891b6598a3275865d984ac859c0ad67291))))
(br 108
(br 133
(br 152
(k 8 13 0x1a5592b23488214469566ea2ed061a559b5959a7a2c1e4a16386998445ab291106a4a85661a4a12453e1766913a349235954c94438b31179521d6e1eebf9bc8f0bb6b96e7bcbd3f55853e968da7f7f12254a93631170167d042b90623f3b33c6593e39d0895348e3082809a443d1e91ac9832accfa0b0c11f569234d92f50656ab638f34050f6648dae69ba4687a454121e4ad56c721e55b4d6643ccf24e7353c4ad8f236184d94247b1c43c9e43cca35d0f69a8222c8395acc80aa56e99)
(br 160
(k 8 14 0x7f1132cda72f4fc9706f2cccd2ee5e47b5c65966f71765e52566b9c1771317725b192535d4f24acd0c75697562c834cd7713bf89bd9c8f50c8994656aec5253793ab2a289989acccb80b3c166ad2ecd708f8b9534789840932f515a5d9cc8b9664a316d09337f51e6e1776735cb3958979472725e43b5e9219ea92ec2cd9f2f28c719966ba1e024cc439566f45c21d8e8b966610fe4ba6542b711b6b88db5c9fb1f0635cc612550d2b97b5d5635cb74c92f1329540cd332e2e495132aea794f93c059ec3)
(br 164
(k 7 13 0x16e8fad6991965b9635dc5c5dd3c5bccc2cf27b9a1e28e5a49e96c310ea58d322eb5a9eac8bba5a1c92a56a3408d332c51aecc348e04a7946c1843c5d271472526661a4ba1626ce49d2510f4de4f0126e92a46b3611892652ac1acea58d75154f97d445b94f4a8c3a58b730e5ea1)
(k 8 12 0x22ea79877522e6195c2ae2e61a0d3316e16649d8e4f2459e60c6524586990c341a664cca3c1861e2c459868310f6197733b393353c4b976c3bad848b93251a97812261272bae8ad2ecb3083599768ba784133420d0250922d7097aaccf6396713929254ac5bc4e661648999c6ba5e3b4b44bd4b23fb11150301226a58414ce5ea112f6ba1e8fa4586202cf27649556c715d52e269d9aeb73344ad424887343e02c34cd442ae4a20879266f257492f04559768911fce85d88475928c2a4bc120e0453d3389923a19331766bd5e4b614091347d2523f792f38122e21eb3928b32ecc389d852222c32d665b97717306ab85720cf248c79915025847753d22c3137b5a2e2ad8e24e8bb1cd75b91f49d4b43c5bd9e5bc8d869909f6196e5dcce0359))))
(br 139
(br 160
(k 7 14 0x2ad4546caf31c15d2f559765fd71406b68dacc59a3c29ed74e5015995e9912a3588f514c74de2666ab440e262bdeecb18e2ad1b31d4524656cdd762ecc759b9c44c4eccd5608340c4d335d91b59889a66cb13e95acdee4f4f71614f5024e5671369899a26bb2cddeb70bb9793346e7a0c75993a6b68e264f5136992556d492274f1568dcf6062552513a59caca7cf5cec3)
(br 156
(k 7 11 0x822ba67131596196e32d4b57ce633d1e16e7b176a74ad561aeb725ec34e8c32dd8f0116673895618b330ce630ccf478cf39cb0a56c3558cf30cb34ea4458cb3085b95c43aa658631dce2ac7bb1d6ea1)
(br 164
(k 8 15 0xab13eb32e2cd091a29564bca2a4e9f40aec4ed1b1422a491286e2288a9acd144ef42accdc55cce23695334f6815d89dacd8ee71ce39c8d27d222ecc72648f32c8f9ea9ea46e21233db08b32ed3b32e02cf13e27d654bee2133b293f3d27a61b08d78089f2352f50adc8193a639452c8735954f4c9452ac9927b613093b0d74b069d84ab31cd73d09f53ee32f13234e9e23d3e65a5453f02cd4094f4ac55a373d16f4e93ba293d55c042ad1b9e91b4a99b8112a35e7b614894b4bc95a7b7123e92a0481a6542c3)
(k 8 15 0xcf13b99a969faac27d2f5b889dbcab61a7453efa59d4faf94f186cb2eccfa5d145b90f679cec719e6385d99767438c333c7bb1d2a31cc329ecfa588f2acabb1d379ee0421ece9e98e2349f137b3aede659c8f2cc89b5d6e1ef2344d9e29e6bdd493cf51361d843cd7611e951af2f6196e52ca5a9c4fb478314f97e66e216f3349c49ee656d2f426658319467a44a233c53dae79b0d33790b2adcf339c30f8241c089293eb73cc35cb9bce7a92a26c31761ecf323d2561b9ec228a53edf792ca4f91a798bb738d73cd2544d876111a798bb73843cf3b0cf51f61e05225948d1769f4bc59d3b5db9c5dbcc3ceca4fa5eb71769393a479130b335e7aa5a5e89a74a5a3ede49d4b5592752d8e57d4ba2b0e0359))))
(br 115
(k 8 13 0x579baec4eb0c2ce622b53b50b1c619665b843cc4cd0ea59916c3718c30f6b3166b740859942c313195a2c98c958e31ca6966c3478978f647b0cc7166b74ec3c59f12b89674cc5166781267714085d96ea7495332f2a6b0d4214ebb30d2230c95aeed75153ba88a126653d0cc31474be7a95a6e4ceeed7302729872726f45a08c72dca094e9295e5b986730af2de82929862554f233de631b122a887198f494e5429894f08154cab5dccc204ab4dd76a729e9187b23ece23d464ce5e53cc72ceb2c38092b29d712445d96e63986a119a958bb30d2a63d4453cc6371f)
(br 97
(k 7 12 0x6156f2635929e57d73b395fac947012dea1953ac85bace9f2ce4a584a14c64e96c3c48942a886798c6ca3a4e25c2855f2735d2a958d72dc98c9d67130952cc9f808d78da264c61e272ab12abb26d0f47c9ec6d9f2f063a4f4d09553a6419eae5398e93b3c4db4e1e2dccf142d3898cb47d2727c47d5652c87a7e8fa4f3d4bd3a8da9c808b398927508a72cca18fb1e0723)
(k 8 17 0x4063e2b44ea6eb387847873569668b49626cb0a991b494c4d38d93734e1e22c9caba116ca2a4d246a56d789adc2a69908f59d453989892accaf2de1e2629929298c94a8cce36cd21e2931f29f0f4592f2ad3748c9bc3c2968d1ed2fa4a631b53855a444fcc4a1292819290343c516931b99aeca8a0229f1343d1b2a2408a998a0245a991346d1a2051f4f9012a28095c4dabaa790353a668d28a586b29c94f8089998d4c99a4a31d4e9f09915aef34e26202b34c60741918ab5153748c9ba931b141405514e5315593626d03918b5a6e1e2f351504a6cc636206ab46e3e992722049ea66a240ca4a7b1ba0ccc988bb8193187c948f89b878b7927318da9e5ecf)))))
(br 84
(br 103
(k 8 15 0x49d315c48fa0415e65e0d9923f5723e8b0426fc491fb88abadcc740d3c5853989883b0648de4a79034912339939714e5499d891a3f712928198ad45ce4626323a99532b87740c9329eb587155abd1f9784797e4d96c43f32489de16992164f96743d3b12fc1aae21d084ba8f45b886513d5715d2f42d323dcccdc49ed25031709fa9edb1b7310e3819262dc7112e83a655f2f89831103a4cb4a4b9ccb44c97c1e4e136598b32d9264e53f57997132066595757c9c4fcc6463dcaf15f6724e8b1236592357ade2f41)
(k 8 15 0x292b59394127ccb2fe570d19663c3c9893116a98afd0e9dc8c2fcc757c874ee9e4ed6a99c7c13fa0b1cbf43a7631cb527e5d97e65d041ac95acf475fccd5605f9af2da0a66ab0f51a5ae991ae874ed6f0b0c7b992e31d0231c8125c65aae162262ce7a4fe0e595417bb2cc70b3c19334ec9bc4cca4f5492be82d75bc5c4c92b1768b17e63a645f977338789896e4b58e9922c819454e53f5794f177ab54e5a65d045f93b5b977338993132cc722c63a6489a63414ce4659d0f1455796659d3b55b2c2bdae23ca0a748965adca392e4fcd635e1e1ac8f5bb1c43d3b35aee2edb226c18db1123fa54a332aae44d2306b275329996a95a468bd9c42d328b96a99adc5ab8d7e1275a893adc8b8b9ac4e5491cb1240a24998b722e2e9d24d964cc7b91789a96cb36d76f3))
(br 76
(br 103
(k 8 13 0x2f28caf22e972064b92347d5f510c3518c3579174be04338fe4592f30d415192e38c3e8eaab57ce45791fa892747d17c0889a872347c55c5e7225c27aae49d8924f5900e04968af91a3f5122691a3e8bce44ae510324d1f6392e13c5f88b6199541519848f87e4c4c33b926458655192e0db2cca722d94718b32d95729db72f117a29c6c3579e4a591f559e62ae97aa661a82e525a8f95e9cd9c61aa7819184597e479065b2aea09de1625d810f2c0d65494e62eb526e478776192e54cab4dd6a5195e91)
(br 99
(k 8 14 0x52d3d2b68fd64a338ceb2b223e4f072566bc4ed044ba732b4c44993b2d899311264ecb4525394c6d6a7cae1e2731320e87b0c508a781cc646db2824c55a48d2b538972de7f23d1f2a2acc3c254a31fd0f2b90fa3ee447a1e8fe0cb7a0f4d6185ad458130ea091fbca92615594924e2dcb51f2928f9a4959316d92783a856f0b0ad51c97a29476b9454fd3989a161ae3724e9e9b66bdbca2c1d8623cf741d6f17)
(k 8 13 0x117302611e62be2f271e68bce42be2625696a74a3878a78fe2851f2725b1f1c70f859272264a9471f798a723e838e393abc87a0e719d6b7918ab2d4a28ab81a0e29c7f79abc9d926578b323e0624dae79a762ec31c67585929d2b1563189718e1a5992b1f12a59c4c869664ac8de648c9726e9e879869034e64687abc2630325c96ce6264aca9a732d87853a0e43c0d4b4e6469d6d84b61a972d41661a59a8c2ac63869234ac91cb5b659a761621a55ce53d49cb50c3818a0b6cb39ca4e9d0774ea6e86a5e2ebf)))
(br 80
(k 7 14 0x6da2e36f065c73253b1c639c6cb1966396a32cc71e6b5c08dba0a2411657c5e8a98a762acb76b8db52d3d6589121a590d22ad223cabc3cad58610ea6adcab25e93a3ee721edb02de0e5691261a28c3a79ae9ea4f1763d24515272bd8e5b92f1ae108c7348c72be831716a63c8d861795055e4bb2ca0b0ca29c64ed178691755aec8787917934a8261226e58ba46c76d8c325cb51c655aede739)
(br 64
(k 8 14 0x12f5ab3c5ab9cf31ae1f433991615059e6119e739e61cf9567428d863d0f339cf561a748fb72b2ad4b224ecf39cf31ee0cc5c898c344d2745c8be745ad9430d3af50c9673245c5996ae712ef312e2068329d6acf03da2dca277233cce720652de632c6773c5d3a49d1f518835ab0c47d9e47dce2ce2ec73c8e733c4e96ac31767999e23d5322745435861867741f3a2768bb0eca590ad2ad9635ccb5d9a523590752c695a3f3b25696d35864cc6955886c9d1f23ed71279d956c308787a3ec77392d0bb308b23cc9c73a5f1f678a7b0d2b4346196a30d4625e51b0d771f798b712752d0339cf2c319e1e586b5061244d64a90ebb3623084a984d2196b33cb1e2f49)
(br 72
(br 156
(k 7 12 0x16a8bacc8ba7c4f91f48e665a94e8bbcc48e668b94edb1162ac8f5993e13b1722ca76d8af2ccab2d5e6cb13e6b88ba7473435962473329c8b15a398978693a55c5db616b1f48d1345c8bb6c1a53a39b2de6bb11f59895c3ca6c4db609f9792a51ab31f09f93c4de65050d23cab0e655aec55ad43c8591e4b5aca829d8b854e9a8ba3c9da2e9d2ae46c3246a28b5478b545c8ba2556cf)
(br 164
(k 7 10 0x35cbf6183139ccb678cf83c9c23d9629b0b6188b4cdb667c3c87a5e16a61b9e4f0d2765593332c55aeca6a7655b0dce266bf15e51b0c39a1a55aede630d4523d372ad9f1f19623cab6199e4dd0d2ad6a164891cc56cdd0d2ad7611ebf2ec11cbf478832c8693cb0d3b17)
(k 8 16 0x30cb515c5ac348b96a6789d659448b996619a429ebb458cb2ed4e40d6a39c5f996db33e828903f1cca7799b627ce736d965145acdd9e47c2bccb45106538351d465dc84141f3a9d618a720ecf1ce4bd0b7990f57c6323f3b3cd1761a743cd8615c89a3ecf478f34ed4c2bd9e1cc51a75773714e6589736cf35d9171cf1f2831361d14538cb578db3cd765a836c525acec633cc45c5d870d2c8f336c57b3c2aee6c495acb0db558e645cdb4e8db86aed121bc4e92f171e66da9c36d5e56956cb0a2a3d0d2ad5e7288f29c729176d916290ca5911f819553ac30f330cdb15e8a3988b5588d0f6554eaecd359)))
(br 164
(k 6 11 0x67a660d730aaccfa08cf83c9c5b9b62d59f0f1896065a93c3431dce2ede618f4f67c7c5f99e154309acad5d90322d6a06b6daecbf11635d43b9a8ecb4e8879853d2ace72dc81b3d8f17)
(br 172
(k 8 15 0x11f5f9aee73cc2fe2edb24e8fb3c2ee6631c9c8f2af176e5216798bfcfa762e2ec9da08cf106979565bc2cf31ca63e7d6a6b031f167d0b231cfb6750cabac687c364613aa7a665ac4d0f97879b5d6719f0d9390d394b5093a72d75b97e9d1ce6796ec78b88bafcc716acf8fdcc5d96e14c8b679e62fc739b68bb1c93a3ecfcf91722f6711345ece5950c45a2f0d0a76798f1fb9954594f5cc82aa9d4f2d7029c90f9787394f679e7819394f29c5395453a763f8922e459171aece2ee8631ccf47a3ead)
(k 8 12 0x36c73d3c6d9cf3313a738cf4facb172a63cd17b2ad45962e5a965cc8f336e5617e612d45532f4408a10a9c7d19e5d98f172d7723921a43ce73ce663cd6a614bbe044f9cf6117f33f0ac0d346395e5d9435ad962fa116173889a7443d76639974511653d95b62745fabc5f9b6bb799a43dd9645dce48c57857a76c2b2c5db616b6118e518c25ad945adf59f4118e5d99649d1f6789d18e47d9e8b097b6d76579f69e2ecc7394550d76a6ea9ea745d8412a9ca36c978853b510aa4ece4639854e21cab4ec5953dc0c2c8594f4ee4697b3cf35a8a88c2ab10d43956e71132bcf54ad0e55b6c44d751e8c740d6a30b3e8389)))))))))))
(br 76
(br 92
(br 152
(br 103
(k 8 14 0x54c8aa7c77b4c4553e868938991b5fa744ec8b26d3eaf1e62cd1346cf31e7574991ba488db1cb527432a4431c9d32ed44893a7d13a97819031265fc6e3e13b712b5550e268da440d5aaad445aa2a9157cbca7a5e0bf4e92f2f22b4f12e53cfc4ec9e0653d3f9d9033344ead44b9224e9f44e9162748b4f9a2bf8fc2c699165793d4e8c72bc29cef81a2640d7e9d3286117e9d129890c37911f5fa7463a4f3d5456b23)
(br 133
(k 8 16 0x29281927790d7aa95b514f448e3e9d88728e0612f2b49a74096a2276498953b2509f48d3a1ac1f50e5f946246b29d8189da48d79d87324463a752665093186f231cd7a883992f9938d1b9e81548c934ead421ca387a4e4bd3f524935fc54174c214755a8a7a27c6b53d5f946acc0d3b24d3a54449a741af55a893b24d3b251289f38c4b89f81a769d04fa749a34a9c4ea4cca29ca490d49afe2af30a893b2b29e3e5444aed6a7a76922b66bd453d25653a9e9d9d86127612a764a49c6125c4ed244ecec4ea4cca10e6924d5915b3b2862ab7179308ada8a7a2fe2a23669a9c933296aab)
(k 8 12 0x3048b2368a99a9725ea49429da8c6097eaf07d194f64946538ca3aaf1597a4c9792f518d127d7e4368e46dc60cb1f0b332c6e7a4bc69a1ca321a4fafe2aa72d253cbfc8ab22fd47538a8eb5597190f15f1317e49c6e7a34cbf244ad2b2308a256442458a8819a27323e87d3c8a89749d1517f038fa7cca2fc4f8e71317e68c3c39c6c1ce2638c4d1a61e8d9946894e71c944a9d25e1cc615385fc0d3a24ea79e8af71828c53a4e9d81cf4899463985f946a715a931469d81c7d8723)))
(k 8 14 0x9e9cd1510739a2a4549b9cd0722ae35b8e355c2c57489ab275a5c38cb6733363e14f0f3be7646d0d17f0b49bcc1f48f92665495154e92357b3c8fa7a8a8d35b96f46c8ab8c71aac8a98e71ade1642c93cbd9e1472712f539de5f99f1b09728ccd4488d334ad9e89752ea30f12e48c5de74914218468a7547165498934eccd15061545265390740d3a1469329c9d998b5275c62444eb44a18ac8d8635d153448988a348f6345512865e5952f99897d44a18aa4c2fea2544f52d5222fda22b62da56bf4bca3998619a7518aa745193a274f54890d68942a71865f8d1878a18ab8de618445d9a5ad9497a7479981b28c23ccb8cbd3a3cd23594599845fa2697a756a09ab58aa4444cbf4bd3ad123e8796a53e2a494b5a9f1512657ad5e62272545427e26b591d459f39))
(br 108
(br 97
(br 145
(k 8 14 0x97a1aa993a8daccaf21a4ea36a71275595710faca8a98b1c27663275992751c2c46d4e5f93615eab5149d89895284bf85b4c508a7d5d1749c9eaaa87a72c723e9f5989f9592727d364f4518f631e764dd3d5b1571f29a878a38fcad4e1312cd3a8d9575713a55a36a745c276029ca8227663275fc0c599575794227b315654e29c7f27d5752c137315654f0f25655abd3346e5e18359505399f9594c5398f88693d59d654121f314e64ee3)
(br 139
(k 8 15 0x5f50d14b4ebd4afa974517d5bd562ac89a9f6f4e89e9058e29f4ba2e0486b022ac9d7a8d70d38588f3cd434bdaf4ba290d51523791e644e06699ae34d0335cc08d266e658e0ab5e5af3d1af2544c4ed3f1f21e96a974fb78afa5b1f44e8a35e1b59236122b3859a656d4f2fd1f81849edebeaad1b0b785ab3457994f102f51822ad035909d235ea2052b45245af490af5bc89df5564e94f4ae8a8d8b367913698a130e4eace063d4565456093d48de4a2c0431eb349285af411136998121ab7d64a7d14559c491504a16b889afa44d2bb7aac89a7495d15e6116bf274c75160739)
(br 133
(k 8 18 0x24ea2a750d38c6383b92a4dcbdae4347327e3e13a3fc9d1b09d93c0d7eab28a246f2c0839a06479254edbcb7b1c8fb8d0d226305694b63f45ac95723e4111face048da44b4ae64ad16a217797a9ef522a93a3e86d644e95686a369124e8fa9f45a48a2cbd3f49d4fa091b2562e8e32751b3993f0f13f1f21a4fcfc87d3c608e3514f29fa362de869c75960447da53b2798acc4ea8a8d91b7989746d3f292808b4995154ae622ce832771893d151b6badc7a893d2c55a1b2f44e6208fa4e7322dae95a299aa1095a7d2a24f035f936a3)
(k 7 13 0x17b3d91313b1f55a968dc0cb794e57ad62cd36a5a370f098dd52a57d55aca5e073a290255a549f5194514e59a74ab818679ae5bcfd4b1664ac9e262dcb3166e316e5788f59d4c2ccb754ce3aca7298a761e2567323e978af2564ee31668f0abd663e55e5e2564f4514e97a4eab8a8d74948f942479ae735ed6519aa2d44bd8e61747333cc433ade96d0636f3))))
(br 103
(br 139
(k 7 11 0xbca4485a5e711022ccaf48e0443d66d11a240cd32b4a29ae93accaf48d244585496e34d6713398b76b91334d5e23c3695a8a88f4dceab32bd23011666b901605455799a11e4e9d5233908f5b9455988b1cdea44d2728a4de264053993acd225249322d9a2dc39916b36b8d72cd5f41)
(br 133
(k 8 15 0x2544893686a0622d2aab13608b989952226c8b80a1ea91370999d51548c9d5686927479274ea7c13f31237415459aad0a34d9133d44dcc5a250501116559473154893aaf015561ab7137516f240875204e25e471b889b4ec99c4cf5689811367a9a651917591a6b58735692b450ba369ea1af3754cea91809712d70113654dead11015dd0f93927495ea91a48914ec604e6aea9713a894f494d726f131ca80aab27a082b55539c4c4951b458651d53ad7073a9a8af511f46ee26b9e62761e1749d7a887a747b916ab11651cdd532e291c6cea43e2a9121e22cea5688b4aa6e62b31ca87946565454c44c55ad315ab328c4c541569ca519a68789877668e5604a0b0327292a8ceccd2034512356927808b32a61e4fcc536c7)
(k 8 15 0x13746c809014c51a3455140531a994b26c2a59aa2a631b15315a0adc98a4e2754654e3e87a2a35c9b24636b322a26273a993b43d3a25636af1465ad5b598af4fd273bd564c44959d6b3bd362ac9b21eb3998af2a64dab6a5acde65044dd669115a48cc45ae630f09b98c55a6122b331c3ddac4899aab52e060af4899b411335359b511525f89b2fc2fda90f21f6f2a492a6cc6372f2ce87a1a1a246d948aa7c5790268d4f0244caf336e22a78126e8691a26e5e4f927a9d643ce6ea9a46022de54ebaa589b5648d54f02a28bf48c4c3cede5949f54f024dd53246baaf21acda89031de81a349f4bc66b1c89a4e66d4d451534be269d9c95515a579ad431564eaa69ba8ab34551b14f93c0e82203b50af21d666995643d364921f4d10d4dd9c8689b97a7c7b95527dde81d4ca58ef8d8bf81d066323)))
(br 133
(br 91
(k 8 11 0xf71e646dee5f0b37b8d3978f7519cc3dcbe49cf33dc8f91ea7a5ed339c4c4796623de6719ee3cc45e0241b4ca7bde2640472d653114259d044087f68bccf793a1c1ce4e8d94644ca379949504308e62cc9f93cc5ee9b21a504435372b98955565511529593f3179b3493a2643a5e1279bde493c0460ae280a06b229697bd44bd024dd83591ea72d16922ba44d0da5d6545336a25754b4cc3f92f39c9d1ba08a5a1e1ce3693acc87a36a924f0d27e62d7)
(k 7 12 0x1cd1b11b6b946c11172752e25dee2753e1229f1228f68acc3dcd1097b5d133991f45cf748b4d6615951495cc65e24a8bcbc98a563e2553ed712a27dee9b6394112b6bcc48192b6bd446384fcc551505aead6695125e93a6c2f9315454166b8c24f316684f966751952227d374b5231bc934dbdc544da4e91b49cce26f3154448d05ee4c4a0a625d1bc9345b5d7eab))
(br 139
(k 7 12 0x35e82af08da9c9f2bdaec12b2292652549da284ba1c46e4e9168acc598872bda65948d27de627ea2c4d334edae51479bd4cda48d744c28b6527de669b444fa5e810af699e6575276bc06b20ab46a5f130d389889a356527d2f6bc04a19c9132bc47b3459bdca290e57b4c66a2657bbc89a66ada9624e57c4c9ecccd3558f533545959458db5e82b7)
(k 8 15 0x226d7179a0aa24ee62285318aa1e24b31545418dabc8fa1e9d90f2449b98898bbcab136a77190329ca125650c4ca8a624d8a5c0c9553c6dae47c8a8e7532268aaad452624592b1b57b045493e2624f23e989944fd312864e9bd0454e7e50696ef29693cac40a82515373366268aa62633450d94256d166a8b5322693846d8d2766a8b4113b66a8b5111623dde54866a96ef2a6820e6ef2a6a7318d87f23c47cdc81305512b266d25391de5493f31878cd4c48b2a49f8aadc47dc65592f54d418d90210facde47aab2a2d249791ba0943a9cc4ca564910cb31368e32633746c8fa37454a8af236913a832a453a2a6a0a1c43cca9b22650636d75b90f13789a1c8d89d46e1e9126da2b3)))))
(br 128
(br 103
(br 90
(k 7 12 0x51b0cf30c355a6f171ae43c2c1de3e8192640d1f4388fa1e4e34ce51e4559c648ea65461a416189bc7dae13e61939a0c8c9bc5cad9572f57d6481a7696897a468f282a492f48eb281a990b4bd2315f3d559272be6e9124e2acc71ae43cde3e40c93206af47e5e2ae93b0c8fa1c4fa06912be4731)
(br 84
(k 8 14 0x26caf35c919e68bc9c6b96743d0347c81a3f276391335d6e53d2743448d0f6dcdc2d8d64da9e9da4ee312fcab029c9ae38d2393a76ab579f4454953950e24cb72cce64d90344c9b93849adc8fafdae2071543c2cd77505b689c5c4fa82f322a1af73b88d7a0a7221b134fdc647e0630e8fde549a189b79cbd5f450fa57927156af328af8aa446b9366396e47d5e0ad26d5f1343c57c8c9797f1f2290317e57bcc2ad5e8fcbe2a2bd1f6048fd252b31)
(k 8 13 0x18952432a92192b2a4d45390c35192e48d5e26c51b0cafc081d55e2be1b5936b811e64ad16723d0bf30d4644d27638a74b886914f52543e9eaa4923ac9947a9d55e793024592e24648c4f25db6453d4604fa7a8f5c4a926512f36cfa7a9d436cfa95579240cabf30d462ad5e910b78992345d4b4f445e8aa99e47f618b34d85590f1f2b2a2b0d2720621e3f316388d1b4c30bf329ead34889121d2e50d1f4c41949222e8fbd4f2369cc8fa62c710f97a4e564f591a62e321e9791347cb38b87aa629f5052f91cdd5ead)))
(br 121
(br 97
(k 7 11 0x2622bece9544c5696a27d394eafc5393e5b877afaab5912e5b94e2d4a1276fa276aa51e5aa30952fc50a8e3e89b5c99aae28d4e10e5389729c9613a757e226a36b855c7d131571557cbc89843d6457a5513156a38f85196e53a7c55abe2b2709727cb534caf55855b04afa2a1a266f527aa7ab7030b346a7a93abd3b17)
(br 95
(k 8 15 0x12b12fa2ab259c75349455650e28d4f58d591824e9d4b548c7c2463e2465f1509d348774887728eb3232b23490e25ca34889728d262b448a5e5b1325a4de462747f25e2e2ac479564e9a43aace912063f92e878fbd424e2651454cdcab0a935a8e4ba763e34e2ed727e8b8ad9565ace48bace71aa68e514e3ae88ba3d5a2569d23ca2ab30d38d2eaf1239b8af869c640c9f559235f48f95f6710eb738d5234c9f9eea92bd5a44d2b2aa549ee4fc7c81a9654c8d3b31)
(k 8 17 0x49d1f15f17284b524e8f8938ba74ca9eaa886d96e7311f9bd4c7aa74939eaab29ee3c0893dac8fd3e624f455d4c938e649d57371268aaaa9ea74e312a8ad14654fa7a973a2dc46b8d73e91348a8b5111f4569e49ed654c8fa2a9f42ebb31cc8eb49cb9d3c554ea69244a79c6454d248e044bca352d56a988bdc53af51378f92f4997d578af2b6b2a9f1f49e5b4522a2be4e919378fcc6f24dcab1179b95671e042af02912e64bd146b96e8bbd48fcc69245c4556e4554e6b11f45e6ea9973a29c75d24e89a2e9716e558b7a99c731acb0427e3e8b91545d6e15f592456ad313e4dc9d2ace35391f45c9b12e4fd47131ea3b95244d2e51c9d6e21c8693e53bac9b04ea7ca78f8978bbd47a8fa4d897489d566d1)))
(br 97
(br 139
(k 8 15 0x1ca60d650b1830d1ca5655f4515a4cdea53e76498e51668d4f55e9d216a29c1167732e68589d9b683a3ea72ceb36f2b7454e89f27a4ac1c286e6276b31313abf09d97c7d57033022df273e8b527a9daca8a274ad13d4aa85b656430aff4583b1c53d63c09133e91fac8a0843c118247d5b5942e8a60447ee6915bcc72fe728bf20d1b454e8af1ad3d15e9555b4c5b96612ac7509592456a2fd034ec5fc7ca793ef524d3ad7)
(br 145
(k 8 14 0x10d4ea9ca7b1c42c9329d8e31d3a2fea6d30b721d3a63b6c1cd154e55e31ca7498c72d4af50b8c31e162861e4ccc72bdc605993653cc54f63caca6afe062bcbf2ddd72f18e2754e16a57cbd2a29d4655ca75f8c72ac63ad46394e9dac82750ebf08aafca34ea9c4aa5e21a77acb1dd659d132fc5fedea9d64a369c7c505794e53a15f6f15f5d09da6ce62642c4ea8e9e9d8792448116f54da657ab413eba55d33398ab81b0439a7229c55afc8f81a76b30725a5095e4f4aca7b0715f5b53c42c8b2ad3abf818a12bd3b718bf53dd727)
(k 8 13 0x24c4aa84b99ae51cb428476276e651cac718d74797b2069f53c979af394e8a69d4b72bcad63c4c4c53389830aa6a7c4ca9c3ca39690f95c340ed7313d56d64a3878af55d03978a327649a760f1510f4b63e89a4e49c8f94193e245c5ea4892798e64898b78fd653a47c5fa0f6f558396e687c7ca4cacac9635745093b2798e64518799388faf2a4cc4c247d2b49cfe283274edbd8e4b50f23e5b3d4ac956539a493127665494aa8443da61b6a763ab44bca3818a339a4e5ed335ad4fa4881c9eb29da28a144ca0cac9d94327718c725a95cbd4f17381c7c9885fdcd55a4891acc9e1b0b)))
(br 91
(k 8 15 0x4b49b08d4f55e9d854a72693d47718553969371f5313d49550c4c54e5a509314d92b4dd5e4b52f6bc3c3ae921469b3ae761a66b1f489a3d3157c5419475579454c582509394546b994754ec342ce4e9ba4649da221d7e184439cc9707d21eba13f373989f4bc4da64ad134c5b6246c109d93a464cd3755541a489796afdd628aa124c3b8fb1f09391bac50a0e525d72717350a928fcc58e4b51f25a97c3c47a6e8f8d212a8b2ccab549315a9422268b2ac3bacd3b276bc2c2bc970891fd5e89b05b65f8a2a84af49d8e1f53b0faa2a84274ee5154135abda64fd3b283330a139a1e24ca199c2c9f88d4f55e2864f1313ab313a5589d9db4daf17)
(br 109
(br 99
(k 7 11 0x1234acaba9249c545595a1fc9d549262a4ad9687d5143a92aab2b5431321e44d0f97893524a295653a862ed708ba1b4f35c3ba7b133487328e7728cfa45d152728aa74adac90d1471525e286570f45e8aaf2d62bc9312aa18989b09d3ba7a51abd5712aa1918a155d499590f4bd4724d5752454abe2b31)
(k 8 16 0x3ade45583291b37579174569222ed70e345abef235c57d246be64838108924d496647a3acd7ba886dc5511ae75d2486e677a4546be6457a0ea79d66bde72a7d1564344bcea3fa3d5e9111715b1292b155788aa2eafcc8d722eafa4d147b90f2e6a7ad72f579af3112f71849c5e6e4568a5191512f1755d646b90d4ce1e2762e21af70f54bc5c9da270f6884ec3d1769acc578751952223cf24b444a8a0d649913375151e4c61a71abc988ea44a7c75a8a4de62ab6085591eeb1c643d2345d1eaf5686129c48cd653cdc26323454a2c5cd654c8ad14fe8f0694e55ee322a91a2eab54891aaea495396bac43cee9e94746917a095924487a2e8ad165eaf11343e5a1d62ed710e29d226b923aba924990f4ac54c8d5f3111e5992f4dd079189bd3d238bbd53abf))
(k 6 12 0x8bb4cb51c669b043e92f0c2a9a4e957591f27c50cbdae0eaa89432f25a954db1c0ba91d9c7522c989665f1529b0ce8394e9175893bd5c622c49a75aebf))))))
(br 104
(br 152
(br 103
(k 6 9 0x2369130c46d2261d245193a5489d2a4ef3b10d91a4c4b93a39885c9d0e2744ea8d8628ca948c7c157274e859a761ef523649d478993b1ee1e23ee350c26e1e8fc4c87c6e5e46d0d1274fc3e46af)
(k 8 15 0xad51d2f0a3275ee525df2b2922755f2717148a56569c6275795a67a1472b244ad7bc6c9d9734edc64ec4c4791b7b832dcc9e8ef572a349285c624eaf4ed3b0f087abe2a21eaf4e82be2aa893b69566ae566770d14e4e8a72767a71848936b32dc3291e4eafdee3dc489369ba8aa7166e323e9da761e1d53d2dcbf1fce317e9d24ca113b3b89a1af32f2a8a7a4e89d92b57b8c86a9c2fd5e9d6d97913b3d47d8723166498a73d49330424d3abfa49422b423686a454eb30a929e3647a1a4eafde643d1f23686afca49d64fd6f46da6c76191f4dd0d31c638cd31ef27513b5249e26ce647d3b66d44b4952718f7a998f3d0a95a67626e93155b92712669b1c8f8fe4e93779afc8fa9c9e9a671add570b))
(br 156
(k 8 14 0x29c2be2687b8c83a6644dc69d23e95a87152469389d92650b8e26166e328a9d8789d13a651d61a15f0d2e7795245259b810f743d5f450c3328b33aa462adb15a5997e24c9d33e2ad45b2af24ec7c49a3e4ed1cb48ee1093b53ee69fc558644d474cc959571f2c69da9f155bc5c2aca91669d89a1a44e2a245458790743cb336c47d5e93b8c56ca2ab248dcd5e7a89d96a3f139782ad5f1315eb31de87b0e2e146c30954bd56af0abb293e97897abca925e9dc1855abca90e3559b69da0923131c636c8b4ec3c578c34ec5c8f8afa1c5646cf21e86849942978989d4357e2aca733ce31ea9d6184363e71de47554461a7566f3)
(br 164
(br 121
(k 7 10 0x913d4cd137a2de45b97e8916e61a4e30e762ce47966a77acf49d9d7510b333dea1c6b39391f38d9a47c51b3ce361c3ca595226e7630451922b3938b375893c6d870b23e3d44d1d6f226693aad3723f45b291246cab4de7b17)
(k 8 13 0x95922568bd912a7a3a663dc24a9c9d9e897abcc371c6c669455787b27aa8d5d2b718af267274ec3c8da1e6192b4ddd616ef7187071670f9d866de5672365593a7d0ee57ace4e28659cac8793f37a2c545652559a8e23cab5145fa766646cab4dc9d9e89ba8b651ed418a9655e4932fe46a4e9d24e2eb6599d1c4ecf51f28a3036fb9c558616669bdca2ccd1f15e4d8de2bc9b44c556f1709d5f8f5598639ee871ee4dcec52da66dbd56e0650fa48a757eeb559151156995641d3a63dbc49d4bac92745702e317e348fa489eb1b61c2c8da2a2dc8dcb51f9392f2371757887c5c8dc2d8615f171462a6b330d3b0b16661c3deacf))
(br 168
(br 172
(k 7 11 0x1071c70f43447d07b79c68690d4ec56c4ccd5b93b19a488cd56c7d2d55c2c87899cec48c7c879ca4acb6264d85c60e7ba1f2357b3c5c49bd8e26868af4b61edb0cd8f81d5231f4ec7bcb62630c9b87829dee5fbacc319a451d61af3)
(k 8 15 0x6dced4f0a39da6c53d9eaf1b679bac10db89e49d4f8db33e1e30ceb79ef4275b6798f333e3e53cebabe5479b36676de75832e75556089330c9b2bceb1e8af4e94f21679cac67c7c75d54fb811b624de66783ab6d0b33e2a15ecf23e9d926f3328cf72a44b190d276b71478faaa86aae16495555f49bc35b623e7523e4579b343dc274ad95866c366e4aeb715255b625d811cccd194e57999d6059f4507352d15619155599e3ad3b6d9134342ae3e47e770b11f228eaf36689692a5962adb1863990fb799af3a2da4a78db3cdd60973d8f369a2b1f2c6a79d64a9cb2dca947186e5246f31e661d8c579874f1b679baf021b667abc3acc37999e3ad1385c7c7999e72cb52230296b6c15f23b9b028f96f25e5acf0913ac39b0e3e33ceb30e5af3a298110d10db1aacb78fc2c8fbcd9b79))
(k 8 16 0x7a92696bacd338c4353e9584ac54911c55a13e48abca14b46055eabe249eda5596084b53e95a7424e2a912a57e2753d0a7579266522685bd42b55e44d271559b6c56851a4d2d5f84ecb4a117e53c2ce34f566f3107939ee53856abe2a46d0d79896a1c609462a52696c4c49ea655a6ef510286b36161b66998f0b12649e5a57bdc66a4ea74562eb71c64ea2a003812467a594839eb455d52d123b994631d0785e06f243489ccce34f6b238d3d4548398e71ade8da1b0bb4b0c1536530d2618645d669d12493da45192e59a45ea27c912b4953d4a7c9cc3969711334fd1cad1569145d1b0a997a3691b8c4f91b48bdc5ba4e549222ae5e8bc1d5ecf)))))
(br 152
(br 121
(br 78
(k 7 12 0x10f4551f4ec35cce7588aa44d75fc0c85a1ef51ae931158f9ea4989eacca327a51a9e07992eaa090f1ea6be26e2aaaa48fa764990f7ada48d9233bc8aa7cb8aa63e4991f4f607791ee47ea63dd0b9b91330dc759)
(k 8 14 0xe321671d0447dc7550bf8f8bf4ae1671da4b8942468279a71f21aa74a91f40cf53291f0c44fbd48d2167ba3e951ea578a78f9947246c3f9271f1568da9c8d9b62bd66e33ade4a08afd17022beadb8cadaaeea2e76315e8fd7c8fd6ee253cd327eba29cb8a8b6b1262fc872cd5f41c48b9a845f927b989fc0abc53c0cb9c7ef2504558db1d48d71a8b811de505c647d57751de13677284af93a3f792969da168d9c655a8b71a485ba044995e8fa76e309b2fea62bdc640caf32aaeb31512653d5d7b8af71a1640caf538f729c95c2cea2ac9f29ce316c53c0caf328a72bc2bdc6a29566710f3ba0650973579f48195ebf25e931c655d662b5114e3dca75f96b505794988b36c8facdc65e559a98a1143150d2653d5573d))
(br 133
(k 8 14 0x754553d0912d4ea9f0d6a928c438974188b1ac8f20d3e549469d0ea8aaa235d3a4544891e3ea74d34909b35e922cee6930d7a8a7aa122a254bc9d471cf49593e9d7a89d1af7313a8ad252638cc724e2ce36d78f8934544796653a74accf67635c751af514f44dc5542b70e38789593f2f4fc9ea57476389d40c8aa864e27d033ac95b8e3e6d55127449adec74351b1264eaa3456bb0c5c5225c43d1d49120e8e5253b24ef547ca14f8a72d4c350656ab)
(k 8 13 0x15740c8d83a9a483878c0c4d2f49d03a3de495a4a4ad6b51206b9a7620d2b8d8b587cf452d2b4ee1e1c695d453d8dbdc61a2643d1b7b82fd6a49a771327681c6e7a9d195618af24d03b59472449fa090f23687dcc931264ec0f3243d7324c63a1f03bc89f43d7130c8791b77dac93d069240c912fe9f5c44793a63c3eb31521e9590f04fb1cab81a36a7093a9e069d9e887d453d2749e843c0d3b5921f798f90f4ac87bdc81a75b723)))
(br 97
(k 7 14 0x334af19b0315d9ebd43d5c69ee247aa669e9c75927a8a93a4f51327b895a70224d0322aaf3ea8a42dea54ce3516b21f545624a2d6722590954cc4993b3d4562e274e379853cf51538e4625eb2a5a9340ca29c655bd6177927a79a464993f7193d1d4334b5a88ea9ee24c09ea66a8b7911e9fda6166753d1e7798aa849989d9ea2a455b638c93c55e624e75a9e3ee04911c75915671bd61749)
(br 121
(k 8 13 0x35d9d5544ee554521aaa9f48588be25694ebd499aa2b2a7aaad64c099a2768a4f49d7a8e34f7121c713ace448b9aeb2853c9e0624cf718189a1a8db8c8da9d5e9691748c71c4deb7920650d2b274a7968b744ceb35d264f43361a29ee329ddea191b9ede471a1d5e16e53c2c7195657c4dea8926e2066f5657ac9e1635ceb33636868af15f278ad2442d156564e5cd2d899270952ccea254b38ac4cfa29315668e32ac35e1653cddeaa1)
(k 8 13 0x34c699ea5095e4ad26f7274286563366634e8e9ea9d151367589ee05596b91333492a56d74990d44d2b9694f4949d29e34e57451a66ba5753112a4cdc9392b4a966e37a859b4ce31c71318e71c9cd75092b25a495434f5eb792247592b4f493d95eb4918e699c6a155c2c758c7938308b67f96a0644d27335420ab9399a45cef491ae2ae4ea125648a2e86abdee3accd44c8ba36f721a89ccd261034dc9c40e2693d1c1dca140e4e8328a66cadc6266968ee49a06d720696c4cac9223e8ee968d75647d16a9181c9d3a0b249e93470436268957a929f2462adb))))))))
(br 64
(br 108
(br 160
(br 97
(k 7 13 0x10b48c21e7a898b329d2b1727ae7302349eaa29644f64ea78e748917ac9eb490f334e2e49c27de669c5d2245d1a33d2708753c5d2ad116628cb78585ba5e1eaa72de7a6b21c4fd6653a562e49d458d8a3206b3166b789a74468e7344415252acd127919ce1748990e672dc8f8b94f1ae939157388f8b957021af0b48c6bc5dea10ee7668d734c4ad2a66c2d2339e8aa1)
(k 8 14 0x12acd7b94e335ae77accbb14e49d760879399a6bc5d1559a7c71821e4e669af1744d9624689b2c89a92c10978bb45665d8cd25c525ea66b1c5558e3d51349d66f719659976d785aac6891646877e04f55093a35ccd548d733636334a11aea98a94556453d4511f5943c9cb39664793a11ad150bd44d93a50952d73361615215542274ef598a92750f131664793a31d42f50655387f2ed4229c8d195524f469cbc939531321d3ad73362eb71271d56649d762ed2a45cc712a51913a5a062b3553ce4eb323689a2eb74e81bcbb2ad2b6116e8922f496688d274a291280c4c44a0222b59246932708acd54b3c29cb0a92b3608a95d84e9531b5b92f52d5919e639768726c91938950aa4aa8450aaca92dd9ae7))
(br 164
(br 115
(k 8 12 0x8fd3d0d18699d456116ecd2a41a9ae53d86c107353d8635e8a5485d122551464391f9e94f3c995721d4956698422f59618acb5cc36088726d5246d0d47c8da3f3353c86b0c9e879b893db088714e55cbd83175c8b918695136a966914609861822dc8248b5ca7c9ca58735ec8bd3e7ac3c085b93d53d82d723ea191f45d3ac3ac82862ea7a66bb15955946c32dd9bb113d5d51b15f33e9f5127aacace66d857230c2a8dab933542146c32dd3a30cb924e911866bd658325)
(br 103
(k 7 12 0x254254a3599565ba74a5ae492a66a7aa449d665d8bb4a99a1a32713f252c3155c92554bcc61835ec268ae33d5c848bdd3a4f4f75487a98e599569d4a89f2677730c5c92b7166c5c1875918699d154fb88a7a4ab9336a230d2721e8dae5a32f)
(br 121
(k 8 13 0x4bd666bae44bd6651b04bb22e4d92d938cd0939747568a44955989b0d7ac8d148a8b2722ef56091f22aa722a8fd3c8f9ae71ccc25d664f5771725e85a2ed122e43d1f45d76719af255ca7c4554e68927998659772735c9ea5eb908fe253e97b362e45ce31275c99ab332cbb92aac6b93652ca35c9422e55235ca12aaacae492aa6a61172e917494dab92a53e0f29eae4f522a8bb351ab70970ea9f8b8b3879271564fc5c489770f4a8a5cf4a303ab4702910ab8bbd445e7a55aa671d6452e2e958cb53e3f45608d749d2f25e8792fbd9744b956519cc8f92f87a2a4bd3d8ba7c43946978ce47eb22ec9f8bd3d7224495669270a32a8dbb1494b933542c3)
(k 7 13 0x2e47bcccd118e7b8b96bc943dc8ba78b968a6621c6baac6bcee4a28a52d27304b8aa6b2d71ae4953a2969790ed754bd46b92f69ae42ad1a54b362eb72b23192d46d1547d0e23e639d493a1f0649d1f53e7635cc75595929f2fa688725424aa12e41eab74e9ae7a274a5a850e3065e0f69d2852ad72ca4fab646dae2c64eacc27a3cd7a78952849ea96a72ad968fc0c86aca2dd3ea7b4e2ec3))))
(br 168
(br 115
(k 7 12 0x2756e42d1b60b5c81a360b381c8d1f46c51c353a47caea4b8151542c308721e8fa37952368fa1a455391f435862373d4ae6606543abe67d3c52e1e85a1a489cb599292b0653ca5e43c3ebab926623516379861bd332348a4a8eacd)
(k 8 13 0x31c45d75330cd7b845a84b96bc944bc8726e26345252b2c1275ea284c16b8e335d7266adc5344b8eeab4ec71996b78f843ae61e21d4d4ec8f8b995b4c8fc0d8e52d132aaa5cbc956b83bc7c69adc819c6a70acc7e06c791b0c61a266b8c3c084badcb37a8c34884f96ef544c87a5ec3236d7608539ae12e81a96a787b0c30e064bacc30d2539a964badd3a2acb70874f99c21d3e510d74f91f6196f591ae619265b9944bd4e495373bc92c7d3e21e7325d6e5d21e5b9ae8d5c8c316eb91ee6ba345bbd453d336b8f735d1a451d59af30755983ac4d7642d2a09585a5eab18663a9ca589528e06b314e44e4ab74e9594951346c8997656606a5c8c26d0e53e970b18668893164915564a53cbd724cc8b1bcf5133b88b2452349129e99a559acf))
(br 172
(br 115
(k 7 13 0x35d55224c2a4aaa98567555d0ae487a1a27ac32e62e8a91517245e692722a93b5ca1b0ccdd8903434a7c9c35e7b1721aa7c572a0e587a2eb9122c11ae2de4e9d92d8461860a54a9152210f7553889b35ccd448c324ad722e9d2a4cdb0866946552455514f85aca2bb179eb95738119a6b93d47d8613f8b91791cf49ec7c61a9f0d5c9434348b9958acf6c37113d53c9b38c558ce5b9158701)
(br 97
(k 8 14 0x12324ef329e898d315f5393ed73ce7a92c5c3aa46798798aab38b9c489a46858f38b85593e47c2cb7aa62cca33289b3abcd2247ce326c8baac8b96f38e1ea728d2ad12e210e55914d12765599f25858c7206872ac85a0689b3e4611e27d668fc0c53956d310ea5966245564f53ed78b867d0d4f24aa1a264f54347d3e21ce627c9ba79b423e9f25e1e25c25e16a59769f8ba265d79ae4226d731d665196e4bd9e34ccf1cd4b49c4944110f0153c0e4624ed70970ab4ee7a8fa7e0624a911edaeb31a652d276b93d4955b1339ea4a80accd747e06a714eb78b8d712ebd86b1e53ea7acc5864a7193d494afa97018ba3ea728c2cc8280adde69d1765191a1d522cd)
(k 8 15 0x24e699168ba4ac71164be665864ad724af7127599135d8ab21ebb4a89294cc729c879366ba26a58d744e064964eb34e97126692d859a48c6bc5c329cb812c3715488be552522e0aa915564aaee0485a1ed115dbb8a5b46164ccd129e5f715cb3c5c9766686b94b77e24f635cf7858d130501978d7a992704dc9d966bb04669274daec6b93629d2a4893ab308a7a8aa21c9294e8baccd736859c3d0b217172eae53e274a9152bb24a57702b8853975a2b96786bb04879ee4fa5e22e16b313689aec0d19ea4b2f42cba50cb335ccab949bcca991a978c129eaea2c5cb445c9614e8d760c9489a0333859132c2d70b37a87352d276ba7444ec2a93347793344dae69ae62e2e4a93349d2c2585824953a2ab1f495730b13a548550d66d175729f112456c24e88ad8552175553957280d4de6b7)))
(k 7 11 0x1131569509522a7463a1a3452a18639dbc61c0d3a44c5d25429cab61a74d3951565b9e6ca8b79e9521e73d4e89d31cb34abd42ede66790b39d423cc5992a450c32cde6d14e975175534514e559455d82ed9f0b22ef348889adc5997691227450655bbd552166f324e22f3d44d6648d4e51b0cb3a7a5198ee70d4914d245deaa2add3b61)))))
(br 128
(br 84
(k 8 12 0x2435f1d64893f3b1224dc5c47d262b53ef323e27e2e2449b7384fc4de6ab2420fa39bcc1bd1f39c5e2648489bcdd6b710b2fa22549b3942f3558338e251a1c9785d21e16ab5d9334eca0a6644e9a485139d90f43c2c5aa6647d464395d504b589bcc9ea5e27e4208a329a432d1627175bb5c4f89f8f24ec9ceb43893c5c3088a3296b4122e5ab9d562830b10789a4f175bb1c519ee282a4c9d0e5c53b32c65e54b892dcae662631c87a76bb2cd3624e8744c89dc421e4e17cb789d0422daf49a288729e9eb5c229ca9b10e6b937992825573b891ae4dd26621bd172b48b8f722cca8aaec8ba42a0a2ab31414864e8999d226d48c662b520e87a3e35d278b8f38ad2522cf)
(br 164
(br 80
(k 5 7 0x950e73cf32a89f4558d723ec3738d379cc4738d75b89527655b9c4ac5d8745)
(br 86
(k 7 13 0x5db3ccb4eceb25e42d2ac307386586758c33af9212ac348d6421d867588a122c34ad1473843c7d9e79cc487a2ef51964ec47d279db9cac8d3489eb17618c31a69f79865b0c1955993a62b524e8fa2ec734d9e0e70cb0ceb1d74524f315b9e42450e9d96e4cd2b47d5631dce18e69b0c619eab78b85bb4c8fa2ebb799a439cf37594323dea89)
(k 8 13 0x2ccbb32c539362ca8c1e4eaa6a765050eb70bb30ccb4b52ba0a66ab16e19c8fabe4f676b728d861131f658c363b9c6598e32d562ec3c9ec4f5273c82fa3e4f9e56655b2d8617693a7699b5c838874f596c33d56f1704dc9ceb5d8790b73ea8a7a925861568bb0c13e55892bb2ce3e2ee2ef333d2222ec34eb4445cc2a888bb5ceb448679ce79b5ceb12a4ae9697b0c92175596968722e59dce79a54f7227521275593ef322e8f88b3dd2d93b3ca5887d2d674a94f97b0c49d9e23c9d43586591d62549d619e5226b5a567421e4e7591743d1f61dd461e148ba2a47d8675e64799ce49d9e5854f1dd8630cb2910f3439d647d17619e6b20923cb0c97b3c6b98630d7353ce34ac923cb9e62b5)))
(br 172
(br 90
(k 8 12 0xe344cd71c6eb15338d8721322de8f31ae75b9f2abad447393a30ce73cea686a4433e6e33ea68690d19f97614ee3ccb73ac73b0dc6245a39d09230ce7488b730ce7a8d941f59e0c5655b9e64864e12e4a94ecf1338593373aac65885c85ceb76b8b73cce775a245b9e649cf339d2244c799cf27438e7758734550313a4f9472724e5513e73a4440d2791a1673cc4b3a6232d672453147a861cf5331e3e310e72287738cab9d0932baea4192220d958679)
(k 8 15 0x8ba66cb2ec65a24449665dbcc1a4b311744aad961e58ee714ea08d7998afa76d77392747cd312193b5de655d3b47cf50cb47cf544e6444ade9b98f21136798badc27d1f4a8aa1f48a2ac96469ca2549b32c4a936bb0fab72c271a4e46a9e424882a9c46709749d2a66551484fab727a71acc659ce34a9c20f233cce7a88f34890754e42a32c89190f5151f8bb2c65b9c3ce2e7383dbd439dea718d4523cc8ab310743c87c5d9649a3e73adc3d4cb39d4e4da8cf2c318e5b851b0d3a30c53bcc3ca56a21e6b30bb2cca7678cf24cc32cde659049bcd76559a522d11962970b23e3a8e39d9073ad0f2313a6998f176188fa2ec3798cb10f1f5b8729464eb0c27a9693b1dce2ec73a16c71e6d316e30d3a39d8e791e6114bb34cc761c84618f779917394cb73a44d250c67c7c871e6eb0e76389d5bbd512ad))
(k 6 8 0x1a2cf0d74e942e714235ceb5a976f30b74e95a32cb7284ad909a430861b08f3a8a422ad171564fbcc63b9d3a39cf3509f41cec7508b74e853917515055af5))))
(br 104
(br 164
(br 103
(k 6 11 0x32c32d2232cfaa2c9c4d82ce1f0b3cd23312964ab0cf50cb93865c9d0e45d154c5274d8cb24cc7216a3618c31274eacdea791ea890f53c8915d94b22e22cf4a7cbd6ab9)
(br 121
(k 7 13 0x779747316a334f22d4925cadc5b9de52ccd8baac8ba4c4f9862c7172625b9870f249d45589b3acb93d61612aab2dc9f8b88fade1e24cab1564fc5c4d9d67a9730b16f0fe4a243dc9f166b793a562dcef8d8b957c66973698f89bd2ccd2e5810b360b02f50ef32ece508b959c9c5cd3d598b8cd3d4b92c65853793a767a8bb5ca7c5d8f229d1f38cbb5cb0e1f3d0c35b8b91729f2dcf7858b9172c32de1f51)
(k 8 12 0x3dccb19693a629b0923492af51a6b91969d9d649662255ea297651414392b1519663a3f3d3489b3acf54491f495335caac2a91523f3d608cb4896f52d150ea43e0c8aa9693cec93d34f243ca8ace954bd4b2495124f654f5155cb0c639a6658c7166698bb77a0ecd197273d469ae56e1cc48d94a5c5460a36659df3d0ea61d63304d3b289f32d3a3354b8a9243a91fb28c746e7a51465d64f54e9458a9e4a58d3b2a2a9eae58717)))
(br 160
(k 7 12 0x3d43d50e558c18badc5b9de2b93dba8cb41bcccf13a9e9173bd260ada8923133d59e22e9332cf56189eb056e30cb72ba45f033d3488badcaaaa2cf0324f50b44d82a8bcd13590cf126c34ea7a2362ae162dcc38bcf430e2f153492724e3ad2755c2c55926143275bbcc93b3d1369)
(br 152
(k 8 12 0x4f49d15a4e934a1926a12262ee36690935b84e95c83134a1618a1254b5454d30b28649872a749acf09d5991f5692609b0b5b9230ae4189a7ac2d862173d5449d13a4d674f567849a44ad30c6196f0b33a7ab3c71aa73d23e659ea498c1c4c9baa6913d59e216cb47c933d5869d2c8ae9770b34d6447ea29e8b724c9d89f38ca78f9275109f5d94e49cf5e624c5b8b59e8f356c5712256ab2b4dd6a31f858792764f63ebb10ba8a2a9ead59eb9)
(k 8 13 0xcd1ee5092af51d67aaac759ea668b72b8eb15545336ea3d506f333c58cc32259a1422d47544b35457994567da4a69074395638c4fc7c4f96b4958e8788783b0c4195a6392553dc6b7858ab30c21ca74de16246269f13f0f14e878931f66eb721e4bd538dbbde61842ea443090b3cb1c96a764be9eb567ae42750e3a9723c8e3434792e45a95a334f243d125cadc8f96e39512ab8591f23e9bcb4489123c9361e5862ed732323e56d1f53d9d9689d7acbd9e3d42dd9a97a4a96c2cc1859a7cc348c4c4893b0d1ea134f54b61624583898b5869e442d2624ace8e44899a4d4f63e7aae45b99e53a4a89a1a87a25e759))))
(br 92
(br 152
(br 158
(k 7 11 0x77cec81a1cab0a147d0ea6a7629d565ac9dd3d6f0b17635ed613ebb618bba78aea7c9da3e50b0c77a5ed32c28db5d4ef318643ce347c55c2d6a09f2e9546050e4f99427cba32ad48db5c81a36c353b9c6189f42d2345845154910f2c72467385757cad22aa54e244a7dc4ad29a59d4d21e9397453956b259ed23123e29e467394385ee4738e749ca791e056acf)
(k 8 14 0xe733c396ea114e51b47d2f6652b70ec3186b52aabac9451ce3799477385a94e92cbc97b0ce7678c32d52585ee4146451958639cc35a8cf92d248f9c653d2521ebb12b2b63e43d0da3a9ce37989f16ac31c695adc558b561a4435de65596b551ae4f83296b3b619563356ead858859762b5c72530ca79c6958612e8ca56865395861952b2b5aea70ab08ad5ce08b6696a9f29c4da4453d9a29cba5cd6153ce33e94f13ee35ad5459ede49ab2ad67d4435cc79d8872b56e5589595a932ece31175d17671b0c778fa3bd7671d3c4993e3e91a24c9f2c8d74891f24ca7aba309949090e1556a9de627d5d53ca730c24ee638c9340eae2d4a78fcbc97a7ea7a76a4c2d9f15))
(br 138
(k 6 9 0x3bcd71666088fa9dae9f21648aac538d731e165855d15b695662e91b0c8f91f56adc3cd2650cb1cf60644d4f50d379da3ecf)
(br 68
(k 7 11 0xd32668bb5c6988ba671f6b8ef35d2619abb38cd74fbccb0ad2ac892d6442aa99a45d8e41ce555485a1c8b94e9314e9f6bb9c27c8fb5e1635dce1eacd35cd379adc798f517487478f32ec45a7e3e2ec9f35855114b56b83091422ad4f510845a7c41b1cd31e66bad4938bb6b914acbd6aa1a6453d55acf)
(br 168
(k 7 10 0x107183438d7a6a7624b1f23e50926d7558569ae611433d5bc2c14ec33353e226c327dde14f1f5b89f24ca76bbcc6b8932ec3adaea78d899aece313d609aea78193329c9dad443a774f85b9c9d9ea7393b3d70a40cf5207995a6de33a8f2cd551e673c7cd74984df732526f9d3d6b225cd315ac72ee5acf)
(br 158
(k 8 15 0x35cb0a365561640ca13d646c31ae6193e30c9f919172a616cf19e4ed1f28616b721645d4b57d861af8b38d374fbccba9ca154f53978a714ca152cfd78cf2ab0b38c72aeeae28cbb33c8da6ed753b9c6b8a72ec58eab0b0f553c8d861de53b0cd310b49b5de63ccaaa470b5b8819eb55153819eb234dd9e53c6bd755517546d9faf2eaaeaabc52baaa8aa329a95855d5556a72d5c1d71b3953f6b99ea773ee46b8a72ecb1ae70b17723618ef29cd71866ba7de61430b14f175b91f247033d59e57c72dd4afa8e57d47b88b572d847a9ca2dc8a5ad55cf9913b49d4e5d96e14e5db0c8ba7de61260e26094673126b58f96b45d3e9fb0c35c9f8b91f92aac9d9178f942b78589f30cf323e2a67681c2d9e45c51a9c539145d8eb4ed4ee52769393b49cba58d2722ad5cf69)
(k 7 12 0xa3c7c85987132af252b669cb5a3d7424b7b17473ad68f75236cb9c656a6e9289340e2633ce77ad54718c389a0f4d19e5b90744c46deb551eb43619470f58dac75d2c693dd555738a1d8c92dd54d55617b919e739ae798d72695a13655114b5aa8b733e4b69))))))
(br 144
(br 84
(k 8 12 0x9ea7c8335c6baec35d120d298b5c919e995150d7448d79ea2ab514e305ae196f735d563d5151ae659769d4fbcc6390747c212462a1af591ae7d0fa652d463bd512334c72ec4c4ca7a96b8908a5ada67a3d4bb1eacb29ea0b1d3ae70fa439d632d9a2c2a9cf432a251509322a75ae24e7abdc1f53eeb0f54494126e9f9ea2a504a7454f54eb5e2e0ca7aa25151ea609414cdae9d79847d121b4652d67a8a93ad7335ceb71274393607ab5312b4cf422a75ae35c6bad46ba7515ac839e4e8727a4eb5c8a93a9b9893d0ad9e915156685aea5310b33284f9945d5acf4b0a62acc5522cf)
(k 8 15 0xcd3d62eb70ab24cfa669eaf3069759ae3e99a2c75d7ab9c738e7988e7b087d216ad217312aa569c53a30c40f3ac2bccc2a1681b9c7a92649ca354ce3618773d5315b8c33acf51c5ce9d1cec2c54b22635126239ec3153c9133ac5daaa6b8d785adc719ea47d43ceac213f13aabcc4f8eb5d9e62a69be75616b9caaab9d13590e74e8739e6ac954739f51242ce71d4f223e85adc229165396ab0aaaf316ae714e42d865a99b3d0594c54e585315a9555853122a74d213a691ce7d96da41770b558b5738d75b88992abb33471ad58644cc322e89bcc5596e61c2c61b9d3a2dc9db9c0d4955d96e5856af316a30cb5c099b0b8a89b05ac2ce798b0cf22ec35d3a26c5ab5e16b713e5bbcc4d9ea6b99ae71965d82ab2ccd7989b35d27226939af0b1aef35b8d73352773da512a1))
(br 152
(k 8 14 0x47d0f3cc7b91a2e8aa3296b0b2169d216335ce6d4ea30cb5349e4818e31a53a43ea20d29d584e331c8aaac8f9eab7858ab38d531c638f3a7a8553d4d29d16e71aa638cf3510f227cd3157990342c87d4411ea995691348e31a4f31573d6497a3e9da9a29cb2348c78aaa21ea871d47a9646927751127155b895a368ad047baa32522a6955866aad3b60455dd5592be9d93bac8e3516e25910e6919a4ed86792168a91b456be5bceb9d8eb55d45ce30c932a686a7c2acce2ac9b3ea8638eb2490a726cab27cad439a450d867923e61d4e19c7d3ad8638e9f5179d241eb3d5b989565492b4baad2ac959aa95a9d7988dd048b1ea2e95a32a9c56c55cea9)
(br 84
(k 6 9 0x33571394968565ae66d252d8badc9ba564f52b758a323695a1d2f6b99ae7065448c8912454ea2af3)
(br 164
(k 8 13 0x38ccb09fc0ab2eb25eb292f9e93d3489f20cad44bd46b9274adea49cc0b5c6bd64959d6f5266cd8badc5da2a087479af3d334d24f4952c8cb3d435c8f1acab9e9a451ab27a96616c310b24cb76b8ab75915619634ad552e28babed727a3ebac9ea2ac3c0861a4e9d455221378babed7ac90727b177a8ab45c778e39bc559ae71ea2491b3a92b45d1b435124ac539ee2c9ae254ad16567171ae59c6e7a1df6353ca7ab2d7143aca9ec30b377c9e2af3)
(k 8 13 0x8f7a9d47aab4558f58badc7a96e32d2d27af54f89fadcf735d26f31ae7587bc5dea66b9c4f95a5d86bc5d6e58cd7555ce25a3a95b61674a19af3d555e62b485adc6baaae70ad9eaaaf32fe27b1742d8642d555b97f20f557393d06a32a44ad2275579d845d96a1ad4335d5a30cf3aa9c4d23d53d554931256ba4e26ea9cf5d6e722a4953aa9a8a41dc6c3226515378badcb35908f618f32c855449131cf27ac99a2dc4496e61c2cac99ae792917112f3868f339d2d19a569a6c369)))))))))
(br 58
(br 108
(br 115
(k 8 14 0x4ed4f58453d5a4e8c350d04297776ba7640c8f2969da7d444e5423053a568ad2a3954955d12a4e95a30d4221c4845a74545aead2889d1aeada08518c3a59eea129e30c9b9d87121ca32834b6ba4e9d24e29751505aead2ae045791230341569414a85bb0d391ae61d053a691865c457987414a8af0c7438df4113657c9448d0d21a918e742246a321aa7a472f21b6752ee248e82c3509712065993f2529e4fa474115e4da2d5b3112a23c1c895b8c358628cb30ae234cb371471b1314eca64c51661aac558de4594f61a3d821826f1ae8b11792a5611e398687349d398fb0d3a9117122cc3988511c6a24c55109322c8f45cc341568b8b0c48ee28b263490395c4e35115a19c8f55923518d244d052a1769f08f5f986a312b4a91e4daad22cd)
(br 97
(br 80
(k 8 14 0x68c6ce32744f9ae2bcf5154a8a7291dc8e41070244d014e5ea46d0f48e242de37411ae9990615c4a9b4831133690751051a1cba3c9549121e44e3e44c956bcc6e212d691dca32c24e86d638d755e55812442b8da4181c8c25d2a9230112349c492f52d132dc89a4ec089f98b1e830b256809412968995702274ab1ae44e07417a94b4bd011a681ce497a024be5689d0523171136989f81893d053910e3c91f5b95e4fcc5c723)
(k 8 17 0x3c8b2d1184519c4564ca21691cc55938b0428cc211b919e731544e221e5ec7363c2c98c8c47a371728223f591cd1b79abc47a7c85a46a360838aac9f067c3cd391a2eaf68a542acb30ce47a36cf859a6236b379859aac40e2e8f46d8246c27e468bc0c89a3ecf0e655a36f366a441c61e1c4918189729299c9c4a8c725c8235c98a5d272c867903c590699d64e224f313c8d717e99c9d22b3067489821bc999063938aac3992e93a821a47998982b70e693a8e1649c9729697a26d709f8faac8789589a36af1136ba4e47936a3166b779881a3c819c4488d74053938aac23de6af09720a262df4146cb217f59388f223e89c0d390964e4732748acc33ade2e31d0b34ccf1c667d2c731a671ce42fcb733e164353171c9c3390e8b90d4c64e22e716785f99c8745d274f83cacc9b63c0e469d))
(br 103
(k 8 16 0x44c6b4daec47d1747a36b314b4bd1385aacaf0bf4f846c8b2ed230b5595e95101545123c863a6f41308e22f6919126ba9e93d0447c0430830d075a208f2f52a9410d1a0c2ca8927a0c8f0254437c04790de8b9c444caf3cb46b224e8726caf1a34f0a32889fd0871acc942c92335d1326cc34198ab43c8b238847d04a8a833345d5a0b4cc5495e42ae162ae476115649a09848b9c52a0a341448bb08fa0916b309b308de45aad22cd0735995643873899365784de2e06f1714c8b20d045995a57b4444d665b95a57cc4b21495995e2b4afacb445695e37cc4f22ac559541bd6622d2f45d7ed724e4ba6c4c64e4ba72af3889f1177aa769888993d391cca4b029cc9da2b3071345661a31765aac9cabd229d)
(br 91
(k 8 13 0x44cd706f4ccd713ea9a3655bdd9a8d1363448726e266b8d7144939af41208419eed11bd011ee6b8c2379a3417a9251a37110e7b9966bd0662a114192893a1d13335a24585c662acbdce3126d7598d74fab449c97a087b9cc97459414c4c12823c8dea19285fb5d1399a74779164f8611364b956d13051a24a21da2210827aa625122644f02209137a8b31670b4551b98d054211b4d90124d5989b44acbbca99598591ba0acc3c9ee9f56826ce69c92e8b28235e6250c95334ebcc4b93e12f131af59149a0b351a2b2d10f555a6e47c046b9377a937ac99b415686bd046b94189e049ba02f5508bf1dc8f24ecfa6e591e49ca8493a26c108dc95ae35e2635cce9bd053b17)
(k 8 14 0x25cd728c45d9666ab43453a71a3647accaf0af8d90f45d1ebb15e5d8ad22eb321e8baec56976739b8b32edc621e8aa3e91255172b443d1f45da24a95ab347851b0448accaf4ea7c97a2e8f8c132cb37b89d5f8bf3dc56596719ee879384e9a45523e6992e5f9ee871ee4b9ce260da4f92abf093a757ef748827e4ac713abf4d8891c4610bb92a662ecc22ecdea124a659665fa75ae1c4a0984688c238a340ce51d04c24cce2951416b9ee916688bd9cf752d130de9524e8995ec10916084bc5da2b3226489174b9274c53e57aec45d5a184714a8cb116b348b35e6ab)))))
(br 104
(br 164
(br 103
(k 7 14 0x13a912623e9ea2bc4dcc415f174ebd4a2236b33ccc31765995e2109f54d968f9ea9898646d5e390bb858af8bd0522491865789b30cafac85995f1749c957a893afc53b0c3d4934eacc8dabd227912a1968fc9cf52bd2289)
(br 121
(k 7 12 0x49cc31578f84a9c6b0a6ea73dc5a98212a895dade4f0b05dd8d86668977589f3bd6f5864e19cb526d1e3ae6f171565b9863049115b81585692ce2451e50a3f3d066e9ce6bd96b793485f966932dc5b97ec33c87aa4cab2dd131b0bf194739b87322cb52b4bf2cd1e71893aedb61768f46c50b8d8609b53cdd6f0f)
(br 133
(k 7 14 0x24c59976f521e5fcc438d0e4fc9c2eccb31c3924d0e3592a2457e45d1f18e35d2c63a3f3d24f2f19663a54923d44392a5fbad12ab0ad25492448f21c67298e5dc9c8aaa263977314d9eab71422b4a160869996ab46d2243c308e76f2c28dc9c71a374b123153c839504c0a62ad1b6a5a442447231cd2a0a5492c3)
(k 8 13 0xcd30dc7272629b82bea6b29314fcddee54d3b838289dccb0912a9a44e9e43ea264f15142578acb8c3ca76e219a3d22d27af89b8b3a9c55279dc3c4887b2892f54d474cce3123150918aa6671de4479433d34875987313d44a91acd28e99a2a913c87b235534bd131b12f248ad32cd21d6c14487b2352f8d8871ed391e53a19c5fa6d1e296a72ec668b375c566e2ec9b98e156639a676a78c7acb345949f9da9eaf112f52366dc9d6e1368f46c83b1c48ce44d833936913d53a6385549636792e64d88db355a3d53a2751b489258717))))
(br 156
(br 103
(k 7 12 0x27d2730243eb2af14e4b9760fa491e55e950af288c32bc9398465a4e57944fa15e71184388c3070c238c3dea1f465c4d270e2af21ea9bd4b2282411968f95e7d0db4be0e87bd4922bc2d15ef53ca742c8af0e354d3a5909d25d9644d0757a3e79acab42d51e153979176dabd5623f1349c8fabc57a4e2bd1f89ee429d869395e3122687bd43d6a2a6917c490745e82490ef47f1247eb2b89e53a91)
(k 8 14 0xb2449f456d6463b34274e22bc73196ab20e9d4889d13a7d3d5421ea9d2c8ad196478e69130232d227aa7492625710e34eac3593c8eb67c48942248f26726e2ec3186abae665927353515555dce8abb28ab275ea668478790e53a0e5569115686b37122747a8838113e498e655a1acd288391e444d3a534cd8688f2269d3ca44f521a4ee06e215e9d2d4cd1448693a910af1c4a8b2d3a2755a595515a9642451e868b7aa7334e89d719e45a92a4352289acb6c275ea23c89aac9d1870d4899a13b8b19adb1c686884489ea66882335b6418e712274aaac27a9f4448938112acd28866c5c38f1641c4e8232cb4a4d1f25486aa691093899ea618f530d271c8c33ca76b2f3))
(br 68
(br 103
(k 5 9 0x12e872b23eabc4b86b50d1f57a5444cf52bea247e422be8215f21506f244c55abeb291)
(k 8 14 0x4ccc12fc6097e57d335da4c3e8af47857cf54229e66b02af284f5bc8509a6d229cafac9552a67314e4991b1b11543d5e8f434659ea3d713791ea3d713692a686d66a20aa4892a256b2af80b6c8fa4ea5ac227ac1a08eb908eb3d6a23d48fc84759eb51bc9511eb41b48b525491ac88f1eb790d369564489ea1f4f55e472acd443ad82acc05b61dec12a28d9164bc4c5fbac5aa8280c9de6ab15e2bec25a92a44c5092af53343e99a7ab6c7a99af3a88af31cf734c66c2c50b6c4da4e7a99af390927182f5334939ea66c5c7a99af3a08778f53361649de78130249a3e5791f9399a7ac846d9e6a0d46f21424abd4cd1eadb3cc7ab4207d50b6c4d99b0b1ea66bccd3210a1939ea6687bbd4cd49e2e3d4cd79d06d212f1349caf11f89917578f37ab049b98eb0a1acd2aa8fa56b2b7))
(br 172
(br 60
(k 8 13 0xcf36cb08c5aeb1fbcc2c9b9c630d8f134343d61679893c8d131eb0b61857c3d1342db69d22623e4f0f6de44d1f4b913a58c72bd1f938af23ec30af30ede4f13e4693a4ac9d4b1b6679e697de92724caf24f1fba87987a244cb2349c33e6e63c7ebb011225bd2725ec2574b792f61ce8932beea254ad2445a92247caf568b45b99e6d997422bc32c7ef219eaf47c398cf4ba96f54ec846788fa98db33e6e638c318ecf328cf36cf310f679b69b8cf6393c7ad2c974e8f336c4eb3e1b51)
(k 8 13 0x18e5fc2c9f226b7242cd11f908b78b89eaae164c5b6b51e624361618ab2167996e2d30290d84aa4859a43d1742d6aad254699316591742c8b8cb85a3d5343586196651cc8f434c32624c596ab21a93798af485316da441cea624e6e478930db39a5ceb1b6af3286dd461a468eb44c59bd4899ea931268990e2edea23d5edb0fa4389baa6bb2cdea57b3c506d642d2336ea24859e9887d4c5c6a99514c61ac34e88f26e47ad4478c43991e3346211226189942bc87678cf1c6a9b0caa33c32b0c821871398a755a59))
(br 180
(k 8 12 0x15f3d44d0f43457ae62bd5a4ac542ad6a5e51518e5d96b3d50824aec8b4ac2c30c9711e33a8649aed4256824aed2af317e2d42d62693a84955b839a558622ac322693ade2e45cc12b449ad422ec12d64ea1255e7411861567ba7c33926b72fe2624ea727c66a4c4f54e8f9268ab0c699eeb78b853b345b89355ad447d761cd9a950ab899361cd86a1858aaabca1cec66a34579179dab45d982579733d6f29ea85b7210db2bc4d2866213ac333cdb7a9516685095ac142cbc857ad62adb10b45d6e24d863dce342d156dc84d230c8a93adb09acf546e279)
(k 7 13 0x2b48fa542d7525513af50af47a1a2bcd2911c64991f1d663c2d23618cb48c194a78fbcd6e24ca111542d478797e93b2cf56d81224db6d234eb2cf51265fc7c50c87dccf56dabd9f31122123890c7619b6695085b9866918667cc467a463e123172dca9b6ccf578b322ec336ccf7ac8436d2236dea6691b31d231ea6591f3bd2627586f313133596275eadb196579eacf1c85092395336e351))))))
(br 80
(br 144
(br 156
(k 7 13 0x89adc2bc41d3a916daec738539a5b6c72464889d7a95d5a7122ec63a9ce30af5da3e31d4e71de457c049387398c6d8191748d2a39d8e38d33405b69d226b0ad315348719174ea2bbd115cea4b81b88adaec55ccd1538e82c3)
(br 68
(k 7 12 0xd2af2446d9f4f50db27d6ed31825bb5ca7a4a5f682a68911b673bd6a23d4919eaec2de162d46f1f46b95ea76d84f29f57505cec70d76a4fa08993d536daed2239d5d4f5ea0b5245b6bb1ae7ab044f87d29db6b71b673b1cd23cc31e2eb71ae63b9e83791171cea77a8e736cfa1eabb1f442d77251eaa71b6798b51f4a76b8c7938a77ade463a4a5a8c753cf45b8e763c54d23cd0b39e8369)
(k 8 13 0x3e94e8bb6c5d91769adc3de2ea094ec721644d273d62e3cd4e5ecf73eb04859c638d0b3990b47ce34fb0c1176b95edb5d853bd5823dc9f50473ad4a76386395e7318e71a7c71ad5873d0fa538969cabb2bc7a91f42f2ac1bd885a3f1721671b0ca739834e16c3177171f46098ea74f93149cbb29cf339c2dc8763c2d6b79226618957993714e71c6d0716b136d8d718e7ba3f1741dce254c730c4b67e47a5edb85a745b84a98e732d4b0a2e85a7d871510b618f5739313d5b61e6c339cdb1ea4898e69827120e7618db29d8f3122e6d9ce91b894f48c4fad44fd2598abc6194e4f4e3ca9eac10b7899ead308da16c3278c32dda653b1cd215436d86f50c3988db30deb890db98dc4608b529d8e1b6732d471a2a9f619a6d279)))
(br 128
(k 8 13 0x30c7ab9c91b6c799316d9ce36c554c443a10c32bc9b98dc42bcb78b95309e69b1c13d8e57b8c17ee61da75862bcf54c527539a46385bc5ca76589d12b6d8c72be7a5561836d3a63b0c63adcc22bc61b2d2230d2718e7d186bca45311316da748ba4f7d60871afac30db42d873118634a44f24342922e85a2a47a1b7115e27586690b32d4b76b8db5788f4349d38d87312cd242cdb67984dcec6dc4d276587911e8695638cfa7a8e42ad227a8b34115e4349516e5395edb4e9a58630cf51236188bb0ca76d927739a58f390c7574fa30455b1c49d8e4bade2e31d4e39d6a2ba7d18ea72d6a21e673d4491a08db1e66d9373b0e64795663b5c739565bc9e92156cb31e7289)
(k 7 11 0xe7226f30ab4f89f227819ec2c578b7938f342d2f1ad860a32a9e65bb5caf10e518d2c32cd2493a261deab1569f79885bd44fc9c4fb5dce3cc63c2c899ae3e9eb175ba248784ec4d0f6d9e631c4ea569eb6c31cab9ea7e160e38591f38e46c33ccb70c371b6c5ba4a5a871c2d87693c9415c55145430db69d1e66da2a216db4e9a4568c371aa28a9e69331)))
(br 96
(br 164
(br 152
(k 8 12 0x1715048ab6c759870b2b2a086dd6571504ca46d71506fa9509327dce619596dab4939ae27cb35b8779ae75dc5596da74858db42ea25ae2a4ed4d1c6f336c4f96e31d870b109153ccb1a968ac2eb22be559e7151ce6196e3dd2f55c2e824911fbc94b3de2a22c61b1c24d862fd6e9f8583de2a8d11b53a45e6177791229d1274053e49d3b0b10b4ec6c5a97361c55b6692168f91f38c6dd647991b6d9a571bc8db14e5a9870ba88b88d2e736c5aadc479c68db0e2a79)
(br 160
(k 7 13 0x7b95e6b98675e0491112cd41c35cc3c088948855cdd9b152d235f022b4894ddea49d224dd9a28ebb4545d9269799a6913a596193319cc0ab2b54dd6f170d73ac8bc9d0e3d571123174f8692243486f44c9c44bad5610f2716a44bacac89f3489244b5d6e52d2f254ac9ea590c724cb7438d66961c2c9ba562448d2b469225378b86b98675e04b1b363646cab18666b8e2af3)
(k 8 14 0x579af171b73b2acf31e68baca3dec3a11e68b8a2b89642ad3a691b610b4229cab34a24818ee5a8953dd4b15edb3e8451f4aa1b67d15a55d086da74b524e5a954a9a6e7d11ebe9c7712c8550427d1278be851222f270d7b08b72ac8a3ea246187d5e55e8d0db61ab4d38121614eb73ce4e1565ba74248f2ad16e898bbd45596a4490b3ccdb1e4a222e61abc61a9c5f9b67ade4d2912c25598e5b97352cab2de161ae31d87176d82264eab38de759)))
(br 68
(br 160
(k 7 12 0x12708f50c6b4fbd44f917131c64f9170fb273ac7793e45c4d56f31ea1b495668e32068f31d261d67a99a8f31d3e26f275583bc0c953bcc70e67191e63a4c63a7c5564e75aaf121af8108f15c8385a0ef51567d336d2e70ce5a8af29d159b8d718ef51ae89a572d858af334559c6f525a7ade471d64bc8afb39af697994758cd7555613ccab0fa7a93766de483da5ceb7)
(br 128
(k 7 14 0xa338c51aa6b098e7191747a4c9f234939d60fb5d2d51785aac9b88b559c6f31562549f8589f798ab8badc6b995228de2bceb15e4f956691569145846abca32acfadb1ea4cdd69384faade60a656957171bc5193e55a2c3b95b46946559f5b627c4fbcc55c5c4cd1757b6d6f59)
(k 8 15 0x4942173bd52d0422dc1cb9dea66de435d51585bd3e91f42cf329edb488f314e8b92383b9dea1ce799f44993e55a465b8908b19445b3248dd45a94e4899b4d9e88f26ed71b691334839f6c257c899d66bd4c6dd3cb1abe36e9f990ab298af2ad1658c73a8639eff5fcccf45cdb65b9ce4cce3daafb550e793a9e39daf6114e5b93d79bd427d4e579e62bdb625caf216a75bb36f266457c948b9165a94f792f36110b5b87babdb67d1ce79bd453b36d26924e7586bc2d6e16f372267aaac5b926e3799555e4196064eec22be4a38d73aa9a4489d645d5e6be75b759)))
(br 60
(k 8 15 0x1866dab59d186469a452d8624c9f4abd4598db9b84fb9cdb47a442fca71b68f18695488d224c4ab0c4993e48b9deb2108d244ad6181958679a54ad53a4a6d4a795b955854d3d436e2ab0e771214f51e428aabae72dc659c680a2adb296919156de76e229c8d2d427d86495b6ad34cc4498a9ac283a1641e2e8f16a56b1c5696653a1679b8d862bc75a548d5b871a342bd1e9113757a76ad6d96154cc714ee318f0b216b71c6f319671aa230e028ab3a19779454d2db98879adc41d1742d1e45d0b6393b42cf371b0c5f96a4892d56b6e435910b61a4a5a895daaf230cad7a8bcab4b5348bf5646925a1ce8bb0dea9525ab52b64369)
(br 180
(k 7 13 0x29d3a5ac2c495554ec846196f411ee899ce7989f858c39e8af27ef21877956855c2c5d53d85de56a46d0f1164f9b70b3cd3a2ecbcadc2d5865848d2d56f0b1611c51a4e96af322e5a89f31d3ae7a08aa9c53d069c7f2a1f59b79085a2c96a76dbbd9ee2fcdb39853a6e591c53e9d1b623e9f61ab4aaa7ab08e347d0bbc8f74f4e727b0b98ad64269)
(br 52
(k 8 13 0x92aaadb30c4695a2b5554953a4113ace881a76aa85955798e311e56a75867107bb5d276d93338d8644de648e165ce2b6111a31c9d58440ec24ec8d861c68aabc8aa6671c0d2d6d88fa74e3799034b61779063b0d4e1cd1523e5fc9c975b8c3558eb27c25cfaaf42c2ace357b0c85a2eb74688b94c55a1679a2c0ca8f57b0c19586a748879c5ca706b4f8af6d88ba3d8ec356c0445d7f2ece5bc9635fec2274568bf9189622ce226f2744ec2ab13a71a4de60d4639c6a9ab471aa66399479a744e9645d9c631e167110738e46798c78590b358f38999b616188ba7442d174e9642d62e234c785d856f411de4f4bb47e0622cc70cb4f98e45aac3dd3e63ade1616e61956a70ab61ab41566553a45e62169d0eb4e8af2ad228b1224e95ac315e30d3a7d13a7b8cb85840d3a71c3d0b9e89dc3d732e74b8aad5b731)
(k 8 13 0x8990e7aa8244cf59088ba9a744e8a75696b3703de83374e9c6931ea32a0e5a95a2d62e2b6162f66f20677a1731083c0e4e51c848ba0f414e887a7441d3b23a98a713b314854112e53bcd0b71b0c9b8f342dc623e89a1ef31274a931a99c64c5419bc2c80a829bc5d3a3cd0b45d6ab720613a56b8e2627c9313acb85818ad62a35d5713e51c0c4fcec9baf2aacb4a99c69bad4aba7696ab6422064eea671b0c57a5602db))))))
(k 8 14 0xaca82c322e859cecb11736cf3ac8e7a09a62cc4f9b6ab65ce414edb3ceb23ce720db53aac14ca76dabd9629caf292978622a825c5d2355893c5cf312b955055e45d23206db53d6439d23559415794f39619a406953b6ce75f96629c9790334e1e8ba0e41db62bd1f124de17e9f2cc49d1587a2f9522e79de6c2a9d6586790598ee8722f2f6184f54d1f678a717e95acc67a7ca08f3ac9963cda667926721668f4347399e5119e58439d4c8ba7587593cad4498a70c645a8c6b95e31cfa48a5d9e1ce85c34771364bb1d6e0e79c94433d164ec6599f27a48cf9c9f472916911234bd9e32c65a92c785d65562b27ac5c8b0b745a2f671d67a9272bcf5b391c606923cccfacd0c33e6e39cb76385ac4d273ad571f16e45d591a57e2168badc7ab9d8e67a3d5a89)))))
(br 92
(br 144
(br 184
(k 8 15 0x13ef31256090b6698ee709f53e3e739eac31ea578a7cce3ecf1e657841d3ea7b0ccf8f8cf7a967739424d08fa4c63a9cbb8b96e0bb61c5d9e27c5db0de612e549771f28f032d33b18e92a861633c50a4a229ea1ce6433d06798f55d9ec92a2e6511e5b942a773cf442cc14f863c2c4ce0640ceb3bc4e17f9b59c974cc723acd33bd271722f236188f22ec722ec1206c37390b0e69c97626d2228e98c0d067b0872c9523c9034899c3ca3c8b9eabc8afd3c9f4e64a7167845ce691bcc89a2e9f4e56e9d0bf41cb723eab8583053f1f4bde629f0341cf348c9dc2d9e24b0b40c1bca74fc1dcf51)
(br 172
(k 7 9 0x1032069f2075313abca2b171172aa9ca9e072f22eb70a8c0e462df1f1769cccc8fde5158bb0ca1976aa8a5d8c81d559e2b56e2aa9f11fd4aaabb2449dab5570b11741e668f8bb85883a2f3318683c7c4197648c2d3a267172ab0bbc8bb58ea2e7)
(br 52
(k 7 12 0x47d152bce32fc7aa7a7194e4488b29e2aab22acd8af38cbf4f8f597a4c89a2a4f49d4562eb70c7494650ca8913e9d4556e29c8327cbb2b51555c2c26824d824b8ad48d1763954f59e89f13e7993347e725509f8ba46f54e87794e5bbcd2323f178ab0c29cc77a8ca269251bc5dc5cc329e7a40c65154f54486098e6f29c81b0d3ae7)
(k 8 13 0xef22a9f2dc8aa46c322a54eb681903918f597b3c2751561903678935bc2c3d512494a730d3a40cc19eb9c67893286163048fa4ca12bc97bd5e633ca1cccb1a631b41ca7c2dce106e742c24d5681bce7a1230341c898cf29e06f31865599f0b166638c3122a781b9ea245caac2c4992f305034fbcc40de64ed1321cbf8bb0c9d9ea42d7e30d0ee74e8cf42c3bd864f6668bbce2a3d52312267c2c2a71342da22669f24cfa27e4a40d0b53bcc9188fa06ab21d3b859574ed033d5e6c32667798e27b2529cc34ce06274a74ce1683b9f4239))))
(br 152
(br 115
(k 6 12 0x10b4344ae1a56e468f85d48942a714786b0c6794e7798e3351f51ccf87a1653cbf86891a9c63b0db229c451949b7901ca44a1539890cd4f966638e64a0e58621e912b6b3511862470327ca92854f3d)
(br 103
(k 8 14 0x15f7952449576346a6245863913e4589d929a251116929a22b5238909d4f712275877123e8aaa2a78ab26c9d13a7110f32a2a9161853e07511764da764a1366999a639e4a9206af2748da2a91538879e6d924d491771f68cbc4d906a79165d483618b8951acdd49fa1e5720e3e24b7524a539165711653a0e064dc5393f0f14f3f53e7613b2f13abf0a7add165124446db2a893ad1a4c2c122d129c2ee5e93b0f4230ee243d133beb2366ae44d0d43d262e2a2c3e3e5449d3667608b15dd457116838190f40d5f23)
(k 8 15 0x1f46ba2cd113b250d79e97ea710f5d94e2fd3a25e878a2bba89b22ec8b26d137188b21ed129e7a0cd4995e719275da2c7d29e2a9f0976891633889a2d524f4d94552612ed11f52571843a2d254e8bf344a153adc21d134593f3bc8f24cbb0bb8f92713435a21c751928d128486a2a9153aac5391319d436c8a1c3c9ebbd7644c50a066750ceb2fd3a2ed27142699de81a1c3997693d348f9df3b1de93aae46c31166889d928bb5389b92ebf29c53b5d261e6d11ae79a2c3669a365e6930d34aca7798d129e9a43c7c35d0e2769a79d24a7a4a53ceca15b8c74bc79a770f4fc343795a4a8d663e27c9b455b221cf3819599ddd421e0618e3e508eb50c87d66766d1b2499429d9368321eb78faa19713cd4d97a961a29d456b25fd258617e6bb0ca8c945d99a688f32b52250a9d570b)))
(br 156
(k 8 14 0x22683c8c9991345a4af339c558ba568553643da75158b9152e31715aa79797909b51206d9275ce0aa1546533a74d6ab22eb6491c558644cf52278917634cd75399e4d22e89b648ba1a1ec5292a746071228c55e69117e598d72fd3e0a7334947d22d562a2bb47c9d1715862ed97395d13a8a87da8944b0925a8d642071748d163788bd94a7b65512289d929eb7167867976acd44b88ca2fe4a9d05db895dacb65867121e839de41c6cc5d8613aa8c1c4894e8ba5f0f679132ad5b1b24e8838989d5452f8789da755186dc46c94e678d944d0f4371633d06a4e25e6d124a8a844ee2d92269d45489c8d8610f4b334b1a9e939eb2f738870698ab3493cbc6c9768ac4de6a1)
(br 104
(k 8 13 0x5dcbe1ecf1a717316ba906999a627dc70b107399075d849afcb717e5bc4c5144fb04ab5fa7e0e66f0d0972769f1c853aae9f2dee30f798f31cd4b334d91763999bb90e65d90f798cd5b871c1d57711c641ede8696e2ec912b557598590f41c638595553a3d49d4890b6c8e426e1e8592342d8e25c7352d3a46d0f41d0b4f577710569cd4b2e2b1aee1648e1f5967d448d8a72dc47e8abf33c6697e5c4c19ea5f0f79858d7659a7c2fccda2a4eab0d97989d77a0ec31b225dde69a0eb721ecf8b89f1a622de649dc6b720e49d4b71b0c939a671aac639764e91f6cb3e1749)
(k 8 12 0x4bc459570b1038bb9c42ce78fa26435039189f2ae2ec31ce2ace78b92744d1761d8445dce48c89c5d8685b049794f4f5855c49ba27618b9037388b39cab8590323e89c5c4f91639caa8ac3586912c2684a2dc6f24ccc326661c2c99986a7bcc9db02b08c3ac8b724479b8c5d8221ef345d0b455434921633c30e3e95a470b4f8cf11b61b9c0e55961c2d8e33c79942a719f331239e9239596f2fe3e8991facb0e0626661c2c61b9e1b51)))))
(br 108
(br 115
(k 8 16 0x524af1763f19af31ae47d9b3b0c75da1c8aa468fb3c5647b8f8b73062a958bf095a3ea95fcc5224d8872a47343c4a90e51c555e2631b207232570b2a31f66881c8d0f10f48c7c288e64fa02acc56ba33c9b2bccd1366b99b2b1c6639012e3494e4a234ab3151ae66c7e9e8b0d21a70247d1ba2ab22fd27489512c2a8afcb7668508de28517152931b57ccc334c2176404bf33d5ea915230b36623345dabd422fccf156cd48a9c2844fb04bf6b8bf49d22254734351b4dcf324e9daad5e2e29ca849166c5c1e66226ca33892210647abcab28d82164791c4c12564da453a6c44399ba114643a7a66dc43b8e42e91766946350cd28ee21c85543c54bda9ea8951404b8d3480a1caa1ae95d2497c068a2bda12d77198a5542c3)
(br 97
(br 139
(k 7 12 0x11eab156d10f520745b8b12a10bf23ca734891c4a744ed4f508a1a29ea2743519522668cd5f44899b73206b98c16bd2f134905f9a4d11c404a453a29689dc4625ae81d14915099b390a7349226085bbcd0b689014ad132278122695d1457a4481bd5425259b410b75f91e538f229d222acaf3884893b0b34da26698359)
(k 8 15 0x12287b349d095b3a5e2ac9d8188f27498c9d2f878911454ab0449d5622dc627d0347a862a19c97b4349545412ae9396e22dae7306bd067a95ded658d88b13ae524e67a1e6ba5626f31462ad2227cb728cab608a30da41dc4395643892351123416691f49c60adc09f93a06bf488bf38aac818e693a8d3a27cb728a98899cbd132e8a4b1d0f4a99b7111f4f9ae638e48996e5258f4150c2c2759e142d3898539bd3f564335a1a8a82acae21bd59afa1c37a02a8871ac9511695943d353b23e93aadc633cba90699d3493a7e8faae162575547c55cc493887659361b53353a74c114e26d1f63a860723))
(br 103
(k 8 13 0x12304da541ce264db1cc34125e91a9cacaa244e8333159388899ccaf80901488d70d3399af132bc89a4683170d6988c2388f21c4591e42c8e23cc9d0e28c611c4999e53617c559cc39c4c8712785a1e8da6d2a2a245aec5194e651767314e5dc6c24ebf2ee16ab48b44a08a0b5e2644d0e5055e10f130d189d06b253d413cd2f283130bf29e4e89a1caf988af22e1dd16538d41ac5455845c2d7e5d95e6548aa4a892744c9b688792a451988ab2bce242c9f29c65aacaf48a742c853cc42ad760845dd545208485a075544d04c211731544a22bcab388731771b14e4193638aad22cd)
(br 133
(k 8 13 0xe64eb0447aec32d5a5da4c2f95a4eb5a28cbaac8a4b451720341142f543845bcd3b282acc5ca0aa2acbd42b6ea369068789849da2e329a53e7643bdc89bcd362b31717520d498bd0489ccc5357e43a268b6b91b1cd4f22d5954498aab4166adc4bdea4d93f898f36698e19b1f4f8cd49d7e31c93afc7b8b723dae31d032557e61a087bc4c8f93ed73443dd7e9fd051617666b5cb727e7b90d27c6122daebf99869a1cd717e911ea34e2623c9f6b99b4124e7a99a245af59141565ae48d262eab)
(k 8 15 0x3446bccc3dd9a8b29c43d962bd0f608aba2a89bbd0f5da4c29c5dc063e30447aee1e304479bc26dc655a2ca78aa7c27d463349b1a28b1ae4da9d3324e6b9374ad9b418d898cf54b3361e15a6513c9fa9f414aca785119c93a0bbca999a43a029ca9e1a331514cda0aa44c552278a9a0a568b89856d04a708db5e829994ea925647d0f54a2c7191e9f8aadc57a4e899822831365895ce549668bb335262bcc113d7aa4ebb14955b353e28230341348bf1a72fa28c1acb5c9e9ee35cd397ab2af1e6a48ad28682acbd420de6698a2aa5ae0aaab274c726e63e045094f29f6756ef2808d73bcd3b0d14f5a084e9a49995f459c84e95a68d0501306b3132924f549a0b356f17)))))
(br 104
(br 103
(k 8 14 0x2cc5f0e23f8dec3176871511cc8729cab7a8f54da2430d0f7a8c216683a1ef521ca226c8794e55bd5122cc5f21c43eb27ab0cb33914e0f6a309f7aa9d8630c9b18698bd566790638d6a1bd51f1851225cc73ca549c8c725cf2ad2b25068a32d3b47e624e4115635b9c62fd041346198c7d3b3e88fa265b1dd0ea9101328cb24d3b54d374e86d9de5daac87b722690f1c4617a91f2a8c349c8f954f52ca7672101a292e7a9ca731968fa931b24e7a9ca29ce5618e53d5669d3c82ae029eb2d1f1568d9268fa77131ca2ac9352487c7ef29ecc55291)
(br 139
(k 8 15 0x494a111ecd089b495227642808b39ca929f08f1ea89525392a47a8cd49e929da9c538f547a85760f647aa51349d7e2f24ea7a90a8280aa490a02794e5661cd1b4dc8f56b6c99a7a809019c9134ac834051225d525247599b3913a899d693a244cd3ea9798b2a029ed643ae8280aa4ac9a95568280a249da4f4985aac9ea425150d2ca306029e9a6b2514c71570117d55959a2a3663de53da494723f791230123ea3a74868932853a599c88f46cc70f5538f559a74f2c311354a72a487aa3e6994e694e42a5eb493083de2666aa444d523cce4348f349b296155466a4f7919a4dce4669eb490c72a926658c725dea25cc7938c75159b41448a91cd3712754c344ccdb2b5368f13f8993693aae0226c8791f3746c44952ab292a0b1cacd867ab7)
(br 133
(k 8 13 0x1a571163394d3813424ec845c53b3116e6d8cd2fd0731d574110e0a37121d4d6d913334f50f598a429f24de63d5274845f98e47d3d4fcc490d055624edb2dcc32ca9314e498cd5b9871f3d4f2156695441eab7798f555d05137907355cf543957b8a9a1ea872ae8f9eb4d2433b5b88f31d0d0e34e89d86964b09274e9e5863d44d1836518232d23011233d13d2766232e82a90d35d906809ca8955d645e4559b6894f4d236c9dac971112334b359a891f3d450934479c6639573d3024edc430cab4ed666210e55ae33d1645b9e655a24758a132e2666aa6836913a605835356e27de651cad558f336cab4d92221eb72ac91196799569b9d8bf3cc97a565e4894f6362a52ab718e34912ab7a8939e626c4d5b957795449d988bb20ec12f2b2a7ac70c7b7a4ea59e58749)
(br 97
(k 7 11 0x21f3b27a4eeb241d1ba49a441cef43d3a13b3b1cce44e9e4908cb3d42763e7ad7d3313b693c8479c63cc3c538f31ba490d10625a745393a3913a799cbcc5468a868874e8a72029ed7d4d4ec80aacd231ce324e9d1ea43a9b793c8bb29d012744ed4d4e9644e9e67323)
(br 121
(k 8 15 0x11f3d4899ea93c04499eb211d6669751277332f12336e2625eb5119a899133acf5336a2655812549d808cd306820f7133028da1b410cd3d712a0d46f2893123dce30b72ae3f1b13f0f436f223e7321d3a0f738ef24493b139091f0b78fbd44fd6f132264f957278083dc93112a15bc4d0da0aa47a8cb269131e53a0bb8d9a67a3d434a6c13c6534c4e425c43371289a887ba247baa4abc6c3ad530da0da427475a8a93aae3e2dc732ac47d7e9d89827e3e910935f96f1326e1a36c6dafcb31ee5d94eb787ce45c555176f513d348f2912f29e8f22ad129b8d8bb26e398a7479c69f17653ade1f49)
(k 7 12 0x3dd2f0ab7a99a28424d76eb1c6cd92847aeccd918bb38e4f071825689f5d8bb2b5de274cb24d7e4cce31429daed6f1327a4e9124c541282a8a2479bc9473ad134c541546d214e4ea0c34aec41976cd0d23ca46931b112506d222479246b224e91286730d1965c55fa48a9545494e54240444d0e38966bb276770f))))))
(br 128
(br 80
(k 8 17 0x45c45c84910f590a1eaf25e87a0f131e63ce26084bc9a46d57b0489937275ce55889b6cf36087d29d3309e53a2b1722f415bb5c6b8b73ce264888ba171372a2acb176578da4e9ca2dcc245c45e8ac339435455ad1b649efa869748ba4e4553b3d6086097461cf52221edb3dd152ce45db62ee5e3cdee25071b04aa5d3023cd0b48cf43ba0e938c134d8622f795055e952486db5c57b044f5aeb727acb548d332c6b91757adc274e31a88f8a6b9c34e34aa2ac32cd24978d721e90abc6bc4db63cda624ee715e89b6d9626653b6c4a9eaf3069558554e8695068b175b9451e66994657a3ca08a75791f699470d28a7a92345e8234caf34aac166820952134a75873910f579ae4e62635dce859e61818b8fb890af998558bd258236ce74546d9e65565829235cee4fc5ca7348d335e82551a66bbd56e89)
(br 84
(br 103
(k 7 12 0x1aea722e07eaf1768b94e11184fa39523b90d71971302244882af16619ccb1ed5e393e9370653962eab48886a9c86a3f4f98e242bf12312d0c342dd5ee33e871d745697639a288444cfa47ca5a8f172bc8bc4e8a44c55abe637115e27e9cabd0389889aad2227f13059c5e2629d1797abe8a40d0d42d230e31bd5e81c4e6341)
(br 91
(k 8 13 0x2ad3b276db29e606baf30d73e8d77ac5c7994e1e74538eba13b171c67d22ef5c48846595ea49499d90e5581fd34579af3b23eab73913226d74ec872ae1615635cfb5d2274f29c6bccde613f485ea9d1eaab21f458bdc438d4d1f9219d95635d395249591699aac4594e876d83f4ec99aac8785835995154ac4aa2a36cfa36d174f0ca95937a793745d74579af331aea779889b04bf14523cab7aa26cb09e17649e0cca8a94ed78b9a455a1622cf72ecbf226d7798cb0ab93a266904e95e339771365d162f41)
(k 8 14 0x174a31d64bdae2567d22c8f22f375155ec110e8b8b32f8694dc732750d45845a1dc6bf2428b886d7d3b23e91d35d66b922cb15e24263a683ed3ca722d339d8479f46f5048b438912825066e47d74899acad8b9174cc2bc57d3cfa18d3b999138b95c44e9e8ba675b15e4c52a569068b608af15f4d15f3b11e12eaf4ec5d96226f50deaf35c526e2515313d4c74d0e32751653a1c1ace643d1e2bd134e98911e695066f175fb6c8b93e2748f5995a098abe5e8bb6d7653d5d45c38ee39902123f711a68a53e637915f496086ba468aa437d1229f22e999b64f8676738d7ef31821a5962fcc13ccdb17642d7f5d45834923154845f9971f24291b6c6097e5dbcc659ae5fc2e6635cc1072516e234afc5797e73967125e685b2e2e1e685aec8b93345de644cd785b2e82ab)))
(br 86
(k 7 12 0x8bb0c157739518669187310db9991339cab8b88727ce545d861c6c33cd6449d1f61a668b8859875918731248c3187594c4f3490a1b6e2e30dca18673166ab9c88b8732ae06729a415717394295050e45dee49a48cf1ccf2911820c3411571735867d6549a18ab8f8615046f29c7aa2629cc12fcb739cf357c5d1e89)
(br 78
(k 8 14 0xbf32cb313b21e4618c878590d8bb0c19d7e6594f41d86e70a765a16738af19c71619a445d5e29d765f96628cbf22e53b2dce2bca709fa08d2bf0d2bb1765facde656541117aca825922a2bc713ccca6961ce48a85797ecb0bf65b0e2e30c538db21cbf8bb2dce186591966985d243cd7e2fca72cc34b958679312ac838de48a88230ccb4934b040aaa3b5e2e21aa721f3315e25e879adae89c5d7645c6732c715f91760832e2ebb2fcc1738a7104329a4f517e5dce5e6504a70bb6b9eb1755834a9235c6facccd4129c35d5e659eb1714e8686f49d13141228aad73d62e770d79994e35cf58ba7d6e89)
(k 8 13 0x186b30c38f9ceb71273f91525d26af1ced087248551ce8af34e543ce1a2a8558a9ca910c3676e234cc41868f2fd3e266e31168bcdc8bd1447b9ca2b0d5e22c45b9c8bc2c418fe718d6c3558e742c26c979d90e55b6ca2a6e558fe49c5d6e0e3498feaf1c6a314638c71a4c7f57b9c479c6c3117478c371adcf359034d84868b747957818b843abce73ccc09cf5d0db3cce757957173e8b706f6da17330b72acaeada162bdce7d1452cab3a1f3739d5e4f84bc4ce742d5623cab5bc5eb28910d1f45da8ae3619172acf314b61ad647e9f8124479cc7121865bc5c15c7f8bb6ca59563f9c70bac84797e9f13e45d36b711761aac45c35bc8410d76209b8aa56db3eabcd230c9f186a30e361a4eb708f49cfe13647c5526af3c87d5642bcd236eb3330b7454651af89c0a8a2dcabacc5d1349)))))
(br 144
(br 80
(k 8 16 0x17669d54552aac124e89b3463bd4e5083638f55d95a611ca4d1ee538c32de2e13d5729dce29cb7abebb6d8c73044aaee173d0c379a4a0db399eebb7a857a26bb72a74186bb34ccd275e64ec4ed2d71165ce2dc4eaee171524e36cf3898f3668c74f5ea1e71349ccd18e5b9e6f5a0866a4a539543e94f1539431e2e53bd46d9e666a4e16f173cdeb41b48418b24f9137995a551514f49d5d98ef51cee5c4a2414ef318e4d1a830912bb31dea4a81ee8b29c6a2ecc77ab6c57863b6deab714e2bd2a7ab9e7a3cc4395e48b9cb78a8af44c57cc41cd1e5798ef54eaa43d4cd4790718713558f729d1f638e72dc31d7653b0e2a34ccb31c93a26b70f52c8f51c925454f534b0d3b39)
(br 84
(br 78
(k 6 9 0x17ef3227390251d6351098220d648a8859e713329a423d7e6586f29d8e13f175b90745dce32c99afde6f50cf53d163cd0b33e4a1854f31)
(k 8 13 0xca7aea5311e61eb172887d564739e6f51093746c8d956f5488913346399e2559b1f24c638cd2ecc7739175b8cd79bd4c2236f539c73956cb10b6d90b5585f22dcebf0cb2bdee859cec712298b3c9b7915e129a14a87b8db26c4c6d9ceeb11740db673abeb23cc305764f9e645194fa1e695668cb1eec723657aec5662eb739cf37aa24246f2b08ab5e489d8431db6208c27d0bb4594f310cf39e6e2fd569126889de56118e608c27d23e89a6ecd0e79b85d97e6555a4772091659826399b7920e9b8f389d8453cc4d31510e6687ab1e2e19a339764f9230b558d49a4cd14f311765fa444197629d224fbd5b63353106f29cca916784594e1ec7ad5ca7aa8a7a3a0c9887b55ca77aaec99a2e53a7dcf3d))
(k 7 11 0x1c4650c339ef239e622b6c31517630ce220a74ca99a30c4fb367a1953b690e73cd663cd4624d5e5a5590f3bce76a25a67a564bc9a62a7907d336822aadb2aab72aa72b9eb20eb4edb65b8eb2bdcf59ce824ea7de732e50654557639eaa5690b72d644fb342acaf729f4d289)))
(br 160
(br 84
(k 7 14 0x2566f51c579d6ad3949fa0689a0f5522a89d7c4e90744e2b712b224cafa299a5124e66913508c722ad741e0615b1557a1cc09153e89d31d37ac92b41d13a299b171255da5622b13b88f726245496aa72875a277139616ab1134555e44d421aea185889a843087babd128a9f4abd14a4d64cd8badcb09428a9124e88927515c488aabca1594a2a62cb0c2255124ee06f222779436d235ccd4c692f3)
(k 8 14 0x21cab23689aec8dbdcb8a747b9863dd3d5bc5c89a2e44d76435c64ebcc13aa11089ea86e272c2c45eca45e7a1c53a8a8bb2b4ab85840d572342c38c5d86585315bd6483a2a41d153191b456be55857aecf72744eb0caaade2e45cb730cab8586112256c553d7984e8c3336c698c6d0d2e24895b15302ac89d9395e2ad9a2ec9d618cd5656f172b245e4e2766215a8745d8624e989ae87302acc5d6e30d3155c2c3091742e7a49d4f24ebacc62af334d242bca18b95628457abe8745c4222f810fa1567d45f0266e246b91793d249fa6759aa845254e3227334555a2b4ab858af28444d2b20eaaab42c478936b942284425e5595252515e4991495aac5d6e1de7d35ca121a9e8579974508a4ae06f2b483b9f69221127c0aa21f4cd2c781c4a93552b5e689))
(k 7 11 0xc31843290b195873d0f742e4a9d24a2ad861ce85a2c38ccac39e8c31230b4e8c318645b9d0b8ad64928912b6b230c4895b5123e61bc8aea9f715662a0e771a3f79ce8614f456ab315349e45c4f2284ab2b4d33491b39cf31ce79a88c356439ee242d1638d867910b4595936d86698a8929a428571244d30b4ed2486a7a8a93a2bb153e86913e40dce859b656c545d9c66da173d2aa9d45885a764aa9)))))))))))

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := by
  intro c hr hb h110 h127 h112 h125 hneg h
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have closed : ClosedState 0 238 (0x100000050004000040001000000000000000000, 0x100a1119140111110000000000000000000) := bundle0.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, true), (90, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x100000050004020000401000000000000000000, 0x100a1119142151110000000000000000000) := bundle0.2.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, true), (90, false), (82, true), (97, false), (101, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x10002040204010000000000000000000000000, 0x104b1118402000000000000000000000000) := bundle0.2.2.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, true), (148, true), (97, false), (117, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x10002040004810000000000000000000000000, 0x104b1318402000000000000000000000000) := bundle0.2.2.2.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, true), (148, true), (97, false), (117, false), (107, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x10002044004010000000000000000000000000, 0x104b1318c02000000000000000000000000) := bundle0.2.2.2.2.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, true), (148, true), (97, false), (117, false), (107, false), (122, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x40004000010000000000000000000000, 0x100104b1118410000000000000000000000000) := bundle0.2.2.2.2.2
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, false), (88, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x400000040004000000000000000000000000000, 0x100104b1118410010000000000000000000000) := bundle1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, false), (148, false), (88, false), (154, true)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H4 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H4.result
