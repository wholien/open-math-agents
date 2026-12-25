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
namespace OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1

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
    ClosedState 0 238 (0x100000050004000000000000000000000000000, 0x100a1119140111111000000000000000000) ∧
    ClosedState 0 238 (0x10000040004010000000000000000000000000, 0x124b1118400000000000000000000000000) ∧
    ClosedState 0 238 (0x2000040004010000000000000000000000000, 0x100124b1118400000000000000000000000000) :=
  ⟨(br 64
(br 86
(br 78
(k 8 14 0x21e870772dd6a92892d253b4b53629c5dc9489ad50e5b53d2932524d2d84b3ca792d2dc5bc6781a5aa793871a1c40d0e93a7c79adc81a9e3e254b53953525af31134f96f19d2d53c0cdb87b0c9690a23f6f19d2d81935424d236c92d25034b5360695d869a590b3b5247bc7d2d24a5ac0d0ec724a848e50a0c0d1f24cea4add4a4ab2a0c9485a2649c7353e1f35618a4c9c851b64fc0d8e43c53916928c48f8e24d9cc92bdc81a1f4f5d90f2669324e87d24879e689c7d6ed7)
(br 90
(k 6 9 0xc74242ae6ac313e39d461271fd08e7a890944ce60f2511246794e4123e3dd1f898e784e84858cb36e2639e1351439d428c956190b36d091ca9ac9d0f29)
(br 81
(k 8 13 0x35c8b1aea742423f5d4b5caaab0c35e1255447cda3c89f18a9335618e440d960cacf47ca76184d9096b83cdbd5924d87550c3426ab2d0722794ea0a920e441d0c950a26d512ecc708fdd535a8b0cda750cb2ccc76b936528a520687a173561857e6ac329c0ca4229d0918b9457d867918e619b77208a52b0c59b3c739ee33ea63dd5671b2c30ca7aca86c74295331c22a4e8726c42c244258ea596cf46b887a173521725618c7296cb216c33c849b0cda26cc329461c950b29)
(br 99
(k 8 15 0x9fd55615241894455dcb594b413f031ccce4150fac8cfa18739681f12d53369031ccf246d0f4287f0734f8774799ca0cb4cca4359082504a72ba92852ae49d4e79c69d426c8fa168f19e9f618bb1cc85458bb0e66750e12424d730c91a1e8fdbc87a3f5950d2d53d444ee12a090f3dce336d4e44d8644d0324642a9681e9c91d84e323fb10d74254e61dbcce06238d0a8b23ec323ea7ac8cb21e30d09d293b2ac31baa9452b9489cd68614e506ea75282506da42eb2a8a965b3d2161770921ec3216d7338d726ca24d68729)
(k 8 14 0x26cd75453d2ba92ca426d09679aeb71292294ac30f23dce31ef3754ea254e7a24e5224d861fcf724d6e8b11aac8620c64a1260a605214946ba34a0c150a18653cd429c6d9aa0a72ec41be6636c87618874588753e54aa88b30ca79a92347dcb5d1536b8b724d9624d9f09a8884a54398fe9b23e8b23c7bb4a39ccf2aeaa5565a6864a852a62364b54ea26d3a8c30f7b7aac39a4639d967bd8423ea0ad6a7b5d16998e73de1247d8753186e39e8cb212618e63fdbc5114a439866719743049d75ca52a0a22ca79a95d928f46199e33e4a8510f619366b9b652bb)))))
(br 90
(br 82
(k 6 11 0xe739431d9673cecab11f6188521e8f63895a1cc739d0f47d96750b2276596a98e2d87d348e33de3e28e069d1ee5992e32d0e3951e214872cccb2c34713b2b3964221cf26111fbeada31cc332cf329)
(br 67
(k 7 13 0x47c4191ebb29f0b0e73be3e859d4739de48d4787a16c523e16d069d21e73ca44e89528c972aef721ebb1ee5d9d481a76c240ccb2ecf7206659ee3dd76612bac5276323de57130a7175216554d216c225c9f176a7a78cb958792565214f212553b0923247d0b23295aeca7c691f2570b256a32ac9719ea73a92b55d1f39d8a4b51f40d3a47ca7b9e5327)
(br 132
(k 7 10 0x4facc83146a712e4989732da12ea427d126658934191328c794851ec336acaaaa7289319ecb39d863e88329c55cee95b0ca6aaa7d3ad441b76dd2a4a30cf21974d1cf6d4aca42cca7a691f4b6da31cc33c92a9d)
(k 8 14 0x9528c51cec4b98cab11f42cb3b3d2a558db4b8ef51e3439cb73bc3199f0f4a9261ca9fa55214b840e966b23e954853ec51ce4852e5590336c81c84794f88ca3c7d519d452c793be3e10a65d3451d8cb38790f256e78d94f85d4496a3e1d487b3d26348b381a745189d27ca33c84b96e9ac2ce74aca45192623c9728c93c689f23e9762863a1e971268fa069f28cea31c63ae69332c8798f571c6b9c7ea212683232952cd3a32c4b92661103419d471a3295b143b93e7792e5ba74e638d614acb19cb8d68431cc332f1adae64cc893c948433e3e658ef30ccb31cb749823d268fb3cc732ceb5112e25cba2aa5d126859ef4d187354a9844f90b4b8ca25c9f7195d8ca56c50d21deae1854b1cc974990f28e0628ee3266778fa74fb13))))
(br 82
(br 98
(k 8 18 0x21d17511244d8675250e6113e4d8c4308a49a4cb40d1621cf2d307bc6d0f4ecee1de719dc69a48acc9c7b90ebb8f83d8cea71e69da7e069d11622c4ea1ec622ca4a1dae1a68b29e1e57c92cec87a39054ec874fb1c9d9568289d2fe21d05255aea3a564161e6115d9d9568292421ebb2120a439e7722a73b2ad051debf8956b8f7a384595a1e610d3338cba19aa552069dc091f46d0fa4a5c26c8b34c339aac7188d325e420c49ec853a2ec6992e23eb732d763b10e10e973292a671e643aae8f95d9db54aea4a7d308658ec6392e67564f3a9276a4a063dd2e3cc7132d766991f5250315686ac28daec30947dcb02a4a5c65a06a4b4c53e7697a82d8b1cce2fea9d2491a566baac18cab33cec29ec30514ec0a9287b7923415991e549ac941575253ee34658ce2a86732cc2184248c23cbdd2e1163e94e490ce611e58e75)
(br 97
(k 7 12 0x7914e634e53f842cca3d21576718e41684aaeca37984daece3318a34849555984d4a928fa063bc2d18e7623ea59e52144ca3799569d0a7819965663e43ccb1971faf8d747cef0623be5a2d21e8f9de639d8a32069d2ede649cef47d573d1c61c48519d7642d1f5184f50a3ba9c3ec7c42b8d8e47c8fa1a96a4a8514f034e9d4209433c8cb1ddb64a8cb47d464eccb47e7b29)
(br 93
(br 148
(k 5 9 0xcb1963be928f90b3bc776f0772da699d90a4ae928f90b3cd96670d242885a48c735d9743)
(k 8 15 0x6d8df3322d0910918b94738a71af3365a123d21e779ae0b2328f4311052ca154e0cb29954e51456a8f485848e44b45a1e896ea48d0f6ea0f60a32c9b1a84dbdd0d32885d0496c2486ccd2a0ed2d21426cde558d459936650ab99a541d8952ce860dec7434ce969643592e1dd0e4cd2a3d14e3b9364ab96a2196871deb78ec95a9e3b99c6dcb71a610f74354f92a66414439ee908d481a3e491a418d1a3785a59538d31466f1ee5b598d54cd035252d4d8d716d0314f6bc7d069d29296a6692916206675388b26c9687733a9d8e2f63123ef72c263aa74f26b0d6b87b8f7af9bc4ad3c9f10ba1ab296c3c71c7d96751ee438858c432e26859868239d0320c5ad4135906cb24218a5a2c8cab3458cb196d71ae6f141baac2611668b998695447b985230955990f0f25b0b1aa48d8f1f2172153893b9d1f18f2d21e8fb2e133d))
(k 7 13 0x2573f1bd2e0dee542946f71471f0cb4b45393e3de5642dae8540da6b30877b871cf52d4281f4c2f74b92b0e70f4dd4921e21ea72cc8faba928513e87a6f2d6993d21e4198c0cf2b43d3a9ea1daa42c7f2924ce3e9d6badc46d1f3ddca2761e4f90953c97b5d6624ad75590b47d030ea82a5242e765650506f42bde4697c3c8da3ee529e6590343c7591d1c8291f32cea42d039d885a151f94a7d4ec7))))
(br 78
(br 97
(k 8 13 0x4bc4d211ac96a3e21d268321e77a6c6b8d78789735e3e77a5444cef47d2a21f494b53647cfab712a19c7b9d887515250b71ed2a929a65a4ac43c649587b9e8c58c9a63e2fb594b48c8d26726a929ca1ae5d9a52a47cd66d9ee063cc3ca1cb091fa6cf447f2a72a4b59095394c5494de4bc850aa714940c4acb64e215de4d44710a7312a7989542a7d238faac87a3e24d2d47d039e91f908799de8524c5bd1b8fa1f034a827e7a95d5d0347e264b43dc0c9328a92a14f224db6b321e96a3e35ca4a6c3ccde69a9d0a1f49b0238d47d1892342a9e0647cef1f526a3)
(k 8 14 0x39484a4ad721e40dae4b612a713b526822929da3ed7998d726e4a1e6851b64fc0c2ae3295c7c818cf3550a9b10a8753b1489a123cd136b8d71c70944c6ba1489a4eae4ac9f43c4ae4e778d387b5e9219e93a1c3e92b131333b94e4ab5e3e14f0921e9b96adc928832168190337d0441a2c4194f434c220cde20d17332068fa9c1cd0d3ba9f256b8cf1bc8b53c6d956419aea71c72543933494d540c3dce35b92567d2453d334959f2d24a934d94f1070f0a7a6a4b3b12a53aa29eadb1f2da2577d8292b4912aa2a4b2d84aec5d9aa47d03899254cc6a9dc99933aba4c43cee95d244b9764cd0b3b1164ad4ea7a4a99c7c518f24993f036b88ca57133e90f1ae77a1f3b1ee5da1e95d2495a1f2d40d36b3))
(k 8 12 0x2dcb325c4f424e1e8da1751618b32dcc21ae6125a699665bcf50aa310a30c248f742a9e7a424a721253924ea1ae39a8cb311f6b90ea730aec438c34946113e87a2d3622cc73949f25d6e12ed70a69b13d30d044dc941ce265047143a2c35d4d729a6c355897226c734d661a73d48442e7a27dee34e5e42e42d70a6c3d0b9e93b7b89da06d39790b90a6c558de30cd76991b72a1d4e214b321e43d36485aea70ab29dee9712e25d6e53421e1e8db4c42a5d4ee504d96655d04c20a472a3685185861ae43aac619369753aed2ac5)))))
(br 86
(br 78
(k 7 14 0x4d4b5494169a46399e3948faea2de7b05034ce8d2829034a895429cb956185793651d86cf2ea72b5e662064f95e26c856bb0c6badc4190ebf9290330e99e952520640c5b9510e7519f355a9441b691e54e50b7d8b2a9ec141d72b3561838d872336ce50ea349ae57c1457937355389f2b26da8e9191f9ab0c6194eb7928510fe695a8c409b1f2bd2d40c8561842b0c1ed864fc94a271)
(br 148
(k 6 10 0xd242a94678a719d8e19d5f050a5236bae52a21876f19cbfaecd45298e5b9865fc94254e561a4a2fce342d1642c87abc8726d6a511c66784d186851c892ee485528e333d1a71)
(br 158
(k 6 10 0x2dd0b33c4b91f14ecf14ac32fd5e2fd46e31472dcaf95ea5848f738d0b458e32b31f2cf0b6189b424c333c9d82bc2f2a84a9412785e554a4124267986528854ec7186678a28f)
(k 8 14 0x12511e45c1431e0a209a4828e422ca76386f29d9e1bca71c68b495968d14636ce7639255f98630ca74259e5a8e3146a733c67c844219e5fabc5391f61916c720642ad46238d1b2fcc3073319964bb1cb52366197e678bf4b8f747ccf0e43f99e4f0621099ea7638c321ccf5a9247188b30d4630c8b6395d5a9595b5552eaaac9492aab5d2d48230c8b2d463990f75f91b678cb39d462fd2e49d1b24af733d0b2168da9d8e29ccf5ad871a752125399e5f88f14f1b61884b3cbf17ea34b83f94f3746ce31aeb714ebf1c6c313329e6e71975555358db3d5e33c8294aaac24859c64292e8b1356790321616c320a9a8855299536cc333c8236c9f30ccf10a9d8e33d756553508f679d56b51))))
(br 90
(br 48
(k 8 11 0x499cc3dd9696a0643d03738bf07f33b1c65b9d2643c638e64e98c65889bdd0b63d3420d8f295ba6c858ca4e98e5b9297389d93881a746da4e26871de31e1e23d3338d2918f0b4d85bc6c8f0cf87a17294a91b23c3aca54647d034b449a3e81cd43394431d2618e8f819d41f4ce694eb0c638c69da523bc750f7659a66318e43d7e3dd2f53ca5261295b9467d1ee77a4d3a34c8789b3ab1d2942885b1cd31ee85b2d0ea5)
(br 32
(k 7 10 0xce5109624ca7254ce32c21d365399c8a1264b07715d26673969a690c542d0e21d4e2579531469145264d14e4d92621c25a4cce32cc50834248753b3cc351861a9453b9c53b3d0a7514a1647516e65d2c87aab5d278a5556723144d13651146753994d1d4a518e95e543ad550b51)
(br 40
(k 8 13 0x9f2169b1262dccf21c5b986439264b878a3255ca23c87a569b254cec521e9593e9c8af26cc5278a326c9f3985d12662d342ed5495e550b511464f88728c73abc9f478739864f9ec86cad367518646d0f4d88f2549b10f4dd2c43d375d278a327c8793e9b3989527e4e14c7726d474ac67a7d0b2913689887afe3554ce533c55d269da3e96d2c9e3bc67c3c9f394e62564fa1eaf47d2d9389b2fc59534d2a4b7d9c827e4e43a8c3a99e4fa3e069d)
(k 8 13 0x29cc314ec72fc4d85232e843a90ac50e6a5aba6555542d449aa9a1d73a40e5a0942d34a7436cb727d3651ce7618c334ccb528a52bc9d0fe9f23c958770be1e4a5ca4fa6c4e93e21e85ca54a4ec9d997294dd2c1a58a114879caa5948eb5d2786199e639d45f8755358667a744f99e2958e27ca361ca467986c5938c730caf29426e846998667946136579d51e9d04b1d586c58189b30c4d8ea26c9f949a40c6b724d8a30c9b3a94d4b555a8925536525d2a29491430cc794a950a31))))
(br 78
(br 56
(k 7 13 0x1034b48509398e4bc7c4fc0d8627c936bacc47d034f92696afc4f8db37882b3e66848854140d4433561abc8190a0c6135033db0c40d869f10a81a4d6610aa6a0ac320a9ab3d5e33c932069f5f944212af63857c3d270fa41c7c4287349a3eef23e94b5d8625a81a3e6311f92bcc25d574995e8fca57e1f43284a3eee58aa519e698cf5790923e57c957e8d)
(br 48
(k 8 15 0xd7238d739a7231e46c318e5f8390674b6324d9c65f9bc96b6c1ce068fcd433906255353ac8d86a706d9366728d7e214bf10a148ca9b09726cce519f58625c339f58aa51b64689b1f52631cd33154a0ef4999c49a3c49a067b1263794a91a1586b327a92a9a3cce32ccd33b84a9446399c619f48498653a4abf8f834e571b1af0b0bf71c7c35e8a92a9a851a63e8ce5f9de925d48495c6ba3eabccc849af494984517e61d344b9866ba965ab7)
(br 40
(k 8 14 0xd726c36d664dabc33d5e7d14d48e063389324e8d98f1f237494b56e1ae8510b2714542b1c93c6c48c932b98aa4c0d6625440c42c511b22a9b452069c92b93c155e12740e568ca5449afc1ca539e97e8ca3c9b18e40d0e27d2b939f546c309b6ba4e3bc8f38c1152a47b5d1329296a6d6e314418facf2568c9c6c35789b35c55d9e629a66f1a67d16e35e5640e324d9c6c359ccc4793652439a72932152d5b8831f49519f4524ec55783163e9693461abc2474539672931ae6292761a15665f4a495f45126e529a955fc24598d30bd5e16e53b9853b08c534c49d5e59b0dc61e66badd364d4e5292451d45c6fac515e351f57f25)
(k 8 13 0x6558d1277d0c336d4e57d3430e065792675103be9039a9615c67aa524a82a6a494e5414799cb3522891a0ac333cc73ae7429d865798e24caf5b9a45353d38c9b6198e15f054f59e62a145284a94ac3ba95992cb410ab36b8b3578b74d8d726caf1ae69acc1bd2652b166629269adcc73145ba6ca6a6aaf1a620aaf67cccfa0a6bf07b42b1cc507b67abc314af6796ed719e5ba6d4e14a7f20c466065f848ceb035995e8f23649d398f95e96926b70d7399139c92d938a527c8f1ae7f1ae9381a8c1aeb32dcaf2796f524af4b64e1ae8f3988f26c3ceb29da46b3819ec09a6f19463828d220cd7414e5229053a92b14ce326d4a856184fabc27da6b31a64a49b6badc40c9327d4627d1e5bafc35d4ac510ba7929b0885d3c81d84ca49dc65ad035f9034db0e4a31))))
(br 82
(br 56
(k 7 12 0x14f3ea1292b1cd3047eba6119625e3f293e88f98c3f9268709755d268f99729848d74a64abf09ad74fa998cb849099e8931fe52af0c72bdc61c70507387a368fca52631e16c323e65a066986735d0f4b90320c970e69321d5e12f0f35d8e03e9870f3cce681a4c62c5)
(br 24
(k 8 17 0xc294a4a84afcb730c4ed03418ef49b144689ea594f30e064289b3a93d1847352d030ea9da529b22c53a345150553a161e5c55f27b054ec45936759c90322c81a6c53a3442d0353a15ae26d514f5294fb1c16e921668b26c83658a5ca453b1c1e89e39b148db0d264a4b730c30acd0a21671d44c509da9cc3639c73d81b4c2354e4ecf34152640cfe0fa8b106936285920cea5743d1267307753a152794853b1c8fa12e321e84ca67aaf10a1a642b8f1a136c73a853b1e7a6d5954f469d749ed8652e5)
(br 48
(k 8 13 0x47c7739cb72fc425255f93b40c6ba3e2da0665d258a46c85926734a586a310a81865a9cea24cc512709126a1a2c49d3cc30591d4f62988d338754150aa7878a75453d43c8f99c26d8a828b329e4a759c92520650e16a729ec36bb1c618b61ecb716e921cd1b38c71e745f96e692174965865aaea4afc85b0d2651d3d2a70b38e062dcc32cd0ad314e849a638c73618d359869b8c699cd6e1ec851fc36e529329ef723edca9242a9d8ee5)
(k 8 15 0x1c7031ee972064b964718f431c739512e818972c8cb1ed1471dd45f9863dd1f639d435ce510e3dae8d2914874dd2e47e4f2909325aa624d5e22d8e18e7293d2718e579163d26e85a5e5226eaf31d0b3a8af085b2c6753b1e7a6917d6369621d3742d2e9388796d85d146bc94e5ae8a730c63dd481d1505a88e518629494eb492e231f4231ccca1b8d148af9293738cc7516a21234ed4e61b1e7b2d0877b84bd269187585a9d8e0ea378fa4ed054a4931bd4ec706f53b4d6642ca75b91b38d2961a1429e6aae90a968bf14ec73a8afb1e7a31d1b6293d1511d58e8518665a6e63cb48321))))
(k 7 12 0x18e9321222c7761a8c24c9726d9e08b9eab290a4c877388f25ca361abca38de105213cd262cc77618af25dcea714e188c2348a3288a713647abc15c658f861a4a8c972e861126519ca309747298e69136519469ab723610349abc49acce22dcc2146613a8a21bc53a4cb729e538d361df45b986be9450a2dc6190a6988549d5e51a48a70de49929618575b91b15c8f28abcd295)))))),
    (br 117
(br 138
(br 155
(k 7 13 0xa4b344598108d57ae6ba302b4d4d4308b2e58a6b9674fb694f45d6b18a4ee04cd2e6932104ee7549c08c745dea2647baa59b4125ea5859a92cdc092f22ea4b3682615495b4b6954cd2e642a118e20458d674f08b5cd76561674f19b417b82be428b142a1b1cdb91d4449cf736c629674f5ad1636cb3a08b399859da436d5f5d5062eb1)
(k 8 13 0x484275864c93ba0b6ca0aa49ca82c72e25895997a8e2ccaf2c68216771506a627ca92725c68ea0c5c2e4cd47cd49799a90b1e0f4f0a8a3ca1b9951286bea095f5c541545eb492a6a4827cc757c84a0d4d35186afa834983d0c50e5e13254d04b8a0551286b16d8a0d4ca0d758e5745998ea0ae281546931911a23cd73148dacd0251d7b153172e3535268252ccd31cb352542274b331ea32505d937452a4995998a334a30b76b92f0fe8d2656662dc5021727125e3f93e810c240b0c5f88b4f98ea198a204b9265674f0d73147bacd735da895f13ac3169a392e61949aea2d33908af50c61a6624ccb27e2eb3097a7a0e30e5e8bb15622bc2756e6b97690a0424d235b95ec725e6bac67b92f8d8c757acc3364a4bc8d8ba66a91ee6b98e53cfe31d5eafa2c2c4de619164ca7d432b))
(br 132
(br 98
(k 8 13 0x528974cb0c959ec8fa4aa193ba7a572f20e5b657530a53d8a5618b9214a5a9d84479ae5f9164fd524bd3759c04b0ad215f5327445ae42f916a9b68c3257535a4cad867a30c7b54c752e4a9296bb21296c8ac230aaea94459ca9938a435107529e9bdf4e2529014e8854c8af27ab297c17ce37d2429ea2c4f60f3b54d04439ae8b857656a7d2cb6abb217792120e6bb6c97c5cee485164dd2352ca5a7b411eccd92e99cbd52a1)
(br 78
(k 7 12 0x56d2f4046d9de2ad16611162c952a1055165428106d60b3250552142cc9b4815c4ea152a1141585428142d94504825954d2833d308b0d44a226c7d40b942a34f778e58f8a0aa39d2db6521442a86562867b45132164a8a82e50a655b0a72c8445aa4c20b301484c8ac35128a94549712c2a960851a886bd8502204b0aa54325)
(br 93
(k 8 15 0x1f4e2b0c95450ea9da4a394729843e9669ed76c24ac188aa26c8730e14a28ea3edc41c6b35da89432cc59986825f53b8094347c97ace42a509e3d91f958ca0b3b09c459c850a1eea5d45213e84f936651f48540ae44f50a1d42ac8f6da143a12e41a942a9d45c91e0f5451fcbe2e48fb19015065e852c87b4ac3e84fdf52f42a96422025d1d43ac943bcf65f6564acefb2a8a92a1502a128a929454944da04ca5f53b2c325529011c455a848085f50a04389424094c90a0240914328e2509bd0a1de40a3c494e240a7c9b284faa90bf484c78393d50d377b8c319490e64779ee3e4dcc74864653d4d5753d5162e47ca149472d7483b72a893640d9499b7240936a8d142ceba9090254cf6568d)
(br 73
(k 8 16 0x5f2dd3b1464f4a3ca8c725c8b28ecaa111e50a6420245548ca955434508f2cb941466d2042c86db1ca325cda40d9440c95421e48f88195d94e514260c95327506bbe8b2a04be2ce76929165c9012bca322d326504bacc92adcab4c84b9168148542495727d152664812a67a0f2812a69a15e6d1e4a912f5091e399d465b29013bd1f56c97a9651cad3da291f4adca52c6089735cbc388a9409e4a392a3426cd632caf2dd3b4951e8f8652ac38a02815987b946396c2711668148572166814053226c47902b346a1441d571ee3e1d53b958db5664a0caa92762a64a71b082ce155d39492897c2855ae9ca7112b72946a264459cf68222c3111659116a98087d26eb30f695c7e420e6594848b25d42a5)
(br 128
(k 8 13 0x13f54d2b13d36902a12341948da686d2367aa90a99f8b3a9a561174d0baa6a84aea9a99c2a142fa7652cfa166459b47d4c8358fe6d1f5424ad5346825cda408db2cebaa116695a6445a34ea4ac9f27e95aa4ca2a454b6c549b75d54c4f97e5b88d5785b9fd532b42d942a4b331e364fe3e2dcc29024d9ac5b9322dd1a571024d9fe5745045d9445d157db889d9164511659c292d4f57d0b250e54428ca50e16425f435cec8fa2d52a5)
(k 8 15 0x2041947db096140aa436902a0a645995212e549466d1547d35a843095240a7aa6a342a428cd6a1264da3e8b8a051a574a0aa454a04cb652822a5424f54d409711536113254a042eafaa1c2836cb32a4d6a1282b0a06ca8514260aa228c5092e519ac579595d14657a793b204a1544c1a18c19ed14908a22a451284d61645192e45dc55d12f2127645aa4c2a51022dd1a16481509a964425ea2cc8b32c902aea86ca6453d529d428672a592b4b881285522966d1f440a346514275b28a110250bd41732b508b95850365428a132c77d3ca8d0d3da28af4b425e42a152845a4ab92a43aa4aa5484728ab2cee290a043dada52d5f51d2395d4492b0452d234f92f27eda27e563da863e7f))))))
(br 139
(br 88
(br 149
(k 6 11 0xb727ce724c2e96eaf0af32c54bd68a27cc115eb732e6a529f46184fa0c9d2e55e65c7c22c9f52941102f52968aa116e0b92a8df454d52e3053eb3116548af30cb314257add2ec5)
(br 160
(k 5 8 0x13d5c466a044b67a9b9717aa943d4a59ea6ee524e9c96d2952e5788b54b142bdde5763345)
(br 171
(k 6 13 0x5298a23481294c53969a11aa9394c52967a3956d5668a2b7699ae444798a59ab62bd963be9e145228bef513f4f13555a25638f93583e04515ea838973d4ef41e9e8cdc4778efada9e294c583a3361)
(k 8 15 0x28aef05798a8fa78af778a14b56665cf43167a53e6b0728b192969e986658974e4a957c7c409ca6294a564284ea2e91af5152c511957a967a26e8fa94c5ae847cf53747e6a2967ad3c77cf519a294532d073bc5d9365cdde839973d0a13167a334f5294c583d6ca2c64acabab98abb188d5a4e5adc7caea6a60a4227ac2d654d32699ac75dc0cdf323bc4bcc526e9e778c565cf44d9971927a9ac1c4b9232bb5b579971fc193c1164ba05712e8815c4ea12e8b3bca927c22ccd5493790aba0d2669c91f908af32d1fae95223528b74e52713977abca7a0e8fa6e970be47d16a96293d47c52b0a54e4465a3ea7dc68b6d))))
(br 160
(k 8 12 0x29ef70dab4a4ca4a56a78b32ad26991022069a9ea344d95e524b6a056e205568913a4dcf54793dbcb9450850cf4ce4d93d9b83393771525ea62c9ede5caa5296978a56d9574e5795a59a2cd5348d632c74b4e576204bcd25121b67d27aa54ec94336b6102728b72bcbbb8bd472ae254bbe9e0b72a54265a0497a6e5639465aa57192d14294e22ccbb28aa9409392a5425b477d3d492c6b9936a7987524a5aecde4227254db54513a54a965e4acefa5854db454a967ac5)
(br 80
(k 8 17 0x4acf51ea968f59ba473d28acd20e9bc854b27a5345de150a0825ccf54b628a795f2b2971f4f68a4f4cd52e4ae70af334623dca2e669228a853d4c5368cd1256940952163a2df4b6afac2d7ca6d2c54da7220b3a99e6b1e6cabed4970a7d8f364ba6696ad24ad4f47e9633059e6ca7a5d33be8eae7b887d2e4c52964260cbc4b83aa0c8f20576102f512ea50cdb4a7260c9526215454953ac32c2a6971204a99e8553d50a4bccd9289e8b385204a90f742e049294b8f866a049b95a7b71a287f574499125926e9ec854a8d12f959451fc89428f70feb49533d4bdea24e4a10a18d74449654923e1f60e9ec854a9f)
(br 96
(k 7 11 0x25f5d27a9b8fa8f13e54c7c5995e4e93d41d9b39d1a2927d60559336ee2649d6193d47c553353f350a4d2ca4cbcfa21cc1d2c8f96757ac8932ec8966c94a49955f64a9e8b3958ab224992a63e574c33bc65c952b19aa5c7f6253c77d24a5c7ca5cac2e9cb3dc093d2c6ab8e32b13dc1aae95d26e345)
(br 176
(k 7 13 0x10ea989d618a921c7946d2c2e4a5479ae2ed673d0b3a9bdc2958622d253149aa24db21eb249496aec89316965e45da3c5dacc52b167a29e2ccbe3d5175327dee711567b9766289f39cca294c53bc52cf70613e61a94bb9864dea6c5b6c845497613f8b3e94f32c9f3dcbb5988531c65a9ef72ec89479532249d6b9211525d94f59b9c5593ac32ae4f4baa6d4d8a81)
(br 144
(k 7 11 0x2dcab3dcbb2bac50b72ecab449374f549528312051a4f5491ce64ad8c2d655da78c5a4862ae4cd15da991a4f986a59ee0c728a911f7715e549668d27e6a5758a23d534bc57a349f52994599124e92d5252f54c58e3ec327d4a5dcb1cbca4b0cbfad6839995654936b819bd4d8b6d)
(k 8 15 0x4d9664694a4ad533d1534b0665653d929167921cdb12f4f54b8f9fc558af2a4be3a8a7d4c9f23516f711abe8c3234ea2a64abb14f3c9b653e5e53e962a67ac513752d3d4d49ad255264d7f55d6612662accbb15259b9eee2ac9d618ef18a599af3d14559bdd4b29aa2b36a613b3d1662de56f70f7a2a6a42b353e1162ecf4ab8b395bdc664a9a2a6a42b351a334db1fc2a692a7bdc54b14bb0cb7b8b927c47a3ea92ad265d83eaa58a4f1193bd073dcbb478a7bdcbb5992f8f897aa47962d5cc28bb2768a25ea962db46598a35d7227c7f2e6f73156630c8d27d2f5b84fd8c9d5dcaee281)))))))
(br 141
(br 160
(k 8 14 0x14658a42c50af778bf6396632889404a142895d955d728908b1b28a9a6e558a2fe4a7d0c7394652f27db292b3bd3326451b0c909627d62e042cd261529332889428ef2264acd09db033db884d9633dae889908a6a7b9f26d5220e335de95a7f712562ce7b5d33eb5936a92fa2ccefc6abacc8cdd893b54d26ca2749daa58a2149332dca5c5490cd49aa64aa50932bdde599963949faa6f231d913beb62a463c04a9bbe9e51d4f10a7394265a04b8d445499aa3b2297a6e563364b45)
(br 146
(k 6 10 0x40a4c9d1695c87152d84c115259a844490711ec739d262a4974eb6cb0982a8afc59952a318231c5b966ef47d26cd)
(br 76
(k 7 14 0x51453e3e7f14693153598b36d9466688f2cc59a4d1f276e2812922bca3a7a864bc49eca3d97d57e5f4916f3f5485baa48b9583ea1445a958e292d793c979b7574ad67011ca9a875126e54d4fa668db334f74be8ac114a604e614a712052e30d4fb78a52e5496b6ba514a566d4425765368ea0c2f71fc89428c31672f5298aa1)
(br 97
(k 6 10 0x146bf25cb716e39cb790a042fe4220cbf95a2c21c970ae49a3e0e57842a949d5fb6cada4e5f95eb304bcbd3f41c50a0c9fa3d2624e8323d3a2cc8f15e55a0cfec7)
(br 153
(k 7 14 0x24d5e28435e8a4298a7d1bd6eef09b5b956e512e5fd535794355b6c142af32c9b25c7639ee62adae3d497d149b294c235d4313652a3ca1378ab24297924cd4ec42adca13eaa436e5e25d2635d5655d2b5bacc479962ad6654c8d6b8db2ddde2ad7e56c5fcadce8b)
(br 167
(k 8 14 0x3d4cd09b5b9e66d9263cc9336f5e4f15e7988f5b9b649994599e64996e25db6afcac7996e9d9b7570af2dd526d9ec58aba3de8a25b4d4fd4951c799272f152b8a42a894239cc97711e4d927534bc54a34ca2dcf348cdbab86dd954d16e285b76957e56126ef13652b1c54d5edb1624e98aa93d9f47ba8e3cd23b292351eee35cc2bdea624d1a5dd531ca8dd786d95c6bcaf771ee5fd4c49a34ca1deb15dc24d6e91a36ae2beb7958ef35c8f2fcf68b)
(k 7 12 0x1652342baeea98af24d1a6517e7b13554d3f9ea92add5c4fd01616e6616f251442cfe3218b6946501b0873e1d69466b60db9fdcd190922f8ea2cd6e50da4b1d7e564bc60aa365142e7a486599a6dcfc8c9214497f1f23eb0953adc049a9ca628c518e8da288d595356686146523485695c8b10f6a152cf4a88f647dcf492ee54eae17f7d17f69a3866dde7eafcad175d)))))))
(br 131
(br 146
(k 7 11 0x2aca5334bf4f4a8d6431546225562aeadad75158d7655d514eb6c5d90636d73498aca4c9d6188f284aca4c9da989eab293274bb47ec6c71065188130c7d5d87d2ed1f3f851204c11bc20d1e50b0c7d498c12053a9f13f528fa408bb102c51029db089d3347d6087d5089fa9682a9)
(k 8 13 0x13330c308f7275427d152156821764ea04a9998ef1dc4b4794b93a8161849bbc4ea04a93eb141ae9f9986d8a14fd3d5d3e9533168215eef1dcc727d86a50a9a867da787d4fc57d0d861f48f35c479af4f56c57d0e67350fa1f465214db31eca1627d23c2ca92aeb6c504b2a4abac70fa9f13a4ee7ea9528a32a58b1927ea994f50692282aeaacc327ea9a92aeb6c429ea9f0c1274ea7ab1eca1427a8a1b2d255d13f7aaa54a186c58b1bc9f49da3c4ca66d79a8db3bc9faa58b2715f4bda725f654e58e256bb10a932753e5cc41d8c4fa4c24d3ec3ae89fb0c658fa275869f0cd61b1c3eaa69e126a54d442855a0cc3276a39aa7c27e6a62aa5331f))
(br 140
(br 149
(k 8 15 0xe5294c5162304b13e94b655b54d1ae77a9b4b14a62adaa6cfc9fd14214de4593f55d6d5373e1324ebdcdb28ca298ab1408a9d158b35dde36cb1166518e240963512875728b4b4bd3c5cd6361440d96a25157d5958258cef53ca8cfd57b884eb5cb3316c32515e5993e5b84bd0db62ae579acef13e975f8bf2dc9fa5945669432ccc558ccca7aae55d4b8f8ab9f51f7796d76ccd17666d5ca6d2e5e3354b9fb0c4c8c2936c15068a296e50cb4531702b68a495e65d0561529723029913281294b91451f5525297209e488d136a0d14214faa2e0418e511c6a2316823cec2a511f14471a8ae44a2642c2e5314fb950fa7298b815b4beadab8ac231702b9d69252959a352d8a834523ea5315635d)
(br 143
(k 7 12 0x1533f13f492e2594a5316a20a39faaf23326a6d8c58aca4fdac73d6d175d157a8aba546e25758e39d3b9f89f31d5130481a4d3ca8ae225ec7ae95d778529035130692544c19fb0c2a6922a67e1c6e20f6b6d74cd1de24d66610faa2861529c6a22a497acc97aaca34082a4fae50ca72d158299)
(br 145
(k 7 11 0x3dc50deeaf2dc504d629f51506ba61afc5f8af55e8617f4372a7c93852d04c19b851dcc5b95e6b15747af262d74819faa44d95e2be9e1ce3d9623b936af9b9270afaecdd7edb099578852bc93085579279d3e85593aaf15693bc8854ec158beaf18655a4d1eef0cd9b849bbc52cdc4dae6ced3d1e5ccabcdd4fbc93b2be86c7)
(br 147
(k 7 16 0x186a4abab32bb3f186aeb1c14ab327ca97b852a5ca9152bb315ca10a2149f2b8eaf71fc89315163167e2e661a92a9b953f31d3b4115263862d246dd4d6b4ccc31ef5dc085b95654bdcbb2249d316828113ea49965d912102f71fcbb274526967732e8a0eb590ee65d144ea5a5bd3b3b9f6cac11b1636821dea95269e595539993f20452b0260d25862e4a5316bb61186ae9e6575536d96d277419f9deb1)
(k 8 15 0x52d04a78a8d94a5ae9f41cb5da98b34b53f55ed6a1a2c57a5a2a27d2e6ca429ea5454a99296548bf53db62142bca52ad1ebcd754b16eef09757b6c4b8976d8db19b53499575593f53d6eb31ca24cab7a90a27eab52aa45ac8f55dae3bd7e26566a1a7def332ca283794f54a2c65188529566999b933a18a9abb651662e51ee52baa5a78a9afc6b97e57b6c25dca30e9253ea656ca8d3ebab312e296baa97984eb324cd528119a224712052e2957610e612053b5112652d5b4ed665b66661d04396ae9da5ac115249a7652ac5df2f)))))
(k 8 12 0xb0aba2a48dc096b53cc3534c0d75713e93324e4ba2cc3accd45357d4b4b0ab3951af8528735998d726b43a7986a512f2fe9e2dcbfa694f4deba2e34f2fd3791845d3cc35764ec513e4d549b2851a7c50a7666aa425d5224d8e48c934f9f42a4976595e5f98e8ba79570f752cb1b29212c66a629f42c68a39cb112e9f9a87d33559b298a8bae895a2cb314ac70ca7a9494854a2fe6a9f6185298a5fa7e564a39aa56b32b2a2a6a1f50a4d54ac726a5b6ba4bed64bca3a7aa43b9ea2250a4acca28d599aa7d331f)))))))
(br 109
(br 141
(br 147
(k 7 12 0x304b12fe77d84b098229d636715e30ca765854a8440ac5ea2c46d205ad14242aa55d77d3c52ac2408b3609ea50479a0ca0acca7a835377d2440ac22bd82588a12c5ea2cb9b634b2dfddf431ea3d9ce6190933464d3b38a9682314a08e2425036539c52b0ec24d545608a294b432ccc55886294ad71352a6d640a9c5397658acc52b2d433d0c354ec2276c5196a5a0982588f5302c52944ccd54307)
(br 167
(br 169
(k 7 16 0xbb3355d0e3712e2a1196c14847bb3a4044d616f23dc896b90735d8a4f2f6629075ecc519747cc99460a4235c41ae65f9aec741c9e41cd732ebc7a96f3dd42ca99d2cd43bd9495a65a6285168d6f1867aafcb320cef15ed714258c1d21cc8f524aaf0cf6bcb4a1d8441a8747317b6106c725d0735f5e7b326d7a9a315434bd47b48af18b49878c7afcac9ea5a3364a728d7629795c68b41)
(br 78
(k 6 10 0x3147b28b414bc958f64968297b5c24cf6486825889da4c8597a9483a5aa68bb928aa594e5c08a132c85a2865a7771196b0aa2a0d24e527b2152b0c5a4a34acef1633d52aca5c4a95268a2c64aaf)
(br 65
(k 7 12 0xa542453b5ccd2c2a88d780914394a927b094ed4a4eccb6b9255159b411ea529ae3dd0735eca424d7a09ec398fa395454ed4a3dd0766ac439851a84b1545ea25ca75299a18aa751daf2f17e838ad639aec3)
(br 195
(k 7 12 0xa4b34d7149b093db8bd43160260ac264d3319af32e699e3c83c8cae1430920ef525ad7334f76519a3bd077aac4214a14ee1218f255159a4b53b6bd0433d4a5156566cbca3890a76a76397e51d3b6b8930a7afaee0ec3)
(k 8 14 0x7bb4e3f20f8f57c6f266919571421dde9333cd23b790a8395c51ed25c67a5192b25b6928c6b96662cf6ca7b18a6b851e7d51529955fca313551579255159b410a53a8fe45cc741d2610299146a153853a56a15d883a8cbb62b0c9d867d51b8aeca32a4e57a91712f076188f1ea9de54a31de53cf59a22e8f1f4a157ac425d5e28d8e315ae0dda34849eced4e2bcd7598935a53d77cbc5fabe5cd8f57c6f2786a0d46f31ed39e63294f731aebf20f232b8f751d0720faf14a2a55e22c9366a9c595255155e225eb5711250cad620a9a2a76a513d62a8b090ded78c5516e65fb5c35e4aa2b368217f1714ec711e439231bd4f0735d861bdaf0fe31c66394df7318f5f1525dafe5fbb)))))
(br 157
(k 8 14 0x53909abd84a4a87512bb0119a84b042eca7848a7668a12a454a9c9fa8dae35ca750d5ee720e6b867b5e66153078493dae8a32ecaf73d4c9e9432cd9a16150d9e77d5ca4cfc62dbdae1949d4554515754c955e3bcf72933f153071eeab95731e7e4fe0e3352d04504295deb3a9e92282b3142a79ecbca1a0e27a3d22d415396b4ccb3a7aa77a8a752892a329ea9d4357ac48798511e5098b614f450d260e23263a5ea7b38c529c92a7a9d6b96f18f5f2be86c3)
(br 162
(k 8 14 0x8532caf1672cb8bb8881aeea4146a12c752f52d255eca5a6fe424c3b38a727f41b9e7455f16426ce27f8b15e65d9f2a28457d9cd72ccba2cd6755e443d4af978f532c50abea62bdce27ecb61e14544a1a98a1738c12858630c54abe82294c32bd6325173a9a96af8cb4ae8e0d7a9dcd6b9f8b1214e718653cb4518b1a9abecf19133b28b4946a1545ce15e6bc9457c26a617f171ce6bd5d3f618cd294c32bd63430ef15e7acfeca334af35ea62a6d7334af738a533473942d71ea95abe5e29cb332cbf4b4c55ed874913fb28b4c24a75ae5ea989d6196530c7a987815c502494e5608af0a97a98b6518629e5ea5508cd294c32bd633d)
(br 132
(k 8 12 0x18b4154c55e7f650c5a0a8f0720f672ba29dcea98a7618abd85535466629e9658551a3c94b4aa2a08a3d4cb4b0e4a2bda732eba394a365435ea3330cb5f9af4b2fe35f16b0d06cb2b2a239cd72a6ef2d251aa707b2885152a518540953653969b431967391739c60abcd7b992130696a095751ce75046bd2f5239cab90fb304e9d4f5b298ad72a687ad2a0abc5994abf95e5f97b1af6532edec3c08e7595412827397c55eca73a83970af3f982930d7a6cbf1659ca9c3c43d5266d5d4728260cbec73d)
(k 8 14 0x16b30c812a6b2c04a694d54ce645d07619472e35357ac4a9a965bf0652d4e3d892aa458e958dab871404b1b4d84408a99747952881448c32bd6351132204a153a6639cf60bf4cdac6bccea62569e9cca9abd62133792af6b28733b28a9c1ca5a93172868ba0e6bd5c65a474761e04a894261ce73d871544ad26424d1ea1618508faa7116731074797e3fb0c4ad3d27abd6250c92af35f28757b2951356bf94640aa3492cb3d97e2c4493a4d5151464eb1455c08c54d5253e857943411ed2f52881544a130e419ce7b2ae83d94a3a0f531438ba0eb127b2f7a895a8672a6a8a98a0e2a0cacab811624c8b795f7135d2f50bd4539665789d5892b3d5427d20e35e8e5ee2e97a95864bc8ca7a92b5c4953db9aceb315e878a797cacb7abe579652bc8567d0c9ea86a3c1d9b63))))))
(br 131
(br 157
(br 93
(k 6 11 0xf53355d2ba1952b97832a57654bd3e285cf090a32949d628b13e897a5c42a7d422751ec3187aea7263aae1829f4bec72503ea95ee2be9793ea53d6c62e254abaa530eae5754993d04224ce5191ea7)
(k 8 15 0x2c49aa2ac114a58a74498b14bd364253ea91565898254d2f2c54154858a953af714127cb114f734189d305266184356c8330c93a98ab2730d455ee2129330e1e2829321343083c19275330eae97047cbeb623c9f49a8e314a92c59e23c8ccbd4e24ccad1c30ec6a8d7435ca549a8f4f30625c9f95c261e424a57b8c328e7bd9c18d192c5268f16295a82a10c345526ad8c353f0a548a9296baa3b145894262a9e7ea30c5a09626195d505ee14654d04b16784e962c3ad941152b12854f272a22b58229f6d146a19272b142a7978b9a0ca348c29d02609436514f2f4f8508a152a4c5293550a7423d42a7619091af5d53c52a2a2953ac3a985495d526caa53d49cc947ac5682c7))
(br 169
(k 8 13 0x5754128292d8caea4b591824d5255492556d3c5296f4558253d59126b7a8f632daac94b3f518294b19fd3d2e2741dd465847752a4d1563b0c618e7216b2496c639c7ba8549a7b3458d3f5191563bd451ec651e1e2e6c59f875495825347aa14ab99650b14ca8bb255489310a9d13ac5157429ea65aa54a51c4bd5c6b936c714255d2665cfd5709085ab8a098677a48817a861e4c751876765886a9365574b78fa54cd54327)
(br 145
(k 7 11 0xd59ce519ec28672a1d942969aa184c9c4a19ca7c2eca317651d954a28d8b4110a58d4f50b345052d55c5089f47d8d764b56351bd46088729c8f11942a7d760a7b1d3ca394e215768f27c4793f0f518ab9dc2769ea12158ec314a628811532d428609dc85ab89d304a9658a97a8853d4a531453cd54327)
(br 149
(k 7 11 0x6198ab28a359557524cb52b5c62d159f8abc96a2f528232d655cd060815090abb61852b1c5594a9d2a4c10a1a0aa2a3aed262ae9731c6190ebba18f743c2158aa1941126a1b0d433f51c245194127c2857765848284775290ac709f4994ea313ebb618a124a85668a32edeb63)
(br 161
(k 8 14 0x2a4c13341c855c2517b694e8a835d0649987950f5c98c32dda435d06499873daba5c4253e53bdc84ac629ec31eb41594849ea596c65ee9e35ca9154d485b499e2f69b15b6315b4f30e7ac70b1e54b298b6914b3d848ef4bcb795155e9e4fe54509624fda4b1921b7aaf3d61aec3d6825394f57d2f2f6b7aecaf88aa3e5e3793f632328acfd8628450d9455a14214a19fb144193654682a584a8c504b1628a4d04b17a8810da549022a5de90a934142885152f521aa4a9430f0252b154327)
(k 8 12 0x53ccd3d4b2b5c2c4399fcc79f93f27f4f35ee68327eac9931ce9e1529730452a4ac70e643aee122edea9327aa490f97a8e9b94f14f09142f5212a78d773962a0e0c61dae35cc5a7dce7ea312f51a7e6389294b2f14b410bb97a7f658491525e9bd959a28ca0acac72edeb6308f6385fa5cc7ab853dec5cec6a327a4b69ea4ade5cec6bb9787792fb1aaebba38735b55953cc13341270950a5e37885285494b51ea311e37b1e7ec316264c7b4bc53ac546594b14bec64b45fb2c8515fb7a5a3ea858727))))))
(br 135
(br 80
(k 8 13 0x30c61e0480c242750da49027d1eeb7a0220480d7495aa6124aca9524fa276619f41764ed96561ed2b9ec270a85202ad94d95a924053d1ee4ad7644974548a954693651de95d350b452ae26e02868cb66557a483e9c444ab4cb28e5627e6e09b95a93450c2cd09b9589f2c66e7d1a8c131c738c0a4d865895458d866b8e72c676939f4eb350c335cfa5c460d859a1f4cdb187d2a43aa4c54a7612112589768b2513a12e4251ec34bcb15189b49c97c2552c506b27d3b399012250a4b6729387f2159a15e58bdd2e495492cc49a925153b97cac2bd5ba7a7693cdd7616b14e565711e9f2569bcbd8ea5)
(br 168
(k 8 13 0x99b5c5d8d7a99615b676a5b0c3d8bfc1aae4cd4b2af0935eb252ec62ee8b2533232cd7c187d2ccd73daae60c7b2d76d55dde4fd5b8cd3c52a8a5164a515df49132aea660fa52b5ec618f4955ce732ca4aae659ced71763898258abe9e18e4b8cb51966d72dec09495d8bb28962a522a2757660962afa28b78c749976c30fb5d0bb61d3e760972c8970b257b8aba7298ea5126990a240a76132b0af53e761ec4995f534bdaf37)
(br 88
(k 8 14 0x103251bc929f455ce72ceb61f65624caf9bd8c5f9de6593e1f4f695923ab8abcd4b292b73971abc959b4f1ca4989d65a5a39c936685913a6b13a8f0f6aba567d57d1456e6622c959f6ba26d834ac6695f57a7cec15f5b53d3653dde296323034f9e8cb0de3eabe6f272325164a28e511ed6fa7847d3c23e9ea392eaba4c5997f2d14749d7eafa981fd454e946cb4b4af918abd3c28a8f4eb2c5997e55e9e93a584bd3c4bd165660d57464c1aaf4f2af3d4ae76c3)
(br 64
(k 7 12 0x1963e842c051f0911e3eb34629de65c9c658c515d2624dce24ea697b5c1ddae4d8cd478d723d5261a8c28a8aa4d821268ab052e51884a4c355b449d4c49b9c7b125b8a032f54acc27ca360854acc8f84a4e61aec28c82668cd3a90a8a94f0cd60d664a19e3290b814068aad)
(br 96
(k 7 9 0x2e8ca7926a6d1ee5d9f4a2a6a1f48f7b8758a8751b47d49a64a2a2a23dee49ab42ee8a9d83aa3d9a28cad6b8a327e4e4ec659269f28d36890ad49a665184ed767d21e122968aab58635c7d938ad28d369d)
(br 176
(k 8 15 0x14b0935c14b09b790a0d7a7a4ea513a4294b0912642b348a10b093dd945d95ae712624c855291223cbb2fd3a5b4cd292a556d4c28cc7479663e95a3bd2b4f4ad28d3a5db0cb6ab24f4629cb2b0c549c96124dd2b494fa35c9e8efa792b15c7b9994f92d942d8ee4cd254252753256998fa92a7c314f2c35289ea4a95aa4629f4938b99dea93948a4953e4253b49ea661a950a24a5f97759295121374f6b3351d46bc94aca4a2d2ba9aa955a712124cd092669f30b5309d3361ac28610f385a4b0d4a53ca9cecc0d666a1acb9a141ab0ea9a9445dac56d3c3c95ac3b284fc253b276851465da949da758b01)
(k 8 15 0x92c247d2cc9f28c6b92b496123eaa4424d73d8571eea64acacb5d3b9792b4cd251f53e25cc52ed86a52562a8fa4f4c1aaf2518f2b52a14276124cca3b0c96aae9dd4c9da9e9f13ea989dc2533978a7a4d2d4ec52cf34961e14b5896d3d2b0c266d258656c9dcae5e53d3fa5528931bc7d22c24d5251a64892b41acb8d74998499a85166518cd5255a28cad449d45ceb64fe5661d53b597325cada792d4ed4961a96ca2242271615e569decf2b15a57986cb0af6b842aa4af3ea6cbc8a92bdae4ccc3b3afc578c5afea6d4d4ba797e52d961267b2936529b53ada3c619524c95a2a49256d1eb3a296d2a695c254f25e8494b451cea993e97cec99986459524c90aa314abb1524bd4a5d9469d6284fa744e94556b0cd715a5493a9b14f2969dd252b4f5865aeca4cd3e1ae93a9a966b01)))))))
(br 139
(br 88
(k 8 14 0x2874b07347a7eab9ee970e6a7aec928f20d68b3eaa4448f21e54a1cc47aed153a8773e8435ca1ccee9e93c90b4ac29eb6d28695ce451c97479969da7abcaca82a693f9e92b8a8aed8d4f29759928932bca1143a54954a2b48f179225369cd645693747d8c9cd3e6acd1163352e1c47d1e55e5d8cdb693f2ec2beae9fd0c9fd6d330eeb49cb4bac8bb256afb18306ae972c6ababc47aec50d2e3f93d57cfe9ec312e5d8fa5693539c9aa7a739263bd5ca16687732ca14b54a4cd3f2ec97618891ac274ee679f44ea3ca10cf35d0d5f4515e22497205ea4cd4b29f5b8685998a50c8c59d6c5098b4b9e8c58c826d0255bd4cb242af2868727)
(br 97
(k 7 12 0x454bb1264592e2bd961947d47849526c72ec84a4ed1ade9738a941c4bb52a1459896b1d4e50425cee9ec055e9912e22d2549a5a428cb4b54e4bc8f5d93d48492d055e9d0af8094e49892d656d202a0d153aad0d62bcea1cc8b27e97a5d2625d4e62935494a2ab4a72bd3a2bd2f23d76a1)
(br 151
(k 7 14 0xa4db46ad7f54d353d10b852925486b21b7329e97d2b0aa517d73aaec297d57d4ba488125cad54d14c51eac297da298a50cf51435798ed71ea57d3ce213b0935ccd40dc45791256a4a3362a2bdca62857cae8a25ae515e72bd54b410a5316029bc84929598a873abd574b457d268ac114d4b454af2b8cf5ea2bca915a6095444943bea9a85a28bed164a628bb1564ba6eaf12659a869995d4aa1)
(k 8 16 0xc5b99de4baa4ad03ea5d522a6124d9ae2868728b694f55f012122b46bcd485316022e67792ea9224ad38d844488f2a4b34c8cd5155a4eb044d94e429522bd3b21145524c1485010c51f4be45ace66e54328da4293a62df462975525d854bd54e35ccd49d5a812b65fca629cb326c4d85c53ab8972ec609fc486d293a7aafa19276594514e57bd51ea115e4b8a72acbb44896e7d3726e5933e4ddc459a054231d6d4b55a3343893a42c246b99b4f49c3361a4f52d5493daea424527abeae2a4bd54a4aca1cf44cbd4295ea13d392755f4f287277289e9ca4ea2c50cb3a5a7e99a5cbb27e1fd3ad709b2967b27628b4b173f2d2c5d5c585699faaf4f296336ae3d4a5beb1b63928cd49c5395a4cbd62a5a4a957465c64396b6a5a474f1ca54ae325072bd6fe798af65cae8b41))))
(br 138
(k 7 10 0xa312b9fb0c53b344598e4fd469b27e9b8c148541bf94628cada6e8fa9abcada922666f2728e4ae7e09d4bb5c51a6ccd266a08a2d04c14c94eaf979432834993bcc7a99a32c7ad0cde23d432cc2ced72b4c8659af374585ad62a0b3440a82f52828728258abd4ef7)
(br 140
(br 119
(k 7 14 0xb1224995f54d11258abcbb14d23d124ca5c24c93a9d021f562a90977b916578a92ecaf938f71528ba58afa8826e66a5a4ea92ec5064eaf328bb2bc3eb04eb651592ce59d3d3b99a7ea5c945d8c21547d38902852ca3d9862ec5d986a22a4579068210abb15e972c2a0aa4e224d0d23d62a52ce5fdee112c120440956b1938af14ea9918b13043ee2c9fb5e5745)
(k 8 15 0xb130ccd19b515146195e66ccc58912628a353cfc549611322a4bb40d058a28cad448f53154558c9c6b9330bfa9a56d7a785055399b5e6e16351b5c53cec58daea7a76af97851916cf25c4ee8258abca090258a9e4ef30da534fa1d4811527d5888f20423c9799d3cb5a9e8b29d5a5055128695df54d448a95c44b9468129b414c82a69eaf15e43c9dca2b4a926527072cce9e93abccd428429f4ac8fa3ab5c2c5524b8812c6a208b4092ea92c4ada5bd421eb226440ab4b17a96f27c853ec9eca1844529e99aa43ea663d933b293f611522a532404fa711654bcc2264e35115e65854b5d4f49ecb410fab1528a1b04b11655e567bfa8733162282976b99a528aed0456b04b157caca1c8e8af7))
(br 134
(k 8 14 0x26ca3a9ec3075b2a4a9aabc16275b2a6acd0b1286ca62a6b270b78b19d9d4c5b2857ac4a19a8b12bc57a854a21296aecc1171b294a9d9788b3042864e9d2a60f74f4ee662ff3517ea593abe46ef25e959635659a33496a466f65e95abe9e50495d4c77ac45184da5d7357cbe76f3276939270c14e860c24609f5594c99457895dc5324e899c2527509d6ca282ab2769b93b4dd43329122bd3b2caa1a7cbcb9ac244ac6848b2d84896689f19653aacb19d853ac4b3a7ccc2c565b0a9f2707b5393258dae2cb2f27e122bd572869e1572f2c49f9dcad4a162a72974f29e4c94f2729f2b07d578a1668b12ccab52cce6af7)
(br 132
(k 8 15 0x15b2ca7ad3c27f6580d0d2527a4ec9ca789ecfcfe29ea1ccc4ee9f5729ea1d2d2e56c53d0ca194729e9f332874b5d8bea973354ca58c59dcf4276ca2a54a62d0e4e182306667f2969983daa4c1aba5c4d93a53abca794e52e8ebb95bbc2954e296660b32ef3240a84a529ab2ae240942a91652954597857bd64773142a89df850b37aa6693d86863bd3b52ca294b4314b50eca52c9c5f54d54885c28a928459bbeca50cb32a54aa2cce9e2ccc11aea115e52d0ca194253cec52d3bb294b279e8974f459204a9156bea7a990fa2966d1567d548ab4c88114699274ca25e3da6436902aea8440a74eb652fa9e9534bf0a2e651abc40aec57956990fa43aa49db2a143e8af4298215e854c8814ed1480871404a12b8af3bd4fa996b32d4328e82154a33d87d50cb330aaea42a19789f9f4a74fa9656f7)
(k 5 5 0x29ec329e42abc29d4a9abcc2be6a4ec97d3d4af7)))))))))
(br 121
(br 134
(br 157
(k 8 14 0x135494fa6093a8b16697302b6ab2a31ee9095d1bd33157022bb15316da25e90b9535494fa4850107d53a4ab1acabc3e89fa8d334aece908a30af58c3eb22cd250ea8a98b6d24b5997a6c59d4bc092f48567b682eeca92cbd2152cb13e887ac499acb0c28c51e050229c5d2744ec544cd5ec52e3255888d274a4b9642272c54953550ae4a0a92ac961928975ccc31164991265142b0c944d946605124c9d6ca584c12866acd12e1e55e5194b334f71ee71b08c31868b2cc99aa6022c2a4ccc46a5ea9d7497a9cc3908f720d3323eaf29eae9863be676d07d30c67579eca7a67574ac1e55ea75887ba5caf33542a5)
(br 172
(k 6 12 0x16137ab7ac4aec042063e8ba5ed724a9a852a4a8a9e58114a8a89d92ce56222a9ae05691e50229642b90b18aa4a49501b287b9ab34a5a7e12157947634fe3e1f46d1c48187857a5ab14048ac865ec3)
(k 8 13 0xa5e04b9182668ea62d946697315282b0c948092bb08c390a94519010c399a5761266ae98721528610c2a91d499a94b9b2a2a22a264893ad94a4b2a14333b2a959b6d12551a2e9b9652366615251aad4b26e5e2fc4855e9f9192fd471f4cc596da2cd4a5ccbc97acea5c3d8656d434e569266b6d2450961caa94a4c9461cd42249b35aba619415254352ee76566d8c7ba5e3dd1659d2f4d8a59583e8ab9f51cb3bbf7a266bb26d5b28f2bb7897a6d6b56c55ec2a0cac4d4c5c094b4b6b87d5b4a52dea32fc9597e5b4a55893f43d9c28adf4b0a352cbd865a45794297a4741302b6d24286e2b0c94b0a3e5852650971584a25ccc33bedf650a1b88a1b0cd430e0258942a56684e55e8fd74bcd9462d34528a3628c5ae933b287babca338935409395a543710a53151556d62395024d4a550e05734f)))
(br 138
(k 8 12 0xa0a2c8110343283490a32be7ea98b154d3fa1881a4acc50962a1a92a92825c55d58949508b8abab145897274bb408bb2bc6695d132815195f3f0af8ba1e2c4a197d4c40943495987aa0466a844693ab10a15259b4154c94a09823dd0f183271628da1e564b997d4d671912e13a731fcf725d21408669fc5c9eab6a769712f50a42264c1484ca5cabc7b97ea359852dae335ef4f236999512c52105cda4e7a7a85eeaf142629664997d5cd4b6b8cd7bcfd16292813049b162af13fa7a764ed366bdb45250228d4258bd42c521c88b2486921fcaf50b35532b)
(br 135
(br 84
(k 6 12 0x1ca62c7d194948518258d1458a5f3b0b14be769b29e9a98a428b15794f525374dc9c92927b0892a33452af3b49d62a523e9b8812864acd)
(br 89
(k 7 12 0x9915a46d849da8b510da62ac4528a59aa4aa109e19a8719cf6538a8d153b24c6c115351c48d2b6c24ed4530ea224e996099430c61a88e258a3c45cc39ea325654f9288ca4a71b08c51b56212e6129e712c6a249542b912e51a4e4ed274d8c1618c31ec30e93454959a81)
(k 8 14 0x52452cf5250815cd648fa4a9e8855795330d734f2deae92e18681306325446195eb1928c32bca59ed148f94f9ea6f3b2c229d824f53758c9c6693d4d8c10e2609e4494f649916871833d0f6abac55e29ec152d3d14a4cc52a2e8a92ac57614b4b1272773957ac54e4ed4b0c19ea96792b29ea96873342853ba7a4a8ca7ab161860b16bc9f5673156d0712c4fa1f6cf591622cf4f49549a8983455fbbc2c4fab398a508a2b069215bc0982b8d3ca5c9cb9aa6add6419681b8857e057158983459e88118b613046468ab18c881081acd84658bf32f0653ac4a192a6f17)))
(br 140
(br 149
(k 7 13 0x59cb116f4b28c0ea929f4b9b298a528a37a8a5b6b5c5c8e52cd5e2bd6f0ad57a1ece1675116f57d04c15f843bbcbfa5859bdd4629785574a958d148da6646cbfb382a6aeaf979335894535cb91ca54a95ee30c42a2ca90b97bacd461ae5c987651735da5d3c2c6af3b)
(br 84
(k 7 13 0x2ca96a767d5155931485146589652b4851628d43821cbfb0984712042668b77ac4faf515307db094d40d25ea45c872fca4a8e8a28b49628ac8fb615064ad728a62a4a429eaac8aca9ee5215ee214a0d9d255f88bc94c558860963595b4f597abc2164e46ece1ea92bbd175887ad9d255f93b49d461f55931485494f597a6c27445a98f628d1a4ec3dd84e245c2fece97a97498084ebbd62a5)
(br 89
(k 7 12 0x4c8973093b38d4561132c126e9790a4bd675c55d4cd04428fe6092e2957657bbcab8d73de9e56d4310260d3e3e19f4f47e761762ecc240d45413065e20451d84b2b0472aca62d064e314d726ca52e66f4904dc9d822e5762ec85578a1a97454952f1707ba2c7f7289b6088b25e9b5d9513054157846d3b4de9e8b505252ba8d902995185c8cb2bcaa42d14e54952f53)
(k 8 14 0x14f4ed3d574a28c3c18b93d8bb216ae12ebf3dc52cbd4b3087d224a51ec5fe0d5738d44a59ee5faa2234a538d842cea190457946714687d5153a29cab2bd3341055c9d0e24e8728d3647d86514a7d74a2abab09847b96f515ca04234995788fa648d61936c107f25c9d14a71b0899608265eac0df53d574539324ed16821ae5ca4e9d24e61972bb15623d9623d764dabca5972618af504c10dab1a2a4e973b86ca14c127461972bb0f75ca5d020978f8fe57a1c5797252bdc4e9b230982b145c5c2ecd635ca52e48bb0d3da58bb20452d3a4b94f4ed77515042a359b2b065e59d2f49c93a7aacabc29d164bd2d0e5e45d92e57d9c2bc611c6a2a09827d5f8bb2bc3ad946195f2512e12f3352f0a506bb451764b8594e95d57a9562ef))))
(br 141
(br 84
(k 8 13 0x4d4a7a76c514f5244bdb2a4cad256b9274ed362fc8fa572f2c55f4506b1968a9a98a9294f484855786553ca78caaf24a9b9d94947e4e7d14e5d8b3cfc7114f615f88094e5dd9cbf5192b1034910e5197f4fa58bed254d29f6514ea7dc4a1978872bc496de358a79d9f562f50d924e921ac650d67da694f4cc45ac26092ba0996ca1272b53ca7c7c9dd268a9a8812841ee46a5ac453eca6792658d064acd256a992b978f613b97acea5d2453ecaa6cfd2b809532347bb0877d3d1f4ac8b92f2558a42a5)
(br 89
(k 8 18 0x5167f5b1ee57516618bf4bd323d4559954f1f25a24cca2bc7bad291e646555c779ae7bae8a2995578b8f75a54b48c236af6b5e5174c96552d2d618c3296adbd4aba9aad95756ee6a5a46b9176a55154ea0cf49392fa28a79d87b28b2f54c2acc1546bab592753d96e627a3068a5d12f53d94f7a58f7968b18fb653168349141295456697e5bca72eece19c7f2ee5e364c1334bba58b92b4b154436a8451a05ea2ae3054f813324bcf652cbb53dc5419e850d253f1822fea62fe7f690bf2c5579f87ba9dcca4cb63f4f16254481287325855132867a1cd73d8a554481284b15385894254502cda0c94528d725caf25ea77a8d93d44da4caf15eb91ee57a168a4bcbf10b6919b411ae5fd2e9f2b)
(br 64
(k 7 12 0xa71865dd3c669824eb5c3d6b63d69e3d4c3093b4ae63ee50d733d4e11aa0b3446a833d08d459074b1eab15b8d75589b2929ea9eb95dbbc9eac67290b2108f9b2d710ac3a28d93949728dea30ca5b5e9f2b)
(k 8 15 0x494a8962f513d24a31b8a6a306baa4d142cac1a4c9c2c64a8f941a4cec59ee22eeba306934f12e2852123e25ea67b242931263f94e835788324d3a495494f44ed3d765909b25c9d678d93049d25d6e539674f4b893daeac521579414f44bd2d212c576630afa2a3e31458a9c995067a49ca0ced45a48bf17e7b0af53a0c932ee9e6d0a5b084be9aa5a8f8b0894b946834cd62494f5b18448834cd1a1b49d5c94a47d86b130541a291f5264e47c8f8b1b3a9e7614eaba56b12576130461d069ee50caa089b0caa0a3e9e538a7182a0cf4a887b5098249545a0b3445c939e95da7ac44198a5764a364bb306922ee9f4b77967495492cea7089589831f16e679874f72853c7cd70c38fd8e421fcef1af3f146216d2b9a82af16e6193f47c4babdaf771429eacea58e558946f519ab4a82a5d3e568b))))
(br 128
(k 8 15 0x14acd1ae93a741b9232888d42abc5387e35aba61aec3592f2bece3e9424dd1e9719a5153515cab23d2e32c9b23d5e1425723d76b30979f95e2dcbba78c34785d99b4f2bc9bcfc2aa8e569864b8df7a514b154cc3288d62bd0a8b0cd4b8d730d3a30d768112752e924fd49586da4bd5752ca5cfe9a53d27628af25e669bca5b5ca0cfe8a2fc5fa366a2352f28ab152aa45792e54d5d55d762ed0212e5d95f451ea5295f570774acfb5d15e4bb0c3dd2323d5e51a647aa56a75995d4fc61d5c15cab23cee28dea13d571ed5ab32ba2be7e336af2b4587d49c97b5c59d7e58a5eaf02351665b295d53e8acd22e4c947a7a95531f08d27493a766188b2ccab8115d1ed536b95e49d36619f43daa661d666a30c61a2cb30d799aa54b21)
(br 160
(k 7 12 0xa5a2c5367e2ad16cd25a45a7e4fd9a972de42abc9e96d3694fb8a92bb29e5349927e3890246a5a2067ab17ab9435d4fa597715f4f9f949b1c949385db0cb790aafa789d2bdaec51cab894b778f72be564fc61aec58abe4b45)
(br 88
(k 8 14 0xbb30c593bc6d1968124eb328a92aa426cbf3167a2ec972be4a2bcf78f94f9b854afccb0837a9df4f1971f27e938c5a5cf45f99737c18af334f5186669de7ad3c5bd5e9f8cb93cf537cc93c9fa4e99845abc93a0d33529875a4a7a7b2d15e4b99a8930a54e4453e4696dc68a2a58b6d28a535457a8a2e44a2dc4ef2e2b0bd69e516865642bf02206c2f512d57a95453167b571ee99a4e32c9b57a9c4cdea48d6925f4ba28af52e9f2b)
(k 8 14 0x256af26c6b893ca92559caf770fe6c98a6c5635dd4c26d5e2e54f5dcbc5db0c4989b5da347b99a1ae57bb94b3dccda984b9768733586136cd468a7aec4bd2ef527e9992e29e411653a1cd4f5db0c4693f5493ad706b91b774bd267b9255db36e28113758d2772937234c39a93d4bc8d286a4a7ac352c842e5ce3d6a652d674f4d749d1a22c97274bb6188915a54b9c9294a4495a2ed735330c5da34e25253d4de421eae71727ad4c8d0a5d3d3ac340d844f5ea62a4a214c54949ebd5ce27af5494c51ea571ea62a4ae7a98599523914a52c874f5eb570cd57caca74685792e874844b976cd6186d2cc812a4b195e7be44b18bba7dc52197a8461a4e2bccd1ae9394966a34c08faac99ac39a854d774bd5e5e59a61c7d4312f44cac4aefa96a97494f68ac1)))))))))
(br 101
(br 135
(k 8 12 0xaf6507f4e942e709d729ec515ee5f9f4549234f846c8cb1276a32773d6793315272cedeeaf051b9c9f8490719f331cf4b9394b2c4a34f6769b13db293e26ab1a294b9389bd2d3d2c6762a4b8a329f838b8cec59d15eea527a3c840a756227491a770d51828e6691a569f83b0c9d91b2673b7b859b3cc346d2b08d499ce61ced462a4b31872b16661a9f3b9e8b72949a899a34cf9d893738a15baa44ce6a2ae3da0692b316e102a361cac274d6364c13cc5e96d7)
(br 123
(br 82
(k 7 11 0xb89c52154493a76a2d04425274ad4b07b0e34155cee1a4cc868fb2b8b9dc54e6649846a82af8b956b32567291f2568dbd53b25709b891b6b92b4f49ec6c8ba771f25709a293f394a2a9699c5d2b436328b236466661bc8b4252649c7aa4e8e3d5091263d11aa793393c662e46d4b4ad65092b3d4c7b213415588da3f71126d70f64ace5a0aae76a9)
(k 8 13 0x2a5372872b26654d474ee9f1b0ad4590a5d88d4b8812b48510258a342c51a730a6559f5531716654c548b9662323f956731f552156b314e55aa6b1d2d3b1021fd174343c9c4ad438ba8223255c5e6622f431565bcce4e0faa92cc5ba8f2b10a45e8e67d0d33a78a188595a2ce522eb3a2886a2c9a90a8aaa4e59dabc99a9625699a4ea60b3a9ccd415588aaa68e2048b22a67956a99db5c40840ab47d548e71ec95d4c40952f5428458ea9d284206669faa4b316ea9a772bb28a1a66b30a12751659cae8b09))
(br 131
(k 8 14 0x4cc4dd5e4695abc95a66bb25c4854a4685d9473b49d630d0ab1569d304bb9097e49d624356754525518bb58c5d9473313a52a1a30ca79ac9e462c44e956a309d235470d1629e947359d8b14f47f13d84a76bb2429e97e9707fb19474ecc39fa66a395a7c56642518a58492128cb1a78b722a9aaae4e2c5ea1469e962f50f549d627d0978b95649a963631525294143212673557d3c628a79ac9c59e6af5918854949ea9452a7a2ad46d7162f59589face306b2a313652a7e9587d2966ab129229e6b3d9daa45493e2431b29e9a90a438f2971599fa424cd3ea36193346c9726a92a8dae2b4a91469ea84ac93f6513e54c96121949f2429fb1461cd64e1ae3eaa5ea81)
(br 107
(k 7 12 0x27695cfc5154654d2c8aa6aaca7a43515a5c9c11aa3485531b13a2669390f43ac89f8e68daa4afa3e39a369d04f47c9f45a1c4e87ac05525158279a58505b22826b1e55260d2caf49c359021e4a99ad522a441abd671b9e91b236a54d515115a5a4e99a369d30426ea5a9abe4317)
(k 8 17 0x935694e50b04243234ac53d458b8651ed2b5463f4b4cca2a771b4593346c7f40a743c8a143a5c515218d8a5a7f0d48646a31468a8bb25c398faa98b8810e63eaa636f5152a58fe5d90d20d4652cbb25e2e11640952f551454cee369b1524e9821833f52cfe4cd4f4dd764cd4f4dc41cfd4612f4b1068717e7d8f84e982afd2c57e96bb1eaaf94ba1a5d338b94122c90a0452d419eaa637092963d61211640a74a125ca3618a4aa45493ab116e5696279143c5906a4afc3fc8486a42a34d85895a9d25c20d364f92ebb09fa490272a42c112145a8d0f27)))))
(br 97
(br 107
(k 8 17 0x7921e5f89f3be5e3c8ef90a749092f4854b3cb0455a4e87a8c52e1e6447309d4098f4f8b9534bd1759839cd4a590c6c0ab518f2c727e0e1029d139438f2c714b4550e3cb062e3051777d0c9e8fe234a53c87959c3cd2c50a833d4858e08763c3d2e29630d4447d571ec871e696978b72b67a811cf41484a14e84bcbc879de5165e53d8142545438f34b302b6a8b3d4858225e9fb1c5b67eb1c3425d394567e99a7c2969ca2a8b498a71d48b50c3d472b12193899a4ea313322b3f49d469f13f13b27518f249e7ac783a36304a5a4f197792b4344ad4963cbc31d0e9788ab1d47592ca5245298b6186a72454c528c79a7d2c9aa565bd27c3abaa7cf61f3b)
(br 119
(br 149
(k 7 12 0x285235b49fcec5d8bb52e3e2bcbb2758a2fc45977691165da675f5054ba189314b2113a5ed772f1435dd2d43092865b858d5d5e4f52f1825bac497a865256e92d2d7652ca2ac667170bf15e9dac54b3e8b152e3e2c53d52d8a15e9d8afa2ac43068b4b50c3c52e8a9d8bf2c54b13a58e2cfa52e3f19)
(br 161
(k 7 11 0x2bc8b2ed4b1772f29ab294a2fd8b270cdb9852ac493a9723b094b10e66c9c99a972fa78af5fc34334c19396b0639ca8f5b4ec4e962ab578936389e9accd0935791eb15dc1c559214e54519a24d63575d8bb2ae4e19b7d5057b162bb282afd6e662669d334c119a58aee9717)
(br 153
(k 7 13 0x8513f398fe43c7f22d260f67f58b34499415f8f25c449d6c7f908466f67b2328b21b5b2333b58abc50a9697a4241d173c93b2bd62c1081469454947b23c855094a3369620ea7a8450a6c528a14f892d2d366b212a8b365e5c4c15855b4354953e424654f49423d5e60aa30758aec496c24da320c3515f8813c94f4364256c854e54b49c5089b35a42bb1367f97883d3c9dc352524ea5c65629d)
(k 8 15 0x3160e8693d47d0d358f75b20eab14f4594753d364e545b5c3c24ca7ac95b5ae9ea2b1c66919bd832a828bb59194353655cfc8fa5a7a90f31e8a18ea75069f4b0af285622d67b4b4a1538af162a14ec9c9e96263858abe7e334b1ab8835cc506ba9c8ab9faaea5a9ca5a744f6124b61a90a32ab863d3c63c6696bb978a7434c721abb15f3f18e6bca75dd2e3e13a62d2c4e94ec72f69fabe462852f484790f233850b049d3994157a9c1e55ec50af66aec57a0e8cac64e24c72a8a609e4a494f29cc5438f34b0c12bd7628526cd17f586e260cf48f9713069e8c8c59eac61f3b))))
(br 131
(br 99
(k 8 14 0x58cbdac34f4f5354fc9e9e4bb941a995bafa8c2969f212ce86a4a4f53f5054a13f51a5e5067aa11f480977677a851c7d0d59eda43c90ebc52aca9c93f1f306a9aef670a59fc36c72b0fa8aa6a17642a2b2f10152a6b3d3589fa9e6f27d7727f5317b4b52e55cbc9691bb09575f518bb56c2ed0a46a94b496bbeabf6514240aa3154d59a26d7b1ea9ad84a8cb4f3430f525b35508752953586a868f89d11e4faeece28681544c1ac91f2564da9c8a94abb1768aa4a428a17a95150453a854a6b1512876a8c9432852e274bbb3a8e5e095aeece4ae3e4d686a315dc1ad29a9ae7a042aec41a9cce2eca7a18faa1176811428fa87516688158551304f33b0bb29e4a52a6a4f4cd56485256a0a949ca832514f35518b9aae96a94938bba7cd6425644ea145199a9ea42a527725136a7a4e9dcd4f323)
(k 6 10 0x14653ac4a150451a7e5dd0d232c72b176274a1cb4519776319aa1a573f868854553590a044ac972c691a8e1a2ed234ae4277))
(br 149
(k 8 14 0xbd8bbb189729ebba5cbcb1a9699d0c2bdea2be8a2fec625caf2c325297a7a7d5c2ae5ba2ce5142c7a289ea74992867628a6b29ea2a4d335989db94b30f70d538531cb5719a9e96351696b70fe7b4bd370f1452cc3fa6ca78797e31c4198abba785f96290d5d7f2dd435788ca1ab72425fd5d439fc8c5d8a129c9d2fea1b1ec64f4b13349eadc7b878555cc48f0a40d14f50f65ba8614ebbd3d3e961f43f92eb750e7f1f1ca20c9b458a1a0c9b63858a0ca726dea2749926c5f899419368b10e45a2e90a046557b585064db1ec71b)
(k 8 14 0x16714757a7e878a3afef68b08b5face146993158ba7a6c28e3e53aec2ccbfb38639eca78f8a70523ba5a99176c5a7d2c15e8f459092af197289eabd6653c51a9666c7d8e5656729f4b142cd86d6c9ea2e908e545c4bd3f72a9eb624a8ca936756c90a2d7e13d58e4427b71409822fca758d944f7226552db2b1d218fc6c9e96f93a46304b148459c8ece162b348eb62ed471ca59a9cad976a394f23a78a3272b78faa713ac1adac714b1c6e28094f508a758c34638a14592eb329e9ec863f3b2428bab620292a2d7e17f192ce91c95662cd21a7ccc4b89731e960fe53a5d364bc9b29d7615ac74fd3b2c6b7aeca7b2a29e5a62d2e3e2fca0a8c9dac458a2e90a0465561c8acabdb1e3615e9fb945d87f9fa04b314ba7a7ec79190d2cc3c97e58b9440966c51caa4d164f43)))))
(br 141
(br 85
(k 8 14 0x524b3cf4a72c69397eb3acc7a857ace7d10653a84b3a2cac409522775d458b34c8b353c7cb5a4ab0aa254c7b4bd024bd422bd62296a147d2550c60a425952fb4953a588524cafa0cf612284b12965fa7b0912f50a82a50735dae47b97e9ea8245d62afa295d504628f54b5673d47c59aa74910e58d0e4e3dc59a864f453a1cf7b2841d77367b212aed4ca49ee90862a967b4123e506929ecbc57ac676ef13b7ba42589094ecf5369021ea93a76ef5489ea94a9bd45f94727286544f6a9a833b63c1c54d3b63839d4d41548aea835328c830af2fd172b26b210cf4592eb30fa15d1699a5e29515a0aa5ee0f721d21505164b952b32f2aea12928afa0d4c3d8f7a9a8297a0d437785d1cc891b29695e95d4cc88e6485429693d4855f4127a95cbe2ed7)
(br 77
(br 107
(k 7 11 0x50b349d1ce2762f2b484810838bb1c668f22065e908569cc39a645bd24afa9839e768ba5ea71fd0633d174852f99bbc839de43857a5b535062e20c238e629d152ea042ea1ca0a65ce1bc65315153d4a597aa49da5e678cf4ed2f87a2eb3)
(br 119
(k 8 14 0x4bcb0ab7232469325e2bd331cea64ee4767141a28c184de441d492bea60de5b9cc97d950625b4f1cc428f689498832be46102cd4849799f331ce97a0c5464a242af4b69f23242728c640a4f164bd3b1ce97a0c5b8c62c507531194b56f3315d9dc8ece504b1bc9f4163234bf321268d1772f3292f5ac97a2e5bd4d3b2ca93ab92f33cb124cf64ec8ca7aa4d944f5b249a948cd149da8b25a0acc5b9328ba665d92524a574cc495629eabca898349a28abccca4d7483a4aa4d0676127072a69dc96122bc37aee4e8f162909272833ba487525e42d145057663a969e3345dd2cb19289d24297aecc72be56a1)
(k 7 13 0x14e23cf7230c71714690adc90a4c63a2e27b735f880a7b0917754e0258aa345ad89ea42c713d486a63da8258aa60ecf07f1c4855da421c541256628c541ac52125663106a1927ada56817293d0ad2ecafab8f6a0d0c576a2a0a42bf143a29eb2b639153947aa4b1729c7a90992a32bf19a7acad1622e53d14cd2ce479430927aa4bd44caba53c6484a77074ad52e7)))
(br 93
(br 103
(k 5 10 0x9749ca793d43cf7a2907938b39da942a4fa5991f090ca10aa52429d25eae274f68aae443d66af)
(br 119
(k 8 17 0x54ccca7266a0a7b0919a9e9634549c93854bd485364af1ea6c95fb115e66df4a0d26860cd6b18c46962a09bd6628a8d504b1998a927457a5c8f19a2b15fb128a93941a7d26a71728a8485899c8523e2e5154f2fccd1eaa7ac6a69308354c937a8a9d3c7b9629ed155e52d3d84adc2bdee294b92be7a2859a31d775064219caf25c8f588aea82a129d4b4f521282b1738a096283107534cd6e50440942cd2832113a47ac5273b2564ad3d39945668a11426f1b2509eca2a129da4d4a2cd3324d732f)
(k 7 12 0x2c49dae50949c334f5959174854e8fa2c22f455c91784a4e81232a4a869ea7647e4e4cdea84aa46bc7b8fa869587b24d172dc9ecee0ec70b3a2a76938bf15e52a7693d751623c8131c7a94aa91474ed2f5492f599f4a396e9da2e9e1674f15e5f91f432c64197e2bd672b8b850b34a2abc2be8659942a5a085ba467b1428d504a2b9c95cbd4ef7)))
(br 89
(br 107
(k 7 11 0x1bca521c991471f2bc4ccb41eeee59541b5aa61435387adc25d0e1334b20cf61eb6523ea4a7b45295de87cbc438b71ec8753850516a96795d4cd4f87cecc38a1468439079b14296dae5e51682294cf406a717)
(br 123
(k 7 13 0x3990e57aef1710250a648ba4697a9d33153526ca9aa2a2ddeb632be2c293a99532c62e284b15465e5353d153c6ae76529515668a9c5d2f33d5e4bd1713345f1e45adccf5cd3c429ca22e3ea84a7639464b9630a247cd62850a3b16e97a4667dcd9a296aeb1c852e2aea6acd28d4a545414b523283174bccf578a888b531428d142a8cbc72ac573450c643943918871ee5e5f8a753ccd21cb95b8852bd9f27)
(k 8 16 0xe643a0551284b128621ca5a83772be7b0910a2948749942204a15447292e54ac5ea0baca867dc54954ec36514e585272510a49942a566853cf51712662a835357857a9c97d5d734f12f50aa258862d3cbf52d3d296a0a1e121434b23ea4cbd3d528cf4f43990f7f081546ef7166858aa250b35724f55f451622c59e264a116250a9e46304b12865f2714e4942df4155ee3654d5450a153d9d9a28acf11a304a13d949a0a9cc5a587b506423048c9837708153a35651835319a52d067a29d192baa0d2453d3ca0cf65e232a29b272a2c55d9a793047aa4e52aa45c90e9758cec15f2345d53a78b1a28b14f6762c240cf44f51fb1b3497857c04812c67b454ed9f0f)))
(k 7 12 0x12620c895056e2959e334b929646c70b76b891b34a563aa458d275f941a1858bd48709da4aa740962b97296349c4fd4f3b1354fd9a849cc4254e8726a22d4129e7ed75488514f3590b9c91a764edae29cc72a5ce6647b27e4598ea767c3c50452d74a093285172a093253c558e14e95ae4a57292b2565c94a6b8c35d0aa5c94a7aa15271ea95c551613245a66f529552f7)))))
(br 149
(br 85
(br 107
(k 7 13 0x2a27a8ea5465ea9d9450aa34513a3a92f1eca352a6b0d132538a5516ba99965516831914f1512f4993d4bd4ba9a862829354d2f52e32ef2aec986395f9349a86282f755d3f3990927f4149546204a927e67072864bd072c6a5d0d8e5bd6357a6717)
(k 8 13 0x5951558c2ce2e53a82f522ea099a5295f450ad2a5ea2654aa2c244f63e8a94786cec3d5424495a5c91f2125ccbc5ccfd660af531ec9fd0457a772f4192f53adc18c7348cfa5c88122c7aa2445ae4a48de8f93e979f4ee282af47ca096f2f4189f4bd4ebb2c6294b90faafa28850fb452823da9612bf1025489f5d97e12f50a4a50d1f2854b092ae4bea2f509f47c8fabeba5067247d43a8aae1ee9328e7f3b63c1c508af47cb2a5f73419651432f505264f45dd2ea652cbf31c5067aafa191f1627d2aea596297a85437a841aa6286c71eebb9795d908abd0e7b09466762e683142a0a4ca5d4ca5d0c52d41a9a46a1c5c2c4fa8fc668aef))
(br 93
(br 119
(k 7 14 0x1cc8322e84d4c90a5e3d53b43c669eb17a99411c4812328393a40ac5214993b41d174250642455ce75303da7c8ad8a933320c2250941cf6388f74850a93c59f41cd3324e1e24d2f8b8933354b484494a55953b4187d25d272f84a842133b2bd2627aa5c26a71f15e4bce6a2a9e4be76c50f539860d155e52e9e28e934bca98f797a8e8bda5412de99d7d4b848f54ee0f43)
(br 123
(k 8 14 0x29ca0a9f6510a40885ae8a18ed73b8850c5ca8a2ca7a4d143d96f3501fe7c97aa75d24242a5ca1d1e9e10a72a9ea09f43b9068b0f660a9e7627c59e86ae943a794f85089918a78a89f87a336b29e53a8351a2abc42ac610b1751c5999b2fa78378faa09c48c9ecc2ae2aea14a3a28214fb5d53d41286a79da940e242dc54929245dac5090a51d74a7a2842a2ca79d945594a5145595154b942529c42a8de44a14a3a7ae48a8871bc8aaaeaf0ee59a7e2e544a15389fa085387f9f1669751e9ef52a65f65e5c43d15d4f551c2cbd4a7a8a32a3732d6a8d744fa5c498ea42a06ca28450aa2544c122e144e857acd0b7128260d742b9069ea068b09)
(k 7 12 0x8114e2162e8fa2c50d8d5115743c87c8e9e4bd0f48c87a47855468a29d0f9dabc5fa429784fac53d4be8a43d176690f9da6c215230f71f43e9e15e712150f4668a9dae44f4b14f86b3890a4b8a59fd4f27e468fbd427a9f2a5ea495419d89289352c24f516e4992f4fced8f07)))
(k 8 15 0xcd13f3b14e5c94a84a8a3d4a2c256e5157ef72ee4397b08d772bd4f07d4694a4c9467b15d204fa4ca1e5e1265050f459188d26421ac2930a52aa1e2e29f355148504c963418c92f51458d5e2e2062af51425b45088146953654f5ea0fe979cc81429955ee8b0922a5163e12e817a89750890cbd0ab95b88a8857316f3f22eaf1464287da2c24426464fa2ea55f8f72fd214bc7b97e9ea5ea8d153b0874bcb18c94f48e2a27aa5b1c3590a4fa5e2ef512fa2a767aa6c4984ca4ce5428a14855e53d3b435190857b95f174bae5ce132b74ed2f4549d933a995f39caea1299d4e965f9259e92597a4c4f6764265ea71355b89773c7cab94312e992b47bca8eeb09094f9416bc771327b26e4ba1c9bad6aea829f97bdc97897d8c97dbd5e4f4b1cbd8e29e5ba868b31e962dd4352cbf99c5daeb3)))
(br 145
(br 85
(k 7 11 0xb3acc31ece23c5cd9d6631d4f191164ca8222c99505664654f3d1572eeee334a52e6c62ed0e2dca2b1d3557a771f1ca80a1229e2b371418690d26693cd53e9089f2c5415484f953357b85f946a549442942cd0a79a9535054b270f64f8a3a0ced8f0715e1534b7a89f2c5419d8f72bc9f98e2c55f19a2857d0c598b13e8af47c64439630d0609f6822fd3253c1e4eef)
(br 93
(k 8 16 0x6713a5493f5708d5493e7b28c3f97351d7f431731ad5bab8a93d946a18f52e4ef3721221490a7a8d2855e7a89f5cacc4697e3f8a2afc7f2086722e90d5c92a2f432dd5e1fc57d3cbf15240d0d062aea1974b762a6c334da3d4b93350662c7c3f8cd3d96e518c18ba4228e6aa718a928a9214c54962e908ab94f5909fabd3c4f9533b9a8b0a83252941f53e428b1d9ccd52a4b1714b210a924c7113a8fabcd59e214468fa27e2e4854ea0a949ca7a5f87b29d4151c944e93ba8cd58f07161a3a7659a2e2e49b9a89b13dadc1d8e2ccc72b71720eab9c4852dca367c3cc3a3260a8a10ebb95f1f33e35902a3d0e2e0f4a1dc4c1287458492142472a427d28717a0919232b30815990647d0c57eee23d5e9dc7cc3cdd1613f5d23ea1c5c304d6ae903354854ef7)
(br 81
(k 8 16 0x25a4ebf27d1f13322a42cfd2714e9bded5e24f0d26e8fded9a24eb343a2c5c8b34355e1ec8b43a4f5b0a743a4e7a90d6690d5cd2c26af527ea7abcb9598cd2e63e49e8623c77172b39b93514546566869533f53cec808a713265395254d61a22d25264a78c92524ed0927579068b29c59a1a54a662a9b11e2c5662cca95384c9ed15152a74d8c52b4a5a76b32fcb6a2a9b11f9da9d9f0f26a908a0cec9b4d5216792529d411419294e494a7bd9ec4c8f6a094e9b1352953292935538a5a0ced8f072da8aa8253863a944257f6b3d9095b47b454a720249e328adec6796e5fdad1611fb9a8641b1ccf2de76f7)
(k 8 14 0x13b2855260c9c284fa43881395ea4d8cf394c193a2c9d8879389da65365cb1ca1ace9b847ded16202792333d116bdc853659ca898280d653dad9594853d9dabc9988b26e4e294cd11696aa4c1a595b1612869eacb34a7936b91166395f3b1b29da5a57943278693b26c29e4e49f4e7b0a74cc53cfd274591f3f93d57dac9fa6663adc6690e58a3e32ef1265384994f5b43ace21d2726cb9a59622bcb99e8b110e4ed277f29e3f9624994e4ef4e7b1365cadc499628f7795b2c2b3ab7012771f2b2a2c944eefe5bcf59f0f212596da464ca46537ab94e406828a93d47ca0d0d371452fcb78ca128adacf64fd192cf3d4dc67d0c454a650ee28c9094568b7b1157aa8a848a2a3480d95535055e466ee0fea93964f6b4596712758ecf192f2b1c7ca2cf4a0ab24568a848e593d0e96f7))))
(br 93
(br 153
(k 8 16 0x1273d47aeb45157e66d0466d4c14c6357ac43059a5264226d7e5892121e3d60ea4a6c83d3c298675ac813dc9e8e43ebe334bf2c6a69f12741d9a9090f41d62335212c53f3b2826691741d6241e42932124d9354954566adc24ca1a7a4e53e761acbf13a4f9423713a4f1fc5fc9ce649545668d94b43ba84cd22f45143270de498b14fced4a4ec399dc85157a78e69da4c83a85721263a90b6522e1c4854992d4fa954509d9dc95372f2ce599422864aa1a321732f2c49a9032124229e6a9f1eaa98381cd62f5121be871216ce50ae442b362e1354fa2ecd12559ae61e0fa62afc33902b317e599034324284a2b3793b9c399494d8d92153b9391945ca7a4b099788ac9ca1c5dce13b1513ea54945f94197962ef16266c5ca0aa3490af39d2d5897e51cd450d4a9ac860e4d44d60e9b4dca8afc86a4a9bace1ecf)
(k 8 14 0xa129d4b4844f506873d4a78f553d3d29e128cae453b3456d37ae93750e832721a8c95d494a7b78b354e9621321334b19392d274c126e5470a4dd3620cc5a7a7a53d37a5a4f0914ba794ea0c665eef242282a794eaf29eb90ea2bccb654d40fb2fa7a8250d4ea58688125f7129f5d03aa0cafb2c34295dea925e4bd4b2131e1208f45cdc9ba9e2af7065b28a327ca9528b3aaf2514b41678b0d74a0d8d57738f733423cf65b9562c4f749ee6832ca9ea9ea094f432823eaae93778ef2a69249477a9e6a12654a941d6ca52c249799a7d13a55ec7252824093e50d56a763c1c31449bbc3bf16af93d5798b5384849966af1635128ad78a92cccac1c2456ea659a2eba54ca32cc5899aef2e6519de54bdc59b1e9e2cc7ba8d4f0f))
(k 8 13 0x13b2fca32c5094851518a3f92e3147f25e4aa18a11fc97868a71fc978c8c550d37276579430d14e58c664eef1426c9535052f235526095b22c9b578578af35d6cc1aa66ba4f4b11a58a2c589269b7789bab68b1834b73c5c56d4ba9abe52cb19d897946af24ab9738a5b9cbf8cd5b9468d24a9da962dc934dcbdae2a258cbd6110258c345894e2bcf6458d72dd36a5c94b39512c6b2546973767c3c8492f49a2e5b854abca523286b345ba1a9093784dacf621257a4ee71ce12f3655ea63d8e749b3c5cadc7390d4250f6796f7b137679275bdad16173593d545286b3ddc8ca1286c9c67b5c84a1e86d3e9658501093b3cb755ece2a4976bc6486a2e90d246bcdd56f7)))))))))),
    (br 160
(br 134
(br 119
(k 6 10 0xb2a069fb3452a069faa466a26c715db1a96818ab9f8b1926af31d4e67d1c29563668cd30c4fd62afa286da9ccf1ca52ac6773309da8a9bd755e4eca544d52c5)
(br 131
(k 7 12 0xa15dd6c5dd1cb6ccc1dcc73a93aa51474cd3ac6d54a3a661848126457a34518af2ace2a567d946d8a967b145959e6282dd764db3cc757d3c55cacd8d9e6282c6aeb1abacf316ca146cf99cec4869e2cb6f6285dd8c21d7145d776f5768e40e66c3)
(br 129
(k 7 10 0x9b30d5b1870114e52987470a72ce2a808a3a38cd28e96a8b4f97abc549866694f11252cf34cb34c38aa66bf09f9dab22bcc3a794f809375d857d1453b0c51b368ec70b3a794f2cc4cafd9a3345994f4f4ed4acf)
(br 115
(k 8 12 0x5fca9abc4195f4f2da84ab2a7cbc578891d535b293b146af30eaa296c32bd3b29e9daa54b012762969d29ebb6196f574a94055b57b145bd5b52aaa59eca2ecafa79650bb9287d1c6caada94afa296713657ac5211365794aa39d91b4ecbb1324790653d6c46d3f519e65dd959acf29e4f99e4dd4f29c4c912bf6695917eadd14ad94e59cec1576a2eee74f578bf4bcb9cfcca96f43a2e4ca774f61c543954a5c4cfb2aaa2e24c9e667abc2ed9ea5a285dd8cc7a78bb0eab10ea4ca9c2fca751976cf6694f33484a9f7119aa58cdb8a658747)
(k 7 13 0xbb14e5fccca1a02196a1d6cab9976f678cda384558ccd998609233b515598aabca194fabb1cb9a86a3a5e2ba5dabd3b142cd9b8c551ccfa7c6c5f88ad8c9ba5f575797b58ca3d5d8f130b733d765189fa26cf9d88d95babd3ca78494968b2f0a94b57f3f27e454bb2a69ecf5789dadcbf25e67abd9af3)))))
(br 99
(br 131
(k 8 14 0xbb2ce9baac54976908bba88add96738714656d366d9175dd8cb0b02b285db03673bcbf6cd2c5557e4795f57242a88bbb198136561a5aae5ad5b46d5f4f1011f480a64a74d8a32ad5e23c7d264a72854b2715a508a15352d1ee2aedea8dd54a2db5b1b35172957146751b2e5aa851d9c51cac95ab6b3d76cb091ee4f8f714f3d578aea7aad971a8b6cb3bdca1961b3a8d9e44dde28cdba7cec6d88f518992ad4d9796f27c23eb74f1572f5d8a793ea329b2f6c8852aab2a6b815b446ee2aea429aa94aed667ac3)
(br 119
(k 7 13 0x4bc2acf65ba5f1928a56c93a7a771b14225f5b5995653d474fd271312645ad6a191e2dc8f9face2ae8e16647a4e3250c55cdd2f8dbdc4988f214a94d96b4bd43558ab8c92712154a6cab8d849956a581b3c4bc8f8c8af156a526e36a7)
(br 129
(k 7 12 0x5e56729e3d8bfaba3651accaa93550ab629eadd544cd9d7e2aa49d434f14b675392759c0459ab6b39672ccbb364cfa7c946c9761a897aecd93eace13f5746d2f28d421474f4bc80abcee165671b27d5f81a8fab3942cd14649abc484fab3942a5538a7d5ca34bd673725e9ba9e2c72f4dd4f80853d45a8cbd7659ca15568f2b)
(br 109
(k 7 11 0x21301454425762bc52aab09809734dd438abac3ba564ed0920e862bd4ef713b27696d6ca3d3ca7e4d1e29f01ab8af15ecf2fd4fa1c5cab93b2af014493d15e9dc553a23c4b57ea7d5c5fa9f434bd7627696a3c57a5b2f50d9f13176a18cf2ee9e4184fd5f372429fd3d4e176854b57f1b)
(br 117
(k 7 13 0xa9478855f95f132ce50aab2b1322fd569d955a6cdc5494d5fd0c89a2e11944cbfc09a56d5648da2ea54ecf41ce125c466aa54a10954d34752328da1454a96ca9a8b9c6eab011134ad432b9192a30945cc3ba9173692f1fd4f23d06bb11e2cf475796f4bc8ba76c0a8aaf9b8992ae77214aca8aaf52d7e5c450947b88d1c19d450a649bc5d3ba78c0a8451f0251eb2af4ee8715)
(k 8 15 0x4ecdd4312f53cae4852fba84ec257e424ee284a941aec4bc24e2a80a3e9e23e8695b0c2768fa7866cf5255f8a12fc772369da3e6e2132f2bc8f236832fe86a32128b89dc65174859e2949bc25175d92730e021874f4ec49d649bd162ab32ce9b97e4f91e4ae7e4fd0e59490d5427e5ab2cd4fa2d68b4acaa942ab579752bcb89529aa654a4ad6115d484a9baa94b3adeb08ea4ad4b651424e9614aceb55848af56c5794b2b0995288aaccab57cdc369022cda25e555b89379ac4e8a1573f26e95c24a511546d4655abe762bca9142bb142ab15d4d54a256935493d50acd9af7))))))
(br 162
(br 137
(k 7 13 0x8a8c358976629748ae549f9df6515b8b9666d9de5905ba7dee54cdb679de811b24fd7e978db679de55d474fdef7117e9585bc55479f9d628ebf33db6364cf28ec577aa4b2aa24e5624547dc59513dc4ea5a8a9647ba2a6bbc8f7508f33dd66d116e589b236d762a49bacc2cd5e5db6cef6789fd8459cddef35)
(br 146
(k 7 12 0x55454de57111575867a2adb1a2bf28d5e39cbf3bd8666e548a8a32c8910e2b1728bf51c77d46e23ac539b26290358abd525d06daeca78ba3617f7115ea98a8f317edbad868afcb7a893b152cd2bd9e8d08dd4547b88adb6ceb19ea3bbd52a5)
(br 149
(k 6 11 0x60cf32ad5d3446ce2c5f93f739e6b30eb5f9eec50f32ddee2ecafada8f171ce2fdb25da8f031b6166aadc4b2d75ef09)
(br 167
(k 7 13 0x45c40c0cdb05d99ebfbc91e5998ae511e45d534fef2454d95993f62aa46db44819b61670336d5236ca3729a240ceb8aa122f2b0c0c6d99b179acdc6c8f340ce767a8e54d030b7bcdc4d18abd4166a94d52d6c8a926a96acd556798aef)
(k 8 15 0x1272a65899b571ce81cfc5493f52dca688d1b68dbb0afc394a93467e33eda27ea916f5db09473176127ea9de4bcb16fe36ee6cb0e536cd17b98b16f791626cacc5bb162f5b07d6c87d678d1ce9512dd1b2aef22c4a8a9ccf4786cd744694ae51b258aa566ef1ee1b668a3d735f996ada7284d5472a2e9f867a0677d94b291f99ce851a7455aa2a3ac4668fad92b2cfc586d09d5789152b944fd7e6d946352daa9562a91eeac962d1bc8d926c365ca54a946cabc54b3566574aeb6d3f45d8a5ecef3162c4faaa96650c0c5655e5299b179c9171ef3f15e40c0c67db69793f7bd74caacad12aa3aef2a98a9611761b6afd195bc4de41eeaf3aef31510e55a2a6c8c19e655de4a12cd77031766c99f179a9174fceb3de1337)))))
(br 176
(br 104
(k 6 10 0xeb2ecf55b45093a1eb65554234a15d93b250ce648da5a51c8995ecf928bb13b2d5766a9113daa89113b599291b4b55d9aaa42ad9e8b893d95552caaa9f4b2bd4ceb1b595b60e26f655560739)
(br 154
(k 7 13 0x5baaebaaf156bb0bf80a7b2715b33d5f4f13a14a9d6d9dec327a7bbac678f7b1af6ba867c9c7baec295eea9968f79c90159455bde7f132eabcaca0fb8b5e4acd54b3808bf3beb617e59ab7013be66146f52bccd53cef67c0c5794660b2ac58c130eb2898ef0a767a7c67aa4db93867c9c67d5e9f0727a8393d1decd30ec64cdd71b)
(br 174
(k 7 12 0x206811b26087d589142fde639cf759907779672cca1819d4d08a1aac816c8a33660241e7b9526e478f740d349e83a2373d548b127a58915eaa509d9b2a9528a91b6619d71911b28cbb6d9377b9d70920e296373dcab14335093a8d91b3ad16695a06753150227a6ca95537510942883a06f5335093a8f72e71b186939eb07404c8c272b55)
(br 84
(k 8 13 0xf759c73dec5e4b389cfd2b236ef2f259c0c38a664acfa4fd2b8491b4cc44cfb014e42053a1c60309aaa145567a2e775536323bd3f8da0e4653741cef162afa78ab46d07312a3bde1226f174fd2b3bdd64f5751de9f909bae556525b4d9db14589476d8af2eca3898cf147132b69eabe76759474f48995781b3d9b251010c24ec24c6db477b32de8999c50a3bdb33dca9675ec9ba273f4ac8dbbeca0d2f74cc9db6477d9444d1644ece66c04a988b4ee2e95c24ccaca6c913bccf4b99de3bf5a44d4fcccb6ea45c9dc1ceb13b8da7e96bbe4aa5)
(br 64
(k 8 14 0x257094f49e8eb651ce3ad5440d6655903458a13f8917593f40d4666bd4939073bd8675b147a99a226cf3152256f6230d1316558942f5335b3250cf819de244d9304ca4052d4250a13fb2a7bbd6c481b3a40f132d7a9010cf81a56779d44b562808ef6cbd6ea113335b2ef41c8999acf929273ad8bad1b6146eb186759cede2eaaa98b172a69facc62b6cef938a33ac959b69d4299d4b4b310942b6d2b5d89f9175369e77b0c608cf51bd4eb8193d4950966e64968f7a687bcb67a39cf720e7ba14f51ce83c0d2b1ef3f25aefb29092a677a061b280dbd6551e7ef512b8499a75ba9011b709aa95b51c5d99acf9293b3ad8b71)
(k 8 12 0x19d5b53d1999ee54c5206305df650cf2ecc5274c233cc53889d335395898325109b7a07550912865a25a912867a55d7b4ac8dcfcbdbbcbc89d4dece59c0eca061365225095af519a96959334b380a1275ba88ca44d9075595224294309628855bccd26667ce43f9570119ebda7e959df6522e7797341e66336373d0a17a93f3becb2d19e4fcb33be4e1d7173bc8dcfd2bb79172cd2b5d93f3bd9b75cc8db3cc9eaea62aab17236167651d49a1673f36cceb5bdc6dc1c83a9eca91aa9a7e5562e81b3ee26d))))))
(br 169
(br 103
(k 7 12 0x1629122c81b648a9157394b4ce0e81a8c739b681aec83858c1d5645e6eaf29ab68b128ee626b07406ce2429ac1c83c06aa41d154066e15ebb39d0736cefa1c9c3dd46156f736d5e50cb736d7713206839de6d8a32edea8990336d5f4f27e9a893214af599ce46d136d8b336d1b778ef81b34adaaa3369e56c51d9cc5555ee59d5d53462db4ad957558391b44db709)
(br 166
(k 7 14 0x19b71574839de8127b212061de83966e2ae901365334f5521873d9093d1ef21103358f7b9a36779b2a93235dcaa9426ad681a6e478f72ecd91766ca06591ee8f20eabb893356eba3bc3bcdb59bdd024e5a2f511b41e7ab6b949e8ef16f079987ab1eaf2137339dee6c97134603551d693a26364e75ce9e1df133ac5dd3d2752adac5)
(br 184
(k 7 15 0x28f2b13e57b2ca39798ad3d032feb787a99abf2bd7f2c67aa136fb388146cf5335092565b9d495a668eab9474548aa8e2dd7763a7b9cb9a4aaa8db899153669f3f2ce2ae5689913578eb2cef53352d5f8bf4ac8ba2af515e2dd7f13266adc242fcaab9b36fe4ac5fbd4cd286aac26de2daaac4e7ef707bbd509b7909bf91ba7c1c75a069eaa2999552849ca7ef55cd2d7b857c4ccd53db253d8aef)
(br 85
(k 7 17 0xaf4fe6eb727ebf15e4fe6e1ca9aabcd955c9abd4395ea1f52c546272d5f9570f6aba36af17e9f2024d6269ba3d7623d3f2fc5fa7eb34ad6ef722649d5e56c59cdd2b7bb6c3d4fe314b1578b77b9276dc1c4dd7e4dd5e30e0f03126838af2a6268d8a12dd9f2062e30461a4ae5a2eaf2a5622aa57c4c50acf276c893abd8aef)
(br 139
(k 7 12 0x50d1b2ec9fa365db2c57acc13a8dabd970710761840a6e9f13a8dabd970314f659762668ab2d3e2eca7cf53329f155b84e68e99b2cb72668aa3c58a7a99858cde2a9d46d5eeb2565792623cab91e8dafd7616e4d23c8146d66f72365f8732369326d6e6194b46d66ef)
(k 8 15 0x54c550146d0927e4796e455475f8e757bac345970720e578cb41d1b5fc0c4248b3455ef716e2ccfa619a2ef15e3956e15e5fa9e8b4ac52a4251a3684b945da028aa12b373a0e17695a2c529265d9ce5bacc8da0ee50a1274935796ed17b8c30a55f976e72be06166f7364c57784fd7e49d6eeb17f031b253d636362a4560281a3684b9c28ca98098a6cc1c609462569f5d96658c934248b22ad1578af4fd6ef70b77b98aef43e545797e2dc59afdee15ee52128cacd2b7387b98b131ef1946dde2fe0620e2ccdb2a62a84a36e716e23c9d46d7eeb1d63457e5b8bf212b7598b3236af6dbdc24e32364c5898eb8dbbc46d7e57c0f2a99))))))
(br 141
(br 132
(k 5 6 0x196e52aa65aa4ad937aaa86e70bfa1867c1eaa5d5555369edb18aeb)
(br 167
(k 7 11 0x2bcbf0b14855ecb0af59a022be4acf15e5fae227ab73349eabe2e19acf2bcbf9fbcc1a2af4ed96484d161c1c19e53ced4a23c51976a72fd86214b3276a7668b8a4254a9442d54a3c955edb0c55567a9797e27b175bbac5f96e578a1cf54e174915888b0faaaa86cd14b3b678af2958aef)
(br 117
(k 7 11 0x39521b9aac4595268a2eaf1163e99ab716e57a6c554b1315560c59ed7462a144cd265898aa95793327ab13156eef0a6aa66e2a4cd2967a9291527a92aa55e4dd011b73d494ef42a5abf27e5793f5b97ecb0f75797e2bddf43)
(k 8 12 0x19edb45d1e19edb53cdc8b8cf2de6eb3116555523dd66bf1559b842d546c95eb39e95192bbc81996bf85fb6e0ec3196778cd55ee65ad472c6b5d346594225eaf32d662a4912958b5d9e93d4059d19b7319673dfcbdad74d19a6dd5e6e36cb332c79a066d9ef3709babe7aef41c66c06aa5ec33caf2fdb6142db598bf729a35d16655bbe87270aedcd43b78e7bf8a321c59b3483a6c395219b8aeaa4e52ce86a5678a714e2cd6ecd155678c15b8cf4cd669b19a7289b2ccab54a95de5567e062cf6aaef0a7315deb31276db2c2b5b6909a269d7349553372e290892cf49b41d52689b28cd0d5f3b))))
(br 155
(br 195
(k 7 11 0x22eaf1469f53c93a9f0314e898cb50e2e29e0edb27e53bcc55a9a5649e88f8ad754d8b86291721394284fe4555e9fc5ca3a668aaa56eeb0bb898bb156af28e0e44de6cf09dcaa76a6935558a927cb3b44e54d57634455cd59e2bd01277070f54794f156d901454cd42457c4d66f71662bc93479020b75898aeb8ba0e2ce06ef)
(br 30
(br 64
(k 6 13 0xbaa0ebb103519b2f51b2395e67b9de4d60e818a980a2b271b6678b37bc4c1fd762ecab7b913405174556e77bac81935565755b54d8b8cf898b780b347a9cb09)
(br 85
(k 6 11 0x28c51a06cb1435789fa4eaf89a0649e0edb3cc84a9a8b89fc5ca95bbac4d62633cdb83a1236cb38abdc83a06ef)
(br 71
(k 6 11 0x394eb3cc7599a395eaf712667962ef1d62c4a73155e5dc5c45db67b91736c57b45d71527e688cd8a86dabcbb8bc0436d7651c1c36a42314a554865d45599ac4c316429f9cb09)
(br 57
(k 7 13 0xdb10e52c9c50bd46dc4d090ea1d6ea8a98a4f43add515cc9b4819b622a83b6e4e4567675a135d1663dcdb3ae2a4f54a2eca362c84146db33cbc942bb226b32785094ab32b46a1b6bb348ef5b9d73514a838bb8ba0684b94759437aa6a929cad1)
(br 50
(k 7 16 0x15e91214a52a452ab4688a75496e608b73073a7d0cf4d8f336cf740d4e659a22955a13e89214a52a4ad358b7304d1404fa27ca7214a9264a52b4b3670591f64e3dcb775a277926a729de29da234468a44a55d89b344cb29d5227cef608eb56d0c5d4a540d15938a59d99a3de2684accb29654f6b2b6a12575211329daa54ac5)
(k 8 16 0x33d4d55c5bc1d03405152028a90357d3c4fcd61af3a40d17456cea187baecb750bd4679ef130b336a4254b350914aaca9e33e261966b1827d0faa72baa17a99a848d13cc7794a4fc5c689ca9933fa2110a71ca60a6caf20680a964e2cf034cc81d5cf77aa2622eaf3dcb73bdd63ae13b510e5792252aae36eb2a68cb2ecdb2be9e2b4a5176a1245ea2ecf789880a1c7f15e7b66a12202af2eccb2ddd64919632ede9093e29e8632c99304fa14a891dca72b4b236cbb32d4232cbb1ea8a9cab1146c12b4d61cb6d0db9399a89a124f3456629cb332ca32658a2d))))))
(br 15
(br 78
(k 6 12 0x1970336c658c15d9b681c9c799b67bc4c21c81bcc995357e8b9ee24c9fb2d575b8995348ac5d5eeb175294c5909b356d034650154851c65ca56d0368cec75bb2808e5316da3969b09)
(br 64
(k 6 11 0x83aeca31466096e56bd46091521c8aa029b549b21629b24577271ef1317667907659ef090a36d9663dd765bb343dd766588f3156eeb)
(br 71
(k 7 14 0x314933dcf30db7bd9d354fc6d8d19d8ebab91714edb3455e3cd96484a914f351849fc04c11eed11fe2499933518e729a9dabcb7758bb40515425ee465e615edb3cceb8b8db28e0f5d107aeaf62a49f909139aa7e3d507425ca2ecb7abe2e6b14636d76336662edef470af6d917759e6ad19e8ba0eef)
(br 57
(k 8 16 0x4ed030ad46509ca8f333eca4694b5d1766296652b94679e73515ad12027b98a14cd12a8eb425130bb7a9d689e7cd63347b9b6af3d46dd5c8ac0caa966d1c490740cb38b2294d63ea86f53accd2b709ae8cd33cf33ddb2334eb77e646d99e538cf1dd133bc81a9c5911233d365395a6bb38cf1ef9d1e675a2681d9cfa44c5bbaef228cae9b2bba190940c5dbdcdb3bd665b490a9475c258a651666299e6d9de5ac7b9e6bb36e4e1de9b146679de7b9b6af242a59d8db1f56750dea36cf78988baec77addd633cf73ae13b51d6798d15195e3cd4e6792f0d671174a3152c15d85d95a3bece471644d97e569acc56d84f5b5033dcdb3bd662d)
(br 50
(k 7 15 0xeb30466ab475aa465a2675abc5399e104913073a7d0cf4d9a256903538713459614abf32c5794a84a9cad2c8d93dccf404578f733d7654d8c7ba2e67c552f22e67ab4d616eeb26c7999e7baec81b2cfb670a559c7d938f3535177593589de4116db32d5e75946394db34577431752951540e4e4559a4551740e76267753de123de26b31654f6b244eda84884d75211169daa54ac5)
(k 8 16 0xa8c0d5716e4ff163df3a40d171ef15b38f755e86f51ee77a0e80a068ac9c1a8fa3595949ece59b34a693381a022662a8bbac45a2e68c4c6590141d9e7b8c575c24609754553d9084ff16bbbd466c9ceb426ba206af2ecb727ca72cccb9a8f53ad09729133d5a21de75c5c2ceba729a2991465696e53bcc358fe45b3fa2110ea4294a83a028aa0622cbb206afa78cb2edea2ecb3668af3de2633ccb3de1220258abccb14abb2ddd6492ae22b6750dea2d68b206cb116db286bb938873cc9953517758f755e263dc8bbae13b50bb93951848ef29aeb0a375e046d92759946e757889a6d2b22cbb6c8992c4ad1d62b6aa6b11a449325295b671767d15e5295b437a9133cc45b6cebab844c9ceb658aaacef50a3579deeb49c28cd659b36062d))))))
(br 225
(br 78
(k 6 9 0xf740d5e2a54b3b065c5d5e7b915163175bbac5b5ca4d60e81a028ac9c5b95e678cf2bdef131d67ba9a316db09)
(br 64
(k 6 11 0x79aec4fd46f51ca6295d4d60e80a2a81c9c2de2ecd19e33cb37bc4c739ef09176659014cd153156eeb)
(br 71
(k 6 13 0x1153dc6da2e9f8cb9a8eb6897536d174fd3520ed11fe2454af6729134250790a7e44d079a9ac39515405097387ab6c8abae2e45de683d745da662edef471336d8b7759e6ad1ee5899e8ba0eef)
(br 50
(k 7 16 0xef3cd3b534cf202678db53891122bb2dcc1ce9f433c67904894da26778f336cf75387f1c4d1658ef32c93a12a72c88aa6c81a9ccb19ead35891122bb2a4b714ec13449a8a9bac04fb6729aa789b32dd64d6277919e33d3636e0e2bd963454e77d0c4564e4559a848f789acc5953dacada276a95295d5b612c5)
(br 57
(k 8 14 0x4ed032768b9e63bc8d67d745d98a59b9467cd4d115e67879a8479a6cd15d8eb5b8cf0e7c48d66cbdcdb3bd6633cf73cd4e491de5399e19d434bca333c2a8d6f73cceb5d85898a9f0d6aeaeca36d8e736cef598b45b8b3b9caa41c9fb3c73a0e5be7cd6544f71328ba9adb3acf31ceabb3f12424cf3ccf76c9172cd0328ccf0b12edea66b6cf33aeba2cddf991b2679de40ca336c5da6c54a967622aa11f48aa076750dea305331f48ca06d129e4e3de2639cf78487baeca7a5e77addd7b5)
(br 80
(k 4 7 0x1151de7ad3ca7b348ac9c7bc4c659ef09)
(br 70
(k 6 14 0x101344cb22484ab4a71d689a12591965395a3522e84a262dcdb33ccbc585d983354873a7d1b633d3633e26539de44d97671d62a627790bb7a9d689a126b1e67b9d677d0c5792665a06b3)
(k 8 16 0xbb1fca329c7d1c4315463153e53a243157644d093456653a44608e2488daa919e5b94e59a644f6ba9a9ca26552a522a538e25495a1f54a29c7d33453a95222cd324914aa79437aa262ddd684ed4848b32edb21b651bdceb3bd5e3ccdbab8af28ca72edea146af2ce062bc7f27d962d1d630509938eb206a39faae7b8b33dceb3bd13197035790727caf33cb3206cb3f91c296ba295ca68a6a2ecb593fc5b3a4bd15b3a86f5334979deeb24e75aaf4f2b24beceabc4c75c27322cea1bd4609ef271e6a6a2eeb2af131ef09da872c245db64759b67b9deaf0995794e608e55894a56bd457b2c799b75714e6596703168cf2063fe5c59cbc75c5475ab49233))))))))
(br 85
(k 7 13 0x344ad44c67a6c7ba9ccb3bc81a7e9985dc5ccd1df3b44ecebc9ac9994e8099e177511d7471ea52a6af726b01ce8f31de53c0d1719f1319e53c06ce4d4aba9b271ee5796e77baef27d226838cf276db7b86da4272bdcc487eaf176b7758933d4cb798cf12657a0ef777a3c799de3bdd74315e898932bdd62a5519d90144ceb2433bacada276a94854a5756d84b147ba06b3)
(br 78
(k 7 17 0x21c9953503405155fa2e455ee4ad3f4051545d6eeb132a69475654d8b865c0ca6bacdb3169e485039dabcc08c2429525da2b1311514f664fc409b2e58c8dbce98226b013660727242728612c5214f5254055240e6aa50eaeca02316daa6c24608af44cd245503c08eb18313ac9793452240d2f52a128d)
(br 64
(k 7 13 0x16716e7d1465da3d4322ab31d63aeb2c50c55d96d59996711326295a590a35b95a3a8b72a98a891465db4439916819ee214ad519d62c8cb388b731512395a2472667ba2a22ca36789ab04a953875214e55d8a92eceb628a456d2f6794e3acb233ce2449a28d)
(br 71
(k 7 13 0x2cca341c2ee2e89a0edb1666d95d1ad475dbdc7aa028ba26f33bc6595e55e262447d7591352a12394609f5092976a42497a94923ac73d5c68cec7b8bb759deaf0d260b2c5a291b6658eb4ed571b6af32c579823fc48cd3d501455091d71741eba2ecaf176f7a38b345d07778ef3cceb5691c66946ce9011c4d228caf978cd426b62665d9d717425828d)
(br 57
(k 8 16 0x8b1e69b116db2ec6c97629cdb3bccf57d3cab9b3131821d4b7aa835166ce364c13ea86f5136519765bbad091525895a364a733d32529245d8a5599467b9e64d59e75ed41b521358d13be86264c13e8db1b2f73bd66628b44895a22467ab44494e56d9d792c854a94f549457cbd5b40c93b04fa36cbb29cb72bc9f3bc5db3cd628e864fd2136cef628cc2dca7a78b79f8b33dcc48d656b6d5e45cd12ccdb678b37791c4d9a25690921290a6c892b4d615f35484a9344fa344efa1857bdcef40d668d)
(k 8 18 0x1768b21c7d1c46098a8918a369ca68a6a9118a36aa42ccda3e98a9926a7290354a9428ca727d62548f54c9352a54bb514e3895222d4a1ec8b4c92422491264a53586d29686244a9304fa3348aa44a929499598cb628b4aeaae83a0281a2a40c81c9e9e22b556748ad9d437a89340d0145517758af2ec8b8995d536121a29124c60a2c264cf5794a851121750a264cf52f44221764d95e40d4b27286f518a81a028aa2eeb2af134276a15e549827d0da2ed166b0ef579d74310393a268499ab30da22d52c516852a1c15a2c22d5252a14923304db3c9f5d860cfd4616f3f3bc9f459154bc9318c5294e7526468d34cf5791c4d8e23cd4e13e672448b1ca90abcc124aa93e8af14a5193ebb2dc3eaa4a72c8bb3348a9ee7796eeb44d093592742457bae861137b9deaf24ccb40d668d))))))))))
(br 85
(k 8 12 0x5fc9d3f2bc9fa4f1325e93bcca392651d274fd7ea1bac33d666592f0a72cece65c06aa33e4a95c0c6599e2bc9db3e6659c346cecf27adb938c324e9db3e070713f49ca7a38af628a1aab274edb224ed92a59eef0cb4ad5e3345b94f277996719e9a96780d5467c952b81915405035fc80a7b274fd43759354847aa029eacc2fe7aa70b3556129dcadee3ac92a3cf32dc578b175a762ce4f192d703778851ee58abc7bb046daec6893292a8c5dab2c318bb3955819de554a13152f55d436dc9c72a568b9276dc260f6f)
(br 78
(k 8 15 0x16765c1ce7101b3aaa508f64d9552857695c0c4f52b8bb6c484a1a572f3dd3f8c8af2fe064bcf78a9254644f5626dd3d2b8bbac24a95bae2e2fc5fc952b818d11328bd6440d17409a223db74f83b0c4d8509a4c16594e5e434e04911b7598a8a7db481d94bcacea1dd5153163245c62ca1a7aaab3c0e021a3674d42ed9e61c0c33cf7316ce50b6e0f2722a8190336c53d9695bae2e50e4e4f52550d9e7bcecb292b2576511795b16da394db45c6dc047bcaeab09)
(k 7 15 0x2fc29e426db9c3d4afb3af62bd66f31675f8eb334f5a1ab6f715e5fdb67993b3ccb759bbc50d5b7b9a29fc04aeab2a68af8ca4a36eaa15edb2ed4e4ecbb5989ebacaf6593bad857976db17657bcceba7c5c2bdb64066a2cc57aa5e615b6dabe2e2ccbf50d5b7b8f722eaf75c54809ce5555b1b7437b89fadabf5554f1ef4375c2424e84b3cdb5d856b6d4f49d4628d8707))))))))))
(br 154
(br 144
(br 158
(k 8 17 0x59a86ef3cc6d8b73dcd236cee30cc7c588dbbcf33dece27cc36e68636cf359cec599e65cd1e60859a966617eeb26ccd2951627459873991ed156185c94b3b53b9c2aa8f50c6b0dc454489d454b1b9a7e1eea345e6645444a7f17167331d67795b4f166a1b0ec78b19d9ce6e6e633491724c0e251251d751620f4f2e727122608efbb8c1739633b538b74fc83a8d861229d2b5a2af05794a72e0463cedb67984fcedee4ed270d2c322acd2e453a95cea10b89153a46cabd48c3156af22675986579a70246ceb3cd074888f4dd1b2aca1ae2455754acb)
(br 155
(k 7 11 0x307014555b091a8ab62dd0340475c5467d6d175d1762eeb6183ccab2c0d56024055b455174f065dbd9e8a881ceeb71715e679eead857e0c55e036f2aef756eb2ae98914385a8855e06aad11032449b9394a41ca8b9d271ee819cf3b57951455725459aa7)
(k 8 17 0x2fd4f17e2072f5556c6583eb168f197675569e39cc7a1bacac89f9a559b084b5ce75d3d5b50c9d8e793d853a5598eaf151739d61434f0832bede99d555b9384793b612ae769b173aa955a7ab659cb098ea9d3d43738ac9468f16154e9e8ba5e9d31db632c93d3d4375b0c29c3491e55b2ece4ed661d68ba3c73d9ca1a78c3ad93b30e86a504eccd5b545865457223ca6a8450d8432da261d9c688b15390156d8755938578c131caf28cbb6199f6f1973319e337175b2c23358e5c57351a7c1c54586284af9390710758d44cfa7a86ef156638ab31e025556713e63c04aab3ede4ed73ad96f56c31d537ba2ed62a2ad9f48ba78a7e0c91156add34b7ab7591975168863b6d8713)))
(br 156
(br 138
(k 6 11 0xd115e3acc3b7a3c2868a61a7475986ab186c71e66797975ae4488c3c08a75acc3c2866dc551c8cac50b024897221f6b45891604b95ad794c9871330230d85b28c2ac6b23aef343)
(br 131
(k 7 10 0x1a2ab2e5610d15948955ddc344c34ceca6b4d128561bce04b28ab668ab28c6798ebb5c8999a29d2c45d9635161d647b9723dccf69d8e4cd5b2eec1d44f7b0cec63946578af28d621875156d76265ef132aa47b0259d5b14f55688b2aa64fb3cbb3dec22aed129cc3589333dd4327)
(k 8 15 0xbb32d1f4527459ae4c70b347e8b2b09d31cb9acc944797217651bdccfa29831a365ac8d933cf79dd0c43cbf27c93abdee1d6b1aacc78f91f43db23bc8799e77d9d772a250b1ca896250ade4a33c5bbdc2ccb77b96260d9f8b09d7b976831de7594531c51a75eeaf176db688eb1d6931de9d2a6a293a1579113b85b5945296f2f704ee0da260ea248b3ca8b653216e9d2c4db61c4c2c6ef28a5c956eb579455d98e31c4faac639564ecacaaac3132f2b098f437b892dbd1f6789d31c6070abcd15616c8ab0abaaaf2b999c5c2c4fa599422ad253beaa14ec309d544bfab6b1acac62b759c5ae428d222ad6250d142b759a8942c78f8a3364b125e51aee5703)))
(br 168
(br 104
(k 7 13 0xc31767babc638eb3dcc7278a331c7b98f6fc083dd5e63dbc5c5457be04e615eeb2be4195ef736d763de97130b95198e31d453989d172a331ede2e6ba32e962a7875c52f1b657a3e95d15770f13a56926658bb57863a6ebb508af2e6762ec9dabcc32e6b231cc32e465abe9f072764ddd6a2c6ca289d922a2abdee12f5797e7ba442ae3e9bae495a9e9bd15d66044ea4495d15b715)
(k 8 13 0x53cdc46a042b58653b1c1b74f44f222f34f44eea9d27689821e9e89b1d878104ea969918f4f89a762bcb72add640ceb36d867d0b5abc8b53e264de760c78fa65d640c7d1663ea3c8f9663eb1cab087ca9575361d644e98e9b8b7a9699898a7a6533758ab9d8478faa9ac24593e9d20628d1327479b887927532af913a6b1cab61a941669b23ea59d8b14ed1ba28a747d1b24a9585398f598fc0d862569bacc63956c2c7c97a975526e9da8b1b668cd53ca599a7999f2514aa7a4a1676f604e6a599a9930e26d9))
(br 128
(br 176
(br 82
(k 6 11 0x4dcab28cabb1c3ca74d90ad30c5198f6f3c8691549dc09b27318e276de3af026121e30eae43666bb21a1869d3653e3ad8e3cd672713f22cd9a793f8b97336666a9)
(br 172
(k 7 11 0x6d976c357d3b0a7b7a073f10fb797681d8cc08c343d07b79552ce062cd773321e839d6434ca56d7b3ac65cc87d2be55a76c33d94f4ef0608b4eeaa59c0d073ccf753c9c5d8bb1a299a6e762ecc17a8d12bc59a6e4e1673b54d43619d757)
(k 8 15 0x559ac29e7e44a3c54c3447913625b95e5b14e89323cdeb628d1a88d1b28920631e4e9d3a8892ce89a34ad332c8899ee5990c379baa74ab9528619e9b9d8af26e4e899d60bf4e95a46dcc32a8d8630c45876368d94e95a574ad5892744d1ba713a2ad4f49d1326cea2bac13649d32a2489aaa30e1aa1dccd22fcb110e2cd37271373b44c56962c32ae04575b619eb12cec1b6cf719160db69b9d873ac4f7938db1823cac5867599921e93e0459e9eadef4c3899f447a8623cb3cdc7baacfa0d69f9468f3686d2cea1995020421dae623d379faa49b9e49bb046094675588b3a87371468123d1a4dcab23d5af5)))
(br 172
(k 8 15 0x29e3bc5c9daccd109b8b9661b4ad4fb046194ea30da6096244902bb0c32ed0232d574edb655441eab9343d3b8193d23ca747cbf44d3e47c618ea32ef58168a7447d07aea2aa5a06554b727e8ad9cadceedeab2de2c4892662a818e7938a72e640ef575186579364924f81187994e91326ca549cc306526d1a4e92493986aaa87995d852b0d2714f99132539e54640c4d9124eb9db30d0ee2ed1552e2620e774f48f91ea3618abc1ce740e4e0ef1f23d4375b1c5bd039f899344a79394f346ae162bb206a7abc4d90357ced273aebb3714f57516688f704ec72dc3e89d2b58668a1f2a14b033ad3250c81a2d672dd56364abaec5dc4c6cc9d9f53)
(br 188
(k 8 12 0x3acc309d32884345d693e9ca69535f9b654d637318e2361a53d4d9bea42343aa74f229e61ab430d533aa76eb9513a3cb222a69ba84348c29dba8a129b374375216289d3caac9ca7a86aeaaa53e9ac3c0954b986dabe9e33e5557573938b9d3d2758d8653d73758cf3ac41d0f6727e2be9e58d8675b6cf7ca8a7a972729ac33af527d061d554353d5dcc8a33294f5397328d4d52d4329aa5a876f55860ac67b5744795799a9bd4b3a7ea190da793f4cc638c74ecb475e069a26e54d874f153a7ab69bc9ceb29e8b93261c4eea26f4f50c93d4c4de9e4353253cfecaa5)
(br 184
(k 7 11 0x2ec5da9e898d175e9ca30fa52cfca79d6898d9624d24eceb44f022aac8d3d2b344fa30a4da7a95ced4f52a74999d64cee6296f5295469f8bb3ac899d7a728d3fb7aac59d7328d5e4d8a352a265354bb187399eaf1b667a6c739b6c315e5d946a5a7c3441cdb898adb6c7744c36d13ca8ee604a551963b9b0e9e0ab9534eb9e047d295d6c7)
(k 8 13 0x13d49ca5c4cc88ee968c76453d93a26132a3132afdcd874f3ac68a9e53cc3346a6a19032654f18ea7109892b4d926e63b0ea721a63dacd14490d52d5350ca1bd44c986a551d94a5a76a18f53ac8fd5d4353e6e4ccd96252730ceba992730c8fbad8f5d17fdc9336c94bc48c34b563157335773240c7d2653357483b0c55b44f652d5d4cf06133a7a76af26c7bc9c8695663b0d4e24e36e9e75dbca79a3371d6c7abd54a99569b93718e774b4f5a78ab2de9b2de9b956a59d96313db7d3d3b6196352e2614ac74ddd74d)))))
(k 8 13 0x2059d5545fc349ba1ba921b793063da2a711ee8196f4e903a990363a6e4dc61a2687a079d1de73c9481d5762c127aaaa1a27537435624f555608c33d50229cab2ec99a2e53a44aab05126753d57463d3cc2a7b174cc19522991cec338886c9d451328bc4cc318ea9a6ea2b04a294586ac6f38121a588c35bd45186c722e4c9870d3884edbc61982c7287450e258c36f371137b38bb59a8622d2530e26186a7a4a89d9c89a4aa998eb350e1e122b7acaadb9c59956ef868539655bd5b61c3461899aaef5a7a4a9bacc99d560761)))))
(br 166
(br 156
(br 144
(k 6 9 0x27497986ab13ab919ec713a559722cca16395331cb9d2a94284d15acc38985cb460ee52324e9335bd5929556a99135cb142acaddacc3898d183a0755)
(br 104
(k 8 14 0x7598648e049bd64a893b091769ea329ba0eb926e5c91f8484eae63231d6f4deda5b58123eb9bc8c76045c6f29ea3283ae48ca3e83c250a4dcc720644a7abce05093ad94c889d9e8752de9b906da3231f2cc4ec5d075c883a7a9bd9cb3ac9795b4eb84b9433d6f5584fe3e33ece59c4d075c8cf4250740ea62ad032cac6ec4b6a7b819bbd43a956848a9d6d2f0eaab838c754e07552da8c85d8997b94e2523e8ce46f247d0345d125886b23c8cde4779e63cf2630d163ce771f2853b45)
(br 84
(k 7 11 0x13345c848f54799b5325e336a6ab22695d142269d9853d52a8ac727e8b8eb3348fa98f555a8a134d922f3d27b79c087ba7e478d955d4cbc9b262d17229128a4e91a5149d30337528acaac89cdcb6b22bca334562ac4468d92750a2349d72895d158aa1)
(k 8 14 0xb91795c9c45ca44a113fb7913a9861a8e712858e2e74aa50eb63573173b1a778761a6631d195b61218f093aef3651563bd72366a6f509f89a7675ada4eceb5cb141eb038f91f95d14a9a8a264a5639795953d3157252cdb4f48b18a9925e6d9473308b5d92636d3b09508b340c5793a515ce5b5574acff1726e81a0f3320689b0d6244c33d03b5a653330c50ada14a469c4a1bcc26a2e5172514b9b88b931d424246ca9484a3365316a2465372e5622e54523eada577113e779666d92b5199aa12b24ad4a466ca62d444ad4a3ad8ab1188b1545910a350aa258de5cb5d))))
(br 144
(br 98
(k 8 14 0xab0628915e51a8454561dc88920732c4a7475a4e585892a4b093b4eee440c7f4e91e27cc355a172a7d2268c93b3ae36b0a1a41c73a072715e61d3c7ba073b3af2a910ef27ac3a794f75a264658713a86dc5032ae765864e4ed133ac2ad0db8913a8ee443585cab63991884ec0475a7761968eb50a9439d5740f3254cab1d661d84ccb127d2c2914290321ae7103adaa2ef50db480a3244d6d405194e93b14e61dbd564ec9fc054324f07206efb0839cef9da9c2468eadb0e1b591665d99e2edee2bdde44dd6b9)
(br 114
(k 7 13 0x41d0d2b6a3a0ea78579968f554b694a5cd9c2c4be4998ea19e8af2e53b3dd5b51e8717048d54a19e93ba18f7546d69991b56c5dd1d33a7a2c588a134b0e2c49de2553ad84eac49f54d5697b448d93349889a373d4cd3a5db0c33d334eaa309)
(br 170
(k 8 15 0x29eef15e5199b0722639cdba79d6585813377213a46dc460d86124beb30120e1ed8355e0242473d3d27539174cc8dd3d6347202449725892244d094eb3cb7909c0a4ef712bb9b1e50848a57732bd26aba0653d09344f622ca72667d3452d55c939d6a1588af4b57340ea60c7a3d3cd19793d25a244c150aaedb3bc95bac99ab61de95d3e8f03618cd17651d8666d3ceb21b2721a83c25ce75127578fe5f9de33c6122d173450946884a748113b6f22ec71ee77a07bf4f85cc5c8b424a7a13710ef8ba127f40dce2452b0fa68e64326c0dc60309a994f3465e4f49ea4c9eaed8685)
(br 82
(br 186
(k 7 12 0x202a93aca32323591729cc3478c3b3a869d25e61aac53e024ee3230e7b1b2a230d133ae0254533c88c3b68eb1cec39ed4c8092d27a53e2d1e2027b25e9e99ca31868fb39015453d59861b9d3b4b6860cebb29d3d50b1c2ed274e95739d3b286a22867ab9)
(br 202
(k 7 13 0x29c7399e5bd7ba189d9694f45ca79fc043a917448ab4e839cebb5634819de83a569d5384ea344ea7ce7678bf45c5797f4f29c8199ac380d1c41ec241cef1df0da7ccca1ad62e6124aeba9992753bdcb3ada424a730e8629e5751236303992462e45e9e2e78b28455ace666249f39d4e18f0109f348fe55a74bb1de83a9d873d)
(k 8 13 0x63d3cb1ad69d8b9a7a9c73963170bb4f54214ec746d0d2c9475cb0c53d8b479424f56686ccc3de2e2decf56e9e41d0d9995b54486ccd87b103ad634f30ca7a9e8ea8a662376b4cdee7d14733d333dd1227661c35612e5623ad59a8d742b68f2cd0d25f672860227e97c055b25ef74cd3a2865ca1431286a30920e899910a73de3233cf74cec2c8ed4ea22c6794fa39eea74cd1222683d855328e99c34a3a7675c6cb95886b51cc30d629e8e61d84286dba79d71b186ab143b9a3629e8e23ca361b1c31cf254c360224ee732e7ba5)))
(k 8 14 0x12b08d61d3d3b49ceb0ee4351627aa1639a4868818cb226a5913e850ea463cf4d395232c8a1a464ab46d0dd4a44c4aa25452221a63ea481e646240cc73493d4cd5150db453d133ae024ed43b6b222845598f27142616567b81202276a730e1a30c639a6db591434ee32635514895b4056d609331cf012a36d50c24b999677a0e89907a784eabcb92ac2ae02679097ba3c7b9f7164ad5156c8b8e784c048b9a261cf44f91a73bdc84b3ece256bb4f484c05421767b9855140439cc35c99b3d598b91863ae8ead8e7a8aec9da12f711668b3e8685)))))
(br 168
(k 7 13 0xa731658ea68d947a2b0c3358653e645ad325388531575595877125e2876531563759372e6b35d1de4c94e3aeba36d073bd86811720ea42a44b994642ae6ca56485a2b446d9951b2ca9654a2869db6cc7ba86d98e68d0d3bb2872ae268dbc72aa66daee8b0914e294c5618c330e99aeb7120602335594edb21ee9bb95a33d09db89026c9134ed5923681d1442b95a32d)
(br 132
(br 162
(k 7 13 0x1849d365791a9464ca7a832a7565d8b04a3a666d965275eed105e4d938982e7176f713aeb8f8eb5fc9fdb47bdce263649dbde865b4a399f79274d9a7dc49999e7b8cf3dc6d9ee39bc93333cf74e94729689b3cf7b29b361)
(k 8 14 0x11f36428e769bb2c595551d5a21473bb893bb0875295811769da6771167b2d861ecf2aa52af2ac859aca7294b2f0b33a9caa35093b50f021c43b9669129ec9acf4314659e973bb894727f650eb55b0b9c17653b9c7294aaf14aa197857aee8627ca3ab6bb1872ae8eada9cb293ecf9d95b53e66db2e260847d473de7ea927e2e5ceb3132469024889fa8e9daa6c2db7a8b3dc4689d46dbd4b38ea7aa4f472e2b08b3344ea7ad0c6898e2eca76dceeca4fc9fde55927ea91434fd8e50d3b4fd5218455334e2435237103db07012756554a1b61528811ce8ba7c2767ea91ceb315e4bd3b5d8a1acdeedb13a176cad142c64639426084f98e9d1c4c11566397231b88f736cf51b65995729d8e7516685409532ac33d3f45ec22af01586a68518e4e86b5cec2a55487d07b30ec2a989d5ca15a32d))
(br 140
(br 104
(k 6 8 0x1f430a44ccdb4ccabab913a63573489d44f5762e5ee8093a2a44e9f491332aeae6ca8507be46cabc9593dd3a2ecf723e7ba750b45)
(br 96
(k 7 13 0x55a6f5d1b281077a3c7d1c477a24538a718a443dcea3dcca3ea66ba1326523ea391f51f4618c9b2ae53a1c99b789935a767d54947166f740bd440922666da574813a82f27518d74665613eaa4779ee817ad9428ea93e8494ecaa51cac99b1f3dccb45)
(br 176
(k 7 12 0x2c449244d91b658c5c27d22a728e80b0c77a7e514eb49c7a9d63d4c593a8a7dae88f3143cceb41eba8d9f69e4fd950cacc8d93dd22b6bd458d1448a56c58b84dece599012451ef53154ea916d3a90a46d6314f3f6647bd75ea1ac8f50cb3a284faa658c9cc33acb962a046968e17658d1c58b3cd9a28bfc9c6d94b45b2893a9c93a2cb28dba3b0d8b0d)
(br 184
(k 7 14 0x3658d6c4a1a5e9f90d6644eaa48693a91276d9d2a945c9434fe3653cab2869f9031bc685ccfd43cc95346cb94bd2b32666a9eacd0ebaf50f733cd99fa76335135653b53e86244a995647871469224c8b2cd564ea184d908ba7a2e4caa54b750c3c38b7c6d57a7af253d2b50ebb652de8694f29eeb27f134ed4aac83aeba86a4572c5)
(k 8 15 0x54c97a3e67d9497d6cd92b68f9b23113e97973366a6364b1a7e57b168a1f47ba64a78daa45399e839ee8109db16b639e3e39db30d322ac93fbc8d8d4d1b27e8988da65d64fe9f7954846deb91565024fc9fe24a7de446d66bb013320e23eb36ba2f2ac93750d3fcc9f429e368d54864559549227d1526c92230a350219e6cc348099aacd7481183565895e591406ba36502f51025b72280d94ea6c4c8b64610d92cb235d1019ba3646c8dd3c9ba375d3e88f275378baa4597230d528cf2b31f3dc408aba11524095d2a854d94d952e468a06145922eb10d48a8c4ac912062e4ed4e0d64d9454f9748f1ed3b3eaa58ab1)))))
(k 8 13 0xc56556d294b694b711b699a87812ce6dd846dc4c44f020923cabcd93a855aa98a6c454d846da978152cec4ce9e9d8a743cbf4bca7a56a1b1db62973b2bb4f73b0c688a940889a754a34481d4971156898c7a7aa44c8c742b46f25c4a993b52aa4d1085549a2492e2549a29dc089dccc7ad3c7aa0442b46c32d0657a99a6e4591e4a7b6499aa54a2348514e6c89d2c95214932a53371a13aa51948daa66386218e8f50cca4edc41b695a35ea132f5428652754aa9312d1c091729cc5aaa59cccc6a04d1b0cf4346669f8c3574a1a6f8186875314316763be8aaf49c6394e315ce83b0cb08ef55a6e63cf4b0cb5b359))))))
(br 172
(br 144
(br 82
(k 8 13 0x20f333dc4ec047b9074de6613b3b80e2cab8b931d379d9394de07672034320e898ab61595808c47b8ea3dc83ccd3a30ea245c35b4a7d80a148087349d1ea18a1d44b9ccc40e6ea1c0499a138513b8ba9e6189d45d0141e6761dc93b40c819f451dce65a768f13b938cb4ed7654d0cd22778b50c41ec2b126e62cb399a8701c0dd430a72e368e53d616a4c527e62db484987858089de14e5adc34898ef41ec229f4756e1b2d162a89de5460e133c2ac4ba9092170b5132ac2b166e061ac4c5c2d1e1b5d)
(br 98
(k 8 13 0xa913a54972792244fee257772968b8d3d17424a7a6684943c2ee4adac32d16eb459cfa849525c879164aad8484aa4b9dc8a89ef6d28e7bd545daa27bae4a89ee89ce82e4aa40a444f8a6999165861261a1480b3aae9013deaa7d0a94f15e5cccd0916ee7212a7a675316e54408fa435555c8791f49da2675a055210e9994ea91527d146792690744d0145481d550a5d09b579461ec81a8d2245d2d4490126e912050a75)
(br 170
(k 8 15 0xf71ef950a3b3c40e6e83ccc93bdf2a4ccf746a74669476790341e667ba24234559760e89ac4448ba29c5b94e7d20473aa689ca85793c7b10286a9d1b010cf3dd332353a235623dca5a7244c9e3d9225d0f68d44b94b0881a2683e548d4e8bb20ef70ab83975121034faa673e5454ce75872a2ea242bc9e3da3602850c32291a30e1a89c543accda197754e6e9c907999394bd4325e93b99074365a52c839df474e49997653cde0675)
(k 8 16 0x1374cd4315d49cbb9ba6697a87731334bd43b9a4c79863d7527266bb3b927570e65dcb445d6236ceb61cec57a76618af14e45a6cc38693bc59670309ba0f3332af74e859d84c7808b931ea265480aa28daea14b98a7b3861c06b63ad671ceb3a78a730d01a18c3898a3a074f0af73a9c8189d88d43d3dcec386c54a3ab613b68a2ef72a6a797355e6e83ccc65861dbe775b08aca8b7d5d3b3ad46da4ec9d8eb8d22e45a668922ea798699a748b98614ac45dadf51ba96d53d074365ae5))))
(br 156
(br 104
(k 8 13 0x4ccaabdc5cc7c5c936898b6f479289634a29ca92ac447d3a42cf4544852b64a0da3e88a897a89d162a8a4a969179e915cbad07abdc54aeca79e8e54958555487cf58d448cca7ac2c94e5a8844c95555897430e3e2751247d37588cf4cc61c7c891d6678cfced448997261ac64a22440e4a72d44b1ae91f32cf59e9333dc61c7d3d224b1aaa34c3ab6a296779967758e53d525515de2cdb63dceb8496154cc72a7458783896193e1d2f3069dd6c8f9ea2464a5b47b55dcaab838a9ab659ec2aac1c879df252aa59cdcaa98e24ab931f16173255566ea2c7e076520e54d220824c8a29d3e90720737b6887a767a2bcbb1f509b093726ebb176eb31c9eaca4ec48b0f3a9d928993ac44aedea224992c441d37b6a4a9ea75ca0c355c5cbdaa70709d99ab68fc0eaa75)
(br 168
(k 7 12 0x5cdb44c94e61c545c98320663ae73a8adc41b677c94c3424e24ccc3495621569db0c4298b33424da54cc724ab9b8e1447cd940ce22cf035c9621d6912c4849c483ae43897325b28c722483ae4a9a6e1c58e5ca948192258a370b5d10740d7222562e5)
(br 88
(k 8 15 0x2291a3ad542362f4527e75946c51b659c549991217289db53d8aeb455a6e4ccc3a29035c82ed14c5448ab4dd452e48b94e89c09532665398745c8907b08a5314819df451b4fa2bcb9224a9e44779676192e144f5138a8791deeb28c27e81abca3559726d6294322e779b73da28b340cef13a23f035c8c64b7120645423cba9bb14a58b9374549ba9435a8e77b16665385cd476da0677d849d99a529c64aa9362928c34957223cbb2064f62e8b20f3349512e528aa18e59e8bb92875e866e23f452e61e0bf5cc7c39956389475ccde075d)
(k 8 14 0x12545450cb39e9b2629258a8c524b1547d4c8a915348f64fa5e61925b793d49515a9aacc2867cf64a19b258ab1c9286d62ae46391f32e2e22666ace2a47d436c877aa4a562d146c98a59489364c5c2827e2e99a24ad1126ca34da24b6524b3d24a8bb648ba12b294ac554d848a89d928d922a6ce468a5c9611093a90b55514c52764c90a8a88531509b08ba5849946e146c47d426ca8aeb48a98aa2dc4da5155514b3d11549556a2dc455925a986ca34a5a2e44495b24967a62d855227b532e5452a655a8a5cdc6ba91))))
(br 168
(br 132
(k 6 9 0xe50712454b851cb6d1ca36ce5a998f752de50ea76529e36cab998ab14ec7a18e73ae6f25171346de394d136d7745)
(br 104
(k 7 11 0x3aabae51035c94363ade50e6e4dc75d0ea765065c4d0f72cf453c87cf5cb2d2a65598e5788731d6f2ad860bb2ce1ecf2669bc0c8facaf35c89baec13abf31caf81c7dd7251ee6d9d6466065bcbb4645dc3cada6f03caacb45)
(k 8 16 0x13b4fcdb3bd0312240a7e7796d2db3f4ee06b90e59e9719d8e51f4a79fdbc73a5e618fa928abc94c31f4e221525408e560860cf53f2bad4ae2a3c54a7e0cbcabb6dc593b14f3fb7b1c5d9de39477e160620785396ce3bc2970abab3432cdb31cefd78db394ef48adaeb20640d365597631dd6b9ae872a647d29e7f371254cad65753341c59976e740cef5c8badc477a67852eac2d759a6549998a992677126e99d8dd6395951caa51744551f498a54e98a99165409ca8720e47dde751deab61d4c9f97327ec38193f6d9de2de7340c60aedcb450e244903644891c4b12070a20ecd30eba30dca18f0718f0f9e87287363aa76f2ed4b96b64316ea286c7b28a719b3f4ec54ccf63d0e2a5c46d96639d8f1518e59e167b01)))
(br 128
(k 8 14 0x2058511b5d085316babaacb092ca2e33350eea267530db40deaba8f3b2cdebb812ca27ea1d4cc706d9d6eab2cdebac12d629e9e9990336ceb618c34cc998c44e924a1a6781364522748dbc89fdc460964a9956639b4810f26cc3533550c3b38af29eaa4dd163650239cf70cf585372ad164c94f3f4f8ae943b996755543738a365acb992de87a664debb8111e55aa6aaacac16d83160479688c5d9452b9c6c9ce39cb247d9c9fd549f965aed0d8e14f7f4bd612ac43d9e658c3739b7534dc73b1d673d)
(br 132
(k 8 14 0xe5214528cf3deea751a2608b3cec993d448b9485268d1584eb65091b6b0a32cc73acf720491306ca9d2e2b0b147289db9e1a13a8113a91b88db18f3b4dec20e654abac736d826555d07546923651536798e87933759336da75a3250ea6c98a275021b2712de86de52213a81c08595254e95a81107369521ce6da76bb3161a91b08751b7256096523e4296592a75a32d1ee2172a2151a21b613448d4085f9874b1ccbb488b8e548d6088d1a3613043dda2b09829db2892a3e38983912869bd84aebddb21c58b45)
(br 108
(k 8 16 0x12f50c86cec2c6abc34bae144faa67655e6f6113bbab4ace89dc3752bc9831ece24cc72d5c3e95b5dd09434ef2240cef16381ced37b0ac452d8e9b8f51cb3b44d0230d3baeb048ba260ba52e456260854c5c54c0ec223e63b0c47d5b2c7221c702b8943b0b9c29c46ac722c08a749517b08afb8bbe1b450ab54d6247d5b27ef323eadc0e8a244c13cc53d1a92a3ee7aac544e95643ea62744ee44711ca891de45cc372a47022ad530a58b9de72e056239454d0272907aee4472e05822ac39d7730e2e89d1466a1e3350fc88b759d0fbcd4caaa8a1c50260b1ee227f0f2f2b3a865156662c5ec33d145bc902296992a4ad3890d21aa2de4869c5626b444b9438dc5821d5652de93977991dfad0f5d6b326d22687a0f7122687a0ea91659da96a2c36c32d)
(br 96
(k 7 11 0x1653d420675b29ea5d64a31e2a5951527e81bd525d6a04207657a8c754e2a54d3fa2881a364aa922e51666499372ca9ed4d455db949fa8629ea3a7e8fb78c323e9927b9514758a7b172fe72a8eaba98e549527334f527ea99ee8fec4728f3b2e066e6399527a8a9628d2aec0d968b5d)
(br 72
(k 8 15 0x50d3b2bab92763bd174fd1e574e55c8e54edbc9eb6eb1b62de867b957f23f63aed4c4f4c554842952a523477d96ba6e59d595cb451765955b628c38ac342349fdd68a3682d2e545ae915868b913faedbcaed4c54abb4514a3a98b0dc8ac42f28d328aa4291513a75d691510b850ebad4088528b3d548b2cdcb29639ea2b5330e57d16ba22c993dd3d728b2c7d1586e047599a47d869d89d5c9154cd3d50c7791650dd65ce4d670eb3be668ac948ab36a63ad1327ab933473ceede4552f50e1b711ee1d53a36d467580ef45a3e668b8a592ac43dd65408f7b9945a3b155218b7514f65514da11730e8b472cac586d8413b579ee6521525b28e51ee859e89baa6408bb86d95253a840d5e75234408fa2648d3290d2a6868a4810c5a5634eb651de196cb454953ad1)
(k 8 19 0x10d33533150ea4ee2a4567b810c78aa7aa921a26692d95536113a3bc2cdb681a1aa30ea5c88546aec448ea9eb9444a2a3dd633967ac70c351515216ca22ec34696530cea9dc08b2bdce528a72cf445d4f7290a9d1152ac9db7862baea663dc43ad8b6154a044e91a455453686d19a7528a8dae9155161a4ec2e84cec2a2a3c734354a388c54093a2051a8b0f55753d5d54a55d8a2ba8b19c2e91a4f55e8b172265d67660d571edea294f5276229ea4f55c7ba285d2ae8f1ed8a7d2764362a4ddea2bcf5a2a9c4ed37b08efa29024ec9552b12ba92a8a4f5850b9276194e98355dca0623ea74ea2cf3754d6f42d940328d5953a60ca79ed170244ceb08d4ea7ae50ca1f53a854945d94e9e9652353a58d1552d1)))))))))
(br 178
(br 168
(br 138
(k 6 11 0x599b71913a478abc58eb9b8eba9b445387128672cd206639662db6b30e7218e67d3d3b0775f855a771f4bd5e63bac9dbdda2b914f50c89a9ea1a6f6d16b51ae7191ee6da7e81e45a345)
(br 162
(k 5 8 0x584d90dbc09768194f1773330dca50ca1a8ca1dcda3192de5dae25bcc8aeda309)
(br 150
(k 6 7 0xe518b01226d9226618ab54dcad10da44db23948568a4438862728a7e656180863c4d3b6ca9430d25b89ca40c83a0685495a2b9)
(br 156
(k 8 14 0x6dc0c6dc1cb89a319e72db4c3e044e956911877b9deb9688db264ab6189930cd12dae5b5c4c2958e3dd725ad0f466de346c33b162488a339525315720c2e536cc752848972d15ae2626eab54c2ed7e60d2f579deb9176c781bac7b8eb5c83a94af729ccf6386daed2506d97ec7ae91372985625a3732db3fb7985156d1b095d344b3ae7190e25cd435c9a25599f851a361a9c24b59860e250b1cef36e0e185639666daba7128612cd)
(k 8 16 0x30ccd19b63143c2903132566d8b34acc72664fd9edbc28292e46d9c6e239ceb36ebb091d6898eb25ecf848c72c703226f30af8f8bf99bad72d11b69d92f4cc578d1559633750d3b7594f10ab9b449ddae263acdb3bd861b667cdc9990328cbb2acb19ba86eb2c28db0ca59b6315633b0cf3dda261c4d2244ceb30d0113ab11c4899d69d93b2ce1440cef8d9734958e184b14e8eb44d3b22dc431cc3a786388a612c49175d74a1ad6998eba7a2661a76e5528998bad74d19b91fa1bac2250e4dd2b518c73bcd1266e55f925315634f14b186bb498bb57c4c899034ad473b5c8d131c4996f8fbac599434ed8ee7173959436395368bdc978af32e86998c79db6e1319)))))
(br 156
(br 176
(k 8 12 0x11336cf760c84aac84b3c33cbb928cd99986849c41673b9298ab113f5990f41d8e7794b8186798b0917662c95333893b44ceb51563710ef89a1e819035e56b53883c0cb32e644bbe6643d032e651c1d862e3732565998ea34fe126d0ef99a4a18e7799f2589859cb377ccd251369392258a9e3226f3329e0613b7b99f73226a9ace63a7f4784aa461dee778cfc593b3bceb578f5515b64ac913d477a5745878db153b9a8ef73ae124de061decf15bb9bdc61cccdb909ced1e0ed1)
(br 104
(br 162
(k 7 13 0x4f56d206a9de48fe2481a56a9ec48fa56a1dc44eb0e729537be0461f3a50eda30e84e74b327b1fc48b760c81b3c75bcef25b428626a19038fe74a9de7622f29ec7c8f943134ad43b8dcc33cf3ce87ba6eb32571fc49931e681a2c95a870f2df3223f0354f622c6a3a967aa7b1f1ef134ad43b89152667aaf2254f4b1c0a8c44d152dd0fcc91fc49791e4b1d893d2c70289)
(k 8 16 0x624c6e0422d1250952f5276939d69119e7d424368fa30d3a28f7328c894fd0a28c779d64d1de9d224ca1353d225ea8a94741e4a4f54755525704aede4a3abae0e2440ceb3cd4641d13811d63cceb51947b9a4b71c5ae42d7432847db694728c89c09073ae1228e9fa4b7133c75d7d725acb5946c6e047b99e7d1d6938f79dae4a3c2716c720e46507488fa57d3b33e123acf33bc51c1d56625811869da4e9128e9d986939f46d9ef094e83edb450946c68893ee0467c258e15eeb4242447ba3aaf13454a3a87075cdbc33c7d19e33ce655a4467ae6262ac28cdb7be2c4aee36321e83a07817a85cdc463aad5f758679767ba4557938bcabef74cccf84d4c28e0e1f60616f0740e4e50caba66a3c0c55c55d631256d5cb3d1e2737))
(br 80
(k 7 12 0x1e71343d1521e84e1479eb4a2a0e31c7bcae135d18a8aaa4838a384b942ce2a62aba72ac42877328e8a4f52530e262acb1d4cc713b63ae60e31d452762b711b6108c7448db31d4630d33b88f55496b425cb81)
(k 8 14 0x99abb195e4276336f1091de8f212ab276323bd631ef8bbcd4c6da0677d1430e569fa064fdde40cda4f4cdaeae49998672a7e7790944cb192530e268fa99034acef1df6f22684d4d562df3b0bb92b342baa3a94757b8a95d99f096387bc24f524b13334b99033cd4692e2c51a7f6f21289d4d7247d134ad430c344e7a43ef37323e89a8695a8e8a711766c8a3a8d8d848ef99877ccc266d636cef998db3bd4e28d866d1534dd45b59455390f99aa523810fa1b4e5575722e59a1caa32268a2ac9d24f531d666cdc454da72abab9186b690fbcd17624eccd09d8cdbc899d7532f345133576e64cd469fa4ab9b898d224a71df3331a51b0f02b1))))
(br 132
(br 162
(k 7 11 0x11f39c67b6c5d98aeb15368943aebdc7b9421ef91608f7688bf256db286f71d67bc4ee22fd133dec37308a529717292faeaa62c2898d18fc3d9e43db634454da240aec57e875d7b8f747dd6a31eec494233cf719f79689820c5a7a879129e8fa87790b7548e7c9db6e21b3133dec33f)
(k 8 14 0xa39d98e13ad131ca38d4d867f0f67843e8ebb0d1a3a96344a5d86765867ecf14787cccb0942c56d899aec5d98e4ea04b893e59a44a111f63b049fd85ce4cc173716895d63c7cc575c94869425d58a6154a08f5497612d4cab42885287426088513fa5e1442d541774752e1a63ea414ae78695639cf7a998e7115342b444acb34298a52ae6e21d4c52e2a52ac68ae449c712854ac7bc89d6344c93aa315351a145c4e250a97023ad251cea32a7331ce959ab31a92ae6cf49c61a8db6638ada15a33b1b2c68c3365461b6f73aee7431b6759ce44d2b7bcfec32d))
(br 128
(k 7 12 0x44e043661a2c9027d14e459a4bc87d5b6c2c508daa69e2a532688549128b34a144358650d0dc089fe64a7a8e9fc36f25c50d29ea9b0a94b0b02344449a50a6294f29f8128634de62b5517365466a8ea5e1d8618f0f6891b58d4b4fc8d8a363a7f75a786199b5331c5998f1b41eba1871b2acaecdd2b0db2cd875314a5751649d4e61b1cd1c08751866898e6918ea58c8a72e6c30f587b46c33d)
(br 162
(k 7 14 0xdb3dc8f9ee3df229111f3df22b11d66d9eec10b1819b67588b2ddeed121b611ee29c81cccc305fbfa86c996f5d588f760943624a1de458a266d97f50def91688a9436c3730eb5b8cf39d1f3dccb9268a903c989929cbe9de05221ee5bd752b267a158875a2c95add3b608bf2bcdb16e5fbcceb06bb58914596ef76892bb0a8c77867b6cef4ec72abb914889158875a2d3b2dd82436c289)
(k 8 14 0xc4a91de8116f54f22b10bb57572588e2cc8b11c5524ecb34aca3bbd23711d63490a4eb1a38962b88b9664d91de911229d408cf31ca594f99bbd53611de18675a055d2a4fa14777a0522c104ee6572624a9dc59148b442a4822a54a176615c8e510a6910a72ae43acc334ada604599de615cdc5021de75d75530e50878236d4629d1381077ae666ae8eb8ddc52229454922db2cd621d4e55b4328753690272a45825b4c0ada6907b42a4ab910a928bb5cd253aa45a33d))))))
(br 184
(br 168
(br 162
(k 6 9 0xc722cc346d2d0f736ede39d5336d2b5d5770911336d0a508c4af3139ea123dc7929e61aee53f32604a1c491f63ccbbccf72ad1)
(br 141
(k 7 12 0xa7a7675cf49ed746692296850d2fa7a7675cf54b850db3be9e18f43529431774f286a5908cd1969d9d6a59edd419e839df4f908912e67b5517355ccba79d62ce120c348a125cd3ceb68c9453d9a3452315)
(br 169
(k 7 11 0x95b9c95c3cc2a4b070c78cbbc8aada31d073bd864e64a22d0732c92b3cefb585cc94679b71527ab6b95a31315792ad6616c661515b6b34659ce6d8c5396ba50d251cf21ba921b6c24cfadeab96d4ad1350e5e31e8e4ac68afd437b8cb9f91940ddeeb)
(br 99
(k 8 15 0x2ba9ec649ec8489a9e29f3d52e14726729093f50d39ae8b92967a96b949f93f9094f3ae7b7511341e43550e740d7658d9eab8a7aee5653d4f250e733e9e26455758c0a34992859b151a2a792d0a7c3af2a7cf48ca43955295d4b467a7a90db4a5abb837284e9cb1920721ba8a7a1321aa92b29e4a4ed811d76d11a50b362b8b27a8c9395752d14b3d728cd0cf38903190eb5cb464a27b4f24313aa867d3c2abaccd8ae6429e7a486ba0c353d4b3dc293d575ca50d3b1cb1914b3dba92d4f6aa4eca7b362a53c3ad72d11d7391cf09928d91d71f4ee7f6f)
(k 8 12 0x2969fc4c81ac689b350913e347121756261ceca19de4fcef8fbac879d629d761a2eb2874f4274e484a7345463bcd19293b9f89298668c4c81aae4fe3eeb16261cec75c25564845091568a32911f47799f81119baa5a92a94aac253b6f12568852b1460f5a52b9467c96723453f14b6d1ca62d7473c949ddd6324ec8552d5d3349dc0e42314968a7eb4a59eabae510358d133ae3253ceb68c9490a2755cc93f1d6d127e4ed3fba943aec6468b0aaece48c9a33d2772d0fa8490761c86deb9)))))
(br 156
(br 162
(k 8 13 0x4f43ea64b910aafaae3dea6d119a28779494fa34495ae53ab115233cc53644c8fab918e679de6caa4e24f515364186f29ea2a6d1dea94893d4951350c496f2b089f28c9b38aac494a357a3c189cab9588ef36c6d946f712b31dd66da066d1dea9509742cd7e7799645c5f9de65c3e7a3dc7d1ee2a62aa118e9e8b17bace561b265de47d1628f1eea11eeb38987134451a3c689429d142c7162b920667d7c274aa33ee692d5c4798e5cd763e47cd919a57bdc7bc4c7b8c767c3d09a1a34959524942be1f3d12554b14e21c481de462a7a6cd746ca7aa9489131f4ad2268f0d91f6f2b0a74189cab95887b9b6818c7878f7898c489b9542a5)
(br 99
(k 6 9 0xb93341d4e29089e9c4a14870aa513abc8a1968a130ceb9e93b344a1aeb945d99ea385d99e712854a2753d5c99b252767596b3ad3bc08712859b15)
(br 92
(k 7 11 0x1431ca7acf42c5cb5d163251423e93a7aa4a0a34fe7aaeb942b67a58c948bad0a32ed8a214e52c65a19eb192883bd451977133ae7a5d061c4d077a8b33449dac45894268a764a8d1ca2eca3588a36288bbae7a4853aa5)
(k 8 19 0xeb3d44f5437a90972d744ed5e759ca55e2e9f9a3250c33894268cb4b3a8eafaaeadc5414ef733dea3d50913f58b364a45c54cfd2152852ced093ad8b6124a5b51947d3d494c32676727e759875fa393d23e95a7b6330e68a6661d9e96a18f5314e5ae853a12f74ceb61867128521528c53947acf4bca7ac29ca62cb455dd7251136d9d71512250a42a5b79794f4d9314548da909a47b27ad6a7cb11dec3b0aac778d933d152d78120f637a892d8d9a19ab72ecef22a5db3cdb899157595d84852bacf517667c947a9d63de135d161286272d302345ea2859b1547883bd47ba0e6dc4ccd13f4be2677a86eb0f7aea5b0955d4c819b677830e2a92a44b0db472a2b8112558a42a5898a524a9694b6f12d4954b619d8d1246129d))))
(br 144
(br 174
(k 7 12 0x9e9334f69ec34242acec2ee9ea1bac30d3b3af0248a12a31017594733cb1404c09ceb990b3da78f74ae13550af9d82dea3b1dcf4f6195331dd7150b12e48a53d3b3ac42c24eac50b3277433a89dc354358819f0d9998da39ee750cb4ed73c5a864ed6650cf72a644a32c465b4e51cf6ea424eb21b3b2858aa5)
(br 170
(k 7 15 0xefc0ccd6b256a193f66db432d739e8cba196f9fad618edb41d871320665877a0e3ad434cd5f810a72cd43b7a66e732d57d3880a8f43115baaaf2f20286a0f332a89eb0c83ccd464f53355ee618edb39cef9fd3c0ba811028d4288d6d4ea28e999134ad0a72e5472a34739d53a5dcc354d8b09)
(k 8 15 0x2a6c53dd332a75b1334ea029693b50cf756d332869db1a58889a573f50f0b2d2664ce8e25ab16374a274a1cac354a32a31cc184dbc61a770328e99aec51d3f31a5893b3bb79331633b548a1d1d76a5ba93b13b52e147b94f41e664eeb76d1ce77c343be9e4252ba3a869f94756cf79ddd58b6115f56e2e22e9e9989d2ed860c7cadbcbb17691052ca8509cf4fd394781ba873b3450a44c09229d19e30edeab0c3335ce65ae75314e39d4259acec78a85c8d78b14f8d973671728cd0c4e9565c883a853b63865d3e36611733accd4ee2e33cb7a7f17a7863dbd81286b3a74a1aed862cca9d9e663348d9734f2e73b53e542e69e9da2644d4f4ecd394781cadd54a284eb4ed6b4cc295425bece2ed4b45a674f1912e53a58976c3728c4d4d6132a585533aa444eaa655a94b7976a5ae58b3d)))
(br 140
(k 7 13 0x8acfca7ccc84a9e66d1ca7d0c9dab62ce5998b4f999090c55da045898aa95768f61186669d69d93b44c9da449da94cd19a75a76ab14a9db790744c9fd3c50dce65877d76e6eb1665cd1e55b36a630c7798666d3cb9996eb29f3b8d91521453e2b811cb6d059a34e2cd27e604a938a958e085409a21923e73ababa9844294b8110a62a45733d)
(br 132
(k 8 12 0x75cbcbf29c5f93bad8eba3aec9fa76cf1d6c50a72ecc5a38e73ac759cedb99d84998e736d3a1ce6dcfd43bc90762d547b8d90e72aa02411e72a5e4ba1b76f1b7531330d31cea54c104754e8c72e6f3552a65ca143ab16da3d5252f280a14314f59f88531696a1eb430ce79d96f9f8bba19553146095b75a59d4638b3308e250d4b869892877354a96c32d085ca8f72e9435851a244c11265dbac759b7331d66dd1c97a9665444cc28d879b6cf091304d18fa26a1bdef23048f99e99855215ef9523e348591e4612050a8d2953a2971f2964ad43aebddb20e39512238a958b45)
(br 158
(k 8 14 0x1672845598e9fea4c5942b39672cc838118e196eba9db4ca91b54d1acd0a7368651b48a589021753246c610a4459469f9754257d4f1a26da7f1b11734552668a9337126cd4c3091754d851af51734fd5e4acb35199a609532ac65a2e6898e8f1d66698f672a68d95663902b32862a654a79d781336ea7511eb388f59f0a27d0739c75b4475a2c27ea92be2e68a3445a848d956997a88b6159a851a21833f8bad6ae86dc6cc8dbe9e2ba664a79fbd72a33d4f2ac8b9a36f0f675a26a7d4ca7b1f0227e428eb9566d54459869994ed48a16c8c734e51ed46516644eebb918ed9308bad9c650b1e0465276ebb910b993645223c9d17e5391659c6c52d86899d6c72c847a568b13a9f156b327ec2b1c8a29e992365d67f174cd52a5)
(k 6 9 0x14f4ccc099a55a373b23653ea6b699b3f296276c586985638eb264a3b0cd14cea62ad5344c63a36eb23686ceeaa1ebad1d46395286a96c32d)))))))
(br 168
(br 144
(k 6 11 0x72a4430f0aa5055a76c3528a7e159b3d11a4dd3d10a21275cdd3d50e154a2c3374f49ba9f3b21252e158b5d18640e768984ed4e61dbcc714b1ba78abb0b374ee137526eb38a7224d14899b15)
(k 8 13 0x1539bb346193f66d3c9fc4c2ca3689913cc9cb4511a3954a1caa5a7a7646e8a6658566cf44ec9d9cede54d7631cc34ee972d19a0a79670aa5969853367b0118e9fa566d9374ff0a39ceb36eba4bd472df3f728eb2df3f36c87976c9d4c36ede39d76e5a2c24557324242c4615299a849170a2c5ad6049ea94aac25ca3348f9ce65c244accb84bac614e563ceebb3926e36ccf848bb47ccf4894f3ad7311aaeaaa9fa6f1f2bd721d69133ab91cb5d172c0d567226eeb4ed811d64ecebcaae4616264dd1f3ddd6918a981236eb53d3b23e75a9e9dae67a3ad0927665942c0cf48484e9162a49495c57224eccb285819ee568ad1))
(br 156
(br 144
(k 4 5 0x56c63d2c3951563d5c5298b5d)
(br 104
(k 7 12 0xa9bd58d1eb3d0d64796612bb7aacb9143377a9b9214f5c28aba8fad18e7572db49e953bcb022c6adaae4f6a77919d4e9629ee051b450c74485ca139d6053a47d3d428fa31c849eb371ea81d4cb92e93720683d6c4ea2e83bdd3d4687aa13371077aa13532da3ea12c73ad549ea4a7289bbd4c6c24ea21e81d15092e51b5d)
(k 8 16 0x145234bceb46c8a9a951e5c88d36d745595da989e9b379234a5a2aa454e041ef6356d53a28b9aa8364bb45337421b345c897916b4594e61af25d234aa85cd543adb763996b4da24b555b45164a52de55228b7914ab928a5d96b45a4a89728a291e559ca895e426ae466af26b48d5ce8423ca5a29565c96f4f55ba9e46ba394aa96b72a2702b10893168aaaa7a5893dc89453d485469095ad6d18a58b0246d1732d6821545469b6ba2746393dbc909ae9d4ae88be44b1a2a349e962c0a95ca15d27b45c8b028d24a6297552a1)))
(br 144
(k 8 13 0x186a514ac52a6b7b3cf719e7b8f79689fe9456e769fe14c2db4b7b0b2d528f70ef9dc349d95b3de6f6d62d84316e665868dbcc7a58b33ccf761463b94c5ad872a84b359cc5a7917344c31677298b4f336a629c4ef2ac3316c230c53986a3d7c75ad661d4cc08c39dd6cc593b39ece31648b6ce750966187955288b30dca4b4a162d3eeb3d13dca869335a14f51a2b74f4ec95a4ee09012c61b471ce9d8e74ee9e758bb205873dba93d4dcad92231d173444798ea7578799ce81abd373b03468f375bcc7b393732d1eeb30e2a4dcb0a9f3b4f4b68fa8491430e9e849d62eca39d9d58a4ec4ed4e41c53b4b0dc68a7c351911e9be1575589374eca162d1cc69374ed6262d6c9dbdc31dce65877996eb53e360c79dc6d4e61cf54b5d)
(br 132
(k 7 9 0x234215027515250e4436ceac6b4436ce73ae8eadd8451ec23acdb68d54a998251f0218a60cfcd0982c0d1cb7981306a74bb687bd5d4f0db80ade44d2b7bcfc614da408a554d2ec32d16f72aba548d91b28d1b2ad9ef91508a5b9c3168eadb6c36902ccabaf7b0979274d9608ada6eb0a344dd1acade423547759b647d377ba75a345)
(k 8 15 0xa7b22b1344d29620db9fd1d5b4093faed84394ba3deea22ea798692b943954b5d1cb81489791ee8f2cc489b46c93a62a043dd03990b36caf262d7430d46669030db08cea345d9470d14a6c56146d743355b3dec39910291342436c2d9588db3cc8a91fc99155b99b990916c912e532a2c4cd46d7582604bce548fa8e7b88229f0abc96226cc34e9228d68d14408d91d6cb47eba32d7347dca5b5751d75d0da456ba2a7755155d72a47025744d365a1588aedd54505d1d522a2b95821845cd5e2cd969da3e912ba2cc8da2e05a33d10dbc94f18ac2d2cc2cfec21a33b1ea4ee2e68cdd792c25b595bccb6aa10375574ada9e548c729e68d4eda4eceb112508ca4293754ceaf50857ae54758b2cadd6ba53ca90ab4ddb6a998f5d156adb46ab813161cf53598db54cd1b394a0eb5d1ead1aad867b01)))))))))))⟩

set_option maxRecDepth 5000 in
set_option maxHeartbeats 0 in
private theorem bundle1 :
    ClosedState 0 238 (0x40004010000000000000000000000000, 0x120124b1118400000000000000000000000000) :=
  (br 151
(br 103
(br 141
(br 160
(k 8 15 0x2fd7356c26cbf86a03554f45d5554d93d528a7175555de9b2bc2eee63152651a966e14b7314a57cdd673b2329e97e2ca7bd253d555df2710d2cd9a36c9328cb3528b35790daad14ada6e2ccc59e9374f5ce16662cf5b70915e12e9b548265529b0ef58d52ab0892b55edb398478e6db2ac3bd529b9989faa442a5adb5183da453b27aa4a152d033b997b2466eaf59b5c2fcaf6d976b18538cdb9973b1b6d2619a2bd4e6bb6d4661cb715ef72aac39a2db35d661df7119b4912266a8b7b7990d3be074f0a99f8b731c2cd9a2cd768ad952616663cd53f6c89b93731ee6db5785b9ae598ad35db663dc44ddb6639a37b2d2afaab3f9d8db0bbb2c34a2aeb714d65a57d4d189bc9674f17e56d560713)
(k 8 15 0x9ddc4589a25dd3b14e68d3ee33d14e5c69e68d3429eca215a22944c94a5cc3481244d1a693d2fb4f2f264579614bf2b63ea7dc4bc93a9eb468b0929e53ad25a49ba3ea793fb4d9435e3e5f4cd2de9f71a28a74b4264ba45c57c351a2c579bed16aa5a55527f650d129e8a29d4b719e86b9f4b290b0933454a5a9e96986a94b888bcdd1f53cd1bcd169b0127a19b3da2a9e2d73b22e2954eb2afb4509b3ea2e36cc745d0353d3e022d73b1cb4f29a8b90f53cf53526645ca79e93da293da7dc52249c57d3c2e67b3b68d242aad7b18296faa6d2676575711de6ba074da7c8489ac6a294940519b5945276a2dad4e4eeba28e9115548cec489724d95f456884d976ef28ad1226db11966976b3998a5315652eb21514ae9a2a6cf6124b468cf48adf49eb0aa2aaa8adc44652d779b663d969f51))
(br 129
(br 144
(k 7 10 0x14329c274c753a864ecdb31d53a7abc5389d21555688bb52c55576a5dc535a79599dae429d41b6a764ee9e555412df250f655a9ec64cd17106a7579414cc52d8e55a9ea2cd2ea578ef29d3a15755282a6d0c5597767b7a0253e8f27)
(br 160
(k 8 16 0x14349d170af4c8a1abda313494a19752cf634fc40539b3d44b38be3b906af89933544496a2af838f5286cd106af8ae2c929078b8cd2bd3b8adbcb38b32feaaa795553e2e45d4724e8ba8e7d035a76ab2eca3688af2eee25cd4f156d12b553670832acce9f95e93a2eb3147b89535589d142be4a334af8a94f22b438b88315257b6cb992e41aec338ad346a250e5a20d5eab2a33b89b1c2ab35938a514eaf9295550c2acaf2c5065f95b7d14727d3b214faaad14099214faab2ec933b906c789a74638a3a7492aa4fa28ca3aed0e0fa41dccaaa2454cec6dd3ca7955b398e2ee8e539674557853e8a53e772d1454feca998aba3c4d4a29f631065994eaf4fd9b0d)
(br 168
(k 7 11 0x14301df67b2a9ad19696753d559cc4ca298e4cea65acbb2ae6a176af27457aacaca9ec79cc7ca788faad456c89731c4eae487226910973d9766d91f50d56af68c94538beacab928a53d655c9ea871ea9d965a293ba7abc20d565d8ab5193a91688a7ae4aaa9ed129e7315)
(k 8 13 0x2751526b710a792a6ab11322350d2c62655f7d29e5cd15bc94fb4d94b5a2e68d668a29eaf2969a15ed15aca2b1214b45b2a9b7914f6996853dad1753c24e992c68a23e9945ca752de423eaf4c94f599ac0429f2d14a9394d25d5f358082bd565da76a7c948bcd44ea6b91489651729d4b5a34916747d322bcb99991f8b8b9a78ab2744eae42ed72455561b31345453c7d3b91488af1652251557ae43e92d4395ec71225c92722a3ac4c448eb1f57aac938bb20c935c90d57a75a241c8aa8e8b94d99c4c44e66a3a2b4f14a57855abc9d5cc7d6339))))
(br 137
(br 160
(k 8 13 0x15e9db6d3545cd10a6d9e4e3446bcd66628eaaa9b732e2549a33b9f8688f59accc9ac9c6d9df3fbeaac9f93fb2835d3b3315251cfe764cc99aa499aeca396879cfc9d8d12249b6dccd5f0d0cd2a5b64d8d73bd5627655cfd4622ea3b6c9d9e6224ad26cb36dcfd5e26c77aac57b6e4e25a9db5c4ecbccb52e9399a4b53b548d71370d2cd5557b6e66594bdcb53b28e93bcc59d4749eca4ce764cd2796b6d77450db578af15f635dcdc31787b39279a8a888f9fab4bddcc4997b4fd0b650d64d8ee4dce2af2ca9eaa2546f62a67f3b1032d6d85150d54a6c2253652952bb30e41accc3a4e9faaddec7)
(br 168
(k 7 13 0x63b6463cb457a1e63dac9d9b2b28b2e14bea6ee59c9595367a614e5a2c249693eacaca848e52cb674fcb798f356cc94b18ef36d8f4f14524cbdc7ca2a6e50e1eb7cec2e545b2a9a11f3da766b2d5d9631ea9d89d96c3d462724b5770f13a58d56db5788aa6cbb12655c1c5b672ef639654ee7ed12729a8b326cbb5c97d5586ca5ca396ebb3368b33)
(br 128
(k 7 14 0x1594f45291a1776717354977795a6cabeab34521a43481468a55148554d3428d5a56512136a3469352f2b8a6aa6d1552d129a49e7a9aa8b1704d94549c3c42c9d5225a83a6c96b6d8e136d112d87dac9fc25462ab2d10a55ad64dd146395629b71a2db4559378328a939ecbcad71557a64a298763a4e3cc57b6ec74f)
(k 8 14 0x53d475654d0d7b298b45135acb645ed8e2e67eb4899dcd1f366fa2e4bcad6994ce1f3927e4793f4e58e4fd565cc642e5594b54d0ad4e9b345848b69733d213592df2d53632810fa0932bd323ed654d8c84ff133d1568ca4b5916556553458497d312a6aa48fcd6724d47d45c1af5f1b66bdcc6293b0fa2973a696f54cb996c24a292d5f51e558c8cd53a13b355cce49f8bb4085ddbd1e4fd335593a4fcef45d7319b8a4454d474feca10b6596846de446a746d84a2ce8fa153b65a288fe24bc967659e90715edba685becb594f4b2cb54d8c8b6b1c9d24e9faac4dc932acfa35c1c2ac9d4dd5edb09d4dd5e2bd2d4ed764342bed6c3a67674d94630ec72e53359c3c1f4a32e4a94ebce72d10fa27693a7e57c5c9690f28e761470f36d5ed10e59d9b236d5f339c8a9cb4af274a6cfe32b1))))
(br 93
(br 153
(k 7 14 0x12639aac8315e1cc833b89d27dec5058b5f67717136b78832fd3a51c815c957672e65f93a5ccbf52d72425274ed569f1094b53624d4a14b3b49d0d4e8852a2a54d57228e335024251f48dc4d12c551a99414349e8ba5fc268aef2a6a2a1a5262edb2428b9662cd1fa99171ec8528d3a27b174568ae72765c89b2fc26e76a2a5e1a26e2af30a89cd275f90d50d365156745d2739d670f)
(k 8 13 0x16396c246695f4f49ca794549cbf4de1e25b0977d4caba92a29654b61293d2ca4a8a9395f4324e21a7dae96351527928a995e5cc64abc7d15a78afa0bcc2151510e48c9c87abc59946a1975525e677a6da21e71947c4d95ed1a784d91e23ce75321ec5ab64da4c3bf06b1a0c4de428ca934315e96ace2e4650d0e58ca1a7d24ed1137b19664568717a08b2ae3190e73cece516e3411cf210d193a9749928912e49b23c479376311e8f9372e44895e9b23ce75313726e1a8f89d1ed4147a4c4eb5e137af278f63bf062768248a0c41941244f74790f4da8c9395b4f44120dde6d95b4f53787ace133b))
(br 121
(k 7 13 0x1211b6b392759851d2e6e5b55953d3b10247c9cafa989395e345473b2429b4e868a7490abd731915e5c99a0fa53966af6d8b9334aba674fad84957297125266a7908a72ce82af14a66a8e764cc99a5ca31213b95259abd370d2762a491366b21722e72291172d1a48912c49bb46724ed45a8c3c90aa2434a7d149d28a86c96824850d23ea1936a9998a0c349395e5cacd324349d91e5c93b214d54f15)
(br 153
(k 7 13 0x14fa9c650d2328f2a6a2a322761aef292a193a5cc9ed6c4dd9ede25c9d136af8684dd9d43a2c5ca89495f8bf21b5b4dc3c8685bd4cb98c90d938fe14fa984893f7356d565cc64a4c85ee2147f282f70e63f9eea91eed92be2e2e47b0a928cafa9a8b3b52dce2ba91544b107fad95bb3a04689630d040a44d1a4aa3452924ec9b57ae61eb3)
(k 8 16 0xa549c50e8315484b692259a6e3e9a25369e5652753e8653eb65ad5d504d153e97190a98ca7aa593d52d66ad8a2ace9f09083479562aca9498f52a70917358c8350e82a8ced8e1ea29e129314b92a152d21a8aa4b3b519630ada4d0ca4d4e4f07049c652e48519549094353aef29e4fcc7b987320ec626eaf5984797f5717f3f2f68327e57a4cb30ef55a6e5f8c72bd26598c741d8eb631d3758c63ac6831ee9327e93952b3a58f514163cecb98ab9dabd49a1c5c48919406d6ae979574fa9289695ed70d7b9aceb3849a226cbf2ccb8922a8b5c2cee248962cd49eb649492ae69355d49a58a335c24ca3ada6c51cdc86a8a9bace770f)))))))
(br 121
(br 160
(br 162
(k 7 12 0x52d83a7a57014ccf70b2c065636ca93452b3be9e9bc6c618315a4a95799a2bccd7b858976c325692abe8e535656295559e670d1365396f35ccd5f836ee254afc6d8ab4e566f51736b973598315fc36aa11b0d2aa59f8a59efb7117ea9929032cc92aa4b2c369f150abafcd72bf06146d71156d96654abd262a2ef2aebf15286a6aaf5d8abaec7aaaebf2aed71b6404c554abe8f13)
(br 155
(k 6 11 0x15712159b9d172aea4a428dafc28c59aec52576ef4dcec86a2e90acaba87bd8d5953e6a92b342aca92ce364b92b29eb37b850b6ca92cd46d73d455d7f13)
(br 134
(k 8 16 0x15e548c12a6c6d711540d5e61d3c6195f3b0a957c4c58dae404f79d8f7a789da9e51e275539525de9f450fa259f7a3155b59d2522a9298b776b85955dadacea1c54e54944d95e58b167668c8aef44577ac3146d722aad9ef3ba786b97f152caabd1c51b16269118653cd744eaa6352db28d753d3b44d8b6d25a9caae1769115eb1275862ecef14677a6c3150156d4ea7a86264a959abe762aeaf28dae17651d8d5789d645ceb6a1a9e1774eee75b17f67277432d2bf946d1a774f0aaa1be880a8450946892269da9eacaf2b8831286fb151124c9d6aa224bf9461b6aa9dadf150da7796675b295953cf74ccacaee6a2eca3ac64acd)
(br 78
(k 7 10 0x11944c728813464a95a26910d1396324851740e4a45cd189d6429cd74ae2e1a3674ae3227b592462b6f096cf52b8b8e53452b8c881d64918a8a925cbf1b654abe26ab12b6d92b549ca44cfa1b668cf52b44d231b)
(k 8 15 0x1663d5b7151666bc5c729a215ed76d8e5344dbb3a2e27691564f559c6435d5244d7626adb40d5e2cb0129f2b112588ea42a42ba8a940475216ca9a9cbbd3e8d10a76ba9edb15e5f9aeb33bc6d8b17789da5c9da0cbf59cf4a7cac5d97e6b95f134886b97f551675b53cef1529ac4d2b1b677935595673d66c6cada667b8af8086bddd272c693bd472db499aa2abd663240e4246466d0d251666dbd62a45c812af71177353462629c9eab6b3acc57b5d2b484ad9ea928db2ce7aa1c544f4a36b9ea50e4f19b792b5e50156c80a87331499995b968bfabcf5210f55f9ae7795f191435793328c9095375544af6b9434f57e53c549689aabca3b1a4eabc4f1658d2715268c4cb1a4e899f44f6c64f64e4ad3589a4489a5617eb39eb3636ab)))))
(br 144
(br 172
(k 8 14 0x23e4edf48cdbd3719b531ee8aae4a58db2ce769388aae5278ba9c55aa635d4330b678c83baac9d28d53103aaae63e206b977ccca4a8669d398f8b91737d167538c93f22b8786b0c5295a0fe4daeca3a67c94482cd2254c35532ac40966b98a8a1c5452d1cbd9131f22a81975616f63bd13334e91f176a599a5ca4f472fab7aa7335884497303456a32512e7b8bb09b5da74b1545729d97b4e50d61a4ed131a295622deb954c2e54e61c362a5ec73465153dea35d)
(br 154
(k 5 9 0x405434dd252b6b3a6ea1933575256b98666d8d27)
(k 8 16 0x28e7b975808a55d4e5c6d24456db3914e619a3512a2c2947546ea54e2a142b15454b5d0d7bb9339da4e9c847dae215876323e8aced27ae9bda89554e4579336bddcccaa2546ba57673632666157549569ae8e5a4a733b28677c9d725dc99ced271273a9635d2664ed8751292aece54a23e80d54a4aa29cccc5289cd8d27aab0d9a27ea4a97390e59998668d444062e1af996a53952666688c8aa29ca84855258755b6df449533a8aaa9c9514e55d08a2e95152b5eee24b510c34cf0b392e75db18e54e439587511176b99b55576da295535a499d44998a553ce492aea8ad7677711ae9da4e488d245cd1266a8b0eda1876d334b94289994e61db46194f3b49c99986538faaee14618c38c9de95dd54a2c6c311b539a33b49dca3acd749c6b90161db499986cd22e7291b42ae6ab4d)))
(br 156
(br 104
(k 7 11 0x5593a27572bf172a71554d52b5c8a761c346189d5c9ee5554999985555459ec5c4f55d5ca764f71213ab9beb0a30d274eecb19176126369b6bb28d7e0b95dbbc8fa6e8693abf4bc4c7b9624dd3a5154f0f)
(br 168
(k 6 11 0x5397d57aac5f94e5555eb91865ca74b3a9e576ca53d6d23e47a96fa2edde2baa7ae4a7cdcab598a753db7190bb61877ae537a7c4c538b9a793523cab599b715137599b70f)
(br 88
(k 7 12 0x122669d4c8a347b9b23653dd08f73653dc8d34529673350fa293d6285d234a18adc49e8d94f445b38b966a1e2e6bb590bf8691f2969fc35033b8712e5ca21e8f598bb77b0c528b3228da295527d0c32ae3e4d8729531f4f57e26cbf30ddf330b9ac8b94de9e0beb3c5d1543e8a224a15148f15eb99da4ea7)
(k 8 16 0x149574a914b869522a5495758a5768a2655dc2df4a4a063161a5250d599b623e6cd15534d15230e1a30b1f4f6bb5911f3def244877c7d3a8acd48f8c52ec8ba2a8fa988bcac3669f131673da28af0a32ed8aa51768d86899aa499a942face66a65560c2b28af9eaec59bdc51b157217639d145da3c9d2e4268c2515354e8bb3349d2362a59c57df49994e61d358a14f1527453946c536c348f91f9592b2cebec7cdb0309d5dbbcaea2e59cef99a9e45455c654edb2fa87abaa791f3653d4562e1fcc5618a35148f2e4ab53acc5194f44c7b9cea659ccd5586c91e55abe8aa948dc46690d5295d3950d36cb32a69ab297326c7bcac4ae2acd21a899b659a96fa44ca9a3c8fa2a89aac4ad3d8ba1e89ae444d729d02edb4a5628cd2ce2b0db890d22686df41b58a535ca8aa6ab93d4819ca869666da9722a1))))
(br 164
(br 134
(k 7 13 0xc55dcb28a562d144d9251775dbeab23169b3b31a516f253ccd4d5253945da96ca2bc81a96a329a52aed8a6344db1503712da2349b5cd355968a18799ac9339d8af14acd2ecbeace66a76a9a7c042257326e7629771a7a844d4e5a7829ccb65556764048923e87d968ac1)
(br 140
(k 7 14 0x45ede8f266ab276a7c6c59a2e77ae415e729ef6f478b33bc62a7ab2b95721873b152779b672d3e363d47bc9c99ddd5955e44536367b8244a926e353d152c518ad9b8a0429f996d96614b7d266a7d9d3b54c046c95999a8e4deea5f559728a79337a9231b4dc99aaecac12eeb6a76a7877ccc5db0c5dd3d5dbe94f2ee9da9eb32da9da9edb176efb2d4407572a467aa885cb945cbdc9dd46cad1)
(k 8 13 0xd93ad272674505cd369e1835d344b89a34fb994f3466f3d0d1758c33464e5468a5369f2d28a49d562ceaccccf7bc8ab29f712b2c16c84aede50b664a284d11b299b065a1ef5f1b25d95f5cd2371145afa6eb4c04a6a6ab8a844ddea9aa8ac10a15db467b172a229c59efb3330c61b468aac9532e69e14eb92ad179286bddd6d14ac49519ad155953e5a4ed4f2a695c5e7b1f14e6ca5a565532e5459287b97662aceadaccad9ca6889dae54559a9ca898268afe7a3045db466f0f)))
(br 168
(k 8 15 0x10f1dea9cb48fa2687cd42be262ce1f250af9aa3630c57d3c4d95e7aa9e2a14f156d89ab0ca759c0461959aea4a1729bd3e5630d3353ca7d7454f26b7976a5977ae8bb52e9f711862ee66ae8bbae537a7d944e967b6aae5ed6754c7b94eb34890260d65ca14d8daa655abc52ab2a6cb492a664de9f654edb60a72e4e63fccd5d2669712f4b15d53d7258d5953d869daeddf192025154f8d89727a48acaaba5abb8995708549573658c825a9a9f491899864daedde25b1b277195391b1655cc65ee146b113d5997ea7274596269d965a2aee1ed1)
(br 140
(k 8 16 0x2c499dc4d114b4eee2404c10eba5a86879339da4b71346cb2d1770c55cd3ee258caf589a35d14fb6af22c4c1ae891688aea0258982db182ef0c148972b31564e8b359d79b687ba1572d1b296d31abaabab90b272a945d5255c94b991334292e2cd76b794fae965d69152e842c6cb9468e552a448b96677b66e33d0d1d884ea049294eb124ed15490d574a1a76397164ed4bb78e51cb5da994386e444e86daa7151626d2746d9434ef72ceb142e58a85be8a72c4ba21ac54f49d52dc48f9eebc8ea1d67a49d3ad14894b50c7290259d575327472cdd83591027a9854290d2a54a5c5012c58a27693e1c7aa4f7953839a04a9a56b33bd0d6188143460a02a91762eeaf71a78629598f9b231563911eaacb0461a86b999343eee204ef6a462df69eacdc6ba3bc9d891b29d4b2a15a34d)
(br 172
(k 7 14 0xa93951515dafa1f3d22a4d487cf5224f4a2cd4e3711179685dc5e7a5c44dd67795566ac103ba9e4da44a7929458a8a2aa79122f719eac461a66a784cd4f448312153b9936452bc8b34353235d6720466aaab3a8703226a1acadb13253986b338a52acb0da2969a685cd55b785d2968aa9a6f179e94f4552744c86a6fa9146249826cd9e6b01)
(k 8 14 0x16729d3330c54a2f4f14f50e9659ccdaf96730cd1b9c34a79334feda53d9a137332ce66c5c59b0d4f0ba59d3b46c368b550c5b6973a287936cb352d346184dc366617d3b68cb4434a5abfa9a791358f265cd4323ea18c4bfae6d923e89bd425cbb2cca98fa26a5be9422bf4562d631774fb3cd43d4e75cc66d562e68cf46d91e55aa62fd4fb693353cb2a848d668b336d93335672e6d49555cf2666acf0d16626606a991359d436ddf4819666d8619a37352d3786d968a5b54f137c9973d4acf45a68aa9745f2858911f819b69f9a3655365a2ad5314f86afa9bea4b1aa64df2660d65d4853cf7cda676354d65be85ddcc6ddf537b3d1453e268f8b32a62ea59ade418b6d29e61a969a53cc31552169f715944694a29c6b5be9ab2c368a21aa721ac33465a5c54d53e7b69))))))))
(br 109
(br 166
(br 98
(k 7 13 0x44c9d0a78cc6c4ee930d1561864b5a5278d9f4a0a42645794f67223655d0454a7649c6539b2859282a94865a28290aed4222ebbbac8dd3ca09432713a6a70e29e369fcee92a52f2b4a924368231651efb712c489d05519c883dbca49430d54e436d13d8b94ebe913466de2449d265b95261a9bd645d94629e5a44c739430da091343e7345)
(br 158
(k 7 12 0x35cabd6d3b4650f0c380aa31322e87a269d2869390926ad150626594a58c85ceb69dc5c9dc64b8aa268c4edeab2129fa728ca4e53ca3e2d6f2829d29ea0aee2630e1ec72a2b9aaa1d4852963218635e66bcdb5631873b87d4c9c913a8a1f372a210a72d0519545220eb653d47a951c2a14e5848b8a924cd53010d7b29ca1673b33a6f4130a9ad454a2f309464a7d242a54a5550b415459b1b)
(br 163
(k 7 13 0x6bd6d55c5975eb6aaf0911b57b4487a36a28cd84b0e6bd6d55ef2c311bd7ada95d3c56ee6b18c11ae95abe86f70756889d4354546d86b1121a784094548dc4c1485518491349c89913bf8ee93abda2286ada32594e5516db092875d20ea1de446e434f61aeca5ac69f8a7c860650e4e2edde464d74ad372c6aaae2689552fe434f8da9c4e95653e8a8d9095e4aa94b212db395261b33)
(br 168
(k 6 12 0xe556d2b0813468296a6a4243468b415d96299c4c73a764292d52857956f72c4a77a90921463abaa51eef5b2c64466ce5058559e563466f1b2329c96d56e130f)
(br 153
(k 7 12 0x2829aaac6b89b35eb76f5162e8794f8dc0484aa6a2a36ef13b16f9daeed7a49015269e594e5849495944493a52461ce4eb55396da35cef50d4fa28ab97353e764da06315945d95ea11aea7d254b0d2f22fab9a5b7184ab2514a2aab0da08ab11ea2956bb156b11a258a8250a767313)
(br 173
(k 8 15 0x434aea822bda2538f55969f1913957a5a90a4f092c6256ab43566a1c5c8bc3c565a2284a513a8521a509a365396125568250ca0a42a498490a925290aaaa6a7d26ad18b95d424a4b4468a14424ea42d95554d4de1de4adce57c3486a7489a56c71df53618af3344b60e77b0c95a428ca5b3b2ae9d95e96c9d4e2830d1ee73a4f53282c74de9ebb2825253b9096539e964d51343521ab863aa713969175e61f01)
(br 123
(k 7 12 0xef296d753ca329e2cb4fc9a962af0159656b30cd5e466d969ea28d7556761a365958969eb191af2b1a33755697730f5a5ada504a0aba68d96561df41aa91923663e369f632ba5b61263490a03933353ba794f1ea57df53b68d4c3d632a48af13a86dbc86d4c579aec7c98f5282e7526fa49d17669214b4c2c267743)
(k 8 15 0x3451742454d0484a838d21e8d87b3291b52f5eb6a837921e8da1b651af5b55784a9e15e8568842aab1ba093f55ceb28a9bc3c5fc6d2641d0f17f1b3fe5c578d16bc7b5060628268c4d5340c834b889abcab428a2d04b3c2552465214d50d17e55953af2367b227574ac508a9bc94586aab41498a0afca9a374f21ad0acb2b3feac4d586688a1c248daf284b0c5fb44f621e8bc35211a319b68b6acf090c746d0f968d186de489c5eae4651ba0dbc55aaa1130d204dcaca65a28ab1f54f28309106c3293175290929455d9555102549a345428bcd15592966abb27e2ee764de969593b4ae0e19c994d50d4860620c4ad86e098452a12a2da46b95e8d1ae57a8e36a7))))))))
(br 157
(br 172
(br 82
(k 6 10 0x99a7a628e3412329e93db8854a92c54f6829121a8ca72b12667bc843be325c4e589a1f51145c2a9286884e164301)
(br 70
(k 7 12 0x1672cc779ae2b45a8110f44cca44e2aaba3c6b91743d1347dbc5460e77a268086555c91456a6b7a744053d8ba12878a0abcd789d148ca4250d5b287515d9ee504a29eb519eb1cadaa243d139ecdc8c8afa0a422bdee43cb1c54f7ad909486030d)
(k 8 17 0x28aa94244e9465690456912629c47ba2ac10e5316b68ac849eb4486a4229d1e2ad0a242af4498256c04a0a4235d13d5b1ab79216acaaa878d5bdee485576acaae3462dbe02206a75cca4a4ad73bd4f055d9d55d59cb139987298b1949492a1a49552689cb41202939ee77c8462d26b61ca77c64c294fb89a272c4d0fa8df4479ee7789d6b98e2ad46599012bb15578b7ccd253455a0ac7131576244d14049ba86f741cef40d4e454c522ac11cb5114e7a98aaac04aab448a2449d10a489014eabc5793abb13aa720268ab4d21ae57d4c939caa9ade9d2b680c34c76189bc5c8f43cf7139b6922abbbc4dabc2bca386a6ea7589d48ca263de1a4251928b41c890744d194e56226719425824ccf721f3d68868b0b1343d19a890d4651343e0365)))
(br 160
(br 82
(k 7 12 0x226b7a74c751489cdc62a02998e528def0d26ea49499ea9f1b2365d98a316b6516024852746dee43513237499993746e7a2d28a26d37ad886a926740c9b9989b4de7a7bc5c28d8a2a6022bca37b89d2931b1470d99a64a895b5458a2a60256d2b4ddee4dc629671b9e91b26ca72cc54c4e66ab)
(br 70
(k 7 12 0xa2a9daf1b0a757c0cb3a6e6b8bb63c4c1778b63a6e86c1cef236908a78aa4ef713d6a5226684899b15aa8549a3134368a4f55b92951728a314e56b1dea2d145244cd3d62a5560246caeafb0d9987adbd1b31e7a50def1708dccd4e809ee2453a99)
(br 190
(k 7 12 0x4dd97356932876f24e81a3683a9c50d22a299abb212a29458aadec50499dce5b99374ad4f51a86f715eb4a0e898af20ca350dee213635bd575d96d2df0962d6c909ca46e32233714855d397623dcbb56dd6b7a875119a456ca7a951aa96d62895aa68b01176619ce819675990d6b8f5394f7ad9de2feaf18257b5e2733)
(k 8 15 0x20345394c51ca62da47ad247298b5d28aaeb12b6d54ad8af5d94e14f173dd0318a7ba3ede2ed6f639495b499aaf558691540d57227519b86b9ca62dd486a069f8e5b8a93558d9252aab6c34e52a68a5d07d18a72a456d424cd86913a2883c551944e6e454a8a2abb3dd8e14661b5cb33bd132934f8d8c70d189d148aa273712d455ee81a262eddf0d113b9a329e949a7c6c7e0f53362a89cdd451ee8a98b0d18a4f54f48a8a8499b1b4c8899de81e2c89cdc3462745226819ee77c349baaaa4891424cd9ec6d5765))))
(br 184
(k 8 16 0x18b2b142b28623c88d595830d1ea66ad211b0da2d542e64d9a30d28aa9c3edaab94f2d1464e9762356529552608a753cd1b4cf45cd6750d333dc53922c5a282cea1a94c5c2a4b655a65b0909129d6d968cd29452aa455a36919ec64878a78a94f29e7a8496d5152d21f3d68868933399035346c68a66ab31e33512ca29e665457662a4a2ec3dc9d2ed22b689b53ccc3cb161a22f3354499a2e68c3c2ed22394a553c6e7b492268c9ee45c9929cb9aced18a915146c5aa6b7b1468abaa7aeeb63449b53d193bcada9f13998a491f53226ab274c7a8ce4adb16a9ad229f334555bae8a14667253d43466a321)
(br 190
(k 7 10 0x119213691227ba663beb721093a1f5b5d921436024058a404c1345251af210c54890153adb0d99d244ea2a7b9422273358a42245453dc89ccda3390dcad36d515a284850a92a55d4e59092b4545d98a9115663db4a78c96d1c58f23289a967351)
(k 8 14 0xadc84ad9557ba7ad12ab010d19c96354c83212a37ba0218b6d55462d26b6304d14650128b499e90953d21395492aad1a89749c939525ee3956916990a735d55462d26b655602284c1345014643452260d267a2aad1396a275202ad9494e5ee425494667a24ca72ec8ae3c84dd489d6ea222b5b3dd3d2ab018b9553dd154053d544ea0d15393b3d146f7405328d27257549ada7a4f5498093d25a9e9249d29345a8a946167a28722609a2614c1346d228a9eda6026463246c7b95d62c345761e8dcf4c8a3683a4a4cd9186a8446e7a5b666c1404d1a483d54568c54959094cf0a7287aa06922ada319a89132c4a99566393b51156a2b467365)))))
(br 85
(br 154
(k 7 15 0x89a1a8d94e44c89dc577473dc898d75161b332ae83a26284af8dcf4aba0617ccd57c547a8a74acfa4cd4a50d2ba2889bd4a516754e268bd16f21f4f513f89a94bf94745a0857924c1acc042bd3d4cc96aee268a93d8d9334560244d1b68d4415999dce26436b626713436aa4555195ce428b014f62e49e1a8dd24969635652d55dae66a4f21)
(br 160
(br 175
(k 7 12 0x1554553d1ca7a924819eb6728acd49455d49629ca334a1224ad7aa4a26e4495af539486a6f2522eb4928f7578a71a2891a272ac5ea395259693744eae1ea93acd43a49454cd51406065d095a8d7350e0e435ee77a062cebb56d375150d898ef44d2b8dd942373756d51628a95250d8095b4ddee436665ad514de7aa5)
(br 184
(k 7 12 0xe54945095af525aa4a065dc81d8d09b78a1639255561a5563618b134ad25a29748994246d131ee8ddcd5e2a31324b45818baaaaa298b13496aea4915545eb7d23258d0389a2a27b132278b63ade42462c4e1a2cebfad313a29133351519a8539637650b2a8aa95250d808549f4a150d76464a8cadee28b2d524a16288dc3543464bfc4e6646e7aa5)
(k 8 16 0x226a1abd033d4aa9ea4f555d49245f227673352515e2858a7287d3364a284892b5ea4f4af40cc518a53c94e515af522eb48991346d735785b599a8aaa81344e57a90d46c86c4eae515259690d46e9231ca8afd0729e065d115435ee147438390d778a2d9d2b0a934533a2cfc99c36264943eaaaa1c4c89c36064dcef4ac4352b5da67138dd948d889a36af2268dcb50354a927295b20701142f74ce1a5d52531642a528a7a839ea4922fa4a5547d5b4f5516ce3d5456684495af527b2539496942c50892b5ea9298a729175a15e7ac5462a8b010ee2fca7d5afe939cb331de95bdefa4b50350d4b1ea57a5b5b0d1395ea81d5486a2644e7b571ea62d24ba31451553012fe939cb333dc8d9369bcf54b17)))
(br 172
(k 8 17 0x26653ce499c8499a2ac1266d1199425ea81a930122a6093d809a24b503a895740c90aa2c511256c94a8b94f516eb44cdae66a2644c89dcd5e48539546064e50d49537ab9517a921436937d0f75693a48848c653921b014c9012031749489ccca62bd2d55cf58488f0ecb31dcfa4054e495553d5a22149d2b48ca1290d44aaa2ac118a486ab011eaaab448a27438a14608a7809a2890e596a0642a44ae2444295b2130499a1253c04d134849626af273034b4f5589d48a86ba4f0718258aa2f725aa8bbe324061a3450124a99d46276504667b9148919a890d808f75453315e81c0642a5)
(br 178
(k 7 13 0x5e496a7aa728ad10932ecc54ce2649d1b9e881284c13464a41d2518a999771318268c9e5b0912253927a38d14cea6a18b1344c1928a5236759ae89a4cb8a0285236af9ec64495136892584889a4489a944890a57c2499bd633512362eeb6b5cf549e3249d4586d242faaacce264cc5da66712c4d114a7ad4632544a2b44a74ce2b39)
(br 190
(k 7 11 0x2ee84a4f2124e4cd9a48603552e2b4913496134519aa2a26508999a3134ad37ab8f751d335794551d3381ce448539516061124894f15515ea25739486af51316b696d6b98b5dd9a7aa8a56c60cce4f49)
(k 8 16 0x4849eb44a4aab012928098268aa3ad2aa284d1465019e8a13068a15286a852134672404c5a48a734509a89749690913c7757927a4a06284d1545ea0ff013149eaecf729c9646c8ddcc72d8c3689e731557ba0262acca32aaa8c4c66c0eee454aac04aab4466d44c122925344b328c84dcc68c4c53c0cae4855119b3958856a8451eea92a2b21404c1344d27512251e425253d8091b19b21a8a94ab98a72a4a4f5ea2143d4ff1519a89a8a84aec8ba1299bdca4b1440d2250a9ca8a32909459cac4ba4647d2443e95545522d72323e9231322a7b94ef51eaaab3496c246b99a284ad7a9198989d8495c4cca734509488cd5690a3ad134253a692ae66939899eab13a90d5153d28b094648d945869424cd23492669e93a31533389433929272d44316ba55ea29cc854b71))))))
(br 76
(br 139
(k 7 11 0x1434ad1b1a246e829d13a9ba7ac512b4991b5156652686f718a53850ce54124f49869794f4a0a24c5a2a3621b41424a0ce53b3328a7a8f54889b29d9a1c4d1506731514242b0e688854e85287efe275492834509d52cd4c2292a291547a6eaf3045694e16c7357a74ee44c9d14ac746d375167a2bcc128aa92751b01)
(br 184
(k 8 16 0x24b4554c81a2677c3477a9f1b0d718493a2aa624d8e54cc78c847a953512623c73528c742d161e1d43ca961a2a4c12bd0f0d63ab5c3fb1e37012562b44ad6681122506de8f15f0d14ac78c95b5150726a4293352b5ca2cae1e292d73bcb59a2a0cac8ca834f8dbdc434c78ca4a1af7727b631519ed14a0a329ed3d098da9c40cef8687525aa52142355e7797f3315e96cf62624454682a54263627b132669eafd2b87a7443d132268f11359a06a621e81a8e1a22648aae95c3e8a44d0f4eb147a84b97d7d43c579d67ad9e8a306b22cb452daa2b46a209d89a7aa8de466ad6999c4b69eaa2b467244c9156457926cd236f58c831e2692d14f53368315)
(br 175
(k 7 13 0x1131a30f232a721e8689739e3621b414e53a2831b53ccc56d431035314b0d31e3218268c364e465072ce1e53cef167378dbdc8c9194f6929c9420a58ca12a2d9484a8b7d566a24dd0d1de7baa250c6e82c518228a7a97c7ad9d253368244ccd56545a8c54a4aa29eaaa464aade549546ca516fa1843dd5e639dc959498ddfd3d28a8da08a4d1486a1ea59a846c4c7a90b1514a59c3eb301)
(br 220
(k 8 15 0x27a86d24a8c24a89a24b4a798268d244551e315158dd452230472d46127ac64509a3391ea5468a84c047b9194e5499e93d50982525a22454533509a885d67aa8c26038913a46539629ee425824e54212339688316328aa44cd514a7a8b09a8884d16037d18a515ee43e7a5d515394c88e3094e6a209babcea84a8af7455821eaf74cd3d68842a8b0f1831580d64ac88da1a87bdd332a33da4887ccd159c88aa92a8d148ad660335)
(k 8 13 0xa9a371910f9ed24496929ca84a4a32c113aa2a32a4b442751b5158a9990931d0f46dee5162b510a551509a8a9240cb9c544354b2d52555bcc0429cc59ca9260862cf4a4bdf2251519525a228ad132250c26a2292b6cb4ba9a3619a2c38bac6e9f3d14a84d455580e244e6667b93950982525a226662c6466a8b15a894922b45556037d232ada664650f7ba7a0ea93a1ef7455820dac59df6526e63b9d2d28b094e6a24cc93bdda2182f744c29f0ebca671521299c3e035913321af7a4887ccd159c82754b795650d28a6bc3cacc560335)))))
(br 139
(br 153
(k 7 12 0x1190ba59d7f39a72b3186a71865393d2355ed726a9cc4c849ae4e53550dde4e62635c2bdae53cf513b7a74529395095d50c5b513a0a73555793515566d06ae5065a143275b6930d20673af223460cf6b20a59ed661243435ca980a1b55a0a7259d7d4d559a4d1459e931b)
(k 8 14 0x121232294c586d24ac90da4d54529575250946afa23d09acd1431d372e2a4952a5ba9a3214b6acfa129eb3a6f795be8a2ed8a1dc8d2a6ab410bba5a7e43d454fca2d2ef252d2b44edf35296525de2977331b632362c4c5a2ace9e14559e5c59dbe565249d31abcb1d45a1bdc579594d463d065a29f41ab84eb0d43a494152430cd7a5a7e53eaf352929aa83558088314a47acd437b9492930d2de86a753762d6c58d9ab6943ac9692cf715668a5666a2de9d286c71af379082eec73709d81d9c26e91334f5b1aee31d732bcf5acd6c7ad0e8218e4ecaca0cde73152b68d94f2da499072b1426baaab7a6f5bb9959274479aeaa89750b1d2b292a0c6d86424a4a831b18995d148dcdd66554b9d655727450559ab9414e976c74dcacd16261eb591eab9b1e873d))
(br 175
(br 58
(k 8 19 0x2a3073bd132ba99a4a46513a7a127315a651425195a465628122684a7443d134788f409094edbc96aaaa4c6caea72aaa930d242a8a929ca12c724ebca9eaea12928a8c1cef44d1e284ad28d02495154e88121e89a3c72a2a9db7949556363dd15272a4aa33d27aaac058e4e54986866aba7d29c57a267ab45259be243065a434c7928a721f3d556025bd37286a596260a032d496324552d2363466f19a889ba37192030da48712c4a121351346736524a40d01aa9152ca4ddeb19a888cc04c5a494f49c75a4f6d294cd426737d242242a58090f4367249e933521e899035249ea276f4e8a5a86f7454a4c061a5254b50ceb3dd0f40d8e2e75b50d0344e6f59)
(br 40
(k 8 13 0x2ecc540462c243f9eeadd3d252aad113968a425560257551d69148094554612544fa92a945258a92951729ea28c8f244809ee5898aa12e8a2d453d2428caa29cccca2c244ec94ada6655ea27d52dc4aaa8a456724550355ea231501a4df44068a345259ba1a31c92cdd0dd6893a1a4f1cb5745463a6e86eb45a394af2a30355cf5526fa405330ca48aaf090caabc94389f54b5921a17701998a7c05493ea4a1f5a335)
(k 8 13 0x11543d130d749e429c9398488abad0949d13b7a747ba4e35e1e5455930d4f2a2d117f49e665dd06262de5dc4d2584d14ad9395062a52c57d0dee5ccb8a428ca832d55c5fc0e666ac73a9281dfc81da6030d07321e9328e5624ec324ca3ad89330ca3a5853bde8681b1ca296784a9e59ca739cf731efe5247bd3ca8a2b67b49333ddca2cd2b518a744e4f1b12e5f8f746d663dd4644d89227792377f378b1314a8d74fa40cf756e9e9295b41c499671b53849c4da337)))
(br 58
(k 8 18 0x83c651543c84c4c48a66379a2839de90a4a62d6d58d59879078a8972bcbb8986f20e6bb0c5197657c242b4b18ca1259266849b481c8489b94e6244c1226bb19a48936b116260a8ca119aad40d4c968e5499365390743ccd35c5965b09519133dd5e4b4cd2bc2be7313588bb28c24632a4d9489b94a4c949ccd54a2ece5122338b1478e2af212a34691350c3489a1e44e2a8486bc3d092129cc4ede1af0f27313456a6136af29c8999c77a268f28e1a9d14ea790f436929c8a72a240e8f4f908bb84b1c968d19e93d27ad1a894f908344a748cf4baa2ab2d46321a2f521a9ed3e922ca90d46131b)
(k 7 14 0x133345253d4e514650952c527426c8f5890a215522ed15488f7404b1315425d0e5899ee8da1e575551cb395147b95589a36af286e64e60622b3948525396ae7a9254e50da4df48daa220e024e9762758a46e7a43d131af0d46c86850a3d2240ccaab9844e8d78694f8d94e663149d9293951448b9c48a56af2a672d5cf52732d84846d7685274faa508f22a9d46c9ca930d99921524fa929a335))))))))
(br 115
(br 129
(k 8 14 0xa7d3486d5445517a7cd52d2ca2966aaaa9a2fab2a64a7a6e875368b792caaaa9a96da48a89d3049dac64a5c66a30ceb4ed4d5149bcd603590a7a8aacc5603511426098a53d0f99aa25153b285712e250b154724f018694549cd94cd475466a24f013055196d244ad8626ebb24e9e4ed4e5c4b68af4dd5348d75352762bd5331e9f598a9592c6b6a76acb0c5666e63d3c53d5943a9a9da9ea224ebeaa69d2e6660b931d53a7dc431e9f4da3c844e9215c853d864ed5f1529e53d4f47869217794559551958b15466f3922a92a4e59d43b794745d156396724b15a28a2c0525162a3c845799a2a677159b9452cf2d1866695f15183a7933478689dcde3741)
(br 141
(k 8 14 0x54afcc72bc63d8d531022fd533323e9b95e5ba4c08525ece1fc97a9c7c4f6ce8fab6a74adca2431f22ea7141b1a8b2b408a48762747f41c7d8ec323e45d4e54541668c1544aaa6f41a295b2a22fe8b1f4dc50aa2a0cf6125453d15324506ae98625ca999c7d3727a8b96330ca4ccecea79d8a9afe4ebb13fa09024ec9ec2519505ca264a0afd376390921a8ca6f634ee4229d3313b53c649ec246b97b31e6f4148552a323284a828b8bb77951908a0b6484a8a93a76bb4558e28453c6429ec6264874ed06499474117709485529b)
(br 93
(br 153
(k 7 10 0x14f12784bbc8f90959a048fa1e4250fafa9a29450b94b8b14a4d55358b8a73bc87acd2114952aab179dae44ec9da9b1f49dca4253b49c42ae55377839a724499c858b9274ec8ba9a9ddf55354a7439553496128aa1e524a4a87850a7accf493afe2f45)
(br 157
(k 8 15 0x27aef31c95ae62a4c74dd8c2354e23481509360ce5bc353a4ad1f3be8a424a8ce4a8d25215c87722e93a1ea4a6d8ec315e4391730c872dcee9b8c38f9de4acef484938e67731ca94dd4c778ef3d9824291fb78959df831eeb7a4f732b6b38e64074e59edf6386886cac5bec6436e71f3be8a45d2b1b486a2e7729290a05722748f9dea12a49b63880c5c93a6c38ab652c7c8fa7aa8bbea683292aca821064d94f174ac53c8502107172832b29dca20c9729d6349dde16243a0c9b29d523bc509528321e9b63d0c20ea6368b1c7db759d533b892a327754dca13a5c9dc7294b533dd27908a7a828326ca75487720c9b63a8c8a92529ca28651ec9129d07098f841c24abac719778734e49ca02526825d484489524053d5294ea19014da1c2e4de19d0eb18b8a1c64ada869b24a84a83734f64e29cba95f095761eb3)
(k 8 13 0x19360d5f1671716661b0653484a93175c89330ca34ea6f5b20e4db0651937599874b232405196389d2e4c790a6a10659d3d074644d967378bd8c598b326e2e93d4ca9902549276383ea82a7c651f49d6645c43a4219c7f29e2e81394419170ff274db1cb9a0ea7a7aef61d0c5264aa095d504a4a831722ea0b36da26f4118e465724e541296711ee1ac322e53a82cdb1863dc55f21cb298b4d2b68fc5cb8a42a0c34668a92cd5e61c546195f01a783dd1f4f5424d5625a602a48f7a0c5ca8a922c6721ef0da0a1cb491f9caa2a0d368b2b)))
(br 89
(k 8 16 0x92a7b73b7ab727080d253db9c3c87abc315514898247d016391f4b95e20258d6e4f432a69f88f4c8faa08a4a666e5754954e9e53e862662a4dc9bd3e424655b1254deb6c526f150b1a9949ada773d8b86296319484adc564e122c324d3b1424ca2a8094f29f6b52cc68aaacd8d26c729229e9ea4e122b6932c632b9117b196350eb29dcdc526969da87458fbac24dd6a58f60f258c5c6095f499d8eb4ed4b1d6364c520290a72a8ac676a5a3cad8a7a5ca39da9649dd681a98a593d9dc5ca4a970f0d9aca72a0c568a14623f514ca771914dada76a5c3c4792e57c5d73330c52c63230d252662a5051514ea0a9f1929f217b94d4f569525190a17ba7b392b67ba7b418b8a58fa8b932c71d663a96978f8a708da2a7ab4a32a493b9cc5c8ca9254ea35d4961f2b)
(k 8 15 0x5ac93a2e4251772d6c909ca77d2c5261e4b8e63b9de24e9d13f5894a53b348aa028f8da47d013ba8ca7abe1a47e4222e87a9d1f729150a16c85690d3b1f63ceca596352c58c9d3f0b9a5c5c93c850249dde2f67b2c693d6c93ced4b7289b1b33d1274d907012971f63d0c2971f45d8e394c78793f43ca291fa7d2d2e13f36c34c757cac4e847c7d4a5889d4ac831378ba3d5e2949d5f9464950911f195b8126915cb0c5297e5189d5bb94ee287194f49394f90c04126a54c93a2028350d5a20c529729350c7c6192626cad2bcbfa9c558e0a38c848ae4a18b8a32e4a190b0c4ae321435f2564793a9b9d53b90adc4d97250c83568b9106ad50b1d022fd3350c5157e5796350d8e8314320d8e5796e7b08f5796e23ca163a4c4e97e6391757a6ca2a8d52eb)))))
(br 129
(k 8 13 0x2762a24d454dd662cc9b4551f55a5c3596652c41c8539558b399a2a9f29a2e42f906ab9c87720cb92744ee0e9253c55a6f3913b418a890a92b915d41936ab27666af1414d6de2735520e7ad3e2a09daa8bfb3c1c13e9d9cc4e66159a7d54296cea7c8415f4fa28af558ad4ed04a295555cd6025149d2ec8094d90953a48af2745793f639caac2ac9d4f855a7d4e274ab4bd2e3ec32aa42959529271378324e556ff6f9a89ad8d1b2c6a2a962366961c9d30eaca1c9c53e8b69a094f515352bb211432cc9790d6453dc13094f50ed22cc9b9eb551eb4346d05398a95926b493068a92718369bcadf414e5b21b3592c65754db685ca7eb22ee9f210a7ac92db6a8aa7d242be42688a550ce63ec7)
(br 123
(br 93
(k 7 13 0x17fa9d24598a2ace961dcb311283b1c7cb1949a9d6c31d66c1ac6a9d3c20ec62449320ea65253d77841d8d53ad82e5078310753a7cecad9632ce9f1b29e3b9de1419da9283c188faae4250124c872dcab9da0ec60a59ca033b20357526a62bc2a90a8718242a4ca4a7d672b101485495067743)
(k 8 13 0xa796395a0c399261ac9353d1e1cc9395adc4ba661ac3592f2b23d264e5334ed5b53c5270649cad06af13da29494f6a64f4c718ea2d2c5ca8b638f95f31d4528a63d2d6325b53a784895e66ae55321c8ca7ab7ad94b15ba993da2baca9a8a5cade6628aa7d24199274148636292b912243877245264f955a70fe41926126529550ec72820a4a0974aa42563b998ab795acc14c93a9ac64f4505574b632a492d55e7b5b5994b56c90a72485194994d4d54559d8e3e14c930a649a3c832faa288f23e97ad96eb3998516929eace361264250624d4e1fd66c71425fc84972ef29ce62bcef29d26505092e4af4196359ade56ab))
(br 117
(br 138
(k 6 9 0x2c75926f5553cba8bec7d4faccec56676af0b92ad37b18b931c9718e4aeaf5f18683a7aab4dd5f3920e9e9632ce6e53eae4953729f5726f3b57975123632b648abdeb41)
(br 153
(k 7 13 0x972cc5ca8aaf12eab15e5157d4d5568912e2729727d6627c9b6b94b25d6e61c89d7c975791f13c2dd2f13335569323ea4aae9d8e5142a5242a4d55355c847974cd44caa94a9ac7d5625a60d256756ea647d3d5268abb292aca9a4e54950953536424854917255ce6e220e89a7aab46d45a0b142ae3e2a7598c855d8caf9c84b93e57aad1b51682b10794b5574ece65653510268d05121e490a826b2c53e9d)
(br 158
(k 7 14 0x72decea2eb22a13044e976d1564689834d1a22c4d1ac8c5a68972ed3f576e319256256a793f714e98330ca2ab69da56b354d7662d24a4942395915654d5894d565a24b6e3390ababa5a46d8330d134e93b1572d58859c6d8b41)
(k 8 14 0x5b491aca1231e832d26e8ca1259d552ceb2a0ceca68aba0d5c47b065992b53d864b6a74926e5654d5065a4249badf419d909136a7d06ae2248dd3e92c528aa6856aae7222654982c711e23c77b193989aec17c75af86b2752e9babc2c722448ad9ca26ab49824c7727d724793aaf0de43aec4098258e4227d42c729aa58ad90a129c93989aad06464689229094339172a2d3c23ef29f10e4faecaca9e4e54f27ec65b5833bc9727e9653eb6959fc90922c51194fac56614a8313a40b1aacd7c314b19caac4b93b2b1454192e55cec6469a6469257e9f5b17dc8a7253d396392e5e49d4fd2d871f))))
(br 107
(k 8 13 0x22a264916c94e7309b5b9270f09b86972af11f1732ae83154f58e524a6cf61e43ca59567321ec114b2ace687a76662ad2743cbd91f55b1e86c30c315e6bad89b966af9d92d28ad909d39c9c56db29ea3ec726a2249f9e8e2509224f682af55c4c6188113984a84a4b049ed058e27a8aacc4254248a82ab57cac4ae92a0933212a0cf54e4f49ea9d418093d515418a8832cc5cd0659aa73d14e2a53b3328315315362832722b772036328284a76b1a0c808a79ea2ab32029ed4c27502598a0c34f52833d54ccd562cc81102c108340a7420eb623c8353b1d871b)
(k 8 17 0x3650126c9da26ab0a0c553d9d89b2ae860e76f5ed6395b0c6ca86282d95265656c4ec54bdcf676bb0bb5585d95749506362c6a69579cab21674b107639d8d1a1861ce53595aee3e4ac9da56a1953abaed270bb182b3a4a831b9e8a1819e6f3b4aec6a58505573b4aeaebb13b5d9872717649aa652521505671bad8b7113ab8a596846d2f3b1723344c2373b52a0c2b73b538fe479ccde44c898b6a5cec52d2d9de4d0713b89a5d3e23646cd239c24cd5b8a293a5cc4c731064bced26bb2921bc8352c979da5a55cb72fe2620c972fc84ade369b09f13aa2aa68357cc2a923294968a324dd2d762945ca8aa724c9098250a74e656c669824ed2c4ea6cfec318a9aafe9391a4ed7d5349cd66a61434912258943395068a4b4cd5c8a0cec9b8dace66ef)))))))))
(br 154
(br 109
(br 164
(br 138
(k 8 13 0x13743449d5f4126ed115a4693757d3a67446eb6826893330d8250c4ed8c45ec6c31ae27d3661ceca09a3272a8d130475a4e652b46ba76a092760a749d8c193a34d38118623cab4dcc0aee93e650d608bacf44c91a60cde82cd0a74cc8259c9b3acc33c83b9571719a991ae8b9ce93cccc360855cac5693b376892b4dea34522e838e7c3a1eafb3230cf235cc341cbc9333d608a930683591665391245c3ab5ee643d1749d3635cc349d7e24f0d27693c6c54d4e0e26687a0e8f13e49f16ab2971b10747967539e8c31568d89da2b5ca2a3655acc60b0343958afc5c9928a93a9c8bb055128659b44275d666d066e91)
(br 135
(k 7 15 0x5f95e9129477aca9eaa215a52942ef04fafcaf4894260c344894b3d1432b4eccc4b9529c9336b92b66bdc4893b68945a8b3c9b945334c3143273d90d1949d60946276af20ec347aec4cd4bd7933ccaae28d3751d3354e5a15f4530c4ecee5701)
(br 134
(k 6 12 0x24ef71275d99f5b0fa5294248ae260a8347061c5d2746d2249d8249d42a0ccc28f1746ee22ce66ccf0230ccd53c6765a91a093360de458d458d891284c193d945dd4117ec399aae30e964de5b01)
(k 8 16 0x2aea6519765059e28cc39ec9c9987bddcb7b1741558f733e8a63a6e23c9397747282cf256f718673856a8657334e89da254f0c76ba7661d2c1976f47957330c363d5c4b8bb25d612aeee1ddce32d4f61d16022acc718f5713a5598e3066f4b13a5cc32ee6a0a76c22df4155cce7b170cd1f465225074898954da2a09275159e49cf72eccfa3877e054599877c9cd7282af14e5dd1c93a76a2b3c75a8a9dccd3a245795ad411ee49d7747052c9e8248b3ca3cceca34459d3aeb122689d78b0e654adea5891345ea7582ad4f6f6694761d8c12260d8cc36b8d1b394245d672718e35c99a3ede779375799f3b9e8c334461a6668e04c0bac81a967a96b5e533669d661d8c4dd7667d1468a6661ceea31b))))
(br 156
(br 138
(k 6 8 0x1e73356c4eeb7072668193b83d0c99aa6b395350e0e35d431a36756e8e564cd9fc4c5c581488a7588f72458168981336a32b)
(k 8 15 0x2ac51a752113a588cb4ef06ad93b968b12acb393c34868b3959894af06bcc5c60d6595c3c2bcc1cad2786a0e4b61e49c3be4f0d40c77a4f13adaec8baf2133130b19da971743ede1419f868d9e4f1309d92c3eca21b271de31e7e938b3a7c4eb6cf04ec960e4946199b438b89dc5d2d2d268c9e1a53d25878d15a57343c5798f4111e504c0de4d12853a50556b12069dae6b4a1e48527a0aee274704ecae2e2e7634ed250af7b9af2b04e96381336aa606fb27868b1acab3d1d455354f2b228e8bace8f285de6784ed1daf73162478a15645d97e914e9575515e13eab939de2756558d67a3d062659d4f0a152ab32528ea6a8a2bd1e1769134432d3b47ac4a14ec4c578a1244a54ecae1f3328e31d2d2c4a7a8ebb0ef4e957338991324a8f2b24ad4a9d31e1f51))
(br 144
(br 138
(k 7 11 0x8f0914789d2ac9db1dae59cf45598e2b2c72eea0aadae3dd0141d13479675b19aa996f54d3a5049f54d562bd3b63d0c6b966404d111e6bea4d21546d14e75282b4a74b11a253ab459a37022ccaeb02410a76b8a747a24d148853e159b37)
(br 128
(br 172
(k 6 11 0x53cb7956a998f731aeb7883a5cbb5bd1e5598f5f52c60d5729e7614e9d295af371033ab2626e5593c7b29d1755)
(k 8 17 0x1424688d39cdc28d42c718e53ea69b8a7a6e4f17e61b794f4dce629d2e9d0a34e91a569434f55d0f755229433282853ba7dbc4ed4caacdc30e9e89b1cab811125c54222c755c5894e8478d51a274ad13a5691a7518e5527a469949b8a96b8899d4654794389156539525095a46ee7024ec156cb1ed3ad71ae7b9e6838651ee268f0ad63a6ea1d49a453c50aa2573ccccb13614e907a99519b8a163839cdc8f2acc7077579565894e9d3a9530f29d2359926f891e6c981a4511e7736145b235557444d448a0e7370c2a9a6e9d31caa1ec9f2748d2c46512e751163a96353f3253f2355137458eac8b137515663dc463d477a14e9d096a991a1d59322eaaae9145515246997021ae9d2acc71af37d49f41f69e35cbb9633b8b854946a1a748ba268f2ae664ed4e2869d226c723d86a5))
(br 158
(k 7 14 0x13b29e33491296776f13b3492235d4a6045cf2e49a44a5b7a742e777505ae9daac798bb59cdc4ec83c18a7b98abd3d8653d3ba1b1c29491578f75082452e54abdd614154d53575cce73acb9aaecd30ec61ae5d4f32951f6f33c52ae62c66eaf1aea1966ef9dc6caa9ae554d75794226661a8268abc639caa1c09730ca72e05962bd332ecc79dc4ca78a79ca52a8702658c36046bddca9d3dcf07)
(br 168
(k 6 9 0x34676575d666cdc53cb12ee6f030d7bb93faca9f0713e5f95e778d16788f46cab998bba0e9b98f7329f2d4ed7713)
(k 8 14 0x17b18f4f13731e9e244a5adaec5d94f332b6998f6a9b3c83bdc8da068395556c5598f4767881d6c5049f5598e8dd1d7646cab999077b85793f03494ef41ccea86aa9891ed4154eb6bb28254eb618e7b27e8ecf22677ccc77a0ef7daa2446e4a53cd79ba0e27d4f14f89a4e619a4a1a9489a445093b333036a4fa40d2d4eeb250d4a44d235b5d864e9e754ec9da06528ef48d6c29ed7c094a48d1d9e41dee25cbf33c579432718649d3ed7050a34c327e268dbbc2af536b8d739d4214b7d2ae268dc96669d286ceb0a49eaa15e9fc4d1b093b2d4f27667a7e269d15589a861f4cd92aac2ec539971b40e76a7943555d65055589cde8e2773729e93c1c9bc0c4e93b4795713ad98516f8ba8e67a4f5522627d3a8dbbc5c6372599829e773741deeb1)))))
(br 160
(br 138
(k 8 13 0x1070d731e8e23c61b5e7e4fccbb3c4c35e2e9993386a0e51d0789d6c1ae93ab848c6d5365899aa78124e8dd5d5e45d5f73cf4578d78192773aae35d273ac8b93f55ea4d231caf49ceb15a3053ad7c0957344608da4693226cd154894899016bace59a1a411d6b1a283293ba9082e0913891666bcf50d1d66b96b048e754553baa7b79488912645aee63055b7922eab9ce49d1357cf59b371ae61a2619f13116d73360644c691af81117bca45591819eb355e564c344d9743)
(br 134
(k 6 10 0x12d4ac4de9e4ac95d3d4a4adae4ad9af72ae96a57012c64ad17a2a9e89d1c35ccd28f458d868abcb10fa990614e89d4ca965acf236336c645cefa28bfdccef2ca8199a5dd1e2733)
(br 137
(k 8 16 0x15f1b54426d5a40d562cc9fa4e81aad9a46d3f24cb28ad4ec0d2d5493f53c9fd7c44d1d5b4f454e365549f559c493b448ba5a93a455e14fb5aef6551d3d1565498446d27579527163b3c639454ad2d4b9634b606295635152b19e6393f83a9e52cb553011375f9de57ae23bc77a4e3faf9375162e27e5564f4754493cf5562a496a7496a4e8dabd9eb112ba89474ae8a51e4e2bc2966f514f42bcbfb2d1e362a467a74a596aec6ba4e67896c5ccf478a11af472ab271973f5593f56c67d9c56ed6d71de93ace8a5e449d9e9d22e4c99e8f11e4ca8e9fa4eabbe865d1e3733)
(k 8 15 0xcf1d6972a4b19d75d2ec60666a5957aa8abcf69e80dbc589de9583291e18abcbb1aea980d14928b1958d7a185894a50bd493d5cbf99f8b19e194a52b6ce2bd9a50dbe7a2ecb1abd4535e02ab19e32e8e50c57b2c9b958cb95b67285612ae7a256b3943452b2a2b0cb3a9451552a5b5e029d17b32eba404cfa2a7f3712bbf91e29cbf2ab4fab8abab23dec66b2af55a1b1c4f58e51dd629e9d31d8633dae2a74b4fc63aa751929534f4a9b3e4f072ae264aba393d4e95328cb37b82467a9babc3893748b2d2d6792b99854cf5332669d13765a5a27a4ecdd5ecf15e65aaef727ac3125449375699915f815cd5739e7a95b36c658457cdcb29967395f552aa9bb3c2bcbf95d1c2cd5e6589294aaf50cf64e286af27457947afa2e4b556b12873375947544a393f3aea23dd47b0951bccde8b1b))))
(br 168
(k 7 12 0x6399f4f4ad331762742ccfa52ebca7e6499a9f8355e5a177454dca7a8ac7176a5a76570f1165396756eb2264c329e8b1517613abb96867a74ab999079285d95a1fd6f2ed3b2d169a293b2b8793b6043dd1e448af508f72fd1af50b3a99864e9133d4531fd1a910508f73a4aee23f8b154d567d2cea395751e5615ebb9bd16364ec9de044ea444ae1e56d162ad1)
(br 138
(k 7 13 0x9d31ce48addf50dd49a4a3b166b98b2ce564acd73ad13b3d14638c7a3937aba86a9863d1d5350caa4f4bb2aca72c49eae29d2b4569768d34855f1659cac39f53671af430ebafaceb2aaf37a2e0454c9fea4d2c089fd6c2644a3acf337a2de454c73abe8f35cb39e8d73ad13b3857ced7357d4bad9034ed7352e8759)
(br 149
(k 7 10 0x53d3b2d6b3adf450f3a2c3430e9e30c51932a5a286194b459dc3c96ac6999172fcc7a2c4ca59564ecc34e8c36394515f4f4ee1a31e2652c5794628f163049928ecf45165a7b1c57a26528c128d369d87dc46193b30e1a58c99aca5294d61d1486b1659cee1e4b463d15634ce2761)
(br 150
(k 7 11 0xf7bccdc2bca57bccc67aa612e5dc1ca9b1c4c8c7a7b3f0615b8399f4fcc84ec1cf7130a3a7aa62c289d3d4729e534a3b0ccd533d82655fbcac34f2c353cc83099ea99f42ee9e8729ec099e51abc6aca3a7a76a3aa6c314f54ec2a5c1aaf0f)
(br 137
(k 6 9 0x4793a8d13a63ddcb118658d14c1d8c1951a13d2e51c398a14ea5c1de8eb3a7c9da3e1e5550f4fcaad1d7e2a45148fc189e8d30c25ca9a3a7daf33)
(k 8 13 0x2ac5bcde4fe8a9b956a926e19c8b47aec479125095ac715663a6e3ccabd6c47d0e9e5bc3491b7711ae726eb1a28a1b2ca1a3cb32e69ba9e76af13a559524cc4e9561a55265d78c393b771524ea37322a45793a8d286508875496777c184f1a4a931c99a969d53b5c2349e5596619552538a97a8ab9a4e733c7aa9f3d16277157278d24ea355e4cc234e757952652ee58e0c2a4afbb94b589cf5729e769b2fe3ba7a4cf5e56d334f6ae5383ba7a4f61c9d1764b9524e95cabb524f6c255da9c0ab2516f269bb9032ec9711e9d11ea9468972eca908faba7562a52b286957a285beb28f5155e23d765146bab73352c4795a5797665143ac959a7d5caba8a998bb4f696a74e94f2af5b52c9ed0d8ec3))))))))))
(br 121
(br 160
(br 144
(k 6 8 0x54eceadaab130ab89d0c51d5b5d9ee67cdcae999aaae2d48ef33caf2262855e69c0889dcd5714257e0522112af2859b3d)
(br 138
(k 6 11 0x8bd3d491174cd5b59ec6ac84d97717a7c348ba67432e6579424fd9621aa9d3d6632c35d943359e5fdcd53131562af1b54c5faad673d)
(br 137
(k 8 15 0x57dee67e4c5d8bba3947679ef6928e7bcfc6c8f7a8961565518089baccd11b24baa4efb28a7c5c468b260aa4efa38b39eef42a5965585fdd499152af57c6e4053d22e96bdd2645cef2a53d27f01302b2bde8e2fca3bbc96d7c59b96eb17e51ddeafda4a3e4d761ea578a3aa5972746c4fd53b0a9ea1cb59fa30bf5d99e4b5ee1dfb719e9919f8b1775fd189b2acc11b2992745195657d769111e77a877a1d1175b8f7378f79f90d15aa9478236abafa8ebb77849c6c9fcb59e6b057c5d16236af0e69caadde4f55b599475e5526accb21a9ee045869f2d7b99315f2752ca9808ef1dfb71477797f8b5d4469528094246d22af5d93f0a96595f2715f1b29f2d67e2455959b2af233ef6c097b8d91bb1867b342bd9e6caa67ea88bb33e7355)
(k 8 13 0x101274619aeab51415f670afadd65b252d762bca7d2ccc94f6cd6602872b255d4b43cf4489d61d6a29572b4f55ef71ae26d1e122f535d569b854c0537a2afc28695b653d55a6ea2b3448a964f5377b8af3dc59b3cbb6692b4f44d92266cdd462f2b2b346b8bb166cf3dd9b3707333cbb66c946b9862bcb366cf6c64dc9ea749eccdd635cb31465e59b37a2c6cb3a964cd865959a4acc31ee59d7e51abccda285f99b17139514d7335ee80cae9e19980c5eb30d))))
(br 144
(br 169
(k 7 12 0x28ebb276cf5ac56cab4e891a8a7ad130c449634eea24953a2c75552e7b1b2be58d598fa6f031424e85ad3a46b1361349335acd12e789664ccef4fa60d9955f0216754cccc3529875cd4b31699d56b30127b15)
(br 97
(k 6 11 0x44d271733b1d65f64e5f51b9d8c4aaaceada262764a55d3b13a55abe7aa1dec4591f496060fe9d4091e49d56cb1159e8acc5d2780a867322a40d1544d3b39)
(k 8 16 0x2ec40c04addd55919a539a34d0b72fd129294e68dec56d3d4953a47956cb2df390d1b78a58d92544ec36914f2d11340ede8dd2cae9595771622d5d29cda2bb3dbacdc808a8c7c58d125094b3d8d93324aeb2c35914e47d3d99a4b3b26692c9d3a22e53c051527b1b479514f5721975d45e6ee713d39c3ae7aa8a028aa2c7dae91f50d3d2b6a19df9b9985dbbcbf1564ee3681e2481b9e4a2fcef13675e25a27b08f46cb98f8cb9b9514f499c0515b1901266a1a973d4df0226e9d544598d2b89833d26f01455039d88ad8c44aa28aced9a13a9ee0c4e9949122e8b27aa893b25142ad8d2d1898348feb0a3c818c12a981584d24894a9d13652a2681cdc8aae64e8d)))
(br 156
(br 168
(k 5 8 0x5cd642cd1e2eccf5c93f47d5622cd14ec4c146d14792544d7244d3b0f055c4d662e65715)
(k 8 15 0x39cc311ad911a4cc54455565cd945248ade68a334578bbcd987158686128d5612d61c35794e9651133282a2aa7572186ad99e28e6653def791de891452e51a4fd87150631b6064352b4593333dde9dc8855b656521a3df2245d9b7922e4ccf786979186551d6269d1468b8a730c3a98c6d86861c35134ad162e48f2ad6715c0a443de1e1869d86856f1641e0d2b8992553cc32f30d152529730f1b317389274b50d116a79871311a61c5d23611224c8a31ed5344893b5a8d24e3de2453b0d53bc8cf20c7ba643de8a47c3eca14749f1641933131871712d10716af93299c3d3ad121e8a887a5848a744e94ad90d6bb4562629ebc932af49cd713a44d2735f027d1ae54c8d89a4e91156a57b8ab22a9d22a5525635d13dea44f513ab9518ab5e487d9489322b8c559aa1))
(br 164
(br 138
(k 7 12 0x1730c3a2ab34b2b35f0adac85c91b0d4f4afcaf022b4669368d15a4cb0ee2810f7b2aea39cc34ad0dd893d236f24f4a2cac2bcca26cc32ac36e227a30e1b0f11786a577321a95d7f02910f72050dc09716459a0ab0d48972a1181166918d866a4446e061a09157986652cec892ba5a3426ccaada292755b045fa9629f2b459454ec5cd3d6751)
(br 134
(k 5 7 0x892fd4f29f2d45ca7a2e968a7dc453e67814894f60de45094f8f93b58e3765)
(k 8 15 0x59d4b3dc46aa76b494abacf3330cc092750937609a3790f7538bf335673dc7be4477dc52258c53ced4228e3e922a2a9cc34cd83650cf819254cdde4dcf7598f768d4455ed6bc9a255d27b98c15e4d19b96b24f79a5cf44ed425c591489795953d608b3a89514f5a23656529ec1b22cd12260afc4098359818ab514a294783145c1afc599a3671a35980c7cb38a3aecb3b67162ce7659cef4dec6a28af29447a8ac32a29eae63e4f56719b632a6b09735919a23ec2a99734f928d91833d52c2eeb2b3a968714260b3423eca9ea8e4e2f35996c3c8f9ee1774b9e94b808999ee8fa44a129ea2a4ed924f012c29b9733d73854b44c128a9b972910bfb3a970130293a9f3d302b1a4ea78f73368ad9468bb177011773d256a191e2ad4565945a7b658717)))
(br 168
(k 7 14 0x56428acd52dde52e06595671b046de53223565a799b2bea5d4c5d91659d964a61c4c9fa9a2ecaf77a0623d1b59c3c4deb29588f2ad66186b389959167458ac04618f725c4ecb52560c2b8c2d955330ebe4ca4a96a452b898f719e7be25ad0bfcd8f73bccfc49ecc31de678eb7bd4e3629c9b284f728c5ca743dd2e519752265cd7d334ee1415d7557d762af8b2655fb7a97694fe1ed1)
(br 128
(br 172
(k 6 10 0xadae8ad4b976b340c5dc4c45b26b38ad39f122c6abd7d735554b61c5c4e9434ed1345ee6132c3af943a5c5413261ab4a5599a228ac339e2f27)
(br 176
(k 5 7 0x664a7e0c68c9c93cac53d034ce5a294e795c3459cbf4f5ce35d1317f674f51a13abf4f58717)
(k 8 14 0xa93453723cab09d23f06a31452a4d14e8b75591ebf1454ea6e55d9c26ea2d3d522ac9d68c4caa913a6ade256c3558a7478e7296c3a28a7d2e6f1711f45e9e89aea58e9a10469296ca14f61aa69d224618af95a668ba34968af95a2ea5a2c342ba55352c8d16fa434abb98bfafc548a8a58b8bf1764790367187131671cc81cd991b2987152ceafa96738810ecd761c5e8a4551345cd122e89917344ccb5241c091352df48b8f645dce1af1761d153a52d6f1ec8fb0d65558579364cd4551a34468fa9907d5d4aaa10d23db12738a32c6a28d2bf61a7428c73a74ee1e51659a961b711a21a383518d12cd7e2a69be0ca6a9ece25a93a64b7a6f4f2cc195524c93ad1899634fd330e730d3a53d4b2d868c094a25306539e452e8b916b4c194e46e24a7ace5157ea5b9ca597ec38b9812966908d2649dbeae645d27a5d162b79)))
(k 6 9 0x44d8b275534dc9b93a54f3aaaec4489022ec8bb0491448c1bc8c1244e3810811c64a53d2530e26244e71739eb0e2f6122a7385867b174551f2f6a7c4d8771)))))))
(br 115
(br 144
(br 141
(k 7 13 0x116a326c53a3ec308fd7497335162e5026393d548a3c7ca3cdc3da833dc0899a3e8f26eeeeb28e5ce3ea1853a8e6e28d534ccc30c33499a5c94aa79ecec51cf7283519b8895cd850c75fd563e30eaaccc14b9966d046b8933bca966a9c65b0e7b63)
(k 8 15 0x9da871f196a19664ed873d172a189d186c089d52d84b99eccc2bd1f499334e89127b415894306728d73335d95335d961033313d40d0d5361c1c8fa6615e7b664fa153af90f274593b49c45e7693a74ac8fa52a3ca7a67536589b15e4d9f493d64274a79da95762672759863c7c4e98f1723ea7c9d87012c6a994f2a73d0a75d91729d97379d89bc9e9647cbea755399c5454848aaf33545472877d1764ddbd3a13b33545475c98e54459c55479b81434f50d25b78af2eca9b0a7499912a8ae4c70bba893b57e8e8acdcf654c9d9d629d8693a74c72b2564cda8a2a57d3ba3cdd8255435cb3566c249d59aac0429e034306b9429d99c942ce9e4550eaf8a79dcdd4703))
(br 160
(k 8 14 0x81a66bb14395a66b32b699a7aeb2865bd1e35d3a4ae8a9bb2c6c847d554950e6621c4eac4bf80875a876131e7ac32961869d23d378bc1ca599a518c30a39ba565c4cf9eb36c616566a96d951cf70cfb194661cf64e286f713d72a2e54ac454ccdd6179ba9ef37a2c6c8ba9ea48b3a92eb564a9d3e0e46c8daa7339e851aa4c70b343abe8bbac606ea5259b039bc5451a8e9b851ca997eb9ac3ad3dd9b633227bd163628b1b32e96a195b51e570d)
(br 156
(k 8 14 0x22ac723f454342bd8ebcacaa528a63aa44558ead2e4519ee19abb256d93dce36122a5e68a455798685f5863cd25794e89d5c90d22493a8b79256938c38fa74a2c57223dca39ef0d13e96a57071ef17b09652f2b2a242cd1e752568fb648fa7457966bcc5702910715868a22a51c0c295765996f2b16e51b0c51b2e1a1471f24a8fa577113b8fa8e99e048bd85720a745676c322aeb32d1e2dca327699a56c324ebc917b0b2c92a2a5195b034eac451845e8b334544ce8a456776758851b22b3a2b3b4cc95a664ce2ac366899c5ca299b15a5828e76bb25699acdeea123e52ca9d661e31e2b51)
(br 164
(br 168
(k 6 8 0x3dd4b4b49e94e61a671b165615ea75a9f2519ec88ebb39ee2e67a66c7c4894e19b37514c7a793d52ca5d7ca5ced8715)
(br 128
(k 6 11 0xf759c61c352b0c386c9c4eccf57f0230abcd2cf759e8a4cc6c982c0ceeb31518630cce47945658b324e95a66a1b0d03d784ce8acb2ec9b30cee40d6f56c5fccc30e669dcf6c31717eb39433aeb31f)
(br 80
(k 6 11 0x99933c0ae2b2925266a5bc89b2ecc38ab3492a4e2462a47ece2771566a8c599865d88b29c95b0e2a99d2c30c618a579c08c726cc32ed9a5c88db348752cf42ecb357a4ef7)
(br 96
(k 7 11 0x7d1947bab48d103afa2ea6a24a3a3e999d4276f74ce36838c746d078fd94a3a667ba7457a4e6188fe052247eb2a2b643691229d0230c44bd42b5867a8a48bde70246d9a45eb33d0c7598c38f9593367a8394f45e6f15)
(k 8 13 0x266bf28cf728e998ad2a59a2368a52b6451525538f795d94b39ae4ce1e8388f2b62f3d15a5491f5c87bd143c953594e9593362a23f596c87ac6cb9ac6c72e67a51d333dcb7a3e99a8ed91d66190e2b59a7bc542cf0e6bae267a2e1733b5c447c5cc229c6baa466dd5856b4533dc08f72667bd947bab2a299ad92368387be95758bcf6c2812b2669474cd1f3dd3a2370d47d2b6c92b4947bc7eca47c5797665a068dc362a4cca2c7cf711b999ee8fa7446d9e46e667b91b5163f79236a2a1a29ca92ccc24351fbcc57222b2b3c7cf751c519ef3322e7ba3ea3a66d90c38d88f32e2e3de4e3363f7932eb7a662ccc22ecb31495fbcc570246d5b51c51cccf72564ed458d8f793d9430d254ce368bb66c291)))))
(k 8 15 0x29429e1e8ba66bb11747e7647e86c30c343e4e8ba2b0312d2a663cae1e27ac335d3b257458dd4453eeab3828e06a730e1a16753274c72ce6056158a9745057aee9e61c365621a9d31c7bacf510c743752bc9a43691256937469334e8d726cc32a8f734e0452e56b3967c0af2a8d149da67598a8b35e5592062ee9e4ed870d29eba946a5a7aacc3e4e29e99916eb26653a945294560579c8ac46188f998a595afc4cd4a4cc7d758c761d9c61966998c7758bb25ca7a1d663e5cca291e6b94b3312f43126459370326e19d5e938971527119d4a50d36bb0af26e2a4ed33ab88f5393b26f8158656b3143ba95721ece4ccb9aab3b50eb235d732df815e4a7d669613b6131e7a15a9d5fb0e2f01)))))
(br 160
(br 117
(k 8 14 0x16129e9b8ab7a84eadec27d29e9bde45b997671575515e55ddeaf847966b13369e2c48999b8b0c3c59ac5b99658a9666de48990661a936715663d568ebb14b0abaac84cd44af215713484cd5d85bd8427caf2dec3134ac8d957555892b2c31316183a56b14eccc32ec22ce564aeaa32caf20c932cd63a7a92f715644d3a2b2b758855d2c55ccdea52d371bc4ea7cb0a6f5f53d9615733189577031b578ada9f8b59c99ab75511bd4aaab3ab857c9f2bcd69d19abb166f7a4cf458835d1e5b95b4932c24636af9e8b358e6f15)
(br 129
(k 7 12 0x29f5746c56eb25869f071628d857d3d2713312347b0c4d3a2df5915599a8f135594f9b85fd6c509674f22a15eb1a3cde8acb1635bcacd853a50ccb9ba8a51cd98db5c3363619713a285dc4d3a226a49f4b3227551478999b4355b3c60ade2fd4b809378a90129ed90e2bb33eb60cea1c4e8ec7)
(k 8 14 0x5bd2c57cf55095e53d4b56e5a8d8af292c1126b795aec49e66a195f5f499a7e9c93396d846f46bb3d1626cb093ccd9616f63958c12646717e8f15e96942b70973b9524fd5f40b2e26ab0ab29e9ed2c515b29695f5b89a862ad4599a362dda708656b3055ccd4b89a9e0ab57a97136791363c1c1675dad34719b5bb197d43545a58c3a18c32cc5d936ad8bb40d84ad95bb1c34add1666515371455ba86ab958559672751636ef1562754361899b653d404999877b19b5b28a63d2c63899a4e736c9424ce5a4cd3d50d9b56d5eab898af41d439593f226909173328e90c9c6053989a42af6591528e99a2aab22ab330d271664392d908d9a58af3659b7751636d7)))
(br 156
(br 88
(k 7 14 0x1452269da4ea2a75965989d25761276a5a87455d91f15a65cad56f70914ad76173335994711e4eccd8625ca1abc8f2b556ef0bb678af2ed97071722ace2569456596151587030ce568c32de8e2dcaf99a2aa28f720f334551e5a4b944c8ac1d56eb)
(k 8 15 0x286f730648937131deb30a5c19662462683b2d031128abac4ccd9388b92c29d488b0c4d422c29d908b93ada3ad1ee488455564e98e89286421b3452744ec847b9b2a1256899d6d146e249992223cad909a22871f296a1bdc878cdb9abea5ccef22decf056e2c9989bdc659216bccd3a2b2669c4a11855e5223351323543812f2b7a67616c8bb1aecb15683a56eb8addc999ee9087d6892240ca733c81a1a558ca529cb331d655bdf6a2e4a5266679ef611ee3c99a0d4a51c8ab194a544a447b8f799a84899d63ae66d1bc8ab1965da072119655a453a1592a94a916c9591d6d120f211ae75a447ba862a9f2062eca7a38ab998335774717ea599b33bc90314b539035dd1ca5a42aca0e47ca181891285216bccd3a3029128489c0db21d6912862ac3))
(br 164
(k 8 13 0xd73de56ab1837b98ebb25aa5b0653ec6b9bacc18792fee6cb08fafd8256997031ae679154ad335989eb34bf31ccf28e48a569dbdd7615e93bdca590ed741d962fc4da1c4c95a60b1ccf08aa457ea5b2e068d15a1674b50d9660d73758cb1728752cbf182cd818659e47599ecd2fc75956f79987baec4d8bb4558f0310e668bb39a9e7bbacb98bf52e061e4f72fe66a1b2cd2266b31664d98e2b59f0320635cd64390341d7e7bb2d1b771439d8bf33e660f74c95b2b5589e99e6b9ef335988a902cd52c30696d710248b3e064ec4ea6e4397ea5c0d0735d96244d12667ba7448c5448982cc8c1347164cec33d75a7c75865c0ceb13a8f8b0c0e028a9b279ac8eb404bb36481915759966b1d6779e69641ca5bbceb0b9585de275d67920e6b94b7593352d966b9e8d7156b092303206af206d95f93d41c6cc0c48bad9ac3)
(br 128
(k 8 15 0x4b952b714344dad6251a27ea9206ee11eaf06f47902a927562cb2565151a295624facca5869bb9624faaca194552e2628a87aab3b09646a7b435794b4ee4e25c7119d4abb11a4faaaa5a1ecf14e4b832c4c27cfaaa943274e95f5f54ba291f50c53d55562ad9e61c9d1272bf12691132594b1a99e93a7d8e56c5cd3e5897e4eeb37f28a559592c34f2b6a5ab34549d3acb155584b0dcd594e98f5761c0c5d8654ad4f4ed3a4ed560abd853a55c0d865dc9f27ac3638af67c1c21cce52d9660e2632d131368993d44c87659a6ee2fc87152a590ecb1836586549c4c6095eb346845afc870d643b2cab19640d162a52627557132cd3e1fcc131c27e66a58a52acca8a847c848753a7586d7)
(br 144
(br 97
(k 6 10 0x47cbb29e65ac440e9e538a7d1d7635ccb27e3e32c25cb783a7e669d19127d4fb7ac22e79923e65e0c65a45d68384ee9693a75af3d29e2e6eb35e7a35e8715)
(br 79
(k 7 13 0xa71d69d8ab296071f206cf16e39502479573318e55bdc40cca5294e5bd9e5550750e6650defb515a5851e2668fbaccf5c875d1cf747d3355a6eb105da06c29b98e5588f2ad37488ab668bb2cc8fa76eb5c8c74dd4b3d122245d6122eb24ed7659073dc9ea3e7ba66691ee75dc4c15d8c12b4cb55883a6f470b2449731f23f3381a7463a0e0b775dbcc79ea6f15)
(k 8 14 0x3dc912b48f875a074747d7644dee8922666a6ea5ae73d0e646ccb49a069d26e32d03449a31523e999ee1af333dd121571f2bca19e8733dcad18e6b9d693b0449a3d3a3acbb8a87598e8918e9d1d6538c75dcf4559771f09d4f5af3317655bdc2bdd6639771534ddc658a55da666794e7b824d7659bbc4cd265dbacf79e85c922529ee83aec4cd4247a0e9b32c47cca48bac2258e6091349d97034e8cf2ecb332c9e88f83a6eeb8aa345d956598c195f52eae48aed12a790729656c0d9e30648a9e93c0d9623cb946c24d6e2e48f579965593c2eccb2cf062cf32390a5b097244a449ea6f1575811f83b09562ad231350deeb1)))
(k 7 11 0x77aad374348188f276de63a6e31d372079d49762c130a9ea1a2ec9eb0491449731ee8aa67851eeb7e753d3889f22777206c3145bb986c1206b1bce0458886ac4434c789ddcc3388b126689ddcc3bcdc46bb0635d2244cbb30e7630e8657d73061a04c16bcf543998a1d7d734de0761)))))))))
(br 121
(br 160
(br 144
(br 170
(k 8 15 0x4dd73152e752451e6e15f819ec5ca3c0d1527a51e068ac9c9f93fb1a4ec31162ea9aaeae26a4c12848909d2a485d487521512509a72a1023ba7515089429a45091255c09493dccfb6893266a73dcfad72c6758894956246cb1204892368549576157b1c6d036793d40d3349e2acd1de4f455a374757842a2a691f59662d0d46c58d5686b168dea45d9ee2ecf75087d658bb49e6539b982ff16ab1771b2e65fc3537abc4c9b9de49e2a868bf5bd5f33cef818cb1eeaddce2759)
(k 8 17 0x1ef372a6478814e95733266a8caca4a8635e7a35e6f17302ac959b6a92a8a8e2759f03166619379d8cf275af1b3262bf029393d4e8bf26f3d54455e7b475d92d67c4c56503938cd5653733eb6049cca42b2ce7525237d163715d433ca7449134e91358d668e4dca72c4cfa89711aea4ae3a92bea8ae25d6929119e58b367b2508c8feb39393d8b92744c59eb248c94c0ab2495234324a9edbd3a56c56491659665fc94b98f733eceadc4c4ed0367d0c50cbfbab1b4922f3da98af35d432bea3aae5667f131ae9fcce1a55d3315e9ec5cf71423f91eaf8d750d5f2724a86a933f55c542766e56d378b89ba858b2ce3658d5961886ccd3746e76634c1244a191e9d27aa1c5e4ee5))
(br 138
(br 153
(k 6 11 0x55e1b671ea1568986d542a61a4fd57491b73d09b434f54f5af5b2929e88f21aaf21acfb3ab6a713f58857c5d474fd276db2c54aae3d50d5253d8b949a38cd3d5494367ebf0d72bcbf55a1b43)
(k 8 15 0x17e86a922fca7435535259e898d7a1d3c6d8a4c6d53470b32a69e2ccdb0af34a8a6b97ea98988693aa2b5c53d45b8afe073f14e4f542388a7dce1a2b4992346128491a49a93d44cb34b396345173a98b13369f6910d5991691b8855b5c0fe5d43566971eab713a5da9d0213b03524eb12e5b97e46b34668e25092258abd53171663dca4cfdae1af0d1ee67d246b9ee66922a9a78b4abd5f10d6b90d40d9f4f16f24dae2cc599531340d9f3f92ceca79ae5389f99c9b458a735d43408af23d450f7afaac23cab3695f286cf1ea50d3d0250ebb530f74888ca463653c8f46ea657d57492365768a55cfd6654c9d27aaaa866d2ae8127aaaa875d14e56956a9d25b633d5f53caf0cda7a4aa1c5c9d8af4d95adb1222463650d4f56491a995f55d2453c872864a54d4589cfd53271666d95253d434fe065cd711b2b9aa62f39))
(br 134
(br 146
(k 6 8 0x524e74dc1768a17ea922691566cac513b668cd81853d9b1b44eb62267d56421e7ecdb2b3c6b95e6694558d4f8d94b29765296cb89873d14c529e5747)
(k 8 15 0x8bcb4a3caca3a66c31eeada673b25a5252d9989d28e6e2bc9fdb6564ac54e5a8d96f2df2d46d3f95abe9e46d2b4cd862daa1a9e80ab615b5d9d76b2d4dc5495f2b898adcb47bc6c2baf757a7f2b25b339db147b8ca7285daba916058a35c1d59b1b44e6e68d6f5b5634ecc32771b998c314f8da6633cbb899d456f02488bb1acaccee2699b165a5bcb7db4cd0ca62c4c9f8cd35cc3b7d3caea7f3b95d945ceca9c866c6c49c4d179b8304fa4d9ae182891629d579141069e4894f14e5d4495489b165a16244abccd1866689b57c04136af8096253d1c5ba762bc2249b165608f3be965f92d51b5cd8ac6c32064b58140f4640f7a2fcdb28ede9dabc8ba56cd99d14a28d79b8f79d8d72aecd14265aaf394de2e3dc8bcde26334d70cd9caba53d3b5751b5173eaf2ca5894f474ce5755))
(br 137
(br 84
(k 7 10 0x12b4dc6ca77191b25d99f2d19f391b24ee022ee724dc7ba032b1de93a5739b29941f4918da6e24cbb24e96b3c40922d9a2939aaa1423cef256af459374aece26d2b509379db14aface5cd618ba7e0a7b3cc59fc6c9f86bcfd9f61b2828caf6798b3f13f67a2f4fad93953c4fe37650b2bba86d928a9ca969fb2e8f25)
(k 8 15 0x674dc33a4a96a6e57caf95a2c579824e976db05dd4d3f8da6e47acc2ee36a291eef0ab4de7a17edb256b3236efb2965167014b6ea4b45593b2b4dd8a3dc4068a62eea40539aa88f2bd171717e67b6c9592b8ca7a2ae5a2eccf9cacc2ee5a2ee72efcc9b44dc5bc952d9f89facd9e23696aedde25acf4fc7b9af2b36c2e75192a56304bb96bbf5a3dcc5a33474f537494adcb46b99e57d4f8ba7eb31ae67b6c5ba7e35ebf2b12e49442cb576efcca046d9659c8db2c6a5a7eabbbcba98aa2c5e5a35cbf15e59d475dbbc2c4c59faccadc5e4a22ebf1ef812369f9eecd4e477d2e57710b29672c4b3a2a5dee1364b57540d4c4dd15372a71b0a11dc97778a15b97eab5d858bdca1afc5156256b3d3a2be9fbdc2ce7ecf2fd46d1))
(br 141
(br 158
(k 8 12 0x5195eb31a35559459942e50c372abac50d19285d984d94292b3bcdb6292b15edb15eef0bf759274ed3661b97522caef3446d9a236eca850a193a7661b94449625092b4eb17026905daccefa48a1ae8a1688b32fc33d672730d3b7289d5cc40b64938d72ce9f491af3b928e53bc958cfae94fa4aceca4ec2ccea32d24ada326d20449d3b3a999196cb5d62a442051aa695d204ea57455d2465ba89ba56a7b6caabbca4aceca5c42b6bb46d264acd)
(br 150
(k 6 9 0x15b2a74f524519622caa8d3db653d7f252be314b357859abe8a57cbf2bdd62fdae2bcb72fcf7152d7a7cac2bdb65157eef)
(k 8 14 0xdb162ef1ae4798b4f14b6c90a57accb2b16365ae2c4d95994f2fc59abd8b2b10e4d862d75497595d525af370db6b987330d7a7965545332a6c56d9655469658cec6d98a316ea214c509db6d034aecba93495516695d944edae57b6c6b9874b2c4fa2c42c5663a8bf53c8942d54448d7548b33a8db2cd2b42d959a35c40d52aeb343350a2cd5f270af5998b2b4cd3ba2c04adae67394b6ca761ae61d2ca3b6cbf14f5f8c551db614754b5cc3a5ea4d214754b5cc30b36b95e62949a3aa2db07595ea9a7afc40c2769eaf4ed52b13e854a1c2a69ebf1ae49c972eca9ba8d739e965fa8c5495e61a76b1489472975b2e268d468a2cc8126e41946559662056e57aa454459d96e22bc48ace925e4cc8348e399129372dd4732d9552cf14fb88a3ab74fa4aec5448ab884db3d4754ac59b25)))
(br 139
(br 155
(k 6 10 0x4ccbb93632ebaa28a7ac6c6bb4fc58a7aeb1472fe0623c60cf4bf99a7ed7075ba8bf53eaaa2a4a9c860cce7acd)
(br 162
(k 6 10 0x3dd474046d9ee588af5f85797f671ae4dd6e033313a589b22bd8a2fcaf80cac35cb3316572d0af2fecea79de1ce4dabc57bdcd995ce4589522a6f229ca7cb4a5b2cd9a38b11a254aecd9316b725)
(br 78
(k 6 10 0x40c819b42864e759ae81344438bf99a729e875cf4a6ce656e50b1939339ea57552729996f4ceeaa6a0249d4f959951154d9eb1427ecb0eb2da3854a1cb16c875234915667b25)
(br 85
(k 7 14 0xf70b1aac045554e7b9553156266a96a1cf45b55d728bfba8b1628cd3d48531481a93558086f1fc6b99abf08a49a92af9eccc579866ba023048b3dc4dabe7b2b133365ea62836b64a715e5fac4bb0da3add450b948515ec59e862c9cd795cb44ad8aaace45494b152b1336dead866ac45faec5da9e8e19a95a87271b25d9d666d2e7b25)
(k 8 13 0x2fcd71b22bcb12ee7a7ba039f0cd509223952e4d40c2fe665da029b0bb80a662c501959339e8a3a7ab1296bb3164a24ab118b3d3de5a3dd01173af9df3d07abbe7b3318aaacac58a8ead94b9ec94358f55994227ac33d4eaa6cb6c281058b2c9b8cac64fc9fd2e4a4667218b4915f81998d72ea62d24a5c9462a4a7ad3e5a3d4cd35c8c8b1928af2b4b13b9de598b1285ca4d20292a663acf596a049ea6622c5fabc9ecb5764f58a80a6ea61627ba86a5cf42bf8e73a933316222e963667f254e449cd79e9de296a9cf458a93337acb6c28f)))))
(br 149
(k 7 11 0xd92c448b02c51b635d462d6a8abdee62d6735cc539d145f9b6588d72fd462ccd77b8f716ea33287d59cd7314e7371eeaf8b73de9e14e62b5cb739cf73f8b177a04b78b1af8f728cb1a78a8a673730cd75f8e52a55e9d1ea31242c9d45579862fc54abdaeab)
(br 153
(k 7 11 0x2754e9ba8c26cd75166ebf27a234a29869d5f8f751d3751b942ad4e65a86525ee23c4d9aebf33e6e2be8edb1d657a7651485818cb24c852bd3b6d8851656b8bf7595e9db1692a91274ecc3b292730d3bba8c3a2b441b665a289b35e6e2c50228a7aac51eef)
(k 8 14 0x35cef18a29cad4395d2a4d1518a77b87d35cc539d146c97580a8e7b8855bd8a51d013de8a1b6c5404b398b6f0a762a8a72bdec2811677b94658961a5967586c62ccaf15e8728cb1a9a3c2bf123bcd72c6a9d9ede2ccef42aac51854e9eb3a1dca3dca768a741cacf5bc40d4c7296668a3c439629d15eab93d0c345014f4729a36fb396fa9851a3e9254c33caf54d14539ae9d81cec808cfb38c56d86caccd151953575625d4c52d6b9ac7672c75d9e873a9ea710151a8ed7162ef2aea293a2aea25456235e02bf818db286d12af5316542aaf672caabd2432ea6b39750a748b1565a4c9c55842d255259b5def37)))))))))
(br 166
(br 156
(br 134
(k 7 13 0x4ec4d3b13ac329e61a778114f4ed3ab9564b9a7eae8a93e8c0d3ef22c4bca453a604a1449132e651a7eb127453a6689d2899a2e95ac521285caa50415b4b95648fa67910c38fa578148895a66af276a9266a3588589471f4cd2b50b1447d2b133dce442953a4cd596458b81488892349d08357c44946af8fa6695a945494ac55888d195a34524239562688c31544cd8675c089d15572346b355)
(k 8 15 0x244d114e32cdcab0d1bea6e3468a9d1558f95555aa72117730cb155890b5d3a394c51a3555ca8a2ac62d254f77868a74589862c4c3b7aac2acd7c5adeb954e7a2cf45334eb1724e956cbbdc2c5722c5564eccca9cf65619aa1152b13466f170ab9094f548619a230d4b85596da10b652948b966c55c8c8a45517a8a90c554ac442b468b191ee93a8e8f9de514aac8455ae258942e51535bdeea3aa62e4ac22d6250b94a2a6ea9a78af2ec2bd62a8b943953a5dc85864dc5cab25b48fae559c5906e511f55bd43bef2419b7651ee2fcef33f16419b74568c4cbe8dbb7aa6a2823d23454dcb926e8c8c6ba4dcb926e5ca869228a9ba44b1285530f))
(br 144
(br 170
(k 7 13 0x16273893d26a73319927aaeb6c5c80886ccd3a58b0c618c36ba4ea70b154ce7998e70d744f5e4f5b5578b8e749d4e4f495ccc4592b409cc4693b914358649ceb689d4408b94495949d3a49d8124e6946b9411a7393d6d55e2e172e725753998b9688999cc7f2ed8685)
(k 8 18 0xe0c351906bc37527d27a3dc8943752691518ca1a44d0dd4a442ee1a61c9fd7ede24e9fb0cd12e6a4c5ea76d13d7ba1a1463d24512c8e0455a1b5917286977348ef3dd1a435ce33ea635ccd1d66149c7ba8e2c67a8fcfc739632d8b88bb5c58aeec3ced275391b2e4938bfbb9275dcf649c8fa568b184a7589494adcea9df4a99ce7591b66ab293d7d2d0d7d4ab34b999011de9d1debb29c488fa5c91e4ee44779cc4eb2c1ec9129e8e95a669fc35865258d24e998f7959d493a6695ac551aea947390140e666547d0b9bb9a4e72362eae83d8d2b96889ea74bd8e6bb6192b09d2ae068dccca993d7389146c5ca8d7447d033bd3a1cd76c352a1468473e1d7352e761b1ad956d11274e88f2bd76c38988b30c61a66eb18653cee3611e50acf3d172a9c7cb095630d72a9d0e2ee5))
(br 150
(k 7 13 0x17112ba7aa481344519ee5fc7ca79a261c4c6656260853966e253c5869e8ba94a7a2ec52155218280e247ad8461a2e6290b71409a3190c158552b89a2584b0c3db359081539865c481808ef4adb247ce50b7899868568d44624d24ddce53cd1a99863146da84d1cc95360d593dec229e68c9ceb30d0349)
(br 158
(k 7 11 0x9bc5c8d91f68d44081a7b6cb3346364de2f010a75acd19d8c35e4d1b48a73034f3466e4dd6913f9bdd58526693a94c58b8d14dd178f94f2671729e53d6677c7c60c9e1f4911fb88c5409175c50130692594b2a15a319)
(br 140
(k 8 14 0x5155752cb2a1a7b8d7196f51eeeb2e5175d101584c1a2961404c1a5c5c23dea10ea319f4b6b972a719e7b9b26094980945576c34f0b69d54f44ecaa29132e50ad12ba54949a18a1a8ac8d748114762aa562294b92c462a044dd47cbafa50ec6a9526c21534550d47608244eb651464ed148f93a8568c9c6150d1de81161a794ea91012750ad1a285f9df452934f17e51c0c2e68a6bbdc2fdee5c58a8fbaeba60c5869e6c98b6516251c7c576c2609a347938c1404d14dc7bd1c5fd26ae57c62a8ebf3be965c4a2a9c51e06a5b0cc598b75d74d1a8cac95949b2949bb886ac55928dce2936529377146e72b24352b51962a59b7875392b3bd0d525860ef36d4ebdaeb1b55e9e5445bd14546ca75215a33b)
(k 7 10 0xd7294af2b25845ce9f818dcec294c3346afa28a527eaf30e9e4fe772b2d231702ac93b4d91f45dae53c8da56a745d4b372a6469360eb555798630cd71aeb0af35f52d3752ccc53e66304b99b94f0b9b39ee6dc6e7749))))))
(br 157
(br 172
(k 8 14 0x3653927b270a4acca9938b12737192c5477a5a3be6e23cb2962a9cde1e28eef0b1778d147e2cc514e13ab136dde54d9f6727a519b6d7998db0db4898349182e514627562a918658aa6d193c64a9ace30c3bf1659b465a2debb52e4b1316b8c830e8a5ca6f494fcaea4aa7d4d66495392a719548276cb194f4a28589869d89ce5a31f0d73be4aae9a227452cdd6111547e4aae9a27bc492511f6126647e4a9d24a52ae452a4a72cdd622cea4949406c3331622cf3347d3a8ac95ce286658e69c91fb7a748fade47f16b910399ab680d858647c405ae8fccc8fb0c7b96e8fb455da9c84689622d661c4c39d4e61aea30d4b039095b59513928579875b1ef211caaace65a2756f30e4ec3c53ede87abc1a2aeac67290a92f70da62a9235ca751a1e7b925574b3a8ec357d8c61a9e68cfe3f0d)
(br 178
(br 156
(k 6 9 0x36cd12276121e8991347d4cc09625acc343d13b091f44da3450b152e328a8d189ae495a066d92b40cdbc29ca2855247ca2c3da29d)
(br 168
(k 5 7 0x4acb144cdb29e9ba674b11b599b6274b995c544654a72ae244da32d)
(k 8 14 0x256a71838114b53a6761186c0899e45626258160ac30d186608c34cec2e530e2492227563c889dc0b44518b114f9f14e95dd5b634626625615c6972d052dde81aa695d85521dea915291b88912e5a325182644b13070a2cce536ee223c9d2e5a33d16b5c55d344607530da288dbdcb598668c4cb5a9f4b968b33467b010d18ca3e2e2913062a43d1f9b83dee2914042464b7d18248d144953d4894f4cd254f54f61092a7a80a9ec21668d30c9ed8459a3f714894b4553d60996364946da0229c6daecc348943609a3192a6a2c54e653d192cc8db6c8d853d3353c6e3280d848c91f92899abb1b7791b465155991b6da44a13451e1673d1a24f54b48c6450c557226d1923e92dc41ee918d89192d848dc048aa4a2254f8f94f99a849b919999678fb061b49)))
(br 184
(br 144
(k 7 13 0x2744ee4447aa62353aa12a73d0d76194f512dea9d744f666272bb619538aa14437127386bd846bc64b0c351f1b73d998b147c8fa0677a74bb618b15453d163a55d6ba11e4f636af1869d0deb9aed4ea518627b1b539392cf1947d3d99b9450dce2e665d855d22739a393d8f8b14567f25)
(k 8 15 0x33d3f47d3323e99a5647d2b86d1468899a961a8dcb49996668a573d14747f1a6294529f53048aa4b336e3659cf7a294fa9a362a053bd4e5a794b1b4952b2d253cd187c7e7a53c8accc99c951f86d2412253b463e166689b6a78da5614f8dd262a1a30f46e5b51080c6c8da3e99a8ece54db6a596736d4b26725b084cd4b61968ef35c95dd4db52ea224472a942cf16b93022c48d489252ccdb3954a2cd736f1de3463ea7d4e7b1923e4b61e898db43d13b091345489a3ea62df2b47e8a14a92a8abb634a98a3529325f4a550b142e891469325f48d50c5492a8a629ca18b6d336fa257451f4914692b4cd1f52ac61a2c5134cd251eeb397d516271f1eea8cad723dc6062a2e5613468a8d2663463e47e577d266959614643148aa253cc34953358a953b39))
(br 190
(br 156
(k 7 13 0x52473933588a361db4a798a5bdca47d33aae045263e7ba8e30e66a5155c39aecd232818f71af3386d4c0a78724b1935d2261cd76690f44c54a431952a3c89b3a39cc325653c38c294ac6adab0c85138c90d485ae4cd5151e06b91b6266b4c54a5085b694b859091940dca5b4a5548e56155568a74aeb024cce52a55d5888fa748fac5a345)
(k 8 13 0x6dd744af03452b699a4a6db12187817286de0552404b16894756ec319095b0a515a2b12a6db8cd4451d5b4cdca30c6e63280ccd4a1af4756e4a6257739c244a5c3a9c779ae32e3ec32ea72b448fccea212247aa65cc54489438add40c485d4969585732530ead9534de06285618da96bb2118552aea7285cb94a526690dd4a2a4e999a229453b1ae590861e1d6b53cd143d9c99b1253cd1a9b6e32242b09a31932267a66a3c6d1f9288915d3a912e51764488952973255548fb1247d33bb95b5758753dcea98bb61e34aac0428ece7b9b6a5b161b49))
(br 82
(k 7 14 0xe543411265a1b473dd5bb088ddac8da9cc39e84dd4b9ec6d0daec8429f6196a7b0125a576435115d5d4b0cf63614e61a9f1b478a7cf66e58551a28a15c8d29cb212c250a03676461b490aec351922472ae5622baa4c35425748f2755390aa339)
(k 8 16 0x9eb448a9cb21292aa8f59ec0443c9cc853f599de6d9a2344e54e95114e328f65ad250faa77394f61d26362ed5b2ab871227ac9490a029cd749c9caaed3c546ea7aaaad1a995d3d4c555467a7aa3ab725b088ca9375554c54966e3527d292322b1346736d2929c939526ab813361a7527a1a3454f4ada8b618c839ccda39cb612eb3d1538aaeb5d90868cf5151cb21a8e544acb33467a4957545472d84297b334982adcf64247cbac848d9813068aa99731514f52ca2cde36808d187cf48aa030da4843e2a6cab775614588c36091f51c9168d1468a8a514b9a4cf456e8a86d863247d2b293150fa4552266c86a22324793b532e4395622249d68d1457562688b950c36728d))))))
(br 163
(br 172
(br 144
(k 7 15 0x455553945c99a32d1f93c9499aba32d1f4b64aa514a7292723ecd92eb44564a7285d93b255d4e53a84ec94e5ca94a395255895d16193c94d13de24939552ab876891349e4a35c67d0d6799939aeddc72aea1cac160d15aa850cd7578bb2c5972747e4a4dcaad9e6649caaae4eb68892d0ebb530a58094e49e4aaeb9c3ae4e968deaac52a3cb92e9334fd43bd8e5294812ac8f6593f869251d49d45672c3)
(k 8 17 0x127728a3819de6d8ef36ce22fa5cd9429d57b2d15a3811024cd27496c23d54544c516c327589a2a90cb36d4b9390f968b944e6e3bd4355e664cc77c96e22caa2ccc72952bbc9d25b092744cc368a441cb535164e53d5750e662c4a2b5d139b8b2a8b33b0b049b93310248c95ca5745fa26bb52dde54d7f50d2d494a1ccdb6187334b48fa272568d4439487a2f615464a495274dc9bbbc93a4ae59e8c143e5ad92668694b1a33349e324de7b010ef9993392a3e1865c98ac6ccd274353d496c24b53d457024f4d927a96e0492d850240cdb436024cd2d25a8125b376092d23f3d27ab2c95a34918696a66928929c4b9488c2a470215248c9527b08ef4dc61a6692aacd0c34868e5c0a2492b021cb25b8ae44351345e4b6158889bbce5226dba8865acb2518675cb52731258986c29ea2c68ab2c7da339))
(br 178
(k 8 15 0x2a493b947297454ac45496772b02c112b26695d9dca26f672cf2b5487b9cf2b86d842e4c39598130e663de4ed11a22c4d17b8c151468d3d276d860b5d2730e972d0dbb8895aa6c2226912e5a325186b89825c4b1305de49d712c4c16d8a2b0c8fae5a33d1ee818f759d4b44dca44c5dd2dde0922bc6c99a5a8f226ab6d8a5cad254b5b229e4ae8b194b5a351119a891f39d3f1a3271a25a61b37a284666edb3467a24eab23d1f14f6dc6c538a5a2a9e61c365b010db16268d145fbd4c3998db938cd49c93d161e1a33d335678f8a15ac2756154c944957672b0c42926658998fa4a93b462636d038ace492a724ce1a3bd2711e9b96349e364ce1bad6d91b4550d26e959396d9a286eb5ee43460aa315ba8f52328aa3f775b48da2b4fb38e50a7cde3687b6cef2328fb467b49)
(br 190
(br 156
(k 8 16 0x18675c8453ee2b0c4d4b454c50b1629614864bbd24222cd1928eb23f1330653d3c90c9dca0f7a7a27715456162a2ab926653a1ea19ce589a244cc5b0aa36d2066d83be3e8cdc493aa5496285593657c4ceb23ec311e55c9c2af6189a4eb972e0414f54d85712c5218c9674863e486263ac8fd3d2722e4ca9e61c4dca47cb8aba54ed58a44c61c5c44f42a8c7caec870a585171133ad17212e665a92db2c290aa64aa512152a2acd26e2da5caf31f16325b88b8952912c70247da345)
(k 8 15 0xaeac76118218a411741cec595a6e998ba912cec1c09a3450c559d69605274cc59e6693a6e2a4b3d74d1c08d149d37bcc668b0117e589ee35db640cdb3bcd19b91f50c89b165636d3f8ad445ddae3969e36e562e4d79b8db93899d3e1a5c41b733a7aee93d84d192d242aaa4abb2b539615255199a4a618c33453750d3315d619a29b8bab26a1d5561526678115e5fa3e9fdddd65d4a549468d449298755898c099b334fd255449ba4b5db1891177604b9a1b9447942a51432514a929cb491616653a558a745cc3c08ab40d9d39d7230d9b551564797252555bd9967bd764f21))
(br 196
(br 82
(k 6 10 0x1ca912c55131ad29ca4dcab21e8f4890d50aa34910d1255cdc58158896c3542a8ce4436d24650da491fa88db9ec049389cc4d27928cb4e50d6194e58ceb49ebb21)
(br 70
(k 7 12 0x609a2584c134482435a134563451b668cf439d1265a1aae981244c0922eb49ccd9ec84a79ea9fa56554811768da3cb9938f59bd24334f59e93daac0487a26a4a2a33643511ea3d6a64ea6e24ad15ca1a5c581244b893dc0b468b39)
(k 8 16 0x27a49ccd14933494e5511d665af67bd7453cd126489d49722e5a93e8409559a3355b2523232c8953e929cbd43467260642a8b9458c54d3ceba4aa2c515d22e6dcf5395462a6a4a8ae4a8b364a525514058a2e5211a339545ca1a265a9e44d25397a914a5a5a344939a2b1a28ef36cd19e9554f6021ce72d848a99a42cf55d9087ab452d454b1a2666c86a39525a45cdb3467a15db0c94b6af33d8c8334c26cc041cb3d509221ca911687acf5038124e27b53409558da6ec10913d64b61232244f592b4692524b7aa686d74738bda46922f691aec94b4a92e52f67ba5aafa6eb49874de92aedd6421a3252eb21456a236cd12268bd4c3462644d27c5903a9aaca7a750d0a17acde7275)))
(br 82
(k 7 11 0x1ce9990d96a7b010c39695d928e59ec6445eba9ea5a2a46d953130bba998658c5e4a163b3a270d2f22c573458f8a7c652599ce44cd0fa9ac24651f5593d27af53ad7b53e365c8e54961b4912d52e664cce754c8fa2e9f94399b0ccdb189d2acb9759735aca9c5c8093a5db0e2721)
(br 70
(k 7 11 0x61c365643667452873d22657d7387a2b5122a4ad1f9ea1b491615764a9ec645c8b9a78d136e8a21a5cdce265ce2e1a3451a27aa8ab98f8b98c91945d1599ce49299a27265c942eea71713a80976c3898246a6b0a748fc6c92ae5d721)
(k 8 14 0x21b3929f3d1aea78a49ca64a8d748994f8caa244e42e52929cbd44ce929eb1435d4e5d9325c99a544fa6291956c949e96d20690e04cd8a9516291346551485ca4e5ea272a4ae4f53364a4516f46d0d5153262cb7a3d6146d0d508c5aad1b5150a23e77aec92a2ab6a9ea2a9d2227290aed725e4d149492a574f21f330cd516664e5214664a14339a79a26929e4ada2999551770f929ec5396e5f9ae9f9de2ecc53661ec3bb86ccb4a7c952b4f49e91f96c0443d17b9a6696ce492d44b68912e67b19117899d6b1c86a61458fa5a63ca11731f4b64b3912589c84a2a5a9ec04929eb19589744ae8a46d0d96a7a2ab25a89512c3254f632215252368f8e5c0aeeeb1734664b6322eb593f61c4e4395)))))))
(br 169
(br 172
(br 144
(k 6 10 0x61c7d4b15568a4a4055b8babb371a28baba2bccf18668c7e4e23e8bc555b5464b4322a8fa02b598655da33f1ee2e62aadce4b39ae928cf45caac0e6e2aabf4fe025552555e3f33)
(br 156
(k 6 11 0x14f29e68cb430d6268c9d0d2b69e9b23bcdb346a21a254d9e662dcaf30ca5594f596a4f0f12d7b868cb5379e93799c5c1c6e2a8a6715)
(br 128
(k 5 7 0xc1546329ecdc6089face2b27182a8a7a12f0336e2b33)
(br 108
(k 6 12 0x50c44d17c8a66a1a6eb114387d4561186a78b1305618b94987cb43bcb38795743cb0cb5378bcf49fa4a99a4f15)
(k 8 16 0x99a753d13a9e9ec99d5d1522ab8ac27113a4dd333d933abb441eda211f4eb44a2ac463b12ca8a95b4cd1f2fa9d455025949d688a2c9c579d67accd2d1eb3758aa4779ca688cb45cef588d17b8d7394d1518d76d933a5899a4b91322b13468a45525a195b5e4add949d0db3be66add84b0ac4bc9254eb466e574e524a8fe448fdc4428ead19ea44a1a5a1dea7de56747cd7998b1274f756d1f9b89bd74e59eb04878c33be3e47d4b969572cee52ceabbbcdb99877862ae5ca6dccc48c947a92232edb5d9b8eb22675cdc3d63f3d26e2463f2522630cf5878c33d63f2d68d4443e5a86a2a43e7a3151523e2961f3db890f45d0d4953db08a2d95274352523e8ba1f3dc893318a8ac9d2d22f3d18a43e7b7124e9ee44315ee9ed850226f654952d21e8bcf493c7da247d154b49bcf58349)))))
(br 178
(br 156
(k 7 12 0x95a66f735c99e04c0bd5450d73d66f630dbb09623dda3270a95c64a4948bb59274fd863bcb73dc48b3da313186b59a21a291294cdc592dc09337a896cdc8f2764e345274ce8b0f316b190f50e3295a6715)
(k 8 18 0x3defab1ccc4dcacbea4e5f656ada2b81057a1a779b7332bb2bc8ac454aba574c35ae561cb7933e4dadf911ea8ae0666c12561efa728e66d11b658cb8d3d6268a969b8b134687252962fb2eb1962b89430f736cad99a874fb08755158221492e657168cb4a78e557472e44599b677dc5222ccdb588b336ce56090f4cd3714f58d731f68cf4264c334486a7ea1d3e5a16b53d52ae9a32723e73cac347265a5165bcb68a26f1946e7b01101304d150e4e1debf52cdb3dc77c950d1ee73dc43dd0f46e9e93a1b612848d95661a2a5b56353e1ac10f78cb466614f7bc651f23ea7c565653d0130475972d14366e29f1b26f0f142609a31f9ed2461aba688729a3452ae6bbd5631aeeb9996747cd712eeb574d19b98b3aca1c4d63928d72aeeb51475a8ad19696b575254fe2b51))
(br 184
(br 144
(k 6 10 0x2ba61a2ea519f2555446d33af8aaccdee3033d8ba7eeb23e4fd86b594b2dec099aa5cf5398bc4c9ea7e2aad7998d752c72cf63252d3fc4db4b3a969ca7e47e7b63)
(br 156
(k 7 11 0x11322b171ea4f68a5bc1b6af5dcf473d6e9f0f08aa7b4f878d929f3d8b9151973d1966c981abdf6271927eaba0636435d4b3d8b861ad6a53d61f2d29e3642e5d73d8b8bf3bd4f8996f53d5b8691753e2b2b1d6b18a53169e4952b868c2cad3d524eb1af7758e2e3bd4f879633ac67d3e2b33)
(k 8 13 0x4fc4366639cb4e156d436574521a8d9338fcb436cd199a573d1ce65a862dad718a6bbacb0d2d43968e732c6c9ce35d973314b8b8b7879de57dd6b19af2d05cacc5db94d1a79af1f9ec642462a62a861ee80b1a6c975ad22e51aea6da96a596901364beb14758a152cb4c6af25560253d8b0d1795d97967848afcdb62c94669d6a7c566653d150f796a671746ca7867a464a96c3c30cb92968aa79af1f9e9012368cb6453e32c547c4b95e5f9ce7ba3ea7c5657492be779ca3d5a29f839cd775c666652d3d4565628ab1d248797b32e3e9fb464a57c5fa271f14568bdc68a67570d1a28d17ac3e5b51)))
(br 190
(br 156
(k 7 14 0x28ab09559092b50c5c8bd746d6c2c4ae6aed3ca2b0250a64a2b4493a4243edecf06bb38cb3bd1e275ae2c58a58d4f868b1435218190d4ad373be2e1df4529273d3e1f3314aa299a12258c65ee123174650fb791743e66d925699b02605425a643151d66ba2695a2b51)
(k 8 15 0xc8ac4d11625f9b656e6f611b27b8d9928f736e66958f7244628c5275232b0a95752333c08f72bad94acb39aebcccd82574c3494ba95e779b73326661b22c4cad6223f2b23e65ccda3450db5e66640ca9574819b6688db3472236cd1bc90336cd1c0ccc8f8f5c88a93235d3470232ce7b4cae8b012aec1aea519622aebf729de689b61a34550e563acd726465d74d19ba2b512028b986a190117f1f29ec59596729f8320262afc759726bbdc62b6e6617e7b9b73355d519b93347c52972a134453d275de6761928b6981a7ccca7cde1b490c0d85510b9336aa27452c06c2a8ee45b5aea8e64bb8e5b6d2666293812445d6668ba94a4b945c99a45cd1cc91734693554966e574c31a3370d7619a32b292aec96865445b4cdccd567f21))
(k 8 17 0x519b72b4b57512bc8a4446a4e96b049388b2de5692ac495b4495a5b4b4dc5763e0db409caaea470268562609a33d08d2964e29ef79691743c53e1f2d3025098268c7e7a47cd9142b0b14489831595887cf50d9bd244ae92264c326e9fd3e5a4ae7b010d795a969b9619f88adb450b177515e3455d7b9ce9ba7eeb22eaeb5ccd9ec849fa8a9ba924fd3768895a6f1343c87a922bf4568c7e7a8a93d4dd3f908a5b654921f6b121a4a96c396d445ca8a66b22c093d68a42172c0b94f52a245d686886d5758a8aa4462a2a9eaab811a250bd4cd3a8a91b29ea8436aba54915869cab11457b9199eb45514851a2bab1285514854b39)))))
(br 172
(br 97
(k 7 13 0x29f2d47c586973328b3d145998afaab339ec04584ada8715a2899dbc32f2238a02b4d1499d867a27b612c34596b649e8a1a44d19293f4f63e4653d9989eaec40982d996d242e52da4927133beaacb9586869fc84644589c4d12e63e1a28fd7d4f55c9fa9f132c3439e8b98a868c7c586beaacf66739)
(br 88
(k 7 14 0x2744946a3ba4ea930462a4a494ea2a50d52a444dd27a28a294b274de7b01172b0a961cf559b91f584b94de7f2114f4de5a5154329f3792892aad454dc92d84a59eb64334c5388fa3acc51f51239525d684f68a92a2abb3acb317289afdad14b47a1a47e8a9bb9cba4f4a74552531455e7a99b94ea1731f4ccb8a4aaecf54b39)
(br 115
(k 6 11 0x13750d3d0babe8a5134894552260d2426f6196a7ad928a5cac214a772e52748ce4999459393d9bc0447ac24cd019b93347d7321)
(k 8 15 0x11536519344c126e93c045ca6e24a8955c8462a326ca0290a049e90d8a8d9929ca4058a4dd0d13a64c8b59d254490aab2029922eb44552264d674948b4490a454892e4851a253a450e244d1405322ec80acc93a9d025d121a18d94066e93a7e1a31f5be7245472c853999df49ca7e4f533c5868cf6de4850134499dbd1e2acbb2b4a79b85794e892266ba44adb0a1a1df2744cd73ad3a75172868b97a8d9929ca1c5016284962b21344c14048a2247d21468a445d9729b22aa924ea71825150d4888990abcba4ccc1404d11ca688d14793b6f0c1214915593a5694f371a361434ea21a2934543702b0a443dd125d5254ec8490a1b01529a468a0290921345011a2809175a27e4793b6f2aa62cdd0d27f613a94b5153f1a339be90134460a02689145693a809372758268872aac9d489d46ca4280e54d389))))
(br 184
(br 144
(k 5 8 0x13356c33513abce43accd44e7b4b099b0d7d559334f572b0d0c4698658961bb8a52e57db6ac73f)
(k 8 15 0xaf86a7e5a4bead2a5c56574529652d5599cf45865a29f6f125aea9699ae67b1925621a5ceb57d19a9ea95ce32273d150d25a99969b7972b0a1bad21a43860a5cef19ad955945435612e5023ad6f1df455850d2e4d25d21a584b912345434d2a5bb899d2cbf266cd085284912bceb3048fa9ebb2e8b9d688da45012854b3d6193d29f1547ca78a5c54d94f68ab09732b21abbac73346d24be96e11a61d5c5dd3e262fece0bac513aa52d3455884ea14468b95893aa525689a9ec50abb189d95d15ee584ab274a7a57456c8a5adeab14b53f164aedeb921ea5d15619e8b11ce58abc576ee58ae45f95f58b0cbb9876311a618a1bbb5c95bac364b1a2b36662fae71a49eb0c618e62ee1a4ea348691e2eca92aeee23d0d469c438ac44ea862b39))
(br 190
(k 8 13 0x514266bf3de8b190db3dc99afe3286d2499927a1a7f2109d908cd50961484a17b9b2484a18a9453966739060bdcbfa2a0243525a4866a85619c9434fcb0cce425150124b49302335424cec3392969399b21b58c0942b0ce45fd2475a4e66c86bee70d1a2873d160258642274a2bdca2ccd15366723669224f450bf3de8b191424cda2b0ce4b0abb2131a809b349bb89d3655d5850148468a42b0ce4809b349afa34a29458c90da4a42484d92431519b339c86697f4919b392869fc86bec3)
(k 8 14 0x15bca91b45167a5ae6adcf42de336969fcde7b01202689152c280b14614c5809a245d692b11f6f2ea62aab37435613a937172869dc8a9b29b972915851b4912da5a929ba7f21112c8b0268a42296a7abae54575a59d4b3350d1ca62a2b6f4dcea17391604912847b9459eb452146ce4939b2ada6ea585cdbd454de7a2569bcf6023d4689148da6e869d46892d2e5374375a4dd61434eb7726e4dd3d3ab9c8f8b99587acf66e8da488999b5756d4952c66cfc89cde4233591604d14849294b575ca8aeb4a4abaaaade4ea1a9b9d45ca6e868d1a2a36736b24e9ba965bda13467a26f3d808f730c80ac268848c54f53145bad1ea6b9d6669375850d2deb0a6e869a6ee33586739d495a6e8da486b99a2ba912976d336deb0cf5372da455af3f90991113813452116f435ca4ae2bad24e7599a752aa244d1a2a36735f)))))))))
(br 139
(br 160
(br 138
(br 155
(k 8 14 0xbb31c818adb6ce7ca847a8665b6f02196db39ccf48858c0cc733ce7a78c739c479332cd96dba2abc5d85f9630339d9611e344cba1abc53962bb6dbd4a18bb738999668f5fc7ad0db6cd17e27cbf26c9097e93818cd245451cd3911aad18ea70738da86af6d8b1a66a1c6d5626cbf2b53b17f4553d665149d304a2a76af21d2115f3d65b5c47a9e5796329f9dca8af09dbad24429424e91b55c09552eb494884dae668e04910b357a1ece17659a3caf6d9732e75d5e5a9166b7a9e4ccb367d6f32d4f57e042855ef50d759859974cb53d5e919e8c7a3d6f1675f09354d3b59d3d9a57caf53c68abaf50afa995d999673d2eaa9ac659d5562eb)
(br 156
(k 5 8 0xcb162db12266dc4659b675aa436efa48b44274ab48ab25649183a87210bf2c6aa36cd786a8733)
(br 144
(k 7 11 0xeb08b2bdd7531d62dfa9349555d5530d7d49137dac90335ceb48a74a7ae6a18892859a1648952485acb1c334af6d9d62b5aeab2eab18d49a58108d2c6ab592453a16eb7a74ab31dae27c8f2a6ab31c55b5c63d3d5e244b7aa76335ca4d64a9a874f61c1c5c542688c3274c7186abd4861a7447abcab286c7065a748b7593b53d5e61d4f022bc61a742ef4975d4c75adea9aad22156a9a2cc12bd9b3d)
(br 153
(k 7 11 0xcd19b490cd2bdb66bd6c47aa61975755953ad9532eaaba4bd430d7e59c7599f5558c1c32c6726d5e2eed72de2de9157bae3630ccb14edb2c51b4e84e98235d5f6f1d666c6d5613a458b157baea73d0d755d0c3346795f3b515b652ccd2fdaf0d)
(k 8 13 0x619562bd66d7159438d72bcc35f867155a7c6cadacf5766859b0d63032961a2872c606cb19a5789d186c72adaf4319a2adea2bc34b0cf510d55a36cdb186baaca5b1eb252c549a35ba2b6c2449d5fc9f2a6af091579767a1667f13a8f27c65abd0e2bdb62cca9916b1a374f66bacb386bd9c869535943857dbcab31e7a5fccf28b3f2b2a2abdb62a44514e4497454a359a40c27475b8b9ca2b6d621a58119e9108354d5e75986cb0ebb9accb48af33eaad731e26cd76796927b81244cd57d0c438b4aeceb7b8eb588a95259b4f8dcec52d9629659aa6cb7b8bf3354b4edae3d4599873d758a5acd636d8a9b2c5793a2fcaf5598edb1b62ad9a5fb5e8727)))))
(br 98
(br 117
(k 8 16 0xb316677d3c8cd245cd4fa9a8b13166b7cac8ca761032b44d49968aeaab6f20e89d4c77c6e422aaacc84a7b6ca7c4ca7a7e3fd2e4a2776315d4955590a4cb39bd6c57a266d89107fc0ab28111e55ac6ea3dc55ac6ba2bcb1a28db52cf7848b9acf753bcb3844a3c9d2aeab0744c5b549555125559737909499694520e899362c66e8f20e89a6eab9cccc4ed1e3f9de1fe9e2c4674dc810df6f0df5f0eeef0f7969fc8990659d3c388ab58abc8a2bcb72ac5b89bb78fe5315e55a0ca7b0caeaae968ab9da968dacc55a6f132f88de448d9374796f7b137afb2c7795e8912da9a6e8dd3d262455926e8da94c6c942ed4d4898db68a152dd6933d0a28b2517566de557d2953a0675796e652c6a2a669d9b93d394db15ea98d89b41ca998689cf43fb6ca4d7556184912a4baabb21292abcf455cb50347)
(br 107
(k 8 13 0x2a6a1b2d2b28f13242515376d90d899134ad563fccc48596194bf898ff3f2262266755c9cbda9e29c9ea3d9625a929429dcf452c85364cd4325a8b26667a7e6755c6c40913226ab999139fa4e3f855cf636d9126a19866da5623cbf898c32b7139f8bf1b689aa4a6a14af97e67d2cb994273a7739998db1b68999e4e49cc33f855c850d14fa4b6c1fe6641aa41ae969ea42818da749e93d958ab48455cf63649c4cf224ce86ab24e26af)
(br 131
(k 6 8 0x1132773f27689d2c5593661ccc7f1964d986a785499c979dc6c659868988f9daec44c9330cab7795344d9644d9eaf)
(br 119
(k 7 14 0x15659c9c8495e529b65985794b3d55cec5593da9c4c5793d5db0c99a369ba57452264acb336f0644f1abc92bb792b24295c4e8e50d2b27684c6caed4d379ee84a9a8689966bc91bb79535849da12a7c6d379eddc9d9b6559665153b529372acb357953516262ecaf61d6c2ed275154a4f4ab2cd5e2bd5b4f5862eca92be274d)
(k 8 14 0x2954549c9ea66539b24e95ec313bac97ea5a42205379eaec6c9275d92b57acc18652cf64e9da8b1b21aa5a369592bc18a5256afa983794e5bc24a513b5161a5b99eaf99857d3c57a9f3b21b09a1822d1e2dcb140d4d0d103458994b12d86a922bca59eced1b17e5bcac4099e5b8af5fc4d5627649d3b17f4f95d4c46cb795d8c2aeab23c81a992d86881a2c4c9ca5653e77435d88da568742455ea686a8b131525da9447a8a51636af59bdc48a1250d4a19c8f264ab28448ac5ca5bc95aad1b14b4511e558974d8652ad4b3b1224da3650d3355a8b27097a2a6f13549094ed2728484a4e89aa44f54384a4e89aac1ad2145927b392156d3d928771a448a028f2273f9da953a212489bc7f0e242d3c9d98689a3d76db)))))
(br 162
(br 128
(k 7 11 0x32c578a965b6c2fc4fd52af65c0c81b5cb3ab6e716f5fd1e35e7e3dd3e5854d578d78dcec658812a4d1a78cbb385bd4cab2a6bb2cdee73845956a5aa455966cd2fdaf27057b2d1bcf89f4097f46c5f95ecb6d97f32dcf2b2364ec9da3c57c6db64ed9e3d48dc0d3b6b8bb2fe47acdcf37)
(br 108
(k 7 14 0xbb77a07133dcb119a16666cadee5868e2c6668112b2edce7794f10ecb2fd3781b9489913659134dd8e2856f17f7951c2fca63354b2ff1643c6419f0e4e95f394b5ae0732048f89aecab23699acdde2ccbb73aa44b6262ce7badf915b56195dc411e55afcb1998509666bb2c81959675666f5d)
(br 88
(k 8 13 0xdb86cdc75a066dcb453db72515e4192b61ac627eaf2aeaaafe262ecaf4e5272aedb4adde7593781d1cb0967ba96e4ec23c9d34a95522ccb7ae9a222426c8946676ef868cd61d6327473abc4e96e5526ee51cea59c90d1d71396ccc9da6654d2b13f338c94f4ac8689d535a25e6e252c4e5a15e4539489a9672f72de334af998af7b9192272d0afada8f253972a15b9dbbcf740d1aa6854c6499c3454c95134dd4acf)
(k 8 13 0x44ccd2fc96a6e928db334bf998db40e8ebb1de6da0636ccd2fe6640e8ea725a44ccd998db336de21aa5a3b3caa8912644ed9ea5868f5aebdc8da062072d4dc81d1d7633472952a599aa720696aee6652c48b6ccd67865a4f391cf332272d7b899c64ef495370bf36d13679475da66a9133658a596c3496a677130de4539769999e19eaf0aaa132e723bccf9687bc652d4094729c96ccc96bdcb240c6bed42fe66a39ef39ae84b5ee6daec2966697ebb779ae15f3b6dccc66aae9695ecf868a6cb50d51ca715ecf29a86a72f727286ccda2891866ba0625a95a6edb17ee71970325a7593781d1d7656d0d4dcbf12dadc4d9e0508961adb14233c6596eaf20919ba8d1acc4c9692d6ba0673afe664cc40cac99c64284b24092d4ce1a4cd2db88852fcaf68c4dee9d))))
(br 170
(br 158
(br 114
(k 6 8 0x48bdc2779717d224ca9c30d023d4e24ed22acac4548917b86da654e1c49158875a4f814253a4250b4d)
(br 66
(k 7 16 0x59c191246131244d01409c911779389a2a911268c8418512224a6aa4e272589688d1bce04639167b868ccd2757bd426eb7f255290957ae8b7aa45d9ef5db08b39c454c04a109d3dcbb408a980943615773215e53552711eea1c086ba3c5dc6cabc88812a4a9d771309036e771b5d8af678bf236af15f9724dee910750628daeae2909013dd02cd081344a9b0a8639d6f31e4f59)
(k 8 16 0x63dc55d32e63924579b44c96e9d162508b218f2735cebaeae268889344a190860a24710f735d8ea12e66bde4d1c08c316256bbc899868b0d761b1f52691824e96f49cda274bb70502234d4b829d2b45d9023b8f759a864228675c84873debb090d73df2e3dc7bbacbe35c8d1a4c349a441d63dd6631aeae255ce79093b39d02cd1a293d6440aba68881b0881574d1a98bb2043dceb5d345565849da26a1aacc7938ab31e562ec59204d15766ef5)))
(br 128
(k 7 11 0x214f72c4b9a9ecd0712dd9a5793a2bccd3a96154c57976ab7a8f7212bf2c2db177593350b331992a62631d9a32d575f8af276bb2cc9d8a989aadee276b1739132fdaf271765794f6695236d8e27edb678f5584a4afd4f6b8bb2cdcf37)
(br 123
(k 6 9 0x25ca98999b3322666cacc691350d274ad3b0915617eab2e75329eb9b1e272119a77a8661c2fe66ab898db2cc4e956cb18e55ade5739)
(br 163
(k 6 10 0x15e36d972719f3f0bb899d7570db40eb224cb126e5598ebb759b724cb12ecb3b3e261b675ac481aec81b3e9f2129e29ea12bd574e97355f1b090cd4fee665a9244eaf0d)
(k 8 17 0x75a249ba9c9b8ab4dd5989a74759ceb10bb2dcab2c6c3564d7838b72ec73b34d79b8d74dcab899d4a48b26891246d76224a1112509a381525594ea149bb94898a731e9daef1a32c9f4dc6bc4cbf36d3b090cd127131cab177889274e56d89d29daf0d0af1ce6e8691e2bd564dc839b68f434ab5d8af5388b0e73aabd6239cd710adb4e86da74b172ce4275ae778cd35e6e898a719644cdb50a761244cab9cadb8686dccd374acc693b090bfabc948998e75a064dd13428db3ae4a72c85775b1076ba262269ba761244ccd868589c4ad2dc5593a8515e669d4e59c8b136ccd54c589254dd4f66c6d03b790946d3719a6ba27251036b8af89c86b6cf)))))
(br 114
(br 158
(k 8 12 0x2a6eb1d68492752c6c5b5d684a4e30eb3331ce26eb17591b6d8cf31c5d99661b9cb78fe24d5e4fbacabb06b9986db35e2c529863d4eb30e962da4894aeb2c255bd4b0a6f5999937a9de4959065858636d3758475aac5c6c397998c31715e666419147be5ea76718619f3b528db46d5655d5da98f530c5371aa3c9d3b2772bb08993049da958f4333e9b865bad3a162eb17665b9c5d956f73a85db9c63a0e739b69d1b25da169a46cab19c9b4dd4aa1)
(k 8 14 0x10329e9bb6cb3c8481ac4ac92b5898b28461a0767a59394dd4b0c35f9634346ef2d92ce868db46ccba7852cec29672a10836596f679592b4ecdb12157b2e86f70eb3d6ae36e6e95877d9d599d847b6cbf1b6b196850baca1b6e4239cef053b0e4a9dc0db2424af12d58a433b6792d48496a42a1cedef5b047aeca7778d92753e09d57b2c95aadee2b68f59d0750d37908cb3bce726e55bd4a1a572730d7e59ca121b8d28686a6f791869da6e95a75b61b73b20e95cb52110d4deda566bb3958ccc4adde32cbb7b8c324e61de450e9f8d24e61a747aa4e30e9eb16d8b113a58a857918767759394b60747))
(br 146
(br 163
(k 7 12 0xbb3d55953ccf04095686d5d762acc3a1a56ef25a286ab30db246d9e50d4ed714a334c72a44e686af6796313ac302bd3b5990d0d4e49caf43454a72a7d853729f1b5889c8cd30ec6939eaacd5d2d21aa7d2576db2ae30f5248ab2528af2e2a49f4a4de44093755a84a4d9d76eb)
(br 158
(k 8 15 0x1d4cc9a2114569a238a1553612428ddc444ceb54de461855c4c899af1644cc333ca76b889aa571bcea429d42588ea428ab939751a2a4dfda9ab94934696f50c35e56750c89acdde6789da9f1b13b272bdae15749275d6911571c4a1b4aea46cc733d372cea1904b3a86892844ba4eb797775908bb18f2129f1bb8859c6cc72744e976670a15da6ccfa4863c4c59a0e4ddb73b49c9b93a52d2767b5ceb54a9438971ca8db33ca72c51a2eb495c458aa54acd18e75875eb463a77a9aba4f59)
(k 8 11 0x17ec70cd638af57d87032c623efe2cc47c4ccda792157bacaf95f5797e6349d2c69edb18e8d94f2feaea5b9c6391b2cf0390877ced1b15f03588aba9f1b66852a422eca958cec4ed4f6d94f58abc1269d5e55257b5c7395331e06435b6cd2c662e7e62cbba5c4eb6cf2b23d43f98ed730c3d50254a1e9630ca95892b63481aa446d2bbaa059a176559638d91b50d8665d245f8b193ab246d9a316ab584c789aa6f259cac97e66d2435e26ac96266a044fd4b6b9134eccd81aa6b6d9)))
(br 122
(br 155
(k 7 14 0x2ec6d27aacafa54d59ba8b0959587337518b47acea19436d3690208b5595e60cf6922bda3330b7a8f0319b33baadb6328ead8bfda9b211eb3a873351d5b58a120e6bdb6c6d94258aee025ccba9755855e60ccc65d4e7b5d1633f)
(br 149
(k 6 10 0x28665e7c4995a4d2baa49a29b1666b996142f75ba046b8dbbfa0e2bd9635e8632cd75baaca78b3bf8dba193d83850a866ba7cc59ae59dbd4f198d9156f729d022bd36c7)
(k 8 14 0x226758d930503611ee679b232ceb478cb40d4cb7a8e848f735e0244d439eaac679b2a393b9eb1c36eba83a922ed09162c12ba33936af9e850cf56d1b766d7f9ea035d123493442c5d6142b32c5b244cf727ab160a06c217f5741ccb15d5249a3453667a3c292cd598cb5895a81a985d1322ee656d1263accfd6cf46c9623dc3ba4eaf808a12c44c96245116599d4a59ed74b6aeaa6a7a3dc6cdd54d1d73dcc8b14053daea046c8d98098136457a44c19ed249eb4557330bbbf949ab99656d6e2cea4ccd3b09136899a44c1a49a361149269334d99f534787b8a16c8accf5623aa9b61122609b35340868cccb0aa75b1266199ea38d120667071422cca1d693b54ee268859a5cc108a6d1d48540cf4bc94b0a548983339e9b349558f751c6898379033936bb29d4252cf49db64364cf3de2681a258f2d)))
(br 186
(br 82
(k 8 13 0x101644b4cf44adb65fa5a244b3274939d7992ceab967cce05919ed242aca4c6d379ed746393a276669689d959014653d9b89eccd2d13b2bb892b0c3194b446cc73399e9bcf692424638ce67a6f3dae9644adb27b97919ad926eb11629d99845b2d1b11666ccd2b226a7cde023233351d8d0cd99a569bc06122ad4931c2e7432ccd79dc6c8d9372b0ce6799f26f2e49999a4ccc13e8b59ccd998b38dcde7a65ccf40d6322640f265f13e8b1134793a55d9c6859db0cee5aa92cea7a6e684b1162479969d14355e4454efeb1ab36d2764ed3b499994353d137b91b2ac5bd3a8d956cb2b49d95d8d91b5598e67156638a18da6c5591e1a4896595acf14fc5966b39422a5af379e8b39648923689a843bf1a9ed268f21)
(br 144
(k 7 11 0x55976895ed91212acdb45d93b490c789bdc2ee6640edecf1aec4a3216449a34ad2861250d672bb9b13ad718950dc70235c61cec599865dccc4e95a50c4d43b68a4926eb3dccf35d233d26e26f95b4875d3eb2636921af1b50cabc4e7b47)
(k 8 14 0x5dc4c53976cd14e5d93abf0ab75a76346daac99ab119a336decf302b68ab66adebcb645be5699bdc5bcc34e98e7b9ae73889e546bdb4cc9b3593366641ce7958cd9bc04c8a02ae8f71b24adef1940456942aedb5026456d2c893bdcb0b32b8ccccf51d0136c2435ede44d3bb098e5a561345495746bcee36634d7404576de8dac3970d1bf873b5ee280a4cb699aad2feb88d74898db69532ad1b66d26661cf431d673a84759cf671d673acc5393ad795840a9268ccd1b0d799aa659d766f3d2f2b08a1675615e732302bc8d79ee64b2584958919ef0502584c0cf6e232c7799d95db459e7a676f381566932d)))
(br 144
(k 6 10 0x58d671d4a9ab22eece8953451cf7449635d26e2ad532b337999ef6d10755ade7be44b996f28650967572a6a3d9f02274ab31d534deda2e71b2bcf7112cb1eea1ae8cf157191afa964455a86e33d)
(k 8 15 0x4654d2272d2de46471286f259c6733d37c0937accf47b866c6d3f9b8b792eaf2ae9daecc08672093b58a74b6957bc8d7c0b366639d3726cb4a6e4d9c4b79369bb2e564cc65d1c53d766728e99a6c20962cf96c347ba7a19b0108b2ccc23891459202bc9795871b0d21ac6db48db324ef1ac0cf6664049d5b53d26e5659d134ac389421c48a33cb33d13abc91358c365b711b284871175913360226eb13649d8ab27466e366695c06da27666cccb4cdd2b46499a6e3093b09a686b957668f79dccc9b9372b8696f54cbcb32c0a743592e6caacb09615bd3b5598f271ae4dcacb8ac2bcc6c659cec09618dcde7a36c590c25c67ba90ba9e96248de42ee7a4ed627196aa44adb249d534dd623352b4dc99cee1a1d4d98496154c4ee4e4ec9b95aac93b1c9da664ec912c59e2866baa4b34dc6c33a125855e35cb38dcde7b5d))))))))))
(br 166
(br 156
(br 162
(k 7 12 0xc323f7923e5fa9e95b14d925652d0f1ce6b9b7811b3918688fe46ba184d9322acb155291044c7d372672ba5933899b60c4a966a846d98a256a5314622971f2972b4ddca40cdb3ac6f2f2c8b94528fac556552b11b63787be9c6f5653a2f3813948544962d1)
(br 170
(k 7 13 0x36ccd2a43ac3486e442a6968999a334db9985cb967aa1075a7cc3559723958e1b76f678e52745f986ab186b954e6631d5333462ae67a44d3354def2107be0559484ea2a58a47d3321a4e89d5cada615e5cab11b636cf7c38db3fa0661c7f2ad03728c38fe81a3484d4c77a0699a7ac315e4eadaacac4ead1)
(br 98
(k 7 9 0x274acc3486ae45c93386e4464692549915661b8111f322ace061a152ab14a4cc3457a1a72ae6e27113a1529f13ac3558e72269f266526dec35c85ccf6a7211b63950d2a626186ab54cb99089d14aab4dcb99ea845495e72aa62bca986859bad722bc972a475a567f2cd5647da16066eb1)
(k 8 12 0x13d234ae98164692912baa4a8427cc35588d39cc35c93d638d74654928581564b94ec845cab2bc9372e4c79e9125644f987092e53ad10ea2a661aac9d1814ec35224f5421d463aa73d90899c356231c89a7b334b430d332b1635d09d22522508f725caf275630d1d65f9b666b2236d43491564ccf71847d4e8bb275722753d63c870aa521a639721d643d2ca3a671336c24dd66dcf54213e61db5854f475ada3ad335cde5a2224bca1a752349d186b79569b8a15e53b6d0c3869134793a9ba944dda3590e2448eb30d4a30d3ab95896753c529335ccf41d78b9e8f733ede9989d2e4c78fdb450912d0e4642e5))))
(br 144
(br 98
(k 8 13 0x4f4b124e6ba769f1ca9eb0c738b8a32bb40d3e27d4f619273ac3ad63771739da96e729280b0c9f47893a7c83a7ac355dbc32ceb738cb3ad624f8eb394bb618b6b0d5630c75ac46ba4e9f40899a7ae72069f1ca93a7ac34ed8447c93286262ecb37387799e6bc4d3e3ad622ec41eda48bad86b91ce404aaa973d6193d58c6c294b9d78759af3d48aae50d3d4fd8727a9fd7d2dcc848e54b0abab98c9574ed3d604a5a7e9ddb71219647a956d34aaaae69353)
(br 114
(k 7 12 0x2af2d4ec59d55b7b3c5b51e30eaa50ccc96a775b2ab4728e77d3c0e754efa5bd545da3ca199c1cb4a96b98659ce53ee78b478458a75ba7485aa873b0ece2c50736ce750cf4839de30db62ecdb32dee2bd7332e662c4c3a38cb4eeb7431332dab4a973b5d8c712eaf758eb39d86133b7a744ed4d971f)
(br 170
(k 8 14 0x13a9f19a75ac42dd3a3ad62c3172e720f530b929ccb2dd3a3084fc4d1244d1f58cb4a390147ede2c59a51ccfa5cfc678f733d4777c9ca99867394239d121ee75aad1b588a12245d98e69234b0a36b10ab46ef6c893d39a9ec31768d98ee73388fa2636cbb2af5e4f0e754e6647e7f6d11a5898673d5c35d8673a9c57942898cf83a3e73a451e1d6a9a3475b0c779d6b15b881ebc39244589cea71ced0b22b4d5c53eae539227d157b4ae63dcee4b6c254ce7a7c2453ec582750e79993f4ce0232e3e40d9e7b87f24c8d22681a7c9ed4ce7cc8cb2acdb11a335094f9cf991c84f9ce275873320244cfeda2069f27f7723e49976c3266e7ab86123e7513e891767b99e49cf52285)
(br 82
(k 8 13 0x194a724429d87a12a647dce23cd251d1f619d433269286c2b4999142a7c08931168daeca99ce46bdc619cea730cf49ea323dec2a99728dac45dcc33390a4fd8e5588d92e6199ccf26d1f0126629f3b4fe3e50d4f7b8d0c7cf718f478c9473dc83ccec23df2246c57a3cb6aae53a74ab2da5b4a7b0ccc5b4a7b0cfe0231d8d31b9964473909b9d8429d57b9e067b95080ddd1a47cf7739011969d4f9016189d2e5626348dc04892c46191f4589247e769d998349ce4f8b961a744fa245cac65a1ee8fa748918e8dc045cac67e237a166581171526de8d8e730d8e61173c0b33099ee14619013dd474f58e4cd431d7532ee6930d564f63630c6b59cd72937d27b1b17330e7ac714234986ab3393d2fa59d3ba9a751b2ad960c35f53a55a3651d8e67097b788d8d98f8520299a6c8d9134b93a63b3d1f75)
(k 8 13 0x13a8d13a9f30ce70c244a02664aca125c9943493e619cf6d2125c8e48fd5d3b3311f33cf74e855a74a18089f39d133f19e0729dcc9a1ab9a148999685812e5132d13a5ce3627cc35588d39c5db0d721ce61ae467b358f3d1225090750d5346d622bcbb162ab2f639a9e7ba744491ac733857ac457966539628d2843dceb5da44539764d99e9d478d7224a10a74eb0c9ea34b15b8bb19c8113d58986ab3629d2135331d8375)))))
(br 164
(k 8 16 0x6cd84c127f371b72b13742e14809b23add495ac248a9493a569bb1473a6e938b0c3d372c37399895b04d1cc92b2e6c5af243ce759881585af3349f0224f3b4aed24fcc5ade9ba1f33c288110291102605714898265182cd137489a28d1734df02404d1b68c14059a75ba86bcccb9a1eb8b22912027a8a930d8414932604b934399c293349d99baa854a5cd37645711734df02b8a05610bb739d66da858b3d0c399a4e1229d17f015293f57450e649da6f8117e4cdb7a50a193a6f756286dccc4d9125fc9c5d9ae6185fa44a1939d6ab0d20631487187333aeb230227cb30495291304d15f8e72b699b0db63ac95a3f811d61d7535dc9fc0a046c8ebc298b6109f42b45ef2d)
(br 140
(k 8 15 0x2775b3dd3d27a7a9b1a295d13aa94354a102a962ac432d0251dea3dcd951e8ac1147548f74095d276a952881574a9a28db4ec86d7458aa4819b28162d849da8ad119e52d8617f4352d962c5735ad4b75967334a2ac43aedb4b9d8c59ec7c6d8a93294e28a6798b5b3651f685015895d204aea7ea5bd489d15820b136e8a62a04a594a27cb139e8a62aa6c2515a33714e6080be49bdd223dd4f61408c10f74894f6154875214c5153589642454a4298aa90ea429592e58a81b89a32d05be456251582b89a21ce6daa481344626baa5e5e02186ab96f670755d962809b2b32c22e6e2c5ad97d5dd6d59c406fe5b996a1d7424d5665966759df574b4b3adab8d2e3e32c8fbbcd736e8f2b)
(br 128
(k 8 13 0x73cdc619af332369f8db99a6e06bdbd5f334dceb551611a5b0ea4d25e6da1af3313b3b4df02acb148da7e2fc619622751adb0bf54b5e6660461da65629c6be05699ba949d8a51965993657986e70bfa58c3b4b6e5636c54e96d7998db35ce79b88dcec549a25b6e2b0ab3331cf3784d14152a532aae2954e1943290a2754aa934453dc5590cab694e409a3619993354d1310265166a79b9815a4ba9d45a5ea66a14b88b354a96573d)
(k 8 18 0x6511a48de49ba3e99a74ada3e9986096e41095592a937266e5bcd549da6e5e66668499a75ca3444cf02348db50a7448de6aa75133b097148942a50e5c4ad20f53290aa910a9d10a8d1cab92dead873a775eab89db694ea1c084eb0229c71409d429d52408a9ba9958252d37137bab1b8956446da44e9533a90ba133217c9331eae36d4eb6e05a20d24f98ebb3dca7235550a1245767baaa850ca309734ed22a513e6089f49dee6794e664910eaa7aaa0493a6e27cc32da53942e7187734ee66e510a29d1a7289129eaad1b0cf4bc891185793e8585714ea04aa186813a8a90eb990e468d5c91428592a54b2d13730ec2b4b12584d13049ba6696986f22272d2873318268c7ca1a27374ed14a5899dd4ea2677126f61a2971968e512240d867a2770d2f24cec32d27615272d857199cf6b2d9))))))
(br 172
(br 156
(br 104
(k 7 10 0x8fada9d4f41869d2c63e2a661a74ceb0ab1a38eb9ec943dc30eda4ef0b334e875d1cf726f335896750e7ae50c322481a74b18f9871fdee274b694eb1998c3957672de7b5519d61555be9331871f46844d1a9d4488fa367a1d71f15272a356345)
(br 88
(k 8 13 0x46b9447d4c47d149393b44d4b8fc34489253a8faab09a4e8fa4975a2447d2e8531fc9e95a2ad1481c9475c551a0d23e8babb3ad4ab91454968e26f4511a3ad56662aaa2c4dee0eae531555515cd4967b610b92aeaaa2a2ad684dd5e60561759764517725c292545422dd66dd56421b681c94c519146d16ba2ad1336e1a172869565d1d699a3dca8908d36aba2952539985574a947a1a32e6e4cc6d91f99a07990db47a6e86e0c9e2ba869532524a1b57247a1ac524e8fd16ae16f43537e2b0ac5556da41c57b631f4962a71)
(k 8 14 0xbb9ce61b4ac518f854549ed1462a2a0dac536515c28b9b690f1865cadf5f9eccc5b53d62cb436e2a27ab9434a962c941ee89314d9c28c55549ec946cd1552555453694786d848a93da289d928c52c34522b716b444efa2e89946a3e9be14da28ae70cd9db0ca39ee6bc4c739ae83b2cdb86886c946cd14a2a4b71ae8a2b64c8ac213e651a54ac51252e86954c9f529454dd1b3d24ab8c55529116d5553a2758a13ac78a907314b789f99b959d0a551c5298a72cce6e2667ba2b772269ba7d564558f8515663ade2748d27d53a3a2b251d68191340d774f846b2d03a997325dcf55448528e733d47929ca40eaa8924a4d976556064cd869d16d2e94ac52da5b60e18ec315eeb92c5492ada1f525aaa457213ab6b94bee1473d556f0a9a258dbed1cb9aaa77bdec321)))
(br 144
(br 138
(k 6 11 0x224b9b4ae65cc892e6fa5f4cb2ecc38f8bea745893e61aad5380cecaaab655e3e274ab187532e60f33186558d730d7230d8e2770341ea74320e599862ad973f)
(br 98
(k 8 14 0x152409129f2c45797627d224eceb58a025d42147980a4b9513ebb986a54e899a7cc32c5564ccf7404a1aee5d1d5036114e6daee2dabaeb440d3e29f2761e5492a953a1873f1ce4fccc759864f8af3adcf3b4784b95eb12069f24ec355dbc9d9434ff5a4cc61ced3fca96d2e897112bb1748f52ae4ada3e808b3ccd01738891d74f32d624ed13197034fcdc23d12428852244632aae202a48476d2e6ba995570caab897560b492a946593a32cdc598eb30d76812e4b208fbacceee4dd735b52512355a194b5cc99cdebb53)
(br 114
(k 7 12 0x13b1578996753e76a1bdc9ba869d93b679ef5b2ea684ea1d69f6255330d3a1d69f28649a3553448eb36d63472aa4eeea30c8d26f533a845a769f2cf7720f534495b2978b59c93d0c5bf16a1dd452d0744d37c5ace2ee876d1cf554e90750c73cdd6333)
(br 170
(k 8 15 0x16e5c95a89296b126667a02589134cf5e4dca599b3f0cb3aec333c193c1cec32ce662b5b624e9d22606a723e7ba664cd4e809771d75339d1224e66e545d58db440d274e8b95885d44a449b875d4c27666c31d6b12786915b5315ac32c6da24f0328699b0cb1538f71a2692345998247d4c57a3eb130d22752c23aa02207535dd120cf3dd1fca9274defa46a74b09a275206bb93e73a2455c049e19e7ba74999767b8f7bb8f74f9ce8911301b687513e73a2522852869b8bbad96f2a658d6d9e54cc32c68f25)
(br 82
(k 8 16 0x1d999964b9113999ee4ccf7b6d848f93b6ac772aeb9999ee2668fb0f2a4de1247cf719e5cccedb852866b87d28ed72329bd0d9613b999ee512451f750c3a397d6163f2513b13f37c29434dd53ca88f6149d93b4f9865cea795b69371ce61a2eeb0123e7ba328097db0881c7c5ccccf7465012fb614f91a4ccf7465012db61a9899a7d770b9b9f2b7d1cebbd770a51cf72ee2b6a673a2c73ceeea2a74725ae48bb4ec7e4a891031deea92847dd5253487bc4cbb3ac569a6a64ccb3a86bb47c93a7701619d46595a4b5754944b927579d7611d75347953585852869ddd52d276ab923254e93b4b55d495724b55d2bb855d45dc966eb1)
(k 7 12 0x62cd728649e664dd3f50cd3771824893a568eb2ecae2ecd353206a493a8d0bda76664cd435da02c314361937759379dac4236022af951ee99909344ca23f33abdf53a27d7739d5d1565c97435cf74faee73df5128515a2eccf488bb33d4711a47ccf4f9cfc9448db2769ba863bceb36e8ebb2b6a3b3cca8c3a18e79d875aeccb9bc7d3a4ed372769bc7c5d996679376dd1c679376dd6d6325))))))
(br 164
(br 104
(k 5 7 0x12375203451554e89f54d132d075488cf177470f2a597f1f4ec942a666c288da28eb36e4b3d)
(br 96
(k 6 11 0xc326ef50ad236024ed14234ab11b451975399a4f15049a3676a1861d6d764ed438f843cedb23ae8f251765149bbd66628b336d9d73d186266a755dea3acdb92881aaa8b2d)
(k 8 13 0x2744e94554b15150db93a6f0d0ea46cf41d70653cb4314f2315524f4d72e4a2bae3e28a62cf6663ac365867527a6c9765b71125629124cceb9e9531254e95ac33a925436fa2666dcf51b611b630dab54c8d999459d9455d64e1453b8a1d151aa9ccc54d97278a84694acb2771f14b6dcde1a4dc599861869d26eaf2ef3239cabb6cf7c09734ddb3339ec044e8db4dd3b2eaa2c9d8a8a93b1b7278685d0eba98d25d4c5619d4baa8aa5968c5455855167a454b9cf4baa8a5d54552cb496a1a8aa7b1f14581a764f5d725b88b9a1f3d16f8aa1a9ec7c315155561a4ee7b272966591f456864556f9da7b25c889ea94a991a6194a62dd58511a2677739cc352d1430cbb9da0675c96c291)))
(br 128
(k 7 14 0x156236de236c2604c1a9ccc8fadb3b27e5298b27185204d1ba8a7aecdc9396f54e671520635e7614ec1574d108d54f06c28972ef32689952354f09155b5a871599817f53659870d2cf5d3464e5dcb11b6e79bd1461a269d8b3b6cb3aba688a7b8d0cae962bbdac35e8aab0d736f26b5aaf6f2aa40945556e268d84739ee6bd4e6635cb31cebb16699b6e6f3d)
(br 108
(k 8 13 0x207372a630d1360873d4d3758d0c7395728e911c6c230c72a1d136090740c5d94ae758cecae9ca1cb95608a95bc72de4c115ab1c8848962e52a42a69795296c24cd37849614fd3b161a5c9d37868ada870314348982d78ad1449d862c5530c74ddcebb1ce6bb0e7657d732af252e7274de2643d812c44087ad7d37d48b172a1f611cac116187ae65ad6f586bf7199cf427f7754cc3488a9cf6e2609625dcc32c458a0e6bb2e9628a7294a3aa44712c238dc4b8b0439cf7b08f738ac6765e4811c43890361145bc8e239cb3b0ac472b06672d)
(br 132
(k 8 12 0x2357911a48b9485091728a9ccd3b4deea529d45b666c294a9d12747d1e4ea6ec5034ddc5d6c2c6d4c24576c33a961304d129c912953a1d4a52e2b09c58b2d08d7a9ca54c61a3e93aad221027ad5582235851de759b75513748b95a243ca5314afa1ee5075dcd3b618a773d545298a244a7aac9c5298a1d6ab2d18aaa93f72cdec33d12d2ae8568957154656094b1ccbb48827aae54d91ca93b6451ad1073aa4d13966639e6f619e8b09c58b45)
(br 96
(k 7 10 0x999ee815742acabd4e66194a79bbd450d025767a36ccb30ba115361a3c94a19ee1b6bb3de8e5e4a9a24a99d66659d439eb94bc88d4e87754c8d58a7a23e27aae53ac53d549332ed3d7293d08dd8ac6bb45)
(br 72
(k 8 13 0xe531a751ce2ef45bc8cf6171a891479b9479994551e4e14e8736d139db14515377290286a74ae99562b0a2a457d768a4ddcb3d19e7ba7a56d3d628e55158d0cba295372cf4a2aa6c5998c528b3d8f82ad5e72cf64b912f29e9532e58a5bd4b31423cd2a55d53a4f4a5315759687b97ec58f85cb145da764b7124a61575c6842df4a510a6d4351233cbb3dcea17f330eb439895dcc36d97f5b51c3ae66f7628f71ee62a86234da40a1acb1d636a1a8f4ed8486a8a9291a3a94a294ba166529d4c51564ec9545658758fac518a929d4968d22eaba86a951eb110a4dc85bc9752eb8d3a8e5494759e94b49d370eb7551447c953ad1)
(k 8 14 0x3144b42ad14f5448972ec49efa2eaae856285dd4cc33a8c55143ab967a2dc99d5ca74ee0439d777290a3dcbeddc43b9c7bd4d8a2353a28a729748d18a92dc67aa90ea6167a1d53db88891d6c2712ba8693a575ea9295da2961434aecdc47d2d4793ba513a9bdd423c47cdd4a574fa46bd4b1a5a4dd2d529ea32cdb3ac9e47eae53d143ac9eab94e368fa09eabbad02c507323c81277064f6ae53c9552b10ea5d446d15254e9855d4bea7b45c088d26e9d4f48527a58d149ec9552d1)))))))))
(br 184
(br 144
(br 156
(k 7 13 0xc2a945751f531ca6297730d4aab27a62b0a3e922b68beadf854954a9d31a9e93ac719a528c3558f74f6a63347d5b58f910c54889eb16da44d075bcf72faaed1d3d52d8424aa513d52d8466d4d1e31483c5452cf55619a52cf58e5b53aa116d4ea7a274cf51d3d9289d4f5ca57525634b11ce50cf45da069d528b69744ea958ab9)
(br 150
(k 7 11 0x56c99d4cab8a5adcec99ab74b28e2a4b13167e2af13a5d548c93318f5ba58a998f1341e7e44e776d2dea395b9dda45daeec0b5e29777607062ed4b5dca9e052258553b68c530248973551875b122b69812edd7531234b898b7b03990d2a99864fa44a5a9d6d6b94b1635b1ce6bd4e773d)
(br 158
(k 8 14 0xdb1b659ccc739431b2a6b39ae2bfab65a3e35ccb47ee62b6315ae77dcd1fbb95551cb9d6c24515bfadf531cb4bc0bac589862c38f658cb30648a87025554b54e3e604cd0d750ebd830d7a992535d55b097291b9c4c89ab66256ba587bc4c557027397f5aee6eba98509975552c295b6245d66b99b738d853a2b9506f35eaa8cae6a5e048f98329d42a51cecd6381cd4d832448fae71330cb9c6d734f17257461a335b2d74bb78a3abb695cc529cb4b8d8ada976f638759af193137352ea652ec33b296af999454c4b1439aeec8942e5a98a5bad3b465991cb535c93f52c56f17851b69dc549fa96e56389db149db96c36d)
(k 8 13 0xf765cc29cb5b296a197373a06316af331cab9a973b186a1a322869d635ca55d3f2866e6033b52df4a1a8e55ce79f95b232a1df6777513bad93ba3c942d2beae72550c62c04b9c7e761d4b15d45bd1e30d565cb151599d74404ada74a9b1455a3eeb05ba74c54f98355c91588cb52d4361c4c55972a9db66633d252df1f1165b95389aee32cdba7ada55d9b010cf3de9e7592566ac51509db7ac23ad565cb167f55))))
(br 156
(br 88
(k 8 13 0x10754c9d2e49da270d13a1893b44d4f3361b850eb4ed3d5757223eeb4ee5a157b9abea5db53d57666e52768989db3d724fd1358d3b529474f59b2527675913b78eb4cea62be1a1d6af1e47d174a55c85d12b5792e7555b149ea4a478cd30e1a3ad564ec543889f1e5726693347cd93e93a4f44e9731f07643cde615612a8718acacafa1f254693d2beb4c7c6da1e157854f6d32b1b7252e837cf437a1a2ed724ec7c54a1a3ad724ecac6dc954b45)
(br 104
(k 6 8 0xbea753d16dbc91f2e7334ea7ae527a4f5732509dc0875b0d2315099a7475cf51a5258523f79456fb45)
(br 80
(k 7 13 0xdb335152273d06c93b451966ca9454c9fbe94ac57b82368a4c9d6f752cbe91acd8a855972af226f72767b2b2061576329f2b50c50d773b7b8c33ac72a1c2add6f7a589f9974b50d2b9e852edb731d74f2b53d89c7c778ef9d9d632ceb4edee314e55156d898ab1870d275b62beeb18a539b6d744e7a5149ea951566ccc2a6e5314ea2e89f27ae54354b2d)
(br 72
(k 8 14 0x12d4f48d2328fb426cdf4b096d575b58685bd3347f223ca3c27e26b9276fac512db38be5250d308ea6c827e1ab0db58d23f2d4e8cf4343ca7a9d6289eaacbca744f4db4e95749061bc98a0d21d234339553b0dc2a945291a525de8986babccb52d5f9e852b149d296d92973d958899ee30ce75fdf4274aad39af4b2075f8fd1444ccda39132fe3e3ae7b251662c6579ee8d174929ce8a478af1ae66acc95a3e92aee1a5dd531d69f27ac35588d7048fde53b15)
(k 8 13 0x10789a7675a9496c249eae45be9e4ae8ae730aa29b2b784edb55d99a7b770bf4e9b217f33a39459eb0c4cd4a84a8a9ea34be8cd4685e5ee5d984189d443d7659c1d336f253e7b8552981264a90c231cea9ea944ccc29eae5ca2e48fa8ebb17266b3e4a3dd770f752afae730c8fa4a0c48530de42ccc311a52952bb738f724abb33e3e65cf49ea3e23656d9a29452ac7517d17556a2aa45f68a9912e434ab5d8bb8d2ab54a944cd2b7b92d898bba585d2967ab9628c711b811564f4bf579366bd144c95a46b362a71)))))
(br 164
(br 158
(k 8 15 0xeb30d6d3d4b91a1a2c04778a95a5d6d1083b98adac333bb8b314f599571b1ee2e5debb1ea8394b6bb2c455457b95f5d98aeba985d99659cac5dbac6b97275ccd3e514c51ea4cb0462a843290a91176b961974628c5b69154946054248b15d6a792513248cadebad050ea4d2b6869236c34892b4cd9a245691332d4adea928a11ae34e0419ed7a98d13494f61a44569224cb36ea10291629d44570abaa8a1af911738d7a94f1cf4518e5dceca2b6e4a28473acc30e8ac090f65b5e56169a2cae3e22b3b161878d7a5d16668d18646945229455492b2eb3380875d4c32ea6692de8d98a9294fbaa8ac3276959d69f13a2ce368d488112e46395e669ce6d9d7451695dc945cb149291b95a5a26666b0dd542a5)
(br 150
(k 6 10 0x75bdc0a162dddae30265b15d6365ebad0d7bb9862e5255d71a5dc9f30ef26c974436ea62975314a5ddd6d6b95346dd633cf7365ea751b29989f0c4a928b0d48862b6d42a5)
(k 8 15 0x122a561436d574fdd6a7b14669ea2a7334ac99d844ea454b6d19a528eb62852a743a94ad9156c595dd46188f4fd4f7a95339cc319a48a360e5a56752d3f8f8450db35d025d14269c6f5998a46daf753169daef552c63ae9652d8ec5db4579b6759ae1865de2d146394236f168f8c76b8b3284d7ba93baa85d996f736c6d99a5fb5e8a8d959451452adae54e0e156d795b34a2a3695b6ca2afe6715147456eaa2aaa52a3e5b4c68d7336daa51aec52a661a2a6288a98ad7bb919b1dd4a993e61adb550db4d852a44c15f94bb0d16670d115a2a8611b452c23e9ea52d6c61d1db658d4f11a689828fd157e244a16b425d268d046a84918aaecad88d8a93b29f1b48b3c8ad1d9b25)))
(br 140
(k 7 13 0x5d27651ea65c88f2750d2e54ab11667597e588f70b3899b6bad6d6f9f9575bc899b75b9d9835e45893f6f14a62aea72ccc61d6e9761062ceeb6a394351ebb252ba39ccd0732bd96d71af3b99a3e2ecc52ccef3025dd22eb16e65cecd79693f23f4b1d75d25a4eceb99d4d564ecadaa6296766bcb49dc949dc7ede0c5811ae7392da98a7b79841748d42a4a62a45721032d47d8f3d)
(br 128
(k 8 13 0xb1c099b1b4fcb6ccc50d672871f9d8db35cb097ee7196598a53028d6d8bf52ccd6bc3435d1b5aeaab3c56662bd4b14b6915d52cbba9aee2d6bb46c245995e66c54a5ad229777469094558652d62db15e4d8b32bc9b30ccb2661ae795d14559768397714a8d2c4c36d89b2959e2cc4eb0d536b861d9ca12bf432963361fa71662bef54ee866f0739b6f5aedce561b67ba34c32ce7b9b6a5335131b673cecc194ec0ada54d9a1cea93529d1526097442e549d8a7029812099a8da284fa74af3343651ba2aeaa952b5e673d)
(k 8 12 0xcb3ac274c58fcec35e3ea38689028551d1f4e86bd2db2196759ae7162cac659ce39d1fbc8c10d24110a794e91f32d3b6287bd7cbb9af4b6ccccb6aaa15327e26f7266bf36e7e364bc9b25d11f59d3abc9b3950e248a968a56cada66db2df67161556a6739674fbde7617ec327c7bd4e8e214abad6755e4c518a5e4d92e86095b753a8a952d84365797145d294aa14a9d314d9d38eb6bd14bc9b2629613adb6972d))))))
(br 190
(br 164
(br 144
(k 7 9 0x16d27433d1f9d8cf1af1f4893b5cc945ddd633cef4064e35ceb26693e8501b6d544ceee9d8d39ee9d24e75d5702182754945df538d48dd43ab1a808bb47d479291b2da9da2456d1f9da749dc070a28f273ac51d334eceeeaa5)
(br 134
(k 6 10 0x1a15e501142246c24ef02123810d74ed2250e478ac51619d848e471a8089da6f812ba1ef3b4df02c8a458b752c260c942ecdb44b1abc853ced6d808c8a44a115e6399b013aa4b55)
(k 8 14 0x35e6695afc35e8a4aeeacd0ab59a8699bdc9b8a92ee66db0b93adee31454c05b6811334057e214a96d85797275ccc62cadef612762fcf74e937c687bdd58a4cd3b2eaae8f74cb158dc88db3dec29112b4cdee2459a5f8912a66690e5fbd4ea1ae8d0f74ccc244e849d3668ac1191a2aead11a2628644c1b7ced436ca3ea38cf32221d82b0b64c89a31fa58c133cc50c13451a61d1db647ca3d84d128ec15fc94c298a679b22e4ab8f86c98b457b91f1122bcf76c8994ed14c523e7bd5702266db1d69da4e5cbdc3dcd94294acd1124e9b25283a93af7aa8f71758b8123e998bc9b345614c57be45422fc628dbc2cccf7b08bca7755302bcd15a339)))
(br 156
(br 144
(k 7 13 0x91aaae4aba965c99a928a3b438128e99ae5ca6d5a139525528a9cccbbc7c89bdeaa890a1728a9ed4bb9cec8e86aa39cc3529d45291333cbbc7c89bdeab8d1692447b8d25cdb70a30c61e0489986b97291f24ef7aa84ed192e6da4cec2e50f7b0ad38552a746b8d7334c3b1985187732fcafc1cafcdeda2c630f3ac2ae4cd5b6d315)
(br 104
(k 6 10 0x89186b4ac29d2da5cde44493a275cb8549461c548a8efa58ef5f9336d9877bd547b93ea998654c79189ce90bd10ab814e991bc8759b67911aa9e451345)
(k 8 14 0x61aeea9d1462d55ad08f2e58b9905cc56da1fcab35eab0d0b1b36663363e335b35d11e49555a9956454b195ed9a2aa43148a8893ad561a1b34554e04152bf2aea5b6e66425812af5330a62b0e8e4ad572aecb95399ddc75a1a4ce56e77b8172e52a57e6da97330c34cccf365ca2e4a5c2a4a62d1ce21eeaa95330d8b85185555eea3c34a3d74aaa4aa948d848690d394a921e962ee4fb9626187336d973614ad0e715ce55770a2e6aacecadee214a518699871266571566835d2ccd44c4fce5a5b64a29569383ae8656f728a628f736eba294c58695244d4b36dcb331b15e59a1965bcadef15c884559b9913b62a2ab48999d515aac348f92713b2b7ba8ee51ca3dd8aa9c0836e6f47226395b73322644e6695bdec2a1)))
(br 144
(k 8 14 0x3bd372c7432764eeeea9b3c4e89dba9b913aa1728891ce619d42451e6bacea1a754b3314a52dca27d5330d26112a120e30db665a3c7599681d9c4f997435d8896255317665a069f6798927c5292792b0d4f4713f2a64fcee264ee86f728e9b94315293d1ca3aaed2b0b3b2773752c047390747ea60b344f02b0ddcb19662cccbafad6e72069f1031aecbccd4e6e1d7530eb4faa61971361ccc5d99e929de30e0327a39275ed852c6b694754e4f991ae93b02488d75cee6865bd2719b8d45493d1d5f31b911ef619fd5451d4b9995358e862eed71970928ea58bba9bae6e2e4bb33c61d1d011ce61b72b4d0cc294e56d7650cb354d9e80cdc2acc7c28912e64a2247552c7e775d)
(k 8 14 0x13bad8dba3d840f7ae9a33b4cc235b666cdc99a6f7980d54a38e589861b15b63149d49d337b872a7c99a76d924a9986db94a9bbde454e66197535de4e92a76c517754c9de4575629334ec89cddb25d53b81488992b4a90ad47a866ba24575eea38cb39e67791ee9d2669db424dd33c0b65822ea9d5e5a23149d4ed375e5692f2314d948e44958d99b97999b049da6ec8ad24def2284854eb46125dc8d39cdb1ee8988d6dccc39d7e4399a2cdef271cf371cea98d1bb9772a55d938cb39c6ddde56346779114a4692b4de2a36ccd11b193686bb34db5499106b4693319ae9334ed3768e04a5ac6ae8b3aa4d1b5a8e39cd7a986baa55d938b3ddce79bde439e6e2bcdb2d6e7959672a55d939372a6ae9a33b84da60345))))
(br 156
(k 8 16 0x8d6b4c2aaa23cb91b48da2d2446d744555654c8da2aa4aaa8a28a5d235996b4da54e04728c28d94f69286953451ee9ed54a2949c2a7a2e6aac52e8e5245093a86c98a2a67a5d07b9773d3650a54a1a515ca8d1d72210d3abdd3d21aaaa7a3ab14449b29e98a2151b4511ad6a7ae5c0a843967644d6b2975f0eb3b8f85cb94c513b2e8e546d15ee6c90d2e62a0449b245434e5c2d1472da427ab9334ba3ad54d68eb5dd095d2e4395565cdbc72845574a99d903afd14556770d1456c95d555ee9ed4f2239472a84a2b5a5161a17475235ca89c0ac4668c6a44cd8a87d628cdc28c2b36d252d775ad3b16b8ae1457ede57e6ec52de63b96da614b6b16bb2112227aa3db5ca2da852dae5c285c9223dd63c0bacb4adb3b8a8b10af58dd71530ef71225cb033daa93d276f710f2dd3b7ba8e645819ea368ad1)
(br 144
(br 174
(k 7 12 0x11b166c1dad5f1d75317593d1c495152a6c5a5925b4cec455d61231b1228ab4ebda9eeb1ce4693bd3af6a791539b6ec632d771ce5893f3b57d6618b4f4ed5f18abad1e0614f9dbac4554775a96cb40ea737)
(br 164
(k 8 12 0x2378311e6ba9c8f9767d19e5d8cfd6847aec9d3a91a9113f51f1a635129eb345598e9b9731038dc088d11246cf444b325cc75235038d66875eb4a9e94b78eba9875cdd038d4894b4fc36d9a6bcdca5a6eb9ceedb150cd9e89d9876d3350a16d336de63d2c9ddccb1cde2b852d64b537a9937a39734de7627773167759af378a88da464b752ea4fd37174753e8a994f619d52254c57d3cd730ca5b0eb9ceedac5)
(k 8 14 0x1d542e513bad88935aa172e048a88dc2b3455cea0b39af4fb9aae75ca8ad234c1aae53a84e513750b161263d3b55cb3966629af731ca62a852254d8718e9dad6a9dcc316b6a9cdf037526e5ceb6a59572e6abd2d5bbb8a5cded63149d2aea5aac55e2d37296abb1e7622b7517f50b147598665a76e5a9db448953212972376f12663aed813a98a142854944ed1250b96d233c9fa76f719e7ba14b7aa611f533ab144fd4b558a16393b3aea6e5b6cb4406da2776d0911226bc5942b3cf5ca29da91ae9133c35d194de7629ee74707dd48d748d6e4a13ba3ab72526f6d1a5494a5e55d654dae35d5b9dcf58b61)))
(br 164
(br 70
(k 7 13 0x644d13238512b4dd522a5616342940961605222a5a2f5177a5abec08d760c6bb0c5798e5d99eb3b08ef36da3452ea1829d3668b191ea54d37c093754d9a1ee6de05023347ba045c97757e8b91488cd1ef45191a2aa4c08451948966a05831514527a81488cf2ecc2a7448e36c22e58d4f5a3250cb3de7613a80cec35eaaa2cddb70d)
(br 58
(k 8 14 0x55475a56b340c95a365d9d61373b196d71a260bacf5335264aceb24b5f1ae7a99a75dac33ec6244c1b9cece6284c1418afcdd3b4652d496066929631e5675a0627ad726eeb3d4cdb593749cb9cf6be0e76315e5da0d031b6a5a7ab39db9c13d9d98b759af7531486d570220268dd4c51a355b68688e6c8982eb22b271ee738d33b0c59eb5d221b267a034b25a9dbdc2ed2260cf5ea4dc60a033b4f59b5317e96a7e3167a4fcb098f2bbb8bf4b4205d73da9903256819d65d1d6cb2eb4f4368e24edb52c92991346ea629eb3d33676c3)
(br 214
(k 7 11 0x5b581334c10cd9ba4495a6ed12c268c9496a7a4ad37808a968bd475b224f542496c280b14644a9489426893d25a9eb049eb45017a9854b42a522509a325428892a4c130232a4495a6ed18a892a1aa14058a5d16d33495bd58531602609374647acf454c95a245)
(k 8 15 0x3dc3c9b67bb05011b628b197b96d2a4759e67ad128aba8db3de2a4de1a968d2aeb4534abab144c90b153d67a31b2d4f495a6e2ccc24cc54b3af2679458fa3246cbadbcbbabf458a8c31968f97667d4e7b9148859cf4868f533502335325484ca0523151538a9153653dd097757c6cd4f223dcafe9575c0d146b889267324ad3740a5a4ecdb86d55822a44eceb9ea44b90d9d2adaf504faccc39e8f76cd146ce145c90a54853c949ecad3740b16c2554aac34335b29ec9419ad9928b99ea145c8a9152692e67a86b15422ac93e6465264a92147a99a8146462aab0d1ea42cf602264a92569ba4452cbf48973250f548ada615255c8f55d7033d465a25d))))
(br 128
(k 6 10 0x44c5a55d616373b1ead98fe55ace1748d2ea751ea855095336ce759cac2ed1e6b94236ee6a9a2659cdc54c68e06769f89d9af812f2cd9b88b13b5998689c9ca996689cde7b55)
(br 140
(k 7 13 0x6c8b5d2dee17233d5b51d22e527e53d9e2c68e2c6b68192d84c0af231462b950d08144d84605ca910f7449b2c10c140848ec561cca1ab12e861722b1362c118abc9b23159943563611b3813472a1b4e54346c93a812444e9136cb04b0922609b2cca1ab12f258b451b451274df2a0aab1468b192d74cc9ca36eba35a6d39475d7492a3f914895d514e560875315625e492dd446d15a33d)
(br 162
(k 6 11 0x13b2d31f4dcc112b30495a472219142cf5a2196ab9b32b4dec3951725493d61462c34a921a54d8591508e5226a948979365825d0c1247221b32b4dec21379d95f8fcf5a28d)
(k 8 16 0xf55544e9644e91ba92e44ed3762832e3657e569bd5503612aa2349f394bbd564e0abaad74e52a6765566e11fa991b5d2a4e5c8a44d6999164812e8e0a04a9645614687349caf25c3d2443deba4dda1247337515db0b23553a8911ee95923550bad0e14aa9ae3f97cad4288f9d5ca23641d4cc344c9b97c3aa4d8aa12ba1b491264a92c2817a859574c08ef136c2810da2e8813abd6aac135a228912e8a9468a1234509226651b753a8911226d2347b9d66d9d6aa3adca26ebb24ccf47c67b949be14759ee4adb75542b4455d539ead2173555d4a3ad2b68baaaa75214c59ea87021d5821821d5226d0d92ea04a915240b0a853325498d5e4757bd543ab16c32d))))))))))))
(br 157
(br 109
(br 160
(br 137
(k 7 13 0x56eae99aec55e66b1152c526662cc513354ddc62d53bfe1cbf9976715257a1e7e5850d196c3c6c5497657a1c77a789715286a42af2ee6ecf27e5895a689820a58ddc5764953f40c8ac6cbb54c1c9ba063144f9de8195e9360d5bab8a2c54c513a46d5257b3e7e2fab0cfcb0d5e66d713e5784eaa67e2a4909533f2a3372b6a8d3d9e4dd4f9e8a953c54cdd76c7)
(br 149
(k 5 10 0x29ec263b173d0a59ec942c6a262c65010f79084ebdc3bd56c593c242df9f4dd5e28d3ea7a0f0d)
(br 147
(k 7 12 0x27e466931b293072376f232848b399f19b7b145195663855bbe1219f67575494dd8b838c50ef53855acd9f7b2de50cb36795f5d1422ed6662d26373d2fa9baa628d2d8d93d5554384bdc54a8629c37b5ede18e54b3ca72ee0e1664dd8b6f2edce5bdd635ca9d54b795f437bc546bafe425df33)
(br 129
(k 6 10 0x1672025d8de4b53e236a567c1c92a3690d5c928a94e5338a8aab5e373f23696ade4b6024952d486b614b1ba8d3c46e021af6f146af0a36ba7e2a486a337)
(br 141
(k 8 15 0xa49265dc1c5dcdc6b8c79bdfc2960257549b295d54ea254533738b0a94cd7b8f75458f5f2869b9437b9495854314737187570f742aea4dd578a9bdaf6f0e6a994650cb08c59e97146686a4c1c4794e598d2574a96590b375284990a28d4e59cdd9a28d435bc59cdc51c1c5a68699967576bb3c4f465d0dee167576b8e731c51b5c24a5298e864992121c6f51a9ca1946cb0a76bace6eaf14a90a5a334bb3dca4b16ca2ea50ecacf2c2c5b786b96765495552126bb146b98a19ccfa18af59a967a50c5d54a62cf555a88aad5c5254a62dbe66ef2a25964a4cc35d07b2c06c2406aa33cc519f01a4cfc4852dc69714fd493dca4b16ca286cf0d767b16de14a57bdc63aec3bef65aee2a4a9c51987345666be861666be1ea6cf9e8a921aa4a7f65554a4b160210a5f53d5954b71346a34f)
(k 6 10 0x2942966f2115e5cdaf151659c9953d454d647aab26798b652ae3167f5b052aa4e5aba973d9296131c528b5a945db14cfb28a331cbbadc365b07))))))
(br 166
(br 97
(k 7 12 0x484a1cb5274ac938af53e36a71458ca72b11ae90a5a14a2ce8b0f95c045892d49d7680d6c43e5a31e568dd4449e42436924ae7221ea32ee32c50d78795e46549a78d744e42958c793cf43bcd7898a4a9ed78da4f33)
(k 8 15 0x10d425510d799c4d274ac5cd4b52aea72c842bd9e46cef41d4f191614353d84a922a29cc4e664e64e958a7aeca7a06839dea78cd944254986854c25493467a4e64e655855d4e59094f3465621b0921b4f3463389113909214e64e4e50f49d21969474f6563163227b27464a7cb4a7caf122732727287a4f2d202a4a732b11653a1268a9f19b2a7c93907d79073dd22ab921ae893b3d3f3bc7babda24f51948433d232d4ae9e4b52799919485272435d29295a3290d3c59976d124293ccd1a49d5d0ca7ab446798a9ed3c93ccd3f5320240d1624e8da0ebb3dc93a761249d2b18b21ae92b15272a432da792b4b51915e9fc6d4e29f2d49d1b99b9c95a7a29caf33d1343e5aa88939f48da9c436ea7539477a4ec590873a4446f0ea734452aca7a8eb62d3e325744ed3c86a9d3334672b1))
(br 172
(k 8 15 0x53c81a9cbaa8ad11571c6c2609395894756da22c5652735b818c755e272514a14ea58093f2aeef35c5db1e2650cc733c28d3e53dcea9986d781c8429ca293ad7818b335c5cdaeadc561e28eabbbca3b3cb7986b2b5e2733162182bb33cc5152b1c1ada1079eaeccf31452ac52241d4e2c2638bb86c1cc1922abc4c528b3c189d48aaf0f848f728f03908e55c521346a214a81c34a8c4d0f9ccb4c09823151548862962c35ae1a244c172848b1492ac4a75483aa7abb2c4a7688aea678118a86a2a9ea44495155da7ac124a9eb46921de345ef0d0a5316b703908f7065b2922bb1eea70e7929613465a9d31450ef6b3ade63cf61213668c34b2953adc1e7327)
(br 184
(br 144
(k 6 11 0x10d26632e8e7bad25cd4faeaa21974712253d3e7b1b2ae2bcbba3843cfcc3d3d476789f13f3330dae4fd4f63c4ca3867b5eae18ad72beb4a96cf31e9f030c7759de29def2b)
(br 140
(k 7 14 0x5db0d6b2cb4f3442ca915bd6154e1e30ce78dccd2b0b7c3d1e314e518a58a961a1a29f2c55663ce431e7251d5bb09634cd39b2c94315228496f31d02394c52961a5bcc74367254eda5956f186b5d6ca9ab6a5ccec32d1072668f26681a9877a7cb1558e71cf7350c588c32c6ca30d4f4f8d8a763d44a3a96176915ad67286b5acea7a78c3334a5a895641ca7c3ea619f4f14eef39d1343ede5458f3d)
(k 8 14 0x3453321a44e661a30f95d1435e2641cd733e36264b0cccd12c295b0e1f2d0cfa395d3461e18665a79071ea52d3d4e43e5a29f1b44e6695cf483871628c5ad8bb0813460e95a9cc5a38cf39e6613252c35334ac67a0e63c4c294c5c2ad221454a94a9b16c30f968cf51d2d49489ccc6290f7ba8f2ba2c2495887b465a53d1343c87b467a3452b8ad44c4a0e7388d39ed6619a230c52acb4f86873a9c87b0cd12a661d3e7a4f46b99e73d1d0314e58d770792853a7a86c6c35e1f15998839d71527b0f95d2431cb2c24cd18a58a960e5cd7d898435775b1863896268c54868b15593ac513a63d46562b6a8c4c3a94752c342d70d2a54b0f969150c5a399e779516bc4e6739)))
(br 190
(br 144
(k 7 14 0x10324e639cebb137bbb3c529cab122681d6d011a2f71a94264a1d6ea35cef49cf744d4a72ccc32cd7a3a6614e759ae52cdd337b95b50e4e4dd5b818eb39cef95d748496d244cd8a89142515429374652b13750e148cdd54a72d4461a6611b61a66a5c28a59289160481a96ea72d24a5ad2928cdc28f7529cb39)
(k 8 15 0x2d34512b4358a39db32acc1998c1a3913ad868d1d5bc4ad25a68b09099e14e52ca5892b62aa6c235cc542525202b7ac6a9ab78534468e244ceca4ce02628c5729a381a2c64958aecac95b462a244f54246192b848c599e14e5286d18cd4429f0e202a8a9d2b4ded66895126e95b169e2ac8f2cc93b14246c280e94ef166bb998c551d5b23733928e761d6b30cb7d3d1916faec9c819de9395330e37334961b492ca5851340d22212c3e14e5a8861e14a958965515a24542c54a89d1e4a16f86bdc68c544e95663d465633d6f212f7143b0b034793858a3d0349d2545458551c29a272c4e6739))
(br 196
(br 156
(k 6 9 0xa91538124a49deea392b62a8430edaaec8493853c351223cc53dd47509458cac4b7867d6cf7a9a1a28e8d5968ad125b51)
(br 168
(k 6 10 0xc3a49a315186ae96b54ce730e92515a33d062cf5758d8c7898cd244a581c849095331c9929cd18a95b30468d14849ea8127458aacc79ecac24472a96432d)
(br 164
(k 7 13 0x16b53cd119ea398114f6b11b5d30cd18a883ac35d14b6b20ec353e1a5acc0b234f10649966a714bc090748982c3186d19ec6c30aa5314e528f758d8d756c539a33781c84b2a7a3468e1e4a9284d183862d6e07252c2508753dcbb242cfae90732c909432509fc094387538af274a72ed862cd5568c9c739d68ca024553d879254f60f2b)
(k 8 16 0x56d6d1eeb9c3453deea3cb47b8c7898a730cd10c352da4a9dd6373d13d7b95f39cef8693d2c659cdcb7a8f4f8d93756e075d0c519e62d6c56ec25955568d1e4a5a415761678a162d94b2ad36f51e5a25689ecc95d6cc12e61d68d39f6633f0e60c6c95a4e52ca5ecd87306376f2aa6294268881484d1229134faac6299e92a42968f795d4c30716b3aaac79e93d51d254b4315de63862c35ef2ba2c24b6895c543ab16baaa8c2850962579675729eca19e8baa94f7a9852a54b1b166b3cae7a5a452d846294b2130a90a042c6ca53d09429ea53c9d52aa45294fc08aba9581b68a5b0875aac365b011228098258a4ab6853d9f2d14b58e8eadc96c251d5b089316c2608c158c346798ae52ca58b468a56d532db2128ab690fbae1459f0260b94b3b467b19))))
(br 156
(k 7 13 0x10f52c849b487d244ae1292a66a9394a493354a448c8da18b094cd25549ca711094cd527284ae1299aa4e538899a1e89aa5238121e89a84a99562853a4cd25549caaeac484a6672a92aed444f855c24f5b0ade6358530b0931ac2bd45548255e1381a9a8ad1)
(br 164
(k 7 13 0x48a8b5d14e59dac65b0c50da3270cb5384ea5ccb618b368cad3315130f0e2a260c6ed65bd5346c8d9223bcbb54d8551176c19994b32260ccc8d98f51a783234554abd5168c641a36f2a64e838c1346322c260e0c80a9ca991a52d86918dcf466942688c12e640942c1c6d0318307b0c94aea363de664cd250f28114f8da46c2306294c548c6d25508f724abb0bb87a36779ef3360a030d)
(k 8 16 0xa72ed472aeb9aaaa5b3c77a1ac521eb3aa6959ca43da33d1022ed22508cf928679a55b2ad4a28cbb6291343d52215a225654a94c5c2cb459d7b4fe3643e5a18b0f95d14929cac8982515a36930653a569991b31d435be4e2c25094a6295268e0c2750a5298b2b24ea796e0460561a298329c55af7695867a0d130e1f6160489cf656435a9424a79a2d48a29830f84d84408af2ee268dda65b0121a429ca5289125653a0575629432878529e93a0f670c334522b6d4e7a59d2b30ea712260ccc489830d12260b944595ed1a29331824cd630d344a9cf525c88a5dad0921a72d3ca7ccc59e6651d7b59d2b86853a5681244c172d1452f0a1af83206a74ad5325b0c6421ed196842a44f52f695aa6e530e84a67853463214568cac68c662b51)))))))))
(br 141
(br 160
(k 7 11 0xa8a7a9b16f66a9658a7abb0e52a562434a951c1ca49de90a1a3aca354b5c162909cd36152b7d8d768196f3ac478c767aa5473713d4de424b56f868b7abe28d3367dec9ed4d3f54b2c669623142eea6cfb78ef31e7a31ea231def43)
(br 144
(k 7 12 0x1473dd6924ac2947bad249b8a5d48c5c2ac24dd74658cd2954652ee6576a65bcaf61cf4628c752aeb511967b8d73be660cf48c948f8a9a39ee99a9477dd6ba19e91091c6dd4e50a9a3a66a5a48b0b0aa521252dd6a37d0a19ae65d1c539ae46597333dec20f752dcebaa885cc957539465a967b7113d458b133caf4fc81936ef31c84a66a9528639d6ea2878728629e7b71305ca1538740d8b4d)
(k 8 16 0x2a6a32c52516f8198e728a396d848aa3e66933244c15854658d14618a9b5d34304a3dc5ca63cf45d95d5554d668a123ea3c34c713f53976a95186ca8f4528b4da58c4942b0b94584a172aa4b094260b1e7b091368198f512cea9a7e459de316065756b4cd5229d154953d28b915090331cb3c6463c946468a66cf58229cc320661dad33b0863c56a2322a1296a2d8427aa940d4f87161456c62a4c73954681d7451a0628d0340dacb0a067298ec3c493d3950d40c8f866c353dc3b0c33d4633d9a9ec949e9ee6089ee44733dd0d4693d3a94b6b0a32eca554ccee2266a333451a97250c0dbc5d987432a52224581334a550c36fa28cf72d71914260cf69b49)))
(br 129
(br 144
(k 7 14 0x50c6bae2ac8df4f0b392aeb41146a71595055253d5e2bd4619ca35f4b3a9f6f4e94f63aa65742cede53d066f152baac8b12849d6290a53ca730d4b0109ba2eba4b56f584accdcc71767d15eb0a6e8ba78af15e5193a9bc549bb144e9729ba954e57caf2d651ac261edf4f61d1cbaaa62c2286faef14a60946a74e925524b8d3d73330a0cde2a2da75ba8c72e463e14a4a8695a6f75528a9dc5595358b51)
(k 8 14 0x56c51ecea314aa298ab105c9594eb5c2bdae2e457d154f6728a5cacd462ccc558ccc51962a7cdc4359a5042b61f3913752a8a62c65632b2b24cca7519625d4a32735987853a8cb128f3914628ecea5c045657667d061b2d10e435416694d5152d256a1ce541589014348ca1ab326d434dd47273065d94e14707163196798a5649fc64c51665d8a75194186b3ede364cf19e53d7559d76a3282cd102b8a7233682b115e6c98a5c5612c59f59ad8b8ac4b0a8aa316251ce42e60e66a97490b983d6667251675187327562334b1958336e3494e44ea8a639d62e34f2e36756edf41139b884493b0d526826094554c9d58d664a146668af58d066e15f6756d530a36b86b95ea353a766715))
(br 101
(k 8 15 0x29319494a4c9d212332b125728a9a481aca78c9131f908f724ab19592713e54c7ede39493c848ca1f2bb0a7433e4e95a0e0b18cc9d2b41c9e8c38cc7d021154fc9d2b09f909ca959531f4ed4c13da4a7e8accd2d8789ea1e8ad253f938a9a7eb32a4e50a32c632811529d8f89e9630f2bb1f95d1447d1924e87ace920a3a96328aa132710949ca5b7aa71f90a3ca4a2a849ee9594914f19242a9c263e83cdc177279088fa0ebb438a52ba92a82bb18692a829d5892720f1fa585bc244ace641a95ee2d68498692c9c529861230929cc38cc7c244b18ca72938c396c3c8fa4a96c1d470d)
(br 89
(k 8 13 0x8adbc58d6c6295b8abac49427d47418c880a2cadc961a21c4fa8e124948b8aaec484d92ed46485628094535d5b8aa133316f93a5a2bb2729f2d5d8a49ca9fa8ca9ac4aea932728a9faa71514658cb6670f10d4585b22d2e4558e26e752c4a2a6ec5758a32c6a9a8629d2551d6436abea48c1439474b2c4c28c1b9a32a7c845ccf5763055116292925a9a04244a5b7925536a68f0b129d46b999c7c4055118f1f9091543c3896f0d21e54e3e812e5622ba53c3d1547e7b2b)
(br 117
(k 6 11 0x4dd1524a4f9530727a9ca32618b92945cdf5379085cdf5454de929f84eb0c8ca2a832334363c7c2c2a6c85531af494fe3231e2b27061c860254487334a7ac63215ec353e2b2b)
(br 97
(k 8 13 0x4f6c2a9c941473f928a396c3428d594f65b0f119779014e4cd2933d87cac275165d93f958b1aec565633f2e6a7d2c59c77b193a23d1629ca12c67ea386851d9d4b4f5ca274b922c53e9699a7e970a18693a47972a3908a52ec5092b90a74569392fb2150c558f1f2569f8ac945809599cac458ac2cd286a38689cac30d3bc8a976c7ae8b152d3d72847cef50d0f59176cd1ca63cf54ba488ca92b9a7b1f2032b146d728e8fd0e4327)
(k 8 16 0x2ddef2b1363bc9c41d15ae907a09752e75f41e1241d2739d8c92a5a22b4f3be5621aef9382e50dd39ee2a58e484c7436df1f41c4352131e3e51d3d334b177c9ee62bead9df27167b798f1fb1a0c4ddee3dd4b8f94f8790fbf8ef1dc9b13626e1a26cca5321e939cc7ba3e93a0d6e57525abd4ca4a72909594f51949d2d4861247c8ca427d23f09a7826e1327a09214b490a7b1f25a43e568f9ecc1538874ac9e90f1f92d0c27e0e20c21cca3d9222426750d7250c249ca9290c9486a4254a9e3e0ca48a4a9b9dc9b9390929e1ea3102a5a7a5889d4651f49dca5485cc7e4333))))))))
(br 160
(br 141
(br 162
(k 6 11 0x77d857319f3327e43a9a4ca5b2b0cf3690272952ae9030bf36e7ea91ef5d8a8a384cdc21c9933d0272ae3251625f8a3669b67b8bf56c5fd1e4a28eaf4fe565865b0d)
(br 132
(k 6 9 0x51d510a72eccfaa94b3d15d9ec9c9e8a3728c1a8ccd2a3211473daa95d14321bacdc459de30d93142bb72885295524f5b733)
(k 8 14 0x13d151a1c852b24295ccc95915998ef2677751c51e0c28f064f515caa1c5dafe51d7c992b6cf2de6ecd12d3bede2a4cd545334b6ae19f2d4ce8e51d6b19651e0c65946cf9b82a6429b12e2654d53b6ccb2debfa7ec31b654a42153379fa8eeed72429e895d45474f5628a8e52a66652428661afcaf9ecac54ccc5bd379e95f9997157e8f2113da3cb70251d3718e54abc90dbc9b9ca6393790a3c9ba575f4feee153332de57e6631555a8a8f21454c1ae21a4a53350ea6cf52db1bac574e552aea10a7d2de42a447ba96ca0bb54afcb129a4cb6d8a18f49394812cac52deb2b3c63d1e4a26ea931e2a32cb29ef2b1b6ef96867a9b6330c30ebb952de5799e7782857665d8c67dcd4330cd3812baa4952cd13243a9a314823896250a967b27)))
(br 149
(k 8 15 0x60d014cd511ee668cb133331ee9340ca7accae5fd6b1ae629667b2dccb39cdc72aba548ca9b4e52035d2a50e57462aa69a314e52a533452be4c90e1d49921dee3147557ca89ee8758a044cdd62664e4050e2bcbb32dee50d629d0fa1327b2dece5994d57e86c7266a887521d023dd471aea799b519b93351d514e94763863d4463d1e072114735cc3a995f9b98b5de4b071458087b5ad43a389926eaf0db2cd5f4f1b6cd7ba0f0d)
(br 147
(k 7 12 0x15d166518b380cfc5193753dee51db7530bf3e8cf6b8a32c567031de584599df833a9795cebe116b332cbb6783daccc33acdb4cccc619b62ccea31c81aa7951b661e0d0e3dcc5275322eca4b2d9e57549a6d0c176c329acba189d54e9636cef26f5399c24a989ea1d4d33e861d4b9d7c59b3e661ef4352c5d8a54ecce124cd4781c849093753c9bb6ea653cdb19ecba582ce6f2136c67d266715)
(k 8 15 0x132a6aa4a99954389fe9d325ad5b19753afa9ab32b62654da9b6c5498e23d666d997431531129ea1c59d7dd657d09a1c844fc54a4a57d6b90cddd6081102755c68f2113d7293f2527edba992124a90cfe964b44f5477593d61c86870713e54996265b6265095849bd4caed156627a58aa4cb2ecc3838af15e409d5712a74d29acb0cf9baecc3212f7908c327ca98acccae8a5ba858bacd7b29ca64c7b55ca6932a3a286b99b3754c30d4658a742cebe67933459996d57463d945d96260ccf26667459c9672cca2abc22ca751b5c3a8a943932cd28e9fce417eeb4e8eb9b9014de8b338a96715e2bd3aa99b25899f4f3ac86d14b3ab2335022ee1a72cdc86d0e4a27ea1c365a53ca998f5134eaf95f6ba9e1627557d9a3345799abb14aa799ab1a8cdcb3aae466dea998357e6f3326e33d4aba8755c4acd7ccfaad1e4303))))
(br 166
(k 8 16 0x28a526372d21b2b10db0982ac853cc3b0c36929cc9c525518da564054928a9b98f397593926f4965c7c9b8db2e260aa460b1e3636c6d986c7a18c14e52d14e566baa7cde0620d0326481a875d19aa71b65f99ac3054d155db0ae34f95c6449e1a3ae3653cc3638c75c94f0d7a7cad3f256c39af6125681c648691e63c045ca373dca93357440d8666d8c99d6499abaeb30e96d3f0a1ef191873d18f0126661a9f8542901203494f44ea366393f869d6ea4351b14f9ec25ca40d270f780a3281d848f1ae2068b93881a45870d17675ae475c6d8a2137d207614351b2e4a7b1c93a9e7ba3647861c9e1a53d8e752028191e8d98e5ca14a78a7e353d84b9481ac247a365cb16ab21)
(br 103
(k 6 10 0x24f43121938b943d275dccca28b2d857124612a8a922f70921266d8e431b14553e5a99883939332d65dd3e4303)
(br 76
(k 7 11 0x4b5ef374cc92a5a99c3c8ccac56922509832714b87a4e25b0f47c80c9e8624eef3966646656c31098f93318e9bd25398abacb88c19e8c1a295d514a2a44a2b05718c8c0a446064ea117d93b0692212db28a84b1ea31b159a29338a9273345166e93a8e3214ea32935952e5a4652d49e7303)
(br 58
(br 175
(k 7 13 0x95d8465c6c7ba724ae9ec70d796a4a95c345d9d6818eb32cc64e5494050921280e54ae9caa4a1aa56d881ac29d23f371cb1b2a280b1c80c34f618e6d14e814349cb94c3af2a7a4b492e89fae72b3ad335bd9435d374fd2b456a25955d4264a4969253d093ad279c8a4bad630c35fc9e437d1373d52726f638d91ba5886c9cf521a63e8c20e4f835ce5646d37256c7758ef35c9ba2e0789)
(k 8 15 0x27b010d76dace7b8d7294f5a8a4a9ec6496a3292c2492a7a60612434814f555808a7d4c9ed85692067594f9594f9ea4f5d908aeaeb21109909cb2535292c56a38912b7ba2aaaa4a5d4f7101939d64273255f03551aecea02aad442c6b14061a449ef6190df49ba4e496b61ca63cf5374fca4c9e3643d2746ccba591b204c7758c33d4aea4aeb35c86d3e56435391de8b19aa72565565a9cd3e0622b51494aeaa249d63b0c8486a4292d2486a4272a0663ce6fb831218185869f21466564261e8f887b6ccb478d711cf732d4f624729deb723c759ae84a7490d850236d033942aa8b909436d94972a077b1b68cb2cf78d866a13392126bcb52b8690f40c75c7c90a1a92921a7cad8f71))
(br 175
(br 40
(k 7 12 0x24eeb1eb2b2a31b40c4f55d90aa24ad0380e54479224aceb418ebb18eb20f4b51a065d24ea59d620ca330d9358e361fc9320e5621a8b81a94ae9097298a928a123dea0fa99b145cb94f54948a544aea7b1925699c0499c272a4951f46d2b1d6658a340db63f23681a578952dc47ba7a366a22671b3ae123ad039c8f7a490380d94938c32eccb999d649ccb3ad33a592149686162529f477a2e0759)
(k 8 13 0x183191ca60d25092324954fa4d847ba129ce04b39eea49b29ca13510d761a070112b456a25468a4369247d1549e7258c5cd1f61c9d099084997ec2d852192df4939d63ae9630c49e4d638d94f1728317286b0d73958d722e0789095a2eba4ae9e8492b929032eceb46e661d70743d0346c929df331728dcacf62e699cac96a56b1a671b5b90324a9fc6cb9a072bc4dc4939d6a592799925a18ae9f4c322e07590b1c6c4ad1b45bad0653dab1dce549c95bac8ca1e8db2c8daee6646c99aeceb32e863ad331d693c6d4622c4ea8a9bcce063f))
(br 184
(k 8 14 0xa1a97214952d25b0f24303090ae4a1b1dd71f24248565434cb9292528aa796c6c66a8a405191978768d8648551466ba465499297b116f710dbfa8703a7cac119b0d3cf74091e21e95b0d093ad3a584ef4ac95c945dc65723957b3de3733099d3c52ae94f425ca7a8b19294f4cd2562861abaa7a671529e99b147595e5ca12e53d462c948a4847d2328accc8cc944ec242e632586424ad0380a1245142566c2394c58c8a2a747d31602565b2848b72a2132d292aea9f2b2328accc84c96ca2373340c99a07830fa84b6ca291f639034ad723de362132d4952b86dac4f64292886b2c8595e254a51)
(k 8 15 0x1091cb2129e669b284d4475a070123218b5d90921a89754f602152ba9e9374aea2292a8c6ca7cac47f0ea5bad0316eb4a8a0221a65cad1fc392b52f464e6f2405a328b8723379539519291b3ae124ac9ba5703a79744364e4f5274de3646ccba594b758a2d75252f665a1ac353e5661d5d26e95d3e068d0bb9990f287276d9964947bccd2747dd64b5274de0650ccb23eeb30ebca66538a4aeceb56e9f032e8879b665d0d4b24e619b73326693a3eeb24e8cc0d1b5918a4dd2ba8a2a14fc9aff194268a29ef53150da490945484986850c399b9642565492326ca936124e47eb3219289bd152724e61a8492d8472e055124a72c86737d)))))))))))))

set_option maxHeartbeats 4000000 in
theorem result : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := by
  intro c hr hb h110 h127 h112 h125 hneg h
  obtain ⟨F, hF, hc⟩ := h
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hF
  rcases hF with rfl | rfl
  · have closed : ClosedState 0 238 (0x100000050004000000000000000000000000000, 0x100a1119140111111000000000000000000) := bundle0.1
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, true), (102, false), (104, false), (136, false), (152, true), (108, false), (92, false), (88, false), (84, false), (80, false), (76, false), (72, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq
  · have closed : ClosedState 0 238 (0x40004010000000000000000000000000, 0x124b1118400000000000000000000000000) := (br 148 bundle0.2.1 (br 145 bundle0.2.2 bundle1))
    refine use ([(110, true), (127, false), (112, false), (125, false), (126, true)] ++ [(111, false), (120, false), (116, false), (124, false), (130, false), (106, false), (136, false), (100, true), (133, false)]) closed (by decide) (by decide) hr hb ?_
    intro q hq
    rcases List.mem_append.mp hq with hq | hq
    · have h111 : c 111 = false := hc (111, false) (by decide)
      rw [h111] at hneg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      exacts [h110, h127, h112, h125, hneg]
    · exact hc q hq

end OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1.H1 := OMA.P_Green14_W_3_16_R2_H3_R2_H2_R1_H1_R1_H3_R1_H3_R1_H1_R1_H1.result
