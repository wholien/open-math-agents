import OMAReductions.R_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

-- Step mo-239499.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction mo-239499.R1.H2.R1.H1.R1.H2.R1.H2.R1.H2.R1.H2.R1
-- Credit: @wholien

open QuadraticAlgebra

private abbrev QN (a b : ℤ) := QuadraticAlgebra ℤ (-b) a

private lemma firstOrder {R : Type} [CommRing R] (d w : R) (n : ℕ) :
    ∃ z : R, (1+d*w)^n = 1 + d * (n*w + d*z) := by
  induction n with
  | zero => exact ⟨0, by simp⟩
  | succ n ih =>
    obtain ⟨z,h⟩ := ih
    exact ⟨z + n*w^2 + d*z*w, by rw [pow_succ, h, Nat.cast_succ]; ring⟩

-- In either progression the increment has one nonvanishing digit. Taking
-- the p-th power increases its valuation by one and preserves that digit.
private lemma liftDigit {a b : ℤ} (A w : QN a b) (p M : ℕ)
    (kind : (p = 7 ∧ M = 7) ∨ (p = 3 ∧ M = 9))
    (hd : ∀ j : ℕ, (M : ℤ) ∣ (j : ℤ) * (A*w).im → p ∣ j)
    (n : ℕ) (hn : 0 < n) (c : ℤ) (hc : 0 < c) (t : QN a b) :
    (A * (1 + ((M : ℤ)*c : ℤ) * (w + M*t))^n).im ≠ A.im := by
  induction n using Nat.strong_induction_on generalizing c t with
  | h n ih =>
    intro he
    let W := w + M*t
    let D : ℤ := M*c
    have hM : 0 < M := by omega
    have hD : D ≠ 0 := by unfold D; positivity
    obtain ⟨z,hz⟩ := firstOrder (D : QN a b) W n
    have hdvd : p ∣ n := by
      apply hd
      have hh : A * (1 + (D : QN a b)*W)^n = A + (D : QN a b) *
          ((n : ℕ) * (A*w) + (M : ℕ) * (n*A*t + (c : QN a b)*A*z)) := by
        rw [hz]; unfold W D; push_cast; ring
      change (A * (1 + (D : QN a b)*W)^n).im = A.im at he
      rw [hh, im_add, add_eq_left] at he
      simp only [im_mul, re_intCast, im_intCast, im_natCast, re_natCast,
        im_add, zero_mul, mul_zero, add_zero] at he
      have h := (mul_eq_zero.mp he).resolve_left hD
      simp only [im_mul]
      rw [eq_neg_of_add_eq_zero_left h]
      exact dvd_neg.mpr (dvd_mul_right _ _)
    obtain ⟨j,rfl⟩ := hdvd
    have hj : 0 < j := Nat.pos_of_mul_pos_left hn
    have hjlt : j < p*j := by rcases kind with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
    have step : ∃ u : QN a b, (1 + (D : QN a b)*W)^p =
        1 + ((M : ℤ)*(c*p) : ℤ) * (w + M*u) := by
      unfold D
      rcases kind with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · refine ⟨t + (c : QN a b)*W^2 * (3 + 35*c*W + 245*c^2*W^2 +
          1029*c^3*W^3 + 2401*c^4*W^4 + 2401*c^5*W^5), ?_⟩
        norm_num; unfold W; norm_num; ring
      · refine ⟨t + (c : QN a b)*W^2 * (1 + 3*c*W), ?_⟩
        norm_num; unfold W; norm_num; ring
    obtain ⟨u,hu⟩ := step
    change (A * (1 + (D : QN a b)*W)^(p*j)).im = A.im at he
    rw [pow_mul,hu] at he
    exact ih j hjlt hj (c*p) (mul_pos hc (by omega)) u he

-- A primitive norm b^n with even first coordinate can be divided by ω
-- without changing this parity condition. Here ω² = aω - b.
private lemma descent (a b : ℤ) (hab : (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 8))
    (n : ℕ) (x y : ℤ) (hx : x % 2 = 0) (hy : y % 2 = 1)
    (hn : x^2 + a*x*y + b*y^2 = b^(n+1)) :
    ∃ s : ℤ, (s = 1 ∨ s = -1) ∧ (omega ^ (n+1) : QN a b) = ⟨s*x,s*y⟩ := by
  induction n generalizing x y with
  | zero =>
    rw [zero_add, pow_one] at hn
    have hyb : -1 ≤ y ∧ y ≤ 1 := by
      rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;>
        constructor <;> by_contra! bad <;>
        nlinarith [sq_nonneg (2*x+y),sq_nonneg (2*x+3*y)]
    have hyy : y = 1 ∨ y = -1 := by omega
    have hxx : x * (x+a*y) = 0 := by rcases hyy with rfl|rfl <;> nlinarith
    have h0 : x = 0 := by rcases mul_eq_zero.mp hxx with h|h <;>
      rcases hyy with rfl|rfl <;> rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
    exact ⟨y,hyy,by rcases hyy with rfl|rfl <;> simp [h0, QuadraticAlgebra.omega]⟩
  | succ n ih =>
    have hb : b ≠ 0 := by omega
    have hp : b ∣ x * (x+a*y) := by
      refine ⟨b^(n+1) - y^2, ?_⟩
      rw [pow_succ] at hn
      linear_combination hn
    have hodd : (x+a*y)%2 = 1 := by rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
    have hd : b ∣ x := by
      rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
      · omega
      · have hcop : IsCoprime (2 : ℤ) (x+3*y) := ⟨-((x+3*y)/2),1,by omega⟩
        exact (hcop.pow_left (m := 3)).dvd_of_dvd_mul_right hp
    obtain ⟨z,rfl⟩ := hd
    have h' : b*z^2 + a*z*y + y^2 = b^(n+1) := by
      apply mul_left_cancel₀ hb
      rw [pow_succ] at hn
      linear_combination hn
    have hz : z % 2 = 1 := by
      have h0 : b ≡ 0 [ZMOD 2] := by unfold Int.ModEq; omega
      have h1 : y ≡ 1 [ZMOD 2] := hy
      have ha : a ≡ 1 [ZMOD 2] := by unfold Int.ModEq; omega
      have he := ((h0.mul_right (z^2)).add ((ha.mul_right z).mul h1)).add (h1.pow 2)
      rw [h'] at he
      have H := (h0.pow (n+1)).symm.trans he
      simp only [zero_pow (Nat.succ_ne_zero _), zero_mul, zero_add, one_mul, mul_one, one_pow] at H
      unfold Int.ModEq at H; omega
    obtain ⟨s,hs,h⟩ := ih (y+a*z) (-z)
      (by rcases hab with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega) (by omega) (by linear_combination h')
    refine ⟨s,hs,?_⟩
    rw [pow_succ, h]
    ext <;> simp [re_mul,im_mul] <;> ring

private lemma fromSquare (a b : ℤ) (hab : (a = 1 ∧ b = 2) ∨ (a = 3 ∧ b = 8))
    (n : ℕ) (hn : 0 < n) (y : ℤ) (hy : y % 2 = 1)
    (hs : y^2 + (4*b-a^2) = 4*b^n) :
    (omega^n : QN a b).im = 1 ∨ (omega^n : QN a b).im = -1 := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  obtain ⟨z,hz,hzz⟩ : ∃ z : ℤ, z%4 = a%4 ∧ z^2 = y^2 := by
    by_cases h : y%4 = a%4
    · exact ⟨y,h,rfl⟩
    exact ⟨-y, by omega, by ring⟩
  let x := (z-a)/2
  have he : z = 2*x+a := by unfold x; omega
  rw [← hzz, he, Nat.succ_eq_add_one] at hs
  obtain ⟨s,hs',hh⟩ := descent a b hab n x 1 (by unfold x; omega) rfl (by linarith only [hs])
  simpa [hh] using hs'

private abbrev w7 : QN 1 2 := QuadraticAlgebra.omega
private abbrev w23 : QN 3 8 := QuadraticAlgebra.omega

-- Modulo seven the imaginary coefficient repeats every 21 steps. The
-- three possible residues are themselves exact solutions, with no lifts.
private lemma nagSeven (n : ℕ) (hn : 21 < n) (ho : n%2 = 1)
    (hs : (w7^n).im = 1 ∨ (w7^n).im = -1) : False := by
  have sign (j : ℕ) : (w7^(2*j+3)).re % 4 = 2 ∧ (w7^(2*j+3)).im % 4 = 3 := by
    induction j with
    | zero => decide +kernel
    | succ j ih =>
      rw [show 2*j.succ+3 = 2*j+3+2 by omega, pow_add,
        show w7^2 = (⟨-2,1⟩ : QN 1 2) by rfl]
      simp only [re_mul,im_mul]; omega
  have hx := (sign ((n-3)/2)).2
  rw [show 2*((n-3)/2)+3 = n by omega] at hx
  have hi : (w7^n).im = -1 := by omega
  let w : QN 1 2 := ⟨179,41⟩
  have hstep : w7^21 = 1 + ((7:ℤ) : QN 1 2)*w := by ext <;> decide +kernel
  let r := n%21
  let q := n/21
  rw [show n = r + 21*q from (Nat.mod_add_div n 21).symm, pow_add, pow_mul, hstep] at hi
  have hr : (w7^r).im % 7 = 6 := by
    obtain ⟨z,hz⟩ := firstOrder ((7:ℤ) : QN 1 2) w q
    rw [hz, mul_add, mul_one, mul_left_comm, im_add] at hi
    rw [im_mul, re_intCast, im_intCast] at hi
    norm_num at hi
    omega
  have table : ∀ i : Fin 21, (w7^i.val).im % 7 = 6 →
      (w7^i.val).im = -1 ∧ ((w7^i.val*w).im = -302 ∨
        (w7^i.val*w).im = 26 ∨ (w7^i.val*w).im = -3910) := by decide +kernel
  obtain ⟨ha,hb⟩ := table ⟨r,Nat.mod_lt _ (by decide)⟩ hr
  change (w7^r).im = -1 at ha
  have hd : ∀ j : ℕ, ((7:ℕ):ℤ) ∣ (j:ℤ) * (w7^r*w).im → 7 ∣ j := by
    intro j h
    dsimp only at hb
    rcases hb with h'|h'|h' <;> rw [h'] at h <;> omega
  apply liftDigit (w7^r) w 7 7 (by decide) hd q (by unfold q; omega) 1 (by decide) 0
  rw [ha]; simpa using hi

private lemma nagTwentyThree (n : ℕ) (hn : 1 < n) (ho : n%6 = 1)
    (hs : (w23^n).im = 1 ∨ (w23^n).im = -1) : False := by
  have sign (j : ℕ) : (w23^(2*j+1)).re % 8 = 0 ∧ (w23^(2*j+1)).im % 8 = 1 := by
    induction j with
    | zero => decide +kernel
    | succ j ih =>
      rw [show 2*j.succ+1 = 2*j+1+2 by omega, pow_add,
        show w23^2 = (⟨-8,3⟩ : QN 3 8) by rfl]
      simp only [re_mul,im_mul]; omega
  have hx := (sign (n/2)).2
  rw [show 2*(n/2)+1 = n by omega] at hx
  have hi : (w23^n).im = 1 := by omega
  let w : QN 3 8 := ⟨63,-5⟩
  have hstep : w23^6 = 1 + ((9:ℤ) : QN 3 8)*w := by ext <;> decide +kernel
  have hd : ∀ j : ℕ, ((9:ℕ):ℤ) ∣ (j:ℤ) * (w23*w).im → 3 ∣ j := by
    intro j h
    rw [show (w23*w).im = 48 by decide +kernel] at h; omega
  apply liftDigit w23 w 3 9 (by decide) hd (n/6) (by omega) 1 (by decide) 0
  rw [show n = 1 + 6*(n/6) by omega, pow_add, pow_mul, hstep, pow_one] at hi
  simpa using hi

private lemma oddExponent (l : ℕ) (hl : 21 < l) (y D : ℤ) (hd : 0 < D) (hu : D ≤ 23)
    (h : y^2 + D = 4*2^l) : l%2 = 1 := by
  by_contra he
  let A : ℤ := 2 * 2^(l/2)
  have ha : 23 < A := by
    have hp : (2:ℤ)^4 ≤ 2^(l/2) := pow_le_pow_right₀ (by decide) (by omega)
    unfold A; norm_num at hp; omega
  have hs : y^2 + D = A^2 := by
    unfold A
    rw [h, mul_pow, ← pow_mul, show l/2*2 = l by omega]; ring
  have h₁ : y < A := by nlinarith
  have h₂ : -A < y := by nlinarith
  nlinarith only [ha, hu, hs, mul_nonneg (show 0 ≤ A-1-y by omega) (show 0 ≤ A-1+y by omega)]

private lemma aligned (m n : ℕ) (hm : m%2 = 1) (hr : m%3 = 1 ∨ m%9 = 3)
    (hb : 247 < m) (ε σ : ℤ) (he : ε = 1 ∨ ε = -1) (hs : σ = 1 ∨ σ = -1)
    (E : 1 * (4 + (n:ℤ)^2) - (n:ℤ)*σ*ε = 2^((m+3)/2) + 2*ε) : False := by
  let l := (m+3)/2
  have hl : 21 < l := by unfold l; omega
  let y := 2*(n:ℤ)-σ*ε
  have hy : y%2 = 1 := by unfold y; rcases he with rfl|rfl <;> rcases hs with rfl|rfl <;> norm_num
  rcases he with rfl|rfl
  · have H : y^2 + 7 = 4*2^l := by
      unfold y l; rcases hs with rfl|rfl <;> linarith only [E]
    exact nagSeven l hl (oddExponent l hl y 7 (by decide) (by decide) H)
      (fromSquare 1 2 (by decide) l (by omega) y hy (by norm_num; exact H))
  have H : y^2 + 23 = 4*2^l := by
    unfold y l; rcases hs with rfl|rfl <;> linarith only [E]
  have ho := oddExponent l hl y 23 (by decide) (by decide) H
  rcases hr with h|h
  · have hp : 4*(2:ℤ)^l ≡ 2 [ZMOD 9] := by
      rw [show l = 6*(l/6)+5 by unfold l at *; omega, pow_add, pow_mul]
      have hm' := (show (2:ℤ)^6 ≡ 1 [ZMOD 9] by decide).pow (l/6)
      rw [one_pow] at hm'
      exact ((hm'.mul_right (2^5)).mul_left 4).trans (by decide)
    rw [← H] at hp
    change (y^2+23)%9 = 2%9 at hp
    rw [Int.add_emod, sq, Int.mul_emod] at hp
    have h₁ := Int.emod_nonneg y (show (9:ℤ) ≠ 0 by decide)
    have h₂ := Int.emod_lt_of_pos y (show (0:ℤ) < 9 by decide)
    interval_cases y%9 <;> norm_num at hp
  have hd : l/3%6 = 1 ∧ l = 3*(l/3) := by unfold l at *; omega
  rw [hd.2, pow_mul] at H
  exact nagTwentyThree (l/3) (by omega) hd.1
    (fromSquare 3 8 (by decide) (l/3) (by omega) y hy (by norm_num at H ⊢; exact H))

theorem OMA.solution : OMA.R_mo_239499_R1_H2_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro m p q n a b c ε σ x _ hm _ _ hr hb
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ he hs _ _ _ E hx
  rw [hx] at E
  exact aligned m n hm hr hb ε σ he hs E
