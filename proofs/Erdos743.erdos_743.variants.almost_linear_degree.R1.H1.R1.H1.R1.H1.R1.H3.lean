import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H1_R1

-- Proof by @bigdegenenergy for almost_linear_degree.R2.H1.R2.H2, retargeted to the identical H3.

/-!
Proof of `OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H1_R1.H3`:
finite-space independent random subsampling of `A k ⊆ U k` with probabilities `q k`.
On the finite product space `Ω = (K × Fin n) → Bool` weighted by the independent
Bernoulli product measure `wt q ω = ∏ (k, v), if ω (k, v) then q k else 1 - q k`,
each single-set intersection, distinct-pair intersection, and weighted row sum
decomposes into a sum of functions with pairwise disjoint coordinate supports.
Hoeffding's MGF lemma plus a union bound yields a witness `ω` satisfying all
strict concentration bounds simultaneously.
-/

namespace OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H1_R1_H3

open Finset Real
open scoped Classical

private lemma hoeffding_mgf (p : ℝ) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (s : ℝ) :
    (1 - p) * exp (-p * s) + p * exp ((1 - p) * s) ≤ exp (s ^ 2 / 8) := by
  rcases eq_or_lt_of_le hp0 with rfl | hp0'
  · simp only [sub_zero, one_mul, neg_zero, zero_mul, exp_zero, add_zero]
    exact Real.one_le_exp (by positivity)
  rcases eq_or_lt_of_le hp1 with rfl | hp1'
  · simp only [sub_self, zero_mul, one_mul, exp_zero, zero_add]
    exact Real.one_le_exp (by positivity)
  let g : ℝ → ℝ := fun x => (1 - p) * exp (-p * x) + p * exp ((1 - p) * x)
  have hg_pos : ∀ x, 0 < g x := fun x => by dsimp only [g]; positivity
  let q : ℝ → ℝ := fun x => p * exp ((1 - p) * x) / g x
  have hq0 : ∀ x, 0 ≤ q x := fun x => by dsimp only [q]; have := hg_pos x; positivity
  have hq1 : ∀ x, q x ≤ 1 := fun x => by
    dsimp only [q]
    rw [div_le_one (hg_pos x)]
    dsimp only [g]
    have hnonneg : 0 ≤ (1 - p) * exp (-p * x) := by positivity
    linarith
  have hg_deriv : ∀ x, HasDerivAt g (g x * (q x - p)) x := by
    intro x
    have h1 : HasDerivAt (fun t => -p * t) (-p) x := by
      simpa using (hasDerivAt_id x).const_mul (-p)
    have h2 : HasDerivAt (fun t => (1 - p) * t) (1 - p) x := by
      simpa using (hasDerivAt_id x).const_mul (1 - p)
    have h3 : HasDerivAt (fun t => (1 - p) * exp (-p * t)) ((1 - p) * (exp (-p * x) * (-p))) x :=
      (h1.exp).const_mul (1 - p)
    have h4 : HasDerivAt (fun t => p * exp ((1 - p) * t)) (p * (exp ((1 - p) * x) * (1 - p))) x :=
      (h2.exp).const_mul p
    have hsum : HasDerivAt g
        ((1 - p) * (exp (-p * x) * (-p)) + p * (exp ((1 - p) * x) * (1 - p))) x := h3.add h4
    have heq : (1 - p) * (exp (-p * x) * (-p)) + p * (exp ((1 - p) * x) * (1 - p)) =
        g x * (q x - p) := by
      have hne : g x ≠ 0 := (hg_pos x).ne'
      dsimp only [q]
      field_simp [hne]
      dsimp only [g]
      ring
    rwa [heq] at hsum
  have hlog_deriv : ∀ x, HasDerivAt (fun t => Real.log (g t)) (q x - p) x := by
    intro x
    have hne : g x ≠ 0 := (hg_pos x).ne'
    have h := (hg_deriv x).log hne
    have heq : g x * (q x - p) / g x = q x - p := mul_div_cancel_left₀ (q x - p) hne
    rwa [heq] at h
  have hq_deriv : ∀ x, HasDerivAt q (q x * (1 - q x)) x := by
    intro x
    have hne : g x ≠ 0 := (hg_pos x).ne'
    have hnum : HasDerivAt (fun t => p * exp ((1 - p) * t))
        (p * (exp ((1 - p) * x) * (1 - p))) x := by
      have h2 : HasDerivAt (fun t => (1 - p) * t) (1 - p) x := by
        simpa using (hasDerivAt_id x).const_mul (1 - p)
      exact (h2.exp).const_mul p
    have hdiv := hnum.div (hg_deriv x) hne
    have heq : (p * (exp ((1 - p) * x) * (1 - p)) * g x -
        p * exp ((1 - p) * x) * (g x * (q x - p))) / g x ^ 2 = q x * (1 - q x) := by
      have hqg : g x * q x = p * exp ((1 - p) * x) := mul_div_cancel₀ _ hne
      have hsqne : g x ^ 2 ≠ 0 := pow_ne_zero 2 hne
      rw [div_eq_iff hsqne]
      calc
        p * (exp ((1 - p) * x) * (1 - p)) * g x -
            p * exp ((1 - p) * x) * (g x * (q x - p))
            = (g x * q x) * (1 - p) * g x - (g x * q x) * (g x * (q x - p)) := by
              have h1 : p * (exp ((1 - p) * x) * (1 - p)) = (p * exp ((1 - p) * x)) * (1 - p) := by ring
              rw [h1, ← hqg]
        _ = q x * (1 - q x) * g x ^ 2 := by ring
    rwa [heq] at hdiv
  let f : ℝ → ℝ := fun x => x ^ 2 / 8 - Real.log (g x)
  let f' : ℝ → ℝ := fun x => x / 4 - (q x - p)
  have hf_deriv : ∀ x, HasDerivAt f (f' x) x := by
    intro x
    have hsq : HasDerivAt (fun t : ℝ => t ^ 2 / 8) (x / 4) x := by
      have h := (hasDerivAt_pow 2 x).div_const 8
      have heq : ((2 : ℕ) : ℝ) * x ^ (2 - 1) / 8 = x / 4 := by norm_num; ring
      rwa [heq] at h
    exact hsq.sub (hlog_deriv x)
  have hf'_deriv : ∀ x, HasDerivAt f' (1 / 4 - q x * (1 - q x)) x := by
    intro x
    have hlin : HasDerivAt (fun t : ℝ => t / 4) (1 / 4) x := by
      simpa using (hasDerivAt_id x).div_const 4
    exact hlin.sub ((hq_deriv x).sub_const p)
  have hf'_mono : Monotone f' := by
    refine monotone_of_deriv_nonneg (fun x => (hf'_deriv x).differentiableAt) (fun x => ?_)
    rw [(hf'_deriv x).deriv]
    nlinarith [sq_nonneg (q x - 1 / 2)]
  have hf'_zero : f' 0 = 0 := by
    simp only [f', q, g, zero_div, mul_zero, exp_zero, mul_one]
    have h1 : (1 - p) + p = 1 := by ring
    rw [h1, div_one]
    ring
  have hf_zero : f 0 = 0 := by
    simp only [f, g, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div,
      mul_zero, exp_zero, mul_one]
    have h1 : (1 - p) + p = 1 := by ring
    rw [h1, Real.log_one, sub_self]
  have hf_nonneg : 0 ≤ f s := by
    rcases le_total 0 s with hs | hs
    · have hmono : MonotoneOn f (Set.Ici 0) :=
        monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
          (fun x _ => (hf_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hf_deriv x).hasDerivWithinAt)
          (fun x hx => by
            rw [interior_Ici] at hx
            rw [← hf'_zero]
            exact hf'_mono (le_of_lt hx))
      simpa [hf_zero] using hmono (Set.mem_Ici.mpr le_rfl) hs hs
    · have hanti : AntitoneOn f (Set.Iic 0) :=
        antitoneOn_of_hasDerivWithinAt_nonpos (convex_Iic 0)
          (fun x _ => (hf_deriv x).continuousAt.continuousWithinAt)
          (fun x _ => (hf_deriv x).hasDerivWithinAt)
          (fun x hx => by
            rw [interior_Iic] at hx
            rw [← hf'_zero]
            exact hf'_mono (le_of_lt hx))
      simpa [hf_zero] using hanti hs (Set.mem_Iic.mpr le_rfl) hs
  have hlog_le : Real.log (g s) ≤ s ^ 2 / 8 := by dsimp only [f] at hf_nonneg; linarith
  calc g s = exp (Real.log (g s)) := (Real.exp_log (hg_pos s)).symm
    _ ≤ exp (s ^ 2 / 8) := Real.exp_le_exp.mpr hlog_le

private def wt {E : Type*} [Fintype E] (p : E → ℝ) (ω : E → Bool) : ℝ :=
  ∏ e : E, if ω e then p e else (1 - p e)

private def expVal {E : Type*} [Fintype E] [DecidableEq E] (p : E → ℝ) (h : (E → Bool) → ℝ) : ℝ :=
  ∑ ω : E → Bool, wt p ω * h ω

private lemma wt_nonneg {E : Type*} [Fintype E] (p : E → ℝ)
    (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (ω : E → Bool) : 0 ≤ wt p ω := by
  unfold wt
  apply Finset.prod_nonneg
  intro e _
  cases ω e
  · simp only [Bool.false_eq_true, ↓reduceIte]
    linarith [(hp e).2]
  · simp only [↓reduceIte]
    exact (hp e).1

private lemma sum_wt_eq_one {E : Type*} [Fintype E] [DecidableEq E] (p : E → ℝ) :
    (∑ ω : E → Bool, wt p ω) = 1 := by
  unfold wt
  have h := Fintype.prod_sum (fun (e : E) (b : Bool) => if b then p e else 1 - p e)
  rw [← h]
  apply Finset.prod_eq_one
  intro e _
  simp

private lemma expVal_const {E : Type*} [Fintype E] [DecidableEq E] (p : E → ℝ) (c : ℝ) :
    expVal p (fun _ => c) = c := by
  unfold expVal
  rw [← Finset.sum_mul, sum_wt_eq_one, one_mul]

private lemma expVal_mul_of_disjoint_supp {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (A : Finset E) (g₁ g₂ : (E → Bool) → ℝ)
    (h1 : ∀ ω₁ ω₂ : E → Bool, (∀ e ∈ A, ω₁ e = ω₂ e) → g₁ ω₁ = g₁ ω₂)
    (h2 : ∀ ω₁ ω₂ : E → Bool, (∀ e : E, e ∉ A → ω₁ e = ω₂ e) → g₂ ω₁ = g₂ ω₂) :
    expVal p (fun ω => g₁ ω * g₂ ω) = expVal p g₁ * expVal p g₂ := by
  let E₁ := {x : E // x ∈ A}
  let E₂ := {x : E // x ∉ A}
  let Ω₁ := E₁ → Bool
  let Ω₂ := E₂ → Bool
  let eqv : (E → Bool) ≃ Ω₁ × Ω₂ :=
    { toFun := fun ω => (fun x => ω x.1, fun x => ω x.1)
      invFun := fun pair x => if hx : x ∈ A then pair.1 ⟨x, hx⟩ else pair.2 ⟨x, hx⟩
      left_inv := fun ω => by funext x; by_cases hx : x ∈ A <;> simp [hx]
      right_inv := fun pair => by
        ext ⟨x, hx⟩
        · simp [hx]
        · simp [hx] }
  let p₁ : E₁ → ℝ := fun x => p x.1
  let p₂ : E₂ → ℝ := fun x => p x.1
  let G₁ : Ω₁ → ℝ := fun ω₁ => g₁ (eqv.symm (ω₁, fun _ => false))
  let G₂ : Ω₂ → ℝ := fun ω₂ => g₂ (eqv.symm (fun _ => false, ω₂))
  have hg1 : ∀ pair : Ω₁ × Ω₂, g₁ (eqv.symm pair) = G₁ pair.1 := fun pair =>
    h1 _ _ (fun x hx => by simp [eqv, hx])
  have hg2 : ∀ pair : Ω₁ × Ω₂, g₂ (eqv.symm pair) = G₂ pair.2 := fun pair =>
    h2 _ _ (fun x hx => by simp [eqv, hx])
  have hwt : ∀ pair : Ω₁ × Ω₂, wt p (eqv.symm pair) = wt p₁ pair.1 * wt p₂ pair.2 := by
    intro pair
    unfold wt
    let eSum : E ≃ E₁ ⊕ E₂ :=
      { toFun := fun x => if hx : x ∈ A then Sum.inl ⟨x, hx⟩ else Sum.inr ⟨x, hx⟩
        invFun := Sum.elim Subtype.val Subtype.val
        left_inv := fun x => by by_cases hx : x ∈ A <;> simp [hx]
        right_inv := fun s => by rcases s with ⟨x, hx⟩ | ⟨x, hx⟩ <;> simp [hx] }
    rw [← eSum.symm.prod_comp, Fintype.prod_sum_type]
    congr 1
    · apply Finset.prod_congr rfl
      intro ⟨x, hx⟩ _
      simp [eSum, eqv, p₁, hx]
    · apply Finset.prod_congr rfl
      intro ⟨x, hx⟩ _
      simp [eSum, eqv, p₂, hx]
  have h12 : expVal p (fun ω => g₁ ω * g₂ ω) =
      (∑ ω₁ : Ω₁, wt p₁ ω₁ * G₁ ω₁) * (∑ ω₂ : Ω₂, wt p₂ ω₂ * G₂ ω₂) := by
    unfold expVal
    rw [← eqv.symm.sum_comp]
    simp_rw [hwt, hg1, hg2]
    rw [Fintype.sum_prod_type]
    have hrew : ∀ ω₁ : Ω₁, (∑ ω₂ : Ω₂, wt p₁ ω₁ * wt p₂ ω₂ * (G₁ ω₁ * G₂ ω₂)) =
        (wt p₁ ω₁ * G₁ ω₁) * (∑ ω₂ : Ω₂, wt p₂ ω₂ * G₂ ω₂) := by
      intro ω₁
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω₂ _
      ring
    simp_rw [hrew]
    rw [← Finset.sum_mul]
  have h1eq : expVal p g₁ = ∑ ω₁ : Ω₁, wt p₁ ω₁ * G₁ ω₁ := by
    unfold expVal
    rw [← eqv.symm.sum_comp]
    simp_rw [hwt, hg1]
    rw [Fintype.sum_prod_type]
    have hrew : ∀ ω₁ : Ω₁, (∑ ω₂ : Ω₂, wt p₁ ω₁ * wt p₂ ω₂ * G₁ ω₁) =
        wt p₁ ω₁ * G₁ ω₁ * (∑ ω₂ : Ω₂, wt p₂ ω₂) := by
      intro ω₁
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω₂ _
      ring
    have hsum2 : (∑ ω₂ : Ω₂, wt p₂ ω₂) = 1 := sum_wt_eq_one p₂
    simp_rw [hrew, hsum2, mul_one]
  have h2eq : expVal p g₂ = ∑ ω₂ : Ω₂, wt p₂ ω₂ * G₂ ω₂ := by
    unfold expVal
    rw [← eqv.symm.sum_comp]
    simp_rw [hwt, hg2]
    rw [Fintype.sum_prod_type]
    have hrew : ∀ ω₁ : Ω₁, (∑ ω₂ : Ω₂, wt p₁ ω₁ * wt p₂ ω₂ * G₂ ω₂) =
        wt p₁ ω₁ * (∑ ω₂ : Ω₂, wt p₂ ω₂ * G₂ ω₂) := by
      intro ω₁
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro ω₂ _
      ring
    simp_rw [hrew]
    rw [← Finset.sum_mul, sum_wt_eq_one p₁, one_mul]
  rw [h12, h1eq, h2eq]

private lemma expVal_prod_of_disjoint_supp {E ι : Type*} [Fintype E] [DecidableEq E] [DecidableEq ι]
    (p : E → ℝ) (S : Finset ι) (supp : ι → Finset E) (f : ι → (E → Bool) → ℝ)
    (hdisj : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ → Disjoint (supp j₁) (supp j₂))
    (hdep : ∀ j ∈ S, ∀ ω₁ ω₂ : E → Bool, (∀ e ∈ supp j, ω₁ e = ω₂ e) → f j ω₁ = f j ω₂) :
    expVal p (fun ω => ∏ j ∈ S, f j ω) = ∏ j ∈ S, expVal p (f j) := by
  induction S using Finset.induction_on with
  | empty => simp [expVal_const]
  | @insert a S ha ih =>
    have hdisj' : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ → Disjoint (supp j₁) (supp j₂) :=
      fun j₁ h1 j₂ h2 hne => hdisj j₁ (mem_insert_of_mem h1) j₂ (mem_insert_of_mem h2) hne
    have hdep' : ∀ j ∈ S, ∀ ω₁ ω₂ : E → Bool, (∀ e ∈ supp j, ω₁ e = ω₂ e) → f j ω₁ = f j ω₂ :=
      fun j hj => hdep j (mem_insert_of_mem hj)
    have hmul : expVal p (fun ω => ∏ j ∈ insert a S, f j ω) =
        expVal p (f a) * expVal p (fun ω => ∏ j ∈ S, f j ω) := by
      simp_rw [Finset.prod_insert ha]
      apply expVal_mul_of_disjoint_supp p (supp a) (f a) (fun ω => ∏ j ∈ S, f j ω)
      · exact hdep a (mem_insert_self a S)
      · intro ω₁ ω₂ heq
        apply Finset.prod_congr rfl
        intro j hj
        apply hdep' j hj
        intro e he
        have hnot : e ∉ supp a := by
          have hd := hdisj a (mem_insert_self a S) j (mem_insert_of_mem hj) (fun h => ha (h ▸ hj))
          exact Finset.disjoint_right.mp hd he
        exact heq e hnot
    rw [hmul, ih hdisj' hdep', Finset.prod_insert ha]

private lemma expVal_single_coord {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (e₀ : E) (φ : Bool → ℝ) :
    expVal p (fun ω : E → Bool => φ (ω e₀)) = p e₀ * φ true + (1 - p e₀) * φ false := by
  let E' := {x : E // x ≠ e₀}
  let Ω' := E' → Bool
  let eqv : (E → Bool) ≃ Bool × Ω' :=
    { toFun := fun ω => (ω e₀, fun x => ω x.1)
      invFun := fun pair x => if hx : x = e₀ then pair.1 else pair.2 ⟨x, hx⟩
      left_inv := fun ω => by funext x; by_cases hx : x = e₀ <;> simp [hx]
      right_inv := fun pair => by
        ext
        · simp
        · rename_i x; simp [x.2] }
  let p' : E' → ℝ := fun x => p x.1
  have hwt : ∀ pair : Bool × Ω',
      wt p (eqv.symm pair) = (if pair.1 then p e₀ else 1 - p e₀) * wt p' pair.2 := by
    intro pair
    unfold wt
    let eSum : E ≃ Unit ⊕ E' :=
      { toFun := fun x => if hx : x = e₀ then Sum.inl () else Sum.inr ⟨x, hx⟩
        invFun := Sum.elim (fun _ => e₀) Subtype.val
        left_inv := fun x => by by_cases hx : x = e₀ <;> simp [hx]
        right_inv := fun s => by
          rcases s with ⟨⟩ | ⟨x, hx⟩
          · simp
          · simp [hx] }
    rw [← eSum.symm.prod_comp, Fintype.prod_sum_type]
    simp only [Fintype.prod_unique, eSum]
    congr 1
    · simp [eqv]
    · apply Finset.prod_congr rfl
      intro ⟨x, hx⟩ _
      simp [eqv, p', hx]
  unfold expVal
  rw [← eqv.symm.sum_comp]
  have hev : ∀ pair : Bool × Ω', φ (eqv.symm pair e₀) = φ pair.1 := fun pair => by simp [eqv]
  simp_rw [hwt, hev]
  rw [Fintype.sum_prod_type]
  have hrew : ∀ b : Bool,
      (∑ ω' : Ω', (if b then p e₀ else 1 - p e₀) * wt p' ω' * φ b) =
        (if b then p e₀ else 1 - p e₀) * φ b * (∑ ω' : Ω', wt p' ω') := by
    intro b
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω' _
    ring
  have hsum' : (∑ ω' : Ω', wt p' ω') = 1 := sum_wt_eq_one p'
  simp_rw [hrew, hsum', mul_one]
  rw [Fintype.sum_bool]
  simp

private lemma expVal_two_coords {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (e₁ e₂ : E) (hne : e₁ ≠ e₂) (φ : Bool → Bool → ℝ) :
    expVal p (fun ω : E → Bool => φ (ω e₁) (ω e₂)) =
      p e₁ * p e₂ * φ true true +
      p e₁ * (1 - p e₂) * φ true false +
      (1 - p e₁) * p e₂ * φ false true +
      (1 - p e₁) * (1 - p e₂) * φ false false := by
  let E' := {x : E // x ≠ e₁ ∧ x ≠ e₂}
  let Ω' := E' → Bool
  let eqv : (E → Bool) ≃ (Bool × Bool) × Ω' :=
    { toFun := fun ω => ((ω e₁, ω e₂), fun x => ω x.1)
      invFun := fun pair x =>
        if hx1 : x = e₁ then pair.1.1 else if hx2 : x = e₂ then pair.1.2 else pair.2 ⟨x, hx1, hx2⟩
      left_inv := fun ω => by
        funext x
        by_cases hx1 : x = e₁
        · simp [hx1]
        · by_cases hx2 : x = e₂
          · dsimp only; rw [dif_neg hx1, dif_pos hx2, hx2]
          · simp [hx1, hx2]
      right_inv := fun pair => by
        rcases pair with ⟨⟨b₁, b₂⟩, g⟩
        refine Prod.ext (Prod.ext ?_ ?_) ?_
        · simp
        · simp [hne.symm]
        · funext ⟨x, hx1, hx2⟩; simp [hx1, hx2] }
  let p' : E' → ℝ := fun x => p x.1
  have hwt : ∀ pair : (Bool × Bool) × Ω',
      wt p (eqv.symm pair) =
        (if pair.1.1 then p e₁ else 1 - p e₁) * (if pair.1.2 then p e₂ else 1 - p e₂) *
          wt p' pair.2 := by
    intro pair
    unfold wt
    let eSum : E ≃ Bool ⊕ E' :=
      { toFun := fun x => if hx1 : x = e₁ then Sum.inl true
          else if hx2 : x = e₂ then Sum.inl false else Sum.inr ⟨x, hx1, hx2⟩
        invFun := Sum.elim (fun b => if b then e₁ else e₂) Subtype.val
        left_inv := fun x => by
          by_cases hx1 : x = e₁
          · simp [hx1]
          · by_cases hx2 : x = e₂
            · simp [hx2, hne.symm]
            · simp [hx1, hx2]
        right_inv := fun s => by
          rcases s with b | ⟨x, hx1, hx2⟩
          · cases b <;> simp [hne.symm]
          · simp [hx1, hx2] }
    rw [← eSum.symm.prod_comp, Fintype.prod_sum_type]
    have hbool : (∏ b : Bool, if eqv.symm pair (eSum.symm (Sum.inl b)) then p (eSum.symm (Sum.inl b))
        else 1 - p (eSum.symm (Sum.inl b))) =
        (if pair.1.1 then p e₁ else 1 - p e₁) * (if pair.1.2 then p e₂ else 1 - p e₂) := by
      rw [Fintype.prod_bool]
      simp [eSum, eqv, hne.symm]
    rw [hbool]
    congr 1
    apply Finset.prod_congr rfl
    intro ⟨x, hx1, hx2⟩ _
    simp [eSum, eqv, p', hx1, hx2]
  unfold expVal
  rw [← eqv.symm.sum_comp]
  have hev : ∀ pair : (Bool × Bool) × Ω',
      φ (eqv.symm pair e₁) (eqv.symm pair e₂) = φ pair.1.1 pair.1.2 := fun pair => by
    simp [eqv, hne.symm]
  simp_rw [hwt, hev]
  rw [Fintype.sum_prod_type]
  have hrew : ∀ bb : Bool × Bool,
      (∑ ω' : Ω', (if bb.1 then p e₁ else 1 - p e₁) * (if bb.2 then p e₂ else 1 - p e₂) *
        wt p' ω' * φ bb.1 bb.2) =
      (if bb.1 then p e₁ else 1 - p e₁) * (if bb.2 then p e₂ else 1 - p e₂) * φ bb.1 bb.2 *
        (∑ ω' : Ω', wt p' ω') := by
    intro bb
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro ω' _
    ring
  have hsum' : (∑ ω' : Ω', wt p' ω') = 1 := sum_wt_eq_one p'
  simp_rw [hrew, hsum', mul_one]
  rw [Fintype.sum_prod_type, Fintype.sum_bool]
  simp only [Fintype.sum_bool, ↓reduceIte, Bool.false_eq_true]
  ring

private lemma weighted_markov_exp_bound {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (X : (E → Bool) → ℝ) (t lam B : ℝ) (hlam : 0 ≤ lam)
    (hmgf : expVal p (fun ω => exp (lam * X ω)) ≤ B) :
    (∑ ω ∈ univ.filter (fun ω : E → Bool => t ≤ X ω), wt p ω) ≤ exp (-lam * t) * B := by
  let bad := univ.filter (fun ω : E → Bool => t ≤ X ω)
  have hle1 : exp (lam * t) * (∑ ω ∈ bad, wt p ω) ≤ ∑ ω ∈ bad, wt p ω * exp (lam * X ω) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro ω hω
    have ht : t ≤ X ω := (mem_filter.mp hω).2
    have hwt_nn : 0 ≤ wt p ω := wt_nonneg p hp ω
    calc exp (lam * t) * wt p ω = wt p ω * exp (lam * t) := mul_comm _ _
      _ ≤ wt p ω * exp (lam * X ω) :=
        mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left ht hlam)) hwt_nn
  have hle2 : ∑ ω ∈ bad, wt p ω * exp (lam * X ω) ≤ expVal p (fun ω => exp (lam * X ω)) :=
    Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun ω _ _ => mul_nonneg (wt_nonneg p hp ω) (Real.exp_pos _).le)
  have hle3 : exp (lam * t) * (∑ ω ∈ bad, wt p ω) ≤ B := (hle1.trans hle2).trans hmgf
  have hmul := mul_le_mul_of_nonneg_left hle3 (Real.exp_pos (-lam * t)).le
  have hcancel : exp (-lam * t) * (exp (lam * t) * (∑ ω ∈ bad, wt p ω)) = ∑ ω ∈ bad, wt p ω := by
    rw [← mul_assoc, ← Real.exp_add]
    have hz : -lam * t + lam * t = 0 := by ring
    rw [hz, Real.exp_zero, one_mul]
  rwa [hcancel] at hmul

private lemma sum_wt_union_le {E : Type*} [Fintype E] [DecidableEq E]
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (A B : Finset (E → Bool)) :
    (∑ ω ∈ A ∪ B, wt p ω) ≤ (∑ ω ∈ A, wt p ω) + (∑ ω ∈ B, wt p ω) := by
  have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := wt p)
  have hnn : 0 ≤ ∑ ω ∈ A ∩ B, wt p ω := Finset.sum_nonneg fun ω _ => wt_nonneg p hp ω
  linarith

private lemma weighted_two_sided_hoeffding {E ι : Type*} [Fintype E] [DecidableEq E] [DecidableEq ι]
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1)
    (S : Finset ι) (supp : ι → Finset E) (c : ι → ℝ) (f : ι → (E → Bool) → ℝ)
    (V : ℝ) (hV : 0 < V) (hsum_sq : (∑ j ∈ S, (c j) ^ 2) ≤ V) (t : ℝ) (ht : 0 ≤ t)
    (hdisj : ∀ j₁ ∈ S, ∀ j₂ ∈ S, j₁ ≠ j₂ → Disjoint (supp j₁) (supp j₂))
    (hdep : ∀ j ∈ S, ∀ ω₁ ω₂ : E → Bool, (∀ e ∈ supp j, ω₁ e = ω₂ e) → f j ω₁ = f j ω₂)
    (hmgf : ∀ j ∈ S, ∀ s : ℝ, expVal p (fun ω => exp (s * f j ω)) ≤ exp (s ^ 2 / 8)) :
    (∑ ω ∈ univ.filter (fun ω : E → Bool => t ≤ |∑ j ∈ S, c j * f j ω|), wt p ω) ≤
      2 * exp (-2 * t ^ 2 / V) := by
  let lam : ℝ := 4 * t / V
  have hlam : 0 ≤ lam := by positivity
  have hexp_bound : ∀ (sgn : ℝ), sgn ^ 2 = 1 →
      expVal p (fun ω => exp (lam * (sgn * ∑ j ∈ S, c j * f j ω))) ≤ exp (V * lam ^ 2 / 8) := by
    intro sgn hsgn
    have hprod : (fun ω => exp (lam * (sgn * ∑ j ∈ S, c j * f j ω))) =
        (fun ω => ∏ j ∈ S, exp ((lam * sgn * c j) * f j ω)) := by
      funext ω
      rw [← Real.exp_sum, Finset.mul_sum, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      ring
    rw [hprod]
    rw [expVal_prod_of_disjoint_supp p S supp (fun j ω => exp ((lam * sgn * c j) * f j ω)) hdisj
      (fun j hj ω₁ ω₂ heq => by rw [hdep j hj ω₁ ω₂ heq])]
    have hle_prod : ∏ j ∈ S, expVal p (fun ω => exp ((lam * sgn * c j) * f j ω)) ≤
        ∏ j ∈ S, exp ((lam * sgn * c j) ^ 2 / 8) := by
      apply Finset.prod_le_prod
      · intro j _
        unfold expVal
        exact Finset.sum_nonneg fun ω _ => mul_nonneg (wt_nonneg p hp ω) (Real.exp_pos _).le
      · intro j hj
        exact hmgf j hj (lam * sgn * c j)
    have hprod_eq : ∏ j ∈ S, exp ((lam * sgn * c j) ^ 2 / 8) =
        exp ((∑ j ∈ S, (c j) ^ 2) * (lam ^ 2 / 8)) := by
      rw [← Real.exp_sum, Finset.sum_mul]
      congr 1
      apply Finset.sum_congr rfl
      intro j _
      have : (lam * sgn * c j) ^ 2 = (c j) ^ 2 * lam ^ 2 := by
        calc (lam * sgn * c j) ^ 2 = lam ^ 2 * sgn ^ 2 * (c j) ^ 2 := by ring
          _ = (c j) ^ 2 * lam ^ 2 := by rw [hsgn]; ring
      rw [this]
      ring
    have hle_V : exp ((∑ j ∈ S, (c j) ^ 2) * (lam ^ 2 / 8)) ≤ exp (V * lam ^ 2 / 8) := by
      apply Real.exp_le_exp.mpr
      have hnonneg : 0 ≤ lam ^ 2 / 8 := by positivity
      have := mul_le_mul_of_nonneg_right hsum_sq hnonneg
      linarith
    exact hle_prod.trans (hprod_eq ▸ hle_V)
  have hcal : exp (-lam * t) * exp (V * lam ^ 2 / 8) = exp (-2 * t ^ 2 / V) := by
    rw [← Real.exp_add]
    congr 1
    dsimp only [lam]
    field_simp [hV.ne']
    ring
  have hpos_tail := weighted_markov_exp_bound p hp (fun ω => ∑ j ∈ S, c j * f j ω) t lam
    (exp (V * lam ^ 2 / 8)) hlam (by simpa using hexp_bound 1 (by norm_num))
  have hneg_tail := weighted_markov_exp_bound p hp (fun ω => -(∑ j ∈ S, c j * f j ω)) t lam
    (exp (V * lam ^ 2 / 8)) hlam (by simpa using hexp_bound (-1) (by norm_num))
  rw [hcal] at hpos_tail hneg_tail
  have hsub : univ.filter (fun ω : E → Bool => t ≤ |∑ j ∈ S, c j * f j ω|) ⊆
      univ.filter (fun ω : E → Bool => t ≤ ∑ j ∈ S, c j * f j ω) ∪
      univ.filter (fun ω : E → Bool => t ≤ -(∑ j ∈ S, c j * f j ω)) := by
    intro ω hω
    simp only [mem_filter, mem_univ, true_and, mem_union] at hω ⊢
    rcases le_total 0 (∑ j ∈ S, c j * f j ω) with h | h
    · left; rwa [abs_of_nonneg h] at hω
    · right; rwa [abs_of_nonpos h] at hω
  have hsum_union : (∑ ω ∈ univ.filter (fun ω : E → Bool => t ≤ |∑ j ∈ S, c j * f j ω|), wt p ω) ≤
      (∑ ω ∈ univ.filter (fun ω : E → Bool => t ≤ ∑ j ∈ S, c j * f j ω), wt p ω) +
      (∑ ω ∈ univ.filter (fun ω : E → Bool => t ≤ -(∑ j ∈ S, c j * f j ω)), wt p ω) := by
    calc (∑ ω ∈ univ.filter (fun ω : E → Bool => t ≤ |∑ j ∈ S, c j * f j ω|), wt p ω)
        ≤ ∑ ω ∈ univ.filter (fun ω : E → Bool => t ≤ ∑ j ∈ S, c j * f j ω) ∪
            univ.filter (fun ω : E → Bool => t ≤ -(∑ j ∈ S, c j * f j ω)), wt p ω :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun ω _ _ => wt_nonneg p hp ω)
      _ ≤ _ := sum_wt_union_le p hp _ _
  linarith

private lemma sum_wt_biUnion_le {E ι : Type*} [Fintype E] [DecidableEq E] [DecidableEq ι]
    (p : E → ℝ) (hp : ∀ e, 0 ≤ p e ∧ p e ≤ 1) (I : Finset ι) (F : ι → Finset (E → Bool)) :
    (∑ ω ∈ I.biUnion F, wt p ω) ≤ ∑ i ∈ I, ∑ ω ∈ F i, wt p ω := by
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 := sum_wt_union_le p hp (F a) (s.biUnion F)
    linarith

theorem solve : OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H1_R1.H3 := by
  intro n K _ _ N U w q S2 t₁ t₂ t₃ hn hS2 ht₁ ht₂ ht₃ hq hsum_sq hbudget
  let E := K × Fin n
  let p : E → ℝ := fun e => q e.1
  have hp : ∀ e : E, 0 ≤ p e ∧ p e ≤ 1 := fun e => hq e.1
  let Aof (ω : E → Bool) (k : K) : Finset (Fin n) := (U k).filter (fun v => ω (k, v))
  let bad1 (uk : Fin n × K) : Finset (E → Bool) :=
    univ.filter fun ω => t₁ ≤ |((N uk.1 ∩ Aof ω uk.2).card : ℝ) - q uk.2 * ((N uk.1 ∩ U uk.2).card : ℝ)|
  let bad2 (ukl : Fin n × K × K) : Finset (E → Bool) :=
    if ukl.2.1 ≠ ukl.2.2 then
      univ.filter fun ω =>
        t₂ ≤ |((N ukl.1 ∩ (Aof ω ukl.2.1 ∩ Aof ω ukl.2.2)).card : ℝ) -
          q ukl.2.1 * q ukl.2.2 * ((N ukl.1 ∩ (U ukl.2.1 ∩ U ukl.2.2)).card : ℝ)|
    else ∅
  let bad3 (uy : Fin n × Fin n) : Finset (E → Bool) :=
    univ.filter fun ω =>
      t₃ ≤ |(∑ k : K, if uy.2 ∈ Aof ω k then (w uy.1 k : ℝ) else 0) -
        (∑ k : K, if uy.2 ∈ U k then q k * (w uy.1 k : ℝ) else 0)|
  have hn_posR : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  -- Bound 1: single set intersections
  have hbad1_bound : ∀ uk : Fin n × K, (∑ ω ∈ bad1 uk, wt p ω) ≤ 2 * exp (-2 * t₁ ^ 2 / (n : ℝ)) := by
    rintro ⟨u, k⟩
    let S := N u ∩ U k
    let supp : Fin n → Finset E := fun v => {(k, v)}
    let f : Fin n → (E → Bool) → ℝ := fun v ω => (if ω (k, v) then (1 : ℝ) else 0) - q k
    have hsum_eq : ∀ ω : E → Bool,
        ((N u ∩ Aof ω k).card : ℝ) - q k * ((N u ∩ U k).card : ℝ) = ∑ v ∈ S, 1 * f v ω := by
      intro ω
      have hinter : N u ∩ Aof ω k = S.filter (fun v => ω (k, v)) := by
        ext v; simp [S, Aof, and_assoc]
      rw [hinter, Finset.card_filter, Nat.cast_sum]
      simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, one_mul, f, Finset.sum_sub_distrib,
        Finset.sum_const, nsmul_eq_mul, mul_comm (S.card : ℝ) (q k)]
      rfl
    have hbad_eq : bad1 (u, k) = univ.filter (fun ω => t₁ ≤ |∑ v ∈ S, 1 * f v ω|) := by
      ext ω; simp [bad1, hsum_eq]
    rw [hbad_eq]
    apply weighted_two_sided_hoeffding p hp S supp (fun _ => 1) f (n : ℝ) hn_posR
    · simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
      have hle : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
      exact_mod_cast hle
    · exact ht₁
    · intro v₁ _ v₂ _ hne
      simp only [supp, Finset.disjoint_singleton]
      intro h; exact hne (Prod.mk.inj h).2
    · intro v _ ω₁ ω₂ heq
      dsimp only [f]
      rw [heq (k, v) (Finset.mem_singleton_self _)]
    · intro v _ s
      dsimp only [f]
      rw [expVal_single_coord p (k, v) (fun b => exp (s * ((if b then (1 : ℝ) else 0) - q k)))]
      simp only [↓reduceIte, Bool.false_eq_true, zero_sub, mul_neg]
      have hrew1 : s * (1 - q k) = (1 - q k) * s := by ring
      have hrew2 : -(s * q k) = -q k * s := by ring
      rw [hrew1, hrew2]
      have hadd : p (k, v) * exp ((1 - q k) * s) + (1 - p (k, v)) * exp (-q k * s) =
          (1 - q k) * exp (-q k * s) + q k * exp ((1 - q k) * s) := by dsimp only [p]; ring
      rw [hadd]
      exact hoeffding_mgf (q k) (hq k).1 (hq k).2 s
  -- Bound 2: distinct pair intersections
  have hbad2_bound : ∀ ukl : Fin n × K × K,
      (∑ ω ∈ bad2 ukl, wt p ω) ≤ 2 * exp (-2 * t₂ ^ 2 / (n : ℝ)) := by
    rintro ⟨u, k, l⟩
    dsimp only [bad2]
    split_ifs with hkl
    · let S := N u ∩ (U k ∩ U l)
      let supp : Fin n → Finset E := fun v => {(k, v), (l, v)}
      let f : Fin n → (E → Bool) → ℝ :=
        fun v ω => (if ω (k, v) = true ∧ ω (l, v) = true then (1 : ℝ) else 0) - q k * q l
      have hsum_eq : ∀ ω : E → Bool,
          ((N u ∩ (Aof ω k ∩ Aof ω l)).card : ℝ) -
            q k * q l * ((N u ∩ (U k ∩ U l)).card : ℝ) = ∑ v ∈ S, 1 * f v ω := by
        intro ω
        have hinter : N u ∩ (Aof ω k ∩ Aof ω l) = S.filter (fun v => ω (k, v) = true ∧ ω (l, v) = true) := by
          ext v; simp only [S, Aof, mem_inter, mem_filter]; tauto
        rw [hinter, Finset.card_filter, Nat.cast_sum]
        simp_rw [Nat.cast_ite, Nat.cast_one, Nat.cast_zero, one_mul, f, Finset.sum_sub_distrib,
          Finset.sum_const, nsmul_eq_mul, mul_comm (S.card : ℝ) (q k * q l)]
        rfl
      have hbad_eq : (univ.filter fun ω =>
          t₂ ≤ |((N u ∩ (Aof ω k ∩ Aof ω l)).card : ℝ) -
            q k * q l * ((N u ∩ (U k ∩ U l)).card : ℝ)|) =
          univ.filter (fun ω => t₂ ≤ |∑ v ∈ S, 1 * f v ω|) := by
        ext ω; simp [hsum_eq]
      rw [hbad_eq]
      apply weighted_two_sided_hoeffding p hp S supp (fun _ => 1) f (n : ℝ) hn_posR
      · simp only [one_pow, Finset.sum_const, nsmul_eq_mul, mul_one]
        have hle : S.card ≤ n := by simpa [Fintype.card_fin] using Finset.card_le_univ S
        exact_mod_cast hle
      · exact ht₂
      · intro v₁ _ v₂ _ hne
        rw [Finset.disjoint_left]
        intro e he1 he2
        simp only [supp, mem_insert, mem_singleton] at he1 he2
        rcases he1 with rfl | rfl <;> rcases he2 with h | h <;> exact hne (Prod.mk.inj h).2
      · intro v _ ω₁ ω₂ heq
        dsimp only [f]
        have h1 := heq (k, v) (by simp [supp])
        have h2 := heq (l, v) (by simp [supp])
        rw [h1, h2]
      · intro v _ s
        dsimp only [f]
        have hne_pair : ((k, v) : E) ≠ (l, v) := fun h => hkl (Prod.mk.inj h).1
        rw [expVal_two_coords p (k, v) (l, v) hne_pair
          (fun b₁ b₂ => exp (s * ((if b₁ = true ∧ b₂ = true then (1 : ℝ) else 0) - q k * q l)))]
        simp only [and_self, ↓reduceIte, Bool.false_eq_true, and_false, false_and, zero_sub, mul_neg]
        have hrew1 : s * (1 - q k * q l) = (1 - q k * q l) * s := by ring
        have hrew2 : -(s * (q k * q l)) = -(q k * q l) * s := by ring
        rw [hrew1, hrew2]
        have hcomb :
            p (k, v) * p (l, v) * exp ((1 - q k * q l) * s) +
            p (k, v) * (1 - p (l, v)) * exp (-(q k * q l) * s) +
            (1 - p (k, v)) * p (l, v) * exp (-(q k * q l) * s) +
            (1 - p (k, v)) * (1 - p (l, v)) * exp (-(q k * q l) * s) =
            (1 - q k * q l) * exp (-(q k * q l) * s) + (q k * q l) * exp ((1 - q k * q l) * s) := by
          dsimp only [p]; ring
        rw [hcomb]
        have hqk := hq k
        have hql := hq l
        exact hoeffding_mgf (q k * q l) (mul_nonneg hqk.1 hql.1)
          (mul_le_one₀ hqk.2 hql.1 hql.2) s
    · simp only [Finset.sum_empty]
      positivity
  -- Bound 3: weighted row sums
  have hbad3_bound : ∀ uy : Fin n × Fin n, (∑ ω ∈ bad3 uy, wt p ω) ≤ 2 * exp (-2 * t₃ ^ 2 / S2) := by
    rintro ⟨u, y⟩
    let S := (univ : Finset K).filter (fun k => y ∈ U k)
    let supp : K → Finset E := fun k => {(k, y)}
    let c : K → ℝ := fun k => (w u k : ℝ)
    let f : K → (E → Bool) → ℝ := fun k ω => (if ω (k, y) then (1 : ℝ) else 0) - q k
    have hsum_eq : ∀ ω : E → Bool,
        (∑ k : K, if y ∈ Aof ω k then (w u k : ℝ) else 0) -
        (∑ k : K, if y ∈ U k then q k * (w u k : ℝ) else 0) = ∑ k ∈ S, c k * f k ω := by
      intro ω
      have h1 : (∑ k : K, if y ∈ Aof ω k then (w u k : ℝ) else 0) =
          ∑ k ∈ S, (w u k : ℝ) * (if ω (k, y) then (1 : ℝ) else 0) := by
        rw [← Finset.sum_subset (Finset.filter_subset (fun k : K => y ∈ U k) univ)]
        · apply Finset.sum_congr rfl
          intro k hk
          have hyU : y ∈ U k := (mem_filter.mp hk).2
          by_cases hω : ω (k, y) = true <;> simp [Aof, hyU, hω]
        · intro k _ hk
          have hyU : y ∉ U k := fun h => hk (mem_filter.mpr ⟨mem_univ _, h⟩)
          have hyA : y ∉ Aof ω k := fun h => hyU (mem_filter.mp h).1
          simp [hyA]
      have h2 : (∑ k : K, if y ∈ U k then q k * (w u k : ℝ) else 0) =
          ∑ k ∈ S, (w u k : ℝ) * q k := by
        rw [← Finset.sum_filter (p := fun k : K => y ∈ U k)]
        apply Finset.sum_congr rfl
        intro k _
        ring
      rw [h1, h2, ← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro k _
      dsimp only [c, f]
      ring
    have hbad_eq : bad3 (u, y) = univ.filter (fun ω => t₃ ≤ |∑ k ∈ S, c k * f k ω|) := by
      ext ω; simp [bad3, hsum_eq]
    rw [hbad_eq]
    apply weighted_two_sided_hoeffding p hp S supp c f S2 hS2
    · calc (∑ k ∈ S, (w u k : ℝ) ^ 2) ≤ ∑ k : K, (w u k : ℝ) ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
        _ ≤ S2 := hsum_sq u
    · exact ht₃
    · intro k₁ _ k₂ _ hne
      simp only [supp, Finset.disjoint_singleton]
      intro h; exact hne (Prod.mk.inj h).1
    · intro k _ ω₁ ω₂ heq
      dsimp only [f]
      rw [heq (k, y) (Finset.mem_singleton_self _)]
    · intro k _ s
      dsimp only [f]
      rw [expVal_single_coord p (k, y) (fun b => exp (s * ((if b then (1 : ℝ) else 0) - q k)))]
      simp only [↓reduceIte, Bool.false_eq_true, zero_sub, mul_neg]
      have hrew1 : s * (1 - q k) = (1 - q k) * s := by ring
      have hrew2 : -(s * q k) = -q k * s := by ring
      rw [hrew1, hrew2]
      have hadd : p (k, y) * exp ((1 - q k) * s) + (1 - p (k, y)) * exp (-q k * s) =
          (1 - q k) * exp (-q k * s) + q k * exp ((1 - q k) * s) := by dsimp only [p]; ring
      rw [hadd]
      exact hoeffding_mgf (q k) (hq k).1 (hq k).2 s
  -- Union bound
  let allBad : Finset (E → Bool) :=
    (univ.biUnion bad1) ∪ (univ.biUnion bad2) ∪ (univ.biUnion bad3)
  have hallBad_lt : (∑ ω ∈ allBad, wt p ω) < 1 := by
    have h1 : (∑ ω ∈ univ.biUnion bad1, wt p ω) ≤
        ((n * Fintype.card K : ℕ) : ℝ) * 2 * exp (-2 * t₁ ^ 2 / (n : ℝ)) := by
      calc (∑ ω ∈ univ.biUnion bad1, wt p ω)
          ≤ ∑ uk : Fin n × K, ∑ ω ∈ bad1 uk, wt p ω := sum_wt_biUnion_le p hp univ bad1
        _ ≤ ∑ _uk : Fin n × K, 2 * exp (-2 * t₁ ^ 2 / (n : ℝ)) :=
            Finset.sum_le_sum fun uk _ => hbad1_bound uk
        _ = (Fintype.card (Fin n × K) : ℝ) * (2 * exp (-2 * t₁ ^ 2 / (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ((n * Fintype.card K : ℕ) : ℝ) * 2 * exp (-2 * t₁ ^ 2 / (n : ℝ)) := by
            rw [Fintype.card_prod, Fintype.card_fin]; ring
    have h2 : (∑ ω ∈ univ.biUnion bad2, wt p ω) ≤
        ((n * Fintype.card K * Fintype.card K : ℕ) : ℝ) * 2 * exp (-2 * t₂ ^ 2 / (n : ℝ)) := by
      calc (∑ ω ∈ univ.biUnion bad2, wt p ω)
          ≤ ∑ ukl : Fin n × K × K, ∑ ω ∈ bad2 ukl, wt p ω := sum_wt_biUnion_le p hp univ bad2
        _ ≤ ∑ _ukl : Fin n × K × K, 2 * exp (-2 * t₂ ^ 2 / (n : ℝ)) :=
            Finset.sum_le_sum fun ukl _ => hbad2_bound ukl
        _ = (Fintype.card (Fin n × K × K) : ℝ) * (2 * exp (-2 * t₂ ^ 2 / (n : ℝ))) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ((n * Fintype.card K * Fintype.card K : ℕ) : ℝ) * 2 * exp (-2 * t₂ ^ 2 / (n : ℝ)) := by
            rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin, Nat.mul_assoc]; ring
    have h3 : (∑ ω ∈ univ.biUnion bad3, wt p ω) ≤
        ((n * n : ℕ) : ℝ) * 2 * exp (-2 * t₃ ^ 2 / S2) := by
      calc (∑ ω ∈ univ.biUnion bad3, wt p ω)
          ≤ ∑ uy : Fin n × Fin n, ∑ ω ∈ bad3 uy, wt p ω := sum_wt_biUnion_le p hp univ bad3
        _ ≤ ∑ _uy : Fin n × Fin n, 2 * exp (-2 * t₃ ^ 2 / S2) :=
            Finset.sum_le_sum fun uy _ => hbad3_bound uy
        _ = (Fintype.card (Fin n × Fin n) : ℝ) * (2 * exp (-2 * t₃ ^ 2 / S2)) := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = ((n * n : ℕ) : ℝ) * 2 * exp (-2 * t₃ ^ 2 / S2) := by
            rw [Fintype.card_prod, Fintype.card_fin]; ring
    have hu1 := sum_wt_union_le p hp ((univ.biUnion bad1) ∪ (univ.biUnion bad2)) (univ.biUnion bad3)
    have hu2 := sum_wt_union_le p hp (univ.biUnion bad1) (univ.biUnion bad2)
    dsimp only [allBad]
    linarith
  obtain ⟨ω, hω⟩ : ∃ ω : E → Bool, ω ∉ allBad := by
    by_contra hno
    push Not at hno
    have hall : allBad = univ := by
      ext ω; simp [hno ω]
    have hsum1 : (∑ ω ∈ allBad, wt p ω) = 1 := by
      rw [hall]; exact sum_wt_eq_one p
    linarith
  refine ⟨Aof ω, fun k => Finset.filter_subset _ _, ?_, ?_, ?_⟩
  · intro u k
    by_contra h
    push Not at h
    apply hω
    exact mem_union_left _ (mem_union_left _ (mem_biUnion.mpr ⟨(u, k), mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩))
  · intro u k l hkl
    by_contra h
    push Not at h
    apply hω
    refine mem_union_left _ (mem_union_right _ (mem_biUnion.mpr ⟨(u, k, l), mem_univ _, ?_⟩))
    simp only [bad2, if_pos hkl, mem_filter, mem_univ, true_and]
    exact h
  · intro u y
    by_contra h
    push Not at h
    apply hω
    exact mem_union_right _ (mem_biUnion.mpr ⟨(u, y), mem_univ _, mem_filter.mpr ⟨mem_univ _, h⟩⟩)

end OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H1_R1_H3

theorem OMA.solution :
    OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H1_R1.H3 :=
  OMA.P_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H1_R1_H3.solve
