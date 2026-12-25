import OMAReductions.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H1_R1

-- Step Erdos743.erdos_743.variants.almost_linear_degree.R1.H1.R1.H1.R1.H1.R1.H4: hypothesis H4 of reduction Erdos743.erdos_743.variants.almost_linear_degree.R1.H1.R1.H1.R1.H1.R1
-- Credit: @wholien
-- H4 := ∀ p : ℝ, 0 < p → p ≤ (1 : ℝ) / 100000000 →   ∀ᶠ n : ℕ in atTop,   ∀ (T : (k : ℕ) → SimpleGraph (Fin k)) (J : Finset ℕ),     (∀ k ∈ Set.Icc 2 n, (T k).IsTree) →     J ⊆ Icc ((n + 3) / 4) (n / 2) →     J.card = n / 1000 →     (∀ k ∈ J, n / 1000 ≤ (univ.filter fun x => (T k).degree x = 1).card) →     let S := Set.Icc 2 n     ∃ (C : (k : S) → Set (Fin k)) (par : (k : S) → {v : Fin k // v ∉ C k} → C k),       (∀ k x, (T (k : S)).Adj x.val (par k x).val ∧         ∀ y, (T (k : S)).Adj x.val y → y = (par k x).val) ∧       (∀ k, ((T (k : S)).induce (C k)).IsTree) ∧       (∀ k : S, k.val ∉ J → C k = Set.univ) ∧       (∀ k : S, (Nat.card {v : Fin k // v ∉ C k} : ℝ) ≤ 600 * p * (n : ℝ)) ∧       (∑ k : S, Nat.card {v : Fin k // v ∉ C k}) = ⌊p * (n : ℝ) ^ 2 / 2⌋₊

open SimpleGraph Finset Filter
open scoped Classical

private lemma allocate {α : Type} [Fintype α] (J : Finset α) (b m : ℕ)
    (h : m ≤ J.card * b) : ∃ r : α → ℕ, (∀ x, r x ≤ b) ∧
    (∀ x ∉ J, r x = 0) ∧ ∑ x, r x = m := by
  induction J using Finset.induction_on generalizing m with
  | empty =>
    simp at h
    exact ⟨fun _ => 0, by simp [h]⟩
  | @insert x J hx ih =>
    rw [card_insert_of_notMem hx, Nat.succ_mul] at h
    obtain ⟨r,hr,hz,hs⟩ := ih (m-b) (by omega)
    refine ⟨fun y => r y + if x = y then min b m else 0, ?_, ?_, ?_⟩
    · intro y
      by_cases he : x = y
      · subst y; simp [hz x hx]
      · simpa [he] using hr y
    · intro y hy
      simp only [mem_insert, not_or] at hy
      simp [hz y hy.2, Ne.symm hy.1]
    · rw [sum_add_distrib, hs]; simp; omega

-- The walk projection follows @rafajero's Cap09.prunedTree in bounded_degree.R2.H2.R1.H1.
private lemma trim {k : ℕ} (G : SimpleGraph (Fin k)) (ht : G.IsTree)
    (A : Finset (Fin k)) (small : A.card < k) (leaves : ∀ x ∈ A, G.degree x = 1) :
    let C := {x | x ∉ A}
    ∃ par : {x // x ∉ C} → C, (∀ x, G.Adj x.val (par x).val ∧
      ∀ y, G.Adj x.val y → y = (par x).val) ∧ (G.induce C).IsTree := by
  let C : Set (Fin k) := {x | x ∉ A}
  obtain ⟨z,hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (show A.card < (univ : Finset (Fin k)).card by simpa using small)
  have parent (x : {x // x ∉ C}) : ∃ y : C, G.Adj x.val y.val ∧
      ∀ v, G.Adj x.val v → v = y.val := by
    have hx : x.val ∈ A := by simpa [C] using x.property
    obtain ⟨y,e,u⟩ := degree_eq_one_iff_existsUnique_adj.mp (leaves _ hx)
    refine ⟨⟨y, ?_⟩, e, u⟩
    intro hy
    have v := degree_eq_one_iff_existsUnique_adj.mp (leaves y hy)
    have closed {a b} (w : G.Walk a b) (ha : a = x.val ∨ a = y) : b = x.val ∨ b = y := by
      induction w with
      | nil => exact ha
      | cons d _ ih =>
        apply ih
        rcases ha with rfl | rfl
        · exact Or.inr (u _ d)
        · exact Or.inl (v.unique d e.symm)
    rcases closed (ht.connected.preconnected x.val z).some (.inl rfl) with rfl | rfl
    · exact hz.2 hx
    · exact hz.2 hy
  choose par hp using parent
  let r (x : Fin k) : C := if h : x ∈ C then ⟨x,h⟩ else par ⟨x,h⟩
  have fix (x : C) : r x.val = x := by simp [r,x.property]
  have proj {x y} (e : G.Adj x y) : r x = r y ∨ (G.induce C).Adj (r x) (r y) := by
    by_cases a : x ∈ C
    · by_cases b : y ∈ C
      · right; simp only [r,dif_pos a,dif_pos b]; exact e
      · left
        change r x = (if h : y ∈ C then (⟨y,h⟩ : C) else par ⟨y,h⟩)
        rw [dif_neg b]
        exact (congrArg r ((hp ⟨y,b⟩).2 x e.symm)).trans (fix _)
    · left
      change (if h : x ∈ C then (⟨x,h⟩ : C) else par ⟨x,h⟩) = _
      rw [dif_neg a]
      exact ((congrArg r ((hp ⟨x,a⟩).2 y e)).trans (fix _)).symm
  have walk {x y} (w : G.Walk x y) : (G.induce C).Reachable (r x) (r y) := by
    induction w with
    | nil => exact .rfl
    | cons e _ ih =>
      rcases proj e with h | h
      · rw [h]; exact ih
      · exact h.reachable.trans ih
  refine ⟨par,hp,{preconnected := ?_, nonempty := ⟨r z⟩, isAcyclic := ht.isAcyclic.induce _}⟩
  intro x y
  simpa only [fix] using walk (ht.connected.preconnected x.val y.val).some

theorem OMA.solution : OMA.R_Erdos743_erdos_743_variants_almost_linear_degree_R1_H1_R1_H1_R1_H1_R1.H4 := by
  intro p hp hsmall
  filter_upwards [eventually_ge_atTop 11000, (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1 / p))] with n hn hn' T J tree sub size many
  let S := Set.Icc 2 n
  have mem (k : J) : k.val ∈ S := by
    have h := mem_Icc.mp (sub k.property)
    exact ⟨by omega, by omega⟩
  let e : J ↪ S := ⟨fun k => ⟨k.val,mem k⟩, fun _ _ h => Subtype.ext (congrArg (fun z : S => z.val) h)⟩
  let B := J.attach.map e
  have eq (k : S) : k ∈ B ↔ k.val ∈ J := by
    constructor
    · intro h; obtain ⟨a,_,rfl⟩ := mem_map.mp h; exact a.property
    · intro h; exact mem_map.mpr ⟨⟨k.val,h⟩,mem_attach _ _,Subtype.ext rfl⟩
  let b := ⌊600 * p * (n : ℝ)⌋₊
  have pos : 1 ≤ (n : ℝ) * p := (div_le_iff₀ hp).mp hn'
  have bn : b ≤ n/1000 := by
    apply Nat.le_div_iff_mul_le (by decide : 0 < 1000) |>.mpr
    have hb : (b : ℝ) ≤ 600*p*n := Nat.floor_le (by positivity)
    have : (b : ℝ)*1000 ≤ n := by nlinarith [mul_le_mul_of_nonneg_right hsmall (Nat.cast_nonneg (α := ℝ) n)]
    exact_mod_cast this
  have budget : ⌊p * (n : ℝ)^2 / 2⌋₊ ≤ B.card * b := by
    have hj : n ≤ 1100 * B.card := by simp only [B,card_map,card_attach,size]; omega
    have hj' : (n : ℝ) ≤ 1100 * B.card := by exact_mod_cast hj
    have hb : 550*p*n ≤ (b : ℝ) := by nlinarith [Nat.lt_floor_add_one (600*p*(n:ℝ))]
    have hh := mul_le_mul hj' hb (by positivity) (by positivity)
    have res : p*(n:ℝ)^2/2 ≤ (↑(B.card * b : ℕ) : ℝ) := by push_cast; nlinarith
    exact Nat.floor_le_of_le res
  obtain ⟨r,hr,hz,total⟩ := allocate B b _ budget
  have pick (k : S) : ∃ A : Finset (Fin k.val), A.card = r k ∧ A.card < k.val ∧
      ∀ x ∈ A, (T k).degree x = 1 := by
    by_cases h : k.val ∈ J
    · obtain ⟨A,hA,ha⟩ := exists_subset_card_eq ((hr k).trans (bn.trans (many _ h)))
      have hk := mem_Icc.mp (sub h)
      exact ⟨A,ha,by have := hr k; omega,fun x hx => (mem_filter.mp (hA hx)).2⟩
    · exact ⟨∅,(hz k (mt (eq k).mp h)).symm,by simpa using (show 0 < k.val by have := k.property.1; omega),by simp⟩
  choose A card lt leaf using pick
  choose par adj tr using fun k : S => trim (T k) (tree _ k.property) (A k) (lt k) (leaf k)
  let C (k : S) : Set (Fin k.val) := {x | x ∉ A k}
  have count (k : S) : Nat.card {v : Fin k.val // v ∉ C k} = r k := by
    have h : {v : Fin k.val | v ∉ C k} = (A k : Set (Fin k.val)) := by ext; simp [C]
    rw [show Nat.card {v : Fin k.val // v ∉ C k} = Nat.card ↥{v : Fin k.val | v ∉ C k} from rfl,h]
    simpa using card k
  refine ⟨C,par,adj,tr,?_,?_,?_⟩
  · intro k h
    have he := card_eq_zero.mp ((card k).trans (hz k (mt (eq k).mp h)))
    ext; simp [C,he]
  · intro k; rw [count]; exact (Nat.cast_le.mpr (hr k)).trans (Nat.floor_le (by positivity))
  · simpa only [count] using total
