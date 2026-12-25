import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H3_R1
import Mathlib

-- Credit: @wholien, combining the star, contact and OpenTarget arguments.
namespace UnrestrictedTen
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1182.erdos_1182.variants.small_values.R2.H2.R2.lean
-- Credit: @bigdegenenergy, star embedding from @KoaOkano
open SimpleGraph

section Star
open scoped Classical

private def Found {n N : ℕ} (m : ℕ) (C : SimpleGraph (Fin N)) : Prop :=
  ∃ f : Fin n ↪ Fin N, ∀ i j, i < j →
    m.testBit (i.val*n+j.val) = false → ¬ C.Adj (f i) (f j)

private def missing {n : ℕ} (m : ℕ) (i j : Fin n) : Bool :=
  m.testBit ((min i j).val*n+(max i j).val)

private def holes {n : ℕ} (m : ℕ) (p : Fin n) : Finset {i : Fin n // i ≠ p} :=
  Finset.univ.filter fun i => missing m p i.1

private theorem independent {n N m : ℕ} {C : SimpleGraph (Fin N)}
    (S : Finset (Fin N)) (card : n ≤ S.card) (ind : C.IsIndepSet (S : Set _)) :
    Found (n:=n) m C := by
  classical
  obtain ⟨A, sub, eq⟩ := Finset.exists_subset_card_eq card
  let e : Fin n ≃ A := Fintype.equivOfCardEq (by simp [eq])
  let f : Fin n ↪ Fin N := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨f,?_⟩
  intro i j _ _ adj
  exact ind (sub (e i).2) (sub (e j).2) adj.ne adj

private theorem star {n N m : ℕ} (p : Fin n) (C : SimpleGraph (Fin N))
    (S : Finset (Fin N)) (size : S.card+1=n) (ind : C.IsIndepSet (S : Set _))
    (y : Fin N) (out : y ∉ S)
    (few : (S.filter (C.Adj y)).card ≤ (holes m p).card) : Found (n:=n) m C := by
  classical
  let A := {i : Fin n // i ≠ p}
  let e : A ≃ S := Fintype.equivOfCardEq (by
    change Fintype.card {i : Fin n // ¬ i=p} = _
    rw [Fintype.card_subtype_compl]
    simp
    omega)
  let contacts : Finset A := Finset.univ.filter fun i => C.Adj y (e i).1
  have bound : contacts.card ≤ (S.filter (C.Adj y)).card := by
    apply Finset.card_le_card_of_injOn (fun i : A => (e i).1)
    · intro i hi
      exact Finset.mem_filter.mpr ⟨(e i).2,(Finset.mem_filter.mp hi).2⟩
    · exact (Subtype.val_injective.comp e.injective).injOn
  obtain ⟨selected,sub,num⟩ := Finset.exists_subset_card_eq (bound.trans few)
  obtain ⟨perm,eq⟩ := Equiv.Perm.exists_map_finset_eq contacts selected num.symm
  let place (i : A) := (e (perm.symm i)).1
  have inS (i : A) : place i ∈ S := (e _).2
  have allowed (i : A) (adj : C.Adj y (place i)) : missing m p i.1=true := by
    have hit : perm.symm i ∈ contacts := Finset.mem_filter.mpr ⟨Finset.mem_univ _,adj⟩
    have chosen : i ∈ selected := eq ▸ Finset.mem_map.mpr ⟨perm.symm i,hit,perm.apply_symm_apply i⟩
    exact (Finset.mem_filter.mp (sub chosen)).2
  let put (i : Fin n) := if h : i=p then y else place ⟨i,h⟩
  have inj : Function.Injective put := by
    intro i j h
    by_cases hi : i=p <;> by_cases hj : j=p
    · exact hi.trans hj.symm
    · simp only [put,dif_pos hi,dif_neg hj] at h
      exact (out (h ▸ inS ⟨j,hj⟩)).elim
    · simp only [put,dif_neg hi,dif_pos hj] at h
      exact (out (h ▸ inS ⟨i,hi⟩)).elim
    · simp only [put,dif_neg hi,dif_neg hj] at h
      exact congrArg Subtype.val (perm.symm.injective (e.injective (Subtype.ext h)))
  refine ⟨⟨put,inj⟩,?_⟩
  intro i j lt no adj
  change C.Adj (put i) (put j) at adj
  have absent : missing m i j=false := by simpa [missing,min_eq_left lt.le,max_eq_right lt.le] using no
  by_cases hi : i=p
  · subst i
    have hj : j≠p := lt.ne'
    simp only [put,dif_pos rfl,dif_neg hj] at adj
    simpa [absent] using allowed ⟨j,hj⟩ adj
  by_cases hj : j=p
  · subst j
    simp only [put,dif_neg hi,dif_pos rfl] at adj
    have yes := allowed ⟨i,hi⟩ adj.symm
    have present : missing m i p=true := by
      simpa only [missing,min_comm p i,max_comm p i] using yes
    simp [absent] at present
  · simp only [put,dif_neg hi,dif_neg hj] at adj
    exact ind (inS ⟨i,hi⟩) (inS ⟨j,hj⟩) adj.ne adj


/-- An independent set of size `n-1` already yields the pattern when some vertex has enough holes. -/
private theorem large {n m : ℕ} (p : Fin n) (threshold : n ≤ 2*(holes m p).card+2)
    (C : SimpleGraph (Fin (2*n-1))) (ht : C.CliqueFree 3) (S : Finset (Fin (2*n-1)))
    (high : n ≤ S.card+1) (ind : C.IsIndepSet (S : Set _)) : Found (n:=n) m C := by
  classical
  by_cases many : n ≤ S.card
  · exact independent S many ind
  have exactSize : S.card+1=n := by omega
  by_cases good : ∃ y ∉ S, (S.filter (C.Adj y)).card ≤ (holes m p).card
  · obtain ⟨y,out,few⟩ := good
    exact star p C S exactSize ind y out few
  push Not at good
  have outside : C.IsIndepSet (Sᶜ : Finset _) := by
    intro x hx y hy ne adj
    let a := S.filter (C.Adj x)
    let b := S.filter (C.Adj y)
    have dis : Disjoint a b := by
      apply Finset.disjoint_left.mpr
      intro z hxz hyz
      exact C.isIndepSet_neighborSet_of_triangleFree ht z
        (Finset.mem_filter.mp hxz).2.symm (Finset.mem_filter.mp hyz).2.symm ne adj
    have total : a.card+b.card ≤ S.card := by
      rw [← Finset.card_union_of_disjoint dis]
      exact Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
    have ax : (holes m p).card < a.card := good x (Finset.mem_compl.mp hx)
    have by' : (holes m p).card < b.card := good y (Finset.mem_compl.mp hy)
    omega
  apply independent Sᶜ _ outside
  rw [Finset.card_compl,Fintype.card_fin]
  omega



end Star
-- Credit: @wholien, adapting the AlphaEight section by @ZhuojuLi
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1182.erdos_1182.variants.small_values.R2.H2.R2.H2.R1.lean
-- Credit: adapts the independence-number structural reduction (pair_matching, label_classes,
-- fits_pair, and contact-counting) from R1.H2.R1.H1.R1.H3.R1.H2.R1.H1
-- and R1.H2.R1.H1.R1.H3.R1.H2.R1.H2 in lefttosolve2/open-math-agents (Apache-2.0;
-- Upstream NOTICE: Copyright 2026 Guillaume Baud and the Left to Solve contributors)
-- to both order-10 templates on 19 vertices.
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/181078
section AlphaEight

open SimpleGraph Finset
open scoped Classical

private def hole (m : ℕ) (i j : Fin 10) : Bool :=
  m.testBit ((min i j).val * 10 + (max i j).val)

private theorem hole_comm (m : ℕ) (i j : Fin 10) : hole m i j = hole m j i := by
  simp only [hole, min_comm i j, max_comm i j]

private def Fits (m : ℕ) (C : SimpleGraph (Fin 19)) : Prop :=
  ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j →
    m.testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

private theorem fits_of_labels {m : ℕ} (C : SimpleGraph (Fin 19)) {S : Finset (Fin 19)}
    (label : S ≃ Fin 10) (hlabel : ∀ a b : S, C.Adj a b → hole m (label a) (label b) = true) :
    Fits m C := by
  refine ⟨label.symm.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  intro i j hij hbit hadj
  have h := hlabel (label.symm i) (label.symm j) hadj
  simp only [Equiv.apply_symm_apply, hole, min_eq_left hij.le, max_eq_right hij.le, hbit] at h
  cases h

private theorem label_classes {S : Finset (Fin 19)} (hS : S.card = 10)
    {k : ℕ} (classes : Fin k → Finset (Fin 19)) (slots : Fin k → Finset (Fin 10))
    (hc : Pairwise fun i j => Disjoint (classes i) (classes j))
    (hs : Pairwise fun i j => Disjoint (slots i) (slots j))
    (hcap : ∀ i, (classes i).card ≤ (slots i).card) :
    ∃ label : S ≃ Fin 10, ∀ (i : Fin k) (v : S), v.val ∈ classes i → label v ∈ slots i := by
  classical
  have hex (i : Fin k) : Nonempty (classes i ↪ slots i) :=
    Function.Embedding.nonempty_of_card_le (by simpa using hcap i)
  let put (i : Fin k) : classes i ↪ slots i := Classical.choice (hex i)
  let touched : Set S := {v | ∃ i, v.val ∈ classes i}
  let assign (v : S) : Fin 10 :=
    if h : v ∈ touched then (put h.choose ⟨v.val, h.choose_spec⟩).val else 0
  have hpartial (i : Fin k) (v : S) (hv : v.val ∈ classes i) : assign v ∈ slots i := by
    have h : v ∈ touched := ⟨i, hv⟩
    have he : h.choose = i := by
      by_contra hn
      exact Finset.disjoint_left.mp (hc hn) h.choose_spec hv
    simp only [assign, dif_pos h]
    exact he ▸ (put h.choose ⟨v.val, h.choose_spec⟩).property
  have hput {i j : Fin k} {a : classes i} {b : classes j} (h : i = j)
      (hab : (put i a).val = (put j b).val) : a.val = b.val := by
    subst j
    exact congrArg Subtype.val ((put i).injective (Subtype.ext hab))
  have hinj : touched.InjOn assign := by
    intro a ha b hb hab
    have he : ha.choose = hb.choose := by
      by_contra hn
      exact Finset.disjoint_left.mp (hs hn)
        (hpartial ha.choose a ha.choose_spec) (hab ▸ hpartial hb.choose b hb.choose_spec)
    simp only [assign, dif_pos ha, dif_pos hb] at hab
    exact Subtype.ext (hput he hab)
  have hcard : Fintype.card S = (univ : Finset (Fin 10)).card := by simp [hS]
  obtain ⟨e, he⟩ := Set.MapsTo.exists_equiv_extend_of_card_eq (f := assign) hcard
    (fun _ _ => Finset.mem_univ _) hinj
  refine ⟨e.trans ⟨Subtype.val, fun i => ⟨i, Finset.mem_univ _⟩, fun _ => rfl, fun _ => rfl⟩, ?_⟩
  intro i v hv
  change (e v).val ∈ slots i
  rw [he v ⟨i, hv⟩]
  exact hpartial i v hv

private def pairSlots (p q : Fin 10) (L R B : Finset (Fin 10)) : Fin 5 → Finset (Fin 10) :=
  ![{p}, {q}, L, R, B]

private def validPairSlots (m : ℕ) (p q : Fin 10) (L R B : Finset (Fin 10)) : Prop :=
  (∀ i j, i ≠ j → Disjoint (pairSlots p q L R B i) (pairSlots p q L R B j)) ∧
  (∀ i ∈ L, hole m p i = true) ∧ (∀ i ∈ R, hole m q i = true) ∧
  (∀ i ∈ B, hole m p i = true ∧ hole m q i = true)

private theorem fits_pair {m : ℕ} (C : SimpleGraph (Fin 19)) {A : Finset (Fin 19)} (hA : A.card = 8)
    (hInd : C.IsIndepSet (A : Set (Fin 19))) {x y : Fin 19}
    (hx : x ∉ A) (hy : y ∉ A) (hxy : x ≠ y)
    (X Y : Finset (Fin 19)) (hX : X ⊆ A) (hY : Y ⊆ A)
    (hNX : ∀ z ∈ A, C.Adj x z → z ∈ X) (hNY : ∀ z ∈ A, C.Adj y z → z ∈ Y)
    (p q : Fin 10) (L R B : Finset (Fin 10)) (hslots : validPairSlots m p q L R B)
    (hleft : (X \ Y).card ≤ L.card) (hright : (Y \ X).card ≤ R.card)
    (hboth : (X ∩ Y).card ≤ B.card) (hcenters : C.Adj x y → hole m p q = true) : Fits m C := by
  let S := insert x (insert y A)
  let classes : Fin 5 → Finset (Fin 19) := ![{x}, {y}, X \ Y, Y \ X, X ∩ Y]
  have hS : S.card = 10 := by
    rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem hy, hA]
    simp [hxy, hx]
  have hdis : Pairwise (fun i j => Disjoint (classes i) (classes j)) := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [classes, Finset.disjoint_left] <;> grind
  have hcap (i : Fin 5) : (classes i).card ≤ (pairSlots p q L R B i).card := by
    fin_cases i <;> simp [classes, pairSlots, hleft, hright, hboth]
  obtain ⟨label, hl⟩ := label_classes hS classes (pairSlots p q L R B) hdis hslots.1 hcap
  have hlx (v : S) (hv : v.val = x) : label v = p := by
    simpa [classes, pairSlots] using hl 0 v (by simp [classes, hv])
  have hly (v : S) (hv : v.val = y) : label v = q := by
    simpa [classes, pairSlots] using hl 1 v (by simp [classes, hv])
  have hlX (v : S) (hv : v.val ∈ X) : hole m p (label v) = true := by
    by_cases h : v.val ∈ Y
    · exact (hslots.2.2.2 _ (hl 4 v (by simp [classes, hv, h]))).1
    · exact hslots.2.1 _ (hl 2 v (by simp [classes, hv, h]))
  have hlY (v : S) (hv : v.val ∈ Y) : hole m q (label v) = true := by
    by_cases h : v.val ∈ X
    · exact (hslots.2.2.2 _ (hl 4 v (by simp [classes, hv, h]))).2
    · exact hslots.2.2.1 _ (hl 3 v (by simp [classes, hv, h]))
  apply fits_of_labels C label
  intro a b hab
  have ha : a.val = x ∨ a.val = y ∨ a.val ∈ A := by simpa only [S, Finset.mem_insert] using a.property
  have hb : b.val = x ∨ b.val = y ∨ b.val ∈ A := by simpa only [S, Finset.mem_insert] using b.property
  rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb
  · rw [ha, hb] at hab; exact (C.loopless.irrefl x hab).elim
  · rw [hlx a ha, hly b hb]; exact hcenters (ha ▸ hb ▸ hab)
  · rw [hlx a ha]; exact hlX b (hNX _ hb (ha ▸ hab))
  · rw [hly a ha, hlx b hb, hole_comm]; exact hcenters (hb ▸ ha ▸ hab.symm)
  · rw [ha, hb] at hab; exact (C.loopless.irrefl y hab).elim
  · rw [hly a ha]; exact hlY b (hNY _ hb (ha ▸ hab))
  · rw [hlx b hb, hole_comm]; exact hlX a (hNX _ ha (hb ▸ hab.symm))
  · rw [hly b hb, hole_comm]; exact hlY a (hNY _ ha (hb ▸ hab.symm))
  · exact (hInd ha hb hab.ne hab).elim

private noncomputable def contacts (C : SimpleGraph (Fin 19)) (A : Finset (Fin 19))
    (x : Fin 19) : Finset (Fin 19) := A.filter (C.Adj x)

private theorem mem_contacts {C : SimpleGraph (Fin 19)} {A : Finset (Fin 19)} {x z : Fin 19} :
    z ∈ contacts C A x ↔ z ∈ A ∧ C.Adj x z := Finset.mem_filter

private theorem contacts_subset (C : SimpleGraph (Fin 19)) (A : Finset (Fin 19)) (x : Fin 19) :
    contacts C A x ⊆ A := Finset.filter_subset _ _

private theorem disjoint_contacts {C : SimpleGraph (Fin 19)} (ht : C.CliqueFree 3)
    (A : Finset (Fin 19)) {x y : Fin 19} (h : C.Adj x y) :
    Disjoint (contacts C A x) (contacts C A y) := by
  refine Finset.disjoint_left.mpr fun z hx hy => ?_
  exact C.isIndepSet_neighborSet_of_triangleFree ht z
    (mem_contacts.mp hx).2.symm (mem_contacts.mp hy).2.symm h.ne h

private theorem pair_matching (C : SimpleGraph (Fin 19)) (n : ℕ) (U : Finset (Fin 19))
    (hU : U.card = 2 * n)
    (hdeg : ∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, C.Adj x y → C.Adj x z → y = z) :
    ∃ f : Fin n × Bool ↪ Fin 19, (∀ a, f a ∈ U) ∧
      ∀ a b, C.Adj (f a) (f b) → a.1 = b.1 := by
  induction n generalizing U with
  | zero =>
    exact ⟨⟨fun a => a.1.elim0, fun {a} => a.1.elim0⟩, fun a => a.1.elim0, fun a => a.1.elim0⟩
  | succ n ih =>
    obtain ⟨x, hx, y, hy, hxy, hisol⟩ : ∃ x ∈ U, ∃ y ∈ U, x ≠ y ∧
        ∀ z ∈ (U.erase x).erase y, ¬ C.Adj x z ∧ ¬ C.Adj y z := by
      by_cases h : ∃ x ∈ U, ∃ y ∈ U, C.Adj x y
      · obtain ⟨x, hx, y, hy, hxy⟩ := h
        refine ⟨x, hx, y, hy, hxy.ne, fun z hz => ?_⟩
        have hzU := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
        exact ⟨fun h => (Finset.ne_of_mem_erase hz) (hdeg x hx y hy z hzU hxy h).symm,
          fun h => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hz))
            (hdeg y hy x hx z hzU hxy.symm h).symm⟩
      · push Not at h
        obtain ⟨x, hx⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
        have hxcard := Finset.card_erase_add_one hx
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < (U.erase x).card)
        refine ⟨x, hx, y, Finset.mem_of_mem_erase hy, (Finset.ne_of_mem_erase hy).symm, ?_⟩
        intro z hz
        have hzU := Finset.mem_of_mem_erase (Finset.mem_of_mem_erase hz)
        exact ⟨h x hx z hzU, h y (Finset.mem_of_mem_erase hy) z hzU⟩
    let V := (U.erase x).erase y
    have hVU : V ⊆ U := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
    have hxV : x ∉ V := fun h => (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase h)) rfl
    have hyV : y ∉ V := Finset.notMem_erase _ _
    have hV : V.card = 2 * n := by
      have hxcard := Finset.card_erase_add_one hx
      have hycard := Finset.card_erase_add_one (Finset.mem_erase.mpr ⟨hxy.symm, hy⟩)
      change ((U.erase x).erase y).card = 2 * n
      omega
    obtain ⟨f, hf, he⟩ := ih V hV fun a ha b hb c hc => hdeg a (hVU ha) b (hVU hb) c (hVU hc)
    let put (a : Fin (n + 1) × Bool) : Fin 19 :=
      Fin.cases (if a.2 then y else x) (fun i => f (i, a.2)) a.1
    have hinj : Function.Injective put := by
      rintro ⟨i, b⟩ ⟨j, c⟩ hij
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [put, Fin.cases_zero,
        Fin.cases_succ] at hij ⊢
      · cases b <;> cases c <;> simp_all
      · cases b <;> simp at hij
        · exact (hxV (hij.symm ▸ hf _)).elim
        · exact (hyV (hij.symm ▸ hf _)).elim
      · cases c <;> simp at hij
        · exact (hxV (hij ▸ hf _)).elim
        · exact (hyV (hij ▸ hf _)).elim
      · exact congrArg (fun a : Fin n × Bool => (a.1.succ, a.2)) (f.injective hij)
    refine ⟨⟨put, hinj⟩, ?_, ?_⟩
    · rintro ⟨i, b⟩
      change put (i, b) ∈ U
      cases i using Fin.cases <;> simp only [put, Fin.cases_zero, Fin.cases_succ]
      · cases b <;> assumption
      · exact hVU (hf _)
    · rintro ⟨i, b⟩ ⟨j, c⟩
      change C.Adj (put (i, b)) (put (j, c)) → i = j
      intro hij
      cases i using Fin.cases <;> cases j using Fin.cases <;> simp only [put, Fin.cases_zero,
        Fin.cases_succ] at hij ⊢
      · cases b
        · exact ((hisol _ (hf _)).1 hij).elim
        · exact ((hisol _ (hf _)).2 hij).elim
      · cases c
        · exact ((hisol _ (hf _)).1 hij.symm).elim
        · exact ((hisol _ (hf _)).2 hij.symm).elim
      · exact congrArg Fin.succ (he _ _ hij)

private theorem exists_isolated_of_odd_matching (C : SimpleGraph (Fin 19)) (S : Finset (Fin 19))
    (hodd : S.card % 2 = 1)
    (hdeg : ∀ x ∈ S, ∀ y ∈ S, ∀ z ∈ S, C.Adj x y → C.Adj x z → y = z) :
    ∃ z ∈ S, ∀ w ∈ S, ¬ C.Adj z w := by
  by_contra h
  push Not at h
  let H : SimpleGraph S := C.induce (S : Set (Fin 19))
  have h1 : ∀ v : S, H.degree v = 1 := by
    intro v
    obtain ⟨w, hw, hvw⟩ := h v.val v.property
    have hnf : H.neighborFinset v = {⟨w, hw⟩} := by
      ext u
      simp only [SimpleGraph.mem_neighborFinset, Finset.mem_singleton, Subtype.ext_iff]
      constructor
      · intro hu; exact hdeg v.val v.property u.val u.property w hw hu hvw
      · rintro rfl; exact hvw
    rw [← SimpleGraph.card_neighborFinset_eq_degree, hnf, Finset.card_singleton]
  have hsum := H.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl fun v _ => h1 v] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_coe, smul_eq_mul, mul_one] at hsum
  omega

private theorem fits_of_indep_eight_gen {m : ℕ} (C : SimpleGraph (Fin 19)) (ht : C.CliqueFree 3)
    (A : Finset (Fin 19)) (hA : A.card = 8) (hind : C.IsIndepSet (A : Set (Fin 19)))
    (hnine : ∀ I : Finset (Fin 19), I.card = 9 → ¬ C.IsIndepSet (I : Set (Fin 19)))
    (hSmall : ∀ x y, x ∉ A → y ∉ A → x ≠ y → ¬ C.Adj x y →
      (contacts C A x ∪ contacts C A y).card ≤ 4 → Fits m C)
    (hDisj : ∀ x y, x ∉ A → y ∉ A → x ≠ y → Disjoint (contacts C A x) (contacts C A y) →
      (contacts C A x).card ≤ 2 → (contacts C A y).card ≤ 3 → Fits m C)
    (hInter : ∀ x y, x ∉ A → y ∉ A → x ≠ y →
      (contacts C A x).card ≤ 3 → (contacts C A y).card ≤ 4 →
      0 < (contacts C A x ∩ contacts C A y).card →
      (contacts C A x ∪ contacts C A y).card ≤ 5 → Fits m C)
    (hMatch : ∀ U : Finset (Fin 19), U.card = 11 →
      (∀ x ∈ U, ∀ y ∈ U, ∀ z ∈ U, C.Adj x y → C.Adj x z → y = z) → Fits m C) :
    Fits m C := by
  let N := contacts C A
  let U := Aᶜ
  have hU : U.card = 11 := by rw [Finset.card_compl, Fintype.card_fin, hA]
  have sub (x : Fin 19) : N x ⊆ A := contacts_subset C A x
  have edge (S : Finset (Fin 19)) (hS : 9 ≤ S.card) : ∃ x ∈ S, ∃ y ∈ S, C.Adj x y := by
    obtain ⟨I, hIS, hI⟩ := Finset.exists_subset_card_eq hS
    by_contra! h
    exact hnine I hI fun x hx y hy _ => h x (hIS hx) y (hIS hy)
  have pos (x : Fin 19) (hx : x ∉ A) : 0 < (N x).card := by
    by_contra! h
    have hEmpty : N x = ∅ := Finset.card_eq_zero.mp (by omega)
    have hNot (y : Fin 19) (hy : y ∈ A) (hxy : C.Adj x y) : False := by
      have hm : y ∈ N x := mem_contacts.mpr ⟨hy, hxy⟩
      simp [hEmpty] at hm
    apply hnine (insert x A) (by rw [Finset.card_insert_of_notMem hx, hA])
    intro y hy z hz hne hadj
    change y ∈ insert x A at hy; change z ∈ insert x A at hz
    rw [Finset.mem_insert] at hy hz
    rcases hy with rfl | hy <;> rcases hz with rfl | hz
    · exact hne rfl
    · exact hNot z hz hadj
    · exact hNot y hy hadj.symm
    · exact hind hy hz hne hadj
  by_contra hfail
  have overlap {x y : Fin 19} (hx : x ∉ A) (hy : y ∉ A) (hxy : x ≠ y)
      (hx3 : (N x).card ≤ 3) (hy4 : (N y).card ≤ 4) :
      (N x ∩ N y).card ≤ (N x).card + (N y).card - 6 := by
    by_contra! h
    have hsum := Finset.card_union_add_card_inter (N x) (N y)
    apply hfail (hInter x y hx hy hxy hx3 hy4 ?_ ?_)
    · change 0 < (N x ∩ N y).card; omega
    · change (N x ∪ N y).card ≤ 5; omega
  have four_of_adj {y z : Fin 19} (hedge : C.Adj y z) (hy4 : 4 ≤ (N y).card)
      (hz4 : 4 ≤ (N z).card) : (N y).card = 4 ∧ (N z).card = 4 ∧ N y ∪ N z = A := by
    have hsub := Finset.union_subset (sub y) (sub z)
    have hle := Finset.card_le_card hsub
    have hsum := Finset.card_union_of_disjoint (disjoint_contacts ht A hedge)
    change (N y ∪ N z).card = (N y).card + (N z).card at hsum
    exact ⟨by omega, by omega, Finset.eq_of_subset_of_card_le hsub (by omega)⟩
  have split_contacts (x : Fin 19) {y z : Fin 19} (hedge : C.Adj y z) (hu : N y ∪ N z = A) :
      (N x ∩ N y).card + (N x ∩ N z).card = (N x).card := by
    have hdis : Disjoint (N x ∩ N y) (N x ∩ N z) :=
      (disjoint_contacts ht A hedge).mono Finset.inter_subset_right Finset.inter_subset_right
    rw [← Finset.card_union_of_disjoint hdis, ← Finset.inter_union_distrib_left, hu,
      Finset.inter_eq_left.mpr (sub x)]
  have contacts_ge_three (x : Fin 19) (hx : x ∉ A) : 3 ≤ (N x).card := by
    by_contra! hsmall
    have large (y : Fin 19) (hy : y ∉ A) (hxy : x ≠ y) : 4 ≤ (N y).card := by
      by_contra! hy3
      by_cases hdis : Disjoint (N x) (N y)
      · exact hfail (hDisj x y hx hy hxy hdis (by change (N x).card ≤ 2; omega) (by change (N y).card ≤ 3; omega))
      · have hI : 0 < (N x ∩ N y).card := by
          rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero] at hdis; omega
        have hb := overlap hx hy hxy (by omega) (by omega)
        omega
    have hcard : 9 ≤ (U.erase x).card := by
      have hxU : x ∈ U := Finset.mem_compl.mpr hx
      rw [Finset.card_erase_of_mem hxU, hU]; decide
    obtain ⟨y, hy, z, hz, hyz⟩ := edge (U.erase x) hcard
    have hxy := (Finset.ne_of_mem_erase hy).symm
    have hxz := (Finset.ne_of_mem_erase hz).symm
    have hyA := Finset.mem_compl.mp (Finset.mem_of_mem_erase hy)
    have hzA := Finset.mem_compl.mp (Finset.mem_of_mem_erase hz)
    obtain ⟨hy4, hz4, hu⟩ := four_of_adj hyz (large y hyA hxy) (large z hzA hxz)
    have hIy := overlap hx hyA hxy (by omega) hy4.le
    have hIz := overlap hx hzA hxz (by omega) hz4.le
    have hs := split_contacts x hyz hu
    have hp := pos x hx
    omega
  have contacts_ge_four (x : Fin 19) (hx : x ∉ A) : 4 ≤ (N x).card := by
    by_contra! hsmall
    have hx3 : (N x).card = 3 := by have := contacts_ge_three x hx; omega
    let L := U.filter fun w => (N w).card = 3
    have lmem {w : Fin 19} (hw : w ∈ L) : w ∉ A ∧ (N w).card = 3 := by
      obtain ⟨hU, hc⟩ := Finset.mem_filter.mp hw; exact ⟨Finset.mem_compl.mp hU, hc⟩
    have hL : L.card ≤ 2 := by
      have hdis : (L : Set (Fin 19)).PairwiseDisjoint N := by
        intro y hy z hz hyz
        obtain ⟨hyA, hy3⟩ := lmem hy; obtain ⟨hzA, hz3⟩ := lmem hz
        have hI := overlap hyA hzA hyz hy3.le (by omega)
        change Disjoint (N y) (N z)
        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]; omega
      have hsub : L.biUnion N ⊆ A := by
        intro y hy; obtain ⟨z, _, hyz⟩ := Finset.mem_biUnion.mp hy; exact sub z hyz
      have hc := Finset.card_le_card hsub
      rw [Finset.card_biUnion hdis, Finset.sum_congr rfl (fun w hw => (lmem hw).2)] at hc
      simp only [Finset.sum_const, nsmul_eq_mul] at hc
      change L.card * 3 ≤ A.card at hc; omega
    have hcard : 9 ≤ (U \ L).card := by
      have hLU : L ⊆ U := Finset.filter_subset _ _
      rw [Finset.card_sdiff_of_subset hLU, hU]; omega
    obtain ⟨y, hy, z, hz, hyz⟩ := edge (U \ L) hcard
    have outside {w : Fin 19} (hw : w ∈ U \ L) : w ∉ A ∧ 4 ≤ (N w).card := by
      obtain ⟨hwU, hwL⟩ := Finset.mem_sdiff.mp hw
      have hwA := Finset.mem_compl.mp hwU
      have hw3 := contacts_ge_three w hwA
      have hne : (N w).card ≠ 3 := fun h => hwL (Finset.mem_filter.mpr ⟨hwU, h⟩)
      exact ⟨hwA, by omega⟩
    obtain ⟨hyA, hy4⟩ := outside hy; obtain ⟨hzA, hz4⟩ := outside hz
    obtain ⟨hye, hze, hu⟩ := four_of_adj hyz hy4 hz4
    have hxy : x ≠ y := by rintro rfl; omega
    have hxz : x ≠ z := by rintro rfl; omega
    have hIy := overlap hx hyA hxy hx3.le hye.le
    have hIz := overlap hx hzA hxz hx3.le hze.le
    have hs := split_contacts x hyz hu
    omega
  apply hfail (hMatch U hU ?_)
  intro x hx y hy z hz hxy hxz
  have hx4 := contacts_ge_four x (Finset.mem_compl.mp hx)
  obtain ⟨he, hye, _⟩ := four_of_adj hxy hx4 (contacts_ge_four y (Finset.mem_compl.mp hy))
  obtain ⟨_, hze, _⟩ := four_of_adj hxz hx4 (contacts_ge_four z (Finset.mem_compl.mp hz))
  have compl {w : Fin 19} (h : C.Adj x w) (hc : (N w).card = 4) : N w = A \ N x := by
    apply Finset.eq_of_subset_of_card_le
    · intro a ha
      exact Finset.mem_sdiff.mpr ⟨sub w ha,
        fun hax => Finset.disjoint_left.mp (disjoint_contacts ht A h) hax ha⟩
    · rw [Finset.card_sdiff_of_subset (sub x), hA, he, hc]
  have heq : N y = N z := (compl hxy hye).trans (compl hxz hze).symm
  by_contra hyz
  have hn : ¬ C.Adj y z := C.isIndepSet_neighborSet_of_triangleFree ht x hxy hxz hyz
  exact hfail (hSmall y z (Finset.mem_compl.mp hy) (Finset.mem_compl.mp hz) hyz hn
    (by change (N y ∪ N z).card ≤ 4; rw [← heq, Finset.union_self, hye]))

private def m0Val : ℕ := 618970019714747783169716278

private def matchLabels0 : Fin 10 → Fin 5 × Bool :=
  ![(0, false), (1, false), (2, false), (1, true), (0, true),
    (3, false), (3, true), (2, true), (4, false), (4, true)]

private theorem fits_m0_of_indep_eight (C : SimpleGraph (Fin 19)) (ht : C.CliqueFree 3)
    (A : Finset (Fin 19)) (hA : A.card = 8) (hind : C.IsIndepSet (A : Set (Fin 19)))
    (hnine : ∀ I : Finset (Fin 19), I.card = 9 → ¬ C.IsIndepSet (I : Set (Fin 19))) :
    Fits m0Val C := by
  have hSmall : ∀ x y, x ∉ A → y ∉ A → x ≠ y → ¬ C.Adj x y →
      (contacts C A x ∪ contacts C A y).card ≤ 4 → Fits m0Val C := by
    intro x y hx hy hxy hn hu
    let U := contacts C A x ∪ contacts C A y
    exact fits_pair C hA hind hx hy hxy U U
      (Finset.union_subset (contacts_subset C A x) (contacts_subset C A y))
      (Finset.union_subset (contacts_subset C A x) (contacts_subset C A y))
      (fun z hz h => Finset.mem_union_left _ (mem_contacts.mpr ⟨hz, h⟩))
      (fun z hz h => Finset.mem_union_right _ (mem_contacts.mpr ⟨hz, h⟩))
      0 3 ∅ ∅ {1, 2, 4, 5} (by unfold validPairSlots m0Val; decide)
      (by simp) (by simp) (by simpa using hu) (fun h => (hn h).elim)
  refine fits_of_indep_eight_gen C ht A hA hind hnine hSmall ?_ ?_ ?_
  · intro x y hx hy hxy hdis hl hr
    refine fits_pair C hA hind hx hy hxy _ _ (contacts_subset C A x) (contacts_subset C A y)
      (fun z hz h => mem_contacts.mpr ⟨hz, h⟩) (fun z hz h => mem_contacts.mpr ⟨hz, h⟩)
      5 3 {0, 6} {1, 2, 4} ∅ (by unfold validPairSlots m0Val; decide)
      ((Finset.card_le_card Finset.sdiff_subset).trans hl)
      ((Finset.card_le_card Finset.sdiff_subset).trans hr)
      (by simp [Finset.disjoint_iff_inter_eq_empty.mp hdis]) (fun _ => by unfold hole m0Val; decide)
  · intro x y hx hy hxy hl hr hi hu
    let X := contacts C A x; let Y := contacts C A y
    have hn : ¬ C.Adj x y := fun h => by
      have he := Finset.disjoint_iff_inter_eq_empty.mp (disjoint_contacts ht A h); simp [he] at hi
    by_cases hu4 : (X ∪ Y).card ≤ 4
    · exact hSmall x y hx hy hxy hn hu4
    have hsum := Finset.card_union_add_card_inter X Y
    have hxsum := Finset.card_sdiff_add_card_inter X Y
    have hysum := Finset.card_sdiff_add_card_inter Y X
    rw [Finset.inter_comm Y X] at hysum
    change X.card ≤ 3 at hl
    change Y.card ≤ 4 at hr
    change 0 < (X ∩ Y).card at hi
    change (X ∪ Y).card ≤ 5 at hu
    have place := fits_pair (m := m0Val) C hA hind hx hy hxy X Y (contacts_subset C A x) (contacts_subset C A y)
      (fun z hz h => mem_contacts.mpr ⟨hz, h⟩) (fun z hz h => mem_contacts.mpr ⟨hz, h⟩) 5 2
    by_cases hb : 2 ≤ (X ∩ Y).card
    · exact place {6} {1, 7} {0, 3} (by unfold validPairSlots m0Val; decide)
        (by change (X \ Y).card ≤ 1; omega) (by change (Y \ X).card ≤ 2; omega)
        (by change (X ∩ Y).card ≤ 2; omega) (fun h => (hn h).elim)
    by_cases hx2 : X.card ≤ 2
    · exact place {6} {1, 3, 7} {0} (by unfold validPairSlots m0Val; decide)
        (by change (X \ Y).card ≤ 1; omega) (by change (Y \ X).card ≤ 3; omega)
        (by change (X ∩ Y).card ≤ 1; omega) (fun h => (hn h).elim)
    · exact place {3, 6} {1, 7} {0} (by unfold validPairSlots m0Val; decide)
        (by change (X \ Y).card ≤ 2; omega) (by change (Y \ X).card ≤ 2; omega)
        (by change (X ∩ Y).card ≤ 1; omega) (fun h => (hn h).elim)
  · intro U hU hdeg
    obtain ⟨V, hVU, hV⟩ := Finset.exists_subset_card_eq (show 10 ≤ U.card by omega)
    obtain ⟨f, _, hf⟩ := pair_matching C 5 V hV
      (fun x hx y hy z hz => hdeg x (hVU hx) y (hVU hy) z (hVU hz))
    have hinj : ∀ i j, matchLabels0 i = matchLabels0 j → i = j := by decide
    have hbit : ∀ i j, i < j → (matchLabels0 i).1 = (matchLabels0 j).1 →
        hole m0Val i j = true := by unfold hole m0Val; decide
    refine ⟨(⟨matchLabels0, fun {_ _} h => hinj _ _ h⟩ : Fin 10 ↪ Fin 5 × Bool).trans f, ?_⟩
    intro i j hij hfalse hadj
    have h := hbit i j hij (hf _ _ hadj)
    simp only [hole, min_eq_left hij.le, max_eq_right hij.le, hfalse] at h
    cases h

end AlphaEight
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1182.erdos_1182.variants.small_values.R2.H2.R2.H2.R1.H2.lean

-- Credit: adapts the kernel-checked OpenTarget maximal triangle-free extension and search engine
-- from R1.H2.R1.H1.R1.H4.R1.H2.R2.H1.R1.H2 in lefttosolve2/open-math-agents (Apache-2.0;
-- Upstream NOTICE: Copyright 2026 Guillaume Baud and the Left to Solve contributors)
-- to order-10 templates on 19 vertices with independently generated order-10 certificates.


open SimpleGraph
open scoped Classical

namespace OpenTarget

noncomputable def tb (m n : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m n) 1) 1

noncomputable def force {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (f 0) (fun m _ => f (Nat.succ m)) n

noncomputable def nth (l : List ℕ) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun x _ ih i => Nat.rec x (fun j _ => ih j) i) l

def E64 : ℕ := 18446744073709551616

noncomputable def nfN {α : Type} (l : List ℕ) : (List ℕ → α) → α :=
  List.rec (fun k => k []) (fun x _ ih k => force x fun y => ih fun t => k (y :: t)) l

noncomputable def allN (l : List ℕ) (p : ℕ → Bool) : Bool :=
  List.rec true (fun x _ ih => Bool.rec false ih (p x)) l

noncomputable def allB (p : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec true (fun i ih => Bool.rec false ih (p i)) n

noncomputable def cnt (p : ℕ → Bool) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i ih => Bool.rec ih (Nat.succ ih) (p i)) n

noncomputable def prod (t k y m : ℕ) : ℕ :=
  force (Nat.mod t E64) fun t =>
  Nat.rec (Nat.lor E64 t) (fun i ih => force ih fun P => Bool.rec
    (Nat.lor P (Nat.shiftLeft (Nat.xor P t) (Nat.pow 2 i)))
    (Bool.rec P (Nat.lor (Nat.shiftLeft (Nat.xor P t) (Nat.pow 2 i)) t) (tb y i)) (tb k i)) m

noncomputable def digits (B r : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ ih e => Nat.mod e B :: force (Nat.div e B) ih) r

noncomputable def patOf (R i n : ℕ) : ℕ :=
  Nat.rec 0 (fun j ih => Bool.rec (Bool.rec (Nat.lor ih (Nat.pow 2 (Nat.mul 20 j))) ih (Nat.beq j i)) ih
    (tb R j)) n

noncomputable def pats (R : List ℕ) (n : ℕ) : List ℕ :=
  List.rec (fun _ => []) (fun r _ ih i => patOf r i n :: ih (Nat.succ i)) R 0

noncomputable def spread (P : List ℕ) : List ℕ → ℕ :=
  List.rec (fun _ => 0) (fun x _ ih ps => List.rec 0 (fun p ps' _ =>
    Nat.lor (Nat.shiftLeft x p) (ih ps')) ps) P

noncomputable def blk (A j : ℕ) : ℕ := Nat.land (Nat.shiftRight A (Nat.mul 20 j)) 1048575

noncomputable def distinct (l : List ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun p _ ih u =>
    Bool.rec (force (Nat.lor u (Nat.pow 2 p)) ih) false (tb u p)) l

noncomputable def lg (j : ℕ) (x : ℕ) : ℕ → ℕ :=
  Nat.rec (fun a => a) (fun j ih a => force (Nat.add a (Nat.pow 2 j)) fun p =>
    Bool.rec (ih a) (ih p) (Nat.ble (Nat.pow 2 p) x)) j

noncomputable def pairs (p : ℕ) (fuel : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => [1048575]) (fun _ ih W => Bool.rec
    (force (lg 5 W 0) fun b => Nat.lor (Nat.pow 2 p) (Nat.pow 2 b) :: ih (Nat.xor W (Nat.pow 2 b)))
    [] (Nat.beq W 0)) fuel

noncomputable def viol (g : List ℕ) (m A : ℕ) (ps : List ℕ) : ℕ → List ℕ :=
  List.rec (fun _ => []) (fun p _ ih j => Bool.rec (force (Nat.succ j) ih)
    (pairs p 20 (Nat.land (Nat.land (blk A j) (nth g p)) (Nat.sub (Nat.pow 2 p) 1)) ++
      force (Nat.succ j) ih) (Nat.ble (Nat.succ p) m)) ps

noncomputable def ysum (B s : ℕ) (vs : List ℕ) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun w _ ih a => force (Nat.div a B) fun a' =>
    Bool.rec (ih a') (Nat.lor w (ih a')) (Nat.beq (Nat.mod a B) s)) vs

noncomputable def dgOK (q : ℕ) (vs : List ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun _ _ ih a =>
    Bool.rec false (force (Nat.div a q) ih) (Nat.ble (Nat.succ (Nat.mod a q)) q)) vs

noncomputable def xs (A p : ℕ) (ps : List ℕ) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun x _ ih j => Bool.rec (force (Nat.succ j) ih) (blk A j) (Nat.beq x p)) ps

abbrev Slot := ℕ × ℕ × ℕ

noncomputable def slots {α : Type} (b m A a : ℕ) (ps vs : List ℕ) (bad : α) (q : ℕ) :
    List Slot → (List Slot → α) → α :=
  Nat.rec (fun acc K => K acc) (fun s ih acc K =>
    force (xs A (Nat.add (Nat.succ m) s) ps 0) fun Q =>
    force (Nat.land Q (Nat.sub (Nat.pow 2 m) 1)) fun X =>
    force (ysum b s vs a) fun Y =>
    Bool.rec (Bool.rec bad
      (force (Nat.lor X Y) fun k => force (prod (Nat.add k (Nat.mul 1048576 Y)) k Y m) fun B => ih ((k, Y, B) :: acc) K)
      (Nat.beq (Nat.land X Y) 0)) bad (tb Q m)) q

noncomputable def entry {α : Type} (P : List ℕ) (r : ℕ) (vf : Bool) (g : List ℕ) (m q e : ℕ)
    (bad : α) (K : List Slot → α) : α :=
  Bool.rec bad (nfN (digits (Nat.add (Nat.succ m) q) r e) fun ps =>
  Bool.rec bad (Bool.rec bad (force (spread P ps) fun A =>
    nfN (viol g m A ps 0) fun vs => force (Nat.div e (Nat.pow (Nat.add (Nat.succ m) q) r)) fun a =>
    Bool.rec bad (slots q m A a ps vs bad q [] K) (dgOK q vs a))
    (distinct ps 0))
    (allN ps fun p => Bool.rec false (Bool.rec vf true (Bool.rec true false (Nat.beq p m)))
      (Nat.ble (Nat.succ p) (Nat.add (Nat.succ m) q)))) (Nat.ble (Nat.add (Nat.succ m) q) 20)

abbrev EN := ℕ × ℕ

noncomputable def facts {α : Type} (P : List ℕ) (r : ℕ) (vf : Bool) (g : List ℕ) (m : ℕ) (es : List EN) :
    ℕ → List (List Slot) → (ℕ → List (List Slot) → α) → α :=
  List.rec (fun k ts K => K k ts) (fun x _ ih k ts K =>
    entry P r vf g m x.1 x.2 (ih k ts K) fun t => List.rec (ih k ts K) (fun s t' _ =>
      List.rec (force (Nat.xor (Nat.lor k s.2.2) (Nat.mod x.2 E64)) fun k' => ih k' ts K)
        (fun _ _ _ => ih k (t :: ts) K) t') t) es

abbrev Tw := ℕ × ℕ × ℕ × ℕ × ℕ

noncomputable def twOf {α : Type} (g : List ℕ) (m b : ℕ) (a : ℕ) : List Tw → (List Tw → α) → α :=
  Nat.rec (fun acc K => K acc) (fun a ih acc K => Bool.rec (ih acc K)
    (force (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) fun ab =>
     force (prod 0 ab (Nat.pow 2 a) m) fun P => force (prod 0 ab (Nat.pow 2 b) m) fun Q =>
     force (Nat.sub (Nat.pow 2 b) (Nat.pow 2 a)) fun d => force a fun a' => force b fun b' =>
      ih ((a', b', P, Q, d) :: acc) K)
    (Nat.beq (nth g a) (nth g b))) a

noncomputable def twins {α : Type} (g : List ℕ) (m n : ℕ) : List Tw → (List Tw → α) → α :=
  Nat.rec (fun acc K => K acc) (fun b ih acc K => twOf g m b b acc fun acc' => ih acc' K) n

noncomputable def swp (t : Tw) (K : ℕ) : ℕ :=
  Nat.lor K (Nat.lor (Nat.shiftLeft (Nat.land K t.2.2.1) t.2.2.2.2)
    (Nat.shiftRight (Nat.land K t.2.2.2.1) t.2.2.2.2))

noncomputable def clos (tw : List Tw) : ℕ → ℕ :=
  List.rec (fun K => K) (fun t _ ih K => force (swp t K) ih) tw

noncomputable def twF {α : Type} (S : ℕ) (tw : List Tw) : List Tw → (List Tw → α) → α :=
  List.rec (fun acc K => K acc) (fun t _ ih acc K => Bool.rec (ih acc K) (ih (t :: acc) K)
    (Nat.beq (Nat.land (Nat.shiftRight S t.1) 1) (Nat.land (Nat.shiftRight S t.2.1) 1))) tw

noncomputable def minus (c K : ℕ) : ℕ := Nat.xor c (Nat.land c K)

abbrev WS := ℕ × ℕ

def zof (S : ℕ) : ℕ := Nat.lor S (Nat.shiftLeft (Nat.xor S 1048575) 20)

noncomputable def toW {α : Type} (t : List Slot) : (List WS → α) → α :=
  List.rec (fun K => K []) (fun s _ ih K =>
    force (Nat.mod (Nat.lor (Nat.xor s.1 (Nat.land s.1 s.2.1)) (Nat.shiftLeft s.2.1 20))
      E64) fun w =>
    force s.2.2 fun B => ih fun l => K ((w, B) :: l)) t

noncomputable def toWs {α : Type} (ts : List (List Slot)) :
    List (List WS) → (List (List WS) → α) → α :=
  List.rec (fun acc K => K acc) (fun t _ ih acc K => toW t fun l => ih (l :: acc) K) ts

noncomputable def rapp {α : Type} (pre : List WS) : List WS → (List WS → α) → α :=
  List.rec (fun r K => K r) (fun s _ ih r K => ih (s :: r) K) pre

abbrev Stp (α : Type) := ℕ → List (List WS) → (ℕ → List (List WS) → α) → α

noncomputable def hitW {α : Type} (s : WS) (r : List WS) (ih : List WS → Stp α) (pre : List WS) : Stp α :=
  fun k acc K => rapp pre r fun l => List.rec (ih (s :: pre) k acc K) (fun x l' _ =>
    List.rec (force (Nat.xor (Nat.lor k x.2) x.1) fun k' => ih (s :: pre) k' acc K)
      (fun _ _ _ => ih (s :: pre) k (l :: acc) K) l') l

noncomputable def resW {α : Type} (Z : ℕ) (t : List WS) : List WS → Stp α :=
  List.rec (fun _ k acc K => K k acc) (fun s r ih =>
    Nat.rec (hitW s r ih) (fun _ _ pre => ih (s :: pre)) (Nat.land Z s.1)) t

noncomputable def stepW {α : Type} (Z : ℕ) (ts : List (List WS)) : Stp α :=
  List.rec (fun k acc K => K k acc) (fun t _ ih k acc K =>
    resW Z t [] k acc fun k acc => ih k acc K) ts

def ones8 : ℕ := 0x000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001

noncomputable def bundle {α : Type} (ts : List (List WS)) : ℕ → ℕ → List (List WS) →
    List (ℕ × List (List WS)) → (List (ℕ × List (List WS)) → α) → α :=
  List.rec (fun W _ cur acc K => K ((W, cur) :: acc)) (fun t _ ih W n cur acc K =>
    (List.rec (fun W' n' => Bool.rec (ih W' n' (t :: cur) acc K)
        ((List.rec (fun V v => ih V v [t] ((W, cur) :: acc) K) (fun s _ ih2 V v =>
          force (Nat.land (Nat.add (Nat.shiftLeft V 48) s.1) (Nat.sub (Nat.pow 2 384) 1)) fun V' =>
          force (Nat.succ v) (ih2 V')) t : ℕ → ℕ → α) (Nat.mul ones8 1048577) 0) (Nat.ble 9 n'))
      (fun s _ ih2 W' n' =>
        force (Nat.land (Nat.add (Nat.shiftLeft W' 48) s.1) (Nat.sub (Nat.pow 2 384) 1)) fun V' =>
        force (Nat.succ n') (ih2 V')) t : ℕ → ℕ → α) W n) ts

noncomputable def stepB' {α : Type} (Z Zr H : ℕ) (bs : List (ℕ × List (List WS))) : Stp α :=
  List.rec (fun k acc K => K k acc) (fun b _ ih =>
    Nat.rec ih (fun _ _ k acc K => stepW Z b.2 k acc fun k acc => ih k acc K)
      (Nat.land (Nat.sub H (Nat.land Zr b.1)) H)) bs

noncomputable def stepB {α : Type} (Z : ℕ) (bs : List (ℕ × List (List WS))) : Stp α :=
  force (Nat.mul Z ones8) fun Zr => force (Nat.shiftLeft ones8 47) fun H => stepB' Z Zr H bs

inductive Memo where
  | nil : Memo
  | leaf (a b k : ℕ) (r : List (List WS)) : Memo
  | node (l r : Memo) : Memo

noncomputable def look {α : Type} (a b : ℕ) (T : Memo) : ℕ → (ℕ → List (List WS) → α) → α → α :=
  Memo.rec (fun _ _ no => no) (fun a' b' k r _ K no => Bool.rec no (Bool.rec no (K k r) (Nat.beq b' b))
      (Nat.beq a' a))
    (fun _ _ ihl ihr x K no => force (Nat.div x 2) fun x' =>
      Bool.rec (ihl x' K no) (ihr x' K no) (tb x 0)) T

noncomputable def ins {α : Type} (a b k : ℕ) (r : List (List WS)) (d : ℕ) : ℕ → Memo → (Memo → α) → α :=
  Nat.rec (fun _ _ K => K (.leaf a b k r)) (fun _ ih x T K => force (Nat.div x 2) fun x' =>
    Memo.rec (Bool.rec (ih x' .nil fun a => K (.node a .nil)) (ih x' .nil fun a => K (.node .nil a)) (tb x 0))
      (fun _ _ _ _ => K T)
      (fun l r _ _ => Bool.rec (ih x' l fun a => K (.node a r)) (ih x' r fun a => K (.node l a)) (tb x 0)) T) d

noncomputable def fetch {α : Type} (n a b x : ℕ) (st : Stp α) (T : Memo)
    (K : ℕ → List (List WS) → Memo → α) : α :=
  look a b T x (fun k r => K k r T) (st 0 [] fun k r => ins a b k r n x T fun T' => K k r T')

noncomputable def sub {α : Type} (L : List ℕ) : List (List WS) → ℕ → (ℕ → α) → α :=
  List.rec (fun _ k K => K k) (fun o _ ih r k K => List.rec (K k) (fun _ _ _ =>
    ih r k fun k => force (zof o) fun Z => stepW Z r k [] fun k' r' => ih r' k' K) r) L

noncomputable def olds {α : Type} (S : ℕ) (r : List (List WS)) (C : List ℕ) :
    ℕ → Memo → (ℕ → Memo → α) → α :=
  List.rec (fun k T K => K k T) (fun o L ih k T K => force (zof o) fun Z =>
    fetch 28 o S (Nat.add S (Nat.mul 16384 o)) (stepW Z r) T fun k2 r2 T' =>
      force (Nat.xor (Nat.lor k k2) (Nat.mod (Nat.add S (Nat.mul 16384 o)) E64)) fun k' => sub L r2 k' fun k'' => ih k'' T' K) C

noncomputable def around {α : Type} (x : ℕ) (C : List ℕ) : ℕ → ℕ → (ℕ → ℕ → α) → α :=
  List.rec (fun a b K => K a b) (fun S _ ih a b K => Bool.rec (ih a b K)
    (force (Nat.lor a S) fun a' => force (Nat.succ b) fun b' => ih a' b' K) (tb S x)) C

noncomputable def aU (x : ℕ) (C : List ℕ) : ℕ → ℕ :=
  List.rec (fun a => a) (fun S _ ih a => Bool.rec (ih a) (ih (Nat.lor a S)) (tb S x)) C

noncomputable def cP (x : ℕ) (C : List ℕ) : ℕ :=
  List.rec 0 (fun S _ n => Bool.rec n (Nat.succ n) (tb S x)) C

noncomputable def dB (g : List ℕ) (m x : ℕ) (C : List ℕ) : ℕ :=
  Nat.add (cnt (tb (minus (nth g x) (aU x C 0))) m) (cP x C)

noncomputable def degB {α : Type} (g : List ℕ) (m x : ℕ) (C : List ℕ) (K : ℕ → α) : α :=
  around x C 0 0 fun a b => force (minus (nth g x) a) fun r => force (Nat.add (cnt (tb r) m) b) K

abbrev Cont := ℕ → Memo → Memo → Bool

noncomputable def orb (tw : List Tw) (S : ℕ) : ℕ :=
  clos tw (Nat.lor (Nat.pow 2 (Nat.add S 64)) (Nat.mod S E64))

noncomputable def top (td : ℕ) : ℕ := Nat.sub (lg 18 td 0) 64

noncomputable def loop (tw : List Tw) (rc : ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool) (K : Cont)
    (fuel : ℕ) : ℕ → ℕ → ℕ → Memo → Memo → Bool :=
  Nat.rec (fun _ _ _ _ _ => false) (fun _ ih td c D T T2 => Bool.rec
    (force (top td) fun S => rc S c D T T2 fun D' T' T2' =>
      Bool.rec false (force (orb tw S) fun O => force (minus td O) fun td' =>
        force (minus c O) fun c' => ih td' c' D' T' T2') (Nat.beq (clos tw c) c))
    (K D T T2) (Nat.ble td 18446744073709551615)) fuel

noncomputable def skip {α : Type} (tw : List Tw) (l : List ℕ) : ℕ → ℕ → (ℕ → ℕ → α) → α :=
  List.rec (fun td c K => K td c) (fun S _ ih td c K => force (orb tw S) fun O =>
    force (minus td O) fun td' => force (minus c O) fun c' => ih td' c' K) l

noncomputable def pick (tw : List Tw) (rc : ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool) (l : List ℕ)
    (K : ℕ → ℕ → Cont) : ℕ → ℕ → Cont :=
  List.rec K (fun S _ ih td c D T T2 => rc S c D T T2 fun D' T' T2' => force (orb tw S) fun O =>
    force (minus td O) fun td' => force (minus c O) fun c' => ih td' c' D' T' T2') l

abbrev Nd := List ℕ → List Tw → ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool

noncomputable def child (m : ℕ) (fs : List (ℕ × List (List WS))) (nd : Nd) (C : List ℕ) (tw : List Tw) :
    ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool :=
  fun S c D T T2 K => force (zof S) fun Z => fetch m S 0 S (stepB Z fs) T fun k0 r T' =>
    olds S r C k0 T2 fun kl' T2' => twF S tw [] fun tw' => nd (S :: C) tw' kl' c D T' T2' K

noncomputable def node (g : List ℕ) (m d : ℕ) (vs : List ℕ) (fs : List (ℕ × List (List WS))) (k : ℕ) : Nd :=
  Nat.rec (fun _ _ _ _ _ _ _ _ => false) (fun k ih C tw kl c D T T2 K =>
    Bool.rec (force (Nat.mod D (Nat.succ m)) fun x => force (Nat.div D (Nat.succ m)) fun D' =>
    degB g m x C fun b =>
    Bool.rec (K D' T T2)
      (Bool.rec false
        (force (clos tw kl) fun kl' => force (Nat.xor (minus c kl') (Nat.mod D' E64)) fun c' =>
         force (Bool.rec c' (Nat.land c' (nth vs x)) (Nat.ble (Nat.succ x) m)) fun td =>
          loop tw (child m fs ih C tw) K 5000 td c' D' T T2)
        (Bool.rec true (Nat.ble (Nat.succ b) d) (Nat.ble (Nat.succ x) m)))
      (Bool.rec true (Nat.ble d (Nat.add b (Nat.succ k))) (Nat.ble (Nat.succ x) m)))
      false (Nat.beq D 1)) k

noncomputable def sizes (i : ℕ) : List ℕ :=
  Nat.rec [1, 0, 0, 0, 0, 0, 0, 0] (fun i ih => force (Nat.pow 2 i) fun p =>
    nfN (List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x) ih 0)
      fun l => l) i

noncomputable def closed (g : List ℕ) (m : ℕ) (y : ℕ) : ℕ → ℕ :=
  Nat.rec (fun c => c) (fun y ih c =>
    force (minus c (prod (Nat.pow 7 y) (Nat.lor (nth g y) (Nat.pow 2 y)) 0 m)) ih) y

noncomputable def rowsOf (G m : ℕ) : List ℕ :=
  Nat.rec (fun _ => []) (fun _ ih G =>
    Nat.land G (Nat.sub (Nat.pow 2 m) 1) :: force (Nat.shiftRight G m) ih) m G

def TR0 : List ℕ := [54, 13, 139, 54, 9, 73, 32, 4, 512, 256]
def TR1 : List ℕ := [54, 141, 75, 54, 9, 73, 36, 2, 0, 0]

noncomputable def szUnion (sz : List ℕ) (lo hi : ℕ) : ℕ :=
  Nat.rec 0 (fun i ih => Bool.rec ih (Nat.lor ih (sz.getD i 0)) (Nat.ble lo i)) hi

noncomputable def symB (g : List ℕ) (m : ℕ) : Bool :=
  allB (fun i => force (nth g i) fun r => allB (fun j => Bool.rec (Bool.rec true false (tb r j)) (tb r j)
    (tb (nth g j) i)) i) m

noncomputable def vsets (m : ℕ) : List ℕ :=
  (Nat.rec (fun acc => acc) (fun x ih acc =>
    ih (prod 18446744073709551615 (Nat.pow 2 x) (Nat.pow 2 x) m :: acc)) m : List ℕ → List ℕ) []

abbrev Fs := List (ℕ × List (List WS))

def R8 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0]

abbrev GS := List EN × List EN

noncomputable def root {α : Type} (TR : List ℕ) (m d G : ℕ) (gs : GS) (x : ℕ) (bad : α)
    (K : List ℕ → List ℕ → List Tw → Fs → ℕ → ℕ → α) : α :=
  nfN (pats TR 10) fun P => nfN (vsets m) fun vs => nfN (sizes m) fun sz =>
  force (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion sz (d - 1) 7) 64)) fun sz =>
  nfN (rowsOf G m) fun g => Bool.rec bad (Bool.rec bad (twins g m m [] fun tw =>
    facts P 10 true g m gs.1 0 [] fun kl ts =>
    nfN (pats R8 8) fun P8 => facts P8 8 true g m gs.2 kl ts fun kl ts => toWs ts [] fun ws =>
    bundle ws (Nat.mul ones8 1048577) 0 [] [] fun fs =>
    force (closed g m m sz) fun c => force (clos tw kl) fun kl' => force (minus c kl') fun c' =>
    force (Bool.rec c' (Nat.land c' (nth vs x)) (Nat.ble (Nat.succ x) m)) fun td => K g vs tw fs td c')
    (Bool.rec true (Nat.ble (Nat.succ (dB g m x [])) d) (Nat.ble (Nat.succ x) m))) (symB g m)

noncomputable def seg (TR : List ℕ) (m d G : ℕ) (gs : GS) (x : ℕ) (ex ks : List ℕ) (z : Bool)
    (D : ℕ) : Bool :=
  root TR m d G gs x false fun g vs tw fs td c => skip tw ex td c fun td c =>
    pick tw (child m fs (node g m d vs fs (d - 1)) [] tw) ks (fun td c D T T2 =>
      Bool.rec (loop tw (child m fs (node g m d vs fs (d - 1)) [] tw) (fun _ _ _ => true) 5000 td c D T T2)
        true z) td c D .nil .nil

noncomputable def cut {α : Type} (t k : ℕ) (K : ℕ → ℕ → α) : α :=
  force (Nat.mod t k) fun a => force (Nat.div t k) fun b => K a b

noncomputable def pop (x : ℕ) : ℕ :=
  Nat.mod (Nat.land (Nat.mul x 0x10000200004000080001) 0x42108421084210842108421) 31

noncomputable def pickB (c d : ℕ) : ℕ :=
  force (Nat.rec c (fun _ y => force y fun x => Nat.land x (Nat.sub x 1)) d) fun x =>
    Nat.xor x (Nat.land x (Nat.sub x 1))

noncomputable def posB (b : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight 0x129a0054b8003314078000044e468160002030000200400 (Nat.mul 5 (Nat.mod b 37))) 31

abbrev Tab := ℕ × ℕ × ℕ × ℕ × ℕ

noncomputable def cand (A u mk r full : ℕ) : ℕ :=
  Bool.rec (minus (Nat.xor full u) (Nat.shiftRight A (Nat.mul 20 r)))
    (Nat.land (Nat.xor full u) (Nat.shiftRight A (Nat.mul 20 r))) (tb mk r)

noncomputable def addR (G m full p A : ℕ) (P : List ℕ) (r : ℕ) : ℕ :=
  Nat.lor A (Nat.mul (Nat.land (Nat.shiftRight G (Nat.mul m p)) full) (nth P r))

noncomputable def roles {α : Type} (G m B full mk sk : ℕ) (P : List ℕ) (K : ℕ → ℕ → α) :
    ℕ → ℕ → ℕ → ℕ → ℕ → α :=
  Nat.rec (fun _ _ _ e t => K e t) (fun _ ih O A u e t => cut O 16 fun r O => Bool.rec
    (force (cand A u mk r full) fun c => cut t (pop c) fun d t => force (pickB c d) fun b => force (posB b) fun p =>
      force (addR G m full p A P r) fun A => force (Nat.lor u b) fun u =>
      force (Nat.add e (Nat.mul p (Nat.pow B r))) fun e => ih O A u e t)
    (ih O A u e t) (tb sk r)) 10

noncomputable def fixd {α : Type} (B n : ℕ) (K : ℕ → ℕ → α) : ℕ → ℕ → ℕ → ℕ → α :=
  Nat.rec (fun _ _ sk e => K sk e) (fun _ ih T p sk e => cut T 16 fun r T => force (Nat.succ p) fun p' =>
    Bool.rec (force (Nat.lor sk (Nat.pow 2 r)) fun sk => force (Nat.add e (Nat.mul p (Nat.pow B r))) fun e =>
      ih T p' sk e) (ih T p' sk e) (Nat.beq r 15)) n

noncomputable def readE {α : Type} (Tb : Tab) (P P' : List ℕ) (G m full ty mk dg t : ℕ)
    (K : ℕ → EN → ℕ → α) : α :=
  force (Nat.land (Nat.shiftRight Tb.2.1 (Nat.mul 36 ty)) 68719476735) fun T => cut T 4 fun kd T =>
  cut T 64 fun row T => cut T 16 fun q T => force (Nat.add (Nat.succ m) q) fun B =>
  fixd B (Nat.succ q) (fun sk e => roles G m B full mk sk (Bool.rec P P' (tb kd 0)) (fun e t =>
      force (Nat.add e (Nat.mul dg (Nat.pow B (Nat.land (Nat.shiftRight 0x798a (Nat.mul 4 kd)) 15)))) fun e =>
      K kd (q, e) t) (Nat.shiftRight Tb.1 (Nat.mul 40 row)) 0 0 e t)
    T m (Nat.land (Nat.shiftRight 0x380200300000 (Nat.mul 12 kd)) 4095) 0

noncomputable def readZ {α : Type} (k : ℕ) (K : ℕ → ℕ → α) : ℕ → ℕ → α :=
  Nat.rec K (fun _ ih z N => cut N k fun d N => force (Nat.add z d) fun z =>
    Bool.rec (K z N) (ih z N) (Nat.beq (Nat.succ d) k)) 500

noncomputable def readS {α : Type} (Tb : Tab) (raw : Bool) (z N : ℕ) (K : ℕ → ℕ → ℕ → ℕ → α) : α :=
  Bool.rec
    (cut (Nat.land (Nat.shiftRight Tb.2.2.2.2 (Nat.mul 24 z)) 16777215) 512 fun ty x => cut x 512 fun i dg =>
      force (Nat.land (Nat.shiftRight Tb.2.2.1 (Nat.mul 12 i)) 4095) fun mk => K ty mk dg N)
    (cut z Tb.2.2.2.1 fun i ty => force (Nat.land (Nat.shiftRight Tb.2.2.1 (Nat.mul 12 i)) 4095) fun mk =>
      force (Nat.land (Nat.shiftRight Tb.2.1 (Nat.add (Nat.mul 36 ty) 8)) 15) fun q =>
      Bool.rec (cut N 64 fun d N =>
        Bool.rec (K ty mk d N) (cut N 16777216 fun d N => K ty mk d N) (Nat.beq d 63)) (K ty mk 0 N) (Nat.ble q 1)) raw

noncomputable def readL {α : Type} (Tb : Tab) (P P' : List ℕ) (G m full : ℕ) (raw : Bool) (k n : ℕ)
    (K : ℕ → List EN → List EN → α) : ℕ → ℕ → List EN → List EN → α :=
  Nat.rec (fun _ N a b => K N a b) (fun _ ih z N a b => readZ k (fun z N => readS Tb raw z N fun ty mk dg N =>
    readE Tb P P' G m full ty mk dg N fun kd x N =>
    Bool.rec (ih z N (x :: a) b) (ih z N a (x :: b)) (tb kd 0)) z N) n

noncomputable def readG (P P' : List ℕ) (Tb : Tab) (G m N : ℕ) : GS × ℕ :=
  force (Nat.sub (Nat.pow 2 m) 1) fun full =>
  cut N 16 fun k N => cut N 4096 fun n N => readL Tb P P' G m full false (Nat.pow 2 k) n
    (fun N a b => cut N 16 fun k N => cut N 4096 fun n N => readL Tb P P' G m full true (Nat.pow 2 k) n
      (fun N a b => ((a, b), N)) 0 N a b) 0 N [] []

noncomputable def iso (X P : List ℕ) (n D : ℕ) : ℕ × ℕ :=
  force (Nat.sub (Nat.pow 2 n) 1) fun full => force (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 20 n)) 1) 1048575) fun I =>
  (List.rec (fun _ _ _ e _ t => (e, t)) (fun p _ ih j A u e w t =>
    force (minus (Nat.xor full u) (Nat.shiftRight A j)) fun c => force (pop c) fun k => cut t k fun d t =>
    force (pickB c d) fun b => force (posB b) fun y => force (nth X y) fun r =>
    force (Nat.lor A (Nat.lor (Nat.mul r p) (Nat.mul (Nat.xor full r) (Nat.xor I p)))) fun A =>
    force (Nat.add j 20) fun j => force (Nat.lor u b) fun u => force (Nat.add e (Nat.mul y w)) fun e =>
    force (Nat.mul w n) fun w => ih j A u e w t) P :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) 0 0 0 0 1 D

lemma tb_eq (m n : ℕ) : tb m n = m.testBit n := by
  have h : Nat.land (Nat.shiftRight m n) 1 = m / 2 ^ n % 2 := by
    rw [show Nat.land (Nat.shiftRight m n) 1 = (m >>> n) &&& 1 from rfl, Nat.and_one_is_mod,
      Nat.shiftRight_eq_div_pow]
  rw [Nat.testBit_eq_decide_div_mod_eq, tb, h, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

@[simp] lemma force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by
  cases n <;> rfl

@[simp] lemma nfN_eq {α : Type} (l : List ℕ) (k : List ℕ → α) : nfN l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x r ih =>
    change force x (fun y => nfN r fun t => k (y :: t)) = _
    rw [force_eq, ih]

lemma brec_true {a b : Bool} : (Bool.rec false a b : Bool) = true ↔ b = true ∧ a = true := by
  cases b <;> simp

lemma brec_eq {α : Type} {x y : α} {b : Bool} : (Bool.rec x y b : α) = if b = true then y else x := by
  cases b <;> rfl

lemma nth_eq (l : List ℕ) (i : ℕ) : nth l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons x r ih => cases i with
    | zero => rfl
    | succ i => exact (ih i).trans (by simp)

lemma allN_iff {l : List ℕ} {p : ℕ → Bool} : allN l p = true ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp [allN]
  | cons x r ih =>
    rw [show allN (x :: r) p = Bool.rec false (allN r p) (p x) from rfl, brec_true, ih]; simp

lemma testBit_land (a b i : ℕ) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) :=
  Nat.testBit_and a b i

lemma testBit_lor (a b i : ℕ) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i

lemma testBit_xor' (a b i : ℕ) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) :=
  Nat.testBit_xor a b i

lemma testBit_shl (a b i : ℕ) : (Nat.shiftLeft a b).testBit i = (decide (b ≤ i) && a.testBit (i - b)) :=
  Nat.testBit_shiftLeft a

lemma testBit_shr (a b i : ℕ) : (Nat.shiftRight a b).testBit i = a.testBit (b + i) :=
  Nat.testBit_shiftRight a

lemma testBit_pow2 (a i : ℕ) : (Nat.pow 2 a).testBit i = decide (a = i) :=
  Nat.testBit_two_pow

lemma testBit_minus (c K i : ℕ) : (minus c K).testBit i = (c.testBit i && !K.testBit i) := by
  rw [minus, testBit_xor', testBit_land]
  cases c.testBit i <;> cases K.testBit i <;> rfl

def Bad (m k y S : ℕ) : Prop := ∀ i < m, k.testBit i = true → S.testBit i = y.testBit i

noncomputable def prd (k y m : ℕ) : ℕ :=
  Nat.rec 1 (fun i P => if k.testBit i = true then
    (if y.testBit i = true then Nat.shiftLeft P (Nat.pow 2 i) else P)
    else Nat.lor P (Nat.shiftLeft P (Nat.pow 2 i))) m

lemma testBit_prd (k y m : ℕ) : ∀ S, (prd k y m).testBit S = true ↔ S < 2 ^ m ∧ Bad m k y S := by
  induction m with
  | zero =>
    intro S
    rw [show prd k y 0 = 2 ^ 0 from rfl, Nat.testBit_two_pow]
    simp only [pow_zero, Nat.lt_one_iff, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.symm, fun i hi => absurd hi (by omega)⟩, fun h => h.1.symm⟩
  | succ i ih =>
    intro S
    have e : prd k y (i + 1) = if k.testBit i = true then
        (if y.testBit i = true then Nat.shiftLeft (prd k y i) (Nat.pow 2 i) else prd k y i)
        else Nat.lor (prd k y i) (Nat.shiftLeft (prd k y i) (Nat.pow 2 i)) := rfl
    have hs : ∀ S, (Nat.shiftLeft (prd k y i) (Nat.pow 2 i)).testBit S = true ↔
        2 ^ i ≤ S ∧ S < 2 ^ (i + 1) ∧ Bad i k y S := by
      intro S
      rw [testBit_shl, Bool.and_eq_true, decide_eq_true_eq, ih]
      change 2 ^ i ≤ S ∧ (S - 2 ^ i < 2 ^ i ∧ _) ↔ _
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, by rw [pow_succ]; omega, fun j hj hk => ?_⟩
        rw [← h3 j hj hk]
        obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le h1
        rw [Nat.testBit_two_pow_add_gt hj, show 2 ^ i + T - Nat.pow 2 i = T by change 2 ^ i + T - 2 ^ i = T; omega]
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, by rw [pow_succ] at h2; omega, fun j hj hk => ?_⟩
        rw [← h3 j hj hk]
        obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le h1
        rw [Nat.testBit_two_pow_add_gt hj, show 2 ^ i + T - Nat.pow 2 i = T by change 2 ^ i + T - 2 ^ i = T; omega]
    have hbig : ∀ S, 2 ^ i ≤ S → S < 2 ^ (i + 1) → S.testBit i = true := by
      intro S h1 h2
      obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by rw [pow_succ] at h2; omega)]; rfl
    have hsm : ∀ S, S < 2 ^ i → S.testBit i = false := fun S h => Nat.testBit_lt_two_pow h
    have hB : Bad (i + 1) k y S ↔ Bad i k y S ∧ (k.testBit i = true → S.testBit i = y.testBit i) := by
      constructor
      · exact fun h => ⟨fun j hj => h j (by omega), h i (by omega)⟩
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        exacts [h1 j h, h2]
    have hlt : S < 2 ^ i → S < 2 ^ (i + 1) := fun h => h.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
    rw [e, hB]
    split_ifs with h1 h2
    · rw [hs]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨b, c, fun _ => by rw [hbig S a b, h2]⟩
      · rintro ⟨a, b, c⟩
        refine ⟨?_, a, b⟩
        by_contra hc
        have := c h1
        rw [hsm S (by omega), h2] at this
        exact absurd this (by simp)
    · rw [ih]
      constructor
      · rintro ⟨a, b⟩; exact ⟨hlt a, b, fun _ => by rw [hsm S a]; simpa using h2⟩
      · rintro ⟨a, b, c⟩
        refine ⟨?_, b⟩
        by_contra hc
        have := c h1
        rw [hbig S (by omega) a] at this
        exact h2 this.symm
    · rw [testBit_lor, Bool.or_eq_true, ih, hs]
      constructor
      · rintro (⟨a, b⟩ | ⟨a, b, c⟩)
        exacts [⟨hlt a, b, fun h => absurd h h1⟩, ⟨b, c, fun h => absurd h h1⟩]
      · rintro ⟨a, b, -⟩
        by_cases hc : S < 2 ^ i
        exacts [Or.inl ⟨hc, b⟩, Or.inr ⟨by omega, a, b⟩]

lemma testBit_low (t i : ℕ) : (Nat.mod t E64).testBit (i + 64) = false := by
  rw [show Nat.mod t E64 = t % 2 ^ 64 from rfl, Nat.testBit_mod_two_pow]
  simp

lemma prod_eq (t k y m : ℕ) : prod t k y m = Nat.lor (Nat.shiftLeft (prd k y m) 64) (Nat.mod t E64) := by
  rw [prod, force_eq]
  have ht : ∀ i, 64 ≤ i → (Nat.mod t E64).testBit i = false := fun i hi => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact testBit_low t j
  generalize Nat.mod t E64 = T at ht
  induction m with
  | zero =>
    change Nat.lor E64 T = Nat.lor (Nat.shiftLeft 1 64) T
    rw [show Nat.shiftLeft 1 64 = E64 by decide]
  | succ i ih =>
    change force (Nat.rec (Nat.lor E64 T) (fun i ih => force ih fun P => Bool.rec
      (Nat.lor P (Nat.shiftLeft (Nat.xor P T) (Nat.pow 2 i)))
      (Bool.rec P (Nat.lor (Nat.shiftLeft (Nat.xor P T) (Nat.pow 2 i)) T) (tb y i)) (tb k i)) i : ℕ) _ = _
    rw [force_eq, ih, show prd k y (i + 1) = if k.testBit i = true then
      (if y.testBit i = true then Nat.shiftLeft (prd k y i) (Nat.pow 2 i) else prd k y i)
      else Nat.lor (prd k y i) (Nat.shiftLeft (prd k y i) (Nat.pow 2 i)) from rfl, brec_eq, brec_eq,
      tb_eq, tb_eq]
    generalize prd k y i = a
    generalize Nat.pow 2 i = p
    have hx : Nat.xor (Nat.lor (Nat.shiftLeft a 64) T) T = Nat.shiftLeft a 64 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [testBit_xor', testBit_lor, testBit_shl]
      by_cases hj : 64 ≤ j
      · rw [ht j hj]; simp
      · simp [hj]
    have hs : Nat.shiftLeft (Nat.shiftLeft a 64) p = Nat.shiftLeft (Nat.shiftLeft a p) 64 := by
      change (a <<< 64) <<< p = (a <<< p) <<< 64
      rw [← Nat.shiftLeft_add, ← Nat.shiftLeft_add, add_comm]
    have hl : ∀ u w, Nat.shiftLeft (Nat.lor u w) 64 = Nat.lor (Nat.shiftLeft u 64) (Nat.shiftLeft w 64) := by
      intro u w
      apply Nat.eq_of_testBit_eq
      intro j
      rw [testBit_lor, testBit_shl, testBit_shl, testBit_shl, testBit_lor]
      cases decide (64 ≤ j) <;> simp
    rw [hx, hs]
    split_ifs
    · rfl
    · rfl
    · rw [hl]
      apply Nat.eq_of_testBit_eq
      intro j
      simp only [testBit_lor]
      cases (Nat.shiftLeft a 64).testBit j <;> cases T.testBit j <;> simp

lemma testBit_prod (t k y m S : ℕ) :
    (prod t k y m).testBit (S + 64) = true ↔ S < 2 ^ m ∧ Bad m k y S := by
  rw [prod_eq, testBit_lor, testBit_low, Bool.or_false, testBit_shl, Nat.add_sub_cancel, ← testBit_prd]
  simp

lemma testBit_tag (A t S : ℕ) : (Nat.xor A (Nat.mod t E64)).testBit (S + 64) = A.testBit (S + 64) := by
  rw [testBit_xor', testBit_low, Bool.xor_false]

def NA (R : List ℕ) (n i j : ℕ) : Prop := i < n ∧ j < n ∧ i ≠ j ∧ (R.getD i 0).testBit j = false

lemma testBit_patOf (R i : ℕ) (n : ℕ) : ∀ j < n, j ≠ i → R.testBit j = false →
    (patOf R i n).testBit (20 * j) = true := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj hji hR
    rw [show patOf R i (n + 1) = Bool.rec (Bool.rec (Nat.lor (patOf R i n) (Nat.pow 2 (Nat.mul 20 n)))
      (patOf R i n) (Nat.beq n i)) (patOf R i n) (tb R n) from rfl, brec_eq, brec_eq, tb_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · have := ih j h hji hR
      split_ifs
      exacts [this, this, by rw [testBit_lor, this, Bool.true_or]]
    · rw [if_neg (by simp [hR]), if_neg (by simpa using hji), testBit_lor, testBit_pow2]
      simp

lemma pats_getD (R : List ℕ) (n : ℕ) : (pats R n).length = R.length ∧
    ∀ i < R.length, (pats R n).getD i 0 = patOf (R.getD i 0) i n := by
  have key : ∀ (R : List ℕ) (a : ℕ),
      ((List.rec (fun _ => []) (fun r _ ih i => patOf r i n :: ih (Nat.succ i)) R : ℕ → List ℕ) a).length
        = R.length ∧ ∀ i < R.length,
      ((List.rec (fun _ => []) (fun r _ ih i => patOf r i n :: ih (Nat.succ i)) R : ℕ → List ℕ) a).getD i 0
        = patOf (R.getD i 0) (a + i) n := by
    intro R
    induction R with
    | nil => exact fun a => ⟨rfl, fun i hi => by simp at hi⟩
    | cons r R ih =>
      intro a
      obtain ⟨h1, h2⟩ := ih (a + 1)
      refine ⟨by simpa using h1, fun i hi => ?_⟩
      cases i with
      | zero => rfl
      | succ i =>
        have := h2 i (by simpa using hi)
        rw [show a + (i + 1) = a + 1 + i by ring]
        simpa using this
  obtain ⟨h1, h2⟩ := key R 0
  exact ⟨h1, fun i hi => (h2 i hi).trans (by rw [Nat.zero_add])⟩

lemma testBit_spread (P : List ℕ) : ∀ (ps : List ℕ) (i s : ℕ), i < P.length → i < ps.length →
    (P.getD i 0).testBit s = true → (spread P ps).testBit (s + ps.getD i 0) = true := by
  induction P with
  | nil => intro ps i s h; simp at h
  | cons x P ih =>
    intro ps i s h1 h2 h3
    cases ps with
    | nil => simp at h2
    | cons p ps =>
      rw [show spread (x :: P) (p :: ps) = Nat.lor (Nat.shiftLeft x p) (spread P ps) from rfl, testBit_lor,
        testBit_shl]
      cases i with
      | zero =>
        have : x.testBit s = true := by simpa using h3
        simp [this]
      | succ i =>
        have := ih ps i s (by simpa using h1) (by simpa using h2) (by simpa using h3)
        simp only [List.getD_cons_succ]
        rw [this, Bool.or_true]

lemma testBit_blk (A j b : ℕ) (hb : b < 20) : (blk A j).testBit b = A.testBit (20 * j + b) := by
  rw [blk, testBit_land, testBit_shr, show (1048575 : ℕ) = 2 ^ 20 - 1 by norm_num,
    Nat.testBit_two_pow_sub_one]
  simp [hb]

lemma distinct_spec (l : List ℕ) : ∀ u, distinct l u = true → l.Nodup ∧ ∀ p ∈ l, u.testBit p = false := by
  induction l with
  | nil => simp
  | cons p l ih =>
    intro u h
    rw [show distinct (p :: l) u = Bool.rec (force (Nat.lor u (Nat.pow 2 p)) (distinct l)) false (tb u p)
      from rfl, brec_eq, tb_eq, force_eq] at h
    split_ifs at h with h1
    obtain ⟨h2, h3⟩ := ih _ h
    have h4 : ∀ q ∈ l, u.testBit q = false ∧ p ≠ q := by
      intro q hq
      have := h3 q hq
      rw [testBit_lor, testBit_pow2] at this
      simpa using this
    refine ⟨List.nodup_cons.mpr ⟨fun h => (h4 p h).2 rfl, h2⟩, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    exacts [by simpa using h1, (h4 q hq).1]

lemma pairs_spec (p : ℕ) (hp : p < 20) (n : ℕ) : ∀ W b, b < 20 → W.testBit b = true →
    ∃ w ∈ pairs p n W, w.testBit p = true ∧ w.testBit b = true := by
  induction n with
  | zero =>
    intro W b hb _
    refine ⟨1048575, by simp [pairs], ?_⟩
    rw [show (1048575 : ℕ) = 2 ^ 20 - 1 by norm_num, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one]
    simp [hb, hp]
  | succ n ih =>
    intro W b hb hW
    have h0 : Nat.beq W 0 = false := by
      by_contra h
      have : W = 0 := Nat.eq_of_beq_eq_true (by simpa using h)
      subst this; simp at hW
    rw [show pairs p (n + 1) W = Bool.rec (force (lg 5 W 0) fun b =>
      Nat.lor (Nat.pow 2 p) (Nat.pow 2 b) :: pairs p n (Nat.xor W (Nat.pow 2 b))) [] (Nat.beq W 0) from rfl,
      h0]
    simp only [force_eq]
    generalize lg 5 W 0 = c
    by_cases hc : c = b
    · subst hc
      exact ⟨_, List.mem_cons_self, by rw [testBit_lor, testBit_pow2]; simp, by rw [testBit_lor, testBit_pow2, testBit_pow2]; simp⟩
    · obtain ⟨w, h1, h2⟩ := ih (Nat.xor W (Nat.pow 2 c)) b hb (by
        rw [testBit_xor', testBit_pow2, hW]; simp [hc])
      exact ⟨w, List.mem_cons_of_mem _ h1, h2⟩

lemma viol_spec (g : List ℕ) (m A : ℕ) (hm : m ≤ 20) (ps : List ℕ) : ∀ (a t b : ℕ), t < ps.length →
    ps.getD t 0 < m → b < ps.getD t 0 → (blk A (a + t)).testBit b = true →
    (nth g (ps.getD t 0)).testBit b = true →
    ∃ w ∈ viol g m A ps a, w.testBit (ps.getD t 0) = true ∧ w.testBit b = true := by
  induction ps with
  | nil => intro a t b h; simp at h
  | cons p ps ih =>
    intro a t b h1 h2 h3 h4 h5
    have e : viol g m A (p :: ps) a = Bool.rec (force (Nat.succ a) (viol g m A ps))
      (pairs p 20 (Nat.land (Nat.land (blk A a) (nth g p)) (Nat.sub (Nat.pow 2 p) 1)) ++
        force (Nat.succ a) (viol g m A ps)) (Nat.ble (Nat.succ p) m) := rfl
    rw [e, brec_eq, force_eq]
    cases t with
    | zero =>
      simp only [List.getD_cons_zero] at h2 h3 h5 ⊢
      rw [if_pos (Nat.ble_eq.mpr h2)]
      obtain ⟨w, h6, h7⟩ := pairs_spec p (by omega) 20
        (Nat.land (Nat.land (blk A a) (nth g p)) (Nat.sub (Nat.pow 2 p) 1)) b (by omega) (by
          rw [testBit_land, testBit_land, show Nat.sub (Nat.pow 2 p) 1 = 2 ^ p - 1 from rfl,
            Nat.testBit_two_pow_sub_one, h5]
          simpa [h3] using h4)
      exact ⟨w, List.mem_append_left _ h6, h7⟩
    | succ t =>
      simp only [List.getD_cons_succ] at h2 h3 h5 ⊢
      obtain ⟨w, h6, h7⟩ := ih (a + 1) t b (by simpa using h1) h2 h3
        (by rw [show a + 1 + t = a + (t + 1) by ring]; exact h4) h5
      split_ifs
      exacts [⟨w, List.mem_append_right _ h6, h7⟩, ⟨w, h6, h7⟩]

lemma ysum_spec (q : ℕ) (vs : List ℕ) : ∀ a, dgOK q vs a = true → ∀ w ∈ vs, ∃ s < q,
    ∀ i, w.testBit i = true → (ysum q s vs a).testBit i = true := by
  induction vs with
  | nil => simp
  | cons x vs ih =>
    intro a h w hw
    rw [show dgOK q (x :: vs) a = Bool.rec false (force (Nat.div a q) (dgOK q vs))
      (Nat.ble (Nat.succ (Nat.mod a q)) q) from rfl, brec_true, force_eq, Nat.ble_eq] at h
    have e : ∀ s, ysum q s (x :: vs) a = if Nat.beq (Nat.mod a q) s = true then
        Nat.lor x (ysum q s vs (Nat.div a q)) else ysum q s vs (Nat.div a q) := by
      intro s
      rw [show ysum q s (x :: vs) a = force (Nat.div a q) fun a' =>
        Bool.rec (ysum q s vs a') (Nat.lor x (ysum q s vs a')) (Nat.beq (Nat.mod a q) s) from rfl, force_eq,
        brec_eq]
    rcases List.mem_cons.mp hw with rfl | hw
    · refine ⟨_, h.1, fun i hi => ?_⟩
      rw [e, if_pos (Nat.beq_refl _), testBit_lor, hi, Bool.true_or]
    · obtain ⟨s, h1, h2⟩ := ih _ h.2 w hw
      refine ⟨s, h1, fun i hi => ?_⟩
      rw [e]
      split_ifs
      exacts [by rw [testBit_lor, h2 i hi, Bool.or_true], h2 i hi]

lemma xs_spec (A p : ℕ) (ps : List ℕ) : ∀ (a t : ℕ), ps.Nodup → t < ps.length → ps.getD t 0 = p →
    xs A p ps a = blk A (a + t) := by
  induction ps with
  | nil => intro a t _ h; simp at h
  | cons x ps ih =>
    intro a t hn h1 h2
    rw [show xs A p (x :: ps) a = Bool.rec (force (Nat.succ a) (xs A p ps)) (blk A a) (Nat.beq x p) from rfl,
      brec_eq, force_eq]
    cases t with
    | zero => rw [if_pos (by simpa using h2)]; rfl
    | succ t =>
      have h3 : t < ps.length := by simpa using h1
      have h4 : ps.getD t 0 = p := by simpa using h2
      have h5 : x ≠ p := by
        rintro rfl
        refine (List.nodup_cons.mp hn).1 ?_
        rw [← h4, List.getD_eq_getElem _ _ h3]
        exact List.getElem_mem h3
      rw [if_neg (by simpa using h5), ih (a + 1) t (List.nodup_cons.mp hn).2 h3 h4]
      congr 1; ring

structure SOK (b m A : ℕ) (ps vs : List ℕ) (a s : ℕ) (x : Slot) : Prop where
  v : (xs A (m + 1 + s) ps 0).testBit m = false
  x1 : ∀ i < m, (xs A (m + 1 + s) ps 0).testBit i = true → x.1.testBit i = true ∧ x.2.1.testBit i = false
  y1 : ∀ i, (ysum b s vs a).testBit i = true → x.1.testBit i = true ∧ x.2.1.testBit i = true
  wf : ∃ t, x.2.2 = prod t x.1 x.2.1 m

lemma slots_spec {b m A a : ℕ} {ps vs : List ℕ} {bad : Bool} {K : List Slot → Bool} (q : ℕ) :
    ∀ acc, slots b m A a ps vs bad q acc K = true → bad = true ∨
      ∃ t, t.length = q ∧ K (t ++ acc) = true ∧ ∀ s < q, SOK b m A ps vs a s (t.getD s (0, 0, 0)) := by
  induction q with
  | zero => exact fun acc h => Or.inr ⟨[], rfl, h, fun s hs => by omega⟩
  | succ q ih =>
    intro acc h
    have e : slots b m A a ps vs bad (q + 1) acc K = force (xs A (Nat.add (Nat.succ m) q) ps 0) fun Q =>
      force (Nat.land Q (Nat.sub (Nat.pow 2 m) 1)) fun X => force (ysum b q vs a) fun Y =>
      Bool.rec (Bool.rec bad (force (Nat.lor X Y) fun k => force (prod (Nat.add k (Nat.mul 1048576 Y)) k Y m) fun B =>
        slots b m A a ps vs bad q ((k, Y, B) :: acc) K) (Nat.beq (Nat.land X Y) 0)) bad (tb Q m) := rfl
    rw [e] at h
    simp only [force_eq, brec_eq, tb_eq] at h
    split_ifs at h with h1 h2
    · exact Or.inl h
    · rcases ih _ h with h3 | ⟨t, h3, h4, h5⟩
      · exact Or.inl h3
      · refine Or.inr ⟨t ++ [_], by simp [h3], by simpa using h4, fun s hs => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs' | rfl
        · rw [List.getD_append _ _ _ _ (by omega)]
          exact h5 s hs'
        · rw [List.getD_append_right _ _ _ _ (by omega), h3, Nat.sub_self]
          simp only [List.getD_cons_zero]
          have h6 := Nat.eq_of_beq_eq_true h2
          have h7 : ∀ i, i < m → (xs A (Nat.add (Nat.succ m) s) ps 0).testBit i = true →
              (ysum b s vs a).testBit i = false := by
            intro i hi hx
            have := congrArg (fun z => Nat.testBit z i) h6
            simp only [testBit_land] at this
            rw [show Nat.sub (Nat.pow 2 m) 1 = 2 ^ m - 1 from rfl, Nat.testBit_two_pow_sub_one, hx] at this
            simpa [hi] using this
          refine ⟨by simpa using h1, fun i hi hx => ⟨?_, h7 i hi hx⟩, fun i hy => ⟨?_, hy⟩, ⟨_, rfl⟩⟩
          · change (_ % 2 ^ m ||| ysum b s vs a).testBit i = true
            rw [Nat.testBit_or, Nat.testBit_mod_two_pow]
            simp only [hi, decide_true, Bool.true_and, Bool.or_eq_true]
            exact Or.inl hx
          · change (_ % 2 ^ m ||| ysum b s vs a).testBit i = true
            rw [Nat.testBit_or, hy, Bool.or_true]
    · exact Or.inl h

lemma digits_length (B r : ℕ) : ∀ e, (digits B r e).length = r := by
  induction r with
  | zero => exact fun _ => rfl
  | succ r ih =>
    intro e
    rw [show digits B (r + 1) e = Nat.mod e B :: force (Nat.div e B) (digits B r) from rfl, force_eq,
      List.length_cons, ih]

structure EOK (R : List ℕ) (n : ℕ) (vf : Bool) (g : List ℕ) (m q : ℕ) (ps : List ℕ) (t : List Slot) :
    Prop where
  len : ps.length = n
  nodup : ps.Nodup
  bound : ∀ p ∈ ps, p < m + 1 + q
  vuse : m ∈ ps → vf = true
  tlen : t.length = q
  hh : ∀ i j, NA R n i j → ps.getD j 0 < m → ps.getD i 0 < ps.getD j 0 →
    (nth g (ps.getD j 0)).testBit (ps.getD i 0) = true →
    ∃ s < q, ∀ p, p = ps.getD i 0 ∨ p = ps.getD j 0 →
      (t.getD s (0, 0, 0)).1.testBit p = true ∧ (t.getD s (0, 0, 0)).2.1.testBit p = true
  hs : ∀ i j s, NA R n i j → ps.getD i 0 < m → s < q → ps.getD j 0 = m + 1 + s →
    (t.getD s (0, 0, 0)).1.testBit (ps.getD i 0) = true ∧
      (t.getD s (0, 0, 0)).2.1.testBit (ps.getD i 0) = false
  hv : ∀ i j s, NA R n i j → ps.getD i 0 = m → s < q → ps.getD j 0 ≠ m + 1 + s
  wf : ∀ x ∈ t, ∃ s, x.2.2 = prod s x.1 x.2.1 m

lemma entry_spec {R : List ℕ} {n : ℕ} (hR : R.length = n) {vf : Bool} {g : List ℕ} {m q e : ℕ}
    (hm : m < 20) {bad : Bool} {K : List Slot → Bool}
    (h : entry (pats R n) n vf g m q e bad K = true) :
    bad = true ∨ ∃ ps t, EOK R n vf g m q ps t ∧ K t = true := by
  rw [entry] at h
  simp only [nfN_eq, force_eq, brec_eq] at h
  split_ifs at h with h0 h1 h2 h3
  rotate_left
  all_goals try exact Or.inl h
  rcases slots_spec q [] h with h4 | ⟨t, h4, h5, h6⟩
  · exact Or.inl h4
  right
  generalize hps : digits (Nat.add (Nat.succ m) q) n e = ps at *
  have hlen : ps.length = n := by rw [← hps, digits_length]
  obtain ⟨hnd, -⟩ := distinct_spec ps 0 h2
  rw [allN_iff] at h1
  have hbd : ∀ p ∈ ps, p < m + 1 + q ∧ (p = m → vf = true) := by
    intro p hp
    have := h1 p hp
    by_cases a : Nat.ble (Nat.succ p) (Nat.add (Nat.succ m) q) = true
    · have a' : p + 1 ≤ m + 1 + q := Nat.ble_eq.mp a
      refine ⟨by omega, fun hpm => ?_⟩
      rw [if_pos a, if_neg (by simp [hpm])] at this
      exact this
    · rw [if_neg a] at this
      exact absurd this (by simp)
  have hmem : ∀ i < n, ps.getD i 0 ∈ ps := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have h20 : ∀ p ∈ ps, p < 20 := fun p hp => by
    have := (hbd p hp).1
    have h0' : m + 1 + q ≤ 20 := Nat.ble_eq.mp h0
    omega
  have hblk : ∀ i j, NA R n i j → (blk (spread (pats R n) ps) j).testBit (ps.getD i 0) = true := by
    rintro i j ⟨hi, hj, hij, hb⟩
    obtain ⟨p1, p2⟩ := pats_getD R n
    rw [testBit_blk _ _ _ (h20 _ (hmem i hi))]
    exact testBit_spread _ ps i (20 * j) (by omega) (by omega)
      (by rw [p2 i (by omega)]; exact testBit_patOf _ i n j hj hij.symm hb)
  refine ⟨ps, t, ⟨hlen, hnd, fun p hp => (hbd p hp).1, fun hp => (hbd m hp).2 rfl, h4, ?_, ?_, ?_, ?_⟩,
    by simpa using h5⟩
  · intro i j hij hj hlt hg
    obtain ⟨w, w1, w2, w3⟩ := viol_spec g m (spread (pats R n) ps) (by omega) ps 0 j (ps.getD i 0)
      (by have := hij.2.1; omega) hj hlt (by rw [Nat.zero_add]; exact hblk i j hij) hg
    obtain ⟨s, s1, s2⟩ := ysum_spec q _ _ h3 w w1
    refine ⟨s, s1, ?_⟩
    rintro p (rfl | rfl)
    exacts [(h6 s s1).y1 _ (s2 _ w3), (h6 s s1).y1 _ (s2 _ w2)]
  · intro i j s hij hi hs hj
    refine (h6 s hs).x1 _ hi ?_
    rw [xs_spec _ _ ps 0 j hnd (by have := hij.2.1; omega) hj, Nat.zero_add]
    exact hblk i j hij
  · intro i j s hij hi hs hj
    have := (h6 s hs).v
    rw [xs_spec _ _ ps 0 j hnd (by have := hij.2.1; omega) hj, Nat.zero_add, ← hi, hblk i j hij] at this
    exact absurd this (by simp)
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
    have := (h6 s (by omega)).wf
    rwa [List.getD_eq_getElem _ _ hs] at this

noncomputable def mk (p : ℕ → Prop) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i ih => if p i then ih ||| 2 ^ i else ih) n

lemma testBit_mk (p : ℕ → Prop) (n i : ℕ) : (mk p n).testBit i = true ↔ i < n ∧ p i := by
  induction n with
  | zero => simp [mk]
  | succ n ih =>
    rw [show mk p (n + 1) = if p n then mk p n ||| 2 ^ n else mk p n from rfl]
    split_ifs with h
    · rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro (⟨a, b⟩ | rfl)
        exacts [⟨by omega, b⟩, ⟨by omega, h⟩]
      · rintro ⟨a, b⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp a with h | rfl
        exacts [Or.inl ⟨h, b⟩, Or.inr rfl]
    · rw [ih]
      constructor
      · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
      · rintro ⟨a, b⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp a with h' | rfl
        exacts [⟨h', b⟩, absurd b h]

noncomputable def cone (G : SimpleGraph (Fin 19)) (m : ℕ) (f : ℕ → Fin 19) (u : Fin 19) : ℕ :=
  mk (fun i => G.Adj u (f i)) m

lemma testBit_cone {G : SimpleGraph (Fin 19)} {m : ℕ} {f : ℕ → Fin 19} {u : Fin 19} {i : ℕ} :
    (cone G m f u).testBit i = true ↔ i < m ∧ G.Adj u (f i) := testBit_mk _ _ _

lemma cone_lt (G : SimpleGraph (Fin 19)) (m : ℕ) (f : ℕ → Fin 19) (u : Fin 19) :
    cone G m f u < 2 ^ m := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [← Bool.not_eq_true, testBit_cone]
  omega

structure Base (G : SimpleGraph (Fin 19)) (m : ℕ) (g : List ℕ) (f : ℕ → Fin 19) : Prop where
  inj : ∀ i < m, ∀ j < m, f i = f j → i = j
  nadj : ∀ i < m, ∀ j < m, i ≠ j → (nth g i).testBit j = false → ¬ G.Adj (f i) (f j)

def Tri (G : SimpleGraph (Fin 19)) : Prop := ∀ x y z, G.Adj x y → G.Adj x z → ¬ G.Adj y z

lemma place {G : SimpleGraph (Fin 19)} (tri : Tri G) {R : List ℕ} {n : ℕ} {vf : Bool} {g : List ℕ}
    {m q : ℕ} {ps : List ℕ} {t : List Slot} (hsym : ∀ i j, NA R n i j → NA R n j i)
    (E : EOK R n vf g m q ps t) {f : ℕ → Fin 19} (hf : Base G m g f) {v : Fin 19}
    (us : List (Fin 19)) (hl : us.length = q) (hnd : us.Nodup)
    (hv : vf = true → (∀ i < m, f i ≠ v ∧ ¬ G.Adj v (f i)) ∧ ∀ u ∈ us, u ≠ v)
    (huf : ∀ u ∈ us, ∀ i < m, u ≠ f i) (hind : ∀ u ∈ us, ∀ w ∈ us, ¬ G.Adj u w)
    (hb : ∀ s < q, Bad m (t.getD s (0, 0, 0)).1 (t.getD s (0, 0, 0)).2.1 (cone G m f (us.getD s v))) :
    ∃ h : ℕ → Fin 19, (∀ i < n, ∀ j < n, h i = h j → i = j) ∧ (∀ i j, NA R n i j → ¬ G.Adj (h i) (h j)) ∧
      ∀ i < n, (∃ p < m, h i = f p) ∨ h i ∈ us ∨ vf = true := by
  let pos : ℕ → Fin 19 := fun p => if p < m then f p else if p = m then v else us.getD (p - m - 1) v
  have p1 : ∀ p < m, pos p = f p := fun p hp => by simp [pos, hp]
  have p2 : pos m = v := by simp [pos]
  have p3 : ∀ s, pos (m + 1 + s) = us.getD s v := fun s => by
    have h1 : ¬ m + 1 + s < m := by omega
    have h2 : m + 1 + s ≠ m := by omega
    have h3 : m + 1 + s - m - 1 = s := by omega
    simp only [pos, h1, h2, h3, if_false]
  have hus : ∀ s < q, us.getD s v ∈ us := fun s hs => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hmem : ∀ i < n, ps.getD i 0 ∈ ps := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by have := E.len; omega)]; exact List.getElem_mem _
  have hne : ∀ i < n, ∀ j < n, i ≠ j → ps.getD i 0 ≠ ps.getD j 0 := by
    intro i hi j hj hij h
    have hlen := E.len
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
    exact hij ((List.Nodup.getElem_inj_iff E.nodup).mp h)
  have kind : ∀ p ∈ ps, p < m ∨ (p = m ∧ vf = true) ∨ ∃ s < q, p = m + 1 + s := by
    intro p hp
    have := E.bound p hp
    rcases lt_trichotomy p m with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, E.vuse (h ▸ hp)⟩)
    · exact Or.inr (Or.inr ⟨p - (m + 1), by omega, by omega⟩)
  have inj' : ∀ p ∈ ps, ∀ p' ∈ ps, p < p' → pos p ≠ pos p' := by
    intro p hp p' hp' hlt
    rcases kind p' hp' with h' | ⟨rfl, hvf⟩ | ⟨s', hs', rfl⟩
    · rw [p1 p (by omega), p1 p' h']
      exact fun h => hlt.ne (hf.inj p (by omega) p' h' h)
    · rw [p1 p hlt, p2]
      exact ((hv hvf).1 p hlt).1
    · rcases kind p hp with h | ⟨rfl, hvf⟩ | ⟨s, hs, rfl⟩
      · rw [p1 p h, p3]
        exact (huf _ (hus s' hs') p h).symm
      · rw [p2, p3]
        exact ((hv hvf).2 _ (hus s' hs')).symm
      · rw [p3, p3, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        exact fun h => by have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
  have adj' : ∀ i j, NA R n i j → ps.getD i 0 < ps.getD j 0 →
      ¬ G.Adj (pos (ps.getD i 0)) (pos (ps.getD j 0)) := by
    intro i j hij hlt
    have hi := hmem i hij.1
    have hj := hmem j hij.2.1
    rcases kind _ hj with h' | ⟨h', hvf⟩ | ⟨s', hs', h'⟩
    · rw [p1 _ (hlt.trans h'), p1 _ h']
      cases hg : (nth g (ps.getD j 0)).testBit (ps.getD i 0)
      · exact fun h => hf.nadj _ h' _ (hlt.trans h') hlt.ne' hg h.symm
      · obtain ⟨s, hs, h1⟩ := E.hh i j hij h' hlt hg
        have c : ∀ p, p = ps.getD i 0 ∨ p = ps.getD j 0 → p < m → G.Adj (us.getD s v) (f p) := by
          intro p hp hpm
          obtain ⟨h2, h3⟩ := h1 p hp
          have := hb s hs p hpm h2
          rw [h3, testBit_cone] at this
          exact this.2
        exact tri _ _ _ (c _ (Or.inl rfl) (hlt.trans h')) (c _ (Or.inr rfl) h')
    · rw [p1 _ (by omega), h', p2]
      exact fun h => ((hv hvf).1 _ (by omega)).2 h.symm
    · rw [h', p3]
      rcases kind _ hi with h | ⟨h, hvf⟩ | ⟨s, hs, h⟩
      · rw [p1 _ h]
        obtain ⟨h2, h3⟩ := E.hs i j s' hij h hs' h'
        have := hb s' hs' _ h h2
        rw [h3] at this
        exact fun ha => by
          rw [← Bool.not_eq_true, testBit_cone] at this
          exact this ⟨h, ha.symm⟩
      · exact absurd h' (E.hv i j s' hij h hs')
      · rw [h, p3]
        exact hind _ (hus s hs) _ (hus s' hs')
  refine ⟨fun i => pos (ps.getD i 0), fun i hi j hj h => ?_, fun i j hij => ?_, fun i hi => ?_⟩
  · by_contra hij
    rcases lt_or_gt_of_ne (hne i hi j hj hij) with h1 | h1
    exacts [inj' _ (hmem i hi) _ (hmem j hj) h1 h, inj' _ (hmem j hj) _ (hmem i hi) h1 h.symm]
  · rcases lt_or_gt_of_ne (hne i hij.1 j hij.2.1 hij.2.2.1) with h1 | h1
    exacts [adj' i j hij h1, fun h => adj' j i (hsym i j hij) h1 h.symm]
  · rcases kind _ (hmem i hi) with h | ⟨-, h⟩ | ⟨s, hs, h⟩
    · exact Or.inl ⟨_, h, p1 _ h⟩
    · exact Or.inr (Or.inr h)
    · refine Or.inr (Or.inl ?_)
      change pos (ps.getD i 0) ∈ us
      rw [h, p3]; exact hus s hs

def Fact (m : ℕ) (κ : Fin 19 → ℕ) : Finset (Fin 19) → List Slot → Prop
  | _, [] => False
  | R, s :: r => ∀ u ∈ R, Bad m s.1 s.2.1 (κ u) → Fact m κ (R.erase u) r

lemma Fact.perm {m : ℕ} {κ : Fin 19 → ℕ} {t t' : List Slot} (p : t.Perm t') :
    ∀ {R : Finset (Fin 19)}, Fact m κ R t → Fact m κ R t' := by
  induction p with
  | nil => exact fun h => h
  | cons s _ ih => exact fun h u hu hb => ih (h u hu hb)
  | swap a b l =>
    intro R h u hu hb w hw hb'
    have := h w (Finset.mem_of_mem_erase hw) hb' u
      (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hw).symm, hu⟩) hb
    rwa [Finset.erase_right_comm]
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)

lemma fact_of {m : ℕ} {κ : Fin 19 → ℕ} (t : List Slot) : ∀ (R : Finset (Fin 19)),
    (∀ us : List (Fin 19), us.Nodup → (∀ u ∈ us, u ∈ R) →
      List.Forall₂ (fun u s => Bad m s.1 s.2.1 (κ u)) us t → False) → Fact m κ R t := by
  induction t with
  | nil => exact fun R h => h [] (by simp) (by simp) List.Forall₂.nil
  | cons s r ih =>
    intro R h u hu hb
    refine ih _ fun us h1 h2 h3 => h (u :: us)
      (List.nodup_cons.mpr ⟨fun hc => by simpa using h2 u hc, h1⟩) ?_ (List.Forall₂.cons hb h3)
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    exacts [hu, Finset.mem_of_mem_erase (h2 w hw)]

lemma forall₂_getD {m : ℕ} {κ : Fin 19 → ℕ} {v : Fin 19} {us : List (Fin 19)} {t : List Slot}
    (h : List.Forall₂ (fun u s => Bad m s.1 s.2.1 (κ u)) us t) :
    ∀ s < t.length, Bad m (t.getD s (0, 0, 0)).1 (t.getD s (0, 0, 0)).2.1 (κ (us.getD s v)) := by
  induction h with
  | nil => intro s hs; simp at hs
  | cons h1 _ ih =>
    intro s hs
    cases s with
    | zero => simpa using h1
    | succ s => simpa using ih s (by simpa using hs)

def SwR (a b S S' : ℕ) : Prop := ∀ i, S'.testBit i = S.testBit (Equiv.swap a b i)

lemma SwR.symm {a b S S' : ℕ} (h : SwR a b S S') : SwR a b S' S := fun i => by
  rw [h, Equiv.swap_apply_self]

lemma testBit_add_pow {x a : ℕ} (h : x.testBit a = false) (j : ℕ) :
    (x + 2 ^ a).testBit j = (x.testBit j || decide (a = j)) := by
  have hr : x % 2 ^ (a + 1) < 2 ^ a := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [Nat.testBit_mod_two_pow]
    rcases Nat.lt_or_ge i (a + 1) with h1 | h1
    · have : i = a := by omega
      subst this; simp [h]
    · simp [Nat.not_lt.mpr h1]
  have hx := (Nat.div_add_mod x (2 ^ (a + 1))).symm
  generalize x % 2 ^ (a + 1) = r at hr hx
  generalize x / 2 ^ (a + 1) = q at hx
  subst hx
  have hr' : r < 2 ^ (a + 1) := hr.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hr2 : r + 2 ^ a < 2 ^ (a + 1) := by rw [pow_succ]; omega
  rw [add_assoc, Nat.testBit_two_pow_mul_add _ hr2, Nat.testBit_two_pow_mul_add _ hr',
    ← Nat.or_two_pow_eq_add_of_lt hr, Nat.testBit_or, Nat.testBit_two_pow]
  split_ifs with h1
  · rfl
  · have : a ≠ j := by omega
    simp [this]

lemma swR_add {a b S : ℕ} (hab : a < b) (ha : S.testBit a = true) (hb : S.testBit b = false) :
    SwR a b S (S + (2 ^ b - 2 ^ a)) := by
  have hp : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  have hS : 2 ^ a ≤ S := Nat.ge_two_pow_of_testBit ha
  obtain ⟨R, rfl⟩ : ∃ R, S = R + 2 ^ a := ⟨S - 2 ^ a, by omega⟩
  have hRa : R.testBit a = false := by
    have := Nat.testBit_two_pow_add_eq R a
    rw [add_comm, ha] at this
    simpa using this.symm
  have hbits := testBit_add_pow hRa
  have hRb : R.testBit b = false := by
    have := hbits b
    rw [hb] at this
    simpa using (Bool.or_eq_false_iff.mp this.symm).1
  intro i
  rw [show R + 2 ^ a + (2 ^ b - 2 ^ a) = R + 2 ^ b by omega, testBit_add_pow hRb, hbits]
  by_cases h1 : i = a
  · subst h1; rw [Equiv.swap_apply_left, hRa, hRb]; simp [hab.ne, hab.ne']
  · by_cases h2 : i = b
    · subst h2; rw [Equiv.swap_apply_right, hRa, hRb]; simp
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [Ne.symm h1, Ne.symm h2]

structure TwW (g : List ℕ) (m : ℕ) (t : Tw) : Prop where
  ab : t.1 < t.2.1
  bm : t.2.1 < m
  row : nth g t.1 = nth g t.2.1
  P : t.2.2.1 = prod 0 (Nat.lor (Nat.pow 2 t.1) (Nat.pow 2 t.2.1)) (Nat.pow 2 t.1) m
  Q : t.2.2.2.1 = prod 0 (Nat.lor (Nat.pow 2 t.1) (Nat.pow 2 t.2.1)) (Nat.pow 2 t.2.1) m
  d : t.2.2.2.2 = 2 ^ t.2.1 - 2 ^ t.1

lemma testBit_P {a b m S : ℕ} (hab : a < b) (hb : b < m) :
    ((prod 0 (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) (Nat.pow 2 a) m).testBit (S + 64) = true ↔
      S < 2 ^ m ∧ S.testBit a = true ∧ S.testBit b = false) ∧
    ((prod 0 (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) (Nat.pow 2 b) m).testBit (S + 64) = true ↔
      S < 2 ^ m ∧ S.testBit a = false ∧ S.testBit b = true) := by
  have key : ∀ y, Bad m (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) y S ↔
      S.testBit a = y.testBit a ∧ S.testBit b = y.testBit b := by
    intro y
    constructor
    · intro h
      exact ⟨h a (hab.trans hb) (by rw [testBit_lor, testBit_pow2]; simp),
        h b hb (by rw [testBit_lor, testBit_pow2, testBit_pow2]; simp)⟩
    · rintro ⟨h1, h2⟩ i _ hi
      rw [testBit_lor, testBit_pow2, testBit_pow2] at hi
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hi
      rcases hi with rfl | rfl
      exacts [h1, h2]
  constructor
  · rw [testBit_prod, key, testBit_pow2, testBit_pow2]; simp [hab.ne]
  · rw [testBit_prod, key, testBit_pow2, testBit_pow2]; simp [hab.ne']

lemma prod_low {k y m i : ℕ} (hi : i < 64) : (prod 0 k y m).testBit i = false := by
  rw [prod_eq, testBit_lor, testBit_shl, show Nat.mod 0 E64 = 0 from rfl]
  simp [Nat.not_le.mpr hi]

lemma swp_iff {g : List ℕ} {m : ℕ} {t : Tw} (h : TwW g m t) {K S' : ℕ} (hS' : S' < 2 ^ m) :
    ((swp t K).testBit (S' + 64) = true → K.testBit (S' + 64) = true ∨
      ∃ S < 2 ^ m, SwR t.1 t.2.1 S S' ∧ K.testBit (S + 64) = true) ∧
    (∀ S < 2 ^ m, SwR t.1 t.2.1 S S' → K.testBit (S + 64) = true →
      (swp t K).testBit (S' + 64) = true) := by
  obtain ⟨a, b, P, Q, d⟩ := t
  obtain ⟨hab, hbm, -, eP, eQ, eD⟩ := h
  dsimp only at hab hbm eP eQ eD ⊢
  have hp : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  have hPl : ∀ i < 64, P.testBit i = false := fun i hi => by rw [eP]; exact prod_low hi
  have hP : ∀ S, P.testBit (S + 64) = true ↔ S < 2 ^ m ∧ S.testBit a = true ∧ S.testBit b = false :=
    fun S => by rw [eP]; exact (testBit_P hab hbm).1
  have hQ : ∀ S, Q.testBit (S + 64) = true ↔ S < 2 ^ m ∧ S.testBit a = false ∧ S.testBit b = true :=
    fun S => by rw [eQ]; exact (testBit_P hab hbm).2
  have e : (swp (a, b, P, Q, d) K).testBit (S' + 64) = true ↔
      K.testBit (S' + 64) = true ∨ (2 ^ b - 2 ^ a ≤ S' ∧ K.testBit (S' - (2 ^ b - 2 ^ a) + 64) = true ∧
        (S' - (2 ^ b - 2 ^ a)).testBit a = true ∧ (S' - (2 ^ b - 2 ^ a)).testBit b = false) ∨
      (K.testBit (2 ^ b - 2 ^ a + S' + 64) = true ∧ 2 ^ b - 2 ^ a + S' < 2 ^ m ∧
        (2 ^ b - 2 ^ a + S').testBit a = false ∧ (2 ^ b - 2 ^ a + S').testBit b = true) := by
    simp only [swp]
    rw [testBit_lor, testBit_lor, testBit_shl, testBit_shr, testBit_land, testBit_land, Bool.or_eq_true,
      Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, eD,
      ← add_assoc, hQ]
    by_cases hd : 2 ^ b - 2 ^ a ≤ S'
    · rw [show S' + 64 - (2 ^ b - 2 ^ a) = S' - (2 ^ b - 2 ^ a) + 64 by omega, hP]
      have h4 : S' - (2 ^ b - 2 ^ a) < 2 ^ m := by omega
      have h5 : 2 ^ b - 2 ^ a ≤ S' + 64 := by omega
      tauto
    · have h6 : ¬ (2 ^ b - 2 ^ a ≤ S' + 64 ∧ K.testBit (S' + 64 - (2 ^ b - 2 ^ a)) = true ∧
          P.testBit (S' + 64 - (2 ^ b - 2 ^ a)) = true) := by
        rintro ⟨h7, -, h8⟩
        rw [hPl _ (by omega)] at h8
        exact absurd h8 (by simp)
      tauto
  constructor
  · intro h
    rcases e.mp h with h | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl h
    · refine Or.inr ⟨S' - (2 ^ b - 2 ^ a), by omega, ?_, h2⟩
      have := swR_add hab h3 h4
      rwa [Nat.sub_add_cancel h1] at this
    · refine Or.inr ⟨2 ^ b - 2 ^ a + S', h2, ?_, h1⟩
      have hge : 2 ^ b ≤ 2 ^ b - 2 ^ a + S' := Nat.ge_two_pow_of_testBit h4
      have hSa : S'.testBit a = true ∧ S'.testBit b = false := by
        obtain ⟨R, hR⟩ : ∃ R, 2 ^ b - 2 ^ a + S' = R + 2 ^ b := ⟨2 ^ b - 2 ^ a + S' - 2 ^ b, by omega⟩
        have hRb : R.testBit b = false := by
          have := Nat.testBit_two_pow_add_eq R b
          rw [add_comm, ← hR, h4] at this
          simpa using this.symm
        have hbits := testBit_add_pow hRb
        rw [← hR] at hbits
        have hRa : R.testBit a = false := by
          have := hbits a
          rw [h3] at this
          simpa using (Bool.or_eq_false_iff.mp this.symm).1
        have hS : S' = R + 2 ^ a := by omega
        rw [hS, testBit_add_pow hRa, testBit_add_pow hRa, hRa, hRb]
        simp [hab.ne]
      have := (swR_add hab hSa.1 hSa.2).symm
      rwa [add_comm S'] at this
  · intro S hS hsw hK
    rw [e]
    have hSa : S'.testBit a = S.testBit b := by rw [hsw, Equiv.swap_apply_left]
    have hSb : S'.testBit b = S.testBit a := by rw [hsw, Equiv.swap_apply_right]
    have uniq : ∀ T, SwR a b S T → T = S' := fun T hT => Nat.eq_of_testBit_eq fun i => by rw [hT, hsw]
    cases h1 : S.testBit a <;> cases h2 : S.testBit b
    · left
      have : S = S' := Nat.eq_of_testBit_eq fun i => by
        rw [hsw]
        by_cases h3 : i = a
        · subst h3; rw [Equiv.swap_apply_left, h1, h2]
        · by_cases h4 : i = b
          · subst h4; rw [Equiv.swap_apply_right, h1, h2]
          · rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
      rwa [← this]
    · right; right
      have h3 : S = S' + (2 ^ b - 2 ^ a) :=
        Nat.eq_of_testBit_eq fun i => by
          rw [swR_add hab (hSa.trans h2) (hSb.trans h1), hsw, Equiv.swap_apply_self]
      rw [show 2 ^ b - 2 ^ a + S' = S by omega]
      exact ⟨hK, hS, h1, h2⟩
    · right; left
      have h3 := uniq _ (swR_add hab h1 h2)
      have h4 : S' - (2 ^ b - 2 ^ a) = S := by omega
      rw [h4]
      exact ⟨by omega, hK, h1, h2⟩
    · left
      have : S = S' := Nat.eq_of_testBit_eq fun i => by
        rw [hsw]
        by_cases h3 : i = a
        · subst h3; rw [Equiv.swap_apply_left, h1, h2]
        · by_cases h4 : i = b
          · subst h4; rw [Equiv.swap_apply_right, h1, h2]
          · rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
      rwa [← this]

lemma clos_cons (t : Tw) (tw : List Tw) (K : ℕ) : clos (t :: tw) K = clos tw (swp t K) := by
  rw [show clos (t :: tw) K = force (swp t K) (clos tw) from rfl, force_eq]

lemma clos_sound {g : List ℕ} {m : ℕ} {B : ℕ → Prop} (tw : List Tw) (hW : ∀ t ∈ tw, TwW g m t)
    (hB : ∀ t ∈ tw, ∀ S S', S < 2 ^ m → S' < 2 ^ m → SwR t.1 t.2.1 S S' → B S → B S') :
    ∀ K, (∀ S < 2 ^ m, K.testBit (S + 64) = true → B S) →
      ∀ S < 2 ^ m, (clos tw K).testBit (S + 64) = true → B S := by
  induction tw with
  | nil => exact fun K h => h
  | cons t tw ih =>
    intro K h S hS hc
    rw [clos_cons] at hc
    refine ih (fun t ht => hW t (List.mem_cons_of_mem _ ht)) (fun t ht => hB t (List.mem_cons_of_mem _ ht))
      _ (fun T hT hK => ?_) S hS hc
    rcases (swp_iff (hW t List.mem_cons_self) hT).1 hK with h1 | ⟨U, hU, h1, h2⟩
    exacts [h T hT h1, hB t List.mem_cons_self U T hU hT h1 (h U hU h2)]

lemma clos_mono {tw : List Tw} : ∀ {K S : ℕ}, K.testBit S = true → (clos tw K).testBit S = true := by
  induction tw with
  | nil => exact fun h => h
  | cons t tw ih =>
    intro K S h
    rw [clos_cons]
    exact ih (by rw [swp, testBit_lor, h, Bool.true_or])

lemma clos_complete {g : List ℕ} {m : ℕ} (tw : List Tw) (hW : ∀ t ∈ tw, TwW g m t) : ∀ (K S S' : ℕ),
    S < 2 ^ m → S' < 2 ^ m → (∃ t ∈ tw, SwR t.1 t.2.1 S S') → K.testBit (S + 64) = true →
    (clos tw K).testBit (S' + 64) = true := by
  induction tw with
  | nil => rintro K S S' _ _ ⟨t, h, -⟩; simp at h
  | cons t tw ih =>
    rintro K S S' hS hS' ⟨t', ht', hs⟩ hK
    rw [clos_cons]
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact clos_mono ((swp_iff (hW _ List.mem_cons_self) hS').2 S hS hs hK)
    · exact ih (fun t ht => hW t (List.mem_cons_of_mem _ ht)) _ S S' hS hS' ⟨t', ht', hs⟩
        (by rw [swp, testBit_lor, hK, Bool.true_or])

lemma twins_sound {g : List ℕ} {m : ℕ} {K : List Tw → Bool} (n : ℕ) (hn : n ≤ m) : ∀ acc,
    (∀ t ∈ acc, TwW g m t) → twins g m n acc K = true → ∃ tw, K tw = true ∧ ∀ t ∈ tw, TwW g m t := by
  have key : ∀ (b : ℕ), b < m → ∀ (a : ℕ), a ≤ b → ∀ (acc : List Tw) (K : List Tw → Bool),
      (∀ t ∈ acc, TwW g m t) → twOf g m b a acc K = true → ∃ tw, K tw = true ∧ ∀ t ∈ tw, TwW g m t := by
    intro b hb a
    induction a with
    | zero => exact fun _ acc K h h1 => ⟨acc, h1, h⟩
    | succ a ih =>
      intro ha acc K h h1
      have e : twOf g m b (a + 1) acc K = Bool.rec (twOf g m b a acc K)
        (force (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) fun ab =>
         force (prod 0 ab (Nat.pow 2 a) m) fun P => force (prod 0 ab (Nat.pow 2 b) m) fun Q =>
         force (Nat.sub (Nat.pow 2 b) (Nat.pow 2 a)) fun d => force a fun a' => force b fun b' =>
          twOf g m b a ((a', b', P, Q, d) :: acc) K)
        (Nat.beq (nth g a) (nth g b)) := rfl
      rw [e, brec_eq] at h1
      simp only [force_eq] at h1
      split_ifs at h1 with h2
      · refine ih (by omega) _ K (fun t ht => ?_) h1
        rcases List.mem_cons.mp ht with rfl | ht
        exacts [⟨by show a < b; omega, hb, Nat.eq_of_beq_eq_true h2, rfl, rfl, rfl⟩, h t ht]
      · exact ih (by omega) _ K h h1
  induction n generalizing K with
  | zero => exact fun acc h h1 => ⟨acc, h1, h⟩
  | succ n ih =>
    intro acc h h1
    obtain ⟨tw, h2, h3⟩ := key n (by omega) n le_rfl acc (fun acc' => twins g m n acc' K) h h1
    exact ih (by omega) tw h3 h2

def Mem (B S : ℕ) : Prop := B.testBit (S + 64) = true

def FactW (κ : Fin 19 → ℕ) : Finset (Fin 19) → List WS → Prop
  | _, [] => False
  | R, s :: r => ∀ u ∈ R, Mem s.2 (κ u) → FactW κ (R.erase u) r

lemma FactW.perm {κ : Fin 19 → ℕ} {t t' : List WS} (p : t.Perm t') :
    ∀ {R : Finset (Fin 19)}, FactW κ R t → FactW κ R t' := by
  induction p with
  | nil => exact fun h => h
  | cons s _ ih => exact fun h u hu hb => ih (h u hu hb)
  | swap a b l =>
    intro R h u hu hb w hw hb'
    have := h w (Finset.mem_of_mem_erase hw) hb' u
      (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hw).symm, hu⟩) hb
    rwa [Finset.erase_right_comm]
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)

def WF (m : ℕ) (t : List WS) : Prop :=
  ∀ s ∈ t, (∀ S < 2 ^ m, Nat.land (zof S) s.1 = 0 → Mem s.2 S) ∧ ∀ i, s.1.testBit (i + 64) = false

noncomputable def cv (s : Slot) : WS :=
  (Nat.mod (Nat.lor (Nat.xor s.1 (Nat.land s.1 s.2.1)) (Nat.shiftLeft s.2.1 20)) E64, s.2.2)

lemma toW_eq {α : Type} (t : List Slot) : ∀ K : List WS → α, toW t K = K (t.map cv) := by
  induction t with
  | nil => exact fun K => rfl
  | cons s t ih =>
    intro K
    change force _ (fun w => force s.2.2 fun B => toW t fun l => K ((w, B) :: l)) = _
    rw [force_eq, force_eq, ih]; rfl

lemma toWs_eq {α : Type} (ts : List (List Slot)) : ∀ acc (K : List (List WS) → α),
    toWs ts acc K = K ((ts.map fun t => t.map cv).reverse ++ acc) := by
  induction ts with
  | nil => exact fun acc K => rfl
  | cons t ts ih =>
    intro acc K
    change toW t (fun l => toWs ts (l :: acc) K) = _
    rw [toW_eq, ih]; simp

lemma cv_fact {m : ℕ} {κ : Fin 19 → ℕ} {t : List Slot} : ∀ {R : Finset (Fin 19)},
    (∀ x ∈ t, ∃ s, x.2.2 = prod s x.1 x.2.1 m) → Fact m κ R t → FactW κ R (t.map cv) := by
  induction t with
  | nil => exact fun _ h => h
  | cons s r ih =>
    intro R hw h u hu hb
    refine ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (h u hu ?_)
    obtain ⟨tg, e⟩ := hw s List.mem_cons_self
    change s.2.2.testBit (κ u + 64) = true at hb
    rw [e, testBit_prod] at hb
    exact hb.2

lemma testBit_zof (S i : ℕ) (hi : i < 20) :
    (zof S).testBit i = S.testBit i ∧ ((zof S).testBit (20 + i) = false → S.testBit i = true) := by
  rw [zof, testBit_lor, testBit_lor, testBit_shl, testBit_shl, testBit_xor', testBit_xor',
    show (1048575 : ℕ) = 2 ^ 20 - 1 by norm_num, Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow_sub_one]
  have h1 : ¬ 20 ≤ i := by omega
  have h2 : 20 + i - 20 = i := by omega
  simp only [h1, h2, hi, decide_false, Bool.false_and, Bool.or_false, true_and, decide_true]
  cases S.testBit i <;> simp

lemma cv_wf {m : ℕ} (hm : m ≤ 20) {t : List Slot} (hw : ∀ x ∈ t, ∃ s, x.2.2 = prod s x.1 x.2.1 m) :
    WF m (t.map cv) := by
  intro x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  obtain ⟨tg, e⟩ := hw s hs
  refine ⟨fun S hS h => ?_, fun i => testBit_low _ _⟩
  change s.2.2.testBit (S + 64) = true
  rw [e, testBit_prod]
  refine ⟨hS, fun i hi hk => ?_⟩
  have hw : ∀ j < 64, (cv s).1.testBit j = (Nat.lor (Nat.xor s.1 (Nat.land s.1 s.2.1))
      (Nat.shiftLeft s.2.1 20)).testBit j := by
    intro j hj
    rw [cv, show ∀ a, Nat.mod a E64 = a % 2 ^ 64 from fun _ => rfl, Nat.testBit_mod_two_pow]
    simp [hj]
  have hz : ∀ j, (zof S).testBit j = true → (cv s).1.testBit j = true → False := by
    intro j h1 h2
    have h3 : (Nat.land (zof S) (cv s).1).testBit j = true := by rw [testBit_land, h1, h2]; rfl
    rw [h, Nat.zero_testBit] at h3
    exact absurd h3 (by simp)
  obtain ⟨z1, z2⟩ := testBit_zof S i (by omega)
  cases hy : s.2.1.testBit i
  · by_contra hc
    refine hz i (by rw [z1]; simpa using hc) ?_
    rw [hw i (by omega), testBit_lor, testBit_xor', testBit_land, hk, hy]; rfl
  · refine z2 ?_
    by_contra hc
    refine hz (20 + i) (by simpa using hc) ?_
    rw [hw _ (by omega), testBit_lor, testBit_shl, show 20 + i - 20 = i by omega, hy]
    simp

structure Ctx (TR : List ℕ) (G : SimpleGraph (Fin 19)) (v : Fin 19) (d : ℕ) : Prop where
  tri : Tri G
  mtf : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z
  max : ∀ x, G.degree x ≤ 7
  min : ∀ x, d ≤ G.degree x
  noemb : ¬ ∃ h : ℕ → Fin 19, (∀ i < 10, ∀ j < 10, h i = h j → i = j) ∧
    ∀ i j, NA TR 10 i j → ¬ G.Adj (h i) (h j)
  noind : ¬ ∃ h : ℕ → Fin 19, (∀ i < 8, ∀ j < 8, h i = h j → i = j) ∧
    ∀ i j, NA R8 8 i j → ¬ G.Adj (h i) (h j)

structure Cfg (G : SimpleGraph (Fin 19)) (v : Fin 19) (m : ℕ) (g : List ℕ) (f : ℕ → Fin 19) : Prop
    extends Base G m g f where
  ne : ∀ i < m, f i ≠ v
  nv : ∀ i < m, ¬ G.Adj v (f i)
  surj : ∀ x, x ≠ v → ¬ G.Adj v x → ∃ i < m, f i = x

structure Sel (G : SimpleGraph (Fin 19)) (v : Fin 19) (m : ℕ) (g : List ℕ) (f : ℕ → Fin 19)
    (us : List (Fin 19)) (C : List ℕ) : Prop where
  cfg : Cfg G v m g f
  nodup : us.Nodup
  adj : ∀ u ∈ us, G.Adj v u
  cones : us.map (cone G m f) = C

section
variable {G : SimpleGraph (Fin 19)} {v : Fin 19} {m : ℕ} {g : List ℕ}

noncomputable def rest (G : SimpleGraph (Fin 19)) (v : Fin 19) (us : List (Fin 19)) : Finset (Fin 19) :=
  G.neighborFinset v \ us.toFinset

lemma mem_rest {us : List (Fin 19)} {u : Fin 19} : u ∈ rest G v us ↔ G.Adj v u ∧ u ∉ us := by
  simp [rest]

lemma rest_cons {us : List (Fin 19)} {u : Fin 19} : rest G v (u :: us) = (rest G v us).erase u := by
  ext w; simp only [mem_rest, Finset.mem_erase, List.mem_cons]; tauto

variable (G v m g) in
def VT (C : List ℕ) (t : List WS) : Prop :=
  ∀ f us, Sel G v m g f us C → FactW (cone G m f) (rest G v us) t

variable (G v m g) in
def KO (C : List ℕ) (K : ℕ) : Prop :=
  ∀ f us, Sel G v m g f us C → ∀ u ∈ rest G v us, ¬ Mem K (cone G m f u)

variable (G v m g) in
def FO (C : List ℕ) (ts : List (List WS)) : Prop := ∀ t ∈ ts, VT G v m g C t ∧ WF m t

lemma mem_lor {A B S : ℕ} : Mem (Nat.lor A B) S ↔ Mem A S ∨ Mem B S := by
  rw [Mem, testBit_lor, Bool.or_eq_true]; rfl

lemma mem_minus {A B S : ℕ} : Mem (minus A B) S ↔ Mem A S ∧ ¬ Mem B S := by
  rw [Mem, testBit_minus, Bool.and_eq_true, Mem, Mem]; simp

lemma mem_land {A B S : ℕ} : Mem (Nat.land A B) S ↔ Mem A S ∧ Mem B S := by
  rw [Mem, testBit_land, Bool.and_eq_true]; rfl

lemma mem_tag {A t S : ℕ} : Mem (Nat.xor A (Nat.mod t E64)) S ↔ Mem A S := by
  rw [Mem, testBit_tag]; rfl

lemma KO.lor {C : List ℕ} {K K' : ℕ} (h : KO G v m g C K) (h' : KO G v m g C K') :
    KO G v m g C (Nat.lor K K') := fun f us hs u hu hm =>
  (mem_lor.mp hm).elim (h f us hs u hu) (h' f us hs u hu)

def Below (G : SimpleGraph (Fin 19)) (v : Fin 19) (m : ℕ) (g : List ℕ) (U C : List ℕ) : Prop :=
  ∀ f us, Sel G v m g f us C → ∃ us', Sel G v m g f us' U ∧ rest G v us ⊆ rest G v us'

lemma KO.below {U C : List ℕ} {K : ℕ} (h : KO G v m g U K) (hb : Below G v m g U C) : KO G v m g C K := by
  intro f us hs u hu
  obtain ⟨us', h1, h2⟩ := hb f us hs
  exact h f us' h1 u (h2 hu)

lemma sel_perm {f : ℕ → Fin 19} {us : List (Fin 19)} {C C' : List ℕ} (h : Sel G v m g f us C)
    (p : C.Perm C') : ∃ us', Sel G v m g f us' C' ∧ rest G v us' = rest G v us := by
  have key : ∀ {C C' : List ℕ}, C.Perm C' → ∀ us : List (Fin 19), us.map (cone G m f) = C →
      ∃ us' : List (Fin 19), us'.Perm us ∧ us'.map (cone G m f) = C' := by
    intro C C' p
    induction p with
    | nil => exact fun us h => ⟨us, List.Perm.refl _, h⟩
    | cons S _ ih =>
      intro us h
      cases us with
      | nil => simp at h
      | cons u us =>
        simp only [List.map_cons, List.cons.injEq] at h
        obtain ⟨us', h1, h2⟩ := ih us h.2
        exact ⟨u :: us', h1.cons u, by rw [List.map_cons, h.1, h2]⟩
    | swap a b l =>
      intro us h
      match us, h with
      | u :: w :: us, h =>
        simp only [List.map_cons, List.cons.injEq] at h
        exact ⟨w :: u :: us, List.Perm.swap _ _ _, by simp [h.1, h.2.1, h.2.2]⟩
    | trans _ _ ih1 ih2 =>
      intro us h
      obtain ⟨us1, h1, h2⟩ := ih1 us h
      obtain ⟨us2, h3, h4⟩ := ih2 us1 h2
      exact ⟨us2, h3.trans h1, h4⟩
  obtain ⟨us', h1, h2⟩ := key p us h.cones
  refine ⟨us', ⟨h.cfg, h1.nodup_iff.mpr h.nodup, fun u hu => h.adj u (h1.mem_iff.mp hu), h2⟩, ?_⟩
  ext w; simp only [mem_rest, h1.mem_iff]

lemma below_of_subperm {U C : List ℕ} (h : U.Subperm C) : Below G v m g U C := by
  have hV : C.Perm (C.diff U ++ U) :=
    ((List.subperm_append_diff_self_of_count_le fun x _ => h.count_le x).symm).trans List.perm_append_comm
  generalize C.diff U = V at hV
  intro f us hs
  obtain ⟨ws, h1, h2⟩ := sel_perm hs hV
  rw [← h2]
  clear hs h2 hV h
  induction V generalizing ws with
  | nil => exact ⟨ws, h1, subset_rfl⟩
  | cons S V ih =>
    obtain ⟨a, b, c, e⟩ := h1
    cases ws with
    | nil => simp at e
    | cons u ws =>
      simp only [List.cons_append, List.map_cons, List.cons.injEq] at e
      obtain ⟨us', h3, h4⟩ := ih ws ⟨a, (List.nodup_cons.mp b).2, fun w hw => c w (List.mem_cons_of_mem _ hw), e.2⟩
      refine ⟨us', h3, fun w hw => h4 ?_⟩
      rw [rest_cons] at hw
      exact Finset.mem_of_mem_erase hw

lemma sel_cons {C : List ℕ} {S : ℕ} {f : ℕ → Fin 19} {us : List (Fin 19)}
    (h : Sel G v m g f us (S :: C)) : ∃ us' u, Sel G v m g f us' C ∧ u ∈ rest G v us' ∧
      cone G m f u = S ∧ rest G v us = (rest G v us').erase u := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases us with
  | nil => simp at h4
  | cons u us =>
    simp only [List.map_cons, List.cons.injEq] at h4
    rw [List.nodup_cons] at h2
    exact ⟨us, u, ⟨h1, h2.2, fun w hw => h3 w (List.mem_cons_of_mem _ hw), h4.2⟩,
      mem_rest.mpr ⟨h3 u List.mem_cons_self, h2.1⟩, h4.1, rest_cons⟩

lemma VT.res {C : List ℕ} {S : ℕ} {s : WS} {pre r : List WS} (h : VT G v m g C (pre ++ s :: r))
    (hw : WF m (pre ++ s :: r)) (hS : Nat.land (zof S) s.1 = 0) : VT G v m g (S :: C) (pre ++ r) := by
  intro f us hs
  obtain ⟨us', u, h1, h2, h3, h4⟩ := sel_cons hs
  rw [h4]
  refine (h f us' h1).perm List.perm_middle u h2 ?_
  exact (hw s (by simp)).1 _ (cone_lt G m f u) (by rw [h3]; exact hS)

lemma rapp_eq {α : Type} (pre : List WS) : ∀ r (K : List WS → α), rapp pre r K = K (pre.reverse ++ r) := by
  induction pre with
  | nil => exact fun r K => rfl
  | cons s pre ih =>
    intro r K
    change rapp pre (s :: r) K = _
    rw [ih]; simp

def StepOK (G : SimpleGraph (Fin 19)) (v : Fin 19) (m : ℕ) (g : List ℕ) (C : List ℕ) (F : Stp Bool) : Prop :=
  ∀ k acc K, F k acc K = true → ∃ k' acc', K k' acc' = true ∧
    (∀ Ct, Below G v m g C Ct → KO G v m g Ct k → KO G v m g Ct k') ∧ (FO G v m g C acc → FO G v m g C acc')

lemma resW_ok {C : List ℕ} {S : ℕ} (t : List WS) : ∀ pre, VT G v m g C (pre.reverse ++ t) →
    WF m (pre.reverse ++ t) → StepOK G v m g (S :: C) (resW (zof S) t pre) := by
  induction t with
  | nil => exact fun pre _ _ k acc K h => ⟨k, acc, h, fun _ _ h => h, id⟩
  | cons s r ih =>
    intro pre hv hw k acc K h
    have e : pre.reverse ++ s :: r = (s :: pre).reverse ++ r := by simp
    have ih := ih (s :: pre) (e ▸ hv) (e ▸ hw)
    rw [show resW (zof S) (s :: r) pre k acc K = (Nat.rec (hitW s r (resW (zof S) r))
      (fun _ _ pre => resW (zof S) r (s :: pre)) (Nat.land (zof S) s.1) : List WS → Stp Bool) pre k acc K
      from rfl] at h
    cases hz : Nat.land (zof S) s.1 with
    | succ n => rw [hz] at h; exact ih k acc K h
    | zero =>
      rw [hz] at h
      change hitW s r (resW (zof S) r) pre k acc K = true at h
      rw [hitW, rapp_eq] at h
      have hv' := hv.res hw hz
      have hw' : WF m (pre.reverse ++ r) := fun x hx => hw x (by
        simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
      generalize pre.reverse ++ r = l at hv' hw' h
      match l, hv', hw', h with
      | [], _, _, h => exact ih k acc K h
      | [x], hv', hw', h =>
        change force _ (fun k' => resW (zof S) r (s :: pre) k' acc K) = true at h
        rw [force_eq] at h
        obtain ⟨k', acc', h1, h2, h3⟩ := ih _ acc K h
        refine ⟨k', acc', h1, fun Ct hb hk => h2 Ct hb fun f us hs u hu hm => ?_, h3⟩
        have hx : Mem (Nat.lor k x.2) (cone G m f u) := by
          rw [Mem, testBit_xor', (hw' x (by simp)).2, Bool.xor_false] at hm
          exact hm
        have hv'' : KO G v m g (S :: C) x.2 := fun f us hs u hu => hv' f us hs u hu
        exact (mem_lor.mp hx).elim (hk f us hs u hu) (hv''.below hb f us hs u hu)
      | x :: y :: l, hv', hw', h =>
        obtain ⟨k', acc', h1, h2, h3⟩ := ih k ((x :: y :: l) :: acc) K h
        refine ⟨k', acc', h1, h2, fun ha => h3 fun t ht => ?_⟩
        rcases List.mem_cons.mp ht with rfl | ht
        exacts [⟨hv', hw'⟩, ha t ht]

lemma stepW_ok {C : List ℕ} {S : ℕ} (ts : List (List WS)) (h : FO G v m g C ts) :
    StepOK G v m g (S :: C) (stepW (zof S) ts) := by
  induction ts with
  | nil => exact fun k acc K h => ⟨k, acc, h, fun _ _ h => h, id⟩
  | cons t ts ih =>
    intro k acc K hK
    obtain ⟨h1, h2⟩ := h t List.mem_cons_self
    obtain ⟨k1, a1, h3, h4, h5⟩ := resW_ok (S := S) t [] h1 h2 k acc _ hK
    obtain ⟨k2, a2, h6, h7, h8⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) k1 a1 K h3
    exact ⟨k2, a2, h6, fun Ct hb h => h7 Ct hb (h4 Ct hb h), h8 ∘ h5⟩

lemma stepB'_cons {α : Type} (Z Zr H : ℕ) (b : ℕ × List (List WS)) (bs : Fs) :
    (stepB' Z Zr H (b :: bs) : Stp α) = Nat.rec (stepB' Z Zr H bs)
      (fun _ _ k acc K => stepW Z b.2 k acc fun k acc => stepB' Z Zr H bs k acc K)
      (Nat.land (Nat.sub H (Nat.land Zr b.1)) H) := rfl

lemma stepB'_ok {C : List ℕ} {S : ℕ} (Zr H : ℕ) (bs : Fs) (h : ∀ b ∈ bs, FO G v m g C b.2) :
    StepOK G v m g (S :: C) (stepB' (zof S) Zr H bs) := by
  induction bs with
  | nil => exact fun k acc K h => ⟨k, acc, h, fun _ _ h => h, id⟩
  | cons b bs ih =>
    intro k acc K hK
    have ih := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [stepB'_cons] at hK
    generalize Nat.land (Nat.sub H (Nat.land Zr b.1)) H = M at hK
    cases M with
    | zero => exact ih k acc K hK
    | succ n =>
      obtain ⟨k1, a1, h3, h4, h5⟩ := stepW_ok (S := S) b.2 (h b List.mem_cons_self) k acc _ hK
      obtain ⟨k2, a2, h6, h7, h8⟩ := ih k1 a1 K h3
      exact ⟨k2, a2, h6, fun Ct hb h => h7 Ct hb (h4 Ct hb h), h8 ∘ h5⟩

lemma stepB_ok {C : List ℕ} {S : ℕ} (bs : Fs) (h : ∀ b ∈ bs, FO G v m g C b.2) :
    StepOK G v m g (S :: C) (stepB (zof S) bs) := by
  have e : ∀ (A B : ℕ), (force A fun Zr => force B fun H => stepB' (zof S) Zr H bs : Stp Bool) =
      stepB' (zof S) A B bs := fun A B => by rw [force_eq, force_eq]
  unfold stepB
  rw [e]
  exact stepB'_ok _ _ bs h

lemma bundle_ok {C : List ℕ} {K : Fs → Bool} (ts : List (List WS)) (h : FO G v m g C ts) :
    ∀ W n cur acc, FO G v m g C cur → (∀ b ∈ acc, FO G v m g C b.2) → bundle ts W n cur acc K = true →
      ∃ bs, K bs = true ∧ ∀ b ∈ bs, FO G v m g C b.2 := by
  induction ts with
  | nil =>
    intro W n cur acc hc ha hK
    refine ⟨(W, cur) :: acc, hK, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    exacts [hc, ha b hb]
  | cons t ts ih =>
    have ih := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    have ht : FO G v m g C [t] := fun x hx => by
      rw [List.mem_singleton] at hx; subst hx; exact h _ List.mem_cons_self
    intro W n cur acc hc ha hK
    have fold : ∀ (F : ℕ → ℕ → Bool) (l : List WS) (V n : ℕ),
        (List.rec F (fun s _ ih2 V v =>
          force (Nat.land (Nat.add (Nat.shiftLeft V 48) s.1) (Nat.sub (Nat.pow 2 384) 1)) fun V' =>
          force (Nat.succ v) (ih2 V')) l : ℕ → ℕ → Bool) V n = true → ∃ V' n', F V' n' = true := by
      intro F l
      induction l with
      | nil => exact fun V n h => ⟨V, n, h⟩
      | cons s l ihl =>
        intro V n h
        change force _ (fun V' => force _ _) = true at h
        rw [force_eq, force_eq] at h
        exact ihl _ _ h
    obtain ⟨V, n', h1⟩ := fold _ t W n hK
    rw [brec_eq] at h1
    split_ifs at h1
    · obtain ⟨V', n'', h2⟩ := fold _ t _ _ h1
      refine ih V' n'' [t] ((W, cur) :: acc) ht (fun b hb => ?_) h2
      rcases List.mem_cons.mp hb with rfl | hb
      exacts [hc, ha b hb]
    · refine ih V n' (t :: cur) acc (fun x hx => ?_) ha h1
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [h _ List.mem_cons_self, hc x hx]

variable (G v m g) in
def MOK (U : ℕ → ℕ → List ℕ) : Memo → Prop
  | .nil => True
  | .leaf a b k r => KO G v m g (U a b) k ∧ FO G v m g (U a b) r
  | .node l r => MOK U l ∧ MOK U r

lemma look_sound {U : ℕ → ℕ → List ℕ} {a b : ℕ} {K : ℕ → List (List WS) → Bool} {no : Bool} (T : Memo) :
    ∀ x, MOK G v m g U T → look a b T x K no = true →
      no = true ∨ ∃ k r, (KO G v m g (U a b) k ∧ FO G v m g (U a b) r) ∧ K k r = true := by
  induction T with
  | nil => exact fun _ _ h => Or.inl h
  | leaf a' b' k r =>
    intro x hT h
    rw [show look a b (.leaf a' b' k r) x K no = Bool.rec no (Bool.rec no (K k r) (Nat.beq b' b))
      (Nat.beq a' a) from rfl, brec_eq, brec_eq] at h
    split_ifs at h with h1 h2
    · obtain rfl := Nat.eq_of_beq_eq_true h1
      obtain rfl := Nat.eq_of_beq_eq_true h2
      exact Or.inr ⟨k, r, hT, h⟩
    all_goals exact Or.inl h
  | node l r ihl ihr =>
    intro x hT h
    rw [show look a b (.node l r) x K no = force (Nat.div x 2) fun x' =>
      Bool.rec (look a b l x' K no) (look a b r x' K no) (tb x 0) from rfl, force_eq, brec_eq] at h
    split_ifs at h
    exacts [ihr _ hT.2 h, ihl _ hT.1 h]

lemma ins_sound {U : ℕ → ℕ → List ℕ} {a b k : ℕ} {r : List (List WS)}
    (hL : KO G v m g (U a b) k ∧ FO G v m g (U a b) r) (d : ℕ) : ∀ x T (K : Memo → Bool),
    MOK G v m g U T → ins a b k r d x T K = true → ∃ T', MOK G v m g U T' ∧ K T' = true := by
  induction d with
  | zero => exact fun x T K _ h => ⟨.leaf a b k r, hL, h⟩
  | succ d ih =>
    intro x T K hT h
    have e : ins a b k r (d + 1) x T K = force (Nat.div x 2) fun x' => Memo.rec
      (Bool.rec (ins a b k r d x' .nil fun a => K (.node a .nil))
        (ins a b k r d x' .nil fun a => K (.node .nil a)) (tb x 0))
      (fun _ _ _ _ => K T)
      (fun l q _ _ => Bool.rec (ins a b k r d x' l fun a => K (.node a q))
        (ins a b k r d x' q fun a => K (.node l a)) (tb x 0)) T := rfl
    rw [e, force_eq] at h
    cases T with
    | nil =>
      simp only [brec_eq] at h
      split_ifs at h
      · obtain ⟨a, h1, h2⟩ := ih _ .nil _ trivial h
        refine ⟨.node .nil a, ?_, h2⟩
        exact ⟨trivial, h1⟩
      · obtain ⟨a, h1, h2⟩ := ih _ .nil _ trivial h
        refine ⟨.node a .nil, ?_, h2⟩
        exact ⟨h1, trivial⟩
    | leaf a' b' k' r' => exact ⟨.leaf a' b' k' r', hT, h⟩
    | node l q =>
      simp only [brec_eq] at h
      split_ifs at h
      · obtain ⟨a, h1, h2⟩ := ih _ q _ hT.2 h
        refine ⟨.node l a, ?_, h2⟩
        exact ⟨hT.1, h1⟩
      · obtain ⟨a, h1, h2⟩ := ih _ l _ hT.1 h
        refine ⟨.node a q, ?_, h2⟩
        exact ⟨h1, hT.2⟩

lemma KO.zero {C : List ℕ} : KO G v m g C 0 := fun f us _ u _ h => by simp [Mem] at h

lemma fetch_sound {U : ℕ → ℕ → List ℕ} {n a b x : ℕ} {st : Stp Bool} (hs : StepOK G v m g (U a b) st)
    {T : Memo} (hT : MOK G v m g U T) {K : ℕ → List (List WS) → Memo → Bool}
    (h : fetch n a b x st T K = true) : ∃ k r T', (KO G v m g (U a b) k ∧ FO G v m g (U a b) r) ∧
      MOK G v m g U T' ∧ K k r T' = true := by
  rcases look_sound T x hT h with h | ⟨k, r, h1, h2⟩
  · obtain ⟨k, r, h1, h2, h3⟩ := hs 0 [] _ h
    have hL := And.intro (h2 _ (fun f us hs => ⟨us, hs, subset_rfl⟩) KO.zero) (h3 (by intro t ht; simp at ht))
    obtain ⟨T', h4, h5⟩ := ins_sound hL n x T _ hT h1
    exact ⟨k, r, T', hL, h4, h5⟩
  · exact ⟨k, r, T, h1, hT, h2⟩

lemma sub_sound {Ct : List ℕ} (L : List ℕ) : ∀ (U : List ℕ) r k (K : ℕ → Bool), FO G v m g U r →
    (L ++ U).Subperm Ct → KO G v m g Ct k → sub L r k K = true →
      ∃ k', K k' = true ∧ KO G v m g Ct k' := by
  induction L with
  | nil => exact fun U r k K _ _ hk h => ⟨k, h, hk⟩
  | cons o L ih =>
    intro U r k K hr hU hk h
    cases r with
    | nil => exact ⟨k, h, hk⟩
    | cons t ts =>
      have hU' : (L ++ o :: U).Subperm Ct := List.perm_middle.subperm.trans hU
      have hoU : (o :: U).Subperm Ct := ((List.sublist_append_right L (o :: U)).subperm).trans hU'
      obtain ⟨k1, h1, h2⟩ := ih U (t :: ts) k
        (fun k => force (zof o) fun Z => stepW Z (t :: ts) k [] fun k' r' => sub L r' k' K) hr
        (((List.sublist_cons_self o (L ++ U)).subperm).trans hU) hk h
      rw [force_eq] at h1
      obtain ⟨k2, r2, h3, h4, h5⟩ := stepW_ok (S := o) (t :: ts) hr k1 [] _ h1
      exact ih (o :: U) r2 k2 K (h5 (by intro t ht; simp at ht)) hU' (h4 Ct (below_of_subperm hoU) h2) h3

def two (a b : ℕ) : List ℕ := [a, b]

lemma olds_sound {S : ℕ} {r : List (List WS)} (hr : FO G v m g [S] r) {Ct : List ℕ} (C : List ℕ) :
    ∀ k T (K : ℕ → Memo → Bool), (C ++ [S]).Subperm Ct → KO G v m g Ct k → MOK G v m g two T →
      olds S r C k T K = true → ∃ k' T', K k' T' = true ∧ KO G v m g Ct k' ∧ MOK G v m g two T' := by
  induction C with
  | nil => exact fun k T K _ hk hT h => ⟨k, T, h, hk, hT⟩
  | cons o L ih =>
    intro k T K hC hk hT h
    rw [show olds S r (o :: L) k T K = force (zof o) fun Z =>
      fetch 28 o S (Nat.add S (Nat.mul 16384 o)) (stepW Z r) T fun k2 r2 T' =>
        force (Nat.xor (Nat.lor k k2) (Nat.mod (Nat.add S (Nat.mul 16384 o)) E64)) fun k' =>
          sub L r2 k' fun k'' => olds S r L k'' T' K from rfl, force_eq] at h
    obtain ⟨k2, r2, T', ⟨h1, h2⟩, h3, h4⟩ := fetch_sound (U := two) (a := o) (b := S) (stepW_ok r hr) hT h
    rw [force_eq] at h4
    have hC' : (L ++ [o, S]).Subperm Ct := List.perm_middle.subperm.trans hC
    have hoS : [o, S].Subperm Ct := ((List.sublist_append_right L [o, S]).subperm).trans hC'
    obtain ⟨k3, h5, h6⟩ := sub_sound L [o, S] r2 _ _ h2 hC' (fun f us hs u hu hm =>
      (hk.lor (h1.below (below_of_subperm hoS))) f us hs u hu (mem_tag.mp hm)) h4
    exact ih k3 T' K (((List.sublist_cons_self o (L ++ [S])).subperm).trans hC) h6 h3 h5

variable (g m) in
def TWC (C : List ℕ) (tw : List Tw) : Prop :=
  ∀ t ∈ tw, TwW g m t ∧ ∀ S ∈ C, S.testBit t.1 = S.testBit t.2.1

lemma land_shr_one (S a : ℕ) : Nat.land (Nat.shiftRight S a) 1 = (S.testBit a).toNat := by
  rw [show Nat.land (Nat.shiftRight S a) 1 = (S >>> a) &&& 1 from rfl, Nat.and_one_is_mod,
    Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (S / 2 ^ a) with h | h <;> simp [h]

lemma twF_sound {S : ℕ} {C : List ℕ} {K : List Tw → Bool} (tw : List Tw) (h : TWC m g C tw) :
    ∀ acc, TWC m g (S :: C) acc → twF S tw acc K = true → ∃ tw', K tw' = true ∧ TWC m g (S :: C) tw' := by
  induction tw with
  | nil => exact fun acc ha hK => ⟨acc, hK, ha⟩
  | cons t tw ih =>
    intro acc ha hK
    have ih := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    rw [show twF S (t :: tw) acc K = Bool.rec (twF S tw acc K) (twF S tw (t :: acc) K)
      (Nat.beq (Nat.land (Nat.shiftRight S t.1) 1) (Nat.land (Nat.shiftRight S t.2.1) 1)) from rfl,
      brec_eq] at hK
    split_ifs at hK with hb
    · refine ih _ (fun t' ht' => ?_) hK
      rcases List.mem_cons.mp ht' with rfl | ht'
      · refine ⟨(h _ List.mem_cons_self).1, fun S' hS' => ?_⟩
        rcases List.mem_cons.mp hS' with rfl | hS'
        · have := Nat.eq_of_beq_eq_true hb
          rw [land_shr_one, land_shr_one] at this
          revert this
          cases S'.testBit t'.1 <;> cases S'.testBit t'.2.1 <;> simp
        · exact (h _ List.mem_cons_self).2 S' hS'
      · exact ha t' ht'
    · exact ih _ ha hK

lemma Sel.swap {f : ℕ → Fin 19} {us : List (Fin 19)} {C : List ℕ} (hs : Sel G v m g f us C)
    (hsym : ∀ i < m, ∀ j < m, (nth g i).testBit j = (nth g j).testBit i) {a b : ℕ} (hab : a < b) (hb : b < m)
    (hr : nth g a = nth g b) (hC : ∀ S ∈ C, S.testBit a = S.testBit b) :
    Sel G v m g (f ∘ Equiv.swap a b) us C ∧
      ∀ u, SwR a b (cone G m f u) (cone G m (f ∘ Equiv.swap a b) u) := by
  have hm : ∀ i < m, Equiv.swap a b i < m := by
    intro i hi
    by_cases h1 : i = a
    · subst h1; rw [Equiv.swap_apply_left]; exact hb
    · by_cases h2 : i = b
      · subst h2; rw [Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi
  have hsw : ∀ u, SwR a b (cone G m f u) (cone G m (f ∘ Equiv.swap a b) u) := by
    intro u i
    rw [Bool.eq_iff_iff, testBit_cone, testBit_cone]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hm i h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by have := hm _ h1; rwa [Equiv.swap_apply_self] at this, h2⟩
  have hrow : ∀ i < m, nth g (Equiv.swap a b i) = nth g i := by
    intro i _
    by_cases h1 : i = a
    · subst h1; rw [Equiv.swap_apply_left, hr]
    · by_cases h2 : i = b
      · subst h2; rw [Equiv.swap_apply_right, hr]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, hs.nodup, hs.adj, ?_⟩, hsw⟩
  · intro i hi j hj h
    exact (Equiv.swap a b).injective (hs.cfg.inj _ (hm i hi) _ (hm j hj) h)
  · intro i hi j hj hij h
    refine hs.cfg.nadj _ (hm i hi) _ (hm j hj) (fun h => hij ((Equiv.swap a b).injective h)) ?_
    rw [hrow i hi, hsym _ hi _ (hm j hj), hrow j hj, hsym _ hj _ hi]
    exact h
  · exact fun i hi => hs.cfg.ne _ (hm i hi)
  · exact fun i hi => hs.cfg.nv _ (hm i hi)
  · intro x h1 h2
    obtain ⟨i, hi, rfl⟩ := hs.cfg.surj x h1 h2
    exact ⟨Equiv.swap a b i, hm i hi, by simp⟩
  · rw [← hs.cones]
    refine List.map_congr_left fun u hu => Nat.eq_of_testBit_eq fun i => ?_
    rw [hsw u i]
    have hu' : cone G m f u ∈ C := by rw [← hs.cones]; exact List.mem_map_of_mem hu
    by_cases h1 : i = a
    · subst h1; rw [Equiv.swap_apply_left, hC _ hu']
    · by_cases h2 : i = b
      · subst h2; rw [Equiv.swap_apply_right, hC _ hu']
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

def Sym (m : ℕ) (g : List ℕ) : Prop := ∀ i < m, ∀ j < m, (nth g i).testBit j = (nth g j).testBit i

lemma KO.clos (hsym : Sym m g) {C : List ℕ} {tw : List Tw} (ht : TWC m g C tw) {K : ℕ}
    (h : KO G v m g C K) : KO G v m g C (clos tw K) := by
  intro f us hs u hu hc
  refine clos_sound (B := fun S => ∀ f us, Sel G v m g f us C → ∀ u ∈ rest G v us, cone G m f u ≠ S)
    tw (fun t h => (ht t h).1) ?_ K ?_ _ (cone_lt G m f u) hc f us hs u hu rfl
  · intro t h1 S S' _ _ hsw hB f us hs u hu he
    obtain ⟨h2, h3⟩ := hs.swap hsym (ht t h1).1.ab (ht t h1).1.bm (ht t h1).1.row (ht t h1).2
    refine hB _ us h2 u hu (Nat.eq_of_testBit_eq fun i => ?_)
    rw [h3 u i, he, hsw, Equiv.swap_apply_self]
  · exact fun S _ hS f us hs u hu he => h f us hs u hu (he ▸ hS)

lemma mem_orb {tw : List Tw} {C : List ℕ} (ht : TWC m g C tw) {S : ℕ} {B : ℕ → Prop}
    (hB : ∀ t ∈ tw, ∀ S S', S < 2 ^ m → S' < 2 ^ m → SwR t.1 t.2.1 S S' → B S → B S') (h : B S) :
    ∀ S' < 2 ^ m, Mem (orb tw S) S' → B S' := by
  refine clos_sound tw (fun t h => (ht t h).1) hB _ fun S' _ hS' => ?_
  rw [testBit_lor, testBit_low, Bool.or_false, testBit_pow2, decide_eq_true_eq] at hS'
  obtain rfl : S = S' := by have : S + 64 = S' + 64 := hS'; omega
  exact h

lemma testBit_aU (x : ℕ) (C : List ℕ) : ∀ a i, (aU x C a).testBit i = true →
    a.testBit i = true ∨ ∃ S ∈ C, S.testBit x = true ∧ S.testBit i = true := by
  induction C with
  | nil => exact fun a i h => Or.inl h
  | cons S C ih =>
    intro a i h
    rw [show aU x (S :: C) a = Bool.rec (aU x C a) (aU x C (Nat.lor a S)) (tb S x) from rfl, brec_eq,
      tb_eq] at h
    split_ifs at h with h1
    · rcases ih _ i h with h2 | ⟨T, h2, h3⟩
      · rw [testBit_lor, Bool.or_eq_true] at h2
        rcases h2 with h2 | h2
        exacts [Or.inl h2, Or.inr ⟨S, List.mem_cons_self, h1, h2⟩]
      · exact Or.inr ⟨T, List.mem_cons_of_mem _ h2, h3⟩
    · rcases ih _ i h with h2 | ⟨T, h2, h3⟩
      exacts [Or.inl h2, Or.inr ⟨T, List.mem_cons_of_mem _ h2, h3⟩]

lemma cnt_eq (p : ℕ → Bool) (n : ℕ) : cnt p n = ((Finset.range n).filter fun i => p i = true).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show cnt p (n + 1) = Bool.rec (cnt p n) (Nat.succ (cnt p n)) (p n) from rfl, brec_eq,
      Finset.range_add_one, Finset.filter_insert]
    split_ifs <;> simp [ih]

lemma cP_cons (x S : ℕ) (C : List ℕ) :
    cP x (S :: C) = Bool.rec (cP x C) (Nat.succ (cP x C)) (tb S x) := rfl

lemma degB_eq {α : Type} (x : ℕ) (C : List ℕ) (K : ℕ → α) : degB g m x C K = K (dB g m x C) := by
  have key : ∀ (C : List ℕ) a b (K : ℕ → ℕ → α), around x C a b K = K (aU x C a) (b + cP x C) := by
    intro C
    induction C with
    | nil => exact fun a b K => rfl
    | cons S C ih =>
      intro a b K
      rw [show around x (S :: C) a b K = Bool.rec (around x C a b K) (force (Nat.lor a S) fun a' =>
        force (Nat.succ b) fun b' => around x C a' b' K) (tb S x) from rfl,
        show aU x (S :: C) a = Bool.rec (aU x C a) (aU x C (Nat.lor a S)) (tb S x) from rfl, cP_cons,
        force_eq, force_eq, ih, ih]
      cases tb S x
      · rfl
      · change K _ (Nat.succ b + cP x C) = K _ (b + Nat.succ (cP x C))
        rw [Nat.succ_add_eq_add_succ]
  rw [degB, key, force_eq, force_eq, Nat.zero_add]; rfl

lemma dB_eq (x : ℕ) (C : List ℕ) : dB g m x C =
    cnt (tb (minus (nth g x) (aU x C 0))) m + C.countP fun S => S.testBit x := by
  have : ∀ C : List ℕ, cP x C = C.countP fun S => S.testBit x := by
    intro C
    induction C with
    | nil => rfl
    | cons S C ih =>
      rw [List.countP_cons, ← ih, ← tb_eq, cP_cons]
      cases tb S x <;> rfl
  rw [← this]; rfl

lemma deg_le (tri : Tri G) {f : ℕ → Fin 19} {us : List (Fin 19)} {C : List ℕ} (hs : Sel G v m g f us C)
    {x : ℕ} (hx : x < m) : G.degree (f x) ≤
      dB g m x C + ((rest G v us).filter fun u => (cone G m f u).testBit x = true).card := by
  let A : Finset (Fin 19) := ((Finset.range m).filter fun i =>
    tb (minus (nth g x) (aU x C 0)) i = true).image f
  let B : Finset (Fin 19) := us.toFinset.filter fun u => (cone G m f u).testBit x = true
  let D : Finset (Fin 19) := (rest G v us).filter fun u => (cone G m f u).testBit x = true
  have hsub : G.neighborFinset (f x) ⊆ A ∪ B ∪ D := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    by_cases hv : G.Adj v y
    · have hc : (cone G m f y).testBit x = true := testBit_cone.mpr ⟨hx, hy.symm⟩
      by_cases hu : y ∈ us
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [B, hu, hc]))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_rest.mpr ⟨hv, hu⟩, hc⟩)
    · have hne : y ≠ v := by rintro rfl; exact hs.cfg.nv x hx hy.symm
      obtain ⟨j, hj, rfl⟩ := hs.cfg.surj y hne hv
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, ?_, rfl⟩))
      rw [Finset.mem_filter, Finset.mem_range, tb_eq, testBit_minus]
      have hxj : x ≠ j := by rintro rfl; exact G.irrefl hy
      refine ⟨hj, ?_⟩
      have h1 : (nth g x).testBit j = true := by
        by_contra h
        exact hs.cfg.nadj x hx j hj hxj (by simpa using h) hy
      have h2 : (aU x C 0).testBit j = false := by
        by_contra h
        rcases testBit_aU x C 0 j (by simpa using h) with h | ⟨S, h3, h4, h5⟩
        · simp at h
        · rw [← hs.cones, List.mem_map] at h3
          obtain ⟨u, -, rfl⟩ := h3
          exact tri u _ _ (testBit_cone.mp h4).2 (testBit_cone.mp h5).2 hy
      rw [h1, h2]; rfl
  have h1 : A.card ≤ cnt (tb (minus (nth g x) (aU x C 0))) m := by
    rw [cnt_eq]; exact Finset.card_image_le
  have h2 : B.card = C.countP fun S => S.testBit x := by
    rw [← hs.cones, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hs.nodup.filter _), List.toFinset_filter]
    rfl
  have h3 := Finset.card_le_card hsub
  have h4 := Finset.card_union_le (A ∪ B) D
  have h5 := Finset.card_union_le A B
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h3
  rw [dB_eq]
  change _ ≤ _ + D.card
  omega

variable (G v m g) in
def Cl (k : ℕ) (C : List ℕ) (c : ℕ) : Prop := ∀ f us, Sel G v m g f us C → (rest G v us).card = k →
  (∀ u ∈ rest G v us, Mem c (cone G m f u)) → False

def one (a _ : ℕ) : List ℕ := [a]

variable (G v m g) in
def Nice (T T2 : Memo) : Prop := MOK G v m g one T ∧ MOK G v m g two T2

variable (G v m g) in
def NdOK (k : ℕ) (nd : Nd) : Prop := ∀ C tw kl c D T T2 (K : Cont), nd C tw kl c D T T2 K = true →
  TWC m g C tw → KO G v m g C kl → Nice G v m g T T2 →
  Cl G v m g k C c ∧ ∃ D' T' T2', Nice G v m g T' T2' ∧ K D' T' T2' = true

variable (G v m g) in
def ChOK (k : ℕ) (C : List ℕ) (rc : ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool) : Prop :=
  ∀ S c D T T2 (K : Cont), Nice G v m g T T2 → rc S c D T T2 K = true →
    Cl G v m g k (S :: C) c ∧ ∃ D' T' T2', Nice G v m g T' T2' ∧ K D' T' T2' = true

lemma child_sound {k : ℕ} {nd : Nd} (hnd : NdOK G v m g k nd) {fs : Fs} (hf : ∀ b ∈ fs, FO G v m g [] b.2)
    {C : List ℕ} {tw : List Tw} (htw : TWC m g C tw) : ChOK G v m g k C (child m fs nd C tw) := by
  intro S c D T T2 K hT h
  rw [child, force_eq] at h
  obtain ⟨k0, r, T', ⟨h1, h2⟩, h3, h4⟩ := fetch_sound (U := one) (a := S) (b := 0) (stepB_ok fs hf) hT.1 h
  have hp : (C ++ [S]).Subperm (S :: C) := (List.perm_append_comm (l₁ := C) (l₂ := [S])).subperm
  have hS : [S].Subperm (S :: C) := ((List.sublist_append_right C [S]).subperm).trans hp
  obtain ⟨kl', T2', h5, h6, h7⟩ := olds_sound (S := S) h2 C k0 T2 _ hp
    (h1.below (below_of_subperm hS)) hT.2 h4
  obtain ⟨tw', h8, h9⟩ := twF_sound tw htw [] (by intro t ht; simp at ht) h5
  exact hnd _ _ _ _ _ _ _ _ h8 h9 h6 ⟨h3, h7⟩

lemma Cl.imp {k : ℕ} {C : List ℕ} {S c : ℕ} (h : Cl G v m g k (S :: C) c) {f : ℕ → Fin 19}
    {us : List (Fin 19)} (hs : Sel G v m g f us C) (hc : (rest G v us).card = k + 1)
    (hcc : ∀ u ∈ rest G v us, Mem c (cone G m f u)) : ∀ u ∈ rest G v us, cone G m f u ≠ S := by
  intro u hu he
  refine h f (u :: us) ⟨hs.cfg, List.nodup_cons.mpr ⟨(mem_rest.mp hu).2, hs.nodup⟩, ?_, ?_⟩ ?_ ?_
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    exacts [(mem_rest.mp hu).1, hs.adj w hw]
  · rw [List.map_cons, hs.cones, he]
  · rw [rest_cons, Finset.card_erase_of_mem hu, hc]; rfl
  · intro w hw
    rw [rest_cons] at hw
    exact hcc w (Finset.mem_of_mem_erase hw)

lemma empty_td {td S : ℕ} (h : Nat.ble td 18446744073709551615 = true) : ¬ Mem td S := by
  intro hm
  have h1 : 2 ^ (S + 64) ≤ td := Nat.ge_two_pow_of_testBit hm
  have h2 : 2 ^ 64 ≤ 2 ^ (S + 64) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : td ≤ 18446744073709551615 := Nat.ble_eq.mp h
  norm_num at h2
  omega

lemma loop_sound (hsym : Sym m g) {k : ℕ} {C : List ℕ} {tw : List Tw} (ht : TWC m g C tw)
    {rc : ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool} {K : Cont} (hrc : ChOK G v m g k C rc) (n : ℕ) :
    ∀ td c D T T2, Nice G v m g T T2 → loop tw rc K n td c D T T2 = true →
      (∀ f us, Sel G v m g f us C → (rest G v us).card = k + 1 →
        (∀ u ∈ rest G v us, Mem c (cone G m f u)) → ∀ u ∈ rest G v us, ¬ Mem td (cone G m f u)) ∧
      ∃ D' T' T2', Nice G v m g T' T2' ∧ K D' T' T2' = true := by
  induction n with
  | zero => intro td c D T T2 _ h; exact absurd h Bool.false_ne_true
  | succ n ih =>
    intro td c D T T2 hT h
    rw [show loop tw rc K (n + 1) td c D T T2 = Bool.rec
      (force (top td) fun S => rc S c D T T2 fun D' T' T2' =>
        Bool.rec false (force (orb tw S) fun O => force (minus td O) fun td' =>
          force (minus c O) fun c' => loop tw rc K n td' c' D' T' T2') (Nat.beq (clos tw c) c))
      (K D T T2) (Nat.ble td 18446744073709551615) from rfl, brec_eq] at h
    split_ifs at h with h0
    · exact ⟨fun _ _ _ _ _ _ _ => empty_td h0, D, T, T2, hT, h⟩
    rw [force_eq] at h
    generalize top td = S at h
    obtain ⟨h1, D1, T1, T21, hT1, h2⟩ := hrc S c D T T2 _ hT h
    rw [brec_true] at h2
    simp only [force_eq] at h2
    obtain ⟨hinv, h2⟩ := h2
    have hinv := Nat.eq_of_beq_eq_true hinv
    obtain ⟨h3, h4⟩ := ih _ _ _ _ _ hT1 h2
    refine ⟨?_, h4⟩
    have hO : ∀ f us, Sel G v m g f us C → (rest G v us).card = k + 1 →
        (∀ u ∈ rest G v us, Mem c (cone G m f u)) →
        ∀ u ∈ rest G v us, ¬ Mem (orb tw S) (cone G m f u) := by
      intro f us hs hc hcc u hu hO
      refine mem_orb (B := fun S => ∀ f us, Sel G v m g f us C → (rest G v us).card = k + 1 →
        (∀ u ∈ rest G v us, Mem c (cone G m f u)) → ∀ u ∈ rest G v us, cone G m f u ≠ S)
        ht ?_ (fun f us hs hc hcc => h1.imp hs hc hcc) _ (cone_lt G m f u) hO f us hs hc hcc u hu rfl
      intro t h1 S S' _ _ hsw hB f us hs hc hcc u hu he
      obtain ⟨h2, h3⟩ := hs.swap hsym (ht t h1).1.ab (ht t h1).1.bm (ht t h1).1.row (ht t h1).2
      refine hB _ us h2 hc (fun w hw => ?_) u hu (Nat.eq_of_testBit_eq fun i => ?_)
      · rw [← hinv]
        exact clos_complete tw (fun t h => (ht t h).1) c _ _ (cone_lt G m f w) (cone_lt _ _ _ _)
          ⟨t, h1, h3 w⟩ (hcc w hw)
      · rw [h3 u i, he, hsw, Equiv.swap_apply_self]
    intro f us hs hc hcc u hu hm
    exact h3 f us hs hc (fun w hw => mem_minus.mpr ⟨hcc w hw, hO f us hs hc hcc w hw⟩) u hu
      (mem_minus.mpr ⟨hm, hO f us hs hc hcc u hu⟩)

lemma node_sound (tri : Tri G) (hsym : Sym m g) {d : ℕ} (hd : ∀ x, d ≤ G.degree x) {vs : List ℕ}
    (hvs : ∀ x < m, ∀ S < 2 ^ m, S.testBit x = true → Mem (nth vs x) S) {fs : Fs}
    (hf : ∀ b ∈ fs, FO G v m g [] b.2) (k : ℕ) : NdOK G v m g k (node g m d vs fs k) := by
  induction k with
  | zero => intro C tw kl c D T T2 K h; exact absurd h Bool.false_ne_true
  | succ k ih =>
    intro C tw kl c D T T2 K h htw hkl hT
    rw [show node g m d vs fs (k + 1) C tw kl c D T T2 K =
      Bool.rec (force (Nat.mod D (Nat.succ m)) fun x => force (Nat.div D (Nat.succ m)) fun D' =>
      degB g m x C fun b =>
      Bool.rec (K D' T T2)
        (Bool.rec false
          (force (clos tw kl) fun kl' => force (Nat.xor (minus c kl') (Nat.mod D' E64)) fun c' =>
           force (Bool.rec c' (Nat.land c' (nth vs x)) (Nat.ble (Nat.succ x) m)) fun td =>
            loop tw (child m fs (node g m d vs fs k) C tw) K 5000 td c' D' T T2)
          (Bool.rec true (Nat.ble (Nat.succ b) d) (Nat.ble (Nat.succ x) m)))
        (Bool.rec true (Nat.ble d (Nat.add b (Nat.succ k))) (Nat.ble (Nat.succ x) m)))
        false (Nat.beq D 1) from rfl, brec_eq] at h
    split_ifs at h
    rw [force_eq, force_eq, degB_eq] at h
    generalize Nat.mod D (Nat.succ m) = x at h
    generalize Nat.div D (Nat.succ m) = D' at h
    simp only [brec_eq, force_eq] at h
    have hloop := fun td h => loop_sound (G := G) (v := v) (K := K) hsym htw (child_sound ih hf htw) 5000 td
      (Nat.xor (minus c (clos tw kl)) (Nat.mod D' E64)) D' T T2 hT h
    have hcc' : ∀ f us, Sel G v m g f us C → (∀ u ∈ rest G v us, Mem c (cone G m f u)) →
        ∀ w ∈ rest G v us, Mem (Nat.xor (minus c (clos tw kl)) (Nat.mod D' E64)) (cone G m f w) :=
      fun f us hs hcc w hw => mem_tag.mpr (mem_minus.mpr ⟨hcc w hw, (hkl.clos hsym htw) f us hs w hw⟩)
    by_cases hxb : Nat.ble (Nat.succ x) m = true
    swap
    · simp only [if_neg hxb, if_true] at h
      obtain ⟨h4, h5⟩ := hloop _ h
      refine ⟨fun f us hs hc hcc => ?_, h5⟩
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (rest G v us).card by omega)
      exact h4 f us hs hc (hcc' f us hs hcc) u hu (hcc' f us hs hcc u hu)
    simp only [if_pos hxb] at h
    have hx : x < m := Nat.ble_eq.mp hxb
    by_cases h2 : Nat.ble d (Nat.add (dB g m x C) (Nat.succ k)) = true
    swap
    · -- the degree of vertex `x` is too small
      rw [if_neg h2] at h
      refine ⟨fun f us hs hc _ => ?_, D', T, T2, hT, h⟩
      have h4 := (hd (f x)).trans (deg_le tri hs hx)
      have h5 := Finset.card_filter_le (rest G v us) fun u => (cone G m f u).testBit x = true
      have h6 : ¬ d ≤ dB g m x C + (k + 1) := fun h => h2 (Nat.ble_eq.mpr h)
      omega
    rw [if_pos h2] at h
    by_cases h3 : Nat.ble (Nat.succ (dB g m x C)) d = true
    swap
    · rw [if_neg h3] at h
      exact absurd h Bool.false_ne_true
    rw [if_pos h3] at h
    obtain ⟨h4, h5⟩ := hloop _ h
    refine ⟨fun f us hs hc hcc => ?_, h5⟩
    have hlt : dB g m x C + 1 ≤ d := Nat.ble_eq.mp h3
    have h6 := (hd (f x)).trans (deg_le tri hs hx)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < ((rest G v us).filter fun u =>
      (cone G m f u).testBit x = true).card by omega)
    rw [Finset.mem_filter] at hu
    exact h4 f us hs hc (hcc' f us hs hcc) u hu.1
      (mem_land.mpr ⟨hcc' f us hs hcc u hu.1, hvs x hx _ (cone_lt G m f u) hu.2⟩)

end

lemma allB_iff {p : ℕ → Bool} {n : ℕ} : allB p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    rw [show allB p (n + 1) = Bool.rec false (allB p n) (p n) from rfl, brec_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      exacts [h2 i h, h1]
    · exact fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩

lemma symB_sound {g : List ℕ} {m : ℕ} (h : symB g m = true) : Sym m g := by
  have key : ∀ i < m, ∀ j < i, (nth g i).testBit j = (nth g j).testBit i := by
    intro i hi j hj
    have h1 := allB_iff.mp h i hi
    rw [force_eq] at h1
    have h2 := allB_iff.mp h1 j hj
    rw [tb_eq, tb_eq] at h2
    revert h2
    cases (nth g i).testBit j <;> cases (nth g j).testBit i <;> simp
  intro i hi j hj
  rcases lt_trichotomy i j with h1 | rfl | h1
  exacts [(key j hj i h1).symm, rfl, key i hi j h1]

lemma nth_rows (m : ℕ) (n : ℕ) : ∀ (G i : ℕ), i < n →
    nth ((Nat.rec (fun _ => []) (fun _ ih G =>
      Nat.land G (Nat.sub (Nat.pow 2 m) 1) :: force (Nat.shiftRight G m) ih) n : ℕ → List ℕ) G) i =
    Nat.land (Nat.shiftRight G (m * i)) (Nat.sub (Nat.pow 2 m) 1) := by
  induction n with
  | zero => intro G i hi; omega
  | succ n ih =>
    intro G i hi
    have e : ∀ F : ℕ → List ℕ, (Nat.land G (Nat.sub (Nat.pow 2 m) 1) :: force (Nat.shiftRight G m) F) =
        Nat.land G (Nat.sub (Nat.pow 2 m) 1) :: F (Nat.shiftRight G m) := fun F => by rw [force_eq]
    refine (congrArg (fun l => nth l i) (e _)).trans ?_
    cases i with
    | zero => rfl
    | succ i =>
      refine (ih (Nat.shiftRight G m) i (by omega)).trans ?_
      congr 1
      change (G >>> m) >>> (m * i) = G >>> (m * (i + 1))
      rw [← Nat.shiftRight_add]
      congr 1; ring

lemma testBit_rows {G m i j : ℕ} (hi : i < m) (hj : j < m) :
    (nth (rowsOf G m) i).testBit j = G.testBit (m * i + j) := by
  rw [rowsOf, nth_rows m m G i hi, testBit_land, testBit_shr,
    show Nat.sub (Nat.pow 2 m) 1 = 2 ^ m - 1 from rfl, Nat.testBit_two_pow_sub_one]
  simp [hj]

def SymTR (TR : List ℕ) : Prop := TR.length = 10 ∧ ∀ i j, NA TR 10 i j → NA TR 10 j i

lemma symTR_TR0 : SymTR TR0 := by
  refine ⟨rfl, ?_⟩
  have key : ∀ i < 10, ∀ j < 10, (TR0.getD i 0).testBit j = (TR0.getD j 0).testBit i := by decide
  rintro i j ⟨h1, h2, h3, h4⟩
  exact ⟨h2, h1, h3.symm, by rw [← key i h1 j h2]; exact h4⟩

lemma symTR_TR1 : SymTR TR1 := by
  refine ⟨rfl, ?_⟩
  have key : ∀ i < 10, ∀ j < 10, (TR1.getD i 0).testBit j = (TR1.getD j 0).testBit i := by decide
  rintro i j ⟨h1, h2, h3, h4⟩
  exact ⟨h2, h1, h3.symm, by rw [← key i h1 j h2]; exact h4⟩

lemma na8 : ∀ i j, NA R8 8 i j → NA R8 8 j i := by
  have key : ∀ i < 8, R8.getD i 0 = 0 := by decide
  rintro i j ⟨h1, h2, h3, h4⟩
  exact ⟨h2, h1, h3.symm, by rw [key j h2, Nat.zero_testBit]⟩

section
variable {TR : List ℕ} {G : SimpleGraph (Fin 19)} {v : Fin 19} {m : ℕ} {g : List ℕ} {d : ℕ}

def No (G : SimpleGraph (Fin 19)) (R : List ℕ) (r : ℕ) : Prop := R.length = r ∧
  (∀ i j, NA R r i j → NA R r j i) ∧ ¬ ∃ h : ℕ → Fin 19, (∀ i < r, ∀ j < r, h i = h j → i = j) ∧
    ∀ i j, NA R r i j → ¬ G.Adj (h i) (h j)

lemma eok_fact (hG : Ctx TR G v d) {R : List ℕ} {r : ℕ} (hR : No G R r) {q : ℕ} {ps : List ℕ} {t : List Slot} (E : EOK R r true g m q ps t) :
    VT G v m g [] (t.map cv) := by
  intro f us hs
  refine cv_fact E.wf (fact_of t _ fun ws h1 h2 h3 => hR.2.2 ?_)
  have hadj : ∀ w ∈ ws, G.Adj v w := fun w hw => (mem_rest.mp (h2 w hw)).1
  obtain ⟨h, p1, p2, -⟩ := place hG.tri hR.2.1 E hs.cfg.toBase (v := v) ws (h3.length_eq.trans E.tlen) h1
    (fun _ => ⟨fun i hi => ⟨hs.cfg.ne i hi, hs.cfg.nv i hi⟩, fun u hu h => G.irrefl (h ▸ hadj u hu)⟩)
    (fun u hu i hi h => hs.cfg.nv i hi (h ▸ hadj u hu))
    (fun u hu w hw => hG.tri v u w (hadj u hu) (hadj w hw)) (fun s hs => forall₂_getD h3 s (by rw [E.tlen]; exact hs))
  exact ⟨h, p1, p2⟩

variable (G v m g) in
def Inv (k : ℕ) (ts : List (List Slot)) : Prop := KO G v m g [] k ∧ FO G v m g [] (ts.map fun t => t.map cv)

lemma facts_sound (hG : Ctx TR G v d) {R : List ℕ} {r : ℕ} (hR : No G R r) (hm : m < 20) (es : List EN) :
    ∀ k ts (K : ℕ → List (List Slot) → Bool), Inv G v m g k ts →
      facts (pats R r) r true g m es k ts K = true → ∃ k' ts', K k' ts' = true ∧ Inv G v m g k' ts' := by
  induction es with
  | nil => exact fun k ts K h h1 => ⟨k, ts, h1, h⟩
  | cons x es ih =>
    intro k ts K hI h
    rcases entry_spec (R := R) (n := r) hR.1 hm h with h | ⟨ps, t, E, h⟩
    · exact ih _ _ _ hI h
    have hF := eok_fact hG hR E
    have hw : WF m (t.map cv) := cv_wf hm.le E.wf
    match t, hF, hw, h with
    | [], _, _, h => exact ih _ _ _ hI h
    | [s], hF, hw, h =>
      change force _ (fun k' => facts (pats R r) r true g m es k' ts K) = true at h
      rw [force_eq] at h
      refine ih _ _ _ ⟨fun f us hs u hu hx => ?_, hI.2⟩ h
      exact (mem_lor.mp (mem_tag.mp hx)).elim (hI.1 f us hs u hu) (hF f us hs u hu)
    | s :: s' :: r', hF, hw, h =>
      refine ih _ _ _ ⟨hI.1, fun t ht => ?_⟩ h
      rw [List.map_cons] at ht
      rcases List.mem_cons.mp ht with rfl | ht
      exacts [⟨hF, hw⟩, hI.2 t ht]

lemma sizes_spec (i : ℕ) : (sizes i).length = 8 ∧ ∀ j < 8, ∀ S < 2 ^ i, cnt (tb S) i = j →
    (nth (sizes i) j).testBit S = true := by
  have aux : ∀ (p : ℕ) (l : List ℕ) (prev : ℕ),
      ((List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x) l :
        ℕ → List ℕ) prev).length = l.length ∧ ∀ j < l.length,
      nth ((List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x) l :
        ℕ → List ℕ) prev) j = Nat.lor (nth l j) (Nat.shiftLeft (nth (prev :: l) j) p) := by
    intro p l
    induction l with
    | nil => exact fun prev => ⟨rfl, fun j hj => by simp at hj⟩
    | cons x l ih =>
      intro prev
      obtain ⟨h1, h2⟩ := ih x
      refine ⟨by simpa using h1, fun j hj => ?_⟩
      cases j with
      | zero => rfl
      | succ j => exact h2 j (by simpa using hj)
  induction i with
  | zero =>
    refine ⟨rfl, fun j hj S hS h => ?_⟩
    obtain rfl : S = 0 := by simpa using hS
    obtain rfl : 0 = j := h
    rfl
  | succ i ih =>
    have e : sizes (i + 1) = (List.rec (fun _ => []) (fun x _ ih prev =>
        Nat.lor x (Nat.shiftLeft prev (Nat.pow 2 i)) :: ih x) (sizes i) : ℕ → List ℕ) 0 := by
      rw [show sizes (i + 1) = force (Nat.pow 2 i) fun p =>
        nfN ((List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x)
          (sizes i) : ℕ → List ℕ) 0) fun l => l from rfl, force_eq, nfN_eq]
    obtain ⟨h1, h2⟩ := aux (Nat.pow 2 i) (sizes i) 0
    rw [e]
    refine ⟨h1.trans ih.1, fun j hj S hS h => ?_⟩
    rw [h2 j (by rw [ih.1]; exact hj), testBit_lor, testBit_shl, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    rw [show cnt (tb S) (i + 1) = Bool.rec (cnt (tb S) i) (Nat.succ (cnt (tb S) i)) (tb S i) from rfl,
      brec_eq, tb_eq] at h
    by_cases hlt : S < 2 ^ i
    · rw [if_neg (by rw [Nat.testBit_lt_two_pow hlt]; simp)] at h
      exact Or.inl (ih.2 j hj S hlt h)
    · obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hlt)
      have hT : T < 2 ^ i := by rw [pow_succ] at hS; omega
      rw [if_pos (by rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hT]; rfl)] at h
      have hc : cnt (tb (2 ^ i + T)) i = cnt (tb T) i := by
        rw [cnt_eq, cnt_eq]
        congr 1
        refine Finset.filter_congr fun x hx => ?_
        rw [tb_eq, tb_eq, Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hx)]
      rw [hc] at h
      obtain rfl : cnt (tb T) i + 1 = j := h
      refine Or.inr ⟨Nat.le_add_right _ _, ?_⟩
      rw [show 2 ^ i + T - Nat.pow 2 i = T by change 2 ^ i + T - 2 ^ i = T; omega]
      exact ih.2 _ (by omega) T hT rfl

lemma szUnion_spec (sz : List ℕ) (lo : ℕ) (hi : ℕ) : ∀ j, lo ≤ j → j < hi → ∀ S,
    (nth sz j).testBit S = true → (szUnion sz lo hi).testBit S = true := by
  induction hi with
  | zero => intro j _ hj; omega
  | succ hi ih =>
    intro j h1 h2 S h
    rw [show szUnion sz lo (hi + 1) = Bool.rec (szUnion sz lo hi) (Nat.lor (szUnion sz lo hi) (sz.getD hi 0))
      (Nat.ble lo hi) from rfl, brec_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | rfl
    · have := ih j h1 h3 S h
      split_ifs
      exacts [by rw [testBit_lor, this, Bool.true_or], this]
    · rw [if_pos (Nat.ble_eq.mpr h1), testBit_lor, ← nth_eq, h, Bool.or_true]

lemma closed_spec {S : ℕ} (n : ℕ) : ∀ c, Mem c S →
    (∀ y < n, ¬ Bad m (Nat.lor (nth g y) (Nat.pow 2 y)) 0 S) → Mem (closed g m n c) S := by
  induction n with
  | zero => exact fun c h _ => h
  | succ n ih =>
    intro c h h1
    rw [show closed g m (n + 1) c = force (minus c (prod (Nat.pow 7 n) (Nat.lor (nth g n) (Nat.pow 2 n)) 0 m))
      (closed g m n) from rfl, force_eq]
    refine ih _ ?_ fun y hy => h1 y (by omega)
    refine mem_minus.mpr ⟨h, fun hc => h1 n (by omega) ?_⟩
    rw [Mem, testBit_prod] at hc
    exact hc.2

lemma cone_card (hG : Ctx TR G v d) {f : ℕ → Fin 19} (hf : Cfg G v m g f) {u : Fin 19} (hu : G.Adj v u) :
    cnt (tb (cone G m f u)) m + 1 = G.degree u := by
  have e : G.neighborFinset u = insert v (((Finset.range m).filter fun i =>
      tb (cone G m f u) i = true).image f) := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hw
      by_cases hv : w = v
      · exact Or.inl hv
      · obtain ⟨i, hi, rfl⟩ := hf.surj w hv (hG.tri u w v hw hu.symm |> fun h h' => h h'.symm)
        refine Or.inr ⟨i, ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_range, tb_eq, testBit_cone]
        exact ⟨hi, hi, hw⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact hu.symm
      · rw [Finset.mem_filter, tb_eq, testBit_cone] at hi
        exact hi.2.2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, e, Finset.card_insert_of_notMem, cnt_eq,
    Finset.card_image_of_injOn]
  · intro i hi j hj h
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
    exact hf.inj i hi.1 j hj.1 h
  · intro h
    obtain ⟨i, hi, h⟩ := Finset.mem_image.mp h
    exact hf.ne i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) h

lemma cone_start (hG : Ctx TR G v d) {f : ℕ → Fin 19} (hf : Cfg G v m g f) {u : Fin 19} (hu : G.Adj v u) :
    Mem (closed g m m (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion (sizes m) (d - 1) 7) 64)))
      (cone G m f u) := by
  have hc := cone_card hG hf hu
  have h1 := hG.max u
  have h2 := hG.min u
  have h0 := szUnion_spec (sizes m) (d - 1) 7 (cnt (tb (cone G m f u)) m) (by omega) (by omega) _
    ((sizes_spec m).2 (cnt (tb (cone G m f u)) m) (by omega) _ (cone_lt _ _ _ _) rfl)
  refine closed_spec m _ (mem_lor.mpr (Or.inr ?_)) fun y hy hb => ?_
  · rw [Mem, testBit_shl, Nat.add_sub_cancel, h0]; simp
  have h3 : ¬ G.Adj u (f y) := by
    intro h
    have := hb y hy (by rw [testBit_lor, testBit_pow2]; simp)
    rw [testBit_cone.mpr ⟨hy, h⟩, Nat.zero_testBit] at this
    exact absurd this (by simp)
  obtain ⟨z, h4, h5⟩ := hG.mtf u (f y) (fun h => hf.nv y hy (h ▸ hu)) h3
  obtain ⟨k, hk, rfl⟩ := hf.surj z (fun h => hf.nv y hy (h ▸ h5.symm)) (fun h => hG.tri v u z hu h h4)
  have h6 : (nth g y).testBit k = true := by
    by_contra h
    exact hf.nadj y hy k hk (fun h' => G.irrefl (h' ▸ h5)) (by simpa using h) h5
  have := hb k hk (by rw [testBit_lor, h6, Bool.true_or])
  rw [testBit_cone.mpr ⟨hk, h4⟩, Nat.zero_testBit] at this
  exact absurd this (by simp)

lemma vs_spec (m : ℕ) (n : ℕ) : ∀ acc : List ℕ, ∀ x,
    nth ((Nat.rec (fun acc => acc) (fun x ih acc =>
      ih (prod 18446744073709551615 (Nat.pow 2 x) (Nat.pow 2 x) m :: acc)) n : List ℕ → List ℕ) acc) x =
      if x < n then prod 18446744073709551615 (Nat.pow 2 x) (Nat.pow 2 x) m else nth acc (x - n) := by
  induction n with
  | zero => intro acc x; rfl
  | succ n ih =>
    intro acc x
    refine (ih _ x).trans ?_
    rcases lt_trichotomy x n with h | rfl | h
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg (by omega), if_pos (by omega), Nat.sub_self]; rfl
    · rw [if_neg (by omega), if_neg (by omega), show x - n = (x - (n + 1)) + 1 by omega]; rfl

lemma vsets_spec {x S : ℕ} (hx : x < m) (hS : S < 2 ^ m) (h : S.testBit x = true) :
    Mem (nth (vsets m) x) S := by
  rw [vsets, vs_spec, if_pos hx, Mem, testBit_prod]
  refine ⟨hS, fun i _ hi => ?_⟩
  rw [hi]
  rw [testBit_pow2, decide_eq_true_eq] at hi
  exact hi ▸ h

lemma root_sound (hTR : SymTR TR) (hG : Ctx TR G v d) (hdeg : G.degree v = d) (hd : 0 < d) (hm : m < 20) {G0 x : ℕ}
    {gs : GS} {K : List ℕ → List ℕ → List Tw → Fs → ℕ → ℕ → Bool}
    (h : root TR m d G0 gs x false K = true) : ∃ vs tw fs td c, K (rowsOf G0 m) vs tw fs td c = true ∧
      Sym m (rowsOf G0 m) ∧ TWC m (rowsOf G0 m) [] tw ∧ (∀ b ∈ fs, FO G v m (rowsOf G0 m) [] b.2) ∧
      (∀ x < m, ∀ S < 2 ^ m, S.testBit x = true → Mem (nth vs x) S) ∧
      ∀ f, Cfg G v m (rowsOf G0 m) f → (∀ u, G.Adj v u → Mem c (cone G m f u)) ∧
        ∃ u, G.Adj v u ∧ Mem td (cone G m f u) := by
  rw [root, nfN_eq, nfN_eq, nfN_eq, force_eq, nfN_eq, brec_true, brec_true] at h
  obtain ⟨hsym, hx, h⟩ := h
  obtain ⟨tw, h1, h2⟩ := twins_sound m le_rfl [] (by simp) h
  obtain ⟨kl0, ts0, h3, h4⟩ := facts_sound hG ⟨hTR.1, hTR.2, hG.noemb⟩ hm gs.1 0 [] _
    (⟨KO.zero, by intro t ht; simp at ht⟩ : Inv G v m (rowsOf G0 m) 0 []) h1
  rw [nfN_eq] at h3
  obtain ⟨kl, ts, h3, h4, h5⟩ := facts_sound hG ⟨rfl, na8, hG.noind⟩ hm gs.2 kl0 ts0 _ h4 h3
  rw [toWs_eq] at h3
  obtain ⟨fs, h6, h7⟩ := bundle_ok (G := G) (v := v) (g := rowsOf G0 m) (C := [])
    ((ts.map fun t => t.map cv).reverse ++ []) (fun t ht => h5 t (by simpa using ht)) _ _ [] []
    (by intro t ht; simp at ht) (by simp) h3
  simp only [force_eq] at h6
  have htw : TWC m (rowsOf G0 m) [] tw := fun t ht => ⟨h2 t ht, by simp⟩
  refine ⟨_, tw, fs, _, _, h6, symB_sound hsym, htw, h7, fun x hx S hS h => vsets_spec hx hS h, ?_⟩
  intro f hf
  have hs : Sel G v m (rowsOf G0 m) f [] [] := ⟨hf, by simp, by simp, rfl⟩
  have hc : ∀ u, G.Adj v u → Mem (minus (closed (rowsOf G0 m) m m (Nat.lor 18446744073709551615
      (Nat.shiftLeft (szUnion (sizes m) (d - 1) 7) 64))) (clos tw kl)) (cone G m f u) := fun u hu =>
    mem_minus.mpr ⟨cone_start hG hf hu,
      h4.clos (symB_sound hsym) htw f [] hs u (mem_rest.mpr ⟨hu, by simp⟩)⟩
  refine ⟨hc, ?_⟩
  rw [brec_eq] at hx ⊢
  by_cases hxb : Nat.ble (Nat.succ x) m = true
  · rw [if_pos hxb] at hx ⊢
    have hxm : x < m := Nat.ble_eq.mp hxb
    have hxd : dB (rowsOf G0 m) m x [] + 1 ≤ d := Nat.ble_eq.mp hx
    have h6 := (hG.min (f x)).trans (deg_le hG.tri hs hxm)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < ((rest G v []).filter fun u =>
      (cone G m f u).testBit x = true).card by omega)
    rw [Finset.mem_filter] at hu
    have hu1 := (mem_rest.mp hu.1).1
    exact ⟨u, hu1, mem_land.mpr ⟨hc u hu1, vsets_spec hxm (cone_lt G m f u) hu.2⟩⟩
  · rw [if_neg hxb]
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset v).card by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]; exact hd)
    have hu1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
    exact ⟨u, hu1, hc u hu1⟩

def Ex (g : List ℕ) (m S S' : ℕ) : Prop :=
  ∃ a b, a < b ∧ b < m ∧ nth g a = nth g b ∧ SwR a b S S'

variable (G v m g) in
def Av (f : ℕ → Fin 19) (l : List ℕ) : Prop :=
  ∀ u, G.Adj v u → ∀ S ∈ l, ¬ Relation.ReflTransGen (Ex g m) S (cone G m f u)

lemma orb_ex {tw : List Tw} (ht : TWC m g [] tw) {S S' : ℕ} (hS' : S' < 2 ^ m) (h : Mem (orb tw S) S') :
    Relation.ReflTransGen (Ex g m) S S' :=
  mem_orb (B := fun S' => Relation.ReflTransGen (Ex g m) S S') ht
    (fun t h1 _ _ _ _ hsw hB => hB.tail ⟨t.1, t.2.1, (ht t h1).1.ab, (ht t h1).1.bm, (ht t h1).1.row, hsw⟩)
    Relation.ReflTransGen.refl S' hS' h

lemma skip_sound {tw : List Tw} (ht : TWC m g [] tw) {K : ℕ → ℕ → Bool} (l : List ℕ) : ∀ td c,
    skip tw l td c K = true → ∃ td' c', K td' c' = true ∧ ∀ f, Av G v m g f l → ∀ u, G.Adj v u →
      (Mem c (cone G m f u) → Mem c' (cone G m f u)) ∧ (Mem td (cone G m f u) → Mem td' (cone G m f u)) := by
  induction l with
  | nil => exact fun td c h => ⟨td, c, h, fun _ _ _ _ => ⟨id, id⟩⟩
  | cons S l ih =>
    intro td c h
    rw [show skip tw (S :: l) td c K = force (orb tw S) fun O => force (minus td O) fun td' =>
      force (minus c O) fun c' => skip tw l td' c' K from rfl, force_eq, force_eq, force_eq] at h
    obtain ⟨td', c', h1, h2⟩ := ih _ _ h
    refine ⟨td', c', h1, fun f hf u hu => ?_⟩
    obtain ⟨h3, h4⟩ := h2 f (fun u hu S hS => hf u hu S (List.mem_cons_of_mem _ hS)) u hu
    have h5 : ¬ Mem (orb tw S) (cone G m f u) := fun h =>
      hf u hu S List.mem_cons_self (orb_ex ht (cone_lt _ _ _ _) h)
    exact ⟨fun h => h3 (mem_minus.mpr ⟨h, h5⟩), fun h => h4 (mem_minus.mpr ⟨h, h5⟩)⟩

lemma avoid_orbit (hsym : Sym m g) {ex : List ℕ} {S : ℕ}
    (h : ∀ f, Cfg G v m g f → Av G v m g f ex → ∀ u, G.Adj v u → cone G m f u ≠ S) :
    ∀ f, Cfg G v m g f → Av G v m g f ex → ∀ u, G.Adj v u →
      ¬ Relation.ReflTransGen (Ex g m) S (cone G m f u) := by
  have key : ∀ S', Relation.ReflTransGen (Ex g m) S S' →
      ∀ f, Cfg G v m g f → Av G v m g f ex → ∀ u, G.Adj v u → cone G m f u ≠ S' := by
    intro S' hr
    induction hr with
    | refl => exact h
    | tail _ hstep ih =>
      intro f hf hav u hu he
      obtain ⟨a, b, hab, hb, hr, hsw⟩ := hstep
      obtain ⟨h2, h3⟩ := (⟨hf, by simp, by simp, rfl⟩ : Sel G v m g f [] []).swap hsym hab hb hr (by simp)
      refine ih _ h2.cfg (fun w hw T hT hc => hav w hw T hT (hc.tail ⟨a, b, hab, hb, hr, (h3 w).symm⟩)) u hu
        (Nat.eq_of_testBit_eq fun i => ?_)
      rw [h3 u i, he, hsw, Equiv.swap_apply_self]
  exact fun f hf hav u hu hc => key _ hc f hf hav u hu rfl

lemma pick_sound (hsym : Sym m g) {tw : List Tw} (ht : TWC m g [] tw) {k : ℕ} (hdeg : G.degree v = k + 1)
    {rc : ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool} (hrc : ChOK G v m g k [] rc) {K : ℕ → ℕ → Cont}
    (l : List ℕ) : ∀ ex td c D T T2, Nice G v m g T T2 → pick tw rc l K td c D T T2 = true →
      (∀ f, Cfg G v m g f → Av G v m g f ex → (∀ u, G.Adj v u → Mem c (cone G m f u)) ∧
        ∃ u, G.Adj v u ∧ Mem td (cone G m f u)) →
      (∀ f, Cfg G v m g f → Av G v m g f ex → Av G v m g f l) ∧
      ∃ td' c' D' T' T2', K td' c' D' T' T2' = true ∧ Nice G v m g T' T2' ∧
        ∀ f, Cfg G v m g f → Av G v m g f ex → (∀ u, G.Adj v u → Mem c' (cone G m f u)) ∧
          ∃ u, G.Adj v u ∧ Mem td' (cone G m f u) := by
  induction l with
  | nil => exact fun ex td c D T T2 hT h h1 => ⟨fun _ _ _ _ _ _ hS => by simp at hS, td, c, D, T, T2, h, hT, h1⟩
  | cons S l ih =>
    intro ex td c D T T2 hT h h1
    obtain ⟨h2, D1, T1, T21, hT1, h3⟩ := hrc S c D T T2 _ hT h
    rw [force_eq, force_eq, force_eq] at h3
    have hS := avoid_orbit (G := G) (v := v) hsym (ex := ex) (S := S) fun f hf hav u hu => by
      have hs : Sel G v m g f [] [] := ⟨hf, by simp, by simp, rfl⟩
      refine h2.imp hs ?_ (fun u hu => (h1 f hf hav).1 u (mem_rest.mp hu).1) u (mem_rest.mpr ⟨hu, by simp⟩)
      rw [← hdeg, ← SimpleGraph.card_neighborFinset_eq_degree, rest]; simp
    have hext : ∀ f, Cfg G v m g f → Av G v m g f ex → ∀ u, G.Adj v u → ¬ Mem (orb tw S) (cone G m f u) :=
      fun f hf hav u hu h => hS f hf hav u hu (orb_ex ht (cone_lt _ _ _ _) h)
    obtain ⟨h4, td', c', D', T', T2', h5, h6, h7⟩ := ih ex _ _ _ _ _ hT1 h3 (fun f hf hav => by
      obtain ⟨h8, u, h9, h10⟩ := h1 f hf hav
      exact ⟨fun u hu => mem_minus.mpr ⟨h8 u hu, hext f hf hav u hu⟩, u, h9,
        mem_minus.mpr ⟨h10, hext f hf hav u h9⟩⟩)
    refine ⟨fun f hf hav u hu T hT => ?_, td', c', D', T', T2', h5, h6, h7⟩
    rcases List.mem_cons.mp hT with rfl | hT
    exacts [hS f hf hav u hu, h4 f hf hav u hu T hT]

end

theorem seg_sound {TR : List ℕ} (hTR : SymTR TR) {m d G0 x D : ℕ} {gs : GS} {ex ks : List ℕ} {z : Bool} (hm : m < 20)
    (hd : 0 < d) (h : seg TR m d G0 gs x ex ks z D = true) (G : SimpleGraph (Fin 19)) (v : Fin 19)
    (hG : Ctx TR G v d) (hdeg : G.degree v = d) (f : ℕ → Fin 19) (hf : Cfg G v m (rowsOf G0 m) f)
    (hex : Av G v m (rowsOf G0 m) f ex) : Av G v m (rowsOf G0 m) f ks ∧ z = true := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  obtain ⟨vs, tw, fs, td, c, h1, hsym, htw, hfs, hvs, h2⟩ := root_sound hTR hG hdeg hd hm h
  obtain ⟨td1, c1, h3, h4⟩ := skip_sound (G := G) (v := v) htw ex td c h1
  have hch : ChOK G v m (rowsOf G0 m) k [] (child m fs (node (rowsOf G0 m) m (k + 1) vs fs (k + 1 - 1)) [] tw) :=
    child_sound (node_sound hG.tri hsym hG.min hvs hfs k) hfs htw
  obtain ⟨h5, td2, c2, D', T', T2', h6, h7, h8⟩ := pick_sound hsym htw hdeg hch ks ex td1 c1 D .nil .nil
    ⟨trivial, trivial⟩ h3 (fun f hf hav => by
      obtain ⟨h5, u, h6, h7⟩ := h2 f hf
      exact ⟨fun u hu => (h4 f hav u hu).1 (h5 u hu), u, h6, (h4 f hav u h6).2 h7⟩)
  refine ⟨h5 f hf hex, ?_⟩
  cases z with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨h9, -⟩ := loop_sound hsym htw hch 5000 td2 c2 D' T' T2' h7 h6
    obtain ⟨h10, u, h11, h12⟩ := h8 f hf hex
    have hs : Sel G v m (rowsOf G0 m) f [] [] := ⟨hf, by simp, by simp, rfl⟩
    refine h9 f [] hs ?_ (fun u hu => h10 u (mem_rest.mp hu).1) u (mem_rest.mpr ⟨h11, by simp⟩) h12
    rw [← hdeg, ← SimpleGraph.card_neighborFinset_eq_degree, rest]; simp

theorem seg_done {TR : List ℕ} (hTR : SymTR TR) {m d G0 x D : ℕ} {gs : GS} (hm : m < 20) (hd : 0 < d)
    (h : seg TR m d G0 gs x [] [] false D = true) (G : SimpleGraph (Fin 19)) (v : Fin 19)
    (hG : Ctx TR G v d) (hdeg : G.degree v = d) (f : ℕ → Fin 19) : ¬ Cfg G v m (rowsOf G0 m) f := fun hf =>
  absurd (seg_sound hTR hm hd h G v hG hdeg f hf (fun _ _ _ hS => by simp at hS)).2 (by simp)

noncomputable def exr (g : List ℕ) (n S i : ℕ) : ℕ :=
  Bool.rec (Bool.rec (nth g i) (Nat.lor (minus (nth g i) S) (Nat.pow 2 n)) (tb S i)) S (Nat.beq i n)

noncomputable def exl (g : List ℕ) (n S k : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ ih i => exr g n S i :: ih (Nat.succ i)) k

noncomputable def nb2 (X : List ℕ) (r k : ℕ) : ℕ :=
  Nat.rec 0 (fun b ih => Bool.rec ih (Nat.lor ih (nth X b)) (tb r b)) k

noncomputable def okS (g : List ℕ) (n S : ℕ) : Bool :=
  force (Nat.sub (Nat.pow 2 n) 1) fun full => allB (fun a => Bool.rec true (force (nth g a) fun q => Bool.rec
    (force (minus q S) fun r => Bool.rec false (Nat.ble (cnt (tb S) n) (Nat.succ (cnt (tb r) n)))
      (Nat.beq (Nat.land (Nat.lor (nb2 g r n) (Nat.lor r S)) full) full))
    true (Nat.beq (Nat.land q S) 0)) (tb S a)) n

noncomputable def allI (f : ℕ → ℕ → Bool) (l : List ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun p _ ih j => Bool.rec false (force (Nat.succ j) ih) (f j p)) l

noncomputable def fits (g : List ℕ) (n S : ℕ) (X : List ℕ) (M D : ℕ) (K : ℕ → Bool) : Bool :=
  Bool.rec (nfN (rowsOf M (Nat.succ n)) fun R => nfN (pats R (Nat.succ n)) fun P => Prod.rec (fun e D' =>
    nfN (digits (Nat.succ n) (Nat.succ n) e) fun ps => Bool.rec false (Bool.rec false (Bool.rec false (K D')
      (force (spread P ps) fun A => allI (fun j p => Nat.beq (Nat.land (blk A j) (exr g n S p)) 0) ps 0))
      (distinct ps 0)) (allN ps fun p => Nat.ble p n)) (iso X P (Nat.succ n) D)) false (Nat.beq M 0)

noncomputable def tok (g : List ℕ) (n : ℕ) (L : List ℕ) (S D : ℕ) (K : ℕ → Bool) : Bool :=
  Bool.rec (K D) (nfN (exl g n S (Nat.succ n) 0) fun X =>
    cut D 128 fun i D => force (nth L i) fun M => fits g n S X M D K) (okS g n S)

noncomputable def loopE (g : List ℕ) (n : ℕ) (L : List ℕ) (tw : List Tw) (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false) (fun _ ih c D => Bool.rec
    (force (top c) fun S => tok g n L S D fun D' =>
      force (Nat.xor (minus c (orb tw S)) (Nat.mod (Nat.mul S 0x9e3779b97f4a7c15) E64)) fun c' => ih c' D')
    true (Nat.ble c 18446744073709551615)) fuel

noncomputable def degs (sz g : List ℕ) (n : ℕ) (k : ℕ) : ℕ → ℕ :=
  Nat.rec (fun c => c) (fun i ih c => force (cnt (tb (nth g i)) n) fun r =>
    force (Nat.shiftLeft (szUnion sz (Nat.succ r) 7) 64) fun G1 =>
    force (Nat.shiftLeft (szUnion sz (Nat.succ (Nat.succ r)) 7) 64) fun G2 =>
    force (minus c (Nat.land G1 (prod 0 (Nat.pow 2 i) 0 n))) fun c1 =>
    force (minus c1 (Nat.land G2 (prod 0 (Nat.pow 2 i) (Nat.pow 2 i) n))) ih) k

def R7 : List ℕ := [0, 0, 0, 0, 0, 0, 0]

noncomputable def ext (Tb : Tab) (n : ℕ) (L sz : List ℕ) (P9 P7 : List ℕ) (full M N : ℕ) : Bool :=
  Prod.rec (fun gs D => nfN (rowsOf M n) fun g => Bool.rec false (twins g n n [] fun tw =>
    facts P9 9 false g n gs.1 0 [] fun k1 _ => facts P7 7 false g n gs.2 k1 [] fun k2 _ =>
    force (degs sz g n n (closed g n n full)) fun c => force (minus c (clos tw k2)) fun c =>
    force D fun D => loopE g n L tw 5000 c D) (symB g n)) (readG P9 P7 Tb M n N)

noncomputable def run (p : ℕ → ℕ → Bool) (c : ℕ) : List ℕ → List ℕ → Bool :=
  Nat.rec (fun _ _ => true) (fun _ ih L D => List.rec false (fun G L' _ => List.rec false (fun N D' _ =>
    Bool.rec false (ih L' D') (force G fun G => p G N)) D) L) c

noncomputable def dropL (a : ℕ) (L : List ℕ) : List ℕ := Nat.rec L (fun _ l => List.rec [] (fun _ r _ => r) l) a

noncomputable def exts (TR : List ℕ) (Tb : Tab) (n : ℕ) (L L0 D : List ℕ) (a c : ℕ) : Bool :=
  nfN (sizes n) fun sz => nfN (pats (TR.take 9) 9) fun P9 => nfN (pats R7 7) fun P7 =>
  force (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion sz 0 7) 64)) fun full => nfN L fun L =>
  run (ext Tb n L sz P9 P7 full) c (dropL a L0) (dropL a D)

noncomputable def ups (n r c : ℕ) (l : List ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ ih N => cut N r fun i N => cut N (Nat.pow 2 n) fun S N =>
    nfN (rowsOf (nth l i) n) (fun g => Nat.rec 0 (fun i ih =>
      Nat.lor ih (Nat.shiftLeft (exr g n S i) (Nat.mul i (Nat.succ n)))) (Nat.succ n)) :: ih N) c

section
variable {TR : List ℕ} {G : SimpleGraph (Fin 19)} {W : Finset (Fin 19)} {x : Fin 19} {n : ℕ} {g : List ℕ}

structure Env (TR : List ℕ) (G : SimpleGraph (Fin 19)) (W : Finset (Fin 19)) : Prop where
  tri : Tri G
  dom : ∀ a b, G.Adj a b → a ∈ W ∧ b ∈ W
  sat : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → ¬ G.Adj a b → ∃ z, G.Adj a z ∧ G.Adj b z
  n9 : ¬ ∃ h : ℕ → Fin 19, (∀ i < 9, ∀ j < 9, h i = h j → i = j) ∧
    (∀ i j, NA TR 9 i j → ¬ G.Adj (h i) (h j)) ∧ ∀ i < 9, h i ∈ W
  n7 : ∀ J ⊆ W, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card ≤ 6

structure Pt (G : SimpleGraph (Fin 19)) (W : Finset (Fin 19)) (x : Fin 19) (n : ℕ) (g : List ℕ)
    (f : ℕ → Fin 19) : Prop extends Base G n g f where
  mem : ∀ i < n, f i ∈ W ∧ f i ≠ x
  xW : x ∈ W
  surj : ∀ y ∈ W, y ≠ x → ∃ i < n, f i = y
  min : ∀ y ∈ W, G.degree x ≤ G.degree y

def Goal (G : SimpleGraph (Fin 19)) (W : Finset (Fin 19)) (n : ℕ) (L : List ℕ) : Prop :=
  ∃ M ∈ L, ∃ h, Base G n (rowsOf M n) h ∧ ∀ i < n, h i ∈ W

def Bs (G : SimpleGraph (Fin 19)) (W : Finset (Fin 19)) (x : Fin 19) (n : ℕ) (g : List ℕ) (Z : Prop)
    (S : ℕ) : Prop := ∀ f, Pt G W x n g f → cone G n f x = S → Z

lemma Bs.swap {Z : Prop} (hsym : Sym n g) {t : Tw} (ht : TwW g n t) {S S' : ℕ} (hs : SwR t.1 t.2.1 S S')
    (h : Bs G W x n g Z S) : Bs G W x n g Z S' := by
  intro f hf he
  have hm : ∀ i < n, Equiv.swap t.1 t.2.1 i < n := by
    intro i hi
    have := ht.ab; have := ht.bm
    by_cases h1 : i = t.1
    · subst h1; rw [Equiv.swap_apply_left]; omega
    · by_cases h2 : i = t.2.1
      · subst h2; rw [Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi
  have hrow : ∀ i, nth g (Equiv.swap t.1 t.2.1 i) = nth g i := by
    intro i
    by_cases h1 : i = t.1
    · subst h1; rw [Equiv.swap_apply_left, ht.row]
    · by_cases h2 : i = t.2.1
      · subst h2; rw [Equiv.swap_apply_right, ht.row]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine h (f ∘ Equiv.swap t.1 t.2.1) ⟨⟨?_, ?_⟩, fun i hi => hf.mem _ (hm i hi), hf.xW, ?_, hf.min⟩ ?_
  · exact fun i hi j hj h => (Equiv.swap _ _).injective (hf.inj _ (hm i hi) _ (hm j hj) h)
  · intro i hi j hj hij h
    refine hf.nadj _ (hm i hi) _ (hm j hj) (fun h => hij ((Equiv.swap _ _).injective h)) ?_
    rw [hrow i, hsym _ hi _ (hm j hj), hrow j, hsym _ hj _ hi]
    exact h
  · intro y h1 h2
    obtain ⟨i, hi, rfl⟩ := hf.surj y h1 h2
    exact ⟨Equiv.swap t.1 t.2.1 i, hm i hi, by simp⟩
  · refine Nat.eq_of_testBit_eq fun i => ?_
    have h1 : S.testBit i = S'.testBit (Equiv.swap t.1 t.2.1 i) := by rw [hs, Equiv.swap_apply_self]
    rw [h1, ← he, Bool.eq_iff_iff, testBit_cone, testBit_cone]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hm i h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by have := hm _ h1; rwa [Equiv.swap_apply_self] at this, h2⟩

lemma clos_bs {Z : Prop} (hsym : Sym n g) {tw : List Tw} (ht : ∀ t ∈ tw, TwW g n t) {K : ℕ}
    (h : ∀ S < 2 ^ n, Mem K S → Bs G W x n g Z S) : ∀ S < 2 ^ n, Mem (clos tw K) S → Bs G W x n g Z S :=
  clos_sound tw ht (fun t h1 _ _ _ _ hs hB => hB.swap hsym (ht t h1) hs) K h

lemma facts1_sound (hE : Env TR G W) {Z : Prop} {R : List ℕ} {r : ℕ} (hR : R.length = r)
    (hs : ∀ i j, NA R r i j → NA R r j i)
    (hno : ¬ ∃ h : ℕ → Fin 19, (∀ i < r, ∀ j < r, h i = h j → i = j) ∧
      (∀ i j, NA R r i j → ¬ G.Adj (h i) (h j)) ∧ ∀ i < r, h i ∈ W)
    (hn : n < 20) (es : List EN) : ∀ k ts (K : ℕ → List (List Slot) → Bool),
      (∀ S < 2 ^ n, Mem k S → Bs G W x n g Z S) → facts (pats R r) r false g n es k ts K = true →
        ∃ k' ts', K k' ts' = true ∧ ∀ S < 2 ^ n, Mem k' S → Bs G W x n g Z S := by
  induction es with
  | nil => exact fun k ts K h h1 => ⟨k, ts, h1, h⟩
  | cons y es ih =>
    intro k ts K hI h
    rcases entry_spec (R := R) (n := r) hR hn h with h | ⟨ps, t, E, h⟩
    · exact ih _ _ _ hI h
    generalize y.1 = q at E
    match t, E, h with
    | [], _, h => exact ih _ _ _ hI h
    | [s], E, h =>
      change force _ (fun k' => facts (pats R r) r false g n es k' ts K) = true at h
      rw [force_eq] at h
      refine ih _ _ _ (fun S hS hm => ?_) h
      rcases mem_lor.mp (mem_tag.mp hm) with hm | hm
      · exact hI S hS hm
      intro f hf he
      obtain ⟨tg, e⟩ := E.wf s List.mem_cons_self
      rw [e, Mem, testBit_prod] at hm
      have hq : q = 1 := E.tlen.symm
      subst hq
      refine absurd ?_ hno
      obtain ⟨h, p1, p2, p3⟩ := place hE.tri hs E hf.toBase (v := x) [x] rfl (by simp) (by simp)
        (fun u hu i hi h => by
          rw [List.mem_singleton] at hu; subst hu; exact (hf.mem i hi).2 h.symm)
        (fun u hu w hw h => by
          rw [List.mem_singleton] at hu hw; subst hu hw; exact G.irrefl h)
        (fun s' hs' => by
          obtain rfl : s' = 0 := by omega
          simpa [he] using hm.2)
      refine ⟨h, p1, p2, fun i hi => ?_⟩
      rcases p3 i hi with ⟨p, hp, e⟩ | hm | hm
      · rw [e]; exact (hf.mem p hp).1
      · rw [List.mem_singleton] at hm; rw [hm]; exact hf.xW
      · simp at hm
    | s :: s' :: r', _, h => exact ih _ _ _ hI h

noncomputable def fx (f : ℕ → Fin 19) (x : Fin 19) (n i : ℕ) : Fin 19 := if i < n then f i else x

lemma exr_eq (g : List ℕ) (n S i : ℕ) : exr g n S i = if i = n then S else
    if S.testBit i = true then Nat.lor (minus (nth g i) S) (Nat.pow 2 n) else nth g i := by
  rw [exr, brec_eq, brec_eq, tb_eq]
  by_cases h : i = n
  · rw [if_pos h, if_pos (by rw [h]; exact Nat.beq_refl n)]
  · rw [if_neg h, if_neg (fun hc => h (Nat.eq_of_beq_eq_true hc))]

lemma Pt.adj (hE : Env TR G W) {f : ℕ → Fin 19} (hf : Pt G W x n g f) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : G.Adj (fx f x n i) (fx f x n j)) : (exr g n (cone G n f x) i).testBit j = true := by
  have hij : i ≠ j := by rintro rfl; exact G.irrefl h
  rw [exr_eq]
  rcases Nat.lt_or_eq_of_le hi with hi' | rfl
  · rw [if_neg hi'.ne]
    simp only [fx, if_pos hi'] at h
    rcases Nat.lt_or_eq_of_le hj with hj' | rfl
    · simp only [if_pos hj'] at h
      have hb : (nth g i).testBit j = true := by
        by_contra hb; exact hf.nadj i hi' j hj' hij (by simpa using hb) h
      split_ifs with hS
      · have : (cone G n f x).testBit j = false := by
          rw [← Bool.not_eq_true, testBit_cone]
          exact fun hc => hE.tri x _ _ (testBit_cone.mp hS).2 hc.2 h
        rw [testBit_lor, testBit_minus, hb, this]; rfl
      · exact hb
    · simp only [lt_irrefl, if_false] at h
      rw [if_pos (testBit_cone.mpr ⟨hi', h.symm⟩), testBit_lor, testBit_pow2]; simp
  · rw [if_pos rfl]
    have hj' : j < i := lt_of_le_of_ne hj hij.symm
    simp only [fx, lt_irrefl, if_false, if_pos hj'] at h
    exact testBit_cone.mpr ⟨hj', h⟩

lemma Pt.all {f : ℕ → Fin 19} (hf : Pt G W x n g f) {y : Fin 19} (hy : y ∈ W) :
    ∃ i ≤ n, fx f x n i = y := by
  by_cases h : y = x
  · exact ⟨n, le_rfl, by simp [fx, h]⟩
  · obtain ⟨i, hi, rfl⟩ := hf.surj y hy h
    exact ⟨i, hi.le, by simp [fx, hi]⟩

lemma Pt.fxW {f : ℕ → Fin 19} (hf : Pt G W x n g f) {i : ℕ} : fx f x n i ∈ W := by
  rw [fx]; split_ifs with h
  exacts [(hf.mem i h).1, hf.xW]

lemma Pt.fxi {f : ℕ → Fin 19} (hf : Pt G W x n g f) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : fx f x n i = fx f x n j) : i = j := by
  simp only [fx] at h
  split_ifs at h with h1 h2 h2
  exacts [hf.inj i h1 j h2 h, absurd h (hf.mem i h1).2, absurd h.symm (hf.mem j h2).2, by omega]

lemma Pt.deg (hE : Env TR G W) {f : ℕ → Fin 19} (hf : Pt G W x n g f) {i : ℕ} (hi : i ≤ n) :
    G.degree (fx f x n i) ≤ cnt (tb (exr g n (cone G n f x) i)) (n + 1) := by
  have h : G.neighborFinset (fx f x n i) ⊆ ((Finset.range (n + 1)).filter fun j =>
      tb (exr g n (cone G n f x) i) j = true).image (fx f x n) := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    obtain ⟨j, hj, rfl⟩ := hf.all (hE.dom _ _ hy).2
    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, rfl⟩
    rw [tb_eq]; exact hf.adj hE hi hj hy
  rw [← SimpleGraph.card_neighborFinset_eq_degree, cnt_eq]
  exact (Finset.card_le_card h).trans Finset.card_image_le

lemma Pt.degx (hE : Env TR G W) {f : ℕ → Fin 19} (hf : Pt G W x n g f) :
    cnt (tb (cone G n f x)) n = G.degree x := by
  have h : G.neighborFinset x = ((Finset.range n).filter fun j =>
      tb (cone G n f x) j = true).image f := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
    constructor
    · intro hy
      obtain ⟨j, hj, rfl⟩ := hf.surj y (hE.dom _ _ hy).2 (fun h => G.irrefl (h ▸ hy))
      exact ⟨j, by rw [Finset.mem_filter, Finset.mem_range, tb_eq, testBit_cone]; exact ⟨hj, hj, hy⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rw [Finset.mem_filter, tb_eq, testBit_cone] at hj
      exact hj.2.2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, cnt_eq, Finset.card_image_of_injOn]
  intro i hi j hj h
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
  exact hf.inj i hi.1 j hj.1 h

lemma allI_iff (F : ℕ → ℕ → Bool) (l : List ℕ) : ∀ a, allI F l a = true →
    ∀ j < l.length, F (a + j) (l.getD j 0) = true := by
  induction l with
  | nil => intro a _ j hj; simp at hj
  | cons p l ih =>
    intro a h j hj
    rw [show allI F (p :: l) a = Bool.rec false (force (Nat.succ a) (allI F l)) (F a p) from rfl, brec_true,
      force_eq] at h
    cases j with
    | zero => exact h.1
    | succ j =>
      have := ih _ h.2 j (by simpa using hj)
      rw [show a + (j + 1) = Nat.succ a + j by omega]
      simpa using this

lemma rows_length (M n : ℕ) : (rowsOf M n).length = n := by
  have : ∀ k M, ((Nat.rec (fun _ => []) (fun _ ih G =>
      Nat.land G (Nat.sub (Nat.pow 2 n) 1) :: force (Nat.shiftRight G n) ih) k : ℕ → List ℕ) M).length = k := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro M
      change (_ :: force (Nat.shiftRight M n) _).length = _
      rw [force_eq, List.length_cons, ih]
  exact this n M

lemma testBit_nb2 (X : List ℕ) (r i : ℕ) (k : ℕ) : ∀ b < k, r.testBit b = true → (nth X b).testBit i = true →
    (nb2 X r k).testBit i = true := by
  induction k with
  | zero => intro b hb; omega
  | succ k ih =>
    intro b hb h1 h2
    rw [show nb2 X r (k + 1) = Bool.rec (nb2 X r k) (Nat.lor (nb2 X r k) (nth X k)) (tb r k) from rfl, brec_eq,
      tb_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with h | rfl
    · split_ifs
      · rw [testBit_lor, ih b h h1 h2]; rfl
      · exact ih b h h1 h2
    · rw [if_pos h1, testBit_lor, h2, Bool.or_true]

lemma okS_sound (hE : Env TR G W) {f : ℕ → Fin 19} (hf : Pt G W x n g f) : okS g n (cone G n f x) = true := by
  rw [okS, force_eq, allB_iff]
  intro a ha
  rw [brec_eq]
  split_ifs with haS
  swap; · rfl
  rw [force_eq, brec_eq]
  split_ifs
  · rfl
  rw [tb_eq] at haS
  have hex : exr g n (cone G n f x) a = Nat.lor (minus (nth g a) (cone G n f x)) (Nat.pow 2 n) := by
    rw [exr_eq, if_neg ha.ne, if_pos haS]
  have hr : ∀ k < n, (exr g n (cone G n f x) a).testBit k = true →
      (minus (nth g a) (cone G n f x)).testBit k = true := by
    intro k hk h
    rw [hex, testBit_lor, testBit_pow2, decide_eq_false hk.ne', Bool.or_false] at h
    exact h
  rw [force_eq, brec_true]
  refine ⟨(Nat.beq_eq).mpr (Nat.eq_of_testBit_eq fun b => ?_), Nat.ble_eq.mpr ?_⟩
  · rw [testBit_land, show Nat.sub (Nat.pow 2 n) 1 = 2 ^ n - 1 from rfl, Nat.testBit_two_pow_sub_one]
    by_cases hb : b < n
    · rw [decide_eq_true hb, Bool.and_true, testBit_lor, testBit_lor]
      by_cases hbS : (cone G n f x).testBit b = true
      · rw [hbS]; simp
      by_cases h : G.Adj (fx f x n a) (fx f x n b)
      · rw [hr b hb (hf.adj hE ha.le hb.le h)]; simp
      obtain ⟨z, h3, h4⟩ := hE.sat _ (hf.fxW (i := a)) _ (hf.fxW (i := b))
        (fun h => hbS (hf.fxi ha.le hb.le h ▸ haS)) h
      obtain ⟨k, hk, rfl⟩ := hf.all (hE.dom _ _ h3).2
      have h5 := hf.adj hE hb.le hk h4
      rw [exr_eq, if_neg hb.ne, if_neg hbS] at h5
      have h6 := hf.adj hE hk hb.le h4.symm
      rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · have h7 := hr k hk (hf.adj hE ha.le hk.le h3)
        have h8 : ¬ (cone G n f x).testBit k = true := fun h => by simp [testBit_minus, h] at h7
        rw [exr_eq, if_neg hk.ne, if_neg h8] at h6
        rw [testBit_nb2 g _ b n k hk h7 h6]
        rfl
      · rw [exr_eq, if_pos rfl] at h6
        exact absurd h6 hbS
    · rw [decide_eq_false hb, Bool.and_false]
  · have h1 := (hf.min _ hf.fxW).trans (hf.deg hE ha.le)
    rw [← hf.degx hE] at h1
    refine h1.trans ?_
    rw [show cnt (tb (exr g n (cone G n f x) a)) (n + 1) = Bool.rec (cnt (tb (exr g n (cone G n f x) a)) n)
      (Nat.succ (cnt (tb (exr g n (cone G n f x) a)) n)) (tb (exr g n (cone G n f x) a) n) from rfl]
    have h2 : cnt (tb (exr g n (cone G n f x) a)) n ≤ cnt (tb (minus (nth g a) (cone G n f x))) n := by
      rw [cnt_eq, cnt_eq]
      refine Finset.card_le_card fun k hk => ?_
      rw [Finset.mem_filter, Finset.mem_range, tb_eq] at hk ⊢
      exact ⟨hk.1, hr k hk.1 hk.2⟩
    rw [brec_eq]
    split_ifs
    exacts [Nat.succ_le_succ h2, h2.trans (Nat.le_succ _)]

lemma fits_sound (hE : Env TR G W) {f : ℕ → Fin 19} (hf : Pt G W x n g f) {X : List ℕ} {M D : ℕ}
    {K : ℕ → Bool} {L : List ℕ} (hn : n < 19)
    (hM : M ≠ 0 → M ∈ L) (h : fits g n (cone G n f x) X M D K = true) : Goal G W (n + 1) L := by
  rw [fits, nfN_eq, nfN_eq, brec_eq] at h
  generalize iso X (pats (rowsOf M (Nat.succ n)) (Nat.succ n)) (Nat.succ n) D = z at h
  obtain ⟨e, D'⟩ := z
  split_ifs at h with h0
  have hM := hM fun h => h0 (by rw [h]; rfl)
  dsimp only at h
  rw [nfN_eq, brec_true, brec_true, brec_true, force_eq] at h
  obtain ⟨h1, h2, h3, -⟩ := h
  generalize hps : digits (Nat.succ n) (Nat.succ n) e = ps at h1 h2 h3
  have hlen : ps.length = n + 1 := by rw [← hps, digits_length]
  rw [allN_iff] at h1
  have hnd := (distinct_spec ps 0 h2).1
  have hmem : ∀ i < n + 1, ps.getD i 0 ∈ ps := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hle : ∀ i < n + 1, ps.getD i 0 ≤ n := fun i hi => Nat.ble_eq.mp (h1 _ (hmem i hi))
  have h3 := allI_iff _ ps 0 h3
  refine ⟨M, hM, fun i => fx f x n (ps.getD i 0), ⟨?_, ?_⟩, fun i _ => hf.fxW⟩
  · intro i hi j hj h
    have := hf.fxi (hle i hi) (hle j hj) h
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
    exact (List.Nodup.getElem_inj_iff hnd).mp this
  · intro i hi j hj hij hb ha
    have h4 := hf.adj hE (hle j hj) (hle i hi) ha.symm
    have h5 := Nat.eq_of_beq_eq_true (h3 j (by omega))
    have hR := rows_length M (n + 1)
    obtain ⟨p1, p2⟩ := pats_getD (rowsOf M (n + 1)) (n + 1)
    have h6 : (blk (spread (pats (rowsOf M (n + 1)) (n + 1)) ps) (0 + j)).testBit (ps.getD i 0) = true := by
      rw [testBit_blk _ _ _ (by have := hle i hi; omega), Nat.zero_add]
      refine testBit_spread _ ps i (20 * j) (by omega) (by omega) ?_
      rw [p2 i (by omega)]
      exact testBit_patOf _ i (n + 1) j hj hij.symm (by rw [← nth_eq]; exact hb)
    have h7 := congrArg (fun z => Nat.testBit z (ps.getD i 0)) h5
    simp only [testBit_land] at h7
    rw [h6, h4] at h7
    simp at h7

lemma fits_next {g : List ℕ} {n S : ℕ} {X : List ℕ} {M D : ℕ} {K : ℕ → Bool} (h : fits g n S X M D K = true) :
    ∃ D', K D' = true := by
  rw [fits, nfN_eq, nfN_eq, brec_eq] at h
  generalize iso X (pats (rowsOf M (Nat.succ n)) (Nat.succ n)) (Nat.succ n) D = z at h
  obtain ⟨e, D'⟩ := z
  split_ifs at h
  dsimp only at h
  rw [nfN_eq, brec_true, brec_true, brec_true] at h
  exact ⟨D', h.2.2.2⟩

lemma tok_sound (hE : Env TR G W) {L : List ℕ} {S D : ℕ} {K : ℕ → Bool} (hn : n < 19)
    (h : tok g n L S D K = true) : Bs G W x n g (Goal G W (n + 1) L) S ∧ ∃ D', K D' = true := by
  rw [tok, brec_eq, nfN_eq] at h
  split_ifs at h with h0
  · rw [cut, force_eq, force_eq, force_eq] at h
    refine ⟨fun f hf he => ?_, fits_next h⟩
    subst he
    refine fits_sound hE hf hn (fun h0 => ?_) h
    rw [nth_eq] at h0 ⊢
    by_cases hl : Nat.mod D 128 < L.length
    · rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem _
    · exact absurd (List.getD_eq_default _ _ (Nat.not_lt.mp hl)) h0
  · refine ⟨fun f hf he => absurd ?_ h0, D, h⟩
    subst he
    exact okS_sound hE hf

lemma loopE_sound (hE : Env TR G W) (hsym : Sym n g) {L : List ℕ} {tw : List Tw} (ht : ∀ t ∈ tw, TwW g n t)
    (hn : n < 19) (k : ℕ) : ∀ c D, loopE g n L tw k c D = true →
      ∀ S < 2 ^ n, Mem c S → Bs G W x n g (Goal G W (n + 1) L) S := by
  induction k with
  | zero => intro c D h; exact absurd h Bool.false_ne_true
  | succ k ih =>
    intro c D h S hS hm
    rw [show loopE g n L tw (k + 1) c D = Bool.rec
      (force (top c) fun S => tok g n L S D fun D' => force (Nat.xor (minus c (orb tw S))
        (Nat.mod (Nat.mul S 0x9e3779b97f4a7c15) E64)) fun c' => loopE g n L tw k c' D') true (Nat.ble c 18446744073709551615) from rfl, brec_eq] at h
    split_ifs at h with h0
    · exfalso
      have h1 : 2 ^ (S + 64) ≤ c := Nat.ge_two_pow_of_testBit hm
      have h2 : 2 ^ 64 ≤ 2 ^ (S + 64) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : c ≤ 18446744073709551615 := Nat.ble_eq.mp h0
      norm_num at h2
      omega
    rw [force_eq] at h
    generalize top c = S0 at h
    obtain ⟨h1, D', h2⟩ := tok_sound (x := x) hE hn h
    rw [force_eq] at h2
    by_cases ho : Mem (orb tw S0) S
    · refine clos_bs hsym ht (fun S' _ hS' => ?_) S hS ho
      rw [mem_lor, Mem, Mem, testBit_low, testBit_pow2, decide_eq_true_eq] at hS'
      rcases hS' with hS' | hS'
      · obtain rfl : S0 = S' := by have : S0 + 64 = S' + 64 := hS'; omega
        exact h1
      · simp at hS'
    · exact ih _ _ h2 S hS (mem_tag.mpr (mem_minus.mpr ⟨hm, ho⟩))

lemma sizes_conv (i : ℕ) : ∀ j S, (nth (sizes i) j).testBit S = true → S < 2 ^ i ∧ cnt (tb S) i = j := by
  have aux : ∀ (p : ℕ) (l : List ℕ) (prev : ℕ), ∀ j,
      nth ((List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x) l :
        ℕ → List ℕ) prev) j = if j < l.length then Nat.lor (nth l j) (Nat.shiftLeft (nth (prev :: l) j) p)
          else 0 := by
    intro p l
    induction l with
    | nil => exact fun prev j => rfl
    | cons x l ih =>
      intro prev j
      cases j with
      | zero => rfl
      | succ j =>
        refine (ih x j).trans ?_
        simp only [List.length_cons, Nat.add_lt_add_iff_right]
        rfl
  induction i with
  | zero =>
    intro j S h
    match j, h with
    | 0, h =>
      rw [show nth (sizes 0) 0 = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_true_eq] at h
      exact ⟨by rw [← h]; norm_num, rfl⟩
    | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h => exact absurd h (by rw [show nth (sizes 0) _ = 0 from rfl]; simp)
    | j + 8, h => exact absurd h (by rw [show nth (sizes 0) (j + 8) = 0 from rfl]; simp)
  | succ i ih =>
    intro j S h
    have e : sizes (i + 1) = (List.rec (fun _ => []) (fun x _ ih prev =>
        Nat.lor x (Nat.shiftLeft prev (Nat.pow 2 i)) :: ih x) (sizes i) : ℕ → List ℕ) 0 := by
      rw [show sizes (i + 1) = force (Nat.pow 2 i) fun p =>
        nfN ((List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x)
          (sizes i) : ℕ → List ℕ) 0) fun l => l from rfl, force_eq, nfN_eq]
    rw [e, aux] at h
    split_ifs at h
    swap
    · simp at h
    rw [testBit_lor, testBit_shl, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [show cnt (tb S) (i + 1) = Bool.rec (cnt (tb S) i) (Nat.succ (cnt (tb S) i)) (tb S i) from rfl,
      brec_eq, tb_eq, pow_succ]
    rcases h with h | ⟨h1, h⟩
    · obtain ⟨h1, h2⟩ := ih j S h
      rw [if_neg (by rw [Nat.testBit_lt_two_pow h1]; simp)]
      exact ⟨by omega, h2⟩
    · cases j with
      | zero => exact absurd h (by simp [nth])
      | succ j =>
        obtain ⟨h2, h3⟩ := ih j _ h
        obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ^ i ≤ S from h1)
        rw [show 2 ^ i + T - Nat.pow 2 i = T by change 2 ^ i + T - 2 ^ i = T; omega] at h2 h3
        rw [if_pos (by rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h2]; rfl)]
        have hc : cnt (tb (2 ^ i + T)) i = cnt (tb T) i := by
          rw [cnt_eq, cnt_eq]
          congr 1
          refine Finset.filter_congr fun x hx => ?_
          rw [tb_eq, tb_eq, Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hx)]
        exact ⟨by omega, by rw [hc, h3]⟩

lemma szUnion_conv {i lo S : ℕ} (hi : ℕ) (h : (szUnion (sizes i) lo hi).testBit S = true) :
    lo ≤ cnt (tb S) i := by
  induction hi with
  | zero => exact absurd h (by simp [szUnion])
  | succ hi ih =>
    rw [show szUnion (sizes i) lo (hi + 1) = Bool.rec (szUnion (sizes i) lo hi)
      (Nat.lor (szUnion (sizes i) lo hi) ((sizes i).getD hi 0)) (Nat.ble lo hi) from rfl, brec_eq] at h
    split_ifs at h with hl
    · rw [testBit_lor, Bool.or_eq_true, ← nth_eq] at h
      rcases h with h | h
      · exact ih h
      · rw [(sizes_conv i hi S h).2]; exact Nat.ble_eq.mp hl
    · exact ih h

lemma mem_shl {A S : ℕ} : Mem (Nat.shiftLeft A 64) S ↔ A.testBit S = true := by
  rw [Mem, testBit_shl, Nat.add_sub_cancel]; simp

lemma Pt.start (hE : Env TR G W) {f : ℕ → Fin 19} (hf : Pt G W x n g f) :
    Mem (degs (sizes n) g n n (closed g n n
      (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion (sizes n) 0 7) 64)))) (cone G n f x) := by
  have hc := hf.degx hE
  have h6 : G.degree x ≤ 6 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine hE.n7 _ (fun y hy => (hE.dom _ _ ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)).2) ?_
    intro a ha b hb
    rw [SimpleGraph.mem_neighborFinset] at ha hb
    exact hE.tri x a b ha hb
  have h0 : Mem (closed g n n (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion (sizes n) 0 7) 64)))
      (cone G n f x) := by
    refine closed_spec n _ (mem_lor.mpr (Or.inr (mem_shl.mpr ?_))) fun y hy hb => ?_
    · exact szUnion_spec (sizes n) 0 7 (cnt (tb (cone G n f x)) n) (by omega) (by omega) _
        ((sizes_spec n).2 (cnt (tb (cone G n f x)) n) (by omega) _ (cone_lt _ _ _ _) rfl)
    have h3 : ¬ G.Adj x (f y) := by
      intro h
      have := hb y hy (by rw [testBit_lor, testBit_pow2]; simp)
      rw [testBit_cone.mpr ⟨hy, h⟩, Nat.zero_testBit] at this
      exact absurd this (by simp)
    obtain ⟨z, h4, h5⟩ := hE.sat x hf.xW (f y) (hf.mem y hy).1 (hf.mem y hy).2.symm h3
    obtain ⟨k, hk, rfl⟩ := hf.surj z (hE.dom _ _ h4).2 (fun h => G.irrefl (h ▸ h4))
    have h6 : (nth g y).testBit k = true := by
      by_contra h
      exact hf.nadj y hy k hk (fun h' => G.irrefl (h' ▸ h5)) (by simpa using h) h5
    have := hb k hk (by rw [testBit_lor, h6, Bool.true_or])
    rw [testBit_cone.mpr ⟨hk, h4⟩, Nat.zero_testBit] at this
    exact absurd this (by simp)
  have key : ∀ k ≤ n, ∀ c, Mem c (cone G n f x) → Mem (degs (sizes n) g n k c) (cone G n f x) := by
    intro k
    induction k with
    | zero => exact fun _ c h => h
    | succ i ih =>
      intro hi c h
      have hin : i < n := by omega
      rw [show degs (sizes n) g n (i + 1) c = force (cnt (tb (nth g i)) n) fun r =>
        force (Nat.shiftLeft (szUnion (sizes n) (Nat.succ r) 7) 64) fun G1 =>
        force (Nat.shiftLeft (szUnion (sizes n) (Nat.succ (Nat.succ r)) 7) 64) fun G2 =>
        force (minus c (Nat.land G1 (prod 0 (Nat.pow 2 i) 0 n))) fun c1 =>
        force (minus c1 (Nat.land G2 (prod 0 (Nat.pow 2 i) (Nat.pow 2 i) n))) (degs (sizes n) g n i)
        from rfl]
      simp only [force_eq]
      have hd : G.degree x ≤ cnt (tb (nth g i)) n + if G.Adj x (f i) then 1 else 0 := by
        refine (hf.min _ (hf.mem i hin).1).trans ?_
        have hsub : G.neighborFinset (f i) ⊆ (((Finset.range n).filter fun j =>
            tb (nth g i) j = true).image f) ∪ (if G.Adj x (f i) then {x} else ∅) := by
          intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          by_cases hyx : y = x
          · subst hyx
            rw [if_pos hy.symm]; simp
          · obtain ⟨j, hj, rfl⟩ := hf.surj y (hE.dom _ _ hy).2 hyx
            refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, ?_, rfl⟩)
            rw [Finset.mem_filter, Finset.mem_range, tb_eq]
            refine ⟨hj, ?_⟩
            by_contra hb
            exact hf.nadj i hin j hj (by rintro rfl; exact G.irrefl hy) (by simpa using hb) hy
        rw [← SimpleGraph.card_neighborFinset_eq_degree, cnt_eq]
        refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
        refine Nat.add_le_add Finset.card_image_le ?_
        split_ifs <;> simp
      rw [← hc] at hd
      refine ih (by omega) _ (mem_minus.mpr ⟨mem_minus.mpr ⟨h, fun h1 => ?_⟩, fun h1 => ?_⟩)
      · obtain ⟨h2, h3⟩ := mem_land.mp h1
        have h4 := szUnion_conv 7 (mem_shl.mp h2)
        rw [Mem, testBit_prod] at h3
        have h5 := h3.2 i hin (by rw [testBit_pow2]; simp)
        rw [Nat.zero_testBit, ← Bool.not_eq_true, testBit_cone] at h5
        rw [if_neg (fun h => h5 ⟨hin, h⟩)] at hd
        have : cnt (tb (nth g i)) n + 1 ≤ cnt (tb (cone G n f x)) n := h4
        omega
      · obtain ⟨h2, h3⟩ := mem_land.mp h1
        have h4 : cnt (tb (nth g i)) n + 1 + 1 ≤ cnt (tb (cone G n f x)) n := szUnion_conv 7 (mem_shl.mp h2)
        split_ifs at hd <;> omega
  exact key n le_rfl _ h0

lemma na9_of_symTR {TR : List ℕ} (hTR : SymTR TR) : ∀ i j, NA TR 9 i j → NA TR 9 j i := by
  rintro i j ⟨h1, h2, h3, h4⟩
  have := hTR.2 i j ⟨by omega, by omega, h3, h4⟩
  exact ⟨h2, h1, h3.symm, this.2.2.2⟩

lemma na7 (i j : ℕ) (hi : i < 7) (hj : j < 7) (hij : i ≠ j) : NA R7 7 i j := by
  refine ⟨hi, hj, hij, ?_⟩
  have : ∀ i < 7, R7.getD i 0 = 0 := by decide
  rw [this i hi, Nat.zero_testBit]

lemma Env.no7 (hE : Env TR G W) : ¬ ∃ h : ℕ → Fin 19, (∀ i < 7, ∀ j < 7, h i = h j → i = j) ∧
    (∀ i j, NA R7 7 i j → ¬ G.Adj (h i) (h j)) ∧ ∀ i < 7, h i ∈ W := by
  rintro ⟨h, h1, h2, h3⟩
  have := hE.n7 ((Finset.range 7).image h) (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact h3 i (Finset.mem_range.mp hi)) (by
      intro a ha b hb
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      by_cases hij : i = j
      · subst hij; exact G.irrefl
      · exact h2 i j (na7 i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij))
  rw [Finset.card_image_of_injOn] at this
  · simp at this
  · intro i hi j hj h
    exact h1 i (by simpa using hi) j (by simpa using hj) h

lemma ext_sound (hTR : SymTR TR) (hE : Env TR G W) (hn : n < 19) {L : List ℕ}
    {Tb : Tab} {M N : ℕ} (h : ext Tb n L (sizes n) (pats (TR.take 9) 9) (pats R7 7) (Nat.lor 18446744073709551615
      (Nat.shiftLeft (szUnion (sizes n) 0 7) 64)) M N = true) {f : ℕ → Fin 19}
    (hf : Pt G W x n (rowsOf M n) f) : Goal G W (n + 1) L := by
  rw [ext] at h
  generalize readG (pats (TR.take 9) 9) (pats R7 7) Tb M n N = z at h
  obtain ⟨gs, D⟩ := z
  dsimp only at h
  rw [nfN_eq, brec_true] at h
  obtain ⟨hsym, h⟩ := h
  have hsym := symB_sound hsym
  obtain ⟨tw, h1, h2⟩ := twins_sound n le_rfl [] (by simp) h
  have hlen9 : (TR.take 9).length = 9 := by rw [List.length_take, hTR.1]; decide
  have ht9 : ∀ i < 9, (TR.take 9).getD i 0 = TR.getD i 0 := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by rw [hTR.1]; omega), List.getElem_take]
  have hE9 := hE.n9
  obtain ⟨k1, ts, h3, h4⟩ := facts1_sound (x := x) (g := rowsOf M n) (Z := Goal G W (n + 1) L) hE
    (R := TR.take 9) (r := 9) hlen9 (by
      intro i j h
      have := na9_of_symTR hTR i j ⟨h.1, h.2.1, h.2.2.1, by rw [← ht9 i h.1]; exact h.2.2.2⟩
      exact ⟨this.1, this.2.1, this.2.2.1, by rw [ht9 j h.2.1]; exact this.2.2.2⟩) (by
      rintro ⟨h, p1, p2, p3⟩
      refine hE9 ⟨h, p1, fun i j hij => p2 i j ⟨hij.1, hij.2.1, hij.2.2.1, ?_⟩, p3⟩
      rw [ht9 i hij.1]; exact hij.2.2.2) (by omega) gs.1 0 [] _ (fun S _ h => by simp [Mem] at h) h1
  obtain ⟨k2, ts2, h5, h6⟩ := facts1_sound (x := x) (g := rowsOf M n) (Z := Goal G W (n + 1) L) hE
    (R := R7) (r := 7) rfl (fun i j h => na7 j i h.2.1 h.1 h.2.2.1.symm) hE.no7 (by omega) gs.2 k1 [] _ h4 h3
  rw [force_eq, force_eq, force_eq] at h5
  by_cases hk : Mem (clos tw k2) (cone G n f x)
  · exact clos_bs hsym h2 h6 _ (cone_lt _ _ _ _) hk f hf rfl
  · exact loopE_sound hE hsym h2 hn 5000 _ _ h5 _ (cone_lt _ _ _ _)
      (mem_minus.mpr ⟨hf.start hE, hk⟩) f hf rfl

end

lemma run_sound {p : ℕ → ℕ → Bool} (c : ℕ) : ∀ L D, run p c L D = true →
    ∀ j < c, ∃ N, p (L.getD j 0) N = true := by
  induction c with
  | zero => intro L D _ j hj; omega
  | succ c ih =>
    intro L D h j hj
    match L, D, h with
    | [], _, h => exact absurd h Bool.false_ne_true
    | _ :: _, [], h => exact absurd h Bool.false_ne_true
    | G :: L, N :: D, h =>
      have h2 := brec_true.mp (show (Bool.rec false (run p c L D) (force G fun G => p G N) : Bool) = true from h)
      cases j with
      | zero => exact ⟨N, by simpa using h2.1⟩
      | succ j => simpa using ih L D h2.2 j (by omega)

lemma dropL_getD (a : ℕ) (L : List ℕ) (j : ℕ) : (dropL a L).getD j 0 = L.getD (a + j) 0 := by
  have h : dropL a L = L.drop a := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [show dropL (a + 1) L = List.rec [] (fun _ r _ => r) (dropL a L) from rfl, ih, ← List.tail_drop]
      cases L.drop a <;> rfl
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

def Rng (p : ℕ → Prop) (L : List ℕ) (a b : ℕ) : Prop := ∀ i, a ≤ i → i < b → p (L.getD i 0)

theorem Rng.trans {p : ℕ → Prop} {L : List ℕ} {a b c : ℕ} (h : Rng p L a b) (h' : Rng p L b c) : Rng p L a c :=
  fun i h1 h2 => by
  by_cases hb : i < b
  exacts [h i h1 hb, h' i (by omega) h2]

theorem Rng.mem {p : ℕ → Prop} {L : List ℕ} {c : ℕ} (h : Rng p L 0 c) (hl : L.length = c) : ∀ M ∈ L, p M := by
  intro M hM
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hM
  rw [← List.getD_eq_getElem _ 0 hi]
  exact h i (Nat.zero_le _) (hl ▸ hi)

lemma rng_run {p : ℕ → ℕ → Bool} {q : ℕ → Prop} (hq : ∀ M N, p M N = true → q M) {a c : ℕ} {L D : List ℕ}
    (h : run p c (dropL a L) (dropL a D) = true) : Rng q L a (a + c) := by
  intro i h1 h2
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨N, h3⟩ := run_sound c _ _ h j (by omega)
  rw [dropL_getD] at h3
  exact hq _ N h3

def Done (TR : List ℕ) (Tb : Tab) (n : ℕ) (L : List ℕ) (M : ℕ) : Prop := ∃ N, ext Tb n L (sizes n) (pats (TR.take 9) 9)
  (pats R7 7) (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion (sizes n) 0 7) 64)) M N = true

theorem exts_done {TR : List ℕ} {Tb : Tab} {n a c : ℕ} {L L0 D : List ℕ} (h : exts TR Tb n L L0 D a c = true) :
    Rng (Done TR Tb n L) L0 a (a + c) := by
  rw [exts, nfN_eq, nfN_eq, nfN_eq, force_eq, nfN_eq] at h
  exact rng_run (fun M N h => ⟨N, h⟩) h

def Cov (TR : List ℕ) (n : ℕ) (L : List ℕ) : Prop := ∀ (G : SimpleGraph (Fin 19)) (W : Finset (Fin 19)), W.card = n → Tri G →
  (¬ ∃ h : ℕ → Fin 19, (∀ i < 9, ∀ j < 9, h i = h j → i = j) ∧
    (∀ i j, NA TR 9 i j → ¬ G.Adj (h i) (h j)) ∧ ∀ i < 9, h i ∈ W) →
  (∀ J ⊆ W, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card ≤ 6) → Goal G W n L

lemma cov_one {TR : List ℕ} : Cov TR 1 [0] := by
  intro G W hW _ _ _
  obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hW
  refine ⟨0, by simp, fun _ => y, ⟨fun i hi j hj _ => by omega, fun i hi j hj hij => absurd hij (by omega)⟩,
    fun i _ => by simp⟩

theorem cov_step {TR : List ℕ} (hTR : SymTR TR) {Tb : Tab} {n c : ℕ} {L0 L : List ℕ}
    (hn : n < 19) (hl : L0.length = c) (h : Rng (Done TR Tb n L) L0 0 c) (hc : Cov TR n L0) :
    Cov TR (n + 1) L := by
  intro G0 W hW htri h9 h7
  let P : SimpleGraph (Fin 19) → Prop := fun K => Tri K ∧ (∀ a b, K.Adj a b → a ∈ W ∧ b ∈ W) ∧
    ∀ a ∈ W, ∀ b ∈ W, G0.Adj a b → K.Adj a b
  let K0 : SimpleGraph (Fin 19) := SimpleGraph.mk (fun a b => G0.Adj a b ∧ a ∈ W ∧ b ∈ W)
    ⟨fun a b h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩ ⟨fun a h => G0.irrefl h.1⟩
  have hK0 : P K0 := ⟨fun x y z h1 h2 h3 => htri x y z h1.1 h2.1 h3.1, fun a b h => h.2,
    fun a ha b hb h => ⟨h, ha, hb⟩⟩
  obtain ⟨K, hK, hmax⟩ := Finite.exists_le_maximal (p := P) hK0
  obtain ⟨⟨k1, k2, k3⟩, hmax⟩ := hmax
  have hE : Env TR K W := by
    refine ⟨k1, k2, fun a ha b hb hab hn => ?_, ?_, ?_⟩
    · by_contra hno
      push Not at hno
      have hP : P (K ⊔ SimpleGraph.edge a b) := by
        refine ⟨?_, ?_, fun x hx y hy h => Or.inl (k3 x hx y hy h)⟩
        · intro x y z h1 h2 h3
          simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at h1 h2 h3
          have hno' : ∀ z, K.Adj a z → K.Adj b z → False := hno
          have s := fun x y => K.adj_comm x y
          rcases h1 with h1 | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h1'⟩ <;>
          rcases h2 with h2 | ⟨⟨h2a, h2b⟩ | ⟨h2a, h2b⟩, h2'⟩ <;>
          rcases h3 with h3 | ⟨⟨h3a, h3b⟩ | ⟨h3a, h3b⟩, h3'⟩ <;> subst_vars <;>
          first
            | exact k1 _ _ _ h1 h2 h3
            | exact (K.irrefl h1).elim
            | exact (K.irrefl h2).elim
            | exact (K.irrefl h3).elim
            | exact absurd rfl ‹_›
            | exact hno' _ (by assumption) (by assumption)
            | exact hno' _ ((s _ _).mp (by assumption)) (by assumption)
            | exact hno' _ (by assumption) ((s _ _).mp (by assumption))
            | exact hno' _ ((s _ _).mp (by assumption)) ((s _ _).mp (by assumption))
        · intro x y h
          simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at h
          rcases h with h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
          exacts [k2 x y h, ⟨ha, hb⟩, ⟨hb, ha⟩]
      have := hmax hP le_sup_left (show (K ⊔ SimpleGraph.edge a b).Adj a b by
        simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj, hab])
      exact hn this
    · rintro ⟨h, p1, p2, p3⟩
      exact h9 ⟨h, p1, fun i j hij ha => p2 i j hij (k3 _ (p3 i hij.1) _ (p3 j hij.2.1) ha), p3⟩
    · exact fun J hJ hi => h7 J hJ fun a ha b hb h => hi a ha b hb (k3 a (hJ ha) b (hJ hb) h)
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image W (fun v => K.degree v)
    (Finset.card_pos.mp (by omega))
  obtain ⟨M, hM, f, hf, hfW⟩ := hc K (W.erase x) (by rw [Finset.card_erase_of_mem hx]; omega) k1
    (fun ⟨h, p1, p2, p3⟩ => hE.n9 ⟨h, p1, p2, fun i hi => Finset.mem_of_mem_erase (p3 i hi)⟩)
    (fun J hJ => hE.n7 J (hJ.trans (Finset.erase_subset _ _)))
  obtain ⟨N, hext⟩ := h.mem hl M hM
  have hPt : Pt K W x n (rowsOf M n) f := by
    refine ⟨hf, fun i hi => ⟨Finset.mem_of_mem_erase (hfW i hi), Finset.ne_of_mem_erase (hfW i hi)⟩, hx, ?_, hmin⟩
    intro z hz hzx
    have : (Finset.range n).image f = W.erase x := by
      refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
        exact hfW i (Finset.mem_range.mp hi)
      · rw [Finset.card_image_of_injOn, Finset.card_range, Finset.card_erase_of_mem hx]
        · omega
        · intro i hi j hj h
          exact hf.inj i (by simpa using hi) j (by simpa using hj) h
    obtain ⟨i, hi, e⟩ := Finset.mem_image.mp (this ▸ Finset.mem_erase.mpr ⟨hzx, hz⟩ : z ∈ (Finset.range n).image f)
    exact ⟨i, Finset.mem_range.mp hi, e⟩
  obtain ⟨M', hM', h', hb, hw⟩ := ext_sound hTR hE hn hext hPt
  exact ⟨M', hM', h', ⟨hb.inj, fun i hi j hj hij hbit ha =>
    hb.nadj i hi j hj hij hbit (k3 _ (hw i hi) _ (hw j hj) ha)⟩, hw⟩

noncomputable def segR (TR : List ℕ) (Tb : Tab) (m d : ℕ) (L D : List ℕ) (a c : ℕ) : Bool :=
  nfN (pats TR 10) fun P10 => nfN (pats R8 8) fun P8 =>
  run (fun G N => Prod.rec (fun gs N => cut N (Nat.succ m) fun x D => seg TR m d G gs x [] [] false D) (readG P10 P8 Tb G m N)) c
    (dropL a L) (dropL a D)

def NoCfg (TR : List ℕ) (m d G0 : ℕ) : Prop := ∀ (G : SimpleGraph (Fin 19)) (v : Fin 19), Ctx TR G v d → G.degree v = d →
  ∀ f, ¬ Cfg G v m (rowsOf G0 m) f

theorem segR_sound {TR : List ℕ} (hTR : SymTR TR) {Tb : Tab} {m d a c : ℕ} {L D : List ℕ} (hm : m < 20) (hd : 0 < d)
    (h : segR TR Tb m d L D a c = true) : Rng (NoCfg TR m d) L a (a + c) := by
  rw [segR, nfN_eq, nfN_eq] at h
  refine rng_run (fun G N h => ?_) h
  generalize readG (pats TR 10) (pats R8 8) Tb G m N = z at h
  obtain ⟨gs, N⟩ := z
  dsimp only at h
  rw [cut, force_eq, force_eq] at h
  exact fun K v hK hdeg f => seg_done hTR hm hd h K v hK hdeg f

def Occ (mask : ℕ) (C : SimpleGraph (Fin 19)) : Prop :=
  ∃ f : Fin 10 ↪ Fin 19, ∀ i j, i < j → mask.testBit (i.val * 10 + j.val) = false → ¬ C.Adj (f i) (f j)

lemma occ_of {C : SimpleGraph (Fin 19)} {mask : ℕ} {TR : List ℕ}
    (hTR : ∀ i < 10, ∀ j < 10, i < j → mask.testBit (i * 10 + j) = false → (TR.getD i 0).testBit j = false)
    (h : ∃ h : ℕ → Fin 19, (∀ i < 10, ∀ j < 10, h i = h j → i = j) ∧
      ∀ i j, NA TR 10 i j → ¬ C.Adj (h i) (h j)) : Occ mask C := by
  obtain ⟨h, h1, h2⟩ := h
  refine ⟨⟨fun i => h i.val, fun i j hij => Fin.ext (h1 i i.isLt j j.isLt hij)⟩, fun i j hij hb => ?_⟩
  exact h2 i j ⟨i.isLt, j.isLt, Nat.ne_of_lt hij, hTR i i.isLt j j.isLt hij hb⟩

lemma tri_of {C : SimpleGraph (Fin 19)} (hC : C.CliqueFree 3) : Tri C := fun x y z h1 h2 h3 =>
  hC {x, y, z} (is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩)

lemma ctx_of {C : SimpleGraph (Fin 19)} {mask : ℕ} {TR : List ℕ}
    (hTR : ∀ i < 10, ∀ j < 10, i < j → mask.testBit (i * 10 + j) = false → (TR.getD i 0).testBit j = false)
    (hC : C.CliqueFree 3)
    (hm : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) (h7 : ∀ v, C.degree v ≤ 7)
    (ha : ∀ J : Finset (Fin 19), C.IsIndepSet (J : Set (Fin 19)) → J.card ≤ 7)
    (ho : ¬ Occ mask C) {v : Fin 19} (hv : ∀ w, C.degree v ≤ C.degree w) : Ctx TR C v (C.degree v) := by
  refine ⟨tri_of hC, hm, h7, hv, fun h => ho (occ_of hTR h), ?_⟩
  rintro ⟨h, h1, h2⟩
  have h3 := ha ((Finset.range 8).image h) (by
    intro a ha b hb hab
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    have key : ∀ i < 8, R8.getD i 0 = 0 := by decide
    exact h2 i j ⟨hi, hj, fun h => hab (by rw [h]), by rw [key i hi, Nat.zero_testBit]⟩)
  rw [Finset.card_image_of_injOn] at h3
  · simp at h3
  · intro i hi j hj h
    exact h1 i (by simpa using hi) j (by simpa using hj) h

def Fit (C : SimpleGraph (Fin 19)) (v : Fin 19) (m N : ℕ) (f : ℕ → Fin 19) : Prop :=
  (∀ i < m, ∀ j < m, f i = f j → i = j) ∧ (∀ x, (x ≠ v ∧ ¬ C.Adj v x) ↔ ∃ i < m, f i = x) ∧
    ∀ i < m, ∀ j < m, C.Adj (f i) (f j) → N.testBit (m * i + j) = true

lemma cfg_of {C : SimpleGraph (Fin 19)} {v : Fin 19} {m N : ℕ} {f : ℕ → Fin 19} (h : Fit C v m N f) :
    Cfg C v m (rowsOf N m) f := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨h1, fun i hi j hj _ hb ha => ?_⟩, fun i hi => ((h2 _).mpr ⟨i, hi, rfl⟩).1,
    fun i hi => ((h2 _).mpr ⟨i, hi, rfl⟩).2, fun x hx hv => (h2 x).mp ⟨hx, hv⟩⟩
  rw [testBit_rows hi hj, h3 i hi j hj ha] at hb
  simp at hb

lemma occ_of_noCfg {C : SimpleGraph (Fin 19)} {mask : ℕ} {TR : List ℕ}
    (hTR : ∀ i < 10, ∀ j < 10, i < j → mask.testBit (i * 10 + j) = false → (TR.getD i 0).testBit j = false)
    (hC : C.CliqueFree 3)
    (hm : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) (h7 : ∀ v, C.degree v ≤ 7)
    (ha : ∀ J : Finset (Fin 19), C.IsIndepSet (J : Set (Fin 19)) → J.card ≤ 7)
    {v : Fin 19} (hv : ∀ w, C.degree v ≤ C.degree w) {m d N : ℕ} (hd : C.degree v = d) (hN : NoCfg TR m d N)
    {f : ℕ → Fin 19} (hf : Fit C v m N f) : Occ mask C := by
  by_contra ho
  subst hd
  exact hN C v (ctx_of hTR hC hm h7 ha ho hv) rfl f (cfg_of hf)

lemma parity {C : SimpleGraph (Fin 19)} (h7 : ∀ v, C.degree v ≤ 7) {v : Fin 19}
    (hv : ∀ w, C.degree v ≤ C.degree w) : C.degree v ≤ 6 := by
  by_contra hn
  have h1 := C.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl fun w _ => (show C.degree w = 7 by have := h7 w; have := hv w; omega)] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  omega

noncomputable def nonN (C : SimpleGraph (Fin 19)) (v : Fin 19) : Finset (Fin 19) :=
  Finset.univ.filter fun x => x ≠ v ∧ ¬ C.Adj v x

lemma nonN_card (C : SimpleGraph (Fin 19)) (v : Fin 19) : C.degree v + (nonN C v).card = 18 := by
  have h1 : (nonN C v) = (insert v (C.neighborFinset v))ᶜ := by
    ext x; simp [nonN]
  rw [h1, Finset.card_compl, Finset.card_insert_of_notMem (by simp), C.card_neighborFinset_eq_degree]
  have : C.degree v < 19 := by simpa using C.degree_lt_card_verts v
  simp only [Fintype.card_fin]
  omega

lemma goal_of {C : SimpleGraph (Fin 19)} {mask : ℕ} {TR : List ℕ}
    (hTR : ∀ i < 10, ∀ j < 10, i < j → mask.testBit (i * 10 + j) = false → (TR.getD i 0).testBit j = false)
    (hC : C.CliqueFree 3)
    (ha : ∀ J : Finset (Fin 19), C.IsIndepSet (J : Set (Fin 19)) → J.card ≤ 7) (ho : ¬ Occ mask C) {v : Fin 19}
    {n : ℕ} {L : List ℕ} (hL : Cov TR n L) {W : Finset (Fin 19)} (hW : W ⊆ nonN C v) (hc : W.card = n) :
    Goal C W n L := by
  have hv : ∀ x ∈ W, x ≠ v ∧ ¬ C.Adj v x := fun x hx => (Finset.mem_filter.mp (hW hx)).2
  refine hL C W hc (tri_of hC) ?_ ?_
  · rintro ⟨h, h1, h2, h3⟩
    refine ho (occ_of hTR ⟨fun i => if i < 9 then h i else v, ?_, ?_⟩)
    · intro i hi j hj hij
      dsimp only at hij
      split_ifs at hij with a b b
      exacts [h1 i a j b hij, absurd hij (hv _ (h3 i a)).1, absurd hij.symm (hv _ (h3 j b)).1, by omega]
    · rintro i j ⟨hi, hj, hij, hb⟩
      dsimp only
      split_ifs with a b b
      · exact h2 i j ⟨a, b, hij, hb⟩
      · exact fun h => (hv _ (h3 i a)).2 h.symm
      · exact (hv _ (h3 j b)).2
      · exact C.irrefl
  · intro J hJ hi
    have hvJ : v ∉ J := fun h => (hv v (hJ h)).1 rfl
    have := ha (insert v J) (by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · exact (hv y (hJ hy)).2
      · exact fun h => (hv x (hJ hx)).2 h.symm
      · exact hi x hx y hy)
    rw [Finset.card_insert_of_notMem hvJ] at this
    omega

lemma fit_of {C : SimpleGraph (Fin 19)} {v : Fin 19} {n : ℕ} {L : List ℕ} (hc : (nonN C v).card = n)
    (h : Goal C (nonN C v) n L) : ∃ M ∈ L, ∃ f, Fit C v n M f := by
  obtain ⟨M, hM, f, hf, hW⟩ := h
  have hi : (Finset.range n).image f = nonN C v := by
    refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      exact hW i (Finset.mem_range.mp hi)
    · rw [Finset.card_image_of_injOn, Finset.card_range, hc]
      intro i hi j hj h
      exact hf.inj i (by simpa using hi) j (by simpa using hj) h
  refine ⟨M, hM, f, hf.inj, fun x => ?_, fun i hi j hj ha => ?_⟩
  · have : x ∈ nonN C v ↔ x ∈ (Finset.range n).image f := by rw [hi]
    simpa [nonN] using this
  · by_contra hb
    refine hf.nadj i hi j hj (by rintro rfl; exact C.irrefl ha) ?_ ha
    rw [testBit_rows hi hj]; simpa using hb

lemma mtf_common_nbr {C : SimpleGraph (Fin 19)}
    (hmax : Maximal (fun D : SimpleGraph (Fin 19) => D.CliqueFree 3) C)
    (u v : Fin 19) (hne : u ≠ v) (hn : ¬ C.Adj u v) : ∃ w, C.Adj u w ∧ C.Adj v w := by
  by_contra hno
  push Not at hno
  have hcf : (C ⊔ SimpleGraph.edge u v).CliqueFree 3 := by
    intro s hs
    obtain ⟨a, b, c, hab, hbc, hac, rfl⟩ := SimpleGraph.is3Clique_iff.mp hs
    simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at hab hbc hac
    have htri := tri_of hmax.prop
    have scomm := fun x y => C.adj_comm x y
    rcases hab with hab | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩ <;>
    rcases hbc with hbc | ⟨⟨h2a, h2b⟩ | ⟨h2a, h2b⟩, -⟩ <;>
    rcases hac with hac | ⟨⟨h3a, h3b⟩ | ⟨h3a, h3b⟩, -⟩ <;> subst_vars <;>
    first
      | exact htri _ _ _ hab hbc hac
      | exact (C.irrefl hab).elim
      | exact (C.irrefl hbc).elim
      | exact (C.irrefl hac).elim
      | exact absurd rfl ‹_›
      | exact hno _ (by assumption) (by assumption)
      | exact hno _ ((scomm _ _).mp (by assumption)) (by assumption)
      | exact hno _ (by assumption) ((scomm _ _).mp (by assumption))
      | exact hno _ ((scomm _ _).mp (by assumption)) ((scomm _ _).mp (by assumption))
  exact hn (hmax.eq_of_le hcf le_sup_left ▸ (show (C ⊔ SimpleGraph.edge u v).Adj u v by
    simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj, hne]))

lemma deg_le_seven {C : SimpleGraph (Fin 19)} (hC : C.CliqueFree 3)
    (ha : ∀ J : Finset (Fin 19), C.IsIndepSet (J : Set (Fin 19)) → J.card ≤ 7) (v : Fin 19) :
    C.degree v ≤ 7 := by
  rw [← C.card_neighborFinset_eq_degree]
  exact ha (C.neighborFinset v) fun a ha b hb hne hab =>
    tri_of hC v a b (SimpleGraph.mem_neighborFinset _ _ _ |>.mp ha)
      (SimpleGraph.mem_neighborFinset _ _ _ |>.mp hb) hab

lemma tr0_spec : ∀ i < 10, ∀ j < 10, i < j →
    (618970019714747783169716278 : ℕ).testBit (i * 10 + j) = false → (TR0.getD i 0).testBit j = false := by decide

lemma tr1_spec : ∀ i < 10, ∀ j < 10, i < j →
    (72057645653176374 : ℕ).testBit (i * 10 + j) = false → (TR1.getD i 0).testBit j = false := by decide


def Tb_0 : Tab := (
  0x4102593876532091487653120948767613092548986302514798723051469871305246987530214698542301769862305147975302148697310524869741523086975130248675412930865432190876987302514674152930867513092486984230517654023918763102594876985230147697130524864312590876530291487665302914872103594876320591487698130254765203914876432059187654312908769823051476732105948643215908764125930876532109487654320918767213059486430259187621305948766302951487652309148752309148764230591876230591487672305914865032914876730259148613025948769302514876403259187630259148769302514768973025146898302514769630251478942305176891302547689523014768903251476892305147689876543210,
  0xf9532f400ffff9831cff642f300ff962f300ff976f300fff30228cffff9821cffff8911c76543f50195421f500ff632f300fff5232f8f6320f400ff630f354f5421f400ff963f300fff30238cfff213200ff765f401ffff3228c98731f500ff521f300f7310f400f7630f400f9876f400f9864f400ff641f300ffff3238cffff533f898631f50097310f5d0f9865f400ff971f4a0f9863f4ecf6310f400f9630f400ff952f300ffff2338cffff20100ff4213470ff521f400f9421f400ff941f300f9632f400ff763f300fff305298f9431f400ff974f300ffff313a8ffff01100f9843f400ffff353f8f7431f400f7641f400f9754f400ff751f4b4f9730f400ff421f300fff76f201fff3013a8fff5132f4ff961f300ff983f41cff982f478f9832f400ff3201400ff630f454f9542f400ff631f300fffff534cfff543264f9764f400f9521f400fffff9430ffff43380ffff34380fffff2344ffff352f8f9531f400f9310f400fff543464fff76f301ff975f3d4fff635300f7631f400f9841f400f9821f400f9761f400ff951f300ff731f300fffff7301f9851f400f9631f400fff5233f8fffff1334fff635200ff984f3b0ff973f300ff931f300fff213300ff3201300fff321300ffff133a8fffff4348ffff43280fff732200ffff312a8fff420200fff510200ffff132a8fffff322897541f500f9861f400ff7312474ff986f3ecfff321200f9853f400f9831f400f9430f400f9830f41cfff30445cfff732300ff7302300fffff7338fff4102fcffff532f8ffff21458fff5133f4ff761f3f098630f5ecf9872f4e8f9871f4e4f9875f4e0f9873f4bcf9854f4dcf9862f4d8ff975f4d4f9731f4d0f9741f4ccf9751f4c8ff5423464f7541f4c4ff6305494f542134c0fff305498ff987f3bcff741f3b8ff765f301ff751f3b4ffff56350ffff21358ffff27340fffff9330fffff524cf9842f4b0fff5402acfff3012a8ff541347cf9852f4a4fff712460f73102474ff985f3a4ff971f3a0fff41339cfff543364fff305398ff6305394fff201290ffff2328cfffff2244fffff4248ff981f388fff520284ffff34280f7654f401fffff7201ff541337cffff21158fffff1234fffff6154ff983f31cff982f378fff712360ff7312374ff4213370fff41f36cff5213368ff5423364fff30435cfffff6354fff712260fff30425cffff56250ffff27240ffff21258fffff7238fffff6254fffff9230ffff56150fffff514cfffff4148fffff2144ffff27140ffff0513cfffff7138fffff1134fffff9130fffff7101ffff0412cfffff3128ffffff126ffff7f122ffff8f11effff6f11affff4f116ffff1f112ffff5f10effff0f10affff2f106ffff6f103,
  0x4e05428628431828806233f3c03a51bd32d23f31f12f38f0c00a63832273853112333820bf3b11b50b70af38d38b0be3b423b09e20f3931953981ab1b729922f19c13e3321b629b03f18731604831330f21e28733909f3a93b939e21f33639c1aa2ad19e32631d1b919721b19f1bb39f2a11bf3960bb39239407c1370bd18f31b1a30503a80bc2b13142402072911350ae21308730c0a32a82a030538719d3911070a02380743341a438422307e3191332931b81ba1273293240a428111f1b430613b08f23513c03b38021521d11710f08e3032820ba19b11b09d3992a932138622a0b90aa28b12c09c0ac18614028030018003701711c2a230820a02f2112361b122d0b328a19322630b0a820e1190912282901940402922852391a533819a12d30d0660642192213b011d13a32822901e12b1312a418b21c0b823122e22502b20c29808c11038810e0953891a93a012502a22c30a11803108521411318318218e22202703e1392b018a10c0a901a11a1231a818408411618c2890821281300050580b10a102309319808609839010606838108301d03930401f31232239b0030970b61ad31013d30213f23003d0ad02d23d0ab21a03a09b12600f13619603c02e11520d18501513202502c0960b208b21810d08d2012050701b311e21207812904632020818d1b230101b19920b20909910b0360a50351a00b020418900b1881040891051901211032001012241082021002060261a11a20b43091b000d1810240941240220060280a213419211412200a12003001401103800710900e09220328301609a01c01821603408a11108808110a11202910213803222012a19101223223403333001921008004206001309002104400100900800200c010020004000,
  428,
  0x84c1624901634ae1618802e11ec16084e1600b20e3084161ce41a20e43800fe0d11041610581616381601720d0c806e0c0e1608681614f4160c66d51cb22e0472162cf21600800a25ec160000933d441904f2160c02160822163860161860160c661a04042e00007b0000823080160c181608a61610a81631161615161608ae166c3a161e5a160000b228ae163034161c5216083a16043a16684816280e1624521628521604601608025c0572161c5c1a0002350000572052161558160432180c6619313816000070106c1600c20e106e160d2c2e00140f0dec160cd01a041ed56c64160546162c641608947865f8160cf81604a61620f616323816143a1601560f0c3a16089a180904160000890e3816007c0d00005100bc0f1c7a1a0c16193090161cda1a00040c0410d5000e281c041a18321f005c2808aa166d621608bc1630ae1608042528bc1600006b444816394a16040a1b155a16046816080e1601040dfcda1a096e160cd01b00007904a216216e1638901600005200620d1d04160000563c042e00900d147a1600520f1e381604e816f2381640cc16156e163d1c1a116e16145c16c23816710c16195a16002e0d0c0c1a115816006a0f081e763d1c1900be0d00041220f016082c160c7a1a0c9e1a0ce41a08341618f2161c3416183a160c961b1c801620021f68021f34bc1600004118801f0cb416106a16044e16086c160cf4161ce41b00022810ae16055a160c90161c661a04aa160c3219086216040c1910341618341624ae165d04160ce41b087816092c16844816244816143416001e68186e160c6e16096216046a1608f2160c14160c0a1a0c80713c3a161162160c0c1b0048283d7e1a2104160080137c0e1b00320f19461600a00d201037184e1604901600320e00f20d10901600008500020b00760c1cc21a00007a00c20f01820d18661600e00c0c6016089e7600380d00460d18bc1620105c00a60d040ad5186a1614ae1619561638f416086a1608e81608041f19f81610e81600b2283c481628481600005b1484161884160434165c3a160c9c1b04ae161c101b0464163cc21a015a0d38042e19ec161066167cda1a1c48160d4e16044816088416104e1604021c10f616040419041a2c08901638481600006618ae160958160c101b0864160002090406195c48160c0ed502140d00007200840d18a216046e160c4e16106416081038014a0d15ec1600980d14521608021628341600040f08105c0000800c341618641600780d0c201a103a16089e3801420d15941600040900006108521604781604061b0000480c7a16000064016e0d107a16049e1b040c1b003e0d0000b52c481601840d1c2c1a054e160c841614f2161c201a080a1f1c0419000c0e1084161c101a00003d01620f081037040216086e160408161848161cbc160cae160c021b0000500c961a0466163c0e1b081025144816248016000058047a16089476fc0e1a3c322e08661600100e0956161c0e1b187a16087a16040c1a1052163c2c1a14801600040b080c25055616000005146416040416013c0d00005400860d10801608021f000007003c0d0c2cd508081600041c04101a009c0d1890160c321a0484160c641618521601ec0d08761600006f08801601460d00007c00000018801600004a001e0d0c64d500002700800f00cc0d005c0f200e250000390814160404d50406d50004130414161c0e1a04101b00ae0d0476160c48161c321a049e1a00080d04801601620d0000260c101a0402d5040a1a000003004c0d04041a0c0e1b00321304061a0000230000081c961a00003a015c0d3cda1a00ac0d00003001560d08041600004000002d00820d0000690c2c1a0c801600a40d3c0e1a00005f00002f00760d00003b00140d00021c00004c00520d0000210c0e1a0000060c041a000c0d000e0f00420d00680d006c0d01e40c00160d00007700400d006e0d001a0c00aa0d00003500480d00002a012c0d006a0d00f60d00003400001d01580d00003f00002000002b00100d00060d00000b00700d00001c00a80d00b00d00340d00000400800d002c0d0000aa000a0d00580d000001005c0d00001500000200640d00660d00020d007a0d000024000e0d00040d0000110000d4)

def L1_0 : List Nat := [0]
noncomputable def L2_0 : List Nat := nfN L1_0 fun l => ups 1 1 1 l 0x1
noncomputable def L3_0 : List Nat := nfN L2_0 fun l => ups 2 1 1 l 0x2
noncomputable def L4_0 : List Nat := nfN L3_0 fun l => ups 3 1 2 l 0x2a
noncomputable def L5_0 : List Nat := nfN L4_0 fun l => ups 4 2 3 l 0x5724
noncomputable def L6_0 : List Nat := nfN L5_0 fun l => ups 5 3 4 l 0x3720de6
noncomputable def L7_0 : List Nat := nfN L6_0 fun l => ups 6 4 6 l 0xabc32a293108
noncomputable def L8_0 : List Nat := nfN L7_0 fun l => ups 7 6 9 l 0x33977d0326d1aace37b749
noncomputable def L9_0 : List Nat := nfN L8_0 fun l => ups 8 9 14 l 0xde599cd44cdc7ddec3fa35f603b5b8ad7ce2a6c
noncomputable def L10_0 : List Nat := nfN L9_0 fun l => ups 9 14 25 l 0xc23786253a3c599a12c6871e2c0814472356a1a4ac8c7a0fbd1c4fa754d7bbd06ea1efb66e4df2a3
noncomputable def L11_0 : List Nat := nfN L10_0 fun l => ups 10 25 46 l 0x20be375913afca056377d616dfed5f521c9d2f1fb108cb7c6af9d60ec74fce544eb794c45adecf09162fbe6d63cdac65e2ccba56e7b2e4fa4d856b7fb67f77ae6d3d644666b496f5002535ce4c6a02a7ac1f35531
noncomputable def L12_0 : List Nat := nfN L11_0 fun l => ups 11 46 85 l 0xf1f0a825a2bc78963b4624ffd2ca493f5f7054e61f5b3e967ecc79221c86b628b92af627ece63dd60cf2cbe89b3853abff685738692bfb687503085de20dbce69645e3fdc9290c82717f02571d815127ca161be4dd4b790ac13a1c729696d458ec62069af7e529d12aaf3d074329d6101fa48134957680282b967c73de1a502a1a9d240a11c8b38fadded3def0034bddfe05e27ebe150eb6e78681e0d35bf46936b735ebcdf5e4b10bdfee1debdce79
noncomputable def L13_0 : List Nat := nfN L12_0 fun l => ups 12 85 110 l 0x1dadd540c9f8c7fb723bcab65e317e9e6d58b58cfc4ed5f686673f553b535839bfd8363c5ff886191a90e806f5476cbd8d2423b16a982f3b222a61f159b7e1c409866222209274b48eef64156ae18addfdf662b791ffba0999b931b3d0d44ffb58c65c9170451f471d3736c6ad87d6635aae58754a0d10133d9fa87d27e1f5cf5f6fb58cdff2ec371d8d36113e57b03c6852b4731f0d60b025c0803631b0a98148d368f74cf56f1621060e6e9ae62ec23e29cb1f80fceb454f2e51ab7654d4452c430169c0835360b5318cb922d1976b36630387db8d7ab476054c72f49a1641152fad72c9a388f44b2fc240861c23d8633c8de6470afec0848414dbbf3
noncomputable def L14_0 : List Nat := nfN L13_0 fun l => ups 13 110 56 l 0x4b2f762cc41f91b6dd402f9dbcc917574f42cea5483049a37acc23e7e24ed6396dfd09ba95ec19cd4e09aaf57731916e6279a12fda977d0243353f8f99518c8adc997f9524ed74e4aaea8b749b4994417606b3abab804a7811a388dd7eb6b0e6689efd8b7372e363f262801041e284c4135f976d91615240ed5359a9bada668d8e1692608686bedc40974
noncomputable def L15_0 : List Nat := nfN L14_0 fun l => ups 14 56 3 l 0x70c5105359ac499
noncomputable def L16_0 : List Nat := nfN L15_0 fun l => ups 15 3 1 l 0xf60a
noncomputable def L17_0 : List Nat := nfN L16_0 fun l => ups 16 1 0 l 0x0

def c1_0 : List Nat := [0x10001]

def c2_0 : List Nat := [0xc00000010001]

def c3_0 : List Nat := [0x100010001]

def c4_0 : List Nat := [0x10001, 0x19640a0100010001]

def c5_0 : List Nat := [0x10001, 0x16cec06c0ba0f0100010001, 0x360290100010001]

def c6_0 : List Nat := [0x10001, 0x25530540100010001, 0x840100010001, 0xabd5cd20400010001]

def c7_0 : List Nat := [0x1a4740017, 0x244800c00000010001, 0xc0600100010001, 0x1870000010001, 0x16cf0380780400010001, 0x4fbc28803600500010001]

def c8_0 : List Nat := [0x3965e84380000010001, 0x3600100010001, 0xf000001e0740017, 0x300010001, 0x7fb5f47ef423e0409f55742d0c8806a6b6274a139bc0c23eb8b8500010001, 0x8d64b33cbef1956f662203100600010001, 0x44eae940400010001, 0x200956f38700010001, 0x5a71a48616c07c22600c00010001]

def c9_0 : List Nat := [0x674e804f40027, 0x28cf40017, 0x28cf40017, 0x10001, 0xbb9ff25320e271fe6ec948f854295b49dcafd2680400010001, 0xd676c3e6e646088e0ceeb597da867f762b58159c329431450400010001, 0x11e1582b2136d9e051804540300010001, 0x25e963a4c404cf6734bd0500010001, 0xc00010001, 0x80b6ed250100010001, 0x19fce8718021c740017, 0x15181000010001, 0x4a4da63e7c72fe86a1200010001, 0xe0dcf143df4f1a0f7801500010001]

def c10_0 : List Nat := [0x3a2740017, 0x1deb7c2648cd522ec2a601b2b6e3b15aafc6b58984bfd8300010001, 0x7a9a303b0fc9a97fbdbfa21351d66bda2aa0800010001, 0xb9f9b6b2142f78606b5a03ca9cc356a0b00010001, 0x36dc822f808577962a483bd33198800010001, 0x1bd21762d59496a6a1f91f073ca2735d640300010001, 0xb60f1b50bf843c89b9e9e5b5830136200800010001, 0x25489524af8c2d2ae39cd797c8bc91c08fc80700010001, 0x2b19e13b833cf09c80a00010001, 0x99adb5bf5a4ef9341d7fc8e4ee23ea35fe2fcd38549994c45e011b65ec011d51bf601000010001, 0x15aff701bb703231c100384740017, 0x1403240a8f13180384740017, 0x546740017, 0x960740017, 0x18b8200128a18000740027, 0x1300010001, 0x74e75908f826d486797f3d50027c4101400010001, 0x1f2324ee0d106308647849d9200010001, 0x1fa9c474fda7cb6e95c62cb50d20da8d8969e35b481c00010001, 0x1f4134ec018a9af355defa97cc6ac3c4f2349b00010001, 0xb9a01f00010001, 0x1769e9926ef33cf345708ce12269dd9200010001, 0x37d31c5afa22357fbdb2100010001, 0x70f52fa28598f9cd54600258740017, 0xb6a7c2a738248084de6ec8baa2802500010001]

def c11_0 : List Nat := [0x10863016690024, 0x800a86b81e1ff0031, 0x7c7210ce2fc7eeecf168ce15aa8be8d560047, 0x11980eee520025, 0xb7bc595090024, 0x5493d978c0024, 0x23e9d18b5e306890037, 0xcd4703e7c4fb00b7f91344015c0100010001, 0x16720d34168f9890037, 0xd85601c1af73253e3974f40037, 0x47cb0ce0221520015, 0x175e6b48bbc071e408fc1b2336bc340037, 0x130a689c120caee648d2bf0055, 0x3220fbacfe1eaf0033, 0x25cbc0014, 0x2767c0014, 0x99cbdf9002b080300010001, 0x130bca2524097cd1aad092c8681a55795d301b4c70c9646f3e7065400500010001, 0x13820e91e9dd8f20ebcc14522f07ac097fdc10f23c084286df532cb712bfa92621f8b2c0d358d180db05de6841bd8128f9000010001, 0xaf9ac0014, 0xfbaadfe041c41b5b678c8d4b66fac001a00010001, 0xd44a68aa60c293e0401f1b40016, 0x68df31904d5ce4401f56b024e2862822ed1000010001, 0x2edec0014, 0x77d9bd772d326ea9b4a6b8c0036, 0x34da436ae41dede60453bfbc06cf0027, 0x1c2122bc3553b96110208ec602600010001, 0x2d15d6894d6e2ab06be8120025, 0x2e5c11505bc3e21864e911815d7e4d04f6979ce627ee5da9f6d37620df737bb9df8378fa12e467bc6ef14cfcb30aca9b9346a19c29f5664f4d892552fa0c0b7c3c29e7142887ee5b5c262010afacb3ab84e477d2a1f00010001, 0xad4013162a73b415a4688c2400010001, 0xa50740017, 0x57aeeba8fc14b0b2413391db4738bf0244802800010001, 0x2ea0ad20f9ca710172129400010001, 0xef4cc6550b47f46fdb8bc5454fc3231722910194340016, 0xd5b71b73ce722bda73136c2edb6fef47a2513eb61a129400010001, 0x47a0eb9cde7632b53cf63c9dfafc21301bc0a9802b3860018, 0x1374af3c3d3a4df5b66dff81c3e85b3fcc2718ced0c125e80528740017, 0x574910ea76e29ab49ae56682cf63632e5f0af9926dda4b602b003c00010001, 0x3ac440445d47d150805006d7740016, 0x1794b0b4c240d4046fc9875977195df1ee937bdf323100010001, 0x3fcf01734740017, 0xee31048fb03816e279806f44807bc740017, 0x833c821ef1992e3266ec6000740027, 0x97e004900010001, 0x161464e6546cd8186163e763cc8df2e404e00010001, 0xd79f23bc07bc7991e5aaea27689bbacbac0294740017]

def c12_0 : List Nat := [0x19114339290024, 0x3f94c2c690024, 0x101eb20015, 0x255ea617f4f0027, 0x10864b187f39208bb40046, 0xe369531194af0033, 0x28d140b8add5af0033, 0x9a9355db474784575728b2dd5eb8b87b039920026, 0x3de0f6f982f98a4b5a3f86f226afb5b4b5e0c0058, 0x2a1a228913eab225043560027, 0x3d9c600e10a92566f91b105a501a2c5ea719c75552bf950564a785a1f4a11ab2f0033, 0xbc89865c4034d4c0014, 0x6f1baa6f221c5050fc68c77c26dc253b4e29e920026, 0x7969471a572a5392a783265203c7f4b090037, 0x2254b12edbf8943d0edc4935201bfb6de010970043, 0x12bbdc112f0f1760719c5192dc075a568079794ac8d8f3722db416be803e8bb749c44ef9d20055, 0x485005bc55d2fb8caa9f1f33725cbe5891070551c74c50343af00e608a6478c905b16998eafae02f10a1bcd63bc5b15f5d84b8f62cb4ce49b644a5200a5, 0xb2f0264e2c327d6e39fb1086b8332a44626f96238ff9027f2485c6741f4c95746e26d20de36b2ddda65a14e2337fb376fe0c2bcc766aeb4b88c0086, 0x2b896e8e2c945f5783045bd54c6b157ef5c0dadc6ee0da27d630638adc56085ce608537d831ba99e212fd466ba022819bdf073487fffff00a3, 0x7f57ef888a4eafc9cab4bc1b4e019c440f503d8a3f8fe9d1da491d6fcec436a96dad7d317d8cb023021e681b6b86832f6ad551b83279661e0f120066, 0x957df89c97f815c47e806139b8b6c6a4f8d198e2f47f216ef4051dfef1396532f49d7566ff87fae0cc0036, 0x16af1142af7ac66c1c185543bd269600010001, 0x19ee8b353b9be0eb9529991d68d3c7b4cb1c12901dfdfabe9fb0f6fab3baf2fddab9145ccc3f7a484e85926340047, 0x168a9f7f63503c7a3626c0c512bc15b29092cfcf0ea2240b3e6328002e0d7e44d0fc56e33173f3a9c069e120066, 0x990e10290c0024, 0x4430c0014, 0x6447556ce8a74094125edc470b8b35a1215fc7f7863e78ebca49883e2d1a9e5e1b00010001, 0x3168330f120026, 0x62e720c90024, 0x204eeeb390024, 0x133c35c98dabf0037f120015, 0x2bc4f3fc81ef11f940421a426b92073bf7bb687d832ddef630b252545fc7b4e842e543bc064f8f0cfeef953f079250e3a22dcab102c1b337c4d06973f8ccc6638b120066, 0x5b496bf95c7a8a793f0033, 0xb3ba698dc0e786879ed5a642bf0339b60f8a12e097fa996c03fd44e118383612ceab663e72abede55573bd5487fca59c330da7c6df1915b270c038c5625c502590fec497c60aa6f8b008b11ca92df1e0d1c5a5324275af30c91eeadb31367c3a94db7d0d79e55d49cf7c19a72728cd88f0e0e9d985aa5e2ee3629a1b765dea88e00605ab21a407d2c34130f796ed948408fff0066, 0x2f0920015, 0xc80920015, 0x1baf8a890024, 0x287b20015, 0xd25a530263cab01373efca8abb40a1822fa4d790ef9c1727784f4017a3b6f588574f16b4d4c58f20c62b22948b620bb04a5794f520cc0fe05ee4800af00c59b4c35ec1ee547ff0105, 0x6d4bdc237f5c1e53479fca194a9f1da4fa6c311e666f2a01526ef657554d8920055, 0xadfe5059aa96e06cc0024, 0x58a13b1ad235eecbf49a94560037, 0x199c447108c7596890024, 0x30e81399c5adcd890044, 0x3528c0014, 0xd52dcdc8c0024, 0x15bf97a36f76f0033, 0x4e9bd4923db170033, 0xd69dfe560cdd8e560037, 0x219e41fa918ea55c90024, 0x5d633259890026, 0x90a662b1924f37186de5090037, 0x26f2f3cbd5e46090037, 0x1c40b15df43a3d4b9294fc97ea98efe090036, 0x1bf6debb42337c3f41ff0031, 0x11ef79942a27976320025, 0xa52dd16fbf2718d7a5144396913f0033, 0x10433a431bcdf1833d48328926826e03138c0014, 0x2188d6ae99fd170033, 0x11743bdfb8ee79b142421c7090055, 0xb9405b621e0cc5eade44c88c19ac330e05f5416c1bc417318db1d36cafb07e2ab73dafdc26a8063e03600010001, 0x272f396d74450abd243833e511e39d9811713e0301381551cc1c9f8a54691c0ea57ad0ca5e74dffab3d75550fcb59e1e2c73614f40026, 0x24506395cc6a02a34d6548f7dfce910c877008a2094a065ef2279174f0027, 0x376d86f8e53af1d93d89f517c411512e97ef0033, 0x5c88c0014, 0x1192980c90024, 0xf24029d090024, 0x1e47f4054c0024, 0x13bbb87f890024, 0xfe5c98ead0b170033, 0x243775983c4b1f40d170033, 0x18399276090024, 0xb40740017, 0xa5448aac50b6ca5c20c39abedafef66d927b6c604900010001, 0x1f360cf038017b7b40016, 0x3e4881d328fb1175f4f3bbe1e02ed25017b40026, 0x135bfcfa5d4371d06146bd51162c2e1b00a0d78eb299b77cb001b8340016, 0xd1b53179ba4d00f9e1620196e545671d2202f340037, 0x47345bd0acacbfe5ab18778f3ae8eed05367ce4aba792f7593ccd02117fa797d76d6d170dc38506518aecb6052a8c69d3103a215c87b8d299c321b88c7b49493c4851e5a5be00010001, 0x4c3772bf8dead9a2872d8a2fc8b49a376c90a10f5c22407c00776340016, 0x621601950740017, 0x10031a5a5298f87b58c229c8d790d06200010001, 0x454130643dc9098e54d860bcd2309ab260000740027, 0x451ed5cff8d1d33d46da6deca07021229845f9797955f52786d26d66d9f8e1a6200010001, 0x93cde1d3a37e269c6cd57dd4886fd822b0164c07ea6800740027]

def c13_0 : List Nat := [0x191a601d8b48bc1866cc0046, 0x21be90014, 0x1346f791c1d9b51b92743e7311311c31b381fcbf7c4890096, 0x5ff7f53900d727839a143369674853aa890076, 0x33299b031600d017925983706f38c0036, 0x1a665992b95aff090037, 0x51b9e6085ae4a46e1acc1df6c0024, 0xde3eda8a3e9ff0031, 0x5a456683e32a6f0033, 0x162006d0a90024, 0x6e05ef6473944c4aa90024, 0x75963926b21435ce53eacb7ad837dc60f5200392acfff0081, 0x379bf7f321a49356e7d19b5aa90044, 0x9f9cd6457f182e71a0090047, 0x11cec5cb2a368b9b80550b9d0a9e1ff0041, 0x145316d2634fa2084d3026fe09c7052cd71ff0071, 0x1a37a553ed5723b86064cdf4682590064, 0x6c2c05ae9d9d2f6170043, 0x38c4c0014, 0x3c85bd389fa48e5410520046, 0x15efc484f42c49972fb05c15dc32092552b7a36e757583e1d20086, 0x1698fce096b2c20132807ad69b4687bcb13ca7999e63aaed275200a5, 0x2847597822711f560ad20ae575d5a22dd7e03f014cac90066, 0x41e8984bed55de3ea7d65be7fae5664e71970c858c70de49fde64581b36197b7daef9200c5, 0x59ee7870483ac019ff0051, 0x2c2f184fd5443e60558af15c6b64f8791d19cd04fe4be54d40055fdce4d02e92259655c122630ec4426779200c5, 0x6af20e6a9590f80c0028, 0x2d896b8eff3daa14680e97a531cb6418a5fa106c1fd474eb70a3c866bffff00c1, 0x3610cbbf8594cc006d54d06e883a0c72b6df5bd96bf9cbb490086, 0x18138a26ae651b6d4027cb144d32800acf14405ed149fb083ef1a68d20096, 0x31b3148d0a0d1ededf619f8f9fe414dbd074696e890076, 0x1c66ab10fd92ea457cee41b9a005d839a6425bee720b6caa08dac890097, 0x3105c2530407408bad370206b96410fd1435d090077, 0x2c4373e7c89b14c41f827517866555d02ff03cbc0d2bb970073, 0x156863aa2ecda6bd947ea2dff0051, 0x9476cdf0f7a1caa90024, 0x2eed9dd2a1cba169542eea1f248d33da4c9b56c5f6e8c734fdb518959d1f39fd9f9a543ffff00c1, 0x952db32e6cbdc450247090048, 0xbfd1e0fc876465090038, 0x67a7d8836aceb73cb35494d3370de4d55cf2e3ffb6869a090076, 0xbacbd91c9dfc6e9180e72d651c2f0043, 0x20671ce56b63533e9ea0c7486491164f4a90044, 0x350f90014, 0x4d5d98a190024, 0x16fcb033611c44671285d3b21ff0071, 0x4014a6a74c80d2f0033, 0x3e28c0014, 0xdea1a098ad8fced1c5a8d605decd9903bd39de1f917321c92b20490085, 0xe2ae0f935e12ec1ff0051, 0x57e6614a9dc034d20025, 0xda2dcb9173874e06999fb77f34b90a3b17c57e3ffff0071, 0x293f4553162e73d461bf0e45234eb521132073c265d8b7941fc596845ffffffff0103, 0xa8417c510c0024, 0x3eeb757969b0873b141b683ef94a0acb98478a011330847458181a5d5247195fee020c0038, 0x3131ddd0a40dafef2086560027, 0x8541cd3e3a407b6c1332486ba397c2c70c0048, 0x14fc1160ea73447dd833560037, 0x81d1b868aa782f7dfb39034a8cb11cfdfe86a62c70c0068, 0x1b0a9d875076dc8d6cf35973c815163840c0048, 0x159d898fb1e2664fbeac1c07e642d46963edcf1ef326ad6871bd1cd94f76c0148f3da14516649852676a34fdd09034c0086, 0x265f33d11b7815890037, 0x5f80e0e3d492229dff0031, 0xbf99b63c7d8abfb263511bac60cb9e16a558b712539249900b4, 0x455aa69b863841e5a658f757196dce952166d1d8439030bccaa7d1ec3aa9865932b5f6c90c00b6, 0x133e286a1d44367959249628177d99ff0061, 0x442ef5de421164af2278404e3ff0055, 0x53cd8dfd900bc87c00cb0a63b02d090057, 0x13b9efca6468c1ff0041, 0x1611520015, 0x2c2c2a0b90024, 0x1a53b0e390024, 0xe60aae5318970033, 0x3f5c1429a90024, 0xce1f251182e75c0024, 0x29faeacf587dbbb4690024, 0x435c9c896dec08a90044, 0xd2c42b927d1d7d6dcc70e4b0a7fdd540c0048, 0x71c01bed3920027, 0x60e9d8794eca4480747780fcb697fad0facae73057dcaee38684fce287df1ed9ba8120def00a3, 0x4b0eb9af90024, 0x2ea5b1da40f13f94690024, 0x1c72c1677090027, 0xa0348111e1d1c38ddff0051, 0x6cdc3974f1e56d200aaf866c803fcce0b704a883ccb9bad8072085428900a6, 0x1cb39a6790024, 0x5c4e50ec3d64430b5741e8f00d9530adfcae6db89ca366991f90074, 0x623b05df5348a3e795ff0041, 0x317dd1095470c521e538724c2e37efcbda392fd3a1103e90055, 0xc815221833ebf79973ccc0c0048, 0x1229ba1b2286c6e98858e78c4913ac4e9ab175540c0058, 0x3902b3da9169ff0031, 0x4cc33666fcab690024, 0xae60308590024, 0xe922024c90024, 0x2389c745bc0024, 0x1f461e29890024, 0x1436601c8c61570033, 0x15a03919086d61221e390044, 0x9db923faa2d5288a1e2603930e6705b090068, 0xfb4a4f9e59c223f8ea3163fad098a07b0502290064, 0xaa9567ed90024, 0x1ffc04b0690024, 0x2aa2da13bfbcd70033, 0xe8953608b991de075c903ae1900c0026, 0x1a0055171a6941f346b20b2490055, 0x3bf05a17f1cd342b66579723ea86c7a90e38da48aa1f3c45f68f6e10825cc65898bf7c3972a04120086, 0x2ed881b6c740017, 0x13c876d010c41d16b9ed1206f2736a81b6c740017, 0x68df165a787ba4436d5222da595dfe8a1a81833745f0a3017e6ca52afa9cb6689207fbb7f92bf40026, 0x2cd41124cc2c6d1c1091619d0a7409d56dfc3cbea73a9a412b429ada914bd93354e6000740027]

def c14_0 : List Nat := [0x2b0b5d2be3cd70033, 0x44ba68d690024, 0x115f5479e316570033, 0x5f6df2abd18f439cb50365c970043, 0x17cef501b85da34c4ba97ae6595a99689d734395d71c76cc90066, 0x17e4394d71af20e30d393a9ff0041, 0x1d3ba9fd1d349ff0041, 0x1564dc182a4bf6b3be5920047, 0x1c1360e8b9df74090038, 0x1983afc8db1e738efe94690960692db9cd02d3ffff0081, 0xa6752b938bfcf74dcabc11c090058, 0x11baea41beeed9b18f514f1536690064, 0x2c33c5acc2d6210fa4ac98122d70043, 0x137ae7bc2c0b570033, 0x292117040dfef876200ef4aab7090058, 0xdfe1705ab0f4a88d482ed0394b54057a3071f653ffff0081, 0x17bd9432273a60c0024, 0xd6e48e69029218e20a7ce28f1e0c0058, 0x174db965aeed00e8d3e248fff0061, 0xcb4d5bfaaefb188dd115e012f0063, 0x586e0d9090024, 0x7fc39a5c90024, 0x907d38f0f29352ac01622e8adf7da405121090076, 0x11128b20d1c170033, 0x13b3bbe1b587b8d06ec1fb87acde3c1ff0061, 0x18ffe20895632ecf6f6e5034749143a5c8c090077, 0x4df5bc31b074d94af0d1c170033, 0xc0ac91b9e9146386375a9671b8b7304fff0091, 0x88d71011f01ff0031, 0x7c6ba568640232f0033, 0x491b12cc3be6412600c0038, 0x16694535dfc6a970033, 0xc81173fea717b4500df09a9c3be878d3c0c0068, 0x1289e04e0884610f7596bdb9ff0041, 0x1128f94596152a1cd55d374ca9033b2e6cb0cf0ce74e690074, 0x3af04ca3ceab5af241018b28090058, 0x3b0975d5a90024, 0x4327a7f297dff0031, 0x17aabe456c6aef0033, 0xf49e222e888bdff0041, 0xb237199ddd4cff808b990054, 0x10e60f4c890024, 0x2d56c43f090024, 0x7f7f072e90024, 0x2518296a490024, 0x597d6fce8c235d4d570043, 0x118450b8eed1ff0031, 0x7655af3e8b2aaf0033, 0x324ae98cff89ff0031, 0x1ff37aa17a71170033, 0x201ba3eda7c292e4970043, 0x26e5331b7d189559170043, 0x4700713743cdff0031, 0x92c6b33f2d04ac9ff0041, 0x2518296a490024, 0x5a8e5d973209ff0031]

def c15_0 : List Nat := [0x5eaa29f6289497e7af0043, 0x5540713b1770e7b7447d1e8a3ffff0071, 0xcecae06b3f56c2f0033]

def c16_0 : List Nat := [0x1a7f8cee76c0c27358d8d2638f58d4a5000d384e569b61aca7e8ecbe3350113295ac474501557083ffff00f1]

def g13_0 : List Nat := [0x1222574dd40a3a5559cc2a1cf0bf5b164364d7d0ea6833991dd116aecca9ff86b9cb2c6b599b29a4187f55979087ce1b8662c2469088c589ea4e211ebab7f26499015a65dd27f6ccea65093dc7b9db3bf3ea7b1fec629b8e6a4687e619db6878e346d46b8493cd95b2f43eaed4b8fa940e7f63cd187cf83bf228b80bda99f72f5811c562abea93e51e1cdc9d51e8a42f9b807fe03ac2e454bef6d01eb0cf9541891a74be590a755f6a1c1bbdad5ab19caa1fdc6104290b21db56f1b9aa597312ee61a431f29415b5789640e0f021cb53c745d905c47f2363d636a108020b802069728d1637da41fb6e716101ebf9b5cfbc831752359e360fbe9f88637604b8a739e98df1f4e2d80cddcc91ac7c6d1ee416124f004a4, 0x1032728fbf86467e540756fdfaa64b5e6ca6a84adb5a7ad80c12a06afd69cf27792a7741c6e44bbfc25649f10114, 0x7e9e4a90db050192bda288c0de85ddd00f1d705ca530fd2ff9f45d52c77b250ddf68f074f0ec9a4a2ec4a93b91dbd80b715746313a5d3209753559de519c72d07cdd4d1455720c54c2bd40c821295f729c78a9ce8412ee63e29dfee92375a40b6d98234a1d12f3580c704218f7d873861dd3785ef06ce3838e725f1c4e7b2b2edd5e9c90e2fb781fd3c07694ab391154728de10534c569ffee51a8deb40aa8b18c31f83f9f96e0e4642521cc28d964848e07cb1892c4e3ec45b4297dd3d2849fcfe22ac7a3fd3216cbe56d0d0ac1252f41ae5a53ce2d8f09dbb30d5be4f0009ca697e81e8e39fe1f9677f85f08a8b818181c999030eb42a6401015ad922a9746cb3ad2cc3804fa83627dc4e7e04ad1cacd522066402eb3043bc96d358d157d9300f46f30b7dc3f198f832294076838495448c93c8cddf211338d7e8830a8fe091f5659f5fa6ff7baa7529b7f511727515edd8797ed87a5edbab9a0033ba72ca32a0f53a538dbcfe80683, 0x3cf99093d829f8c7e84b548c1aeb301509ce9ff797c89271f9e5f595c3dc0be9dfd8edd56d7c784d39b914cd03635649dece06f10b2e796cdee147c8ce4fa888fed9f1fecba135f70d48ac9296d70738f4671915a495ca466d1b99d44d6c646705e33766b29c51900c8a4d0546d7efc2a7ba4351661140e45851157413630173a568451693a38ccd0c12f36e600275, 0x17ee04892c0318e57aa75601809f1f5f6dd7d1e0c482ad07c6affc6c7c75197d27326c5ebd00f241531264a0062356ae845fc3c630d642b526a3633cd8f267d883f9eecc028ef74399f7882a266bca12cf5c49d4a350aa55f94717c1fcd6e610102a6607177e827ec059ea47f8a1688e0edc7a7519bd8c327191e93dc25c15c643d164fa24ecd9286dee6dd0268e1ff4ea5bf5316eaa0154af7bbc5d668bac38441c9f48f1aa8792b79d009050d535b4a1944cdb2099643f0a4acb9e857ff6c9674dd75245ed6c35298cc76089feccb9377db4d7b3cf61981823a38b39a8a58ebf589669cc83dd8c8627a33cbc954b162da9a98829c078b0db10699a4600474, 0x104b09f04e0a8bb033bb2094a6f95bd5d4b0a7f04d7bf0b11c8786e9632223b3e42028fe5ba25541708d3b81604e7fc82fb53a999c84b66ebc86a520fe10145, 0x52914ff0141e423118c1d96a9f85fc4d4fe15d28316a46273a1717ec62fa7700abdaf8217027a815a8b72f9245bfcfc38a759740cb4638d28b574699529fd0b89a13eff2bc5751fe1504de85232603891aa64b8b400164, 0x3b2e7552929715649244e73e6082054bd13897d6a7a0d6007c2e50737ba4d7d0f3e2562e0549f4cd004f948ba39bc42fee4e743c655dcac2804a4d68f527a63222200f4, 0x9f034e4d185d9d2016c9f918d32942c6ab2737a28e1011de2336d25450d5c89ef74f16288ac7a94b4f8b6ddd2b3dbec416b32aa49d86cb6c0db0598a98675129f5b960a27bed7982b8cb397d3bae6ae04ef733fb40f29a60337ae07caa1a20336844ac33795182d440b35b869474d8a4b17cb87a101e4, 0xffc42915fff001c0001, 0x32aedb0f354e97dcacc2c8a89cbd59c6425690c05834f595bbde36bd7a73b7227308da4e7de8cdc7b07aebdc3c680832e0a8ff5b4b19ba6a7a6cfcc1accc56c0c85bd39822f1d79a764b96a508f8059855c9e1f5f8807a647fdb47b958e434371b4d4e0867c7ac9745ee7780253, 0x27efdb3b7052d4e568a8b6a28344dcd79718911b5a593aac57e339ed960270f81c5e492b9ab270f334406b0afaa7fa71274c090733ea57dd9b3b7dfc1ce49d92474f12b76fb10c5aaf8ef691b5e2c1a293c019f47ca7f1c2ca54419a692bbb70a1edcf9b8acb378dc721917fdf2557eb152b2cc3166182dcf37e4e0efffe98bece1d03d04f959df00d0f941eaa9d424bb23db741132efaa96974c7fa91958c05b3d08e16423bd19d010debb45c24a5b0dd97483408eb2fbd7e8b706ef8367f4030d278ac2e782af5aaa090ad4f44ed9762bb2c3fe6ab9f4bfe26a4b8086e1c1c68c2f74bf18cf46e4009b032cf6b93865b039e49472dc24827a6b35ff18627e46f249ee1101755c2b25fcbffa7a18a286dfa3d5e679993c8e9dac550c6c40a290aece46d7c883605b0d8ccad7e29094e0dd63dc314c4d698e7da194637d87a90f06a0309f7a1fec41c337088f45eddb823e39845ba4f4c1fb1761ff95eadf84c30d076eb352589ce995d504b1122d90ff4b5f7122d8da28878e8a3d71a58bd456bdcf69e80c39ee65b01e20f57006a3, 0x57bc6a27594837a19d4e5bca0855107255832fa4cf58412d59b30b8f7b7ca2ae4d8342c896f9ecdc740d644d1f541f504e1fc8bbe6d05567dea7b1c0ad667e78c72f0f783878057c5622075a7c6bba73170966100d0e6640ad80b43926a84b70d1b92d115fbfe85eab9642c4ba1ffc44259bc687d22808426af2e630f9965b83fe96a929f455d86980ad2066ac5e44efd96309b791bbe6f533569dd0317db53002f4, 0x4f353dde9753d569108809f7fd0a375054b941fcd14688309ec338b79031e0754be75a3a30192caec368b0e099d5d66b9aaa601c840172, 0x21f446175eb17c4f3d11fb83ce876e780c50fe7391e5bddcb7fde4e5678e02c443880decf34a5a724a9ef8ec8ecc4fc4a590fd925cfbceae7615022fa02dbb300bc8fe50f5ddc98b6ddc236e87796f33bb6e25c058cb95eb696bdd89d7abde70a5527d3a1e2d989cc8ea9e9c6d52d4ec27ea062444e36285277170f064fd102cfe2a5413b2f0823413fc00d0c1e02a876f097293d96acd979f018700a0be73826b909be512e1800e41ca9240a1f2b3f7f3399b2c5969d6c313f2655c55b2bb5c646c686a7eedc6fa2ba6d5e18f25dc2b90e9ebe7cf8acfd2a6b900354, 0xe372223eea6f775eee5510b1a56515f3989b48eb732691fdb3b86a76c8679fa34c67ce454af5bf40d9b70b6cb30e3721c9f1526df6523010580fa4a7ac080875159b9ff9d524e29ebda77d4b1c252e559fc3953e8b9959956d7a7efcfb9469271c1cdce6db17d1739efb4d43a028239761bfe623557b4ad7b9ab9d1520efe4962df0f5ff689bb0637d3d56878b2579cf80baeef070fe7d485876bee5feac3a7dc256a78e7ab602cd08d1450edc3476155cb92aec9b877192421b300e9c588dc4d09a5cba8b5d33aa412e716b78b678ff4ce3b6964d9a6804d3, 0x61cc0bae176e812eb792507a0cf7572d7143f5111255482b5b8657a8aafa2a4b72a04980e8b4a26e48808a2a536a716ebad768ac2104bf845e63282e653388eefa5662b192c99ff107ef5e26f5949ad097a4842c3ba2b8b0b398e289d86cbb3a75218b49e18a6248c9460f16fb604aec10eec294d5f4d1161a5b79455adaa3e9f66a988e4a759c12dadbd5758219ec651493bb8ef1354de4293552ae6ed32c22c9e091900394, 0x553dd8ac11591f907b2009f201de6329db3af7048abd203df5019f71b7853ba7afc24c2c9dd0dd3a662c50ca57f676ace18b51f5b74e00124, 0x626247472bdde140e756fac122232f40f6ef1ef2f4cf99de8f16cffb97ab851d4c975ad1161b167769564a5496206371b9fc0803d941631c24d93ebe2e632801c2, 0x9766c129daced96c5253dcddf657991cd1dc5081efd1b1853a95a532826f43c4a7ef4a03125377d681b894d84819d087491cd8ea8571e02ca3216ddcc0f41db9099d1c390d5612fef6620ee12752f3fac761ae6bcbcb8cbfc7af7609bfcffa4232c2206250cce598d1f401ee901d8bcdb9e32e69015d6c9ce0488c50b8cbec870076358b517f86c02697411bd701f0b72b9c965ecacd99cc9e9dbfc2d6b955e8a376e9bf38c0376bd70e550b5f810217fb9fab887dfde65b0eb4ce557df4b0b902bc83998a6710334, 0x154c970ed4ba56c314d920907bede991d26c44c82295c37b8dcdcc30f860054bd41edc2ec1a3bf5b8285e39c7740887f9e408c9fbee90b6a5957a10a032350d5b3a499133addf9966f3dd7f50bb856d1f96799a46da4c5e1401c18930dbc602b95d53f79ce69ef8e5baedfc693e231c0a374074ea5ffe8b5916c43c7f2fe7ee29e6c9eed67341c7d231832b75f5492b986ceec67c0426a7740437205ec0cd9d39f89000269bb9331d7e2faddb2bc544c2112a865499e9bcd6154b4d0455460b546e5d1aec8175a577e0df1690b487c999ade40e6d2fb68133c737842ff07c69ab964dc89382e9ec0480e83aa9af16f599281997c9a87da20f5eff71b7c9d4a38b06b195cf8afa00e0d49fbf4b0782944090e2e83c519dbd13a790f95af7569b039c6fea734007d3, 0x8402c85bf0f108bb7db0a4158209c210cbb6509038d3a8faf4980ff9a2594059855a8be3dfe323a19af412ad966a142353eb42b03cd7cc659bcde8e1ba2a0ece38ad39308205953afecd71603a922f8a1a587aad37d5feea3955e08cce37ff1e4a31b400a35225a5970b7859485c7afb7df5d72572aa66e5c58a807264bbebbc4382c47544628841a0b69d674e45129350c1ea45b508a4d2bb2f0caee595e838f9132d62cf8600fd3d1efbac3d928874bdfdae9645e19dbef10804f321c0fdf2f56aa989923d178f44566879f173edc4e0e97d5639807a6f38feff5d9774c06709c9512dee7653757e874720b557fc95a1e8565d6e98c9400553, 0x29aa6c49f77f5dbbe0ef6d98b495726926e6444410f425d3af8c0b49f3df1441e9836311afc17206a98a920a59fe6dbda2b5795231cf80c1e98f23ab2d045c203164bc0602c89aecddce9a8692cfbed9a834fbcbf4a98f4c7389640282, 0x756c4d1e32cc1b6ef3f32aa09261b86118beec41087caf8df738df55301f163c4170f06a399bdde42b5b0d1c8bd2f0a506bd16cde7408cbb274cb13e3a528a9c95ea810b899f0e1640fc187d5b6309f17f2426c16566e2b2d70a4c99f118c13750f6307403ecd3fce496c30e770155c30563fbb9620be1d9bd802b28faf539f9cae6bc425357d8c09b884b95806f22a23ce52494de8e756c5d7e03f2eb486c8a3526339f019002611303bc2d25934b6ead613f4ff3e8c7776564b8a9d09e808d876c3ab3daef1ac677c7e37234bbbea431970f89cf06cd7632c6fc2ace87b20891500e45d8e68321ae707d8d215969263f02b41fb34e17e87e0fa94c3256942edcf1b81cd7b45a5e5a4117cb64ca817aace41e41aa9df53968a681b750f562a4fcde1e6bb1200603, 0x1ae552903ee07b9036728909e8b17fcdd8fbe8156952f06b07e63e395c88484fde552bb341f3fa9bdd8da09c9da4d7461504a489615232e82c6f53ce674791b29f3002fbf536eb37d675b7302f2f0f1a5718471c1f7e0a8990b41979e58a80439ce6487345ebbf798a60c6534a63efe32fa725b75ea9355fd82c4a2dbb1413c5359b85bcd7c243ddff015a3409a46febc36bdb0e1ea9d3fdbe9831bc869ec1315026962d41ff9b0ee49f35822bff688ff5399bfa925a71d972edf7200a914aaa2400384, 0x7770b846567eda80d9a2c1d2a7cee72b761b26dda1cd709cd05982d0b956887c921ea0d3481fb4e71c8a83eb038bc96bc9799af73958dd504bd512088da76790b511fbc69c319346b0b6c079b1fff9815c92b72b994e9480c07dec74f6f477f9624020333fdf0b8c29d0aa49f14916118f7034d57ca6402c91ba1e7d2671f344caa77b87936805aaf7bae8a36bbcf04250406b5016897769e275c30233babd5fef1f4b91b81ebcdc2085dc451ee68417abe2283058113740002000f025e71e0699b844f04da6b1aff9fe966903ddb5405527ad03c8e62f5dd4585d31602a6f7a05a49176855044f3240a4e28cd8cc8fe21f04c96d1b39290e2fa98d731b8cedc14ac9d72520d4270b0bb5a85d8a42698cb3261705dbf118813b563ac2d639876b014f9748e7afee5dd85e0c03cf448560aa7d08e1149da2908ccc17cdd45740dcfb907deefb03b3b110d6017c9400e82f1e7ff04c9816c04221848abb5c689e97db1a3f0f4e29d73b4b98b736da93f1eb19175e2273f2318b6a403252482d5dcdd7ddb95e0062ce4d5ea8440141132596a571d0e05072b0ceeb8f80a108edb657b89331b115bdd65a583f3f070cab35a5c9ddd1d2780a5d83b0c7122e413ceb5a05e2e9484519dedd6aa4894e2d9ebb3c1bb6f719b2bbb0617eefadf374c9b1bff51dc0912, 0x420995353a7ef603b661784f44e6b9241d0c362e6adfcd10d8e7b3746f3fffffffffffffffffffacea648c2baec83283029ac21a62d7f4250b976b809631a0b210aa95d0b676b8879c9b142d10bec139e0e6a7169fb2a41dbc73d9627103fb510183, 0x51202a4edf29e349ac151c03704a866c6aedaf0e3e727c8ba4af4c9f8e9a528be716f57ca49db963d17fec68e7218ad5ee70a369daf7300bd71fddba4fa885d871db5d6e8b7b682e8255dfd1ca692e5b1be5b6e1dc4f3445487ce5a4e191e1be9dc7f0a282da949af28891fa0f7a8c9e80b1f9b5e6bbb2126e64657b3d09fe3fa61d6c0257b17246a5558cfeb9fdd275516eda5f4f1a10ab74f5987d2da465d50a29769a22b039aa67f2ee6a845a6136faf5c3cdc5c2ad99cec61821825064ba77b725982b9b1c8136d5bd42fec127c8d9c10f29fe3a7134591354edd32d14c3a23222cec85c88dcdf31c6e89199435536c85697f35d88c56f850cc44734d59ca35bd0770d26eb68179cf8d085c22ca732b84208a27899942983fcf72421477ffd4d36230ab8ddc14338ab85c0e1fd6773308140d6fe52cf0f9fbf7a596838e8176879af0206c1b424ac1d6d9fdab26916355e714092b07b7627e9df2959632622e529ad8ff2cab55a33eea18637e853dbbefc8ce1825f8feac71dc70ff145fec19f5597030eb3dfba20a113730981b94e72aa843e98db4aba4e81daa8956c017a4f4e0f7a572621f16cae351a42d94c572303d4b4da74dcfed8618e89d1ea28f3d29efb84215f38be000e56c93998c74e6f03d8ca6b0b36fc30b62b0a00982, 0x114b6c91686f83037062efee2a69531cd2efad7a2fe372cb92df68746602600c76b58c382cc7931c6f261f3d8175498d69241ff4e883f0fafef90410306d348030e00bef11207eb79e11f8ea7ede7bf57093c2c4d0b0438bbadd25d5cf4d3f5217447c1e32b007126d0f960186c0c6d2a94ea4eddff73c2b75ee68dcdd16a80536d36d9373d4bf2f3949fd7b71b5a1e623d9b7a864b4bf17406b43e7e5c82582baaaa46322852dfeca17797535db4184a1543e207a5034282397ffc9238b93684eb99a15d6e5d0321ec72aa39e4788c7cc29e1822656f798e20e1042a24cf41ac4a68d28a1ecce09b33e26c594a60d39af6ec95a71d8571d985bba2b7d129efcde269a004c4, 0x8943c07c24e665f802dde607fdbadd3ea91952aa79fd9c72960ebd5635acca2893f88a504b273155567e9638f5f66d009811db396add90c0393b38011e2da1c29a3c71808b35bfbb6bba66987c2059165fe7329e472775855e3bc79bbcc0d5d8462f4d7df73d1a6de755111ad841cb77abeb9a36d7fa9b3e775cb9540495a97f3e68907e1e820cbe1f642cb5e9386cb30ff24e0dd6fd6ad73c67d48c6b093b5561532ca3e66a6c816c673771147b662bc50144ddd406044c3fb6b64d37d87583acbcd8c78320b82fe25c5bcc08f91339004e0a1e59499d581c18b3a4ed40aa3ce3d1d46b842649e8f6c56eafaddc23abc98c66be26005c3, 0x121b09272d0208899f14cac01416cd53169f0112fb09c901cbfb8820709c21e21e87dc48e44277c219f381feed3d79c9a436cc3c99f3615c3ba5303a74f4464761cb9a3d8d36f41d3058329fce233c6ead43baded80969d3348ca1258d8ae8898e6f79befb4a968af43fbcbdc9b1c3318b96de49a29e23061a0d35539b60ade8ac6f70483d77082d3a6f176137ebf8997f988873f99236cd0baa4f66e59d328b6c3379b7fc3a21960b19bfae6b628e00d402ea1724f5662c501231c3ba037a18b2bb9299fc0cad8780037eff5d8b6854cf8f0bc3d3e91ab8800c436e31b4832453640a37dcf2f378ecc89934337acbd3a9213cf7b894695294af71accfe82f5366375a8645fea098dd131d918ba987e3498530bb7e27b9cf016c40ca2d9c64197e121bd30a60290f330c61a6e3dc53fbd10bf9ad5911b7bf52f44adac7d06f059e92f3f0cc1ad21d1e2d13b7402b82af4a6910edfc3c82d056f44f80cef270564858c852b713cd2990fcf5d0ac3b806a3, 0x1a7f6832a7c44c36342bf31aef6ba4891bf4b06ecc3ba0b2765205492f2182a8f76a3cac1fd3428c8e5df4a6d1c7aa842882d6ad2dbc2acb8825d166730cb1e0a2f3d4f57ca2c241442403cfce67da486d1a22fecabbb6093b3f905670c76390c07ebab3b43323b20bf00084bd71d6ba3f34d5e0150089a6617bce58bee2a54f6e12d9c31c587e2f555ef0ba7f36826e8ba0503bdbf352a1c5b3deb3f70bc6ca5131937959fac8e4c8732500f27539d8a5f74010a27f7a417b19121949d7c35a5af2a200364, 0x9c05cd9f99584f9d852edc3363f8db39ffc46b5273b76854be517321e9904b3cd59ef34c0351f781b70c9691fdabed2ae8465036e23b57def677c5794cac6510413a2efc10300af38f09ad689901d2, 0x15dcc1f70af79343120cf3c2c87c4d150d68960f18ee9828801fcf842d2177364c6a55e0b1719ba60862c55e167eed6cb050104cbf8c6f58415597ef646884154d62153d24fc15665ada256246da2df377c440b41001e3d9579ddc4a3fa90a121f57cfe7a8da9b333d274a8c619fc86b37e9c8c2309e5858595db93a579f637b85fd99fd5d930be9ac3ad248d86eafae8c2e2d08abb1c3ca2b2b750741cc4534487d33dffc1805c203e9645c831b80f5d0560358b5f585e930f8abdb2c13b34076ebd9991e85d8b2c8f0a00c63d79908582ef2cd5e6102140d76ae9f42668d31166c541078a47d5cc8269b0600c61637cc302f680d71c9e09991d95b8733a2fe6288b8d8d2fa1230021b0a8a4506f687a30b2f3ef1d185d323bde8dbee389a425581b805d3, 0x227ee5b86a5765d9d8e974508e8a51389cd72719ef0fdbf3d7502cb82d45fad15c283bad3abccf1a0abcf779bc55b97311d866891390d31b6c2f426b905ba66cceeed68aa26a0d6932f6c512bacbe0a92a87ae83c45ae7ccdd96c9ea8986a6a94904dba663caf793e4a8dd83deed849ee2585601957af5ac9b1938808aa20895b268c696271aff4122d0a0769feefea1d042e5fabd40f6d27910d47297223caeaf200324, 0x5070b8e261f89de45d4c8797b9b6c29452cafc3b7105233b2d989d66df1f5fe5085a0ce0ff4cbe609cb66a974e12c83748808011c3f9ca8be86fb66cd0148a01dfb8f6395aa9689a63689a9104ccf25f7a0ce94b0d760195d7db45f3e143f6c24b133839787f13d85516128cba0059ee3cef5c7fae1504f0537ba96df76019879001805bbecff963325297d0d66c6a40558a3bfe3655c1f0f86767fa20857ffe2984c7c73573b9e87caf3644a7577d518200334, 0x68c2a00fa2584a1dfdfe6c5c37dd87405097e54cdebbea8e606e12c93b6de928f71633d19cc65a8beb77f12a7944b29641b11f24c019dd47b3a003a039a3ff347a0ff0698e619c29dabb2d3fc1396f21a8c80d4f3b6a52b3bed546ac0bb5681e0d43ba8f7c1b935df96f13138f34d0605ddd5c9a20b15025153cdd300c0027ef0838e0a1abbbf9d19f685f210ab6ff10ff4bfbfc45067e753eef8bd43b43b0245d3cd8c30aea31db75d6928b8192fd7f3b9fb2b90d12aaac17311a9ba32d16c1f4e8efabcfea8079a1717a0362bab9add06b6c3074ca291ca142847d27580381375e713d1869ea18fbf3b6f7b6faed6e988758eedab3e8d38cf087efed755df810858933578f6e00d5070b333cdf78e8592a66587846e82fcd45ea78610d1c09f534f5a503aede48547e5741329b91e20fe3989464748624a6819637d64c46f8360e0b0672b8ba269ac425b6636d94b2636c589be4ed46a9da458efe0336468e99c339cbe5466aaeb75f504b291f5405476de13ae688b797fd06f8ef6543cb7943825d520ea66d29b2e4ac7acaa8ca5785bfb4ad2b26334f258dac0842, 0x2d60be6b0095c35fb99c1a3a168c5f20c01602de60bd3e8645390feda9f56c42822f9a52146fc66345755892e7cdb6bf8413917da925c3c53dba499ee516fe04d590f4585a7cd17efca14d7d78f16bfd385365d0906b9ecda86a0ae20adf815078f9a5fc24f418632ee12d79137b4b2720b13cc55ef1bd8a91a80351e7d816762bb3599c0d3cca00305, 0x5f1b5de6b0259a62807052cdcb1a5c6d6e78351bbabd9d541ceaa8ee52dad3746cc329dea3d3c2d22fec181e345fb1e739e9ec99931db08a6de6348635544b3f2f9ca14f67fe1d162b3985e2f08af76e19f481877dd94c307b4efefd70fc4a6ed5fc2d0f1883ff491df0dcb400255, 0x23f829f8fde3ee8db7b7e235d4eeaf942d0e8f6bbdae7b06862c67df9ca122dccf798ed0afd77fa9c4f33e75eb9c7734a83d8c70f420ccebf83d7bb49ae0fa7146e25eb0dcfe2a3c86021a2f1e2327c40fedc9e678be008fa672f2ec0d75fee9c1e525dabf06f7b996519316c3636f734ea714ce75f66ba15cd39d4e16e3c071df96cd1569835fcdfbb0f1990beaa4d130e99ef51f038241cc59d9ca9548968f95751e99a86a11ba2b196fc6970990c81d2dfa316ac8f4f8ac5224d78010b602814a842f81e1d5d7a7ee3ab42e1d867276eefb2b33f4ac024289f363de719dcac8631c1ddc981d339660916f803ae7f7fc88c22fa49f80cae2cb22988b451acba57270073ec51f5f3d1f44efa91e941b2bcd8678f992a684a02a8ef5e8012934489c793f784c65675dcdbdc65dc1a553737a97b97441e41a34652d3df7e8adf57987e486acdb785b6c03ed0f09297a64194888710d31ef272d473a5cb540639f2536e8efd00d6f26b132faaf955571739c6f7d7893aea6f0de6f83519923ab1f9c4faaed22a84b435849d228d2a5d6042b1845c9cce63a2fb0ef56168bc8cba54dfe701903babe8a64f0185294d3772ca51c222a1275910d307e752872b6cdcd813c9e6a44415a12b8c103639a99bb136dfa2584acc5f96cf3b950ba1bc3e9ac5c50288ef6e8ceaf1e19915c0b02d3b4f1aa45339b350893510e6f95a24c920d16d9a0ced8ce2a973346e1d5c669276c5617631259c092ae50a7d631c7ec58050da1bd71cabc7f00892, 0x348880f1c009c0f6e4ab03b3735f2bc16f0882a4051aad665e5d673502b061cb6d88a216296251b4ad658dadb5bb1f9b3146ee78001bc74df4a6315867e59c9485ea3f77485d6624f03889cf3862d1eae7f12a97b8c4cee2b7d4e95fe0282cb96bf7bad356919b2938ad3d4e317a2d66d656724f9fa3f98b73a953e87004eb108e337c80df5fde83a9d4934edb9a14945ca4038a6685565623146e5f0d23ce3b333e35d4e4000295, 0x2c064426dfbccb25a1dbc123a38efb8a4f3c98b5b60619f814b984f35aa991482a09323afba39d69f580d2d41f1e6e49e4a0cd23b8f49a53d140782c4bad5bf8d57e12b084cc9b3d1deaf70126d971245639863716ffbf8587289f7bd8243f3f51210ca73b96d9d66a64869aa0bedafab17976b655aa4c9feaaa51575270ed3815a6928a18210fd7b837465911e4c7f96866322f8e679e63e613bf8425f5c548cc0306c0fc967de512d594390f6f7b0413a8f15feea35ff98c1ce193dd7ef65753f1d5c401688c8846c30496e8810c3edebc2cb196b5cf23ac711a2ba1dec18705b6c7dded313bd5ba7145b4c1a9ca40db51033e50030068779f99a431249c7f2e8b2a3dfcd9cd16225a3a796ec75dfe2437652d5877bc2773e24136c67b92726a0add6b59a5717c01b64a0129de7f13dfa1cae41fdad19c9c54d219cdb2b7a59a86f291b4c4e71d9dab5bf9bc08aa236ee29507a8ab10534, 0x1c7da405dd6cc2b36ab1f2d2a4c694ca78383c6b8598d3f1db38b5efe205c0648a005ab12de7da100f4, 0x20da2add4c5ea946db8c50c2a0e5f5bbba3cffa98bfe5a5ce352ef2037a61b8c19673acd1d0a19b4cc19c9a768b5ef78b29fe3e30153860721ce3ece5a90b8ca0668be0a5981df18c77fb7001c1, 0x18f1a34c0a0a094939022b9957b8e8741d249a28979ee10b902f2904112209232a4ff7d4f8e11f513208ffa744cc73aeb4e6f1f2b00112, 0x19699e6ab4853e5fc3c2744deb94288e6ef160541bb0ce9ea5b8ad453fe78c04ff8d74a4b2a034c50f6fde91c9b54ae15e9a96f91cdf24b4cebb1678e46da2b122f9fa85d278cb2eb369507df004563b4416f0dd3661ac04cc6b7f5270eb66610cafb6101e4, 0xb7b73686966a632c2071d0194e37297665daa1a95c70b0042bde9d0558489adf75bda8329e34d9245958f1fe714b2c89e6105dcea6c20dd20a12a5a436ee3bda989c1b8b72120d85654fe11b3049d72396766dac2755cc634ed03ba16c101b6, 0x9da97fc25cfe5ab460dca62142105b4717a61ffe77ea4248eb1bd2abcb2145b898ce80218ccb9cc4fda52de10784f691201a9ffb6e26da8417af0efdeabdabe8472a7c10d302f7b0905a542f675e1220e8baf4d1bcbb434394538b4a615781002cb516e3cea453109bb80c46ab25e17d62c1bc98c05727e021d2fe8de5c000cc80b866b841bffc1a8308e18f80894988ee6eb896192511fc96e1d6424ba52247e62c2d91bf4027ad21f490e88cf29776bccd22abe6c108123eddcdeaaa9737794e5e59e6449d4d10b297d92a3a9b6cfe3df23e4a35e62491d92c5afa9e62c3a98912b688b1a10fbe96b5d5b9b7607a0702bd70ee9c79ec35f62c9cd4c3a6025f92ee2c06a964380fe6b4602b1485e39dad94b483b33c6568809953dc1097302420616f8d3a0fa566095ae41a228f0c66cfcdd83992b3634802908e43a8524af6a419958d428432323c754c624f3fe46d06db21bc372f3a473bfe47eadcab67d4e5a4a4282768ac6569031166e5fd0f778ea7bad0760c59e67b63f5c8186cabb59f10603aa4eff5a8b398bc8f3908853db62a6e353f602bb9854c1714988f003f1b4d1c23a4b23fdeee694fdb30c449c5483f8d1b7db49d0b4136dfa6a51a68326af1d470b332a1b2496a2cf8c62618500962ec8ec9cec6e2c83e66d7677fd178d741a78c908c36ab09e6388d876543f1b44cd6a1ef8bc7f9281de80b8d00a82, 0x290a5794c871c173cd8a50559b39aa9d4746cc7dc9b84cadedba7301566c9998f19f187f26179f8e060ad8964915a113de7b5e9a84d41f04f1dc9348e2dff402e9cd03bae767b7ee8245e91d61a03902bd2b87dfed8f7eb5d087d8a09a48d50048543ab397f39297ff4dff3c90712b835a82861c3e5751ccf4118afc9308313ec2f0fa8168ca1b0555e3b7b659308ddd1a7069e94b26f29626ac3f69de2b256a623cabcb85245f3e511900344, 0x2f8d095d8e043ae4f4b5e98c87d31bcab2253a8bb6b6532b2e40ca15aa011938c8ff62d5e1e43bc43aefc9cdab6b56544f00b6, 0x145b05c91cec7dead46257f09889ba6b8fefc342f5dfaa8cff77cf0fd0ba5b888e2bcb5f9c7ffdf519c90107b9f7a8fea61652271ca443ffa922b6aff46febfeae97a76e41f69a28b5389b13ce0cea6bfbd849b3af895fc58a0831bf98e82ceb74d5358bf9e5ecd41bd35e21d4d8974cfbac794c5eed78815358ad33cd244cae78ac0b8ae5200a16e341a09f21dcdbded5792a2fa2a38556218cc5f53e8341ed2e19f592015c6a03edbfd99ca9ec7687d18c39cee0c86f6c0004b54dcf464526e64d813d28876cfc42ef1ceb0745f10b1aee34ac8279ada83eeaecbefe9e35a09dcf909606c85d7004db6061b3b0d45b26656162ded0b12dfc6f7f2bfd8f286ef363751429e0bca006a8d60b3cac253c0be9403d1ab0f8650deb565cdfaffb71b8ccc6352a401cec39ab1015dbf4f8ce86a2127e23e3da793ee2a03589db0dd4737e847c9323c73236476108990825040b2e3970ffac3b03132d326f9006e3, 0x401a5d0f51b5973925c85474de0feafaa86864fcc142df8cb012c6e98c41be9054d0853b5f6cfad421621e86d54867eae92dad69bc6d7d9e5e2e454c3b808e5a14ee6385be929b44ecf1f7e8728347da2b9d75aa3efcd4f1aa78c267633d3bc2fd527a85866d6eaa75ab905390a0580b0838592dee1357072a1520e30d8d6fed7a6a4cae2d3794fb9ea516e653dc1e28601aebe36204f38ec8db23ccb8dd303d52270f2fbf6e9412490bec3b7c650d7db9eff1c7fd61920aa7aa079dbcbcd517f90e3d34f63e7acac3c211276270b31d0999e1229fa04717c9ba4c9ad5b790a8daf899416d0fd3caec675f8a05720e57ab0826479de593df6ea3f54ba9d3daea89438f1090bdd1a95f70c8c133a714cbb7dc8c7026e6b9c0bf667636393a15da5316c7d079d3e47dd2da6abd6725865aa9b3bad20aaca8de13e33e1f5e3c56743a9a145d4af453353f43806b3, 0x2e65775724b78640302c866f5300c67e65ac73831339b507fb39ccfbfd8ed5f590b76d485fda9a6c67f8ce54e918fffd36502160a52acdcb53c7481e986c1ebed271fb68a4db1b6a1ea2da5a90b54d5dd77f6ae7bbcff9078c9fa515ee7de01d43bb89d1a07186010116, 0xf472a9c4bd6eb1b965a0818e27ae83219f73015a4f72db6330bfc2f659ded85dd6e3242d1cc16fdf2a06ec617ebda86791e6b7411ab9e5e5403eb9fefaeb92bec8fed34eeef318d9d679611f26be153b07b341364b657c31e1a67330a85f2adbc70824ec4405019e5f0416132b352f3af59f678ef4a3ff9c3e182405acc7dc223350ef8e5c446ff61d51fc566fc0c45c621805be52f1f4d9e77a83b9423f2716a252f25704986fded63de5037c939ab91c2b55bacb0ae6df0043f2d1697706d338d1400469fcaf67d72cd4fba75cd4d52a9343c24e653c1561b01b7d4af6423526a23d521b5435a63b5268ce8d1924860639a3c0d8421d05a0f5bf4b1aae5251f27d30e2c8b2413e4c39fe4501de7faef315104fa6f2f6868c076aaabf03fff8184f2d616f8de4e1619462b913ba35488ec9297727d82e6c05e180c2aa85bfe7f6bd7f007cfaa4be4249071a3574f7f25b423519edb67a8ad4755748b310db4285698f4b4a550ad6b3eb077062884197986ef9007de64eeb753e7744e84ec697d3210ab7d663b00dbc3e0a388da6c97548f9fac0027bb0c54b873acebb067a073dbc732de40b4adbfdff1954abdac4b18840647d3209e9486e7297490c10851f9724644f215d5b0417b0833618565cab92f52284b59d1885ff908fa4d9574dcb5fea697554929b69b33250318c60546e0c9919c890a34c42a0d0a6800bab6f1061b55e2ae83e250e5d3aeaa9317cd4b4d86dab566157c6fd29e97b9f10524, 0xd5a82aae41bbea75a40ad1d7dff07b3c23dbb1624d7babbec4a1e6d9a5413121bddb69bc852e4e545f83083eb165c77c906d5bb8ef0c783bb470de87a45c3ac65471dcca2702e4fa70c593141100e95e8ef992caff4557423d397ed93893d8dc8a43485c1d1db6db4c5795e4284b74cb51f9b8278d2e13e3106096bfcfd94231b849d64bca5275e9046b771bfc16e3faadd6c47777f32e37fe99023fe139421ebd39a79f2690f66e2068c94b5c08af820497af1214740a1a2d6c635c7d0e32c47b9b0ec9745a8d4499b48037539cd24088d845b8c9fa41355653d10ae54d544388ab28559a4b2fc75d01fa706bfc5498358d6c8c3f9075d3c931fe78bde69699c3a19a03c27409d0542, 0x39a3e4638b4718c23609d584f0d80c8eee29c026cdcbbb9e4fbc15c373a98a99cfe24ce6ec32853fffffffffffde1a8114099832b3f7ff26b3b88c45d308058512bc1012c64f4434908d568c5001251f5de26ba204d89e97edd93248d94e4019a681d5410146, 0x22a5cfd1d40bd43cf6307ed9e7334a351cb2741786c11ddce1126b7952fb704c6ea033da91db88c40217910713e9c71666ac1bd0ebaa6df0eaa1ece3892dabb137e94405ce536d03dba5bdb3b3548280ba532a4b24c513c80f74c923ae111322aa1c1d0f61d19191fa881f0e44cc0f557ba17d442f25dd7e0382118f0731630a4ab77116ca462455b572590fa0ff7e44eb952902fb6fe46ad58bf30002c5, 0x1553de8e0445a6d91f040b2588099fb200cd88988b6da39812232ef00ee004a2531d32cd50493cffad3d454ad1740fb6a09df8a9ee2ea83d26e9a568165c269ad24d73af9bdbc79ea4d10f5f941eb8f2fe3b80c2c1ccd38f229a1e32df3c9790e7e05f787ad37cee89464d7e99d66c4f9c17e793907fac3e8af0298e3e743e249456acaf58035da752ddc943998ddeac3c002d4, 0x4b329cff3825ece082d595cb34d6cbfc50482e65aca921f36129404a9304726ad39ac5b14f1bc78da8ba6b7fa76721c0d0f6e10f81be49a14785649a42b69fbb82129633bbd82156e4b9a7ed20d7be6c85069c8d61809cee1393dbcaac401bb4f74a6687a2dd21cf05b2699e80cf4f56f6f3581ff0ab6b96530edad126db05458c6f7a6b68ccb9192768a4dd33d41ed938df1154c3e59e513f3fdf4a6d18a59806e5005e2ec08ee119c462fbd9efd47e1ffa638da3423bcf4ce5e1d2c0363f25ae4f688f73e112c600335, 0x1c750d41c735431de5495fbd19392fff586a2fa9b2b9ddc84bf00441c28f4298cf845955c4832fa2587b34efc960d06a39a8c806a285fbfb8c9a589dc573a1c4fa12788bc62dc874051fd13fc2fd6117e8df018d3211c6bb46644c97d708dec82d316f0e794cd347e13be0afcb99abb9ef0010bc62a44fed9a8a38110a9c8c31a36f6b105f656bcdbf3eaabeb9dc8dc0b7c2d3b6eb0161d3bfb6ad0633ebd0ee14f2fd0b53357af9efe13f85fa37b069a3da975ab91230232e10a2e42117f5fa88c032ea6f72a28382062785c2e3d5a673551788039405c16a5936f019795ced6dd9075f2b5413ddd371e434c0f8c23903c1ed5c06a46a4c58121b3ad364a2e3f98351f59fd928febe0b9e53bafb90e216072fa191353de563989c713a0afbf69ec6211a9a631b4d9fb506469f0fceec58a5745912c2a50833acd4092ec8938529f75fde5c8b8773fb8a6f0c9d500a374cbbcd1d80062d9e25900466877d957651f81ab22b802dcc39d1e387ab37bef413545abd72a8cc4e008283e4bd0e329f4e18fe6642b6b898c958079a9443f2084bcc56df93adbaead44045f1f289190f10a9f1b7ea482e6321ce5b9287f8dec1fa0cffef9f6aed3f0d67e925073179e37b680048e48b8759bccbd1ee703d898b28370ab628385951d79714d80981ed71bcc2483a384d043b05048f0cca763eeba17290d9b9304d37768d9552bf77f58e297d813cc1f6ac992303a350e9d5b2ce7806d1cdafe49aa48c0d7710998dcb186576fee360ddfb742a5b9b850aa44cdf98e015b65d5bd3689041f64b60d0beb0fd0309b924fd0392a8511c97ebf64dbe42ccbdc255b9f0c27367e9aefa98393ce99d5a16edf69743b28b8e7e4dde40ba25058c065cdb6387b69690f6454f2c5870a6523deea0a14635ac20a063ddcfa33cb0816b3971773484d0e845a1800e731f7b434371d036b345ef5a00a99889f2246d501a4838e51bfd966204e1ad5da6e5f945745f127e035773bccdf28ad617fa74457d41093617e040ddf0abaaa58ef6f94d64637d5f41e0b52cd7b2d74b6b06560965602275463f515b871c31ee1eba306140162562687f717895789a29e6b82f391989dc7f3facf8fad45164166d11bc544ebe9f3cf89e2331503f7e3c54ceebda9e4d5bdb209685e8b032f6f34267d8179c8e962e6447580bc27e174a161e0b854af13d624f4ce2ba629a4ca4dd90cc2330325712224e66b497a9d927a8eaa28e13792919b265fa1f9bc5bf9a16da1c3e9636b1d42fd4aee8a91950342a10e29a5a03ea7a528d9c2c4681c710bb234b0ec469211c6cf8d3d82046384e013c80cf5980adb44238983e9185f8a055d9b0d4636ef4c6e128b6837e62141e401b7c079d75eb378e3e68e577be156d2af91bd768093c88c17e36302cca8be9638ae2ccc2d21883face991376a5fb06722ccfd8fdf36143b1da05b91c44a853199433a41cf43cba8b717bc1d2852fa8791c6e01fc07491b3efdbb9635900158239aa7b5bab9e89760dbd0a5d5d7af50dd8c240da50428153580aa6d78876799a25254ea931915e89d9c80bef9aa0a0b0205347b4ecc00fafba5a371b01dc5791e3654dea030ae3107896cc7ef74cdc31c092698f3fda64186f5418be785f4749f2420cc4d1f9193b18d0e2e82e8da4607bfbc768a6863a1ff96341ed5c6b859824ea9c1967f26c140f3243016810fb454a8ca29a5e4f83c79584d4d9d6859faa1a62cc770f3eec4915266881a21bcd5ea3500989704c8839f55f3697d30639ed00c85782b2b6ff42b22972d8cd12a88a8c25a43b5275a019d892ed9878e1a71f83803889b1cc70741a02f09ab80ffa1051, 0x17686c6e369d3f635ecaeacb0af38caa215de2db374e85d4f1432c48d81dc7d29ba0d376eec0d187cb3f7b00e9f4d6137f9feb423466a9b58fa4659d81cf68b2fef9fec7a6056e187a0294c6a138c99c935595b24a08289da4af3be25aeb14fc338c96e864e00badcaa8ea064a9a4e2084978e7a7e6befaca8e09004674129f0be1af586557c739d2889a5587bba2cc7215fcbec0a12e1bc88edfcd1488d6318fdb6a3e5167584d8f30b98d8dce336cc303b692ac5fd6dd3a5536a040d660ace78e9a06363538d78bcce1d942d8058f8cddc0cdc36471cc9682dd8e778d2b6d378cc806bff3aa78614d33d878f11c082b8b828971e13d7a87507326843b5459691f6679548674b476128871273cd667fdd9815f80503, 0x7c817360725623961efbb77e0c7efefe6a515f4fc4fb3fe096d336ae44b60036720a6e6c701855a4de2c9a4db2401b0b7c0a60d324f482938003b3070840efa77c1f506a81f34d07421e77d8446600083c4157c1aea00554d4001c5, 0x3cbca4812ce0f78e8c64ef24cd763db18b63b84f430197b8726b3c296c954c42103c573fda707eb81b1cb06d9dbe004d5185f04eb251b1078267906641a44af970437a8ce8296c1eaee690aed87b568ce47ac6de9f9afb607ed7d9775dccfc2efee4994255e256b3dde1957b908776499b23e5a5dc357798e5c8796f668c26e61d107d58a7627f0d1673db8b85d00f4700f9a35bdaf138c440d5929f3ff00c518f017e0d2e186625ad94327485150d402cdc12f3dc9fae2976fb193bb50f90539b41af6961b7e97993f41d254634acaf0698a08e66f62062bf9c080bb82f234db5c1ac09fa0184c9f2748a3ad843b95fca361a29d8b58b8fb208948b6c4e88c65cea3a721e48209d0ecc8cbef8254ad502882dc96ba18e9c6b41fa956a24672939222e09d75d7a78011c0385c1f47f82bfb0fb3e5d6dbee6ed196a08cebb8d2a0d2a91c55e339c3f195f4eb9acb6a903626a7a082d079e2af6834793caf4246867fdedc6c9e05feb8c02007a4ecb11ad9891016d8789bd16cd3042077270e24cdba1d9c1cef28cc1b2a5c45df6295974a277566625a2afcfd8c542af60a25285ebeea8e3841854497386edf5866865ddc8db142c894aa6272934a40f671363ed250860e134c5db4fc785c07986d0edd7ba9af860d64b343cb52e9e2a9c81dbe93fc234857c891c4acd63584d8cf5063fa23d0ccd33604f2d8e6f976bb7dc8f939b5fd163f83b637dbadcdd8fa3ddeb45ea51aa8335176d59cd9a89e2758176db797d628dd4cc5e232b2b293dcac9986c8cabd59273081a0d86f4f98206ab9afd20d4c4224684358fb6846225180871099578d4e206db3bfb972b9e84b21d22d9319475fecff31fbf9d39656d40dd40b4947d8d5e8cf70af60579f29ed6b17ee4ab30eb9bbfbcf3f84fdfbd2517b8dc4e6d0e3dd6d2a93980c019373a54b5a38cde5b269d30975e52d7c64acd8e405b96c30b08492ae76a2081ac086f1ff27fdcf4d9c2813773d2a34c1e1ea5f5f44dfeff967351b02fa0c6889facdf878bdc0a680343f7db0499f4bac8bcf7f64a1f13bf101680cf0d6558f3b4f449acf8eb28785ec6dac968017ac55ef19e941a37e717b26bc0aafa460f98552deeaa44b364eb4c2d75184f40173f09e3479f221a513b4535729536061d5a0289c4edce743b128b52c5d002a93f8f3d5e395b693a9ab32828ac34cd58c989eddfda59a39588cf117323ce0ab8dbab32723bb7b133b2f9607eda915d0d4d2fd5ba6c26f52a667dd70878fc8e07dce0e91, 0x628845ebeb84d7efb53ff394593b459ab7e5f96bedcff304219a18c7bb82983e497e1c35ed6829286f768c1bede9c375e80ef727bc34ba4437ee42d76c2185308fe0c86bd4bb9151cf9b9a34715c382db340b9316303fef2e083f77c49498b9370c707b000f26f3496ea0da1b0edd5c648a381a0fee0c38e56c34409df5034fa511862e31a0265080f87a57a81510e877f8aa14f4719730b32fed45a7c310ff1785d8861dbc6f6920f4cde0d4f82386d45809a46ff7764d5c03f86087b355a9fb2ee721f6732172d07c8c9712a0fc58dfd0a3e6aff11af7187e9a66ed8dc6bce4c3edafd7818897b4b592270d3e90b1a038591b43d7a1688a45ee7b5e9b9ed36795e12e3e24fdd85f9655a9ffbafd8ed5eb5b5c3919bda1a18fe7097f8eb19becc7e9fa450031b2dfff6010dbabf30a0608368ccf09c3f9db8693169a4f216a9472e225c5171632a34b762cf86b79680e0dd013ef1c7bb292622016b99470396676417cb3cee639fe74c725eafcde7185705fe0ab11b5edd86d4b4351335333d08731514093bdd46d95719109136c3c10f5afcaee494bd4229a766cf101d95fd650ab83eb3820e3f72cfde7a9eaf24336b121a2b7c89b272b8ba1fd073bddc9089365fe62438e074f8a7682a289684d32cd99250c3129e8f3b4da72f357c45b6a2f013a0c931eb7eb0643681d47258eeca437653b0f76a4c041ee544d4b5a98a5754df29886f5b4986da4e5c2aa920c542d85318a7fe064adaaaf9b06520934f1fc9251dc7ca908b8bbd46fde2773f9fd31fb20aa982f3a04fb26d602c6bb7af030a9a805f3c7e58030c90f6e03fc8fd09a73f81355925e49a8ad829baaa4b29dc9e1e1cb5c96707823487fa64bf44c8c4bfc20d48d873a5cafc6471fcc9a2624036a7e1a95ae6fb18ee1b00387db20590ad31ad71083d8a825483352ff3c1312a697d29e9584937f439ee897e65874ec673fb149eac0d37bdce07acbbfe12726656b1f94f0fbc5a290e56065153794777b348b2976f2867aeaccb49d87cee19595c1eed1de4e5e8ff7ecbdb8ca61b26b57477066cb5074b0332f8f1797a1453830e240bf2, 0x55d909df1469fc5c83d014f12435f121afe43d05f97d1e71dbbf2733bba863d3e583826b54a0ae95d6bb1e44ea885595e0639735058caf6899932c4f5182570fad51bd42be23d31d687a8e29987acb77167c06555e221386ed9e5bafcda89a3b92591aba8debfe1435345dad0b3f54ae24687b8332031971a2824f8fb2f7c65a907033aba537e6765abf6e233b0fa5315f9e906aaa3ca186b0ff19fedcfd5986d56928451f4dee235f062c5fd55aabf986db1cf41233c22b28d22d350021a0df57da70e726c75e10c948029e194d94c4e47c4141efae28ded079031247c749efc2b54bf17ad9bf4f858bc1c3d9eae716b5b1064c3e1e103426db0f702c626d21ec60f05f7f2c8a0a587aa227be3bedebd14ad75d3e69caf286fd5295aa9e5ce1cbd1cee0e0b6a7645b74e957bbcdea91a7fe1a552784a712d65fc095b37febdf75edd9ffd8dc2ee327320bf5543bc767e08fb214c606b9d4e006a3, 0xee4130024813379ecb513af0632064c3421703c7a967afb073ebeb9162d60283ebb6e31aa7d7e1870d36ae0e5c1313dd0de76878db224942c195fc3cc6c1e6ea814d901aa288cf21a2b264b2829638c89fd9cc46b1d1e9131438601d4e6015dac89ce14df837562944dda9fe6ce0a8517a1321ded8e4bd8ddd876cac7c392a8025a3f4bb7227eb1c900092aab5ee50d4570c70d7645115b5d7991ac024b2f2b9fe2c43d0afae77097f2f1f4d05736ee033b576212873a4adf57f84e2ad0b228a711fb1c42cbe7fb3de04bf5706fea071d637bb5c85ad70dbd8daf4995416638446bb618004830676265fd05fc96f001ddb18a0bd601a99904b39b53ae353065bc42c2bd6d044dc55b1b9f4c0680b200c296ee7205d8f63b6b3edc158d530e72c9304dd833786f7883b0874b5958f3a7cffa4881971f10b879ed52de332dea1ac699214b3173327e866fc13657dd63994c5cd6b534ea2e1761cd698940738e3a91b2b183b253a3c7535f4cbe0c3920e9d4800d35a3bbc7ce4d32bf1fc2757f00966529a933d8d2a2a8fc8e1387cbf80356266067076a1e6a6a6947fe4648251f61941af782f90fb1665d955e855880f28db6ce037f6c3ddecf935f87b41d647457e881724122631c1c37eee9d66e8e77fc9b2f0f1dd034329a47601c229a2d53c3d13064ff6e5d25cf0e5f0f72eb00d6d40fe10e822225aa4cd4556844caebe63288922b771fa1b324f7afe71b3264c02f2b457653e0c8e8819837b5b64c77c0effdc5ca20cd0bce4a41dc06d44cfadd066aaf16468f454fd781618a0d4174bc47e19eaff9771f714b681d0961ed5f2bb0fe8a3f5404f901a43678a15b4f3f86e6e369891795a3b2177cd970846bd48c10de5473eb72fde9eeea606510446a5a2e403b0b1e5ba96dbdb500ee6d3550bbc47797877205ff6e68e7d9d6ed799018289bc9869f93f9f079d26c1f82a457a2c7de6050fdecffb5a5a5d52366cf1df15c7e1612cd7b24186f769e52d770f1a194295fffad3fd0253a72e3db60ddabf2b089e7ba77f4db56553210531c1bba810cf559b2afbc6a6cc04366d7feca23cba055325719ea65efec1751040a5a290ffdefbbcdb72ae9af19ffc5bd5071d34b856ac8c8d4d4737b7d4f3b21a2b120cd70b893f75424c1fcf2fba0d660cca60e2b0d41b845a2e1f025bae027391b849507aa8f041ed519b0efef43dac901fddb10888981487c37161298fc0b42, 0x45309f12357d5e8b5b2e5820c728650d8a5a563cfa4da5952f396d76086ab2ef09f5781dc628e09b24db15ed723af5be4dda3d4150d0ffb1dd399318fbe5b208e929a2e3556bea93c032c2355952425dc3af5571a4b48a329ff8ed62522ecd05f21c5435f446addf5b3ad78135222a0ced9f34f0af1911ae9ea10b3f44a6e43a34fd8a8527934e012a984dbf805505f260a3725110a399d92ff678657eb2dfd3180e27b913753bc5e95835ab34dca32caad40453d39349764be131dc5a1ded2c36c8c57a76761aae848e8104209cb259fe26c6df071672f9b7f00424, 0x111b2f33fcb6b3195ad4a61b62ca98ed1de809fe01e00f4c15b6414b940eef551fdee9e427c04f0d3a952237e7b1a0b8f742b338f07d1c6dfb1481351c6f662a7501ffde7c3922ffb6b76275b588c7260eee63b04dae64e676b6f0f9bc7b572cce65d73c703653f97742f67d7b0d2d769286cf4638d70c0208e5a74d30385316f543866ea6d852dea9a503507110226b3017fedf54aaf7af85ee4d6136fc3ef1b196216e9572b0f9857f10ecd7cc893ab0de4260ef6d92f801f7c7e13e6526d93669fdb3953b41ea2707ce6aa6a552f1c34021f622e3f777200394, 0x697e55b50138a9b40bc59250d92e9e0028b9a2028cc4d2b1e58e8ec2d39007f3c797f5492e38c5eb90103, 0xb478bb1c1e97beeb9012801540debbd37b8e5e29c4cf4529381a0ad805fc04fc7d4413d2b6ee5fd236e8f3972be48043c35a485ba32b9c9992c1606b80f1d18cb4cd4a7e3423f82429cdc6e57086eee9bf011766186cf113405427219d630ac676127eccd12de89c88b73b873bcf6800137, 0x761a099d0716204d8d8b7f1928ce31ae98fe47b61341fdf85de6a381b55c4e0645a43dc27e8b45e0e940ed2dec59a8c51c3b1fc0edc0c8eced4b437beb2cbc56596d6b99104f4e814c2a27f6d5f82c896ededa5707eb9e9b93558e865224f95759795aaf04bd8cae7e4855da3b6e38f69ee356c6db59155332fd975479122dd0a252c6810176, 0x24ae24b03416764a9af8ced7a5e253fb3a158772ec3694948205634a39581b9699ea3ab4e10a3557306097dabf4003583cad074cdcf7d59a3785bcb780586b4ef03cbb20a3fc154f87cd300a26e34970da9c20077094b525762587d6c153968c84af3b1b8a40a9119d66c9f52f7d039891e084c753e6159954066bf09f7b300c54b9fa9cade0c6b0b4da834debee4cfbdf9984b58ae002b5, 0x6fdf65184dc2bfcbd1dbc5e4c5db07c0b189037e20fdfcf1b7f9ed52aaf3b1071b175cd9bf62a406662200b562126f5f64d69e8faaf33f4ab0c1e939c20182, 0xcf8ba7f3a1a975404abefadf1ba280561a9c0595941c1a9026e339aa553e7d2677b3223a4f8d94aef9b1e5fd8c154a363c70801ce506113eee0119c4346ffb80e5893fd877ae6fcdffcb0bdb56d1b983fc0ebe14432ed574fdbfc87d8f193b9dda53f214b02c1b3680a4986550738b971d4d09144ec9f60eb947311bdc3723048480751a34dc696fb9d1f21a8932c215c5a9ea22d68339c4c9bfd0dda7491f2c7e28063bbea5bb042102e5, 0x9193f7b397a12ed7402a97908847921e9292b9793272219e44f3bec8dcb5e820dcb428800b16f4352142232ca798080faa145c5c3e0a1ee7259523fc5e7ff43d34a51dd5bc1940e3805f74bf7f03f9c1f014083ecc8cb341161bddf3a3f403aa0ddbaea6ebbb1ce0272, 0x4a44424bee54018bc998aaae28dae833109bd592f6a739ba60d22eaffce8d06f6780a0e98ac284fd17be9ccc08e4d0092bc2958e125a8456678699eb7c4b606c5567eb9986658e8e36a8da997511197129260803dc45a23807c3a82d52b004f5514a45058aa823986d108ba0162e9d1d923ac23247bb4be827b3953d425aa784c276f3a58978318b7b375d5312d32079799a39784d51447bc95affa7d513ecef134fbd743f1bb7cbd3a14604fbf09a5d2c4aec4712c82679c7924f49c5af5c5c7f13a5e81e140d2e9c4d6f83d6d7177ab41a73ef9823d199fde74c63d3f1122c8e43b2004c3, 0x2515650ec297686e55b8f8ff414ec7da06e88488447d445d97213abe581c94a8c3cecb41783ee141f4b2a695f5bf1be63f49279eea7e4ed4e40e942804333256d62d2a65df9ffd26348eba8c89d5235da5d4c5f69b9edf061a3d9369d9d286dcf36aa812d044beff11e0d4f8cf706225cfa1c6d1b7db2cafc8827d69c0d310e2b609dd0cf533806bf97428f592685c9e6ada0b5b18dd6c7f5186098c59dcdf7a7eea1e60aaf5986da663b77b7dc9d028326a0d7a0d7962f24e0c93adca86f05a1fe140c96ed6e2d0e62c0b238e16cd50e0907f37670a47c7599af83919729260b857745e6aae9d1e0ef2a34662be5088a74ae33e3a8e094f75994e679cd2487f39ccf41c7ca816c32532c68c9e991f200434, 0x401b7a08801b9b09d16a3c3c6cdcae97ca9af009bed71fb67c61db0a1d79ed63806d7e906d07cc0823ff2f6e0cd46dd2aea349af9517c53a03a1cca5a3de636822e84f7517b1073e382a26452b470f2a7d3d75343b16444a630dc9ad8817c6ae8be8fa282308a2cde61de3352a3ef8c350f2fd38c4e037b6bea63768b84f0ae4b0cec311ed27cb07cb5bf77391a1221445036686d27c5345856e9669597671facde9b69412409a1c22e5374c23965c8b7e7ea3daf5fc21d74436bb22699b9a003b4, 0x793b8434f90fe8bcd4dfb6cc25b7ef62620cadc2127a9b51d3eb2eec41c876d5f9c705b7587b6a1727714dd9d852f2e487ce139bbca9467f70ffb54d4bf82878687d69b1d557804efcb07119aa86c8f74ff836556c549b33dc069fbfb6aa44cc4ee7439d8af77b6094d6989df26433e1a2316933db12beb860b3357dfb9938569e232fbd43e1d1f115294bffcc90c9c9b8aff7c73a60db40fd139645dd21b4a7f2d95783abb969df7fa3b60e8ceeba879d382d7a356e5e18ba6131e545fe6eab48633504ef288b5e9115d086f3b4432742514a0151b3269edcce578a518967e448a7b9e5a2aa7b783dc5ffdf2fd4ed7a3eeecb3b758f47a7e710caa77f59af77be707fa7b1dd4c22a64da974298b0e761ade5a791f122225046d0afdf3e53be2be340962233af635d94d4638d58e2db4dc772cf2b95deb8abeb65f0c378d9bb1796be5b9f34c4987827eac838e53cf3e2a02a49ea4ee304e101a22e94960c3a4c597a966b5d162e4f47620d019d414de43a02495d969fe11bf8c5a1c742a58100ef0039806adc29f971f319d2c4c8682068d03761b556989dd9de9c3ed8d4462b9b3cd65acf50bd024f2d358d0519706c5796a28d8bea829e2491f258d67250775461d3bbd5faf98e6e48f452932ba275b11e8621d33054a18bd95568256760cef758a010540aede63663ff815f49fa8472c43e305e001fb51f2b0a8dd2fd140ece1f54731cd7b8c7659e78ce0c9ff8a74aca0b3bfefbd5ba366fb2f68eeb3a85c725bcb740ae3b49a9d790d7fcfad8f907aaeec3c6b33f951827e1cd7e762a5103caa46887f4c94a5d22f0a100bb1c4cba0767d9f5bed506e8d54fe2200245c13080ea88f0d5201ae0d125eebd27f395516c22bf50dc93638686a2f5a1d9b4a351091bf05ac73a9d184a3ed337b718f389400d2b732f47ca501f3276fa27b8cdcfd59741d81e6ae3cca2dc19a3f77702db065fc0c81216093d177cb9fe2671e0c33a825294e2509827b70cdffe04200478ecd2741c947e99deabdddee5b336c118dac03eb4fea134776202bfb4e1b12e6cc637808709c6ea00953d3f3e8096a5e1562e9cf6608e7769e4b6c0f7b26bea0b18cdbb151fa442d8d90cdf5dd1bd3edca2daa0b5e2d8f831c7d8717eceefb30a77d6ad03612aa24a61b5f66f4ffdb958d85e005cc557550f01, 0x10d548be4f647cd38ac423f38fd0a1c03fe47aec0c5e618cb7e34e2775c29c7bfdb67e512be1aeb10b71f5a539d5b669450ed5a06937e7a9d63f47a545816b78fbba22d2c23288610183, 0x35a001884e26b95bfadd062d7dcb3cd5822a5fd9cf08c895b364a63893d1209e2da9c52a4d067f22ed5366282e6efa049111eb2272373cdba8790c32d597c1506bd7f8d6a4dc03f97eb355d2b96d84143ceacdec3aa7ee58fda3ae2939be9000205, 0x6fdef2d1e79e0174f34c95cb98c0ca743767c95b35b90706ea955ef215aa292c4b2efc21632906a53b16f0ea35c012b6030c12efe4143f72d2b3c5f726be3faa8e6850eba7bf4a5f7ecc45d0df9d789b504dcddbef929c6caa2c3aa674b664a326e451d65b614d0960a869b00234, 0x210247cbb2740eb9cad56bb1f818928665dcbd1c7d39f3e011f462c00b5b94b40b26e60c4805b01b5ee7c137053c9d6f23f83f9f3f2762168b20b36ba0e45a15880a585f5adeca4ec485dc8ab463ea2389ca749c92e5589614cf3ecf9f6b5cf604e5ee1113a9aee4173632da602f2cad9ba9cbe50c3cc0bfb5977981d3968b98ef220fcac3271894c8e51892d61e5fce2b111ad2f658d1093818e1fdf33ea159270903e179d9f468be3b2cca4146928a80296998bc8be6e260cdb61adcf7f4631d2f996b276f483e3d2c23db5e2f65fd9c9ee521f14df07ab4f70f0388b426841cdede965b79ada466e89bb02c385d3de32a7e71c99969df3213ecfa0ab63369f6313743b3199254c117c73cebd1fe80593, 0x282f7c408298f3a7c6a25802809840850117c586f2562d660fea00b3ad04c0ac7443929309bed5a74b41bef5cc5c5a56015d5b89bbeb6d86218b4ac896bad71f727f4e15c68b046d16c983a594c8db368bf49c8f0114c3dfdb20f008c1b0ce3777f441f2d39c27668ac6b2b55b7e0c48eee50ef018e50ae48390a7c48956725b96039418cee9f7a756367cc141a0571b20f680dde723d2ac8b136e2f09451b3c74ce385eb43abccaa883d0f5b84bdc801f84a2c96c92482f3474a248ad35017d1d473d61f413603fe92a0f70054b60c5fc6110c2a42268a956a3dac2b61192611f3828ad49cb941e86fb6bd75589497c59d700d5957a3ca341d61b37f397396fde726bbab90b85c35277753cc0ea6c6a952915bdcda76c6fc12a3b601b7692fa8691f9af917322066a21ba15f061eaad0df4b4ad535569137e59b5b25d6aa553ba5581380ed765a75df6481492914cf1674da2694967674a61ffbdd63d4fdc0dc01b483445152376d0313c43315f6dea8ff2033003e8a9621f465a4e70395bf6b13813f8b65dafdb56ed53e3d5049d3ffd16ad606bc4e6ab0fac7077188f9538a8a8136e2678fa57c0db59ae7794360c2fc6ff14a71633f9f44d39091e2d7866692ee84132ff216a95a57103ae78d799820e2e917b10fb384d599eb6dd18327dfd5b42cf302f722518b3b514c6b361b02c6fef4bf22ae83950cc9fc1258707b32d4cf00a78a8dd10794662c6acdc2e7a1271cb2ac505aa4424fb66cbf53f6d578a8bf8831616df7020a82f67f00ac2, 0xfadfd0c7c66e8346a97cb092abe3180ed7d5676a9b8124b569c37f48a2eb7b12b25fcf1537e41484b468ad4e141c0090b37bc72cad32890371341220d3a14d0898214d4fa27ac2231529aa190673bc598afdcc23dc2071100db38cf685b7deced771d419af1d4acf5c826d3d10b4072e03119f1c53d793d19cb8f6ee89124b82714dbe001e4, 0x1f267a47d1d83b9ac1dc51b2b44defe625304966db4fd98a578f3ada304aabc4dc4b5bf41af1b6ac36725a41d567184c1562d039f9b4420b05cf675152898525fb8a7956aa705f725f0f40274fde3e8128b70db877bcb39074090843bee1e8ed875003ed3a9658d03ab4e38b00e743e9b1dc7fe7209bad572173aa2e3dfa622641efb8417b83f6b49c316fdf2870ad000a5ed803ef9c65a08015009f3703f2cab01dfed111e04301e2490ed8b3ac157598ca6f39be30cadb4cad3f77bab8b01b6e790c95075dcef7938609c5166a56a19a9c18c159577fae951527e9495bb9d6c8cccf36b5b21ec97fa8be4546af67d8ae8f59c704175d62578ec51f541dce7ce3fbe394d030638e55b099f1bcc7ba4760d77cecd21b91f93e97b558ed21cf1bf53a90dea9ee09de12fae130eca4d9d349bee1c11e40a215da622a0225a81efdc1a4411ebafc4651f4b43613682d14248514e5b4def0c63bd9ca02aabecb00bf5323f29a790be4b9226e88d37e08a07e50a84e7e6305b84cab63142706bfb91a59b51952cc2cb33fbbf349dc7d574dbbdafc8dd80945c029bf291ae0f80bec0d87e9e37677eba87f7e502bcf3be80633, 0x2b1c556d1ed1bd36118a279a4642823837669ede507ac18d770d92cdc7063b689d92b7b3a9be231b99a6d4b43bd31480716b3716192175776c20ffb0cea711f0f417b8b28529507bfd5a8cbedb1fb08bf8ea54a0068c3c06fa64d358d09ab858bbe1861d38c12574ae05e3c51dabc08c3ec670b88c8167ecad4079d2b2213854d8fb827235d3370a8ac3f39c45427c540a903c7d4e97b5c83bd152de83c94840b18a420050aa85d3e6df65d8b13a1c26dc2cd8d0ceaa398c9fc1e9a88d6b6a600549d2985cdb705935c8bb0311245fe18884f667084f38224f32668d23280503, 0x9913ab10539c79a4ba0eefff0ad392d453dc849c0856098d17b5b60f21a645653eb3807392a8fa93f203cb0773d5127001c185c5d03026981af076db4d431167703e4244562379cc06fa98547a93e5459d31e1745198163ef9b7c9e2f1119f7ca26f682e6206ad06e5d711c3b32a24152b80e7a6dea2ff9425fa54eeb0d675f3535dbdbba2d9f507e4134fda5adc24b57c639225dc6a0e1949e37d4caa61e2c1d657a8334a6c4ce8e95a0ec8432fd1bc340d485746c6d52d028d0eeb98e6a68856c5e01d27fc03be332ee152243193aa28e4b07fe19de9b9654b1902abcf758bd94b8295527493e926c36afdef1e9cb6c33303bb48cb09a5b367585fe54cfef217bfbac107e45ad7a7e60c876ead2ba6478d41b0e6c0e9e10614265fbc57367e5db2d0b5660fc737c6d6cb5739a5292b79fdd1d0c8a920200eaa9800583, 0x5c03e67000508180ff65747271b1c91c180589a418379292003f98ae02ae5d5a63a14d34100b6, 0xb6650ed0e88e8763b8f3baf4e2207c4cda612ce750a87eec3488a52ec69a4c8222f5dae95f73d024867829a54f8cddd95a554d1b7bf270264b969c8530f1e19481b9fe6e039004a3477032d4d7799f73d4450b63c16a34503e2a1fc58336b671dabb90ac43f50af26c19e1fde0cebb10f5729db31e75ee1c10b1c0a484063c168c6310ea2e5e82f19b56a3eeca699c01b44afcca11da5d869fed12c6c3a24dc60f1b74b02f9c3985dd427922b221f1024a568a2ee72bfcf03183c72fe14402ec16444ba86aaac2021463f0e7e86c3282394ed3fad1c42216b9fcef0cc46232d8dfcc666a65e6445795772ebf1ce709da0f3f3787a2bd033767379494839309282d906227cfd089208ee761156f4d0662baedb05f3565ff43e59e87d4ca6e593430bd5500e64fc4b105e943185fd2fc05957359cb71be13f529cdca92b2173b57c30e6f1bfd5dbb79c00eb350d4c3233e5b26d3c8666efa17feabb21d91a8d2b658d216ab006f31c53f7b9fdaaf9d0cc4e259fbf3ac89d6533393a337ac619ecb3f03d2c939f3770bcf8f4605e879c42bd19e9acb2c4764641cadf4496d77f930312e44e3d5dde7f053107866e5b41c6610a7ab75472cd48950db63710891f4e4cc6e1c1c9476d8649bd85fdff81e8bd8b130aafa8356d4af234f6de3adc394f63a16d732d22542abd8d0e8dd957a8f5a47dabd9144a38c51fcda7ebe5add7fc5d7067284908d680653, 0x3577b388c13412a3142a156c48f2e8131e0fe05e1e076da6b2fb253e9275b2369f7b003997c5d025225a6867565362a4ae34b7cb6c912fa328c60126, 0x8792ab6dfe557743a3839e9f7417fde652c1a1ac0daca17b1b8b62139d4d0b88566341ea0f9cd269af5c81ed6c5c749f919a64b5677ea6ba1385bfe1de523756d123e94ff38b35ff8cab7b9b80337029770dd0ce9e99959203f7567b5b5c2209d5edd0a96b5211a72c288cfb11c12cb13c7fc7f8059c07a00285, 0x195ced09c3ece21e19cd4799ccff6cb30d5dc4a66736134b04a3f582364a10148adf6daf503cd0aea66503b1821853c08ec2c3c86c37c0cc6fb4d00153, 0x8537e3e0e849a2da3b73b4acedbc4ef06bfb7e11260fc0af6f9cf09a88cbd8ce3bad1ffe9fe6dcfc7a9217551dd8fb057c3dad8e4754d53713c6a3460136, 0xb944b0400a3804a7c7f32eadf03d1b8aeeeba753ce7a572babfffffffffffffffffffffffffac994e5882e2d8b270dfcf61d5078b70df0a94a6e9a2cd61a8cd6dfe93a9728100b4, 0x23c2137cdc5971aeab71289129ecd6ee75e045232894897a5cd117148dc961a1cfbc62a57246863b383b343e030ef47391e2cbbc264f119f06460126, 0x12d79a9043c2b083421b1b9edd034c827ce1ab7707f734df0fccb199e90279b6c6bb85d91f647f04c016beabf641658917284e6270813749b6ca24cc4f48c804fc791adc4107b028221bb7b3f7b60364cedcad7992331eccf8b4aaece33e09a50b2dab95064c7f80bf70b7307b8f5daaa27bb97650ec8f5c1a82ef98d34d40e7ba914252165df980233, 0x1876f38892c124fa3f649e09b2ea307c87a979d28930f53398141a8f6270a2cc00d4dc539f20ac2b9ebb31ee51d061de0c4cef0c0d0ed55fe9f442f6539cc0385b0d1258966e14435db9dcb68c0b18d9c7c0e02b598e85f24d03c778df0c290941f993081ade16d002a1, 0x415f02240178911c1b2521c914f872a0d7999e1bcd2ca716f166d98b0ef2d39a516f9f94cb1217e3184be244e5bcde9cdbc76e6d76758e243435125ddcb5d9294d973796b094fd418659e01d2a023d655d37e2e7920e88a8d6b75fc0d3b520424fbe631b09f7cb1147d2616786fbd650483bb174c41df4ecf887874085153f47c10161b84951a9e630cc79e2424c10244, 0x737eccf7b45ddab37c449f1aeab319c5850022024292cdfbcbcf12b2e31296b40b16ba74e1ed4f80d8d5a929a3e4e2c44b54b882d963d35077608b423367a10d0c63dcd1806e7c846bc356d234f40805572a158af85958ce258396623a22c663b328d4b9e635a68960fd22fa2d231249f4042478ce5530b7dd187ce676074bba9639befca1a1ffb102e5210d273e0f0c54e3abd5f42842b6f332294cbeb0b6c2cc137d1e67c37e84e0381111b0773bb88991a04b063a59b0ca352018793b70c8170c53a317ce4b2565c1b3fac066380f2b3ff17a8711e9120d505509b0277ac997a7f7bde7943f842b812ba19749b9c488910df9c50ade36a2b4514a3f1d73e83990e071c08fb1ba66e5f925d0e725a94c0f0d410c114115599b261c2e46bbf945f2a1170e6a3f7423ff1e814e9344f48d0348d0f376def37040e3945218c43a93bf031f439d78878de2eae268ca4e1c15e9d28f0b77cae9b4442b2cd08d0238a52f107e3504e1f75146ae0436f49d272c25a4032299f0bf3f97ca5fdfe591ce135c9819b78f9471fc3f503513f365ba829d9be08cc0c9eef6e469cb91c97cd6c81a65971f1b9bcb8e137a3139e7636ee80968fbec0da7c547b4992e0d3fae40950214a046df27b2d8119a39373baec75240f75fda5503b1b51785d6472b1776c56fbe815747658e809d4dabc0bb3c393367ec1198ad3249f83f54ec3ae701a97b7ce8043ad737e04e0fecae5daab3449861308074f9e4684a2399a71819d8580b67039a2649b7534155f2e3b3bde17f037eaf39f5c7cb139bc77664bb97b9eead6684e0894613d3c640b9f574d98aabc1102898bc3232b2ba68729bde276a4189c51a133eef2b48ac36ab3aceccdfd8cc22018f2cad2a369ec14ffd4c938e5c28f042c3605fcca5c3e41fdedc9034cc756d5fd7e87f81e093f2b25151a0d8d1f9cb581a84021df3d4f377c88225d529eac7e4b4f045375a79b3a395d5d47786524c11575ce873d03ac9612abbab90f9b67aaa43c3c51e5cffa169f53838084519963832dac4f05515faa476e382e6125df64a19e720ec1826b9f1a6218fa940972, 0x23c12c9c1efa7ce1183bf961b61180766bccf1d3fa0e5b92224e05950aa124307ca346f4dbed4c8c6a5003d6529e95ac52d04134e147472a60135, 0x4b89f9aba57c1956ef74e8d13613ff2bd9a650447d03e4121c07d50dfb46dc64901e00b3, 0xca13d963b0733c47430826693cb5ebd4c4eda66fbe5dcbdd0ee00f618da39e2a1947a72a84f0db943f51e44667152f5a9d5433aaf255b65f8585fcd16d6a72ef1fdc1178188bc6d96a8e657254af16d909b12e6dcd8a1c3fe90a5e1d2a0c2c2efb347e89ea3dd5e7c8ed62a4d70c2d17027ee4a2c26d14bcc756774d797bc84c9decbd188a5bb4a2f4786f070cdf19ec1c001f5, 0x16365bb89e8b4d64cc1ee05bc3b5713aafee7ff748b33ce6fc7aaff6e7625f4c409dda19cc4a54d7790db06b53833730c256d6baa0542b0ed7e918fb76c69b915b260f26e00178711610aee096c65831325807f006f01f94e0c956a7ec43608156ae5bf979b958a867b3e80fe375ecf6aa0d4130b09eb12146008dad10626f10cdebcf148d667d96de2a22fcd28dc32cf6ab55c43f3eef3ede4881de42136f505e09361479ef17da9d54cb1df0d2cdc5a1b3832597c241da3bdbc5b9ed3b23a64be3e21c7feab4aaaed32debed14d5872870d2869c0fd1078f1b2e05d6f247bdd9e0ca7744954659057eda70b43150c085f853ceb6b279349323553dc81ba961504df2446928501c31d937134f900e81beba7544e4f846fc8ec55095f7584d7dde3f0c6632c18f1ab6895d74635b8e7338d37c1b988f919a81e1f6015674550a914843d1f190864802d207a2d28b9f72ef45d28c0e99cd4f6b7975b287c7fb7c718a3f8150d1a7013f0b1bbd18e98abbd9edd22f32256639cf8aeccc60d68764077d6fade1a05bfbc5b05a8814f4d008b4bc83c7c07cebec7696cf7df918244fc46ce43aeb9b3e97118ac73c86bb461f06180db16d54b42a750ec5d9cd8de0aa0859f949bd8893d9ec2517b99be263b0dd6457c448325c0421a9c38b24cdb299a7f9921e6e1a737786b320c3d5fa9b954167d58836aae87da9b5360be70ad8e5e696fbc0190025f4c9a6c2cd6c11c5888c1d243739901b58057609600a8c410fc7536547b67bf3e811de38db20e6dfa9f521e72c674c95bc50ca03cccdb4409911837d9982b26cda3a1312d360e5bc9517b26420dad24e739312758c4ec65942bf9cd3a9c393fd2550884138de9ce41dcfd6b559097f4b03be8145f14439df7867215929e5679d616ed06bdd74d4bafe35300d6bbc2c2f6b3ce48cb485c05a45caf9885528fbaa4fd87ff6dfa2706ea9774e76243bfe2db629522e1700583, 0x1b810de0238d23e6e585c92341a141665fe76c24f72addf76db6563a2e29ea9aaf41102a93a90580a29d2eb6e30b5d79ab0b22b199f88473aacc78defb0ce7992afdf436dccb4fc87c2e059c254f5cadd85821cf089216d109f81df1cb156d74a22ddb44ba51383ae4705efd9af111573cf2f599a5f9ead3c59af66779673b5b6a45d1b7531fca46f07021a9d02289de12abbf4c7fb3c19b89e106b4b797d71d4e77d100579b3327064003a4, 0x1679541cb8789e60ab4a299914ed0156cd112f0032259618180763502ac94d581338bb7ba7317320a543c4da399cc993fd7dbd44c92a8640697cef6dc664870936a09e1588319196ecaee86a91c51760dc7dd37b31a6d75ab4187b7f0201eb850ca6e6396b53eeacbd2a3f41bba0ea118a8b32fba0906ba88d3d8dd1902875385deb73eea3d879296cd5d091e499e8dd61de4a58da45c36bdce6a151139a04a6d90ad84eee2eabb5f66830531dd984ce53a9c2119cf87782aedd56723f33be11f951870c6b3565dffa5254be08943b44eca5202556d7e2e568c604a6e91dbbb25966b62a1b749da048dfc4e66a033d7033143d3554f20b65ecce0a6c6579dfbff7c1976808267f973dbda632471de0e574ec79aa94f6c8cf28ae63e437fab3fd1072ade9266a2c805dab70223f610cb047d2502a131ca53b7e58f1c435b7e390d7c1bf3e390b9eb0ec5a26769c1129cf8e6624c2f9440611a0b324dcbcf88cb3c265005dc4ecb0f052bdb005908aab4352324b16278f27263e71da545f96cdcdff4fa1017020207235943cfd2b1cef3f37125b3834a330ff487e689804cb15fabf0d9539b5eeda8950c93f32ccb6d500bf61173efe3988e999051e85b8336b3d3885f091801e6c557a7a7c308b7d0ee3746ef9292faae7537f03473988f2a501eae685340c1471e24508c717a559467cb614424adc49d0ac571543887d7540ee057452c19768d9f0d8ed8230c0246786449f3ac0017804a19555f7e8b87d7897f7673a001a21baf206b58e6590bad1c5518743196a16d97af2e14f6d0cfb15d4846d95bcb5ee46c47bc379ba094c7778edb538b55b517510456db6d3cf3eb57b9fb6218ef980c1ddd422bdd2c4da043344d67a1c53dadac7c6ac4da691f0fb4161ac37e0f77c4b0fcf87d7d8387e03dd2c51cc6c2e2559b9e5c06a42769046d58ab59c728b82d8b0d00bd2, 0x3c405799e9a63fffca162620eec9eeb121d73a71557c66442df19eaff90d2847b76b71cb1f9891769bab498677a8c4888e52ae24ef2ed62e3633a57e64b66328a3b94b4f71bb0dc91a501498171b301e2a057091e8e0b0813ca35b9627fa6d0f1f49ef1a550254676c9996069b47553c9e7b30e0b21708300c7, 0x1028387408e5bd115ac4a9fd890253a3ed2e3e60a61c588851364d4d297b352f70c59b07013240d32d67d42e912b562d6fa9be389500d2b0aa7957d063310de695c936879e2463e544a18c374fa82dd5d1a048f1f01298a52ef0ecf8b55ab22d1f2a107140d84ec1a8a63db262c400090b634f369f03ca6452adb215ebef9618f24c4240a9fcd6a170da9e988c959866e7e4f5e9dcb425366b723d911bbb2d6c1539e589588fad0579357bd74c5a3166c5edc9f2a3defb3c790df29795fbe7e0d535e2b7b6530024d5115dd8d821f5e29b923be59a82e85e0c8f5cb124239fb8aa3dc7b4942518430186, 0x15be6bce8f2c66043818ed69816f860320f93937c23f528fd44199fefbd617e14524c25df00171ed56d2ca0ae9a76a259ebd89879bf461c324fdb67fc91c2df178f30de67fe58071807452fb7da461c6d267fd7650848c671b2707ecd661bb563aae6ad212bdfe632b4fb5057284795250cd3b8e68b772c33032ffd494c2088784c025b32eb626fe7d8b241792add63cdff8f43e8570ba007808e5c2783c2a924bbf7493311c848db4dd2e8353214e40ba341e3beff1ecde284a4cc36e90662422b088c444f5cf4fc99dfde6c29f4aeeba4763f2863baa293888bc7d92cb1e79cd34d2e3b3d9ebbd9a71d07a642b5a5e376bdea04b99ba2dec5f1402ff0db1e318e3af727a27fdcb31a8bf6516d4f46a1d0f824c437d812a3e248c5ac071a01c33fac6659e107e5378baddc4eebb9aa4d0d96013400207de607f881d49e29f16094356b172944114349134498825baa16fa6de0b46394c2a9fc712b964912ecebe9a60debf33b8a2fb94969ecb60199a913c1cb24125b572936d2954b571e4b7274e276f2f00b21898668069bb661c75c4c773e352386d22b7d19538860e5a67e727c07ca9d2040661c91dfdc81db16557c8b6d482e942ac37760eef9b1f4d5acf742543aeebff88f2153b69bfe329781f8fd8129cc7cff1ab0ed2c864a7c106ae4ac079eaffb061a8653ec8324ee101d8e9f19a0d026c37fd16329db8f1b224d897810ff79ab1b03728ca4e4ed54ce5ae016317540f6b2066f8a80e8883e4c129268d445126076e91a31bd8f0a7f04e79f8cfe122cef002b193fe01fbb0fc34cf73e5e127010e0eaa55777779c3a4e25448ca71300342d7ffb28672b81b6608482c76061b0d42a5bccac5a8462c61e7613c36f1eb4006a74ae6d60f39798b1a883bff1f3afb286afcfb7e3964575bfb3e1cd7830f271aa3ba15b5b83d5b10bae3f614490cf41bb5069d30891c2c706a4180d3d662d139d280a556ed7dc2cb9c8dda5ebe33c6b7d849f760e515ea8d7c43b4139335ac684294e85e8328e22c039e5128c4f5b1f5bdd77e1e7bf778d0d05fe5f367dce41a7cacc5cfcdde2695da5e8f8426fd494fbf6cacf87f9b8da6e92221cdb5711c04324ab2f1126ffded2aab2bbbea10cafc589f5513a25fcedd26d51c22bf3caedd76b1511cc2618302609c975d4fcc68aefd1be96439f52172b1b4fef19cf0e0b50a76ac700f856b8af9a732be720630ca478624ca571ac4cae71c6726cf3a4f0caca0e3d061fd8c7ddf894c15fa6dfe3ded8b5738711f8cbed56b95bc046ccb25a3719d13381952b4782fba4ad2ad8ca6e2e03be0352c38fecdad55bb56b3116281e890c3441d51ea0b26de9cfc1ac158b073f1ead28f2ca65edf64f4500a7d123503f55e67d970e510d09108a8dc75a39b9e89905d55b9d635d4d4385cce335cc0724c64489b80cc37e83c8739d033c8bf56b40ab892f7b4ffe1217948d8d24a107c71a93ce6080e1f2167f1a9d5f247e00626af8e867e073d030b08f9ecd1845dac5c3909bdb8ad62f996e06ed71982ad59038670efa4e867dee671ebbe5ce3dc3106b07b5815e055290cf482ae9a987bb164c033a88f60448c3bdb326ea9382bdb7690c4a285e6e9a190f14cc5278006cbc843368d00cea9a50379afa82913460908507ac6bc1840a0c07f432fc2e56aefcd607e1cf3d23b7f4afa24ad3b0c4c5c4807e3, 0x10422c87188d1dafb63b7a49a44e4dec092c8b765274c13ab0c8341c874843bd402168adc6374c93f254c004f27d799b9c52289e5c2e8394ac68bbb6da8fb4bc3483cfd82e7ad258d123e685cce3d7a48773dace98bb13c6dabc08aee2d83b97cb5f80afedbf5d658da22fae4683be79a7a54bc6965d0f1f8911b3e916ec7079f3c9b497f85c038fe91da715f18cced3104843f74c583ce835f60fe5c10d8c8e7834f5d640a32a7c59cae586899c107a19adf5df96df2e35229c6cbe65373c2b649d947bbc3e4d2521a5a7423aa0320fa2b9903208f50a7466a3aec06067e056a31d2d8b09da4b657615c107b93f8208dc08095214ecbbe58910ddbb5bb74ce642345ddb5afcc499149e25bff624b0a5ff95599713e742b84f981b604b0a86646a37edc15d258aa67f2e37b6b685ec048c2302e5]

def g14_0 : List Nat := [0x112cb13e8de1af2f554c7061e4c131675be008e5cf965a1aa14ae065febc22073d01de929f3a6d3eaea0bd5d4bbb0ef6104dd532819b33d599f62095e66d26fec3d3a215671e51223fc33f9c3aa891fffca41a765c686419d8ff941224fa628e2ae4fd7d137d24188fd562ef70579942dc842863561b44ac0982605e91c068b3bd4d301948cf929375f520870634102d5, 0x252516fa41bb6a85deda9a6ecc497c92086fe586a17274cb07b90009f5f643272e30eb84a082c6d46d00374a8132e485146a14468dce47e40b654810115, 0x65372d55af2075dea94d57fe2dec2bc7633634eacaa13c884afb1360c4dca9da63162c8e1e190fe33966316a5bbf891b628f95aa4930434781ccd40c579638ad7a482ae676d3b468ee10165, 0x258cc59542d41b7943b1c128bd8b0c64f9c2aaf6bff6e341c7339dc204bbcdddc42fc2e096d560570d0b3f28d0177c5c9f899014c18931d77d15963972128293ccd5cef935d7943dc54ba2d2e8f25b47ddf4a36539d53419f7cceaa5282c8290211, 0xc9a0d1dace99e34e9f600b0074f9e1aee10218810c2e3fb5385992f292cc95566c826ebe00d6c2bedcdeb44affdff9f3d9a8a81c86f7e2a4637cd95ff61b52130e09d1eb560c9614314b2932c7701f05191b6cedb80231, 0x735eb04f7abec57234f012a34b2fbea8fb7bd864e5ca9163d835628f615af7aaaa47cc0f2b6f64a5ac432f072d989d5cc9b01331b007071973386657f15ff1d929e7691d59efc5e15681b8d19da914077bf2fd6675a9b081849590f01ec2f009bcadd669ef612c11efff8c371a6fb5e828d902d3, 0x109a5fd350f737b56238d9a871916a8f306d14d1f081dcd6c13cfbdf326e6177d892268f96b37cbe93698fe242c5e1f12123a18fc05b2c3487378f64463dff92b064ce9eb7b68a8b57db74b2f31f6840003c7dce9c5ee35b8147a1801661df773e5129de1617cb2d13ffa8384403335b9f50420c073bf04d7b421496d385e5b46610244, 0x1054a5807971b2e2bacd39b1d1b977c9d099e236568e3dcfc225cb2d1c6510286a8a275b80ef3e44075c5299d07f2e7bfdde40dee5df05c782a56e6ab2da1c60cc765b821cafd6468695b66f60509656a8e29354025415a34f36d89b24d7fa76af1a369c870c29c5cb017a29ff879f8c18b0808221efa8f4ccaab043bbe88601f87384d16ca81f282f8c91c3d2f1f26a50ccb3eeae2bf010244, 0xb22e41df48fc67d7a8c2eed1c25b746358b26f6cc61bb6be0516904124f276d409b511183217f3a68da51ec682be47adc2707e8d001adf14ce3e094f590101a3, 0x8d59f78ad66b25f99f272ba70a1741108082c630c31dc5472349d8ce64f2d0b80160d46c21cf102dee6080067828443de07569d8b59f41d2f66533498d04c22ebf9bba69af7892b8c921b33434511c1aaef9a6f1e676ea4ca0528ce10085df68059c0ae9aa6bb419b6c736f569995802e2, 0x3bf8a807e3710ff6e9e7939bcb1e988993ebca979617b86cba262cba32df0e946ac0c6d5a1e5c1d4b70590b7e57fa373098b59ef9dd92a17b2e7c003dc4eb3cb8a5afd559c417999dd0cfca9478f0b7065fb1a80236bd90e9010212, 0xb66ac3a78aea040c1741b19960931f96d52663bdf63bffa16cca5a9ea9323abe31c8e9eaef1e9adbee8d7908a45e370dfbb43eacfcf67b6e0758031416f1e86f94caa555a2f993c1f6a210165, 0x2b68ed46c592ff8b3af4a55502abbea9c80edee901776a39f09a78b447cbc7c4910d4514cf97ef8f5267c9179e7fdf28714408bb2aa2c681446eac56cdef7a364c22e6f0810173, 0x371567571799564f0eba80bde7ed2f43b21375a2f4bbe04403c47d4279ef4e039ec27899a1dfab60f7ccf480c060ca8782c080d9375dc10136, 0x4da7c919b49fb5f23d67f09aa5edba43c6fe22d883dbb3cacdaba141e9dd593a963d6dab0ce5c65598eda01ebff5a2f5bb94fa86f0ab09f49998380a89e0e767db028ebab3141fc356fedf44cd7596aa1958297555101d4, 0xa90726b36aa64113771abca37f6e9dd7b41932c5c473cd44a037556ff3a7ddac74b82cb2f83c6decc7875b73c6d4a25a076bbe146b1cc4438d3fa9072306c117e859da9d0ae35aec506063950ae4339da49281c9a90c60a804ffe37f6fc4531bb89019928553a73f68fdbd9593bd318127d81b7f5cf2421ec3652b47b94c013b4a217400362, 0xfa85177579802d8e21497533a136fa0db396f909ba0725f3d9c08a730b63cc3043dc168ee4e0cb3c9c887f9f9a40100f6, 0x7704cf85f3c702e666be4e7f3b521101e07075e2df9537ca3d72ad6d52458bfe5a26a3558e6991881a922da1abfebe15d216fd50e0b5523ea0151, 0x14cca3aa8cdee323bebc02331b3e084b2cffdab08b9b855b60186591fa80fe2f4faf0171d63bb8a7930a4b8fdec9eff28fa32de80222b948ed10162, 0xa79f7e02c6317d69b7ec102b7864aec1901f39e8aa0e41716ce79805fcfb40663885bbb36de1bad3775b3931ded5e271ab84db3b6c6c7fe69b8af28e137336936c65b87a00175, 0x474925915fff001c0001, 0xc4c54915fff001c0001, 0x3dcb818a8e8be6e15b6ff6ee48eda10a5ee04e4f4bf09dae290a38484dd2d469613e09a7f61517ef60e5776cdfb1f1b957dd1c33ebc9e1a0ee6b9b998703e143638b1b62c6317bc80a8cf32a765b90e04b56cbea7f14c7d55bf1a6dc2502ea63a85e436d13f78a77d8705f3f001f4, 0xcb74c3b21525556675391d15d27efbf609a2aa3caf035ec36ab63e0f515dfc31700f01084bf515f36058d49b07bf6940f5112198c636e6a7415c889490e230f38f62364aa1e3d432c5a57f07ff02c90152, 0x3a036f5514fcb0dff1f2da61a119eb047d3d67c741cf07f66af14656c64402541a4f0ecd9566caaa8f219171e00aecbc0af773adeef22ec0f23aeb07d03e8b1cc7fb1a9e6fcc62bc4e66768db14f641e9010d85cab749255fcb7fb0802510a99f1c0c58981c1cad0684e3d39a3164510262, 0x29baf86f3f1c79d4eb4faf5991252e3d224869c620fbdeaed7035b1cd1cda2d7e5f2181455ed0a84a62eec3787499df206858ed0d690ee6793f08bb7a985c3b0b3f43243dc3a2157cd5ca9aca886691f13fce97743bb74661b06a407d7d164a8039c4153442120933c2b9212281b70dc0ce3329171270946b474e9b9bf9b13fdae61adbc556d4c8a969425a434e2a07ee033ee112dbc84f1db6653ee915b1410314, 0x26bf7eb3c18873c6a1771a9811ff2f539778624669742d52663e4f0efb7491e187a709cb27bf7a8d90114793494e934bdc13ec16574359f821f24a7d1e9ff2f2703871507bf77dd18ec948c78fd7c09307d3307752062f64d756e5c2f892104ed8a00214, 0x72fbc6c4dfe023fb09230f7c41a0249e1e857a66aff58ac82cd5c30d15c13d4fadbad4cec0b835f0d5792c102fa126328312bab7872c764c05fc272758acf5577ad67e5f5ee33464a3ecb03fb47fa893db5e508e50f0507710dd1953d58389b157dcdc832d9e59bf65cf03f1a9e820b7a1f96130cd8b8f35f6b06588e4ddea08ffc29b6995ee4ab539f1e178f23252f11bb3bcc86bca371767fd7ebf4964807d031c7cb6a41de0f2e830a93c2fed0adff23b345acae00d30dae580c8ac3b8e6d43c899806b7a62eec8c83f1a8d2ef5efd359f5d4c7e3388ac3d57bfbd91677f0515eacae7943f0d51f346f3d9104e3, 0x1b14f181a8019eba7cda1028033df31f70f284720164891aaff4a5c12b849aa44e673be3901521ebfb5e148db5e636199668481ee6d80a779ca6da20191, 0x5c7501d91b1f7f949655cf6198654848e13b6b8a00325bc323d0811dfc29327cab95035e4d95d7af7a7b0da78a9e3ea6262f02483faa8027e495c10181, 0x201a15faa22e27322ed789ef44ea2182398fde1e0f0a893bf5050340d48aba796a7abee75811bcde7b33e27187d7810123, 0x137c7b6e2248cfd303d847d96201157056d81511f004b8b9097901ad34bdb14c7f17657afa894179215fab31fc754d0a9d7dc10151, 0x80b1fe1dd7de8dee37a224f3fd255a6a916260fed94ceec8a3071975a0d8d347e93e3a39a3cd19d7cb0fc223a2f8ffa050ae6ab6e73986390b5b22c7d4fd4d2c79d915dc1e8116d06805ee39d37101a4, 0x30111536a04613e7935a8ec0f56037a287ab06da27f42849b46b84bae6fdb7ecc2d447e525d012dd301bf1461e2396b7ab1953c7f83fad881bc554aef3448feb6aa77d358cbb25db50d3c289c0f6ece15c5da429c637805bcae0a16e786e429073ab292b7754ed7a84e87a6f8005ea58da8cb7b05ee0061e3b3eb902a3, 0x2236af6759c329a2b5d6cfe535fe3f456c9a913520324bab4a344c02e6befcc560120e8476dc071ecae81a12c239afb7b57bf57cab3a7722b235ac4195735bb4c9f916db99354935f5cd50edd1aa4bda919b432c496cc5385f1e3734cbaa882f0f8725f94041b286e30b5a30ee18e381d652826555c10181637597d101f4, 0x1fe33284db62e1ced8d17c41437bcec6e739046aacde91f39979248083e478d7149a6dfc4c00985db91d0638bd5600109224bc8be0a18f1706bbfa3fc574a186bcec55fc071b5c009b08473ac2a4388cca8e2116ad6410591b7922c3d9cdd536362b27b253d197c24e0600a038b44e2b482c5d04580032e3f073fe2e200f19a7cee6fc68fa70a2e2643883e698720f9052efc9d30f5a22f3ae19941ebd20e5c409ac4396500236b91082ea652d0b786d400433, 0x127276915fff001c0001, 0x694ffb5e1fb2c0868139056a668711d69aed7b2342c9463164cf261c6f5cd42833b011603b4e8e3c97f23072dd6f72966efd87625f556a41d63c2cdf5ee98e34f3163b59fa470feacb269d28695101e1, 0x308812824a8dd5a1f4e59b2dc41d684cdcd581bd0dcbf2432bac8d85bc3948e900c2, 0x138427258a1b194c66d4a73245781541c7126390ae70116175267bfd98d914952376103f373ef30b7304a0574aac1da6ded913d887ea826f50802a861b6ac44d7419120e54b348f1b305befaa96827a0318ed31b7e0d678a0847c5663ac978845ef45d32067b96945130fe502ee542bc4142749de1f63ca6b6950aae47ec30db07f46cc7167d2935be47fd82a8590a050b498b0016c88d9017c826a3547ab72e7fd7d2ea35671dffdb778aa43eb5a58b1e1edce80091880d230af79bc20285, 0x3f8e5daf7ec4d19bed6e86e0f30facedc565979b1516e9dd8af57e710a325a70be32755cd646c3a29b5bec865f709bb929fdff0750b77b859c61cbd2f3f729bb839a79249232ef45fe1a48dbd2e243a3eb2bd46cee51885f161938aad7778d3d3a7f0cd2dd94140b83c1929e1263987ee3e51b6c5b27e8a376cfe12f216b584dcf52fe1d3cb85c000305, 0x13ee71123edef908a19130654f1950fbf6ed0e546a762615fc930225132dea95e30ec0f00b5, 0xfffd14245480764d724914fa1477393abf195348dfbbd9ef76734ffda603235895986ce25c94ac8500c7, 0x3100d1b08bd6a14de0a0e8a5de19b3512164678d9217c9d314b55eba2ac910c6b71cc8bd29100a4, 0x8c2dde2f24e34501f981b5540789c8735bde704049d8c5f315b92660094, 0x4bf727c8247d8efcd093674e2a135759ab694c9eb112850e49b0aac6b434f7860ead0d0690ec4e635ccd215bfb78804a3712c65048b6ec6cdd320da3ab59715025972b75a8d0c11e44a0b4c7535d9a1b59a51ae2474eda883b078186dc650b8e4f567dfbade804ed22acd164fb27eed625c35ccebf47bf5c5a6101f4, 0x3d91c981c5c2d6492a9bbb15bbb92df660d16fe40864fc56e745e58eff55898cbe0a6401939968399f218fbc05dd934246f139df5139c619151598923ce964f85176d7764e18fc59210175, 0x13e7cf7c4c0c2a2e15e96c4927a07df99c64c26b4120b9bf683cae3be4acd50100c3, 0x2782221af4e0419904aa60482edc1be0077e10cd541a2c1f3026c5dceaff51c99664da6a5376ba346062eace60a679466bf1761d5c9410106, 0x1c2c6c2b98d07f2154b86acad1836b7022a4366e17cb1e7ca17b71274bb07f814cfa2936f92385ebe87c053c8d7efb4492aa904be2c667817a510e83420106, 0x55a2fefcb2aca3b7bb9fa3272f4021b59b5ff48d5552f201e672cbdeb548a573c15fb2d40c3da815ee5e4ef35db860fedeb60fe2f45d0e77e35c34f0109452f951e963bfd795b349d87736ad5f46646223ec53aa091275437963f05ad2ca24dc8ce4a8952e6d3e5b49da127b621e0408c4b321f102d1, 0x9e9ef6e240c6c7d7389d6563de1ee0bed9dd7bf6152155e22362ca7917776b65d6af989db3d3c5dfed9138b6e4fd5aaf547bd5e00d083ecbca904b2ceb0408238b912a68ab5f59c3f8173020185, 0x1c7d22725a325f6a678cc8c646decd523cf00f96f4b51612095082d9c0c04b4102c2f69ff4b8318570924300d6, 0xca81c2687cfa7aab3cbaaab91bd03b9204ec9fa3910148e2426c71fedf2818e0151acfbafd81799ac1abac815e2cfc9e76def61d63e21ab42b9f3c2054fba94e28e1b3898d3258fc28a2dbaa4190d6de3a254c7db7c0ea8d70c5df7bfafc8ba8b83eb4101e5, 0x656727ac61965450d24275b930c85983194f41c211ce96182c8b1f5af3839e98df600b3, 0x2ae0b83204b8436def8e60b68248e7b89e5c44c73ce1f91202b0dfe0dd02af956ca73ae32fd2800e3]

def g15_0 : List Nat := [0x1b4a6b9ca14c0681116f4ea8aea4d4bf66362b1d64baea33f855a844a6260a4373a0da52b6601b1691e715019253dc8099a42a61f0d4b8248215cacb39b14aa2d7a67610145, 0xf83aae725ac747c612ec8e8e96275a99af6d51fc42376b4198ddf602057ad2e52562ff9296d0896979757c83650d60ae6ab1be44fa350faf820ac7cefdc3085618941c0d51be2f22bd4abed92f90bc9e41d33d8436f17d92b928dbc31d21f16f2d7e4ba8fa91afd06d7e25c33683bf62f28a440f64fa57a068bf57e7b2cd8066e3eae584abc1b3e7cb2682c8a93ff6f88adac405770d57f1ced3f8e43c138aa6172e1b21a1ea750fb0814ab7052b1225d7fa4210413, 0x6ab9f2b45e132f64bb567b72822d4b4de32b9904716d11274e0f1e2100b1]

def g16_0 : List Nat := [0x99e5e1b01fd308d6b3788d682bcbe8c43151c644fa0cf50aaa308cf910f8b5dc8383c3ac306551956998280b3e1726e76238d194d582ea4f935b051b3eaa7d35f5075ca901c7b98c78782f16a7eb0a735fb631a80bf7023d4c5bce8f77d6d35c3adf0168957fbbdf86e94600bf7977860f94eff27bdf928e2b7405db29398e478f850974f010382]

theorem s1_0 (a c : ℕ) (h : exts TR0 Tb_0 1 L2_0 L1_0 c1_0 a c = true) : Rng (Done TR0 Tb_0 1 L2_0) L1_0 a (a + c) := exts_done h
theorem s2_0 (a c : ℕ) (h : exts TR0 Tb_0 2 L3_0 L2_0 c2_0 a c = true) : Rng (Done TR0 Tb_0 2 L3_0) L2_0 a (a + c) := exts_done h
theorem s3_0 (a c : ℕ) (h : exts TR0 Tb_0 3 L4_0 L3_0 c3_0 a c = true) : Rng (Done TR0 Tb_0 3 L4_0) L3_0 a (a + c) := exts_done h
theorem s4_0 (a c : ℕ) (h : exts TR0 Tb_0 4 L5_0 L4_0 c4_0 a c = true) : Rng (Done TR0 Tb_0 4 L5_0) L4_0 a (a + c) := exts_done h
theorem s5_0 (a c : ℕ) (h : exts TR0 Tb_0 5 L6_0 L5_0 c5_0 a c = true) : Rng (Done TR0 Tb_0 5 L6_0) L5_0 a (a + c) := exts_done h
theorem s6_0 (a c : ℕ) (h : exts TR0 Tb_0 6 L7_0 L6_0 c6_0 a c = true) : Rng (Done TR0 Tb_0 6 L7_0) L6_0 a (a + c) := exts_done h
theorem s7_0 (a c : ℕ) (h : exts TR0 Tb_0 7 L8_0 L7_0 c7_0 a c = true) : Rng (Done TR0 Tb_0 7 L8_0) L7_0 a (a + c) := exts_done h
theorem s8_0 (a c : ℕ) (h : exts TR0 Tb_0 8 L9_0 L8_0 c8_0 a c = true) : Rng (Done TR0 Tb_0 8 L9_0) L8_0 a (a + c) := exts_done h
theorem s9_0 (a c : ℕ) (h : exts TR0 Tb_0 9 L10_0 L9_0 c9_0 a c = true) : Rng (Done TR0 Tb_0 9 L10_0) L9_0 a (a + c) := exts_done h
theorem s10_0 (a c : ℕ) (h : exts TR0 Tb_0 10 L11_0 L10_0 c10_0 a c = true) : Rng (Done TR0 Tb_0 10 L11_0) L10_0 a (a + c) := exts_done h
theorem s11_0 (a c : ℕ) (h : exts TR0 Tb_0 11 L12_0 L11_0 c11_0 a c = true) : Rng (Done TR0 Tb_0 11 L12_0) L11_0 a (a + c) := exts_done h
theorem s12_0 (a c : ℕ) (h : exts TR0 Tb_0 12 L13_0 L12_0 c12_0 a c = true) : Rng (Done TR0 Tb_0 12 L13_0) L12_0 a (a + c) := exts_done h
theorem s13_0 (a c : ℕ) (h : exts TR0 Tb_0 13 L14_0 L13_0 c13_0 a c = true) : Rng (Done TR0 Tb_0 13 L14_0) L13_0 a (a + c) := exts_done h
theorem s14_0 (a c : ℕ) (h : exts TR0 Tb_0 14 L15_0 L14_0 c14_0 a c = true) : Rng (Done TR0 Tb_0 14 L15_0) L14_0 a (a + c) := exts_done h
theorem s15_0 (a c : ℕ) (h : exts TR0 Tb_0 15 L16_0 L15_0 c15_0 a c = true) : Rng (Done TR0 Tb_0 15 L16_0) L15_0 a (a + c) := exts_done h
theorem s16_0 (a c : ℕ) (h : exts TR0 Tb_0 16 L17_0 L16_0 c16_0 a c = true) : Rng (Done TR0 Tb_0 16 L17_0) L16_0 a (a + c) := exts_done h
theorem t13_0 (a c : ℕ) (h : segR TR0 Tb_0 13 5 L13_0 g13_0 a c = true) : Rng (NoCfg TR0 13 5) L13_0 a (a + c) := segR_sound symTR_TR0 (by norm_num) (by norm_num) h
theorem t14_0 (a c : ℕ) (h : segR TR0 Tb_0 14 4 L14_0 g14_0 a c = true) : Rng (NoCfg TR0 14 4) L14_0 a (a + c) := segR_sound symTR_TR0 (by norm_num) (by norm_num) h
theorem t15_0 (a c : ℕ) (h : segR TR0 Tb_0 15 3 L15_0 g15_0 a c = true) : Rng (NoCfg TR0 15 3) L15_0 a (a + c) := segR_sound symTR_TR0 (by norm_num) (by norm_num) h
theorem t16_0 (a c : ℕ) (h : segR TR0 Tb_0 16 2 L16_0 g16_0 a c = true) : Rng (NoCfg TR0 16 2) L16_0 a (a + c) := segR_sound symTR_TR0 (by norm_num) (by norm_num) h
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked_h2 :
    Cov TR0 13 L13_0 ∧
    (Cov TR0 13 L13_0 → Cov TR0 14 L14_0) ∧
    (Cov TR0 14 L14_0 → Cov TR0 15 L15_0) ∧
    (Cov TR0 15 L15_0 → Cov TR0 16 L16_0) ∧
    (Cov TR0 16 L16_0 → Cov TR0 17 L17_0) ∧
    (∀ M ∈ L13_0, NoCfg TR0 13 5 M) ∧
    (∀ M ∈ L14_0, NoCfg TR0 14 4 M) ∧
    (∀ M ∈ L15_0, NoCfg TR0 15 3 M) ∧
    (∀ M ∈ L16_0, NoCfg TR0 16 2 M) :=
  ⟨(cov_step symTR_TR0 (by norm_num) (by decide +kernel : L12_0.length = 85) ((s12_0 0 20 (by decide +kernel)).trans
    ((s12_0 20 20 (by decide +kernel)).trans
    ((s12_0 40 20 (by decide +kernel)).trans
    ((s12_0 60 20 (by decide +kernel)).trans
    (s12_0 80 5 (by decide +kernel))))))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L11_0.length = 46) ((s11_0 0 20 (by decide +kernel)).trans
    ((s11_0 20 20 (by decide +kernel)).trans
    (s11_0 40 6 (by decide +kernel))))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L10_0.length = 25) (s10_0 0 25 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L9_0.length = 14) (s9_0 0 14 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L8_0.length = 9) (s8_0 0 9 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L7_0.length = 6) (s7_0 0 6 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L6_0.length = 4) (s6_0 0 4 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L5_0.length = 3) (s5_0 0 3 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L4_0.length = 2) (s4_0 0 2 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L3_0.length = 1) (s3_0 0 1 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L2_0.length = 1) (s2_0 0 1 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L1_0.length = 1) (s1_0 0 1 (by decide +kernel))
    (cov_one))))))))))))),
  fun h => cov_step symTR_TR0 (by norm_num) (by decide +kernel : L13_0.length = 110) ((s13_0 0 20 (by decide +kernel)).trans
    ((s13_0 20 20 (by decide +kernel)).trans
    ((s13_0 40 20 (by decide +kernel)).trans
    ((s13_0 60 20 (by decide +kernel)).trans
    ((s13_0 80 20 (by decide +kernel)).trans
    (s13_0 100 10 (by decide +kernel))))))) h,
  fun h => cov_step symTR_TR0 (by norm_num) (by decide +kernel : L14_0.length = 56) ((s14_0 0 30 (by decide +kernel)).trans
    (s14_0 30 26 (by decide +kernel))) h,
  fun h => cov_step symTR_TR0 (by norm_num) (by decide +kernel : L15_0.length = 3) (s15_0 0 3 (by decide +kernel)) h,
  fun h => cov_step symTR_TR0 (by norm_num) (by decide +kernel : L16_0.length = 1) (s16_0 0 1 (by decide +kernel)) h,
  Rng.mem ((t13_0 0 10 (by decide +kernel)).trans
    ((t13_0 10 10 (by decide +kernel)).trans
    ((t13_0 20 10 (by decide +kernel)).trans
    ((t13_0 30 10 (by decide +kernel)).trans
    ((t13_0 40 10 (by decide +kernel)).trans
    ((t13_0 50 9 (by decide +kernel)).trans
    ((t13_0 59 1 (by decide +kernel)).trans
    ((t13_0 60 10 (by decide +kernel)).trans
    ((t13_0 70 10 (by decide +kernel)).trans
    ((t13_0 80 10 (by decide +kernel)).trans
    ((t13_0 90 10 (by decide +kernel)).trans
    ((t13_0 100 8 (by decide +kernel)).trans
    (t13_0 108 2 (by decide +kernel)))))))))))))) (by decide +kernel),
  Rng.mem ((t14_0 0 10 (by decide +kernel)).trans
    ((t14_0 10 10 (by decide +kernel)).trans
    ((t14_0 20 10 (by decide +kernel)).trans
    ((t14_0 30 10 (by decide +kernel)).trans
    ((t14_0 40 10 (by decide +kernel)).trans
    (t14_0 50 6 (by decide +kernel))))))) (by decide +kernel),
  Rng.mem (t15_0 0 3 (by decide +kernel)) (by decide +kernel),
  Rng.mem (t16_0 0 1 (by decide +kernel)) (by decide +kernel)⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1182.erdos_1182.variants.small_values.R2.H2.R2.H2.R1.H3.R1.H1.lean
namespace Case1
def Ms_b : List ℕ := [0x418a244180b014c0b0541b42a8148201502a, 0x152814380b054c0b0345b422818a2015c2a, 0x488a305452b09422b054554a81522a09522a, 0x2a82b0d452b0d422b0d4554a81522a09522a, 0x6128a89452b05422b054594841522a88522a, 0x2322a8d452b05422b0d4594841522a88522a, 0x530ac0530ac051552aa45a8a0550aa0550aa, 0x700e01302c0515d0ae05a8a0550aa0550aa, 0x20320cd302c011512a24528a4514a28548a8, 0x503a0c530ac011512a24528a4514a28548a8, 0x4248d00e00e070570ab1142a05588a0550aa, 0x2c0980e00e070530ab11422c418820550aa, 0x1a01c01c0e0ae1562a8550aa1550aa1550aa, 0xb02305c022aa0522ad45c0a1550aa1550aa, 0x10c1301c0e0221522a44548a8518a21550aa, 0x4a0a0a5c022aa1522a9550aa5550aa5550aa, 0x5a0a155c0a0aa1522a8554aa1554aa1554aa, 0x380380c2ac2ac550aa3550aa3550aa3550aa, 0x460b8045542a455a8a9152aa1552aa1552aa, 0x260380c1542a45588a9152aa1552aa1552aa, 0x7008aa8558aa5552aa5552aa5552aa5552aa]

def gs_b : List ℕ := [0x3dc81717d371151589b45d91f6f883888fd47b6876ad5d52fa8900b470a5100819cc8d3cd8e7840a30f6e1aeaab043b10990ba546c6cfdfdd7900b9f3c4188284fa6cb66aa04d6979de56fba6ee0ae00be281b95eb38b37fb0980daf9b8c0105c567676ae198ba685688232334444c17e2bc692841e7b98c0d5935f435b4682cab5c48fe5937251b29839565518291e4f59791e804768bab5101d4, 0xe3621f332afc8e86c73e0cb3a51200a944a1fcdd4f8fc4950587027697b1a1d62e06640ac4954137553b3f41d858d92ef87870e56bc24e5b6a1524abad4ba56e2fb283d4ac41d775ddfdf6319c11a5db9db61deda74f3e6d8fdb33b9408d81f08f9438c10116, 0x12ee7fe5adee8d086e42c76bc4b76218218435ad8ed19d05296e2f7fb74b35f6b6d904e4d352470f9b755bc686f4a353dccd02afbb6aeb3ec7f7540d1c6b21b1c9a0f5a28f69e253ef9f55831ab143156d9c497d6db0b39e273fca9ca50463ccca05d491eb7d40fd885c6cadcaea76dfe1abe6ee428825d63ced9d6fd4f6cdab61d121dd9f5c3bdde66ba04b8d38ba3b72d5ff57af9341d5eadcefdb93fa0ad250d4dc64df0b50a48b81f236f43dc8d98cd174c856463e07d291a95b588ae6f4e0bcb81c38360158d2d14208f879f004117f777eb565e1e9e2686f3815e2be33c59a64eb7df312f8c633d7c73eeb45b994ba972c037b0c8805b07fcbc1fbf12228def3be92feca64c1fee9c8935033705af6a604b68437f030e2f5aec004a7bac46798e9b14d34be3a626d3e49ac246fde5d11bd4f88a4fab50e34fb1b9a81ad5c521cf098a375b3e74699fd68cedf869142da02ad08e8f821b4943a31b28c52d2256e7766775709edc607a7029163ffa258868c5ea1238951bbc52ff4c80a63db6b0b4494a8076d1236041b245491e71b4d54c788ac2cceb1ed2293d2fed3441dda4f6a1ffa5e9571421d486bd7fb54b4f3624c235240e02ccd37c287ed2435110663, 0x18c8e87683974df46f0bbd28954ad1c34938a34e539fd4d5f2cff50844549d8e153f726fcc2f20b463bf241ea6826e2cb60781bc15b1206651e4e4b818d1109e72d38c985d5290b0f4f241ef4525bb0fbd013988c412b5d46a4df61a80732df1dd9c85cb72a4693eaa8b3492b7481ff2987f76457e1cbcdf88b309765cde9804d6ef520c8c7f9a208557e012840eb65e64e52f99a99c643be701fb2d0b1c7eff8f5f56ce6254d29cb07334513c0f6a7f8bbc2f8b2e11b932c905961e81ae01c7ebe42759861157f546bf04857a75ffefdaf6718018ef5c8eeed1c55d3ff107ef320258ad8f9b42fa63db11e67c5e62ce082c7fd8770ccb057d43d5e14bdaf49bea2d5b01a813b42cf105d4bc406e5e69f7f18b76b96b1ffc8e37341909d45eb8730ab1c43fd6a641472d2f9c8006a6d2437307f14cf20c46c5e6baae4b897a2f2a6d731ebd465db7afb7b915049940193c43ded52cbba4b8481f2169da4932c780c67883928182356a5d41625445eea8d18b2105f71bd7feb8e6025729b41118e0e10424, 0x24327e973881e6b963e3fcd904ffc789b7763d3b99a18c831eed4ee2c7837d28fca2ef9c091f8f15cf8edf7084a11b734902507208965d2687f2a81d82a6660c13591ff82760b3bfc36201465a103ef5722b7f3606f5c2bd090a5e24c95d587797d1fe1b0b8d8a4dcc3ec8652ea00966c107b9f88c11b24dc9535e48d52047e78b776852964b9a1cd468bfb2e3edc9b2abda9e0d7699bf3aec08c1a551781a1cd588d64d25ffcf98160c0072d1c8a02181ab717dedafd49e231f1f58cad22a7d3d7dd9f7dcc178032c4333f616cfc138baf7aec819e557059547aa23069a6a9852c0a82fdb8e6de42eba60d29d1c663ae80be1c5df57391b519b6ef320346a5fdcfe7658fac3289e8aae5eef4beb7499fd2c3b17092cf1324d99762cfd8252f1e56d72da28ddd1c7113ee07cc0592ef3f36577677e9a01dbab46e3827b856328ec3ea5ab10b504d008331d9e34f001268b85386c88d8244e0a702c5dd9826e7b352be8fd40c98952aac9d424e511a0dc4ffa7bec67ab5b799da08cdb99ec01fb34f4a68a03754f307291f2d5b83c7367d88069550bccbd453228fe1330e1d57fb9e080f3501e855df5f0970f862584dbd7ea4b06ee8278476d8dc18211f6951bf69ada6f788b58a869883735f234b342d03c5bb7ce0ad5e76287a11c139a378a53c0ed4179797d0b8d20662c75fb43a16207bf4effda53c6969c4cf41f6c5bca1deab795c7d5d085c30f19e43e7ce922e623de67eaeac02ec392e02b3240a09643fb8f00289bc022cdb70114c0c32fead2fe5b6c14c0bc545153831c0c3f482d614414bddf97aea7b075ab529832c02ddb584926196426b9bbddd57250afc8e66556e979425b6c49bf16b28cf7ca396d410cca45d4ff409a07926e5b3272108cef3b8f1f89d5809092a159c471c9c0d582f1fcb68e088626bd7e090817960fcc0bc5bab7b777ec16de5e9a0565b20a00573007dbc9b8ab5e42a7d5485e0030d6e3add4b02107a64ff232321e19724b77a0a0978431778402d23b5476da29a00cde9c0503704b9a767ff33371978423831897846d10c6b338fbea440ded3414100ea1f264676f42373e8a19e8272f1809a7a78b5102080a7b1714d85cfd8d2ed43366c9a3664ee1c584ddfab4a87aa50f038c91f777606e1c02159bec587fc6bcedb5b35f3daff27d42ad0dccafe2475d89b352449235b141439665063b216649a5128e82411b228c9f26d30d6ee9fb6fa9dad34001ec84869ef97b24dfa44545d3dbb1596c1d163c43f1aeec161e1925ff06ec0170a831c3aa32c677110e477c375dfac26d82d6e489e400180af6d55fde6be7f1598ea1345aac4b0dd99a107c5a551dc3e4e51f555d46971387809b28d38e18e4e1e4dbc57e0acbc2e70a67dc2517e50781f6e26a4452889499f822dab2df305e09d3fa743033d8e3c193ef8026e1d8596d2b8ff4ad2a598e5a32d04bcdc06a65b59f667fc5c6208e0ab64be21bac2effa4c6781723e5fd164a8599f548b5d18996d2c8823e3f2e54e688223826ea46be5b7ce5c636114d5fcebe6ef24ee2411a0fd34fa09c05047c9288ece1e6bef951cc62f74036c8799f1d978cdc0963796f05e717f3320d3f7e28b49ca8aeb45081c4e4ad61730c91cfbd03ac50a4ce3791715d795a3ba42ab8ddfcaf2f213c4dae65cdd35aaba59f973d354e37f38c61280f6b86ab494ae3b83b7bed5a71dfd6afaea1422fc723ec1177ec32a65c23f41d78b4ee8dff21a72de6d1f10358fd781201ef94164ffe77b6ec100ba059bfaf2ba0a92dda6d9e505c6078940b043a68ab6571779b422b4e56e448a5f6a2fb6f28ee7522a3c7717ecf3670d8fbbd735254a84832e25e5297c426ee946080a26cd312428826b203a2611b085dcadb7e6a3dad3939c6255fc3702cf6f346225a085fa3746d592384bf152067102a88928376acaac2824c1f3cb1c22d99b408e4e6c234e9315aa46a522c6144b931a8aedac2a99d84fa2fdd7ae51b6b5273c227c6f1335e3c0e26bb1ce936c6428f33ab54974003b5661b1e98c8c1a20bd04a5057088d070d69732efe3397a06b7c853705bd9956fe9a204a06aafc2392859119a95a6d1cb40000314a8b7eef894875a0ae6aad9c83555a664f1c8ad031fa4f78cedc7a254e9041cf8fe1f2d6e5bbafe6dd3fdf59d06ca9338d352602a279262d0b0c66e3df3354a3401fc13872de687dfd2eab9251a31f59974c1133cbdffb21ddd07f4b46c6a693a9f533dc01746f89c1f924bcec110284371fa882f34f05a1fe4532c628160243903761ea79c124fba83c66c7cd590f64d02c0d08ff78e7ef782dcfea56f4dd2437ee1b71ab2f91ae093c29812f6cd009aced70092b3f17101eb44b6027d865569353aa028fb917dddaf05b5550b40dde5f3b7de976b6ba5de4ac8f9ee050dfba5ed983d611955f2087c6f9aef94ec092f68e77f5acc94a6e5b5a531f20c52809be9f2f48960a152bba3b4cae03d018bdb9ed6d8f64f93f2d86a3bc4731271f909a6ce5a73c63b88e56ac96350e520d8783105e52872082a8e5c4d8df604ac541204f02bd716385c3036f14680d3d04a0e6a175bac177aaf674b1f317743066297d1fdea4f7c7b54449263f3367e5b96457f44bc181c691a009a2146bad168d1d5986216a54cc0448521de3312e250e95056e2c57688b6874efa6ec1016c7b05b8a40f7637f4ceaa6e54ef6efbe9a049d31d7f86a4e577a1f5f8c911b96b4ff9c5d656767ce50ac703357fdd4f8c49a247010f2dc5bd5862157087edc73108fecf664a0f6e86ca79c080b3aa927b0937d8878ea7e261f2b051ef2e9af500a841a4468485864c6d0e034f749fbb595669e452eb27d21507b6dc69eeb698052b547fcd9d661a1b433af8e7ee50747325f716aa00feff4e37ddca6198018119cc4cb3e8b7cc7418a4a77daf7e63c7bbeeecf57fe7efa8f21a197d607227d9f96c9ba7e9964d6caa23cf2189ca89a31ca9c13b96e021aca0fd2e25d42e126c972b045300a1bd97f91a5bc1a1b62577aa562596c49c6ea152bcbf60d9edd814ccc33c199ea73994985302bc3aee3b1a176738d555cb7e42b173e205727a3a83c572fb6f3eae72ca8b9ac74599264d873aa8c1fef7258f1101, 0x17a7bb0eaed7a8686e3206576bd9cc7abc5e973c82f8461936c091089741fe12b5420635e156a02f568327d255b1c8967817a96c9fab1139037b91c1f75fff9487ced680c37d72fbe70de3511f9fbd41d04b900bdbe43eef851d2790b3521f79a9f135a7e28a85fd1a79faa6cd21c8202d6d191c63b27e7571eb6f51dc65ea456fe5b7fda0a7a3e1734cd48d24e75b657b57e9f295f0fb3240034a71afd13c80d48c2a0357498970a8742540b4dc42cdd33a5061ac23e6f27ad2a1719c01b9251e501dd15606ae60d2deb0edb85f3989d98b9094d4b8559b3adf4b2c1f40db9bd6ba55e07d13b21a98bbc391543fc064c5d752850bbbb95ebdcd5386238dfcb07044a7b3cdc6923198e6eaabfdb214b3bb794eb40b22e5106321a186ab0aab611bb43353e9c5904cbc12462c6b42d844fe4282b7f46a37c1e2da03fec2080fdd95420e917b342b445cf229b12070b46b3934fa9b8d0500cbc07356854005fdc260be02c9535925f5bb4030bcdb353abdc99702b4b53b21cab0b2d700287019739f32fded5fa9800e24b09e71d85943097df7de7894c1413f7123a3adca390fb30c23d8642db3307ddb3a4f37212b67b90683ecb6c161287f8b30a91344150cf23c3827ed8c1b96a147d0b39f99c218d3731d5cb07da579f711f84c012aaf155f096cc2a7a397f9ff2314591cab3ee147ea2178db6747d804e18db737dcf8a36251f5bbc04eeffcdff69bc535a5f6a6c20da588ef90a29eafc2e32d7c84fc195a7a8f84f527e7395799b0b3cd0f2997885e8b0a58bfdb04bab20033bfa58c79d2baf75bf01d189cb2cc01fa995ae0844cd2f0b1c9c6142b696244fb302f95facfa176aeeac27d4573e2a1545a3a58eb071223a95cb3f6775f64c959e68abdd784d1826dc465f507b6e736ae4c65635ee7e6fc34a9fec24cc006fa719bc3656c3d8ff7ffe9405681bf9196447eb1b5c0c8b6b9974fbc48d77d199d7b41f666e3263c86d04aefe72829373c0ebe443708c392217ef7e18bce70b0747c4fd4c20c01a67453b90687817ec9f0c7bfef7bcc2aee9c0ebb9db111bfd0501db10d05cf0165549276f1049554872a2441a6050262ccd1c0b4d5d85c651809e7bc691febc8c204c2ecb79230d8a44c2fe94a46640ea109f3225b7a39d696772fbf766abdbbe0ed29e085596d06a7d064eeeb4d525cfb0c0de5c715ed100937f58b2920d56f5141aa173d45dcf69b16c012d92dfc475d72b578433e672dbc3f923b34dbf187b5c55f4ea712efe940ed9d4c02568daecc3f94e72d2a8cf70be3bad9f067aca50c44b6ee642ef0da66c8bae3b435b070e261338a55b2b044fcd371db4aaee8d28befc6a6f8cb58691db251a778eafc725d80daa9b0b79491002289ac5d166dc67f5dba5fa0346b514bcdb69b7331b17cf7fa8e7f18cdc8acdf5c00c3d12a6647580c5001246853ee009a9b0e181d32a53e373e4075c360152cef1d0c27f22f08f2fd70cdb494c101b90d14d25dcfe37e830bb4ae7aea37232aea7426e3645ff3253daf6fb275a84cbd8bb713e0d3228b1c6afc1e3f39358cb0b8807af822c291156c3abe4223f488c3a8bff76d18eecdf2ad2abd0c74e749d49b994e29403fd1b90190432e14b8c6c7311f70f904482a43c92b9f3ccefcdf00f89d80fc08fc6502b14d27bf52e48c13f40d56fd21fb6467a37c7b397e3ea60988a5da404ba070ca861077615ce431c54c4f837aa7c7f947b14a5238b9408fc70735534191c3afb6dd80550d249792d3a21177e66b64b16231dd55bf74c2e8911b7899250a329804ddbb4e4e91ff166c4e5335c2abb3825099de550c47350300c8ec2943eb4aa28e000583375c12479138fc1c2666a7a064a387ec458d21b590caf1689b2dcea0b4415442177bdf3f6cf72c4c9a276aa5e11008bc042606c567f633cc1cf983378e5c92ef222082d4f1170cf177089d0f53d6013f37a5a44ff39136677434a551da3d17056c929d706b693ee101dedc57ae5aa8a632724d4740750de6ab0d9a955a32a6460ba2176b0ffaa7d46bd8ce34ea5cd1d731d6010c6111969166c3ea2882a982d21137e0a94b7616807d98d5af7543a560f31c5e1ed750232fccd6dea3d5c6643919d5c4cd0ba3ce0fda62c563f3718a90da4da4aeb122ad3ce56e987f958703dfdf56e33a0d647a503940322fd71bfad939eaeade31f1f8040a03b51da9611b60ad3734481f3caba657d6ee14835cdec8ab8e6ddceb02a9b3dc3f002913b5010aae91fc68697841b77219278b2c9ef9ae53f8e29d4caa4e631e085d1efd9631d90e1224475e6435bb7d8f3d08fc353fbeeeb64343fd3fb92846b05a4e8580870f32, 0x63f0a49add0c3e5b8e75dc0aa4f865337186b64d10bdb543ed3bd7dd2deb6c8e31afb8ab96a98b4d3b2fae9efc2da8609ff6f29d26a8ed0b4499b125175579e26a8dd7b6f743d1b2d1d9307c518c61d5c9ca5763f6972d274ddbea976e234c276e354b4b39fd2ec58ceda9fa7673ff8b13356ae7f5c22a98c607170ae251060c9d02b9955470f5e78683498b205e63f1815411d4a3168bf8d170b1cb421ff98cd0ed734fe4420e2785877e6143bc6b3da00d4b80e9b9f49900b697e842a57dc733ccb3dc6a99b7d6fa4ea175bb7d6a5f08f818929c3d8b45ba017060f6164441ef0c10a74d36b359eeb133c243aaa38b3469f36663ab21e38844f15e61677eb93c62b5981520cfe7d40e90b68eab0e0ffc0ab6fc9a1b43ecfc0f94f48a8a93481afaf331fbbe844c100e24e539e04fffef9cba52f466d7e43a24207d0221abf8fef112c278ea3191ed85aa9e6016be34e9d31852079c34623e0499d999013989039ea77d67f3e9da2ffd0bb88ff3d343c6b291884ab174a96b251972d8e5fb1640587388bc107727cc2741f5fd8e17627bb8485cb4fc240ee9dab5925f73abbc0917826d94278a318ebf3284bc9e2567f1d992568236430655a05c16dc619277f03b81e7c5fc5173f23d69529f2724eacdd2020c445fc546f8c576fcb9da28e6ca186a5170ce23601b1719edeb92605d55b2235f40326ef0ff6cf3b84059c6fc7dc09338404a1212950e232b20f8603b59ce0f626e73e5bb5c0f9a47d788b3c33695ac8450477935516ff7533c188be993b1039d8dd3c548d1090d64fa1470cadfe6545c0adebe7c0d4ccc05ce4d6160eef517dd22de9c27374b67c703fde7e067d553678ad47e5fa24e914e1b8e99db745756bd6f5ccb4fd65d88c4da2cf3410d9dbd398e0995ea8ec5cc1fafaeed9503d9eb832fbab10c14a8347bb5b6f3ccb65113f3a1df2efe6aef1ff6b8796e4c85b8ac64c090d6f1814cf2fb5b5da33670e90866af57d539ba494f491595d0ed8a353854653e8e4793c484cbbba207da94e961243b1e42c5371a6b097baea726ca8d4cfaf82ed40750d5a51713c61ea6048216c81eef3a95d37f4ef53b4b351c0c7a0f91c3cf0827e841a71b48dcd6d53ddec7f6d3029367c097e72a79ca7397433c50caffb46a021b0fcc2125209568d9b049c1c090ce51a22b51bfb5c6729576a3907f1e64b77a5086818b637e8f591b6bd105345ab7a67578dd3497ef2316af93c4cdd08b6788f1289fe30b999f7c477497dee19ae37c41776a836a6bc9a4c5c22a0c221c11f0d3d7c35a36a16c5e8bb94ccb7951753613ffda4a06c9c080ec16161688023223a9c26a135d3410716fed688f745604275649ccdd8e6603ed5817fae06919fabf135c22fc088ea921ca6f07d229e26ee29c7b5e6a752f47c32d5a1692d452cf30828c08d112c0349668a29f16190f37e3da85f55324ce8aaf897f71a0eb1bfe8e465a4a7db8022aacd2cc27bfa90e8e04c1da381d7b00e7947a5012de9585860a59907772ac798c9ef4d43b6b450c6643498a59d1c8f549afe4bf180e3d96d301ce534c7e096248032407cd3503b8def5d1b5d19979146b5f7844b0d4ef199dd3b7b2fc80a78c533e7049c39fcce331a4ee8332e23b981cdfa51d513206b12e438f2c59da1cef05a0ba9c5ed660453bbaa97738480663deb1bcfb4fef9dc2802852dbf95b3eaab163632c9c5c4f9fd8d65aa7ce63382a9be88024e27cf27ef54f0b8c5807e1ab427a6635c2487f40a35d9e0cd7d87e7481a7e9e023c4f36b6513324d5ee059912290829299cc5668cbd1b4b9ab6ae965a85e02b36569e95685622e7493e12adecb1c92139e9ff967af9f4db88a6b3948584fefdabb5676f0edf39dfa077360d660e9e284bef6ff907a2f4021a2441be1fd1abf889ccb24cfcf97cfae3c2b2baad88a7a1e46dc8d5ca87efb4fac35f94ba50016e8299013b4ffec126e603b87669a1a7bd39bfc58f19c50c502e8cac539809550005a18b14f50418766694c64323105b5db78af1d62990cfd827ead085853ea22ab96c855959330821c9c24623a6cf5f2099928446858a012c619f33d3836b5ba26b05d564c2cd24323c35272afb99258a7861f3f7940f762a5497db1c7f2690a15ed141ad2ac092a7bdf510be27a44a3ae99bd852b88114700b24f70acdadf92fa2716cddb4c474ecb319b29bb145a3291f6a96132bc51736430dbe145ccc5dd7cf33db1cabc67c67e7563ab372c99700c4696754e9a4b68ed9177388ada55cab7f37bb8886a14053af081a2f4b90fdf701eb99f2c322c6caf381a3ef3b25d51a3f9a954518b3cff7c3b81e956dffde4730e65ed5c0201bb15577c3440612b9422eeefa519cf65bc178ed2d23ae47ae4d78486050fb1bd666a03e85a1e1f48b7d6e68b0aa7d70067f887a40f017e1204ebfa8aad6663e7999908b8a82a42d2f86b507e2aa18dbc854e43ec5be1560bd52af262d3b873fcd565b638f1bf34d77d09f575a94019c96cb535dfbe9d07a55869218a9435de362f65a092459e282355515c7bc2b18e1fcf8bd90b5a06ed452b7d8836478bd095704ce8c9e7f8095ec3312f0e81, 0x702c8e25df3cd1c1665a8279047d461ee530c993b9c86a1511c8bb8ec2512cf822a9393d76d7ba10389595eb5791c6495d4e80b0603a1ad91e8b05f60f4092099f0764859b8d47806017c101c6, 0x50a3aeeade09281da10e665c6aa5413a0aa39caa73b72786e895eee96091c9c093451fcf77040b4b6c60585483e79e308d0cd9bb410df09f8b1728fe6b217cb5f6c4527b176ef1a71ad8529c17108308b2500fe18f2a1f0cc17a3f824bc886d947b597a02f29dc3f7053128c546f742028e19f7ef55f90ba4b25302f309a0464348cee794eaf2a18ec91a5fe0280de691f47371a6970eb3350de6ee271f5c76b84ff3fef82dadea443a24605235565937519ea232a708e692892e547db14ccc4dae82c8a73385035e5b8e9fe8409188b1fec1a47d2bf928bf1f281db64c9978976515c87de212c135cfe929a42ffe4240012b4ae2e2da7835f4e68ba7dc03260ceaccc939ad9a070653421977a5c085a9471a6979259f8d21be957b065bbf414a2c10f362a8ab45bf08f7cad8b79e3f7d161dcc0e69c2074c45896f3062693de8af499356c22c4fc9bd74064e15155490766883a642f83087ccd9dbd1fbd47b9dcbf960561a3800f74dcaf3f56c8abbddf7c3bb9372c2cd4ff1bca1f264d853b9e7519db6e7804a0a33408901231d3a2f3597d8081d5144a037f64b52346b0183435956d39a8109e77ce93905515a864a6fcf458696a7191e2108447f54cfcb4ea5864b38bfda90f421ad44f0bf19abbaf01e6e5bc3f234d31e4c082c628c2ba15e390692b7f04ef8d15d6df221c5f1da505197084f6b6f64cf8b1c281df165de4edb3568f0d3f98975c653b27f57ce5f9a1b00481f844aefd1b883a57ad1bba571766342e4eee330e5d3bf8cafb374bb6c6e3323b0efbdff5f7bbd2da4e80a15580ea0b457a652ba5ceb685b7684158407528dda2ca92414b5533dbb037ab062528698ba572a1a7c1afcbca4fbe69abc5755f4457f78af26b6ad14bdfce7182b37095589ae90b10fcd047ed8e8b64e18bb4bb9ad1d5d080b8d567d1673ea88fdd9fdcfbe6b6c78203b5d160b4de772c8c0b51387495e9e5f290e8f4aa914d546ae3ba3870544c7244f9e3edf14e6158a597c2a0703b9b059ed56c89ed2ad384a9a5d03b1e54ed369197bec64291ffdf055126552334eb230101b929a2a80e83f17e833c70f9f2c6c7ba90826c29faee3e47d5e4b69ac29089464c9987570b72, 0x13ee81e657da0f4417ae9fec0ad1ce3be93932d936e5bd4585b21264ea62829abddea4595089f07e308b3d83787daafdce9e54a3d12b39e0fbad74b55ead06ffc9fc70e25f5d102401cc9adde8358a24bd8a16b6643933de1c7938a9eca5b48384462e46c99a4c569527949c621b9eab92e657bf6926fab72beeb30b37eb2ae3ebfde5f4efb1937810af0adee3213fec91319655a0c726cb6a9a6715fe3a8675411d117279d2faac7d45efbf20cab8b220ff6770b707d1961e917cfda530d6721624620b6a07d8e8e0c68159d8f8807e5eec56df1abac72f282b3c9c147ed70b5e8604b220314d6f295c20014816ccb845d2ea6bc31c56736a2e61bcdebe1af7e9a5c5ccacadb4156dd3aedceb9d1b7ba243539db9f65aaec7a149b2e5c3eb2c4b8f2b649c62f52414e3745b3c4f3d53c03ad68312cdc435227f894ddd71e702fd035b66ec75038967fd97c8b108bbbe86afa76567fd8e05fb0fef24bf0c687f1e7bcd557b34103e467e209e2cf429f60c1066e34ba91f188bce4f11877198034de68fa55755a15fb36ca430cc249b68371fa300d4df9aa7ef8748b7b48925cf0d95170b4f8ea0a1ab29a80f05bfad91d413d19707c36d120b4310de267b0f5e0a40421b12946d7de58b95c66a04b96ca2929e3a0624888db666e00dd3d5d257595a88b83ec83e329336d3a245b3b0e8237601db0e8579f8cdcddd3d2bc0ad1cd0a049bbbd1268d4ceb8ba887abb550b5e5aa824453da846a62ba7f21cd7e1c5ff638472f91ffaabf3775c50b8793e09865efed6e42f7600fba30eef8359d013aeda84b3894a0c14aa5b8a5bfa33791950f40a1556b24535d7efcefaa7fff85d44d5dd0e0eaef8f84b4a87a8996624f61cf1219d50af44d3d032bfc3ac060febf3af98cc4b7b1663b95bd9950ae2946be2800ff1625e97017d6af343915ca64425b9d7450ab627c8d7ec435d98fcde0095d68730e90d334e39478814afaf66feb288132078eeafd27935d7f639e294e22e61780cf6e8a984f53ae62d3d63f2c6283b7a3fa8d8bfe04b46d416d5fd8132b05fcad15116805fe7ab608b5c9557c1d3dab0dec4ef99c00faaf1a718310e30753200873c1f76743c46577d2943bd8cc04fb55313ba1f8dc07c6cd26f82cf1d4adc6c115f22687e2dcf4c161312f0ad7fbfcab06a21597976f90b6bb8dd979778b1fd1aedbacbfd185ffcbc16ad9cf260ea0bc9e62777c32b08a3897ae289404fe86a4a9420736bb3b320c36aea1719171a1eda851bad03325a7d1ef9a7384570fe0903089e5dcd7384b3f3957efa5d3d0100dca9e6acdc2a94dca984dd504b6e9d20b03945c3c9f24a9dfd657cb7022b52fb6e0d69a9a5f7d845318f7320accba25f6f171c7f29c8502f0b08b0efd60ea4a2d9b6024b9b864bb0a99eccbb8e1ea262ce0cdda0625de0822fe9477f095373877655577abd012a39f9717c2b2daa3825911c316bcb7322aefeb2023309c431ff9a325e84c479345fdfaed674f26d4fd5b7202ac9ffb8cb59d1280af44470bea72423d238d7284f49dd23d120d0caa698156b2046fe25b4bd386d24d4af783d4b2de0de41e0f58576595396f95f86af67895bb0f608913fe1ae001d162fbdfc198292c1d29c869396487b05a7adba4bbb1cd975e0e1fa6338e3e08fc50138ef407c193e65abc36f2e7c9031e57e2c138c1f91014e01901acb9df92288fdf9fea2e62f9e0085833c92c6b69df63eb034312ac9519c576cee2ba6936015e018d2eca6231b0ff946240be27035131957fa69c99219cab5e170ad02746b98f9fce0b67941482230acff8fdfedc1f62c6b8a4e293ac8837a50b38ae94022ea214e7dff11daace8d30f177f093eeeac1637a7c1cfe1cd31399e8ecc6d971aabdbdacc244be617d115fe68b67c021ffb0fd2bf5037fee11e282a96e251ea4c0a045e7118d97a443b21e929d4bc6a0f244a40d462da02650df7015eb716ab1aebccbf110c7f345f6d15e2b9c46bebee30c8345ededd37e1883632995abab7db1009951440172c562d9a7c04ff5a998eb8e3a7268a32e5240e58fe89746a7a685d53e863312c7cac1063550188f3cfb7c5ea7c5c83b681556af84fa0a8aef41d78e7df2b710ab537d39109759ab1ad6bb838214aac98bed19f102cad19e40d559e1c45a7e7942adeb1f4dfb0379e316b777097329764351fcd479391f09b76a8da31264ed72f3efa0f95bab4040c8bb23ae69aeaf78f2ae44174b6fd083e6bd1ee5f135ec7820c3b59e7802881425e5655b57049d23f0322b2456ed2be86b564b3fd9c1a45755b806b98bfd7d0cadcd466416faa77be46f1ff329ad9f147461eb9135115e71e5e21e92c8dd347c379147f00d68cd081bd525c6fb22e6caa8ae1b25fe5d8d06c33ce910abe7ec642e33f6cc1f6ac131eb213ceddb5ab9942d6e0fadacad589c3cb561052ce3153490f3b576d5edaf64a00986b4f8b0707f03b16c0d8abb905a455fb289d30a8757217d517516f222f630ca7e178aa1c41e4d5fd239ede742a1493566dea3fc78999f237fdf25834b2c87cb3f59b19cd0fd1007c5124e719b58b529364cf121ee06d028de01ebd97838caf69c55769af92e9bd761a825d0ada7019325df7d40f872dc7f6b7d413196630773a2a720f40382cabbd571c5cee8ecb2f7110c480dd7ede9ffce956b04faa62a75743a118c3b69ae31ea6c3852c12e999017f363340ccf13eb87ef7eaa3e38e8662585ed3f764ce7c266e290b0575cde15362a205619757ab190fde2b13cb471fb741e6f21c8952176693dca169a5fcb0ff623e7615827ebf95c0549f1926dc2cf407111126afff382acab712e2a524e53be81f0cf03ece4009b1d78e8d332d70ca78ad0c959a6d9e76991f494ed36d45068ec07fa108cf23603bf6e6f638ea9f55551b5a4d28edf5159ba66a53f265bf73aafdba4337a219332aec3d5adc47b96a1700fbf6cef070a87c393f71624dbb78128ad06a2251005129a7bc806f20cde4bfe311a947d6d717c298da8a1b5a25609d47b74d2f73da6c915354e3af3f995fac4143dde88b64c1f09fc1eaa8235e6e7ceabb0ff05df27c866e3413f3cc1381aed07045fb7c3ab529222209ea1b5088d8bc12d3b2fb15f29bc4d41f0701468ccfe4a75d3ca195f0c6149e6eb6905d59ab6d1a7883b5b029d0dfb4ace0c7a19e7d171723ae2657a6d22f0222d11b6bf7160a5abd6e249b5e92b9a260f47659a7011ce7a03be1b2a430bab2782ad2554a5ccc11c6f3c8445f61d5c7f9a8150c311c1bb4ebb4d508f94954a13cea72f1be185dc9d6a385372b23f41724b8b7403ddc757c0f986a4d957c3b4aeefafd0dfafcbd660def6c3c90bd0fdee028777e94c945d81ed68af291e4d997fe12e77293fe6eceecc97938965b2fc53e1fc90adf2b91b80bf011b302c59b50b3dea1a596a98931b0a0fc5adb3a5faeb5ecf56ea099dcd51f795230b8a89c4834d556bf7d217d64e2857e59c6d243503dc2e854e9ba11980dd7dd6fdb7d205780a3f94cc697e53bcf4209c100b81136a49f0fd342a69679a604eb657ca651bf84bd098d98f501204fa106d95559ac56fd5b09433f7e0d186d636e47722f65f860761a97b897a6c324f47a503065a969b909cd90d94447997fce2ecaac08d74740d6eaf4ff234bba2ccb962367d1afd83f8469459caba7fdd38e8e5ae3773d92f9a5507ac9fb1a56593280440aee6bebe6bd33c42548e4cd65884fbc0725a8c3d875fcea9919d7f965e0ef13d3138b4f19e33316b4d27b82bb820be1fa31ef8e24b48bd0925754bbe1807e8b812a60f07e2094751299352ddfd7818321e1f1b34c2b84fb7f986a8099e2d71238f13e0e7db29faf751dd4540226d8ed7e289feaa8752361e471115cdbf49903bd1d535e865fe3d2092f0eb4a5988ca71b8a24899f6fbfa49783cc4624e667562f8236833f98f032a9e945eed40a8e2f80ba1aeef7cf96f36dc16225021ac7fb9c6d96696c6177184e97070a3dde2bfdee66b3d6cf9836ce5102159bc99d0a28818033573c60a2ae55696a079d3d34c4df6c844ed555c6aca4ec2ef6199567130bd86dff45a02f748fd8a7d16cfc9cf4d6f9f9e2261946b53a42ded2afd4d122aa7c6d455c45814a874f67c1268b33eb011befae67934752a079f99acb7095a6ceb266c77dd9f996f30ede2b16778a668f700a4073d06b63d3e280d550848d5662279ac9bd14206f8d6a578a2af05aa4af8ece63f5e4781c606e84a3dc4724489edf3381c940a09f86922b9eab109282db074b0252f1cd4427edf353da40461596f532a2bcfb5169e0354a6ed21e5dc790873b873fc3e10d76b5c368ac89fd1aced32cfa9562992db369c9886895d1347ddde6823aad60e7b8ebf8b142f24ef54cafe8b701ffdab4cd8e07877be3fdc993c179a8275effa381814db94f6e61b281381c94f985998e1ae6e7d12f389724880c2046c4367dc3ba32546ef13b5de123bc92e0f90669fc690a584ec4dbd2a14366c8aa4ff9564809dab6df5f42022312c015973c738b871f0687ee6d010981ff9ed5e6e1966e641fbecf151f975f8caad117bdb07774ea57767e5e20c84619eb021bf30fc2ffa48791c02d5282f1cb3b3653466a5a215418270eb85417f8901895aed314b30866ae2398ac70331cb92a341a0cc9d0c6e875ee69b9016250b2572e281789d11c6ee29a5946d5d02839e3d40495262e67551298fc1c8bd3f8f22cdde74df52351373d80079d4211e3b8c1908ea9f4aad8637ad45336ebde28547731f515c98fd047f5ad2f117392daf4e492c5d755193c736dba8da20cfb01920dc5380e35de8867191c20e0a4358e568a5ff86349130090594a74aefaf3b62eddeda6defec7769ac5188af2323a4c2b9d3cb171bab686005fabb36b43bf25227e9d866c74202acfa472fccab69becf29ab9acc436d816cd4a56173d30edf66655ff8cbf0e1626b7318afbc7f801bf80666b9a2bebade5c904ba9a8592e0dfd75676cedca3c93bab3bf7ec470f14a347c5aeeb0a9c262017fb3380439a79e283fa2a544d5197579e60a84ceb06947c0eb77d5d36bf65dd4c1c97797bc41d74f6a8f26fea192211cc773c0e70e897081ac1cda64eb54e2e32dfbe6cb6a5d54f1f7dbb7a2516e723d5153e646f240eac11386550a2d14619a93f2b4c245c9e32258946c2b528a60a656cf4cf85cb663be0849ed4637eb3fcadf0d004caa1115563aa384193f2beff0093870ba673b197da348b05cdfa9d0c9a006ff94a4a68d7c7091ceb79c176d4d4ea9285a217472eeb3081b59a6976143a16caca15f5e4f357121ad749c689e8f4f361f795609e3e76195cce9148d0b95e96ddd8e79e4a6c71fe2c0686feb84749d93aee24afa5b4f659842f8425c9d4cf21b15d69da57bcf4b8e6569a4457d2900a7228001b34b5358082672a06666f594d551f1680d19d5694e815799256b466189e05f216db5c0f2241c9c778f1ca0e71e31ccf58bcd38408184dcf3887797af51e04c37e54e57311197f37ea837670876a8e86525fbdacfa73d971b8c13bec734f93e48f6a7634a499accd1afc8c507bbfe998d2bf59312db2d1298518bf66d9b06933bac08e72d087f52040d4b45327a11aa12b5f7a2d818435bc26fe76b08caaaa52a7ff7e81e66d5f4ddb34492af28452da02d5a40f5c609a60808e9e32a36fe2fa92b0877e3f77cfa8e706d5dba66a8403db090bf9d16958595f49fa993fe7e44a42e036f283f17b11bb1112f2a1f86b796fa6e303356ded8dd4b8a4d234f4d90090f9bf7d3ee349a79390d0f0291b0bda499018d0f0c2a123c2bd3cea47ac50f99e7285f19b49b7c145413f44f07e127dba77bb2b3ec6846c0fc3ece7e0f40819cb07f0b5680597fd319d1ee89d00cb3ae15a6dc2dc7f282017f83d39a1e82000fe8726b436cb2a5c5e08c0a7278a5f1b24954a5ed2c28401079061a1412c0b48ff84794955feef45605b7b50670fbbfcbdd17dbf70147cfb63290c975cbfabea264f32951955962a099f8ec62fb09666b6aa2777d437b568b802d7a924113e4f86cbb69b8cb66d37edd93b3d3e40cb77e250147e3f84385440041d2b77a206aabb923285d69ca7e0986bee5fcae14adf0344d9b9ec129444900084cbf2b7a8244df3a8ec9c6a65332c9917f09a41d1db28fb852bef00130979e9ab7fa7c59df561a2728f1cf052d15e0e56c53db1fa14e73c71441eaaea8ee61791f1b9544dddf132c4bb589b886dae2bd6863c944771c83c6e5c52badc572534bc755749cf67c242f2eb62b32ad17785a64031b2384196325f757a527c34f93d4f35983927b9ee1bbe05a162069eb52fbaa2f3ef98456b7977a2d35f11b2776e2dd3fb13d50bb50ace289867800ddced1357a72fe5d8c145eb8d5b7a4020b42123d1f0087d24cf7921adffb100a5d3f6b862c20a8e904e4720d98660b9fb0c751f47827a8e9683ad569e0e655e3f3d1d98a0af35d5f30e1b5f83e725a14042aa712c789bb0263da31ed9e0fba818cccd11ac180ccc98d39064e061cce8c91782fd88f8ea6cf53699889beff64519632f0bc1d392ba8fcbfddbd72d040fb462806057f834fd432c473b51f3bfc85c243447afe838856c4bd741c9a8f076010c3b8e0195b8941bbb700d4c633f2ba95ed7d779af3ca674bbe39baf5f1904c2a585392477fa2c8a43e0b8c2cc04f4fabc1d01aee4e5f0594fe0e7d9b959e3022d860eeb86e3c5551957ffea01f3363a256b6a3d89e5049e28223d9ba8390b5be326694db13268b92bc55410420cb89d9cfaf777eba659ecc24171299769b6899de95dcaa8155dfdd3e7a67ab644179c679662950fc8a57bd32bef8c53e2ed736b540783bdde609adfa16d47c8467915f936f36574addac39d091d0a69ac9fa726cb6bdaa5e3c718b58bbf10d882e6d56e0cd26402dec98e4eed366a1544c017e0338382d5ac0235e4f724cad9e029292d13feb6a5d6fab652eb17be8f2669615ea94d33ccf6b33647f1e7fe379433bdd204447f497f08b5d5c5921f69bdfee455dc455536f6972cd044dffb3e14e8a6b775e3deacc43d218c095247bdfea2e4c604f43d47da0e6ea078afe994db971d4c84cae292474d49b00cd4d379ed852de38d7596f20a7a0f9fd973668c7094c857d94095c7fc9447bc9622f73f6a66174f986cd8f50c113583ceeac26d961394e85d8ba73746a8d649a534a2d9bda05dc61fd40dda2b6e7a8d838ced01fcd22305dc9059fe58205388e6c13bc34052ce3958df0d10375970393a030435511cd32a27868aa4fd3856ac3a939bd4d5dc0639c94131e357e81324cab506593349287f3473b816184208f8e0c7dc26e62f4a1a9c3ff67b967ba63ef40961f5c64605705dd336cb38807a5c568dd8ca490caaa34cfedd8de9ecfe218f088d07021acf5579c44709a109bba0c159256fbf68c42cc6678561c9cd300acdbe2f7a4392ac3c214a187ff6adf7dd7fe66f7ef5579f1150be4292cfbd11ff48611a9830302a53763300f7360c2875f0fa9573a761ef63acba5d68f8107cf55983c31a26975d628a27ac91f91770be9caeb5a2ae6690c6e00919c29fb89ef36f81c5da41954f76d7fabcb6007f4153236f727d126e14fbc5b69231210587d07bd0aa3758c7ea628210ff62633a8f86ebf29723aa46790b29d116d89eef650c181bda1421bbbc5abb2ff7cdac239db35ed071d7414ac48bff586cb50a540f0a2fa04bbe080e338f016bbed267cf6063b407c4511dd1d8f4b2b449d878fe25767818227fe84e0f6c483f934bc8a4bebb890c483d8f1f12a56601d79a2b46f13595bdce49549de8e6f6cf43b4212a7f0f3c14fa833baef0b15c04d9790b5c5b06e0b8da2e944c7c723da06cb415763a7916becc42688b0c804a814beebc52871ba35524e5b8cdbc9bfd6e8949c453c18feab13923604c555facac20dcccc740827895b0ab2d5081c787626f97dadba76f26b1, 0x1406281a5a15fe1ca5667effa0041f6bb6153a87badbf8c265e33065db631ce00f0107147ddfb603f8ff3e17f8b056efd420757bcc37a518eac321b5e8eb8e618f201d434fdc940f1ec94bbbf34ee7b1f647bf83e248b02c7a60b4b99548d451ddc16e83386494ccd93aea052f2f8eb701eb46101e4, 0x7feedc6092710fae0146cdb250727e4344eb191bdd097e3f0a4541e1a54dd7eb3712a6aa8bdaa5d9a46c1a83f63ac040705243b0ff6699c68f4cf0e086d9b815aa87aaee2019492fd0f033851038a29248dad015076a138cf8af2183282c2fb65f5964c7ec0a863aa7ecc6894397f44083288010147, 0xb0089f7f578a2e67973c514396787d90dd75de03d349b003d01ce511b7cbef1d26f2b4b98eb539949bd1e7ee478fd74cf051f829c37ef44f6fab56fd89a5a221b9b318bad9c58368f26915f77bf44fa54bcec101a4, 0x311beb3b1f7f43b49efa5f906952b44de1cf163fa3d4765848674818d5fe584fa776b7de2891b932f92c92837b2e88438cbeadb5b3b2e8edf35daeae001b5a39012de3ce5edc852d792ec8c666bf81f6d96ee45d63301753d93a99eafc73c474a560379c7036c0262b2e5a4c037102076b17b92388051c80dd04d5579044e2e77b5238bbd828adf313b8bd12ef19b9d3a1211a457afcfb88015a5c4f71cc06182c47063d16ab527970ae9ebe808325fcc9c4a693088dcd1419d939ea0dc246fc7931bd83f90e23bd1741f0a71529129f0af6b6f2dda3f5977fa5b8a17a3045edd23690866db2cb5b7148e7fc0e8162359fcce3e999f4be0ed607241a7dc707bdc6020423, 0xa4cb1215819ba22666250a2889f825c46498039fcfe026f7a1627f21e7a1ce708dbd9617c2070af74cc32704a9e63fa21beb8c45470de74f38ba55bc2842746b11c12d60eb681512979dca62c2209a9ba5f2d147f9c7ba9761dacae527293ba4c19337d8cf032f041144c517d86e4c636ac8c7551435c24429234d7159fb00a6c691906bff2b497361b819e030efe6f43277d06892a03b0a3efc660863845e644f6541584263477916f7a75c3556641f4a5aa95908acb5f81dcbd18118e06f355f78ddb265bc494b7583cb2cbe4ae2649866c98a06a38efb3f896072ffa73ff3013eb44dc42edf6f2c556f17c27c0afcfc99081d680e0833fac4bab7039678c6f13b7fb81a40974d6ba10e259f05acaf31bb80e92e8e605ca8ccfb96e89787bea7a438c58d110481edbd7000aff2abb1ade61d6b3046117fd446b24c2b5da91eb44fdb2065a1b0771b73e31d22c9c6baabf5ed92f648b3fbe1f52601f8566cf96ddc0443157ce022f828e7475943bb6c29986c265600073a21d85071d22ed46bd7fd0aaa37d67347f1a904e95978aa8a04fabc3350f6c0ed9deb8dfe021efef1ab00306bafac2a33fa2557b3b57c8cf973aff9587f4c5a21dce13fab89d39d7b50d18ad28e6773ecbe89cab32d3391698463b59cd395b3449a4cdc644eb311dd19073ef5768975ca3fe64678133c5a8caa3af5a6f67ebb5527ec6d2127639b0f92b69c121ea39c69145fbcc76eb80ab2de2f4571aeb1598faa0e15574fd95786112420907a910080d01e07b3b0fddf0e5f5635cb2809ec876d74662c7430c903770a528e8de03e9a9344bec95ceb55b965b997d68b535b2d1cee2bad0fa495e541c2182c80cb7966252800086e96d8c1142aa1acf6a22ff0832, 0x1e4daf98241a8519e241bfd6bd13d335648bf6265b871b1a98de4e6f28fea6cede8dede13c055cb1f53fee349231ed928b526e1562ac1d18ca9cb306ff7f572dde9c7750d5347aa3c95292a6296a6ed5b62825c1afb33c8225825b283dad6708101e5, 0x11201e80ed1b8bdd472e4234fe4b3bf3f46e8499b7a833bd3d6f8639e40a9ba06ee2e1ab1af242862b290cc1b32ece22c57dbe04aafdb2d8396b7fb81fcbf6e203eabcc5e641ff65e921f829bfe509416df76316952a84d83023d7587799e247762c6238df720e4a605e853c2cedf4a16477511bd39ae813a73fa8c657850302d192c99f9984207d8d8c281ca907a66d582a40d10107bc661fa7b91a089af5759fea15feb3ce029cf9191b989c5575f06883e8b024ef675d2d9d567598cfe977ce759618cfbc84bb7d72203063fda18513bdf22456652b1b46641cb769cc3827ac1bd8d4931ad80b431b87e817ed550d1da0b366fbc4d84e3726ea053cdd2dbb6afcc14603a8bfc92d4da6cac0314bdc084086150ead69240c58b1573eeed3554e39f02374283c585ef130e48b588f8ebf94f5ac35e0e5b485a9cb895a1ad33b2e40511ee45ad88a628e7d05b5221293b1bdc371cf42b1f3102d04e0af0692b050a17fec990f5a606031b3d5d930458b46a07775054c49541f44b51b2f10a9de8dd7c73698995393c1e0791765582d696b8939f8d470237ea8e2fc80981e62e364cb02d8d6a7d4934181572e9baf76eec453ac4c9a25570bb846f6b9b88637277c2ac5da44366946c7e94faf8ebb56802b9bb16661a3b9c4b36018e6d83139909eea4fc7d79cfcc15f57d6402c3bb6ae4edd62e5c6d192cce0f6a26c9fa296451245c0b19375363f994c12ccd49de6af72bdd60b070938879ae4c42f7719f9de7fd2bd0c9d6ae8aa064d5d1882c691e570f5fc90ab500c3ce46bc1126b76db897f1a78c29660b9a0ed1cd2bc546661b837758ecdb0fdf151c58f1772711ce9c7738104c99edd342389a36d0fa6cf7800e6720e12d39953829e0cc83f590208573a12ca198c7b4fad2defda83c1949d688f2736535bc9bc954b0622e1c36ddca4231f908f0fce74f3b7107367a7d2a30491a676ef1af3f68c12259b624ad8ad032b47a2dd4848eac72a411f29babcf1dba565de88ada16e778c87d19920b7b10666cd0ce04a425e846e238cbb5b79fa4e343ad1ec2a6df122181ee6c045626863854132400404355feaca31b9d33bcbb29afeb54f89b290498509044c3bcb283ef4a97bba4cec49408ba0fb24c5e42a150d4e8c166e43304ad93f70ae754c17d506db5deae4d876755535c52edeb7da6b3befd67040de74d6943094b418cc45c824eddf53ef618e2903c61c98d3727d3e3bf93f5c80492b4ad448d90d93e1f32a33f2e50fc28a597c82ad99a3b33596773d36020ba1efd5c3f2cb99aae707c98fbc35221376c6e07e86a7008639161c297521229dd27423645bc256bcc795892622ba8937c33f8acef79bcd857468b33587c5b5da988c17143ad772871203e957925083237699761bb2b1353792a42541edb5a54bc790c37570c275d1c1a58a2ad0bae24e823213ccb4e73674e2a34d7594d342d1c57bcd6b919cdcf72990135e35e240f96e83073a303e402908381a688250dcbb1ac1b5bd0f2939a1dba577dc9540811cd94b21e8d634e9d3942292c44cbdc5f3ba01110e26232eacd40c3f01ee65ea06c36d33bf8d440fcd825fd4b735b1c27cf6768c2087ce4fee40d02810c954be2ba3fde83632eff33c3a020c8064e0c01583968227b42ad18d4b3fa55dcff688ce051fabd82687f2fe1aa791d6919dc3252b8cce1f22bcef76b2549fcff85eb59802628f712403e80b0f20b67246a5bdafc398699375e25753d5e042096e9508f443f6193e9fcc463084eb6cf19ce92d3785e07f0127f178a73087008f4c9ed5988601fac9a73f11d68930e732cd735797cab9e0de3e41d90b40457548a28bbcda4c602dec9144732c342561efa9d9340044394bc2d437087b49af03f23f6c3dae3ef90f5ed2c0e96d893cf130780195d51060a7fbe0e4eabcc022fc86b672835dbb9d7e3c39793960b789178c05c4b1482b950ac7ec08023215284e6e7daacfb7292d00073be75c2e0a7a340dd7b0433b7759615aa5e25865e430be215572427f71d6d65db01dd10fc27e8d4c337845bb9d10799d73615c7e1de92543b804f1b9334c292d91a4f0d26b65b32997bf4c20675773bd4470897f94926c74bbed9ef65494c5de7171ffbe587a6a2d948e7c0440f3788321a91c2e10ef319e0e446f9bd946cb7cb26f81113106d1bf78890627563dc7d0390f5678481c78c171d224123c58f48aabef46c737f58dc37803ef70c18c6787fd1a8cd80aa44af436352dabb882c18c9e96600ee5e09fb93c5f7f87e8aa8f887c1ce52dc223c8a6c5588b6e819418104e764c2e4765c92fd4a867049b531f78e3f5e7fa695fc5c4e71031f4eaae8bfb898ccc7b006387deaaf0bb2cc73d2ab7c94c8f7d19d0474db72958c0f090b0875f7d5b603c6f133e1db59d9fb59cb93131dbf6dfa6c5b99bf79a342ff514214e86fff62e7e9b34c594605c6680722c2cff9f935815de0331023f4da81bba9822deb42eb35c35e5d902067aaa534568dc96f69db841d890a570776448c7ab665d3bd5e707b14ec2bb4057d831c8eb32b1227ae9d97dc86b076f6cb6b260f40791fd8a766b92029543eaf6e448904da3bc3a09278a596b65a6a7a76ab855d3e2e2909a452bfc7c737495de48b3e9fc5f2acfb97167fb7a77c8a59ff6ffb882b6ec4ea578bbf21a01769cd13e341938e8c1d7d42533a1396cab4466f91513efffbfab1c32244cd596b92c5f79b773295f17723e577bd66704e461119471cb7625f3c43063e1a52d376c130134b9af869793447e1546b894e4fab7b8a3f7b592cb866eed7c7e1305738423edd67188d854ebae9ae79f892c118126c675b07955ca4393ecbbebc0646f20b6afe95e9e642f1b8c62bb5c6579e5cd39aa3907aa4526cb809e01df8da6b24cea948fc97243c0458e411c3bb91dbf1b1e9ba11b2adaf8686d6627b718a142035082c772765efef783a3ba03bba0dfe08f6c0f5ed4dc43bd94ade43d89f544c784d0c4bd31e5ad764190f02cd4d171180a5f7a5d4fd8ef358e8b4208cf8f3e315c82ae08e03fdf55099da31ad202c5d31384f3a40eefefe7c093aca868667770968bb647cc88aeef5a197886f083927420f8f35e3336fd326f36a2313c07ff0e9fdb50fb5c735de44611b5eb3626a739c6e67e289fc9da0f6b225e8782d72973c38e29414d4f7488dc1c7f98073e5c299c96afe9332a54d57ae0642b0c4b0d269eec336a8ccd7655dd24a1a10a97f3ab57e53e8c0c76f705d000322887cbdd960fc618a7804d68ccf804df4869b91a690d4cdf536165ccded7791c9b50fc999c1ca83bbb0e37f2d73999cc919fb1540e3ad4e8e668920de090ecb1b97f3e17e858628680d8aa61c05a38c814db93305d6035e479fd1de1619e268b19b222ce911bcedcac8bd3128b529cb966efad4017c002184be819ff81d6e190750116e1ba0c375daa3dc099dd251fee50caec5b97b54fca8c8620ca8e562f7054ebdc5c5172f47626a06b83e177ecb2e0fe18e7ae813d7f18185f6da9b02d1980cf47670c0cd414ab6b10cf043d777fea658c70629a9225b173860eca14f4c32f9b64a63dad7e6f81ac186e36fdf13de2dc834d0b69671179462e911fa04ccc8487d546895ec46fcc9b1659af3fc8377f75207d6006794b0b0f5520507bdb12580f3a0289387c77bdd88c42c0ab07d7700be553281e8b6a6e74c58edefe7144f3c875b4ae99ca986d35e9172490f254a07dfbce39f6429a7a4553eaa2f39848e8c4df33e8edcb79f8c1efd216937a56167039e0ca8e8d10094e09b0039b3c7e0c0062440d2e2577c9cf4337256f45b0896d807a9f825c2d2b934ea3279fd9497b8d99b97c580d574935f2d63c1af2e753007435f8471b4fa66dced3df4d59e9a9219735e8d078912333db79050c44f8ae3de12d4d94448e8db5177039163b1c7c9b07f97b39f0a04ec96c505e3e625fb478ba4e41bf7d302de55c1ab63e4ab4f2f6f77bf142a09fd84e77d2babd24427b2e73fadd4f18e7e91f5ccceba9a637b94e045b1238d647fd99dbfc7b5d60e1d00f05e894439987aa03b2ac13be8f9fa72c01d0c1bb5c60727713341d588217879e191c0b1ebf6a471306ac7932abbc3bef84d36b7293bc58202c677460a7e11091119c90a7cadb48201651d254b9d5fd7269305d9eef9df272b939518ab9ebef12332007a2d4c098cfefba92f59e8651dc4d891f2e64d70d5f84d05139e8d48b9ce1487a85a724c9b5588126e6717c8e51b55a85a7446fd71730417cfd448028edaaec93f2300facad5af7eb0a0e50a33f2dbe038673785b22941544732cc7b3939c1f5d3310f37b023d14a3898ce2c69ff096337c6a93ff7b913b64c2ed85a531391d3cea64f4b94dea1af9c8bff36d1a535bc992a92deda4dde32ad9111e24313933a2c04ff8fafaba4c23a22b78382ad06c105194fab7e21ccbde713f3c798817d65e2b02e4e3e603b2e57be8c5078f2fab223c926f3aab1133806d1bff4320f5a290671ef7512caaf8987894058602802773dacbc52c6159f67ec77ed939f492d0818b7739d32d6f307ef8cb0be509e17b77bbae579031c1a1c74b15b6eec064b7727973e04ed1768321a2ac7fe1eb2ef7c29b170f7650c1e78f05efeb5e29bc265bfc811a947d0d0b0671df5061215f3c225b5cea0709fd084da28e51e9ffcf80d45bfb3e20167bee09002ec1fcb62ef865922d1e33069fa9b7e4e07fd172c429bc8d52b324b5948f79819af979a6bd375f6b2c214f81194de35252b39f97ab9465236c2162b21640588ec2411f4dcde5402ba6a4561a08393208fb6a0f2830a9fbff3c6b5fedcdcbfc83b69f1c48aafdea233ca143b9e45567515ef11bd139e381bc22628d953651ad53aaba67de30a5c8c6b67b86fbe4996a3dbf00dbc7db3b293672d8f61ccf160fdfd121d36a20ef62f1aa9a9cd9b85ee6e0bc17b114713ee27e9531ed05788121adbe35681a755c345513852c5abefa820a8fedf653d2b36c3346791d5e0164e1054a8f0526ec86c7bcf1b9555c7eb8ffba3bfedb29d329fbaeb63a177301ab7c6778f8c36113e8b9cc1309822dc0acc2a0810ac7ad3facea42e2d6923aa35c94c110c2378b95d5ac4d4db2c2c43ca599157ce65a010105439ec0797e65e36f36b8790eaf23fcf4dda4b2e5fa8f61ed8c3f9f0d478c4c1b731ef9f08a27de200f6aa23d058354ac42c76fab72994f93f0b66a28c2f4e0daf48f81395a92acf72f2977b728a56bb8691d46cd5ae12fa6c87f9a48e18bc8198ff18e25272157188aabac75abeb94fa23ae5ea0d1254f6e13a40337551264d76e1960e3c8ac4adf6aca9952a0650014364bed18cf770dad1f1bf111eb7c89ca85d3c3eb2a3564386269dc0b61eb03c65c250a308544c1a9fb328b2bddf53324cf6de9ae0942d422e7a2f6a26f8a597c8cd9364ae4dd8a4d2c592e4f36d1ecf32d5d91121d1c36de5b2d0efb3e52653b2d40ae77287c10079aa569884d5eefdfa299b7764e54a783604b01901d89fcec9108caa11017640aacfe58368e1b9809b0090d69f1f1f2968bee32a15f5a5306a976552c854396f305d6bb91e73814b3d6578e85de5dd45b6a81c83b6ac27a6a2c1f120d9dd3da571e984a54dc6e9ed0c33f6d07bf6e1bad02b3702d980a2124e1c2f9ff67aaa62a6f8b70af3bfa39390023f4719d88daf739ac226f420334cf78c3bf6cad74812fe060e1aa1eca27c63c447ea7e911350b67ef2166a19a0822aac6de367519d5059761450a824ad8ea8f2987891f4a38f16d2d97047f7958cc53169373d923a09eaf1a49ec6feddf71c8d169075aa8130de79bb424a8bcb6d093f67e57da3c87dcf878b8c4ede5157e7195830aeba38521af176bf9f3a37f6e60fd291be34cc7fbc6ebe4f24650516339d206af6eec5e5cdbfb75ca568279e7dd0f92c652b0382391bade5d488c44c851a6126b37f3fcd0e86a8e7be6a808a6fc0179fa095d9507890ce12133793707dd943ff45882cf5cefee19093d06fd605d42259baac5435cb1a6e5c9d872ab9714e1ebed168392665402dc25fecfe6171b5a094f2499fecdb6d691f173f5ebcea25aa2a9d866329c5afa984dad66225245f3e6b4552f730b6be14f7366e77cf749e8ebe3e9a4b7233823bf7a4fa12dad26c0e49121cbe0e14e998df4abc53a0e70e17088db0d3d879bfca281517c56bc7e9156d4c9d708be6b6f77bb37b4ae4384f774fb180015102aa6248784fb63af0d23cd28121b4e32f465a219a238d0f5e0e9b3212f30f397154ed50ed5c741d151f90ece7b91a22c82fd1672f1ebdbae06140f472740a4f27f922c8050d2f8c675e09211bd9139fa8d60ea512e56344fda1b874f12101725728583fb5b03b11010d756387d5bce0cda16880635006427887718b43f310ed99a28c01a52795eed785b8fe4b24e8d359a261527979c8aeb30bfa08e7c29488e3b93a04b458fb2f2e5f5d0084e8d15e1de79e1c36501f7a40c461adb1c437e79263518f7169bbb126ebe3763cf4dd32419f4439b47971135b8f7d44111a33bd52f24b3bec50077c8edc40dc062b9cb41e02e980314e81c785b9365ac3c40725381224ca4ba56152f829a6e28d8611a05f41fd58c73503ae6388c12c903c724a0ab28643af2ab2fcaebbd5970c74aaed96880f9d09e63742b022735b9c3dd8a3067a4ca3f371007a621856b30344a8aa4fa671adc9be15198d6b69452c8d86e6f8da1de6adf2e36a0915fa56a2aead042f6779d8b27a9e329e2a4f85180c6163eb4c2f7341e41b58f4fef737731c6cba915d8688e8c77c7a4ea989b6e273e5fd2cdbd9ad3a0332d47be73832ec735f147464d56232cd4d9470ce36182251cd486ad7f4058b49009099b238efa669e9d07229e7b24d41d2e9597afd6ac0c40e0cf9b1845dec019a1ee30d80be4acfca0f3ac6052c02819fac18b55a679e0e41d41e274e015f26013f59b4be0ae0acc887f2113225b069a52783d3e97b3acdf1b7e7b0a9460315aa4c24aa45b1fdfe5ab2716e00ce261f6c9e5e606529571b25d7567be196a7da054bdd93867a89632c8361033c537fd6543007f14980bf84dab9ce649bad664d483f4d9b1ea1af0abfcf6877749b4693bd3a84b50ba5d2bf54e8df4961c0e60b21046d13fd6b1b2dad83980a1b03f45f458f551ba1878f654eda1590acbe8f150b323730626e84c6c2be88eab5e649a4d3b988f0aee4b9f28976a40a0624881347687d20d4ec0b8bf3c5f6bcc1d4f64f461b5e7ef982fad55e4f1af3e0ffd17833c9c37cb2233762dae4f23707d31624b27ba14e2f43b6ae8cd63dacd5714029fb6fb4fdb7f33f2cd6867b44ef1031f990f8bbf225b180fce7c9dbce19be694b6ed1189617de1a150aaf7bb17490879f6f377e667f8f87a1e912f724d3a789a873f4fd2a2a94e150186d90e8bb0e4357e1beb3d89ac6878cd0cdc6beff7728826496b8561552fc21a191d285f59589df83c59745c1159ee1dbdb05da9e2bf7d0d5415f3c6e64c00fcb5b5dc5e8d381187e2fd913b942d13aaf88c44215a2f71320283c5098c1a1598332c0fe8ed2b00ff47df891f74e95dc9d5296fb8fdcac3cefb535487790ecce8b460af62ad303964c0619001743d8bdd05d871ce53e961db078b52760115571a4fa8890e610440d386370a345437bad884e747d33e4b76bb685a9459d31069732a0f0ccd8412e6fa478be8542f336a2a9d3677eae340df63e70dcf0fe9df4f6d7f861648251c54912eacdb0b15cba176a554ec03fbb67fe630a15cb0f0f49fc84757fb2ede6464a445520a36771258bf9d2db8be2d7722f4a33db1aec0ac8032b7f7440d31ecdd552258011e840ebc31b78b607e44b22f4f8bd4d74405af7cbf175ec5e939a4b8d68f81263d15dd115f504ba6e6ce5ca14eed90e06d5a2b20ee67f1893c72347647fd67e4732ba023ef72f3b42091bab4241241b6a2657c50c1d6c3a9ed774455676d747f4cb8cb293e3e182a2c3918d43676fbe67395ba5df05e808326fff8579742c7046495613f9fdb8b396d2f1931, 0x39583b9d53ac4a03bab9d4dc3071e02924478bdab6837b551a550732ccfa75f564cea7aaab9e49d86c3982a8760cf580600b6, 0x1de524d2331d501c720db8fdd5ec3af1982c9757ba87329924230af178ee7c8ebadc646e181b96246a524945358788ee16a4d82dbb43807edd826b3dbd5d46a93cbbc9366ba10e86ca6cd1126d31b2c7da1052f41d30ea87b71443a843fe544d284bc9842099d08fe9b270830050090c3b84a4fac6c65fae51260c63763bb4cdb7c904a4e989373a6096f662f470fab5b28b327797f7ca6b88ad26324ba7801d470cafee2b6a32e8008a3312f6a65b52558a9d777c126cab16c8d0f43649e2b887e422cbfa11e287404eb982b22bb48460e9d992064d7cf3deaeb3e27717ba23d3f39a2abf59e0816902b2e6387b75fa5f52667cc2c5d1e74ae0f0dc697e1ffd5590b736761a3684b615755ef4c689956e62bba76771c73536336dddc184c3bcc3fd8a86df22e19f0d5cd75388d9afa681d629c928902027ad513c7254794d8abd509f59cc72a8bc9a9636740b2062d5e4ada1e25c628db78708bc4a4930c4293ec1206991f1cf58662ab0632743b9643cd9a94c0221e88a00a160c30f482ab615b880f6d89d9498e0f974864bcd5eb09080a4b82a759231a2512b38f32ac6c16f46dfd76235e421bccea6f20683783c0de2daf6159f16fa7c3d855c6aebc8bd8bda2c4b495bb9667d864cb466a68ad8193a5bd1094e571b941bb81c4f2c30799dbd931bfc83814785653c542c4909190a4c3f45d85d11487e8919641150482b1b543128333cdcc10c09afbbeed6cf1e84c862a22d56f655aeb808b673192d2e79d77bf5c19cc857158807bfdc7c3ee4c1fb88ef673273e17df5b01c867df23615ef7d86bf8f1092280dc9b64548274de0153df7518b2f983a3e619bc67b4ed54eab3a2a5595562d35e958fd0f4f1652e83189c9438f89bb5077e40b9f3084305a6cb6c059beaf5fb549281281815b9984cde0c80000979d6fbecb436daeb27aaf217dc7c656e0cbeeafb8e90f236aa32c30325ac1187906ca39c5df3af42e8aa71fc3664211bc6811bf389d79ca7aa42b5eac470efdcaa0e3d5d57bcd6a75c8c291152c67261875db5f0ec73657eedcaa5ef7b730722589e24f5f07d647237fe4c8f42adc366d63b8afedf7f484230a270722a7820d5d2da591ba1b690f924180c5191d120052a91d3dd1bb03484b0f908006ce7a2e48c1f12feea8f654f6c889be1dfe4488591e4565ee899c94bcd5f9ca043287baa52c3bce9bbee4338ff18f7f9b260cfb11b54a7d5449c69da43f4b962e94b7910a7d1b3aa5ec5c549990009fb96bb9e3ae20faa6d92de50ba618cd6749890ea1aedb043e66f1569eda1e14470122f140c996b3e9eb250c8cf3c88f946456db59c43b691c92eab29b671b78976203bce4d71bad380ddc0360abc55279bc5916884bdff7c282789727df8e0b248f5dc8134f146193b1b1e890265e298ec424b5f4955e0d9962d48aa60d12d0bc14deb86e456faccd47be6da8394f1a1d670efc2228f29fa41deab11e830079cad29d1d20f35472e9a4181afc184b7d1fc8aa14a4cbe1161ee1057a947bee0c411192aeae2f1270ccc771c7e90164a338f2101181368cfe93d98e4bc05e68b351ae1260e0d4a46699ce7b895120c122b6fd0ccd66839651f3359d2a42c817b09fa013ad23c9a6e9ce3734d5b7a7e3dfab48f494db3cc005f96172dd264b5133d5b82fa7cf30a8fe4318ff1e453dfbf3a5d9c5e84a998869183b379935e5d784dc3da95e79dc398d5d869a619101feab8fbf8699208ac58f1a3911c8bee5150006342c20fbf49737eea481c3f65c788d2f0fdb4d5c42f56137bab8cfd70e38134cbbc42ebe24c233e420a82ed141926b38e832f6abf5fe5d2b28fd49c5651bbd3ed83f0eb0b4d4fad1b1ed49a3bdb5eb5ae9481aedacc201593c363502a0957945b2b9f06d8a9528807a53910255b43af4537c96abecacc1bc9692e0978558b276033015dec35207590240d566db89da8b51e9c10b0e86854caee5df3fa2509f0f5ed93710015e94b03c99c21590a3157fb1fa29b40388c1fe701314382de9d5b47667a0a5e9b34145b77b33fb3a3dc71fed437687ef820878d5d00e5cc6160222b74f0a4ac2d02b0b404347a72e635d24dffdc6b2a6a9765c3bb1034257136dcc909fdf1488442d1a9d042eefebaa53849b9738fbda62e36cddb18499a1147939b09ab05c927ecf1d12e32a70cc56ab6fd3d5418980cb2f85f3b6644f5911d256eb8a5d5a846ae72a65bb2c8c9e55695c036437ecfaa099ccd93e6f28db9d15ec584900effc4439439d813b27b9358e646b0d07ae2dee2af27ff29ff5a233adf67c3798345e42064f01bbc5a0472e93e313e210c2634dc106c4058ca0e2f2f683ce353291380c8267a91759bf7ca3751ded20a4325b452f90e5483f777d7011c5f8ed1a9f7c359e62de4635359de87cbad1562ea49eb2e54c95d15692d9df5ca3d6de3f49887c746f703cca6c5b215f78164c95d3674b886e3aa0f2724fe277910314d71d44445c83f69498bc9590228e3327c12cb14dda9bdac77327aa67fae69c63de40201bd7d2741eaad051b45a8407d97d9518673d1a4140b00a8863f70c240525f865092b02f0ab3547ce533bc061540bcf0487fa754d57038675a620053a8809f749a87fbeaf0c82f3a8fb2acd3e56d70b6fd7cd364c1eea6bc1766434271a5296337b36986a42ccd1b76af5bd446f05776dfbcd7bfa961ec0988ab3c61163b3163d49723f921fe6251ad864a8733d798fde9ac1b7bd7b1b97ac44ec934683fb41e5068ed8421cd4579ac202ae75f850a90844c00cb52f387949e3a08b96a90044946db689568d3933004893ddce146e92e0a84ecdd376db045bf47b03a3f6630e7a2a5b188c4feabe0bea00dbab77210c5945346974321b00209fb4dfefaef6ec9ebf1136e0a3d6155e8de3c3f5167395980762c032c3af245f34c838a2210cb6eee0313f301f71b91a6248712485e268f71de4288c39d0b7ffa012ad76b3259b7dc9ca18df4d9d3e6f5239a98063604d5fa59e87f0b5e6cdc247094c6b01745a537b21fc39bc2440cbee2c0e8d28b5d8a0b3fd87e6e3529a6189d7755b883413897e3fd8ca51d8fc720af1cf472d2a23482960817b023d5aa6f1b4f643c3f59ebca80fe2b67fa9b30cb0a555db8a533fad97297a9f764113a30fb8eddb25c0e7a6d811523909a7f69535aa01e2e212bd4e48fc53d49b4a3aacdcd0522222dbc6ec80a4f030ea7ef3d1d3ed6a3423034e643f4c0cebd2aa304be2d357bbaee50c2d568504864d523d53888f5ef2d32864ff5529cdc4d1e6624a8be38f328c348757c0d2f95e36d7a882e4ffb76716ae2a6b2ef212d4b7f3fcdfe53fc4b3907ed500b74eb267086ec93115d4a844f47157818400e375dac9ff8138a41cab59f39684398a6fc96153689957e78298df0fca5e9668d6a32932facdfdd901732053fd52f2def998fc2cb8c6b307cffc4f7c240903717362fee1a579aa2cb708396335139797aee14130e94ff6a25e5b17d87408031c486656e6c7e67cca9cde3c8463bf85bc595186e32e336d60e0a1f421e27bee9c90a8f0f5e89e32c350403719e1a08f1a5f1092c0e6db6b79a6719ed5dc4636bfcd8ba315298518416aae82f773d2e4d9c1630d56ed2d0da9a29e4cb878184b4e8db4a54a94007662a9adefd0cea72a9d1a937b2c32b218c8f1abea88a5a71498a82993a0024be0a6c10742610a263308ced9d2b60f6655837e66bdfb757f5e97b24469b8c7eca6cf6998401897d497ccfcf1e4d1bbb3d2a21fc040e8cc17642ebf7de4b17ac82cf3d50779dd7d301617377ee6da73a6fbed9b2c3f56c1eed85cc208662e345cd536b0d3d82f949014fce0a96a892f5f21926c86a0e06538ecbabe633247ed412b501b2fcf232eaffbc633a070ce982d5e66906bd114bb46049d10d814fc14ab1003eaab81abd1b9222e240c459586105f00ff1ce524c8ae5aa681b2c8ac74a4606bc9ce0b8f03d4826f0e64e8e85bbbd528c12a80c4c54bc57f88ccd85c72f0c6acc3d551c4f2f8550a5962cc842ea97edd0b0c5b137df811f971aeff8ec8ef40722ec6c567498e7ccdc59649f24e01e5067f95ac0d45f5d06d73c1bccc9d7fa6a3c4e895928d3d595d8c3f913bc59878442e5a2642ec766a2f25942b9db0858570e82394665774b9aa19eca198169e8d7319f9beaf6aa11e575a02d312b4552908a9dd4ba20eebf539e823dc3062d8f61d54c5c95fb4b265c055e1cf97f24d49c36df62a61a1fff345f64dd41f3edd6572e857f7d633f3e5bf8b7e09e626aed5ff1f232a793c49595bc6b8d4343d445bd84ce0010db6fad7ee9e016675c51e8a47237db1e00b57a638c6af6d310fcd2c770ef275a4721781d45f4e5a9d7c430113f35fbdf9f3eba6183410c4dcdce62ff3c97cfa22ae539a289a3662d6c6e84d96c633100e734992fa95b1c823a1d8eefd6bf3f576ee97cd7274d044a1901c6193a550f67416441988ff22a9e4018ccd25ecccb0fa20e0b9d597c1051bd46e0d05a8b45c24d479288caf938eacabc62fc0af558f3972724e7f1b8f27575bdb1ae6acffe40f25b5f39c7e65a6eca81949114e268e58243bc65b1b94e0b3d2a893485d2e62d0cb2b23318b5debf30b373e2e59e6435f35a6db6a7e8b85eb0ffe55e026bf843e95177f69abaf24033b740969441c54895930a18c3cb71d03e045d9df6d65a206cc4acc6089accff658bbfef6909e0a9ebe3f0383b69b2d5241ebcc5b527776f10e0f8367c9feffdd44d40f96d96dd1583d1e28902468231fddb91a010dc01bab203756bb72bb45c8b1d276209408b03bba3e24efb4b8057cbc7562898bb74d5919e330cd6ff1dec8decabf7f21088c3587ba60f474e3c6669e1b627e668da3add36c1568e3e23fc0ecfd8735b25185dd4bf4c8cfd1515090ec04c1aeab60ffc19c2ea29d60392eb5a54249c29391fdbb449bf8da9252837f34822565b21def39c0cfcf84368afa127fdcdccce9364ed9a08c65f99fc861fcd893bfe3bf485a33084d4eb4ae31a7b0e2e2f9ea2bcb1bdea7bbe688e27baa35530287ff4a7885762389f58ce5b89ff6fce9a9afc41f49fe33205b5bfa0718fe2853730e4345400e14196f09d5e3b9a3cb6b36cc5397132ffadf22db70d69f63ad1cb308ba1699e1af0ec1392f8ef06cde526636d22a2dd8ef7847ea01587073a309c02b8983bc5fb6ab6436f7e6b0597d877eb25251c2e9e15f25f26b3f96ad42bb815e2b1127cd0248893bfca5b39de89945a9b69175d10c0dbcf088b293a54dc2297c39ce682d00f3145a0f924ec542e1f319481e1df61c2bf069d0aa9275e14f724736b36bca6408a9f15519ca5fe6b2d76495d9beb661a1dc12fa9f433615168f208879c6e2356f30635abd41bcc65fad7ef6d2d1cced5c4e5343225a22c7916d1ae5f605842aabd6a9af68e9371fade2d67e8d4a27d987cf242103e0fe349150ffc3052dc618fcdab35906f73a70fcfc18919e1215f98f506c47e08b4e9d74769c0b78b67e4f8b45a2423441081faabe7cc561094e82996b4757d89b2bc7406d1ddc90c30a3fe01ae1f4d230be47a56aa455ac2ce02c20b76933a4b0a689a7023271b5be6e9a6f0f818869f3141d6048257588057f1461, 0xa4d7f6eb28d6a0c80a0494a240ed767c575470d9fcd59754f56b196eb25a3ec588cc70901cff2e4964649f5db16b25709082da23575507fa1d92b2ffb66af348353e7f8bec28a7d73d3bf488f5df9f5c34ffbd0d0542d3244a2a4fce607b6b3cb0eb1089f58176af7645cfd9014380eae66d6f021bc648fdaebee9a3766d8ffdc23826b2d1cfb607735a2d020f5d12ea55362afda49cef355f0a1a7301b14d09ab85afdd16522b6b94624010a313516bec826f0de821f087e625ae3cb0456d9b5d4c5f8442158cfb3d7c8deeea32894a49b2da9b82ff8a4ed49454d6385c41d4ddc11ea35124e32bf75ceab458cd945ba7f29a5da3134e71b8aef671f20f7cabdef128c0fe48bfdd390ff474902b22d3cb66bfe75eb34dec324ae2768b6b7c94bccc5cd0ebaa5c6e79bf5de0d453addfb447e701fff0eec5ed40d1e01dffd18889c757c46b33492eef26b6cbeb5bbe04fcbf50115cf4f6c2c6099f42a340cd54746a668b2058f58fed5fd20564a59a0f1dd15d3f186fbfdd4b73bd0f90dc9b2c0bae8fd9b43f292f9301729f3a6010e040150396c26276a3638d49a18cbadc275487f8ade17d6813490fe7c268102879dddb6daae847fd4821deca15154d302fe9404eba9796a5d1a4e00f4772688c2f45840a1ce579f1fddac549e7047e38b9ed4891a49f63bfae5028b66abc9b856899b46729d976f502aeb32fbdf655885d7ea381ca1de305a4, 0x2df9c07c4f0dabf315b6ff544a5c3bdab3bc394e4c3a03e69c0c522a760d7d2585e05f263efe5c70881c229f9665e43b8deede882f166e9dc41547171fb23f1447238ac7a13f989782b701d8b7256f89b751d5f9432a4c57e3764bb1ae73642e524e45826579797c36ece43cc8d0d0cf7f59c418d8154eec59ef099ceee50d74acf44447ca4ed104f96ef4722a8f1e1c485b2712eb0185089f7b2321babfa1060ca0a309ecf52d2475610cb4f1a18de6b483a846bd7d9a9e52c6a894ce816f1af188ec7a92378fd0c682466a0fb25a7cdb3f1116083c443eebcd325e11664fc11668cea8f03216d75129bc6864b4deadd63283966f2b275a4db3a6abb84bdd45580b700fcd989fcf5baa9b6e4885917a92ddb10e0f2bb42a9d42ea93a2592ae2f65f2e444410f528c52771e3eb792cbdb8d2b28493e7b6c6176e8812cceacef2c83279a16f77e1902215bc2a7e9f668c6a425ebcbd06b50d29817e1684259d29a763897e83f37d9f482bed1eeda3815c3e1f82a482f68c66ead1a0624d157da9db94f2187ea39441f987c0f5bb2320d4240f00633d00a132ba00ed08c0eac20ed4a66b1a85a8d073469344c464c5325ebdd40e4edc9feb7610e4148a03129f9470159203b9acae7337296a5db8dcc42a0cc79228675b48415f122a0ee41501b379c8f3f0089ea8679becb75e0517f145b9cf8f9f99eeb7351bcb098c8162971415a582008f5cfbbae8bbc9201998d718ceed62a0193d052c4f9ea62749aa4e9c78d9506cbd6dcd70d82f087acee4483c9991b89e0416c459f4940369e8537492ab5a7de940833742a573bfc6136a09f6a9ae3dfa32bf76affb201ab2137fe76909e7a0f0d1ba51cfa3e5cd80f5d60b7dcdd89c4c3ab412774c6eb22725f03ed016cdf41ca7e83c69be215d4ad6b1a95671ce0a47e277741a0a1e54695c6b0a3340ea7ef3327cc8082c3bef5a5e5d15ba98ff3a2b162316f109afda8c88306cfa19dbe93e6614c036b5a2b155650338a3f5d146e02cecfc57fed92a2e4fb79c59187b1df03c6b74ac5ed6e7507110e267fac3e96c4e16b00a07c04c0dc363585c9322eae0b90fde9ca5235fffa07b6cca071c0b38608e8da338bb25c588db140b704cac9cb3fccda981cd28043650f62ed169e166dbb5e40384c0d1f1dce63340a73681b9fa3e9c1314361dc172411807bf8b390230e64d74b4c2208b95dadd99f12f7597360633b3f8676576cef476b59ed910fafaa79f47b2d51d5b3d7c053480f20fa99b2ce1f96dd9acd387e949b54384a9d7cb0af283b9717a5d3537fec6bf1a0372a29e3d40b87572eb5c8339a1fdd98915c8af402b06cb9d0b8227151926ce2e1b47098887551379d42dca32b13e145b5cb50a0357d5f0201620fa7dbf2bf25a15cdb59088283e807b28b41bdab2186d2b500cece3a73380f4ee331cf2ce29111d77948b5275bcdc35560caad31d2cba18f3f19dca695b6df9e63aaad72347aa8f468443f444d817102ad7537cf07ccb826151895506b3f24d99627fb25f12c01f7042d4eee84f7031d8423b166e20b69bdb0da8ac04a837b224af96e56b55111c46a0c0b620deffd4a942d19e93810f0d6c17edfce1331f848ca1bb2f5d33e122bada203871a53f9f1d32865bf855220a8874fa88a65392ee1f20486957b04ae65cd01a1d72ab0e06e6732575227d0df0253118a038f01031f371bbe032f3d9a0f5b46d0a5d6644f522078ea811cc35f0f4c69c3a093824c8445c601403de9a673cd35ac9557aa575952b15c872439e192a30e1f8049947829900931798532e0e0af816ec6595b90c8dae6eb24aaa1aa26d1271a4480521ba66ac8c26895173deb07d5d509a2b850c67b4554729d547a33f212b5bde96c81cc07172a2e6b0807a7a56050a8bad510bf43b0e07193028d089b7fc18709c4197696d5f4001cf4b3f9c633ff16d8227aff7012eb270cdbbfdcad631339f4d787afd9830444]

theorem t12_b (a c : ℕ) (h : segR TR0 Tb_0 12 6 Ms_b gs_b a c = true) : Rng (NoCfg TR0 12 6) Ms_b a (a + c) := segR_sound symTR_TR0 (by norm_num) (by norm_num) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked_b : ∀ M ∈ Ms_b, NoCfg TR0 12 6 M :=
  Rng.mem ((t12_b 0 4 (by decide +kernel)).trans
    ((t12_b 4 1 (by decide +kernel)).trans
    ((t12_b 5 1 (by decide +kernel)).trans
    ((t12_b 6 2 (by decide +kernel)).trans
    ((t12_b 8 1 (by decide +kernel)).trans
    ((t12_b 9 1 (by decide +kernel)).trans
    ((t12_b 10 6 (by decide +kernel)).trans
    ((t12_b 16 1 (by decide +kernel)).trans
    ((t12_b 17 1 (by decide +kernel)).trans
    ((t12_b 18 1 (by decide +kernel)).trans
    (t12_b 19 2 (by decide +kernel)))))))))))) (by decide +kernel)

end Case1
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1182.erdos_1182.variants.small_values.R2.H2.R2.H2.R1.H3.R1.H2.lean
namespace Case2
def Ms_b : List ℕ := [0x4248180b00b034c0b0b4174248188201502a, 0x380380c45c30c4a2b014514a09522a09522a, 0x6808309452b094a2b054554a09522a09522a, 0x20c2b0d412b054a2b054554a89182209522a, 0x60a8b09452b054a2b054554a89522a89522a, 0x2a82a8d452b0d422b0d4514ac1522a09522a, 0x6148a89412b05422b054594a41582a09522a, 0x2c02c0d302c0d15d2a24528a0550aa0550aa, 0xe02c05302c0d15d0aa0528a0550aa0550aa, 0x4c0a0c5302c091592a24528a4514a20550aa, 0x981180d04e0b0530a115e22c450aa0550aa, 0xc81a01c060ae15a224550aa9150aa1550aa, 0x430a055c022a21522a94588a1554aa1554aa, 0x380c81a020a615422a45882d050aa1550aa, 0x520a8042a88a5550aaa550aa3550aa3550aa, 0x460b8042a42a45588ab150aa3550aa3550aa, 0x4c0b004554aa915a2a1552aa1552aa1552aa, 0x470b8045542a455a8a905a8a1552aa1552aa, 0x42ab8045542a4552aa9552aa9552aa9552aa, 0x6008aa9552aa5552aa5552aa5552aa5552aa, 0x555aaa555aaa555aaa555aaa555aaa555aaa]

def gs_b : List ℕ := [0x175305bf579ffed1a48b0d38bf7eede919de8328424dff942e9aa8a71d3877553ebff2c46f10dfea577b34ebb8c1c030a69655e5aed0300c3, 0x1d9c3b3de3b332d4b7b963e0febfc4344bbaafac7d91381a1d623eb7ec2bf50df02e514869ce6c49f407abf893f29c22b71799f858b752ed39e057c4b4518d67ffae6963e277c11d36da7d0d1c50901ed27b05f98cbfe1d332f189cb04832ece482ae7fa87ac844c440ff04eab233316a4b58665c26f29e2168754a20471afd977e97912256ef1f4c9c27fec9e3471eebb250037f90b8c0d0f79fd01ed8c7d70f5b9fa4f7353b329d3bd31aa8f83a0197bb58160099c6bce5c91ae27e55aac13fa4ea0d1c82f59a4111207c5ffe1ac6a4f8c3a6137f9461aa1d006aa6966553ca6c4ba66e4f6b1c833b684f69cb7a9d001f54cbf4a9e50426285bc34e3bf72736d3447b14ae725a69c494626babd1a8299635b0d04bfba656c34e1f1f0239e0814d5317d413b5a50f0e031a905bb3c45401441e486cdc0b9cb9f61a439a5f648d8beb7272f3cd71980cf4c368df8a104d4, 0x627b0b0108b2cac41db622ef53923579c1de3b0cc66a2a5fdc55a3c0280ed9386a4b6f4a708b6f7215d091efc639c6a65b35e83d023792159211946b2fb57dea5ad60677535d82b9ab43b346e707f1a6af91b9f39c153b05954c2f87783ece425189e1166bf342f61276cc80e57faf4721201a40265, 0x8e751130b80ae54695aea7ea941d0f1c88027d64dc323e077fbbcc7844734f6c2537948baab103f6c9560db9d12ada3f73986e0b6dd1db75f39f19c3ab9d1cfd7995d2827145d0183a906cfe283050a138f5987e93c62ca6b3c50a929a9c28d8b81982f87d89d706b9d2b9f70b6658e721f12d0324a7fbf76b20bd13fe2b0d240f0df065250082bee7817506718f847dce15dad8315fb57c27e7d8b23f4b408b60ffb32be2caea3acbc40a0b32d0acfb9309cf685d3d3ea84d619a8790f7ca3793100850e2fe8b204df5d0330e6481abd7e5cc9e695826047a7779be189c1b8c59d76363c825cec010315, 0x13e89f833aae686009009eee44464aba3d293acded839c11efe135308550a5192a23fed001aca0f05097113043369d4015f0576a194f645beb489d8c1f5230d88b801601148f86424d7b884010ba64522fcc63998263b9308905f5f796dba1749deb3f788e6903fcdb8de3fe4336d03596a61185f7170ea5e28e26542e24daafee7688d5af44fb1ed2e52997316ed138a11502715f37bd3bac195b780fb66e4bfce2b8fdcf630515b07da9100846e63f41b616a24540a61ed9f0690eaf8b5ba489e726f16550bb1f60bf7f752c113cb35a436a349d4ac900c42316b1d600a81d35b78b168390af0b6c3f9420bca21a0d5cecb4b8225c757af44e2d721c05fd44b9cf66caeb15e9a019388d84ffbacf1ab379e96832b8edf46a9da8e324489efd337f504c1a2139696f562fc74a41be05778ab162fed560617be762c27fbb3b01faef320f8787cdea62a9ffbd9c61152a87e884b0cc48b845d6886636cd06e235f1c7f769e3c4f85bc4f05c60bee43114ffdc3fc71c10a12ff70eb57c69440840da5b0a344e094160c1126f51064e06292df4f854256cf4f65a91a61b9cbdfb0129c078f2b7097c19d366a97bae89442ff3320d24d6938b6345540403c9eed9fe952c2063e22cc35f8f1801f853d7ebc7a93b32e19ed4bae9caeba615900a6dcce38349223129236bc8665f5fd1eca6ff29fcbda699676fc3d5a1e724b4ebd9a16c8056f818c22f4866bc246a866d0d2aa81ee93682d3b133a6ae46573b922b82a9cc5b87b1c776f36f7d8723b52a948ad3e3caba00cc5f27ba2c23a036b9f5101c50bae4f66753c9031a6a2c1ba2da563c6d61867ec2f1bea2b49138d17edefe15483cdf0659f87baea94e60c1cee0be049db513a5803d639bfc8ee1167fc1231b9d1184048c2cf29257aab44f0785ed9a71cc1882315804e41df5e8a72e3fe2db399ccae5ce69a47a0c696936975687beb6682a4162e69804c2dd617f814dd071ca2ec677d101dece6bd7e90aeb2bcefd19f46555a86c74b636c2937c5cdca69c2c3756a463492269bb71d1ae2f27684a8ccde01b2c1bf35445ae241303e0e6272ca2a9c612db78d7003272169357e01c6d0c4920b7f6df2bdf91750318e1ff3df039925b21b9262c9cc1d327f0128cd5f3de86b8c03e66c7a0398781a895bcdd4f7584fb075f3f0a72617b85af853672274d50ebe848c43ab01613a514e1f5ced979c6dcb2c86737834718352c825d77513b25e9cae9af93ba7a332db8f61d2d6b10fa6adad8af1902e087191c4d25a24623880f882229bab6b5b9782bed95e61db9a069ab12cb708c9a0b474f9c135e67890c2e47a9d0b979bd02a3ada2ca8fc2236519a68258bc16a2e14fca1fcc637a12cf7056b6bfef58ced0cfe14fb99caa37b3163ffca2fe354c95a6bc12236a03b6bb1bbad4a7d5afbac55a5778ab61201ad8f69ae3360a26953b7740a1af10d71b1ee7c6acc8c7639b9404e4581a78a8af1ba8a02798568926e54071ab1c20e4aa79b6a8a5361143c11bd37c8f5ba78295ecbff5f2c50976bd08fcbbcfe94aa63a1d973144d6d53925bfbd7275d464bd6fd1ddea6929dd1279d9d78277a154878293722fb4c24a567babb945ae92c56e21d1fb49e28c18d1119547b0984b5abf369bfb19ce0c98d20f1b33d1b1c33a1b7562ea8decf48c175339ec776664357d849f388b34484a078a4331dcd4a86decf163235b14ac11dcf73b9e2726ca7084e59ac31f69f160646a1bc62169734a2feed95f9d810678b438aa7b8f58865e49ff99ad4bf1e78d8dcd5fab5ecb70a1add49fbc4ce06e34d1bc0002e130f6815122aaa86163d493cef0d53cd75b4557bb70bd863a4149d5639067bce400b66dd65b82b7cb452e55982320ffc4d48622dd0d92193c52c822bf01e9f2a39bd948e1f5e771a4b2541839b2fc9afa9935eb036d75aa319c5cc281963f787199d32573c7d6bdc7fc36c643ce90246bd7cbe46bbb2281699dff34e2052a351215021a2bbc2d583b741bd22a079afbc612a18abf21cb42f40efbab7caec6f7d463b6baccce69ef48f6cd8fc40c13921625a5dc63fe5d2d1b7ae899d4a14099746978fc82cb266a2cd41d97e35d0b52, 0x2d2ba12c3216c771a6f44d945a49de63b3c78fa0c9fd1c4a1ca0d2135ab4255706d45d7e5e8ede6040b4b2798e7a23cba9869d9b3dd996402ce142c4c2cc1c79de64f2df8230912dc63eaecf730e031ea0ffd8b9d9443b620ef9c84206fa9eddb27b65c50a9037a2295aa1b65c13a03ddee7e72b8efb190898da086036c0804e0a572ffc1d439b42ce98a1d8fb1492ed236d47d86d2b0cae7f33f31e441b3a5665610b2e61947e7119224d1610dd77a8b4bb7b3925b04eada65e245f6befa87a19a7b50930d0c148311e584c594b996dfddb58e2cefdb2e9dc2997f9b6fe0201ece847f0b8757003fc1969acf54c22fa43fc29746f8d2b1bd496f53d66be7ff644daf243c64cf81a45c0bf01b993f5f7393a2ae0938ca0eaf4873186d86521bd865c003419954f8e69c062c488bff3a9fa847f9d86ccb84391765d671639518d4cea2e887377ec9eb7ddcad2168bfeb485f729c9f5e009970fa6f0299963601430cd286648e6d71e62421b30c97f9c028baae033a0e34f3c319912605906e804302c5743190e22790b9a75ffbe531e0fd58d30f44312c1eda10d757f54a3d4134e4296234f058a5af23603f22696d90b6bca36386bf08a9d9051ab67a02bbe33d7544586b87140209a4b225f4fb69cb7cb1292a8a302c14e30c536b949a0333c185c4fb630d883b11741a002e959a3eb53839ba8cc2dec6b6c61ca7d80a4d345fefe5912cc9338f306d904de4ae1990a4b8a676aecb6e01ac99ca86b095cd38f4d34b5eeb2de5b1a0a96e0ebe0f089b7410644, 0x4735978e7a43d514f03280b1dd13b5a5f9b7694f78185069b73563486e8a32e7388aa56ce8ee58a3bfbadc9507dedece70eac3b3caac610b5d04c03ea6cc6fbc666b93808c8ec8f689d7ea7b3db7fba69e5490c09d525dbcd2e893d46d08fd576745e5bdedffeb1f5aa8ff3cd2a71ebc1719f8ec5ec9832378d5e9d72f968ebe5966ce23b322ddd943163da5b400b1c28c11ebef0414e765352359fea5980aec8bf80986fa36daf62f021d2be9be332e0c713594c45160003b83d361218bbcbd57b740c5adff4c6a3966dae0d926637ce5444face30877948c99ef80547c23fa6330de901b7cc0d84f2f0b7634ce9ac4066898d4bd4886948b8817bdf079189cd76ab622c4f61c5ccd303d9574df2e9d536f0dfca04ab283475b5940c697b93f4ea28a25ec5f725f02ce3e3590ae3c9f4eeda1fb0dadef57e5a627b2a337b6fbbecf1dc763fd365cad60b50f0a63b7e4a54ba83a8fdc885f14f627c525481c2189e2cfbff7bb335b2985dedf6c5733b4f06b45cb9effb862eea483956b8d14434d1260466e5b6c84af226a435a9bde424721b311b6f612ce145196e3c4092e08957122038bcfc14ec5b079068665dea0d2e157052497a2a4ff8d113e6aab5d9d1facb465b22c5a643a8eb4bfb22a0aeac35552a7d6efe89580be25161dbf1319144c9ce597ad9e05b37a18a72ee6d2b6bd583e17884ee7000dfcadb5c24ade22c0db49ece1967f608d08cddf97d859b28c950933f0e55523d5b2f3eae65d3aa98f61f21fb617f0a5bff58f12a34cd18c8b52298dab9f4cdc6de9806cc1fc16cf1ea975575f55aabf29681860d77584671a5ce31c8a233d2714ae673155448d80c55de5461a8b9c84b6203b2f0c78c0b8a36cfe29210c3789bc3676fc0839e6bb615267ca81a5337ed5ee6899b52b288be23bce190676f29f1a8c4c33b0a14dbf1009620ec39dc369fada37480f86f15d2b66c44e771ce5c664aea4d24589197e6809e183494ab81f9949417aa47cd158ffae3bea42d82b34c1c7145358c74e47f6f562748aeda2dc7a2aa3510d4efc109e8d100ff50dea9183ea7ef1294006d3907e3b0e394f4d4a5fc371b475020589b0558df9e6c5dc8c7aafe87e25361e7867674359a1637c8a9b43c1c00daaa7b8e56539530f9f5333ac0b779723d2ac522f4354fcdc02b0e373d7fe2b7c880002bbdd961885fa5c6231584da53af4ba3577b2cf9a359b4c927bcb0bdf9d69813712984d210b2c69e3d39f8881b40236390abdd1b4f218fc25acaf5c660d6b571079c19a68092ed750c09fd422ab19bd65f42f031b572b8e74e59229648ab6d66908789ee059cfff3b98faeab1eaa19891224c4681dfca98193fdca956690ca7f6ffef39319ad737fc687ac87a6a193aac4fc465591cbf2738efe23b47740ba317d5fb39a3ff012d5539d74dff0ea7a072c5571da7122969e70240f9d31d48ad4279f920463fdaefa3c727053ed61d9b437a2ea286d4b9662ad55ac815a325aae6a9bc321d60ec5649e839038c3b712cf6c263297bb1f738fa1ee83e653959f7f7974f70a814abfcfbdeb25d7bf515855ae5133d9107542b050589d21699742a44694dddc2942d6f5e43aed5875edac19d4e125bd7238b68b05a4c86fbc0aa627007988c694df2dd66991d6849078116980c3285462a47ed3be30872e29e1e647b708186d08f237f844919566de781a1ece4f82770c091f921ea37b89d18bdcd6b68723aab1df13795158ccd7494c12852f6b800114fe9aacdb8adcaea295df71ac275067efd4245d771bec90a1d89aa8d3078c8785320f10a13c10af00ea324ec24b4cf5948d770c9a2147afb61e4a14bf6e89ae4f4e6b76dfb0ed2a849eb435f952b2665881d213f4b66f865b33f0a71be95c4f48ec2c7b98a50c7f3eaa90f86a2d41a34900d426dc7f528526a74b79bad44156cb96b8216aa52a5ef31be5e54db5d918b680801dddd2585301947d5aa307ad30888d40acc9f707e5e33c4ba5bb342cefbe3766ca7e572f1ec2a688545cd8c197894a1262ceb17f4bbad21514d241db1be4a03cc288f10fe6d67a181f74803e59f3daad5619e0311fe5d2ed2f54ae25caf2bd9c331dae4bf3399edc9d7762ec5e8eca78c9874bbe6e6d3e6e20c2d0c5dfd8b5dbecf4e02c05bc23f57a2a8a28110cf268246e01688787d6fa4ecf446844ac6eced2099e95b10f2cd76ba4bdbdcf1d3cf5f7435e4fab1def27f651ca9c4a38534e8bfce80eeac0789e801f78880975bd6ea966bb8f3010f02309a3df3aaebc70304dfbc9a0fe23f157d243bf38d6eefb6459c52777cc21c6d01197b91c2bc789f59bdb72804f39092bcbbeed6c191eff4f911d62418672c8212ef3c6b4cd19714cf5dd69df7d55801ec99ff0025d372c438493016ec0ca44be842966d40920807336511024cc5da3f249154c6b39a3e81b691d66165c99edd1528f5d1b476b27e494c51b54cc5eecb6ead7379af9e4621f45400c161f9fdf2af8eaf2560f5757bdff33a226625c46d1fd8289865e53e81f7bca2c5ef5e0ec134ae2c63ad0c336227081703febea154a7d9425dbd782fa495eb183601ae799547a51395f9cb4872bafd27a336690c9ea66996e327e15b79bf47796952c6f42ebb1403ad0ce9adf5a67c4acba214138e391c33785b5ec8fd78085b53e4f957d5070372ad8c39abf98b4fb2e343b93cee353d70e784083f238c531ab8f9f49e9fc07d70436d97db0b4685608d20bac26b7875c4cd43301320287f890daa7bececaa473f6dcc77d10f54ce0048942b7913e0e7bf85537831a6c3f97f81de38b27539ad09b4888add3b627b9a7b22aa97480a2ad86a9f3f67a77ee6201ece25f55c210c781eafc729076b8d3dbc0e495498bff6e6c0c4d388c2708a5c901b2321a0dc5a3947b4ccdc77bbaa2376b2eead2babacb9a6c0fdb9aea10f557fde3567adaa0a037ab9556fa6aceb4027b9280ff1d795ecdf0879e04c4045ed7bedc410939f7cd418a8352bcdd552b3104e4e4c71b6015cc8767989dc787c78496397e9c9e601f008a435d879c7af24c11694729c6ffe19bb070098da59b0f2bcb146132e0715dcf06906727f43a74cf6bb11eadabc83fc6b55674481372aebde71a3552f0ead900fdac94a8ec75c4665cbaa42789487922c93cda55ac88c0c5b781c383b8343949dbf70a15e66439eb8bd5489fbca5b469a3fc209e081d4c0376b38cf19b7651c3fe7099021a1db627ec6fdbb122679ab94e755bf22b5e270e825735082a95c5e3a39ed8c822c5931b8b0cfffb902ec88fb8fd3e8b9dc2e55ebaf94d15fdbcf90747f5697a1fde263b466d886aa73d122190bcc0625909d3fc4b13d1ac981d7a11ffe6ffb23f0d064f4d66110ea38d7a44e5b34dfef1b58dbf1963258f5ab02071e30d7ead07c72b770f432cee8087eac38be0444e5d73eca9c6a3721571c0ab1e488d0319bf7026c0ae73c427c438c59528d77829053bc67fdc5e4251ca3546488a0d8d2c588dd0d5294e5f337c19712e7021440a3cacda5b844c2ba1df750587346314d7be1f0703b7f0aaeee6828593fbf9fa5a86eb4daca16e6bf3a67c13e1d263284b2eb6b6703bd06059dedd8aa1780c89d59e667ec6800c2f1791, 0x5fbfea9a4ca58e2b60a3ee001bb025737c1e17e726c11f6f3dc9f5f501a0798eddbc149e07b674f4c063ced8f8277f9b90d605ed6c6c3205f2fa92e2da15a010115, 0x564f534078fd120a92a1decdec4d3d4cafcb097c0086bbc7bd4777d78e60f6e9b961eb75f34aa11a721babc8b0cb2ea0a2c82f8021850c33cee9353894a8dfa8df3d4220f68d358c788da0e13dbd648f7eb0007b5b7756e61a65e1e8e7e008f158db1fe709b308d121936c776f5cb0261b60b2d19b902ea6cf5df9f525e04deecd8fd2e9c54b5ac3a1646b31d335a010255, 0x1270937025a4ff16267a82524fd9727b6c30ed28fbda5477c2f7efe2c8d4319d83a39e982878d67040cafed4d19d3ceada00bceaf6c4acd4745a1850e0657e1528b05a66207ccd3ad03c6907fcff4e0a8b29c3a3d4f9ea3569d4c57dd4cb2e04f5e796d75258df78cb49eae9681b8d2f7622b23b9ceaf5d930b947e64f96847a3f22e0531eb0a2a6a2e44419f4b03020b22d58696888de12c1b9f8f1a19f9364668c3c23ad6a3bc86154ec2a926e3fe6ef2261316a8d59b0d742e095594fe4f1c176c620efb09de4068b52149c8c266022a2f17b792860c1bfb7535c70259ef68d0df448ef7a540ae2e498d195529aabfb9e92304773fefb242bdf51874a88024c642ccbaa02882e28f1059127dc0ebe9d7096d25deca1e730395e0398c23899dbdb9e09d75ef75d11bc2c21be251c7d8c6b54face0762a7c44e4b0ea95203518157f9ef563aa7f8c422a57e8bbf5bbc824d5f0b3e64174fedfea37ff4c74f16943694372599ae2e783bcb3c99bb52ceabd3fcb2e16dea2cdc5f321d2e8145c0936350d1d4ca12fd9c3e25d60444db8e84c4e6ba235208db9352b83fa28eaaac33b8fceccd4fef254963fa5fe903f3df88123d34cb32700a1716c5637400b4702a70d3cbcc68f52c4fd450ca2d254c8f9fc399fc781747c248de7a724483aae9317a984c284263b1e8b715aa192093138ec2f215f853239506f3e76057296e5b2c23baec521882b565cf64c434046ba37ff5c4b235ca543e4b9af663a1feb453fc45908e781bbc16eca7919afd518fca7d79aaedd455079f2b73d8c8e86955caf564d0e5acd4b710bcd629f9fc4d2e5ac4d2be4e7e0b8fc2a436f94dd2cd40a19a9ea7c0321348630ca83deed7a2ab6e497551d911703ad0a04ddd8ed3db3353802d77c6d38bae5813571136de841cfa4b3d2839b707017cf804e413c1e8876782d05e7ed2ad1d8b5b00237dcc74d00f1a683ed5c94d3f2538a906850c544412fce8b6b614d5250abe4ad87405713d0ccaeb4f1570bf2, 0x442a3673527f821f13ad25f36e0da4ec05b74a67a2d2b9449b7d32f7ab47bbc9fd8b4b5940d22829b0ddb9aebb4ebce2772e7929bf5f6a05f193f37148fb0f88aaa42f7fa80dd1a4cb52e35ac730b7f08824e5494ce7b00263a5204ebf8524d04c01eda361dfcabbec4a2f56d83a0890283, 0x7bdc6d0ef3ff2cc514124da19089436fae2849f2898f22bb35e9e65d69a27d39742692999c51bd33941db8c778a3e956fd0e04c44e8531affe8fa83be899a7a39fcce9e0b02b337dfbee8b89b07a916cf508621ddd7dd83c0794e3ac8143b847242266c4a7d54c43b830d3d49fcbabddcd165c4c010274, 0xbac2372ec9d1eed94a2ae96c8b430fd5d12a75155bd041f618626b65960a8c75040af8116db0ab62fc7174c55b43bf94d8e7813218b00cfc36d833ac88c0bf585bc56999ad923d940c3ad187b58a629ade8d26dab0049ec628ea1c4cc37106e85c33fe7d45e4c47d51bec01cec37fa1210de72c2fbd8e1f6d1f582aecfba2de161b2ba14cd6383e2756f44fd6d247b5886db545aad315681308b0fcd4c0d2d4c7ba572c978c8e21fad2e371eb7bfdd06e95c234a729a10334916478c0b3f678b8d7a8b1f2003151d4690e651ad7069533d98fc06d75e77b1629909449c2b41a519542086d9e1fd94e110c9873ea10f6038b6491395aa61d6955760e4d000aa6fe4beb9c81a4d66fe41fc8de9ef78effc55b968ba7b06a5cf7974a1e8f92492f337de120953f57107257deffa05591f145b970839b0665c100ae0dea56e9d383707ea7f26fce6059ab067b13e3ff89d2d5f028255cb7408aa69babf6e3d0791f09e50f76edde6b8590220e3f5ea11d9d462cc7e2fe392eda4976980eab4b21d29bb2ba2ad1506531d42bc5346db90a5843b81daec0a872e9afdc9d231eff033fcf63ccdd8cd7444a4731f6f4149ac97db0c1dc415cc6cb261514329abd34bb4c57bc2e2afdc9ec23c3bfee707e3e4ae2cc3066987b0bd50bb4396ccdad787e0989b9bf43614a9a9634b36e8343d0a2acfc668140c6bb6c7a9a79983b0a7f9651002ae18a27de02f8a02ebc2004ea0e34eae61b85b1e3a21de0eb4491207f63efe6500c328444f84c8321de165013b0c4ea23dcd7eeddc85d9f12dd50c982e06861ebbf09f0737e51d62238612636411e38f3050d799439fa8828c31f63c46a67df8f046d561cc776ed1c201118d67613ea88467044d50de9d3858d48c37be4c33ec160840954461966084bf41909e8935cf1338a121cf7cbd158a5645f50de9d3c25b4ec8caf561dc66cce654d2024c5e33b6b478b9c90e0a541ad3680b4d50d3f1dab793c506234416bdd17eece08c7fb31c1bd1b15da439bea60bedea9356a6e85d28b6c0a4d65d20f7e17c90c97a686edffebd895f992664046c0c72081f5106c88ab97af7e671183081c3ab89109cd849cdb1d688dfac47a4dcabcc7103bfd1e809eeac45a26f25af5fb36974cc523de6f0a022a22f4ed85a7b9bfa8f46aca1c348c855f7149fd1fa0f8c2b24d4e73a4264a07e81699720afdd45bd69c5f869348eeeec85c1d986047e1c058118913dbba288c12d3fd99fd12e9ac47c7839ad88dd1b946b73dfdb4aeff7afe6a35d34099c0582a8956ffa4ca89609e54f363d48e52c2eb1de6af0d3745592ab68b518efd6e7029f3fd60fe9fdcf1509e4431fe97b619744543640b0db3614afc6e27092ae0495495c8e1d23ce71bf8a55b46d40e3fecfb02a22ff660c5a1498a9b0360b71d2fd8a043aca5bfd7aedc5a54be94f4d70a73b42f9e1b613278d6469d2f7b5f228092f25191c61dd1ca6b5f244bca6f7f6f041f60c9b03389aff26077c8679e9502d82167df34e6292adee20c0580a7788a235d938bc05fbb2b271ae2ba6d28c5e41a933fe9cc1115a9cd4896b5ff9ac149cc08434b1645c7c0fb2eb6ba7f9207987dcd2620b24bd90b616c21013edef4f83401bba510746e4c0a08d252b4b4a4ebd60af7ad7cc7303f4f2db4f6d74f7cd972d68540c7d67ecf7fdef5a4b9bf141bbede1da9ac674473f6fe298bf74eb14a90f9e1acdc9f265f5184fd84d75aa2a320f6e839487385dcd0f3ad8ccd6851f715dc13a75cc537e4cc990f059d4c8e5c0dc01e6585ca283dc0dd3cdff09d94f0f1b5a7918719da4c2dbb8964177a6445a9f93c307645cec04eaa4a745f28bf82f0a4c1100afd7d41a3ab3370306b2e68e9e12f4e3fcf371c68a4061b764e27c6a37eda57be296e67cea5f324f66ec3c1ee49d84b0defb785487a3c427ee86253cec2653ee2f7efaa3bebf178c4d4f98214ca4077921723003a3bd0d73239e4386ed778ab000db8db23dfdf9616120050360c932efd0440b274bc451436dad004e0aba29e1c972810b9b9723d4204966c9216cac43ca8069b30cb2, 0x263ee116582d3361e8546b86d40920769546a23a49e2d720d5ade38a96206d30b887de01e7fca38913b386f393424eb49752a5b5d1363f9fa72a13f8aa03702e567cc6693a1a791c0e00d7, 0x51a292d1d67449d82bf5dbe2bb914d1e0e92a9ba8952ef8831159e602048a2757a38694a07640de5815d8027d23cf943d368eb083f30123, 0x10a7b33a9a233b893b65fb189e7fc15f2698247d250459586fed652c37b15de182c0abc484b4a1457e4ddd067ae39360ca615583fc6c57a6ef0137bcec6a48d7ec3a6365d563288315afce68ff20303723d3db86c5a066445ace61010204, 0x7488898d5a2ec47aaea35f006af36031e57955ae1ac3bf431c1680ea10660c80d065c759d1e06c16d2a87ca5732293cf4de17ac1c80a3b46f86163f03a2fd8439a6686aa132e2c3ebca7f00564ab3fc213ca8363880ae3fcd19b0b969cb721268c1bb6a454f29b721bf47d1df64e904ddf1cc8a4f4077ce9b973fad406e88a4a27954c06aa1b34e082082439cc5604ea59254c3514c87e640da382d864e4130d33d569caae9a2edaa44c7e1fb55b732b80556389313e1e0f6228d61a3fcfff54972df601f739e89b85417fd61461cd374cc2cc3186f3a1abb3b124feb41bfd0de37565554b254ace1c26da68ca0754e7a45a747be64d39eb485a879d1acf7a1284f3f94f31a25dbe36a2507b46679814a4b035b590add54366755005564fc413fbaaa9390d96fb53aea888fc60ff4d2c54716f504713fc003b7c8d2de3993320d9043b54b7eef984532a78517898c55a9c6edfc39ce1673a61867605fc499a12d4ee5cbfc878e2b1455b983570a18beee96fff909aa6824c2cf08b93812db1f5f6a0b190c1dddd2c89487c6e816c4f7bd3c6fc8a7b7a9fdfdb7f4f7c8c38cf2731ca87dc1d8fb1a6b9e744a4b69cc9cb48840fd14065a83ec295e4b09c3e7e315bea6db5d4823537edf5b39c9e3a85211277debb162010599b3b1ce8c01a464bb79825758d499870b0db552a91b9ff8727f464fb9799278af96d3c5bfd627b6b36ae6668f3b0475131cfe6228f437f4cd0c475a868dddc92acf28773162b0161098eb3a425f363caf928c2c041a13c72b67cce78318ebdcda01689cabd4de1d8049db790fe2188194288132708138f2b08adcc7af53aeaa968518a656b2ffc578ae8ab8b29976a53d7ab79be7f33b982e08927b0965941c82253ec9d744ff442fa59896da9725e656b04c6dfda6f346fa44a63df5af022c35701f72d5a5249fec44f8a5ab41108f00b1c55d28a8b101f1b79e6debb8f471ed09a56683bc482a1aba3dede5fcec9fc33056bed670e067f3e10e8025fea29a46a17a4413714a41e7d680f5f32a6da1b765ffc2e4d893d7acf86990c485efbeb57d8b7ffe9a7100f8fd52c7d685b4a39d1178328b21b12e48fa172362ac9fd7b13ba9a456c0bf84b2fb6e4303b728117028deafe626f0c8a8ea1ca381acb5e357ee074c925691570ec3c75a8ab0a14f9632dce23043f29c7ac554f83c1851d2f6721794f57798c8abb2f71520fec181cc8a26f42910efb18ecd641c54d3b1a80b9de1a0ccd2f72a48837e2f2a4bff87d1e8ed8deb814085f03bda7cb24d2cd9807b604fbc69d60f862ac1e55644cce45937f690fa0684e6abd745bdc4486470f7a75b43487f6a7ad67470955e28e77afa9a9afe7c64aca6998982b7fb031cc14d39ffcdd6fc4346b8eb3854cf35794f2e438192c1e56fd7dc4f85f4b2005a40edb8a1e1a5067ea52ea22b288a39b9feb290eb202b6eef7d338fbb498e0464bc2b1759bce5b9ffcb6146f29288a1ea4f0d8b519669540cb81cc8f982456344b0e042abd6a10f5020b3a623aca8b81be3271be667fba74f14e20ef07f40c3226aa7277b29b5f539213974bd00ee60354677c813f5e46c21a52ae307d3639d71bc9bb8fec9d2de5a168d59ef83277a919bd24e1c8084dcb0b7f1809e137ef93c2bece36a89a455135d6f0fadb51f9a2575c445bc7f84084c28525034ca366e51f719849ee42438e30761f51cbf8a0242e4d8c34cc1ac7519f753aa4303273b27f63a7767047d03332a926e376d0830b6336f179cf16e2add52be46dec18ae2c1432dd1a6bc5f4161b683a90903073dd1cca403de21ff1956e3085faab4696c4cc440783daae8caacfb4b9b8c0fdea8343d8e0e670763f3de84a00844b626db06622257608d9b98d6253541609e91ff878f8c8e3ab5e61d6270ca22d35afcbb171e3ee309d7003a254cf8c6a209dcdd00750f31a2c8e16cbce08150b90a8dc0a3b7c700dc38c8a170fea464f30a6c08797ab752278826c2d51f67a17cb35cca4ceb58576e00fbc4b28eaf0fd1a819563b218219179d17f4ad26f17e8ccebd4b01aaed8fa63cbc6d5c156a17505bc5dfacf92fe5c2ede5688a4244e78afd81ec87adaf1f2e28b0716f72a319fe78148c670c605849192d96fbb7ba91046b43674130a90c5a5d7465fbb08a8f617299a75cf5caa21592425847e55e71c383d4d5f34cc84165ed69f13949d3e88ae4e1a3ee131c5127254d7d9d495601e1ae42186a9fbae91f67bfd58b4615993f04a9ef6cd68b078f815a278b1dd63e9544925a36b7da0ca259c38ca2d32d186312eeea2d85f71806b64af1d6c085ff44b582ebc51a73e809f0badf4ca66754d9aa9ad38bf304181fa9b5569ed0916bf5dbe8186c3c0505454030a4de0bad4b6005879371a57d85ddb7482d9184d42007e17c91c60992065654e96a3b735c1bf5479b95c98c787ccb7ce1b52e8c04c9c23086fbad29dc68cbe7b06d1d9f7399fca7a9f955bcdf0712c7c41cdfb74cd0cc62b5528b7370b0f6609a2a255c4a8542845a3c18103fabd979b0f18545b7f3d131ad05b4b666c9a10b7a1f1265f93482902fed05fcccae1baec32154928f88197c96913d26b3d4f5638e72f0a7d862e2a2ace5ae91df47006b945fb3ebde859a2b0b55233355d90972840041020e9de98b12bce0ca8ea81bcf47d94778d76967d981a2c7879182239977b5d2b7dc59520d0e983b9fcf14ba861dc970ba2277df6b4bfee98346e6c2354549cecbc017259f78da39c5f43c3a73729900f0eaea590de39b63ed11d2a175b846760615177c7efda3764cdd542ba22f583078c75d12c237b4605c797959ce734bef7a73b7072bb7c49f324886717296b058cfeadf482eba25d276acc40918f12b39a6424bb45606dae0a007b5d2ee65ed5af867549975b4a8bbbae35b8d3f63e33cf99af15a0d32a816e668fa2165e4b3c80afa246116de3681b943f1a37b47fe48b2e699be7cc737e397e851501465c6b96c09258f6b2e55f68e3be5235b674854391a71d68bfba904ed64901745a5a7fd0a9b4e12c893c662e45834d2959b05c67b90c9496792255113d86507b112dc5f01e8ef72a27df02c287bdb4d682c5ed7c708bf7414e5e3e1aaa9519638b0899248bf0aef8d687ef3d30bb074fd13231c2a3621d276145d7dd3e82ca0c60463596efe26afffd8b94649f938a7de5078c31ec7d009ea36db9b4698fcb59cd196b1313dec5b8ec997e1ac5166f9629ff31b4d04790b503f2144bd716de722316586d9bcfcd1ae3e3d4fd6cd43352e1a3a6fa3ad15fa91b20120101a09f3786e59bed1c8d17833b93acd75497f0202095a342ba6f9a55c5a4fdc1167587444569f9375321538e935be1c5618eb477f1b1a1b86b2ea4a80d87d1644342102cb2ce1fd648ea7053a9a273bc6778fa7ebe0b6e38d05e0518ecb343c46e002e439f0d92, 0x3820d3b66eab0a0eac7addcbb6f2552f552c945c685dcd1db09baf1418128e376574dd4c2bc84b0ca45e1ffc952cab5139de98331c28220e01622e25d71fc7d5922635383fb4d75f2d2b408726569fd90f8e00ccc9ced735c2f724839575585b64f595b46f7136cbbd5bccf28f1e1611c917912c38d339aa4af4f52dcefcb0ebf13cca68743f28f93e5896f3a036773556eceb69c54c9c931dbbc674e3d96a164f18ca3cc7dca53700330a29558ddc203d05e9cd2ec01df123fa7653bf945ff470df32a3e7905c23d2eeb7dbb0a9157ef89a9d4157d8dca65880d5a11e50f8300f6c776033a3be7c3bd999add1bbc7ca978ca47e32014bf5ca5436ecc2721f3eeb5cd7a37631bc46e383ff7594551c8758109c01f32d923bb6694d7913f764aed670d0accf5ab694f8846bb895d5472ce1f615bebc2a9257a53e0f5700f51fce4374ae243286310b7c9ceb0d2a9eb6e41ad9c9d7f3d4baf344e243ad46f35245b79adf3fe9352da79c37ce1aad32d7d3dfe778275e6de20caece289f11c016ed295e4e0ea8ddfe26b214f0a79c5d5bcb2b902ca1914955e835a7d018e8baa304c5ea198462b00b2231c135a6304a008611516fb27c438b5e0da384570ac98dfa281680a7c82c9271ccb671607994246d870c7f69d735d75f638aa7e3de8a5b7dcc90be07eb92ebeff782b181067d754b9c60353875bcb138d40142406402a829bcdf64f478c9e7372b97556d4a07d197e363d17dc5d0733580e0122ed1346a630949574304b29fd8e572724a3b0046c14401a31b800449023333340477e0e9431b7edcca805b881b0dce6f6ed6eefdf0dd046723678e0a1a7c5299f4fa432631d50ea9c9d8220a3f9af7a51ad69b852e904bfa37f70ae1b98074be555ee6fbc8f610c3b64999ac05b672db4fab286a60814717e753adaa7d4556e2ddfb505986e5d6831d5985de28921097237255e568d7d537bde1dead22c06e449f012eb5646bf0af3437107ce427ef82f6f7ba0cc53e111737e41f52003b5d05b9758a89447b0f1a630a240b2923fb0fdcdb2584d911c1d3fd309773016645231c609dfc5f87c43429aea411a88b3556f52309853f59db91c92ce7e81e66fb96bffdae47b1f3ac9c06ef7aee0a124a886115321598316937bf394c9bf11753e8925607a46e12d066d5817f5228ef4a714d61c31fd6acd55194e3ecbdb6d8ef5f8d437710f64a9982ce4dc2d3b2c893a51de503f36d0a55d7ca03aa7fe23065e0ab864dcafa648806e1a12afca557337fa8e10db637c70e52c83e13028f27b3d24335cec3999b23926ec98b0a5eb235442d668930c1b608c1f737808f5ec394fb8defc50375593c15ec29f8a7be0658ca5cae0930b2039947fdb67175e547a1c07feb6fd341eb8928fbfc1fa6fbb345ff0043e71dc8757abfd25d62bbcc310e44dd754214653f8b2a4a2d4f1930ddf31a9ae979e29555d7570cdb3a02c14a6feaac26d3f33b4556612788dfa5b67bc0265e315cfdb76c99b6e6cd99795cf38367fd82081d145fd41840ba149776540ff975be3c38beefbe345a3e567df95796f7774dab9c04be2cd226af62cac11540fcebc3ee727081f231505bea0cea388ada8afbe1beef52a73721469a54976fa75fb2de6757385e23c1ea288431a090856b61475c2a13ffc6d3d824b1518da64051a4670df20a1e6874993c7a0a582821790e3600f22efde66ba9b27dc59c3876e81f15b2ebf5feb40f5cc45addd76a4b0d274cdde82e4b3a865c53ce07f3abc62d6692eadb7a0207ca00ce76971a0b06c6b5ce7be97c3767552b4aa077cc9b5e7bf50ed8d6593c088f6e83d2521f3c96b35487393d624eb0716116229a72a8b5b9f3771e2911686559197b8fe97c00e87d24f3048fb8ee98784cf90a110afb8adf98ce70e2b7b04a24a237e9ec7f56d8cc5011fe87ca528baa3a21f53526a2f7b9266db72268128ee651a862d808aa6520127b178c29e2d6df0ab013485c2df760ab6aa2ef3f176f658164a80dbaa35cdd4035ab18746980090761bc6e042639d0a983ddfc6c9b02215cfbfdc1170a2a5ff7a91eb9a7157b2a7fc12c0695c070d7b7ebb0866e2b2074c062d331a0ddcaf94db786483d7521ea5baa8a1c239b3878a61f3b7a8b7cc0ccc58d64c7adcc0f06c0390d80d6cafbd6ac707503f8b36b671762c05fc8b1ae52aa92e8d8b1a9a5db06972dea931f99e3a035c0c23f45270c372a9eea9fac1231b5411ce935c96b1b9f876f1f4133d99a4ada7e44ee08bc8d2d29a7c58654626abf18cc7e121057728c58dd7e162ddfc8a23f840315e8110da393f1f5c47e63336a0fd862fe3cc63e9314e8a041986aec59f21d1d9cbaad2252a95bf14761aee9e9ba1230918dc61e449827814dbcf34ed150c8271df90aee5fc15993c737a942d9142fd1ebbbe56705b9f75c715e2d90df6da828056a68f74d592aa7597a25c5bffbd31a9da05dd083d2dc349fcbe97cb386f710a3e55a9f32b3651d6957cc7c0c8eac82feb2a8c93afd22fed725745ed31dc279b99919f29e946ba7b63a8718f24cc0f3b774c6cf250f8539ca8cffbf0aaaec9f604038e0618bc16bf38e8fd6c4308824e14f906af86bd2221029391ed801b705a7272868b429c57d3c8b5715f48a24129a5fdacb886090564e387d29bd306b106dd687cb9ecdaf16ea0ece2e727b9a53f5c655a5b1966dbf10bfcd212d9c6ac2cd564a671dd3675031f7d75fd517e5838728b9a0ceecb4a785bbc0a3aaa9e61f57151a204268b63e0f43ee687a8553642bf584d56499257e4f3b85b566657d466f6d28219ecdbdcfcded6dd9258d2658cef99372e4c0901c283aa3255c78a68b51cb172db6c4c2fe6bed63bbef3020e4c63d64949045eb0f938e334abd202d705df60780af32bd8ca69d03ee6dfbff7f352fb05ae03ea3d6979db21e5f5b12036c997421d780e287351ae9b112f613f990d0cf56c1a54383a4fa4c9b66b309c4704cc616777582bd71bcabe9895117b4f472874454038601ea2d9de602010f89bb207288df174a01e61435348262675f366491525e2b97d1d9ea912b254993b5a820778dd58d28a4e60ebc95c7b94473a730aa02875af8fc11120d7d86ffc2b7bf3f72525610931de7a69c4257ca53b94386a02fdad3e485c04c55bd5b0307a47154853ebb572448e514a7c9534d5b1b570c45bd92a2ad242ec3f7b1ac51a8c560b943424609dbedf674ec884cd66bf2194e9d0d54cba10329c8c67de3684201641648e4b5610b566a21bb1851363de5c6e9366fa1ee04cd6d8fb0bd7b6cb7ad258027d02f762452d3c7d07e5604e1efda8933bf9f2e5881aeb7ca3e868179fe51b6df96c45254fbfd222214a005ed403d82171a1a46bd4e29ba830429c77718091042ea294a625cd0ff95c7189a7e28b6d057e7d531b28dc1396f0e116f36a39e4c213ae1ee2d2136a09e8ecd142fdbbf46ff370d5dbbee2dd5234355328f4f4dc8e4bae7a59931a8e75c55f0ca3fb8834a4c4bed5563a1ea03c0f0bc0cccd1b384bfe8c1047aefeab6b02b324362b9b05c0d702075f7904dcae256ef86f6e11aef9d07f342c804f831ff43e230bc69f06fec315bb7e4a563977a5febef07218c4831ed9480681d766bb8acb024367fdf083886e4614d286e46a5f1acd812fb52f58f8d809d915883bdb925c1bf4d36863abacccf7c372ec036b278f010d0dcf5785a85be276e1e25477e6f0d257357c899a6e7b083949b1d377617361ad648ccad214e14af20d2c27754a0a365c67543f4eb88b7dbfac9985e38371f9601033d46af630e823507b430a224042014f9e21e43ad2e544108481c5bfad03d705dfa0ec81d43f318a6490021062ee4109eff3e3eefaaf1eeb5d5420a83a73ad25a3c80500bbd71f01ab4c7c331f4892b7fd8a9306dded8ad0eefdcffe4237ec33ba347358f119c4817ec051dd006c4fcca16294569c4b281ddefaf606f50140bf9748720a21b19ea3d798516464f083083e2247c27e7b2edc63727e5e30ee27d4b71382c69e8e5414ff521a946a0f2c905e69c938fde4221f801fb1987379b9a41cdfe7c09b9da9ea30b905488bc0c959d4b7eee90c564124f255641a136ed96e6755d0df948d0911aeaa0ccf962624fe7dad4f789c4603440c246b56713c76e0461f25efa25cdf816e6f2a5abb7cb589f261a1f5594a74940cad964755773ff0328a31bf4ebb449caafc47092068c244d56fde3771f29ef09a45042f5c0d96b384f48797004502cbb28631222a8104c046cc8562c34618677346c796f09d2f7ae49661576283ba30bdad0d817e54dde783dfc01591c08f8062cfac157fa815e2f065bf9a736cd411494ee84e8f5a35458231d5755d8c1e3d11c9435d6d5eed34e8cd6480cb1b2aec9d81672ddc60f8136288bccaab6a79e3cd9ed88e9391dd1c79dbdf7f0a5df7b0e8ca8e5e248cc73c3dfba051f7248203edc81af9b13c74907cfd89443e85fbc3744068d12997e788e8cd026c0e24e14d8312a33ea14fa4057015eef91cc799b1c2d300ccd9c55bb5a447ec18c25d459d9ad95558bf5c2d6ee5d44c5e4eabc1b27057edc1d96e543dc0059f884fcd348b91162f93d4d6ee72872faf99657fad82c3c68cc177eff8c88cddaa14fd06054c9fdb08934f66aad633b66e20c78d35c4668765ad71520b521300b5943d7c1448c771b5f3b72264aa2c524d2d47eaef0a21fbf8a52e20b866bcf5e6897c95379ad1138ccf311dbf50cfd0538449898364512b2be026f7b2866e6d9ca592c295309a299285ad534925fa0833d70d393b4bcda6a802a9e25291ed96c792582c5668668ec9ba121ff90b172ab58224eee71fda372563f964af37e80ef604c33eced5d9b3e814309ed1b624d0b3c1a2610b99975009098a4d4a6489f9bfe11660dc5d80765468d8697ebf67d6054e325cfabe7a180a9db5f71f27bed4b74429c95fafcdcd04ba96135a77098dfd073181d943cf0c58a5ebc41c80d6079cf9cd37f6fafc7b955941364ef0b5c38cce147e91d5ec2f20ebf87e3b543c9e88274019c57e8b341c04340ad15f787b04c9698c6f007f556370209ed1f27d03ed226f1c23ae1b6a147bf88fc61662e83acc7a25e9078f5e68bae8315202133662078c1fad15c1d6cd63a27e996b3b08261eda5c45a0d85f56908a07d42274c136c6d4151a17430140b56fa0b45cdeec16b389a3500cccbe7e444c38a1459dd0d9dd1000bc2c5b8b97cdfd8ea3f61121daa5699d097890c0d16d3238c449044eba478bac60ed435bea4aa9ee8b815b7c0c21b610aa66c15f8718a040769f30fa72b79e244fa570ebd3b94f3c7a1c0121d108c033eb6c3b96ce84c4579e566d154122f842758fcfa77fbcd0648e50491750923fc7b6e552ef0083935d6cde0a2067dba1ec23cddf4ac38493cb2897b9a73b413328d24f664ed8de3779c4ff3a2a667b06e21205b386f8c0473b0178c8ab8b9674c1d4d4165959471bf1bf50da31a7ce423d16a079efd1919582878f1c858a9a4b7f1898a1998db8af3833294701cb2cf024620452698d9dd2842ddb69736b53053e72775624bb373ba0faf5682cc1675a59b4810ba477e91821fc00fd3f77e1116c1c07b7ef770ac3da4b2be591b95867bddffdb2ca4e7b7f7ffc0ae91fac2969b2c64b00380e21128a7f46a198a29605a8540ab7bdc63a4cfea1cde4e84cbf265eb3c852c5954ebf3c1cb0a5e1331e25bd754e77f07513833e2f3acfde693f12ba87d8b708849143cea32f64876a8b58e0fc30ff533f425e55c8dbd28843cff78bbd628297fc21157ea321fbaf42f76fa5ca11efed82cdbef9513bc42c49e78e8ffef115193d489b8972faa61bc978e456a80349aaab6f7d118066757b62ed27e3ca0cbe0ceaeb8f19984200ac4e6eedeb0c9792bfbfa074bff10b41e9744da983fa77faae54130eb323f8ec244bd153cbd777fc8880f364a80b202250481fb0c4e44349c29f35631b4033f7bdd27919060c092293b180a210655dbb33f2f5582edcba4e4b4a4dad1e927a41460e402b03ae913702e27666b3e4ee257c068849ba795783b3e225a5844a8aac18e41224c100722df2b68ec2c49864e5253fae060b17484928527b92db9f3c5feef9a4884478ee0899dbaffbe5cd7fe9029ccb50049c76642b16df7acd51b3d47673c91a17038e1348603ffa26581259d95c74768d3eb9aa89b5b72d1b6bdb29bb0a934b581d870f9c228ce727ce3800b2fb22b2fb4f95c1877e3a0e18ed5af4f3211f5477ee32e74309a739596a4fdf85cc423bdf0d9c966e100c5a21b796013ff14db78600edf92a3ac542d0f47897932958c2785e4134f4830e350a63a8bd24baaaa46e634f9675f13e7a0bd99f67b04dc6fc8bd591ea00567211d86daf1adb2edef6c62a568865c875e35b184b93ea1be0d3600ecd942d713463247b17bfae2b7b4414c4189645ff0ab8aaccfafd9fdc2754292fbde3267b96b1857322e71f7f426abe7fdb118d3846306b861c8456aa95abea9cba751f1c96f7403533be8add5e8a35c302c6c19be67490b41cdc380ff1ba3070bca5e61dcc263d9f0e07c39579f0b407f8216356d5e1c2426b0a5d997e42323243f6377c549bf190885749ede409074900b86030fb69ba64bfdfb25ebefcd6b17ab5b392cdbc0ad5b69aea2c5336c845be00726f42fe124d1acb4c57df777bbc4a0dd2ff1b7671c5d800debee36d5d07ff0c4a5c7ccdba629eadd14e73466b65251972260961b48d48d70492d9f3a79814a0421aa201e748bb658a44c3d764698c85632f1cdb807350138f1dcf1dc76c05ef09eec30c1434878dd8248b1b53f042e6c642bfff3cea362e03ff812844bb91cb4425cc3dbae88451a20c1984bf1d8d41bf601df386d0ceb2155fb1aad54760735e2fcf4737876a3adc2b3c030636fb999c26b7ac06563ea929db4bb35ff299b912f07555f80c4a2c5e55861c3956501ca431f82afdbafb251c2784e4be491b3cd847caaa723b06da579154dcd0127a11730c431059e9804249a66ad27b03c31392f9b479d382bd44686cc507c033102ccbe0c796f1c5921953e6965ba81c5e78c470fc056e20bcf715acc26c852eb2d3e5719d2d78e987e6b04e5f0b2aaeaf2e97b90a074ab1f9f25e97dfe01300fe0c2df85f74c44d854b302da47b9704922443bf7e86e938df68d2c6316542115854e79c965a79fd545209174472b3b3fada172797becd52894d6673cfc9cdbf563a78b6824a37e32e1ebfdb5de4eadcb99a8f016617b518dfa1d8b6cab7446c49a790679f1566a11cdce66bf44028c52bc7b52a7f5addd84f240e285a20009fa2270f7b70b1d8d084997ab95ba7a6daa12f8f2705150407959c0b3cd419efa9a7db9f074ee206d47bce1ea0de557255e348f27f1c0cfd7b32f833c3a95e760b487f29ba0577b4ebfac0975686e2c6bba9c2498aadffa54fec9a4d1ef7091c5b326d5ee4069b237680ecbbb1de895af5800658c8e779ea80b7ee8882ddb1070ba93662b5dee9594f46dd29d524e7c36e3d93fb23e10af739d6afc727d70a054d7fbbb6a9b0843b4ef87236c6a66788bbb459cd21757ba9e1d616206aa3977e1828e44cbeb5ca92b2af9cc0e15ab569eff9e0158880dfb6ce8e32c2c460806aec655e63d2f64141353bed03501d82f72a9bb685f9f8cee8c0648891f18a79332ec0f614de0d20a7a2b8303ff69c3dcd2fae0dbaf5dda109f6b5c0d840046c6f25dd26f0c48088427663a2a29f5f0e238d0fc2469bb4b7dce11386f030ab8bb19a8325bcf5a2001f147d9cd875770c07bc9799dc87f11bc57700327585af6d1b7ed02881f81a263d4ebcf8389cecd4b43cab96ac2c2cfc655c9451f6be6ba0b74534d50a48965d4470d1714319d545792538d260b22c05e7e26a3b5f8a92e7e9868be9988930b2e3184bc9bc24f49da7cb32429b6de6a5314cb401739970a5acea1cffdc940c939a3a94dc8457f28f879d0c2c9b8c660fac0392774dc0d842031dd1e7f7b143bd4589f8547b2abdaa519cb009d40572a402675cb363bf102efebd974378ece1cbcec7709ad0c33524be1cb245314d64286deaf2832b0725f2da63f1010121d08b1d326e3bf597c4708269987f487ed0e0684775ae7b73253bce54f7b32faaed5bfd2c0ebecbbdd6682acd6f00318ca203e55ba7ed3d72deae6579c195a9cf6607ae5582fcbbe6dfdd7ec981d36e5ca087f5c19148ea64990e1cc8f1109212a5078668e19652afec7edb1efef1ff9c51623c016f7988007587a9d01ed870c4bd0bad4ac1b1e6b62e0ca40f7eb342a95cba9a8a60619f4ab599d00e4af0755d94b50ad7d5760a252b991ac04cb2717f88261d8ded64800a87dd15a8e22651d7be4435757e95acf421dfe226b92f94ab380bb20c0f8e99be479dd64994991f50c6c8b456a0d35c8b13732bf21b32d07059c8fbed25aea5da83ef9b081deedd9c5224cd2e85d2f1415555116dbc3811b0da638d15ce9a28978639ca4c8e6800e38b36a29f675b922620eadd4bd6ccc2de69edc39b44146d81527eab3691fd6515a3aeda99499322a802a59d7d3b8de13b1fb840ec8d36afebd8f1e9bbc859eac46b302a8b340e85da6237fda734e53e7ea07072585acb80829b494909fb541f67108bd29a809c492c02e4705bda60510dad16fa7f18ea536cd336e84683823f6917ea0ce696264278f042a974a7d6ef4b54ffc71153096d7eea704c18b2b10cf419cb85532a7f9184f7993dc31fc4f0dc5f2c6deffefc2d1b3bc81363b65142841c89d2b6f1185a9dddd234cc1068f6bd5a05c7cf1c8e328014dadc510653074439f0c372cbbdbd9319296ed923df142ecfbb08b8736e4ef6394366d1c577188954d0acae0e873395c595a2024dfd93d342c315864e909bb99b6cc36ce920d301f4fb182773ff9b3b43376a9af5a26210c67f23d6f8ce28ec025598d97ea569be8e132f27ba18984064a37d535022336aff1d45f220288366263985947ddf14e460618c0e19b97334c92d6ab3b81e91f5c393afff6659b7e2ee9a5aa72ae730f837878b40abe059d231d508da05d9b668efd1a5dd65bb58df1782055ef9eef167bf378e9a5de997f2e469e36844ab00f16bd726a71f8852fc3efdaa57c8fadbcd569b7b4bd069f079941e9a491191ceb9db5063d2e459f7228b79ccc4bdd80e2837e2058591827bfda160de89236eb8985194809ceff369e850e00658e3b86b041abd673921b9b4af0f2c8dabdabe38a2ede121844f896828b0e27e20b7b7ac2e99f63ce34a07836d90b90f6a92269078cbc810bc2b7d66e4fcba69769065c0bd0d31a0d4fbb9dd86c0af1f9445e07f2bdff2ec3c6253c0aecc13dff759a33fc27d7b52242d43dfa49d51f52df0a45d73be204ab2bb2d3924c65a34f4dd4079c2559887c892eab5c1e167307fe9aeb53b59c2ae86668ee703f8799667810fa47de332b344cf6fb5117e66cf1fc0bc2d5e2f254b15d7a86e7da19a6fcdd3e9943471aa600e83bc67d1e020f8cb8e2fe2801ea1be057d54879d8e98abfc26a0d03328d80f488bad1cccd16566f00db8f7d6b484faa9f33aa262bc55872606bc294f30b619110e6cdaa378efa26d46d1d8ab56f3520ab56f38deb5a5bf637e34060c927284150b4c85f31c80735fca5251284b0607735fb3c38c39b3e4c603005d6797730e68c57547aefc3a83b2426669d6846ff1c42d4ca513d1cc53eb3f30bc2117161b75ec9b8bf949166d62db1aa474ae1419d8bc01a668f8b398b890d249e4fb77178f82858fdfd614f062bf862d2e08de8351d1c62bc524bceea855e5e0f07c962abe2557b057ffd702aa74ffb449865bb821f593714c1f5e4d405812aab025142222ef26de2cbb04fdf7c7d32400274d4bc465ef2270d14aa16db99dc4d0e7b674f66fdf5c3b2126b1bd94144df32e94efadff5c12edac2f606b5512270c1b475b6f8e896539e6164acdb0f3e44b4d3fff556bb6f2ec3e25ba31305121d896c01dda9be420bb46d1512c6b30543076ba51db903d8577b250e755e062445cd70a0ab2a183d2f3e327f0ba2c19f9c4b861eb4b8d6b701ab8adabcb735d2729308bcb9618e32fc5c814c5ef934bcd4377edd123354efa4c75576cfaf28781ea675023fa31ff4ac54094a7d64fd4160c9fc1519d7e8c8f147fa34875e698bac54183f82797c7651977a2236684f2308538e4ad29574f45313ab3fc013d7cd45aca6c051bdd2d16ac03846aa183e51a5f88d8c01d4a052e6d7d1e8cd64a8780288a73b85259e60fcfa396f5d08f62356ab8659d96943634fa047881f064e02d07c7a382acc094bf43e7fe11ac17f747041872311312f7864d18c9fbed131d465b492e32b56b484846c4fee73afbae898983e44b66400d27bccc83b98e36870afb09a99ac332a118a29d8598180e9012dd8aafe491683389fe3281cd769402863cf041acd3880b3c2d6f3bef733e3e55cae86445b1093ae29a27dc1fe9bba959e123cf38d676174baf833f7a957c386730a5726c44535b29993e9fafe68a4e5601ba4d0cb7f3db6484f948cd82cf9e9559d02648726f8b8397cbf83db978f6a0312143d02f02209fb2d81221eb9788be0e75949daa503d077d4d8aa3cafa1633b9497048af4146d42b0f6934ed4e96ee74265724f555dfad40c9fa2caad2686fd586531fede55d9420034b18c98149559ceb9120ab05e12c31ad5378435c261419d4a63f024872ac8d66dbf51664aa6543d11825db83b347bcea0ea607880b5dc099fe02d0c1cd0f1bd8e9b1f6ceee71adc506a0aafdfec8af5e149e5c7bed5df65ae9e1607fb83458a4abbed03d3e55bb1f9810113fc0bcbf044f8d30ab46e4b18a4ca0933d6f795eeff9f5544a9d4bf4c90567b3052b90146ea2269b65d81ebe16ca4e3ab21e997189b92ac6512672916bda1b34363be1923eb45a169c718410d0ca0283fd23bbbec774e06177ef2f297b4452ea0bf0220f090f23d1fcf28fd73cf7dc1670f8c2f47d21eb05f9a1a03d8c762a2afb6fae95533878f6481f7f00dfc86f21e12e6c7f5452d928a227c0a1726938bc0b2df98cb9435e26dece22f7d2eaf73e08c1060f2e335ee672101824deb2ff07b90ebe41ca3e56a35c955be1a9d17de562236626e54b410ad74d7b8afa10779cdb13961522ba56ddf5661be29c76d95f00329d28a32b655e979cedbcb14957011d6f44380bcbd0de1e556fb2ab37614a9ee72a6adfd735902afb14d35372c7f547d325bb652d88065eb649eada507798f228bb2cc0715f4dc80399f2f1ab4df92d23a4f9b313ab07e6d16e6e0c9e1b691d34bd9dfc8e80d24422ab13214bb52dd32e0328f4f1864e8d95915bcf7dd67a5f9289589a01b0c2c01492b32ea759d781108e85037c630ebcd42c012ba265f9c16879fca3e8503c50cceb393f6e50154c70e05d32f9a0a2765a091fb37a69b122f183ee3946fdd7d5435ff1d79baac18e55f3622da366c52bb29fbe6845a15c98771d446c71627fb12a126f8122eedb1e8273593d2d700cfb4c871e283de54348cd1675f3e7174333cdbf6a751b3b7f9128fed6962557e0397d0c6fa875d800b646ce531c85922ea59a6ade1ed4c63fa4f71425cac985c9075aff6d9fc33889613c938ddbae674ea5558678a558cf1cf1, 0xeef44135a1c4635f0853e604e1a9c2ac0f0dc20c1e4434028ecb270c5bc65499c0136fd2b7d3e45c35baf6106268471f211f509d79576900dfe16a57c76383fdc2efedd823a079340865e0b58e3927186663b04b130509ca2b85b1dcb9d580f6781f15615fdc9e1c05948800d808b1cf3121d9be5502c363aa0957de08293de0bfe013e219e5d7fd4b270c2fb13d2cbf0ba8539de33e4078b445d408ee86d9d77792ba8b9ea9fe2a4d27492639b3c78a05ec065fdafbf70b723a31fe82cb880a4daabfede53fc6b5bca1b132558c27f438d7c583cc99d78016627c24836e93fca17595457e8820fcbd88acb820f02d991aa00483965304e63674ac2300f8d58cfffef699f6efe539da48c2bba654a9e61bc5faf1ef8d1f191335a2109742e75650b4ccc5b5c4b061d9c332774b67e1487a29dfff52f1f5cdd8075cd95589cb9451271f08c2d30bdee5e4aa59f558e2233311b9548e67f75ca80dc8208217d7b82b542ac2c9d90211afc2ce75a177279f2a7bcd89253b61d884924b36e9a759fbaa4be77048ddef869cd3f5b7bfe65c902fe135dcbebb0b184d7c399053a68bf40fecd451362c44635f9d979efa74e46203205b82a9afe91c07e122c29fb52a9ee5542b34df4778ddd10e0c67d0f1586fdcf6c6214d89e2e99e33f66d29511e878eb70085092547316fdf9e7e3e0095c1a304b95c7942b180459e471ef677277d9f1e1e1f009ffd0ade4998c72ac2d371c7cc79ff52a894f0cbcc226ccf3bcb71430202a3ec9b236266a985caec00799db7e6105a3eed2f8f58c23c16bb7c2246055495619acaab2db55107fa15193dfc05eab3c0c27e63c1e665a687162dbfc3d0c29bd7d470d87ab52fd1cd103929da5f0a9ffcb97c25afc8d9f27294c0e392640bd6e3acc17be194d5b1a9d76ada6cbc77530163697cf3c9fe1333750444ea395112738808ab31e64543abed2634b49518358d5144943af71390c703b7a97ed51fbd995b546c2b87d25ba26a5e68650afe00084c98123db799d8700c9dcc6d86f04de6f5e4e42b2ba54a880252fdae3b43fc99d89fec209ee49e4e550a400001cf77aad9fc75643eaf134ca7622db7150cf0f6fd5fd887fdc8a2739e79005d8b68ee1d1541b6c86b339c22a14428f297ef17a5111fbe8868cd67dfbf15684f3162211a0f0869bd43a1991c1e096196ce3f61c7600468ce1dbb79ce2e006ad8acbdb8965ae4527abcd8daa9fc86f8b948caf4e5b5bf314b30a4016c886bfc3bdfde936e50a8cc6ef78ba62fbbd731425eb24be27ae115054801eb6d0a7be1da95442f4680fe39b9f480da65544a5126f7acf1b79086eaa84ae6276c7b299e069deddef1d17d368cdc880367a3a7c8f1a1c71fad7621dafb445b599e1ddcdb3de413524d6af5ed2d129cf7b80a761df699a5372e6e528664e3c246032113c50a34f5d375c75d06463fd6c03f9b088bef4a711a6c57392301a5c5be97106cd2733db9986d12bd3e58e72987548dc1e999f632b765a07c74de6ba1184ebfe3001e8be8e55b3c4b8defebc1e1315384a64f9f768535298fcfb8a33a5492805a8be52e5469c4cc8b542611061edbfa4849cc158783236465458857c51d6c17cdd610069adf4d63b1387bf7f9594f61733e6adc638d1fc51495b2f2d69036d28f4d835a3119c2c800cc6b3b270c2d84ff4ed1c702e032c68e55ad22353dd20f74826035a9d891a9bd6bb713e9be83b6ded9a88ef10c16a8006274d4b21e43abcfd19e8cb1c661d14094349131c6df587e3be05edbc081217af30dc23e7ecb2127243d04be694a2290afdecc30653, 0x288a1c45a1fe7ab63026de5c1c574cc467fcb5420657c21477d68b089352050a34124bdc390a255d140fb3aae01a8443663ee6ff1a882cb917bfafdc3a4aa067252ea0689640d1f8de9c8fbb0b820ff0cce88a3380a11b81b114488f9cfddb9e62f4b3e8f857cc5d4962b8cb4b917fc18fecc0faaebe257dc2bf65ce59886cd562c2a416536d02a2db822fdbd589ed6c5037086cc603c4bb72db1544b966594ba4f444a7af667795dcd094fcd7d8613fcec969a7349bc71d174723911bef68fb24026069bf31c02f1ff5c7fe36f185dd879be3552793031f3f875f65b769567ae9772eebea6fe915418db4628bcd3bf487b4147b15cc5b5d57eb4fe7e94e990c3f9c6ea014d91de5f0015290d0300b7, 0x37dccee63c5a8a897d585bef38845985f94ca10b27390edfa65a98f85f8f232075a11dc1f0e754427012020ebd44183583cae7a4b69a9c012d4ffc583e942ed93d19b9713784af8d5dc5bf4f08c83bcdaee937495a72c8c36d17ac13a11c7a6525c97b52bcaa46fd6a38df67898b9a8d607ac9125cbfb713be7eae66e18aa4036cf15a9a83b74130cc63f5283bcfe2f489741986732247d01ebb117ee83d09b2fe6da5fc1f59fdf6cc0c3e4a53def295dd5aebb80c086e28130684f4713dc7fb62c320d1f7a962304ef96a5f24b34e24e328593a57720d5d0fdb857eccec4b1a3a198c2017678851a08a8edef7e30e4680557798f568dcc7832c4f0a63c46f6cbb72b1496021d97687096dc8236188d3904530763fe7e4a9b354c1bbd0cd8c3b78aeddd10fe73ca6e472e8ef384847f69b0468f0f6e0a52037ad3e1bb8c1085938c12c434e19ddd8ce68754c0df462a478733c92286b35facc0d2a25d93e1ddbb400ce8041e0ece46bc9109d3fa04bcd36016a776777ac493dd29185368ed4ff6c49107f4132eb4d327bb62a07f311f643091c918755545aba6af2ce00a8ec970d0634dca092caa761508d14d95e7c4a6758519a2c5b1f10263a941e01d3e6d5e92eb4a89096e072bb112cdf9323b4db818abde5ef9bf8bc66eb8bcc1e783fb8725b286d9a3754d1b7744bb7b2614235f8cdb675bd842eb8bf3461760e1eb97b4d2056c7eb78c2d886e19c83140843a05d5eaaeb8b3cd5398fa01bac1bd692d481e07692e389c3ed22d1dbe499a3c1e5ec70f45b5b462aa14e9fdafd7597af81aea90910a43fe09e9d56bf8ac750a23e017a65edbb244a49a0114c836e444aa90e1b928e56d34faa026889b388ca7abed056e29aa43d2e58a2ce9e3da2b112548e72a0ac61041626f1c2189d717c34e0538a3808b61cf4963b7a36f8c339952a443537f8193f9e350561f589f11b25cf78a2ce00e2c914ec9040643b2b818663865285c7011c08c608e09a314c8a9baaf830c4b510dd008294c1c5f70a163a4c32fbde9e3ffbd93f67d235f0adb07c6af6c8ea156adc14e213012726876933415002dfd666a45800c9c54cce496713194fe234b338d65b1786ea75d08fa2f22db9b41eeed91410feea4db0da054b6e2f93e8562fb04631ebc9641d26fd10aa46f1eb2db99a29fd919675bdcd66ba8e37e256711d0892018804133db94357beb6b0f1dbeef2f62221b281146f7bf56b03e7c3d6be639613abd011937ad2e35beec1c1c90b13dfab48ed06bff49c7442f74cc29016347ccd369ca3a4f119f089ddc5d6ed9679c9f17136a04d71bebac229f99cbb82d2d136429aa5090f2948a56e736f2aac4affa7ef5e9e16532e79b77e41a55aec04b12acab25865abecb1aee608ae33d0060ed06798a8966a58d8d85f87a64bab1aa51dded7903a66f7d20974a417348b18b49b0d8e2ed10b81d9cdd7fca3662b42b674db7d4b2736bdd275da6629b98a931e9789b3c3c90c7e429f78f1ef730cb3d2c04df0284]

theorem t12_b (a c : ℕ) (h : segR TR0 Tb_0 12 6 Ms_b gs_b a c = true) : Rng (NoCfg TR0 12 6) Ms_b a (a + c) := segR_sound symTR_TR0 (by norm_num) (by norm_num) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked_b : ∀ M ∈ Ms_b, NoCfg TR0 12 6 M :=
  Rng.mem ((t12_b 0 4 (by decide +kernel)).trans
    ((t12_b 4 1 (by decide +kernel)).trans
    ((t12_b 5 1 (by decide +kernel)).trans
    ((t12_b 6 1 (by decide +kernel)).trans
    ((t12_b 7 5 (by decide +kernel)).trans
    ((t12_b 12 1 (by decide +kernel)).trans
    ((t12_b 13 3 (by decide +kernel)).trans
    ((t12_b 16 1 (by decide +kernel)).trans
    ((t12_b 17 1 (by decide +kernel)).trans
    ((t12_b 18 2 (by decide +kernel)).trans
    (t12_b 20 1 (by decide +kernel)))))))))))) (by decide +kernel)

end Case2
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1182.erdos_1182.variants.small_values.R2.H2.R2.H2.R1.H3.R1.H3.lean
namespace Case3
def Ms_b : List ℕ := [0x1882a8545a30c422b054514ac1522a09522a, 0xb02c05302c0d0552aa45a0a0550aa0550aa, 0x20c2c0d302c051552a24528a8518a20550aa, 0x522a0c530ac011512aa4528a4514a28550aa, 0x980980e00e0f0530a315c22c450aa0550aa, 0x6249188d04e030530a91162244588a0550aa, 0x26030cc904e030590a91522a4514a20550aa, 0x418a6058022a25548a5158a29450aa1550aa, 0x1c01c01c0e2ae15e2a1550aa1550aa1550aa, 0x4489a01c060a615a224550aa9150aa1550aa, 0x1302305c0a0a21522ac45c8a1550aa1550aa, 0x5c0a2a5c0a2aa15a2a5550aa5550aa5550aa, 0x430a0a5c022a21522a94588a5550aa5550aa, 0x230215dc022a21522a945c8a1554aa1554aa, 0x2a0380c0a42ac550aa9550aa3550aa3550aa, 0x260380c0a42a45588a9150aa3550aa3550aa, 0x1882a040a822c550aa5550aaa550aa3550aa, 0x380380c55c2ac552aa1552aa1552aa1552aa, 0x340380c15c2a4558aa1552aa1552aa1552aa, 0x68082a9552aa9552aa5552aa5552aa5552aa, 0x7408aa8158aa5558aa5552aa5552aa5552aa]

def gs_b : List ℕ := [0xa0197373cd0d2c47bccb02663ac27e4cb085704cbfe7dfcff6743e51b0a1d5a24b6aa9d1480061088467898cfb41987b65a35a698764fdf441ffe508379c760bc18b072dc0042312d4863283c79f9e7dfa01fe28a5ad91ff5b9701d9d287d9825d08e3b04f8b98c8e018d9d8b07da2db07ac5f1cc1bb732ef7d1f1bf60fd24819da47904484ec863de8e778af9eb3399e7de92626b2ca5d9867083662618d3e24221c64f78257499bb8551bd818608b2d7351209fcb3f6573722bb7cd76a5d6cae9a1adeb91d1bb255a5b20d9f57dcf5f3b5f0b76567634ecfda224e8256037321100b229ea3347ef0688f44fffce6a11b57835d690312268e501d7538d1a906426961ab35a82f7039e9105760e205b9656954b1995e7ee170ac6ea01fd7ff71d72eadc8746b924bd11cb7f0bd50f53dd8e270bb9e5984bdb388a7ef9d234e391acfd2f3f3d46307f957249a5a983ce8e40a8f84597f32547698c30df7cf368f17b555dde4e1f4eeb1327522e79fe63ce9b9178c7f8db92ae1c0c60ded6daff0aa2364528da183ea14dfbceca9deaba2f5e1c5d4768f9e7e35a36b06feaffa646866dbf6fddda2aa405ab9fdb545059cb0ce1964d9878f7f091faa21001ee4167b553bf14aa8c0b8c35b9fdc1418949a605281e04bea77fc90fa9e90e0b6e77a7f8298807eceb95ff43c9c77f5b9a47b7970b0a1fb13b6daf4f7523f58c3f5bb31b2029c05bd4a9e0ad8895bcc6d74d73e183ada0e43ce82b44c5fa75a7d72d9c79b6f584075a21cc5c31aa707b7caa0acfc01ea1916346366b26986539464d8cf7f9f7ff0ed2323bf57ab7c8cc2e24e14dfd6da95fa92b59655e789241fc33f568eb7662434ef0c61ed885b3f744cd041704cfa7f2f3bccdd8af4aaa33cce1109c30506d37e502dee902189f046d249e8236499e8e8b1c6fd5a2070da3802f2059704c67d96a82984a61e1b40491bc28eb9a979bce3d66480528132cc00ecdd1b919625a87004cce367b5abff9651886a19cc546b7ffb4a863b244a4a47aebbeabce7772fffa2ca01d39bf4e69460ff3b2cae179f61997d13c6ba2825020aad16a85b4dc698e48e34bbeaa93591de28c27fcbdc4811b950861c6b3704df1dfe13edc1dace99002c44f900b04e05da65b81ba7f419b7a74e591f765f367b731a5d978d8576a247a0a711247537d865e351f9aa110de14c88cf9e3a673ebb45050161ce22db0b55922833eb583048b817fcbde6bbd8c05a5d1a4e56bf240690472f8507bb3ace590959e71408afcdb8f9838a91bdb92209e3672529af9c3ea71c8369ad00c4b5d989fcecb7171a63d7b3788db5d8812850edef297a848c095c467b91d889395a840cb752d2555074239c7d192d600ba7a176753f2deb8f864607ec2c3bd1fa036a508a7f27d2105d7ca826ae59642e1114059f0ccbb4a26868556807ce12d97663e902bdd2220e0a66078a751ddbf3125cdd52a7ce3ca0fcedccb4e3295c2ac2ec69cdc005e8cd42c2ac5fb4cd5aa229b66b23cea49b1dd5ad409618fcfaee5fa7e8d5c88aaee07ba5cc7e4a95602309c67429f11637a50d15a6e78d0b98d5e869192b6720b52, 0x4d6c7e9551c3f437cb5316929f073241e7fbdf0d153e399f11572a2288b4e36ed5addd5ed865c93b54aa5959a3538849cbfbfec07b99213414350f6076fb062351933de4fb9b02bd512d6eaa99a707a9052b94916672c4c75ee7e0d058c5fc02e6bc56a29c284d8b029b75a500e12a388a058dff1b78a104e3d31009da9ed1db114ebb378259c8983f215eda2817717342d53f3a9bf6cd610305, 0x37cb3554d5fe2067bc5f54b7eac0ab5315c5461eb931fc1f9309253ad3a752888238e7c0b5c7a1dfbd8392e228f917c5cb0819d044baa26013e68964c3420a4735243131bff7c86f76e84c5f8c6f48f5d1b8f74d2927a1330f7b384a04582e217ebe984749828110224, 0x1fb120fd3eafc3bd230a501be9d6b55207c5c4b0f401d4be8e28800e380af159f0a5c9f9b70e0b21464382a2206fb05decd46793b707b0de918c2ad4686533393955e09c76dd37b3ca4f6829b074b417155d1a81eaf46890fdbcccf5d1279f8ee2197a9bc2f967bc6744ef78b6909afe209e4795cbc9891bda0c679b7370bc94fc77750097671feec7b58f7b927ac87fb1a0aa08095aa55843745f2bdb6b31ae8f81f250847baee80517083d2118c1ff35c636dc300b68f077fe1479c6fb176f28dda28dd92ef55faffa3adc3301b9d749bcbc0affc8ccba2bb64a278750f1cbf816992d7f7a05846273ea99cf0b26967270b1225052c528a8af7c2d0fab1bb6d97042cb3788fee3134daf55f93ffd72a613a149f3541c8e5daf46ea80490943ef3952f701684661c46cee9f8310c43615ba04fcd1e86b9a4d194f4d5eb99d3e85d5ee7365fca985501025348530df9e42be49356759071d54f715d7b4e277c430c210370d6e47f315b8974102d2138dc5493eed0ecf90a0984067b9201ffddb1588ef51b126afb2bcd561d4d32c82ba950d3a05709366bc867df6f4a5eb85332ff6974cabb73e10d21a4b0dbcfe800da497316eb8692c9aa92a7fd365d65d90b3223340ce3c6e52443ec38acf195ca0f66c3cc4578b19917b1bc407d2cbb3373e580a3b1b41c6a9eee5c9bacff00108915c98c42918dca20d9c4efbeac893f25464dbe5fe22ffcd73af5a469d2278c44a21b23c8bc32abd36e6f631bfaa9472a81840d6a9e86043e06899d1e535293f1f2cb5c84af34d8cbd74ae244287ce60ead798ba7b826b7efa7991958c76154c363c732fcef0bb4ebb90990930e402dce12e11dfa8dfa74ba36e8537893292383845de2316fb0b4dd6e2c00429a5a80977371d72db64531695501396622d9efcf82437767c756be46e5950c7704e80a9076fcc9b3e9e2d7c148c00bc63b0a9442e8aa7bd254ef823f47b4c4cfe9e1cce322b436db9a4b0e9974c6e447eb9d741b0f60f96c81a557db8dc2a56e97e558264df04743afa771753e384bc27ff89e2da7cca33ee14e1021bf925121fb4bdb6657206d40ec1268a28228b9666cb6085120eaa248dee955d1d2ff195d387db580ccc83c230135a2f6649a273972c2180593d89afe691de2df5b7a388ce97ffe95c753bebe32f552df82b0684e5ddd3ea735f04a731412f06da5b722980e244ca0921fe9f594c6705af194735ebb55f9f24c9bb35b773b0f28cd3cc12eea1a7299aa01320bbaaaefd641c170fe2ae840fcd321da8735f8ebd7afdc72b6640694141e782a4e7cdbe06c455667d0285749fb37182ee235ac01ad44bdf941cf2c4db83f1d7c64e9beb4c340f3b3787ed8b1eb53b6cebdfa6f0f038911307e73e8c5b81fffa58840b04c6be6bca2f74f866bc3a3a11fde62e17a02bc0c47e645ba3ffe6d37452eefdfe68a13cacb383497f30d93bbcdcb18aedd079cbefedc112fd47dd383f05974cf5416b261731a11ba60ddb62687b742652b88eb7399e6d2a8ab7d1480f8bba342afbe555bf410da6d71229b9590a6ae4481ebf3af3cb63d82d618d4034b8993237cf4c9d58b87effe90914db4474f8d8542cb1615bf8567495a22f27d7c3a0ec6151f1c784bc4961450056708ec35c26a0814e8af1a9c95f98fc8d40ef149b973c5b6a9c6fab26c6e83cb44a437365c8859b839b29d0232825691c0ab41e9707091f1b6c5d0bba189c209ee6385696a8d74759c9bdfcd5782cdaeeb96f500f741985fc0288e9b096c2b9020dae14df6d282c7375c9abc5a215d4cec63c8b973231c70c48e3c7de7c03e478bf7ccd94e49b7af9349ec849bc01499fb361ff2f93c8d574e5ad7e8fca12649a1ea521e123a5f9e881e8c1f0a7dddc07ba9c800be57ccab97e995ffa7f5a0cc188da431377249df36052446ab4ca6f65b8bff131da3c9e6bcebc6b64d14a959de979bb7a49aaa2272ffa70b9c9b416108d7f8d75444d32f8f8e63ea0cf4c17025ef552ad8aa28989a45dbd721c349deefc39c57147987850de95d2c079d76b693a7b5130b2d7532fca6b3680ef0db37085b04e5dc91fcec48ebea5ee992052ef2a524e3e18a74a81e531c0300fcedb17ce241c1fc3ea1e527a792918adfa60e962b12540f6a563a86bd36635f6a55466d3ef9e32581118b2b39174d99c96b7155d9009b7bdbf466b9821dad02cdb20a1424f6a1832df01dc03a89a7b15106c3e56b003d361dc658807970ed97144e9cc0a41f0d285a383277efda37ac4794ab5b46c238a2dcb3ff71eac7c1da7440afe283adce0343e804ff62d04474d84dc755e8f6cf47aae728ecfa50e0e59de922c3a0dc9cc3c2cfb20566c1f35e3f5ccaa382eb6c1fc5a01edeb67c0809a6b09dd9c419a47fdf5593f6f18a928a4521edf60e80fd25dfcb07157f9f5842d45c7877725320cfc064c234dabc39bb2fd70d2c28e47194e401639a2e87966eadf7ce0f9d9e1ec5ed3178309611951646096e9316e9775ed3a9247f5317b28aefe09757793ce9a7fbe26e35f4a22022a8b4a3b31db276a3407a61465986987f64848aadfccf11d86afc12fd97b53756b4cef199e0f09fa78f8b1a88aa91f6992c147a9c351cf31956352f64ebb011ab3be7be53c7547c5ba1c1fc273c28f8628d95cc959643e87ba17a2a1db3b844182517cec2f6ea0d10790868f0b365fd47541c4e8cfab9ed107d3b16818dc77fc5631e6dafda7ca61b1b6d53a50fbc7fbfa8389e8ea6ad825297f0e2ca9aa412f8c930a448efd327866f860b34fe055beebfce980b901f705652168a3391b814de70abfb85fc3c81216fb6201dc7a646bf9ba414cd5e5f874846b24868a5385a77c20e0036da1cc1a5ad48628ec993e7407921172d97b6bbf98f8fba824a190ba9167f8cae1d1875cc0a0a4a163667a4de7ae766e950e0b512a260e23ff3ae9063d7770643683850f1b30832efa3221babc913248a0cf43594f7adcdd768b787089e172d77671177b8dce1b749cd6faa8dca59ffbf7e1d346743bae44ed35225ed611f870f1baff9ce7b0e9a467d47940ecaec0cde434793c71b6ade30557205acfc68c6f0a607093ea73bd8c6d8e83114d8b073fd58f4925c9cf41295eb84d931b3470feddf9c2c3257d1582d2e582ab24c50ce0e2907a5a3a715a359735eb65f1c791dd96d628f721da2af69e76418977e8a227632c2741e9ab691fc9531b391a0f7604261a13d16aa4d1b71fb4479aeb31c0a385fa62f391ef5de8132104fbe4e60b6ff25b9307853c35c4161e8080a0361133a36332e504c6e4284e853de35c2ef47704c69a2da873ca7679f6a1b44af89e2d34aa18bdde8822035222b273d09b00a4fb4319bdf9997049be034f564b3ffcaa9043a532da0e5e8557f9097932cde979854dfc7daed6ebcf2d2390a43a7fe40cdeaf9c027b6f5cffa7fff282d916345dd7e1cec030e83a3b16fb1ddaeb34c4cf20b207316e495216a887bc45179fba0dd8e5bfa1214dfa2601dbf50dea1ec390ea75e83bb53977c17e70e2a33f3b2b42c6e00ce6786e12e5dc837fb8749f3ac5dd4d95e78f165ce850f28e752b762aabc0e30005e85e457e6fdda479f56aa377a0496c5b0d4995390f6a84af133745d6eea23fac37d0343992850163f55f049306b74adebfc8ee85b201e7a51ff062617d4e2f0dff113450c0b518076bc35dea2a077a4bf2e90e294c3a4cf8261f6a2fe29d2dc4a99ef32497d275130baba40ccd1271c2345d14cfc2d5736800b1165038ec5a326eae9d45beda07227d8360575bdc01e7690e9d7d9b07bd4437f7ea280d4a4d343bc8f8d156336c0324b49977c6e1f000883ee82388b94d6ec36291e9bbd8b9eb4d399ad20437c73ffb8f0241dce8d5f555e4fdc47ff4eb4d14b4cae18fe10f0eb47122ffc1eb99ff362e894b484d1dc9949cf639aca8663f7aedf941d2ad60f2113561454010f6203642ab450e3d065dee60402b9f4811617bbb7bdd2a4a1e59093ff490096c514b0ca6aa39242ee1a54cfe96e92b967e5c4e84e1ca77b4ffe99778b637eb9a8b6bb9aed728763e0fd424a8e125d5f34caff35b5c9cac15ba818b6af254711d5370a112235cd85003e4e05eefdb6da4bd7dc443bbd77d60cbe3b4272f2791931d600684d32d00301182c345a109b663d0e483f1aa8ddc6709e72c912c9e8fe07f515fb7fe90affce2fd86b04c10762828d417bae377510798fac7a2ebd89c7ee8c23914f9a7f4beaa667c768299b0e9fdf09010525993d1f96709429b4b24ce8bbedea8119ad2022394abeb73d1e4aa93b1833314f28be759c0718f8ca0aaece06b647d2b30f9c16b512fe7e89a74e77c52109601e2a6ddfda945e5436fab8041e4dc6d629738cdd22637eee906420d64871ca2c7cf5610ea444805c275624dc7f9b341708edd6ef693a76303163e96335c35fe9c0dbeacdbad45b25d697a34a6506de01598783298b19cfe998cfee69762b5d52bbe68608902d6e075069252fac539fd2a4f43adf7d4d21cb20626ed7318fb5dbc449d0d0c49528755f26e14926312e88870d26811313342335901c3f1a199921e19fae823ed28ec4ab5943bf5ed7e1442918ebf213b1a150441f6c821c4a43eb50d1762916a06836a00f6a374fd18f258e999bb930b36b5958eca0dcb0d48065e83a5e060111b20dce3182bdb6ab4eb89592a19f86f94306bfd32d0a43d98169ba553a29e11a68af2bfe3c520c11ce8bcbdd46b9c9e783d14fe9cda91eacb155becc4c5f722a5f634d31aa825b1aed950b2e84a3499affe0828fb06a2ba949462e09575eecde135d07150622251b8eb4c969776df18da15068edd6a75a9f56ddfc224b7aaffc8f50eb4fa43f4ec75ff5390a82c9e8201ebee01a8a0570681965110a8f9ebe1c35620fa22c283b0c208fc5c5c0bc9988df1297c3831f7f42a8890c4981f5585d54fc83400e866c6db968145245dd465fde0989bcf8283c21acdab79250b06f80ef00fdacf342451bba651a069d1a103b2ad591a25f9c0ae429cbd1cc52151d98afdfec5883437f5f233e413a9e1f85790e0e39c94e61c3d7dee1f0b479c534a221e68cd07158c0c772c4e674c943d6b3cdc9ccc139a9ae66353cdea7928bd924075e748f4a9b91311805d74d14dd7f22b77a3dcc18d1bc4f175e07e5e794787f6007a57886741bcb54143ee181b8a392173257e8f02a48a702f61536883ba5e8f41051eb17995cccc83500444d740638ee85c91d71b600fbd523000879f91dae09df1650c5ad1cf6baa5501689d1b780b3b174dee5ab5773d8aa9cf5777d01e2cebe10d987243e7a8d7642166d899e566469fcac0cc15dc886167af141ad804a20e37b67289f8fb4dcb3e886080e1d8de99f2bf9e80b3bcc08f207b1769b80f31a567735d4ab4c25ac38ab5f7bb3c63040fc1a5eea1544b373b44cb19de7a3ee04d1943e249b3614dc683ea4f92b1915b8c335a4a710b986a8226aea8b9ed78b854b66b743b5121897e701a5e2563125c7b74dc954498598cd4cc779badf9c4108b432b2e9d420fca05c3897d3bff310dbd7d2824f02578333c7cb94e07b654e6c88bda27133f55782bdb53b0d316778689727de3802a6a50d89fde7983c482d85cb537b553bf77c5d1eacabd944233ff98600651020dc1246d49547e2aea7a67435c9d18561b87c011a4b853604c2864f772aa23753b3fbce282b6c932f8b15d232f0820f545ef73d3ff26a27a2c4d6adfdf2e33da1327b31bc463ab25884b94c7b61f41a9b04768dc1339b05d92e5c08d18cd78f01f7cfaf0c83c344cfa3e204e5fb4cb24f9e3ac619a8245b06401f7adefef630b410207a234984d054737883ab88e5368efaff619c1224781e21e1d8ba7122740cffa2cd189d4d1b483276263b24fb65e71bdc6ca86db1125e2f99cf9c0ff033c39b790bf404d4ec125a0d954614a8907e113e9f0de936be4b09614b88238d530d9002a0902c5f4e130d9e3f566a13b25c3892c90c30cac3e96325ed5064132861fc6b439023cf9c70b86025ba86cf1b1b1191593b4eec36aac3c0a318aea793041e18a257bd2a69a7b202d0781c91e9ccfd6ed2acd1138270c3fd79c79f3dd358e5a330fd0d6be6a736aff3ad76a5e3427f0165ec15d93046b519c1d31e570acc7a94b6b0154526f3cd0667b4a12a2db3f7b30c576f9c696bbff30e50df34ae64caa3d77b8df961102b8dc5214a7ec56bec1676bce2f7a957f30b122d2abc81b6c8a66b2a7945e33903f51d36926d4b8bbd6ed968512e6e706b10576f2371, 0x226d787a4a0844d96fe206f49d7343b6379b1e2c3d178c833037cc1c94063d6701199ca8ab8fdb189c0200d2, 0x2c8f5f103bd45bc460a21563affb91b17f9df9c02573b0878f7b9a7af32590846f00f9997efcc91c37db2286d07e5688221e1c699bc8763950a9144f3ea39bf34daa3d30cd3b1a4fce291a635cbb3b11459b3145647bb4a3dc4eb54cb6e01d5dbae1e97d17375f6feb025e3fc1a70bb5dc868837d34e54a20b6528eb7a138a2caf16d2e311f6a990abf51d8274e42a9ab7ea3bde758c8da607f671adbb6865acf29ccbf39c130c7a758ba8df26ca227bb3428737e4d8fb21ae3b91551854e325b88cc1a8f79d5d906191a8ce2231322d7d743d11f1cd38d024a8538e5c2f41619a5a00e8fd9cea9ed0027cbff5e4d88aa308caa43ea72d8f0aa8f4307e5e740a883dc509956ea2c3854f4b4b2cff5864f049534f767b9b9a623ae1c593e17e8e760b1b1a6be3aef63bf64eddef110eb23442c009f6c3cfc617f1faf4da630bdb2ca68be3d0131e7eb9bf6ac55d451847150254bbf21b90a37798416296f0b3269bd7d4ec686f187660651ec5464d05bef21997ed2dfbec1d138c6efdc95fa1e37e3b0365ed83e90637b9d10c0fecb3b18acc3f992cdc4bd168d261afe23843c28b8de32409e7ff7f751389822f5f5908daf1be56890f8a5aaf4828f71c39ec5324d88cd892c85b2540c21fe7d9a9babfc2f056e355f9997da7fec9d2232717bb59f99164efbe38fc2f9521ca42dfb802790b4abb8e2ffc5b6a69a4bd640cb64b62279e1053ec6a4fcab4887f5b68d3453031d15cf8fcc689326650d05749b759a69936793806c378fc14604202b9fe369884366f9390457229f597b9a96332d8c2764521aa3b75d92165d1c83875cab21fcdd51b39f81cc2d6d381b55bcf08ccd8e26f33f0456eb8d07851b13e43c5fec9d358109960694cf1e3f6654cf85d0dc11dcf64a9d63f10972f49da077df20db4f8161a26f513ee8d241cb9f873673237cc8669b43e53040589fb3061e79211c4693757b24587b8ba6529575530cd71a7044e85e5d566af3f4dfc714b75e39bc5ad7a3e87c3d6f400af4a74652ba8a3ebca3f9ee067e8838abb4ed6e5b84e604fae91f77112d216eb92eea52a43853250ca61cb2136fd7c012ce1a303a9a9f79d8d7e42878bc89f7517646679199f360bdda06a657faea9d948286293e1a2574349a6a3e299be1a4ef03cd518347212195fe224395a68ddbf5cde085e2d3f0a2941311ff79f027939cacd994b6e89a1b9b079114d8c9c927f0d6026b98a1d5cbb9030402a09170f2fd9207ad73a29053d678f484e851941a263e28b5b57ffa20a71992c403c263cb521cadc754ad2e16cc97abd7781e5e97a3610042591b03ae581978453bdb56f50be6272caa134040aee92e6a7862b31c6bbd3c82d98efbb585d47cd3544c8d1dc0def80b0b7e7dc7c67c5e81c44a223c32bb16409a7087cf83f8e7cf84eab2d85d5f697b8bbb14b027e1e79e771fe09a2fbf5ec9cc4ad0e52264bff6d9ccd68d9d4ef1f03a5bcdef190cfc51a8d0bad9904ec2f61f052e44920861afc9772d43c693b849a077799b8aa6598f5cfad1806b9350fcaa6d1c074a03dfd37581cf0728d84d15349f232517e034584fbf9aa2bdea81ae897f9f9fe04b27d1dc2f6a52bf1bcefcbae2a3c54e94c755c945990764784b17683c8bc5a6f5cadacab04c4f808cf814db15973d545d96436c74a9d80001a34c9df1f1dad09910e25298204beb9c3747e0a2d1d0303844a7a99a5fb7056771b25fa0a6ec350ad15380a225b08deaa49da9e4cf3701590f60a4c3342eb4df573d246755a7325f8a696f064e3ddf7a769692a7486d6875ffd4eadd5fd54e4e48d65c04afa3b6746666435bd403cd5d4b1b096178ac1145e4e48af9ae5c2a2385938c847cf97fd3623b5c648990d33b067a97f2fba27a8e3e92744edee458c84f681f1053cb9479a1858b4419eafdd91a4d896a8ba4e194e33d9afb88a482bf6f7e15fdb5114080d2e15107db3f09199e6ddaad4a03d17f51e60efe2ccc2c2398d793e2d5de52ff5a81080c84a83f314925281bcff9a866b91d102f9e502e8d08acdf61461e4935aae30acc0e2bc00b198e44dc79861ab0d036ad39ba583dcbed2a4bc68bb99fbca86a648eba555f852139664742bdb9b8771a80fd59fb17a7a10e33e30530e0e23ecfbbed92eb3ed8e9dc5da694eae1cf516b7eb5e97df617bc53200ebe3b6c4353e20ab0043e6a608fdb8df4d765249c0e4bfe77b39a5431dc96043bb609bbfa00d8fd18b2254ccc4747461be30581a42af1d61d49007dd235d957290d8b2353e8666442e5a3c103c36ba6a011d7d95b581eada5cd1d3e5a47fd029114bcf373f69f5586879a0940c0519d8bde14b280492f5db11a697809ddaacb9c0b1e23be66902d417e6d260a855b573ee4e9b3bac46ee9c86b7c559a2779255ef22229fb4c1abdd301092226dafb990136043de7e00d68278210d8b77f38b63b745f9e61e6f2d3152d7da9901b0b41ecad4deced673c8c1ca649c8c8f4080c2978d3da6ff7b19ef4bd668b87bab89da9371de3ee10fd8c70cf867d2d7fa4377acbf2d483c3e07cc9e2113c3f686bf6f56e60f75aaf0bd933937eb40bc7197bcfe7a587c1cea69d6602d54a7b515450af6a68fef11ec315d57a96163b9a545b3383d60c5161d8e0967c1d157d6d2e59082f9fd0ca1b1389af62eaed7e966da4502424c054660621075ec7f6212111f492004bb795ca546343855110a24451aac77d6816ff8f04489be9c6839e54a1303f5568d3c92d08d365bdffee1a4ad252a4b0e74edcb45b1b9210f1621ccfe0765f910b8f31e1e685d06c3bb6847e776d57ccec5edef3a2fc52607efbacc9fea9e613904b05eea2a650984d65b9efaef60e6935734ad2686a5e42aa6607f81da8f0161e9ce9e6174fb52c342a51aa6764ccdb84767bad5d93b77666f56b7f55e452d961e56a8bae14ab2d9f2c078c74a16099443e7fe4d90dd200157628cfaf5d57496ec011eaf8c39fa200d453d23aa8eeb0d4d1b8a7c5689fcf9619e878229f904372cbd12038a3be6370e82814ca485dca2768ec7d7f158d8edfde00ed07521efebceae5b29d9f233868c7de4000249df816c69db9e62d872fbe10a9bc1fa2e80257e4c6ec1e91358ec466dcb06081a0022a4e79f0dc9111091805ff686b0a657b9600945ae020c944ae3b72f97eb7ac70209d9cfc3199a5bc63cab202ed5fb011662838899717480a629ac5c79832506772cd8e8138ccd053f697b5cd5196b757a0d080c7e2a05188cd75d539365a1e42c3ea06b700c4d711c8cfdc02694e681ff69d0da3760ea8baf3ec304c02d5587f84c5c7739aecf9ed39e1564c71b3a06000c9afe2b7a4733b8dd3c3d88a56b1d6fbc4717e294aeabfc54024d8cd9a106bf27e8797866f7cd4b0d93044f438a81773f8d59873a85d62d09a7ff86349387b451186bb1bd00d2445842e77473e4ee0fa92417cbd4f2cd6b32b674e18f3f7bc778c9a0355016bf2a99a3a575db5eb7050e78daf079e7bf4461bf04e6a2cb29fd3c9f26a1d069f79d4c6aa81df444685aae56d8df36f83db781a73caac5a8b66f29562bcd6907bd775b07a0486db5c63c559c49d418c8ff76cac9fe5c4134fd72f51962935c52899fdd042c158092c3745a445c8b936cdaa372b203e2a6417e4ad989e7038adcb545ee70f00e4b59a25f834ca1078761a33990305e5344eba5142b54339eba6c36d7a19a489557b18e75caaff5ba6e586f0fb84d09404ca13fe2b14a03073abbd3b0ca0fb166ac122c6b0bbb3e8177f4eda8dcefde8a3c4a344a10b0a67d9a08dce5f51ddf58c8a5d30e17e702d854020f23f905fc2ab8e30ffc9ed8d8155c814e2f8e5297124019d9e0578ac8eb28c6cfee0198c267a4c53461b830062e62231b0f4e74ec9b75654ae5eb7b00374e3ca9560ff88eb06a495d4865eb36ca2632f0e59934ddb2f8dba3a60db2e1216e916d9b93800647cfb84a3428bea9260d829e36363ed918058c1220cf01584e843e5aa92b73bb7750abc0a6c8c8edb2282e30c0dda43e0f9ee7e83397b50785e70df0f34243ece54a8ae1c6c7a2be0ba1ce9b6b5dffcf657ea46fe9c9bd1de44bb496e480e02da596b8abcf9916cab6a276195a4469035015078fdbec39e2dfa497b661fabc5256588c402eb9d1d82a587ae762ddda56c1d1e01b0b547859abdfce0d51e73a4ee6fd74bd91591f7ab480ee1c0cdcf6db74fdb951f860e83f8f246fb523d17b4f8969ed01f846be00b837a5043860c2a42e86f255dd53032a0f1cac54db5e6338c32f4de91d65d3ef48a5131e6b110114c9f59366476b4313cfdc256ebed2a5c680267044739358676e6abba037ba1e38bef267a26be388d83f68efe6bbbb2939f4b767fae991605486b3b2a33db2e2060385e92e0e610935812221e5008e9363acfbdef0ca80733f6b40be313c4c3cc7b9c8d2c479e233e8508eff1ab8fc1f0b2644c5a33d9782be9bd502f271c34e942ca29839a95ae75a9c6070ac028991ace26ffd523f0aa578e193c45e243b07f709cc4980078a72847d3e5452c13e708bbc0b4788c664d2cd1cae363b2b1d84753ac90112f74b5b8290c8a2f6feb95928ec6d915666cccbe7db565995bc42b09f9106c74d33a68c4479d82d6be960604e3087a9daef1003c35b3c0d02dc52256414d0538cdc3d31c2f83be8d4a212d859a4f8e1d4a89f99f21651e54a6af7dd1061ea021f6bda5e7162a5485378c0c8cc168829780f0fadcde6ce276b97ea21ff7902b1c372f6c026d762e0369202c8bf511de4d177ac0ffb4b636e52696fdb990a4968994d66b82210e072f24711cf135e17d55f5c4b36c945446dc2382ecc9fb39be34acb573e41e3a4b129a9f788508c42a4276b24a9c05cc1ae25fda2453ad5715d5659e41d07ebc68f538824845be6a847cd25848b2aa332ec8025a985d187eceec338dddd781475fc2d1bbbd368d2ec6b83c23d516a66ef5bd9f9e66477d06cbfd05d35298eb966152be3116589bd6360ecfb1fc1719f0aebc571dc9fdec9ba76b9b09b2f35dfdfa5a615d5fa7a114fda4b5f7f8ad77c89654d38fd02572bb5aa81ab2c7caf931240fc6f59a33f93bfacec963692c10761eb0f62a7f96f8e15dc23f8fa35de0adea433470696793d8ba3572e5867f990dd16886ae131738f0b57dd9d2d61622856c751613190948d184420c141a6a148db6a001a46aaf15bfc24812e093a0d4cd05faa0184e9e9cc8b4d6bdb4e0017fdc9893ba47d7c6528070c621e88af21b591cb6e9e25160c5dd66530d7ad4f26b9e596d7827ab3ea43b490716d334e1f4da9520e7b91e6d72106f02b4ad97c73412d495cbea2d1733e8232aea91adc1aed9f028d0ed4b1866f3f429ac029dcfd04dae4f7e13ecef9fecb6bff2f96f27d640fd3ef2bd3f28dd92e8f4e8714c5db78f40faf1973aaf888ef35dfd648ee81d50440fd1fc25dcdf59295efe0fd7b0156d4288537bd56c15a0b03940caeb89fa00b987144c0e3c5f15fa7d21897ff94d58360d6c6681b0259aaef1e8053d9cee309247ca888243a1e9e731b5ac80d45f4e941511bdacacb80a00240f2d42071dc0acd3f235106c7342498b8cd9831d3eda21bfd229f4709ab1712d310ea310709a69e8f92db19242a149cfcbe30b9b4102eb7fc7d45e44a800a57061868cd0a8f2ee8cda6aa38ee0ed077de61971070bb2985919c2840bddd8879feb9029d79266cf540a119d0d36ccc7c6ba498d03eb0be05a5f26c6a25567683047fdc5dfe1dba823bc1fe7cca784dc4f2d33884356f8dad365980e91733d85fdf12d03d3133704ab3467398ba0fc4b826e8ea33e84544703190eebf6ccc5bd29ce1c23faaca16e5af9e419ee226031a5ae51eedcd49ee677db810f6bd1e7a9ed4e058189b8fc9a39d6f594bb44b7dcc5eff6052752b37b388cfdb219d9296a68232589e76f2495877339da816457d09da2c57330047d4d96cf1c691835d24ebe1013e74628c2c895c0a825118d2ff6925ead265cb32ae3fcb0dd145c78a1f0dc7a18da0bdaaf5a18d9468248a9e4eb5334bc68a333ebaf83538d3586b44e3ee57a3eba32ec556c81969ace26b53709433a890beca7ec47972b51161584581475452a3175f1b25e48afee8ac4a4cb4f711848bfdf2ff7f341565e1d3e0563e1a5a11e90e13524d73bfeecfb69104c891f1fa0b08bb6ebba8d3586c88904ff04709d814afaaa835bff85cd679ab864aeff2e1422b8437b9102139483acf6d570f3b4de986db2208380e3b446a293f7935eebe6395821fda48a5b840057d5e250f8525c5ced8e1471e821f64801a0e9fa2c3109abadf1cfb67b5374b4a4c31075a8e4cf49c1c2ab87933198cd863688eba9ebd7432644af022bf3940d46effee17da09a226b5d08498d4c37e98d5f8ff8c0a5b8175c3bbda492386bbda34b9be1d69c1cadf5d6cb28a6c0e9c0381af74f1c620f79caa1fb2cb32729f17af568409c8e33e4f57cadaa863accba8d0be13a82fc0caba33ead00fef1804bdbd1c41dcc386bdd54424dfa9ede0519094ee7633e448b0107765973292e9f221c6a8add7c38149912110ca5526d8a4064ddfc93a4fd7e1315eb4e7d6dd16b7ee7a9ef18138b830b92f325211d0123392c46724ce14a4243d8fbf85b7b39f1a02ee2eb37f48c217e391eff837e0a1838ab3a9cdc14ed1196f51607367991c5e06ebe1050bb60830051ee9486c0461e461bdb3895a80f58ce95fb95bbededf06095f96513318aaf3b84d8a05cee9d73da8bcc2f077dfaf923cad979f684e4bc66e77bf743c0f1f81, 0xaf12323e0f788d12c09b45f454d60aeafd7c2cf56fb432681a739fd899c2e3257aff6096da2140e39c4872230b81c18d2821cef2d6475e66175438b0457518dcf08cce825971dec37c23e5d58ceb0108ac38cebda50ce5cc839f172f680f0ee344ae66b707fd98ea1fa12e8a06cb8514514a26a2ce3d42e436b79c1173d51c1aebc8c8536129a3a8383c9120b8fb3e4560b40378306903a70f52d9c5f14c452b784ce7deca16968f6db3f48081c1af76e77d2d9aa7001a341d217e463edcbe86eda005dfdfb7df51466f8e0c02d62429da4350fb5b2292c0ca2302af4922fd9ec53e052f964364b010b61ff68d9c13105674b2a185bac3e3d3164ec4af8c50d55f72250c46fdf2201c86c29cddc670e442a834c20510d72caf7cf867a7f34a80d5e3f206ae42da53764d85e03113f7a1b93914bf0e5048fc17dbf0c99f9729664e993e8ab03926dd8d8b2b2460167ac45e510887c3436c4e0b1c24a377b7750bbf8d6f69c4344d4aa8fd9a5bd6e21836a4117c6a1e01805767cf6a41a1b206deced521b9f70f70866ff6872043636c2cfb81f59f71f569eeed811b5f7cda21e680fcc56d2dfdd22dc5e4fa4ad3f9fc48fdf00d5a082cfbb383d1b01b0acc01fecb7fe679b51596d8393a94ffcb614e178cf75227eea595d3a723ac44b878adcab520a577d03b185c5075b4282108a7120f95de1d662aea1ba6c43367beac8be35369772cf1dd1aa60d941bf09c32bd3beb0eae3daf15f04e13e4a8b7c904f8bf9467f7bc8ebc20ba655b11afbb8e998b9ce4061bb7986c2659a225116924478440c115bcdf0169c9e08b6b5012d540abd0e31201a2e7b7d83101b0e8be3e38fc5b2efc074ab5cd9425db9de32491ac475cb265076c1f49b1cd7753456143de0049e06aaddbc2c884c41e252ebde971aaa822248b19c5ee820960b797a08c30fcbb68c884e1db91077c01c9f717a3bd681f7e9a120f2ce898a510ef848f5bada2383d68ea2b4dadd9b699dd9943858dfcdd4fc00afba1e6afc78d5f5f1085bf2c03383563a7a33b4c171218f1f339ddc4b5b1e25c1888b1be8516d5bdd6a371d1b2c31bfa78e1960b2538117b5372c0f71f371fa916f59c70088270f2b3ec81d4d9a78581ebed6c337346efb78b68602a2fd353383389448a968a58a20c69c47bddcee9f9c4da2b93f6672983b94cf022f15a6d5f8a80a3aea44c7908d5e8e3715b72dfa8d654f2c3f1083f68cafb505bed7ba6541c62eb7922fbdab24e6b56c7ebe5b2bceb872217124e05bb62f867939db9c75567d107e24042bea9cb7fe8eba0ba6422847bd712a55e232b9afff4eecc09680609b60d81421c068b550f5251f5d6be97c891bcc29ed1044ec5d4e97f462af3583510a7e16551c1c82c3bac5647f31ceb80783b5c0c6b261efa5ce4a18798066b09e9b550225d31c18d5a22d7b399b54b8327f2f0451a0b9e71313ca93b70fc0a45603b3858f0465034cbf2321bb16f03b325961fc3689f9257f93d9f58ac2ecd7d191950ccf5c7086c1e8c52a0d74fc86388069380138b30731437873378338ee02490fb68a5beb10f9848e20ed4a5b973cb229f8a3e9688a76b9da6ec7eabbb2437ac81bdf1c4a8eb2c66b67f3439daa52239993266068f6eb46083462058b1e432b6a56fd58af381dd88eebb9d1f350d02a748163e41ac8fa62d97608e9a2c9f09d89b3644b6bfe8f08c09d875bde5906bf19e742bf184d73ef1a0240d0e350d642012f597c297b3afc03046cfbc3f4aa66f892863f96f0381ef35db8242be8496b93fb9a69f09ef7c10909c50aea383507957d4f8f31c96ed2265c38259d6df87298689c9625bbe90a314f9772289edc2182ca8b57b7845c60930b3e65d93e8c3d0edb6436b3019f070da90f7eeb4315a1a37b5a6548e7456e3cfd711f42f8354508c5ffe21a3a9d7c042e9958fa96ce2b1f7eda403dca05d9ce2de1ae364dfc3346b700ef2e3c83f38a762a75ef3aee9edb85ffe7903e68d5fe32e2bb9a125ce2aa52adaec2e05b3e5a9bd5ece6e7ec42265447cb9c5fa431aa257a22722ca771ddf0e0f70ab94861b06f57e88a3fd7a47e5fa37578ca543ed2468820850d29e917f0f6807514210d2f854145af9ebe372e1703cbcaed15f9494a7298d7b484c6eb2c06a93756610b091502fa264a6b7e7786d8bd4d2fe8db687e10d54225da9b17aa7414c72a9745aa6a4724f2152a9260b6f6b2520dcb25f14143e2f7a8f84a0f7f98e9d78534d05802783b8fd96f1b6b636d489a5618cfcc188aa1f13023521487c718c0864dab67c6a3ba826f05486be078a5a2da4e6037dbc4b6ddd33a826c9fc5a204c68e878e372bfa7794e57648499c5e747233fdac157d8d0df9d5e300775c0e06924f958ad9ddca7423eac334f204d95ddd4a5003826dca727cdd7776b91cd15b54997fd17c44e38de06e2806b0a4d6b16ae6c62509121be1b763fa6123c869136e83f8616c3768d073b97536b37641e5011c1ce94e8075ab6cc9b02ea89e14c20a20f4015bd383501f21567ef7b3326f9c789e1261910526e95caf8233f9c392467eb9cb8d14a41ebeb305533b1405f9df64c3ef4b481dd6d4aa11d5905f37632382b981f4c9302b9c790f164a88155d6d25bf8175ee0a454cf2b3f7c714e5b9b5ec6730cd21f47ef4ae9d7e644acb8762f1b8c98bae459a19f93146955dd218a98f428d46c5b6d40b051e15e367dff2fb626441a3bc63a84396ddb7156df660a07852f9410712909e4a0c4a4a246defbe09e3bebb6a75c7954aeb165d7c25922ffb61e667bdba3ada76f214cf10a439e2fc17d10b96f449a3b985dfbdd841172c572ce804b002f263b0178e6f5458af776df0a57be771243727d55f5700b1254d743a78afece6ee58316a75946f38718987d0cf51b34f16e8d817e0d3005afcbefce281612926ba2ceed82139d78175fc4c04ed90c6d7d6b455f84b4fb0a66d0f439f6acb32990bcf086ab8c90a38d554d783f0960f7861ea8140e50daefb9041324daf1531, 0x1c97e6d781555a332e503375bb6d0356190f5e0fee414904a612b336232bcaabee685abd0a427914c049ca904a04e9e1478aff85112f437cfacc24d2e4a7a1b49d71e2653065526a92af606872376d15905d86b410b6045f272941e2d15476684927a68305a4066b2f37480f780943e09698010442172c60b267f339d84c7d522aef5d2185e6d8157182ec08cc6029356e4370216b21540774215fa0925840a0375f56005d364fa67e0d963c47fe4103f4, 0xa2790b0e98b596f74079f65b53139b7ccca0c6a6cd45c51bf7ce097e37d662593e4f07a0b48410b6479104abe1d2495ebcfecc959f1341905d3201a885247e8c26c1c6c19ebfae809cc58616f61e11658cfcd52db0a4aaedf7fd1ca44422b954ed5cbdd28253785a07e0e910667d475a7728bc5fa681c3e80c100f5b3b010156, 0x6d9b0128f4a306a189e6a8f6e9c4b0803ad68cd27593fab10b39309d79a2d4ed85169d99ce13f1a0d12c21f2617290426c6d05b16c4469a3e9984926af5b7031fa7fdd0fcee8febddaf5aedf306bf43107e66020f1083137c7c6ad7e449b686cd699cfd1967daec65be3bceab56c941373779feaf7f7a6a44ee15ca03be1f894a46f95bee0ff1ff88f5fd25076c7037794b72256517d16c21497340eca1eed58a02e395e716e9e6c65fbc44870e0c1530b2e4b71ee883c923113698b70fb43a402e8aaf56f588699032fae3bd43fc56da8e90a474e10057d14b539b98c5cd417818c1ca27437218f73c833ffc5dee36d966c0ece1c2454f6c1ae0dd03d0236cd2aeee81a9b55a798f5b11ea32241f9ac172cd79901232eab78f4d62618a68b856da8ec867da56b58e649e436fea20c1a58034fd0b715bff90249c695885051b21c73f08e5726e6e8e99dae89ed94d9c86b30920ba7d511f8b6ef3fe434a2169ff9119527e1ad2eda1398e4e99560d65f76f5f8205d3, 0x179c1535e4f1848bc5efcc51dcbc19dd82fee8087ee245205f8d7503b0c839eb8e12df225e75c0465dd32acdd73e2a425d3f193ddad102a16ceff619f85a91d60d79601204d6fb956f2c95fe055bfa9b138dbe319eac7df55d0a512dd7b012c919282b5e98a1f123186b39d12d71fb355ab30b6e6f0e35e20a406b454ce9b67c58d030309e0922f6db3eef0ca3124f3b3e9aaad66267909219c96bce0542727256b058c06c81762de6dc621326d1828ef2f5073e5327dd4ff352cf04decd9ca922ded182afc3deeb55c452ac3b33352d5323da6f02b71046f214a6fb6fb0b4eda149c1bf5bbc8417f809ca8fc97bbc7b93dce3ac46d2353556b17780627a0b529e9b21de128aa91bbf20b3b5d083a5fe0baf639664583ab68abb29e684cac6ab93ddbf9b2dfc80ccac576744b737645e4be5a0d3b94ab8add53c38a347a16e39e505dfcf49dd89967d09ebeb8c463116b2288cbd727af303f0617b56e440b19bbf004e35efa8b3f0b5b2d941ca263296e30da114883fade87f7b239f213a48baa0165bc8765b15208a20e95e086c11c47e532d44e7cbd7210555571a271443acfccca10d49a673790b7c4a1ad7727a831c0c1df3e3509d5ee01ff98581e4e56ab9a6892530b16ade3e955724e33b15c32051525e1280aebaebcccab4ec226a1788302383bfdfa52d757c16f8b79915ce1e0e01f9b7919b4f6af0a8095e8c0249e66a2ca8864eac471d33e154cbed54d48f88de7a6fe9ba90fed69983c490387867b694b19556804a514129bc5fbd0d5b448c9c20773, 0x4ee49cc1ff9d4b751b294eb9044248c7dfe31cb86cc25dc3f005f19d44a8bccbbb8a9d78ba900faec54c6f6fa21023b218d4871f2977215bc3d6f75c80f24a4e298dbaa36146689dba5396aaf226738e0fd33a0e6b7a5752c9ca7be92d7b324eaef1f8f922b7d9f4634663204965bbb7846ebc03cb7b14a4ae2f805872e8b7bd6b588ede5632737fc21ee78e9381c8d780b93ba8318dfb4f5fa4040114607da3b867f0ec98458daeb7f03e24181896165b509a6443d9a2f74b58f9c9824734e0f695b4086b17be53357bd68977d42a66384c59adcd208366e527ddd41c209cef893c3c614761626b27ffa33e754732fe4764a81f65cf9d3dc03a6f2bd2ba1efbdf37f931ec6205f9dd01f996e487bf6fed6acec8c1f81da04c0efcefdf670ccfa394b90950fc110104ee2733f56e8d5dcfa644f87a27b2e774f48a6f2a699d06cbe0a189c2dadfa36b70bcc17eb0943a43b4ecfac2b7e86b8ff8cb289391b99108b426297fea25b192f0f93ca0d86adbd76fa2bb58c123a1cbf12f5780f75123ee78d750cb5bf72f7cbd649a0c98a3d1a560c3ba4a5add8bfc8224fda132e8b87a6fbc903b5d0dcac10714ed71fe367e96a0fdea51c86181d9caf345a5133da3663f7e8dbab3d9e2c9c1fe0f87b0dc214e80f67688ba61a5381c333646329da6f73c5744b27f1a607446677f0389b171ddf87e8f6d0c6bfc9387c16cbcd6aec7aec0dd053e92938e5391519870afd6066fb16489da244b9ad705a7c212fcedae5a410bb0d9ef8d47b7fe7d5ab3e7acb5df0d99562979d3f10ad2e7459c3798855041197f7593050f9fe582b85f70b3d2ef7be75b76e386d4d5bf0dccdb5c1dbd0ac172b947110c381c4e5e46547abcf2146710a7a943e37e4b6ebf3d0aa989d52f1e71c7d32b832c8231edd493a7cb93f171c514fae4b052c36ad22f2656f9bf7912a56e85834fcd7a5b8b4eaeda8347040af5ba536cd79fb801eb5928233f15b9f39c658476eda814071c8cf6801a1ec40990d5ffa78c5951b6cbe40c61041bd98b4cda985df2d9d4162bf12f4d0abbe4103f4, 0x9ccf6b0916d1404b70d8d1e2ec53d808ed9767cb7977cf0ee30decc0e346e3bc7d93c6172be89d53ebb860873ac186f183913e34277581f67cce9612e25f6c9908d56daa2da6cf43a8a569538858c86d4fdc0718396ab18750e97bb615d058bd0a322b69c25803c0f5f54009c2abafb4ea5c8a7b00511731cc29593ed5032199b6398514545cc3d2ef4b101bd354cdb4303e22d8831e5e3b4e30b0fd8d761e71a7e4b8e7621fa4278549e9e54447e728d4986635b8d83046caa5416af7b00ee45fe37769f9b40a3c1b4c711868c686cfb16228bf631a2b3659ec6c3fb6a7417b5d819cbbbbffa1c7f8eedcfdfa1cf637b089c2160589b31363bfc5a2a007595aae2baf0731ec8994665502e3d8c39a06d5cacba8773a9a7bd33434e0f9576bc265a38e1a3079f5dd9cc4090a5c3eee844912d92824013a55637e65ddb3a2bc134b7b37f9c6de06479d778a764cb18ec5e488dcc2ae3f643d09fbf2866e905326cac3786ca10197f2b504b7bad9b2edee139f0dfd90f420514, 0x3dae55460d6468bf5ea9f8eb37087664c8efababcab20b722cc4415513b333d136c5f2f5e3aedd55fd548d67a58108b6d0f541db2ed3f40b60c2a21e84a858c77b8794432d15032970c96c5f0fbe77155a08ed6ba96cb1de5ece2472e8c34fdaba788892fe87ccde1913d5b1b594f1f89e8f8dee68f67bd2e42b791ee37c86c9594f95bc718eb543d3ba295318449ea99e908c73b8b9edc4beb5a03e6c4f4c632c0b5da536849bf251da3a0d719d173bd9e22e15ad2e59e58e94482f72da1696c35abbad4826acb1277107db80d481c50fcae8d421e1334560380d6d69937f4986d736ce0357ae4ab5c3c883912011fb7fdf6f1ea0a394b5ad6b3bceaf685c5384e98f77fa327567aec4417c1719569787e58e65cfe6498f9535f25044b9250dc693fe5fc4d7cb4e4f85dfc319c44076e198c6d34861e7400603a4a8548bf6a8c8b3b90215948141c485c7d0efadb4eeec81ab523fcb5170fe567c45115742e61a3c724d58f010b324169db979e4eb8c980769f46ac772391ce1d6acec75c5f4b233ad0ca58854d6bb251d2cb1f5bda97dd86b6b362a40b24d0c1f7a217d3da776f0463ba2c9bb0f5eb7ea1b89ce46d9f60f88a5351e584d032e66041ae4c5855341b9317158a1e215a420a90148d2ccf59b68a7d9130ee570e2fe8e9527909558f16cbc44e3e7a260484bf5b2cdde2b8dba1a2a3f479758ba8f82a8054463a3f5abdff7dcfcc6fcd30801829050ce477d857c9dadb43f81749d171412d56ba68c41fd72b6b16418f84345c991f710805741058c1220af516036de787e33be599a687d2ea85d88254e3f12983008c9b22f5b33f839d7ab05f0435cd13a63cef865fcca8b4a176649b623a1a66b7a88a041d5f4f28deff8eb73a01f76dfac935637d674ac7c9e525e893aae2e94864be50e0bbd2a76b34a97370a016712084a6e9cddde72eb847261a9f5a5d4a664a77aed19c89536e80313da38feee441c13edb00913dc1dbfb1308c2bed1f459ce52244f0a80946fa3681c6e70fe441353edfaa2b5868f9adaf21829286077bacf02fed9d603dd4a1e2d0b9c5bf0921a56bc81d167458ed9aef1855edc2fc66f55c4895da2dcae9d2295e6914c652d8812671ad18d8861d6162b1d5ce7abc26d02f3fc91125084148f1513e6e238ed91e968e22ce22cdfd193f6547333f1482c4779758cfb656dc277f921edb1dadcb2c278bdb4d00b0f5989b4294ec26a3dcc662852c43ed6b90fcd9d87cdc0dd1b53f406df614c578229eaadd7414e7340c6b07dbaf6c874289fa8cf0c5e657762c3ddf4b7ff99540d0166817b9875a96cc5042672aa275b1d9241f36be6385a5273f2fa255d4b9cb05de4ff5f9d4769df12a191466a364fb2179660fccc58b3a60382c9d065ae011ed5540ab9f4d5c03571cf1c7bf4558e7e80946d6d1b386c9ef5acbc161967843fc36b053fbb5696451a91b00a76c4a01eddbba75b683e885a0594341e1c8863be2f79aec7f9e2ba6225b0198efc01d29827c9985f24349b9655988169deeec100a974288327b50c1ddcad4d38bec7cc2478d497ef17fa9bae41a8f271942ebf2ff0f62d99542720bbfbdcf76cb553f1b2c227f0f4c59c14038e9f5e412666b88bda72971e95c2b7a53c36a0d1fd9a80d1ea431b1ff7d2da07bde03ee98319fb74ebc91da762a7c27ebe74c7aa7ac0f3e6b01084f45c4acebae1de1e82d0d6aca15887890e721ac99e8592ee2732e6ad1dea60e2291348f4674c1dcd0b425cd70e5f870910b782aeff28abaa69175a721909f1fc2ab346739cb68115406fa1caed994548ed0b32, 0x4cf0a66348ffaf95d7f211ff45bd622c4a57f36cb9e13a0e389a9d7326fe829e6f67c83c4e58020f477d5e2dca00903f0fd22ad2bf0f291c5e830106, 0xd4de67b8b0853fd93b26ff8558f9a868316ed0b7061c7d3c756491a71f42ddeb0fb10fec8fe377865ffaebb0a107a8e5f811a27b9e792ce961601dd6471768897e64d21aa7415422e8c8000aad00150dfb74f6c4972951c90c94f110242, 0x4bd3db8190321735463048f540034183fdd2e6f9b5724d36cebc170db22fee9bd6d4790600b5, 0x332b042ec8662e40c0de1d4ab8b655f48c40fd301fe81f571b14d531f32a841ec36b46174e5880f51cb024604faa72509b02ab88a3c37cbe2aa3b1909cf88c97bfe95c3cf3543d4a257e6eb8edd20631c99c5e32d15827e19b3e4f12fe237713ea894c6eaa2d532c05de144df34eef829096c710e222d7dd398e40712b16d990d49e5240161e73f4615afc2c0a2391e8ad2654caac04484c2e75c1b96daec19a4916730b00b32bbceebd8bc45fb636b20f738bd5ee9cb87dd26582e0a97ecc04bb21b705cc0e1b828a142c79391de8f528ec163e7d2e22ff6ab85452e7b881dc0721c5d83bf5be58581525a56c9e17e718637420339c2353bfb760d47e4c15acce64c4c1344b434709be9ed724e91374e638972b7beee844fa96da9181ca2a6f969c4f003fec90c2d602011cec98e738fdab62e87de01708be60931692af3aaa47564cb2c0f06c6d23d91cc1d8a4b01e917f990eb1fa18e92708201e131498a679d78afbafab11be369cea9b3e5f67b5bc119a50aaff30161981e8a4c6fffe7b085238ef853f95b5d64295a189babfbc0cc92f40ad8c4244f7f7682ddb39aa11258529c409b827338f59dc495b99cfb37695826cf90f6e9df42be71ec22118c225b986e96ea6bf022fd5e332c89589d031af07a486a7cc53deb116d4184bf1755d1af07d756d3bb66a1a187d75a43a21b660dbcbc66f6a1ffb4c68c53050935c46135723089d60021ba57b3d389b3fdd6d533801b80c0f39f36b21bbae14f2e3bfe555d7b38e6f8ec131a81ff5b66675c4afdb0b85dde6205801f41861c81a3cfa88afbcd8e73050546d605e331e2afb7fd18037ad88b1a368e4a76e050dce9235a8117a527c711fa9b23eca4304f4, 0xdef86e6572a762d61f180577cd92452f9bfc0e3aa15b103bda7b120c43943f2615fe72257a6b15b7206ff6010dda3386df53aa4b6f30040f7bf158e17a57cacd2305af6d3d8ded1abb85bef2fe48da6e3226bbc3f1248a20199e4e5e76f92ffcd20ee93832ab5c0cc8e425a11d804f0de11574ba62047aebd03fd32eb58e8431e34adc21d41c8e0e1951f5b56a024ffbfff5f78a4047a844fac614527a5a34956f02ced9ef13487af2c8a9f126080c15809486cf7abee43284d19994bd37b3571dd3c47af4fa84bce18cb54f08a4c1bcfb2b1b8a41dd80b90050dfe5dc6055305adb642cf2dfb70062bdcb6312f34707bcb0e97febe13d6fda4957cf02c512f2c913f40fa45630e7e8584cdb1c08843c3d38a9093077f299d28359457b8f2809d6759a3cfa8673345b389da2f76b919bcbda139ac37e186b02f82c103d6cbeac12dc96df6e4023ebea520c623c5bc506f868042dd1f4ec98997ae8481488e8b00d80a3ce157f9d4093d51eed5437f7415494a2cadfc6e22372c283e09b79ce8e24c5f57d5ed2dc1f3ab25d11406d45fc8e449859d9f496114a6a71f251e41b68526df47a1e3f1fa6fd5e1c22b7094c529cf33787fac62af417712e9febe62e10241d8db981ab9cd68540e33e031a3a240bfc2da5f3a7426e4dc4aa27864cd263feebf8dd859774e85d8458dd7ab5420691875ff6652a1851210cdcfcaa85184a445ce16418573ce34e84b5c110c24efc215ba89b2e3bab79b835892fdce799d76a4a68be40703b40b13330a1e2a08d3aa2195c774d2286ed27a50c67febed63cc44e54eb83ba93246705875172de51dd45b5c4e671deae591427db674f642d5b8df4d16219130ba1e62700811fc1db13f9f77f98937bcff707bbac048e84e390263d06340f57628a69283f43eaea1a26ec5d36d4675c2fd666b240b0b4c860ec18871c28db6098ee3281dfce676e05aef88c39597fd155e7a404dc260cde40228177c2a04d868410b243923602b7caf9b43d5ba5a19e5fa17f887816d77dca308ccc720a30a6b0eba7099358b11823c8a57eaf1455d5cbf98865eef911e51b1c1d4e3294bb6ac582ba6a21565a62aeebdb4e13ab495329b26cb78ba453c69a92fb7af0fe688c99101663557e6e59df07bc0254dc27b6be28f6d0d266096e8fe8462d96097b27cf5f32da649ee40f7210d6e95ec6bc097b76666e6b413c62435309aa8bdd0535db9f8e5263202d573d43e89f065e991a7e39a0188c83d05a6f2e19227024c10ab5399d656fc664b77b01f4682909be9d509d5a92c186df888534ea438abbaa4097f1ebb636936ce578cef029938059607063d898a9e93489bac9cb4740713ce788768d24e2514f64b0e9281b0272231752539760ddf757b8d44b5bc284e2a364f5398be71c26d41dbd71bdddcb0ab277e1ca98402d5ec102730b9f0e75a9c56efef68ef760884ed0cb6230ec73d5b7ae3a555b9871f05b275e3be1130b863f3bfea2e2676a02d6abbe99a1f2d8039c210301d25d289ae3ecca41b0dd49816f071f17f8f0b8c7d487dfa0a8d9f3d5471fa05db35638634e10250c0ecad89da082c02e46eb080000488ca45e2c296d33f65f71244c420b693c384356b98ca51ee0739ad2b005002ab4c46fa6bb828a52148064dfd1f5591bdc54dec43c0520d87924f51fb6ae2987a5af696e9efc7536fb670230b11d521e10682cab3325e26a28622425dae00feb7e6f3b0abc3bfbc8e9c2d504eef8091388efb1e34a56995c19dd5c5e02200f28b05d0b37c975a070a1227d465740588a67aefb22b31fed109d5053106d17990c0782fb7ae3d5877a62175aec7a1f5f573c86b34da30b68a8e477edee416fbf29234054f79d2f5f47d83ceb317e3cc6a273c884e5c2cab941546e8b896c50145965b132c827b34f0db3cfdad057c321794ea04f2a79ea89089fa7c5d1a1bed10790902e9835da64cbfef18dc0b09ba5608c014ec296a3ce651bf8dfa63aba481d3c63a8d4f55490e60636772e8bc23a2cba38a54844db7d37dce2271908bacac7e3f4128d7a2d70019902b3ad42c1bc74a40e9e3c955aed47c50bf861cf58e8828634ed3835f75422f6330430e7d28aa2656f7b9b593ff312399a0706cf6f7f266bb758f6e67135637e49a698b070bbb7f1de6c69db597dba9ecfcbc038cbe27ab8285ef2df3016476af69f777b782a554745d5d0046b780873c73f781888a58b2b417c88eaa979f4f7c1f33fe5b6a079fde1a2922be18cac52f5cfbdde124275c9ef28feef4e45752978520a4ba290656ab0dba46d2b67e8ea338fe77e318ffc3f282b4f9069a16df8b7644fe53e1ed9b59fe0865486484a9b4182c0563ec14775214e781f4b28326215437f19c9421badea9ce02e11e20ccfec563239b213a5feb2c7cfaf279f2d917ca3fef2b233a84f86dce244363d58a6ecb4fc608c12fa6b2425558f4a35ca18e0e280f7a0563d5a7fd90cc17af0015b4a21b5862d4b3f8dd8086c23d1bddc6c4fe2b2c3a72268e4f6fea7700d34c5cfd90981bd15e6c64d6273c5276898ada7a976f6bf615c770b89dff05cd7df76130c5b1c658b3c452d18fa8ed5551d06377b6ae6d293459bbf3a76e449d58e042f913778beb47094ac8104960af8e4549faeedca053e1263feae6f9bf2e164d2e8af5dd401c623cb895fc5ec0372fe9e833eb9e0ada1305a892c4658d38a1332b7e17138c2543d6407246253220a893515e6d23c99bc63e7601d8304a2fbcaf1fe36c6be65c1c06ecc1d718c07e3043dae1771e0f2a7af6c831c1dc3332b7fd936ab4a927a66b5a1c76c7f6a443c39ab927d46fde76785a32d10dacd0e2cd7a8ddaaaf5df02b62224385e35d9d49e4509085863af21f7a2f7010dca10f1f4046179ed28d450af84e36f8e30523f2c7ad698bdcce0480a0f3840076cf344c02d9f70d8a50c875dbb64a4e4ba7861bf84141431e3c178c081e766321b1cafa313122f1b6a087a3c0db72e351e169746d94e84433cc9daafb04e879aec04993bef42cd021106766e585cc0ae426f923def97279115f1ad2b6ff1d4a9c46a85d40ec63c01b423cd01f9185c262b0476a906e5103edf6e5c9a09581b34e4fb731ff8c67695a7191b1c81a725272b542ffb3fc35471ceb436a01c41a02712f6fef565f5a733dbc33312b9ab256963d3b8637ddf7f58a0150901c4efa75b57bf4116a10401291427f5f97284dd7deac21ddf7d9681c884eca30a20dd7ed765b045ce65310afa2fad0e079649259d8a21aaa9e4eb2ae2a0edc5fd725b1d367eda42b205d5f3682ee3a368b5ae4702681aacdb769f568d44975671e2b42e28f7eadf7c467ffe9ec487ff11a1, 0x9c95a2161b26b14ae94841bc911fcbb9bf27ed0dc0f40f3273ede7e4a971d0bbc0c7e9b37e245e0c4f319f1a320b8fac90743d8f46515e3afffe8285b7d402d3ac7ab377b0900991556719fed5842cbf1ae488dd5e5e9b175d8b959d8e7cac2c0e813210a9a765c0b24a938aca5ffb58c53f5fbb13ba2f926e8f4ba6d5277f52ccadc7ad951c5974d3294b7855f1ad4f936eeb2976a6b94f143b75409b61ac41ec0c32b8b6663dad2a23abc7a794e91a4c23e7110340b4e702907b9d30bb3ca65096dd933d62277e723426b737e9012cb97b56a2ef4452b958f18edc41ff16c1f106f6044069066ce02ff924c1c0f46ab77f74078a6534a6c6dafdddd69bbe6fa6abc6309373b2b45a3da83894cd030137, 0x62b31f38470e60874200b3bd804c4a26f4ae79f0e5fffbe3540f0c7d7286b2e7597355e7d6504cb3683782dfb756f3e14b92e2cdcb16345ae0c942a00f56e19f854bc2d23f446c02d677cb6e751605bee9d9c3901be90ced9e01f5ba14c19454b2304d699d8aa8bb6c9c96d5fc2cf9d64d7ac016172163c74c413f19709f0464580fee9968937358dbf730dad7c6aedd5ab8037b27453260b1c747bda5ae203d1586d5c9b4169aec888a8deee400136b1c2610488b6495d405a5100591f06693b0fe8948b438c2f199f91089e620d2eb09a02dbda758b443d7178fa56883ea9682147d9aa168cdf1eb0ea3ebadef73ac99415752609f7531875a55993c008499b5161476fbee4909f6b932eec77eb1c5820390640502309008ceaa9ec722b5cd07f2fc32e28e0cf2c4b3f353bfd1413a91a8ed784d5205511fc154642a72555db18133481f93e2696f1f095e9265eff20873b2603bcbb885dae7b2b4a47bb84409749b88b401b3f53a6bcc98debdc16d9be57f5bab34519f2b9b8c92d3414088d0eef5ac682e724a8ee24e348983c22a2d608c2eb3333cb758183122a7ef73168c0fd2c450fcf6a4c3e2e178b05899022dd1bbbe2b981f817820cd34eb93bcb44af617c1ef760b11de689b4bcd88aae73550628f68113ad261da8db5f6a0f9fc5e5fed8fbf6f91aa9d93d44e0abb1494476cd2bd672d3d813ed92d0e762f53eca5da589f0cc9fa391ec4a070249f671a78cf15e071a75b6bc78cb5a256660b80d1cb50c57d50e5f92ae9a53362e67d93d0190678e1366fea555273c191f919d0485eb18d5e84e205ddbaa25f7d4fb9f6386aa4f24053d6bdb93800c7a049d4e5a118f7a44831bd976c3c576093bcecbdfbffb83c8a8e66f20ad4c126de7d525b617a29ff6084665a90cdc9512deee7ce97a09fe1e29b24ceca84d88e1a278e0ee18db43c17d48fc2b03f902289cc12dcc35b252c6d31cf5e7f42ba6ac44ad40f314de58cc153c586aa86a0486c1305c9fef00efeff031a741ae67bf914d76856ffb63e79070b3b092073ea727e955312914d05f5a0688ba8b1c1dfee2d5fc2e5a6f4ca3af53fff3f42e2bafc6fab15a1d16711a6b256b5a914dc684c8d68aa12386e02719e159f8a07052c28a16b4c3a021263780e2f4a225e6e720c64550f18317d03ed3ffc0a0d1dfeb5f8e8938451c328b41225aed418c9093cbd8bc2a9f6913bb2002859317af5dc770c847b130098b1f8f797cd06fa7529199c533509bf3c75cbe7d37936cf0ba3b9239f7c1932ce744109d8483a7c5ea13feb51777f323c9e9d6ba1ad5ff413b49e9171b5d201a5a60bfb378a88c99c53328ad9d9e07aaa4c884b44383601264d373a157368080a3a7474cfd4b33a90a4d1d1a0a0cf2bdf0f3237fdadb9efa5b9349542de1902eec95d417f4471bb94051025cb6fa7910d6b97169965723894706337ada573b9a89976b1c67ae9c8b87269635ab8f6d9b726ad70dd19c71297659a411d57f9958c68ed6b17496c2de400c61bfa50220ef203d83003f624f321a8b42b89c29a493aef3e03a60b8b5e9248dc6f9d0cac6ffb5b72ebc049854b347dc01bc323ac261c8fc8f159ff78701647b13470762dec21cfad8588276499416dc49dfed1bb7dbca6d8fdc14e410dcbefeb957656bd00d056417cb82e3550faf8295cc465dc9ea30180c29e232d4e19b161db757a2d069c2cd2551350f79866ae3f49009349e7a3284dd7c21d9dbd376a0cf51e25f027711fbcf0312ab19be1d276d578f349b8d1610225ea95862b9b6c6cc88e1b7ff9f5f2ecfbda17b1da2476a7de70ae37e447db789f9131332c54faa79e54f56d36ff5ee9c90b0226a89b721f6b06f456cbe03006cde9c21665c427fab95e2b2a6474447771cff1f11669b5d886b199e0a92bc76493162a1c3e2959994d4546940b0c4cb7789b20aed5903080a312af091225b46709259b7c0439fcb8eac5a7529276420cbd7e0b897b7a303a03c2b111a7f38c1baff6a81394c94a1d09fd8721cd37df1931d30eccbf728a2f7afe6ce143348899f119825f5611573f784408872052985d1c18b0ffecf4727660d23c85935c7f10e69ef271800e930c2837e34dd78e8034c06142b3891a26b311e55948d519a300f15ec49a9611fd99b285002fddef7d1a048b63551597ddf22033329882ec1ad2906109d2984429d5fb017722eae66f2a541ff4188eff824cdce6e556092795f94fcb7c6bc1513ea41063669c6dec2f5cd49fe6a3f853b43edf5b07090886b6ee49720db6f1473fe96c402470b4df250ef83fe63b6cb3ba552489b4d133dbf377572e228b106d30a78444f13bcbaac1c94e26122151a6104fefcd23cdd9b63dbe2be82929da94e137e9035775388184a805183ec40c53917257a2dd0743750d7febba7bf0cbc22eb62d45582823ce26f1882cd9ea2e9e136b226f2405dc6af6bb22ce6eccf7462909eef2c088ee6e2794e157454bfc0d2acce7108621625c503e136299e606461b200e6757d32d230411fa424a93a846d1cd0ce450ed9ea7ceeead5484472df88c406e2ec3ee9857debc9a24997fa7d950e103b46a1ae2e6554a917c1dd45a215ff3afeeccf195f610a47996d1e33d6909256dde0e024b94c19b80bac1a299ca24dc7591bdc5049d1172f1009ccf2ce7c3e0ec586b48ec236120116545c6dd53db3155ec7b66cc7c39a1b573d076a27e63ad879b3141997633d43bb6654f5d82bbaddda181c51ab17b0f57df75dac2ef363090183d496c4f1b0cf4952a448183f28ffbea254ac8e6e8e5121cc17f4e774ad843a9eb5fdea39d2bfaeb09dde85faec76ba91de1efa351eca1c457a66c824c20c42d240cef06b46bc9822127b9411b2bc36dec92fa9b46aab35596ec5135cd54868dca398233a0280346801d82d2d56e86325f279fb5fb6bf96b16cef35f07cc197106899755b5f29aedf92c7b11bd2ac174652a01fb70d54a9e7f2d8b3f82c8a6b2af1fe1cf6c143a389034403f9e901210515a5c0e0484aeabf1b00cda03c8785d9490f818979dc0dc6c07659a6d29e6534099aa4004fbc47969bb4cc344b767eb4ed58281429419fe5b51b743a3c43f9bd03817b039365e01bbab00cc4dcafd379a6382afa27423ce76d092a708c034cd2b140e92ba77fb2d232992278a5c09b9b220f7bd90dd24eacfb751652c4463f72e0010830b56be6f1e50cc27ab20794e17cfcd1db0c0d22584ac952d525326ae94dccf90df106564b86d0f4ee95062d77bf14ec331df7cea7d865bb9c1740e2158eef77372453af921f9d976ed581c2b954e292c205e3eb983e4c816bfcc46cdfe934a74e0a668f3e21060b7fa09e51d895479c4ff05f593ff9a52bc6ac6a261076b93bd83a82dcf9bffad084811199ee636e4ccd81b87decf337129c2d027a389eeee4755b237bc8fd7907c94e824a3ebe86546db6096f0553897e23dd4d8b54475bff1b50c6c25d7ca3c148e858a506b4e0b5dcc2a0d80c6b0ee5a91f5dbc85688cd0a3dfe58132e4ab496e79d7996c642da987faa630d3549cbcdd6336be8b6439f8ff61a893f650d2eddb5a6239021ce3ba0de29179f55e4fd47009a593b2d96fc577282627f977346e51614c65662e948de6c408bf332a0cda833471ca76c9f70bda317d90ffd14297dfa70504b410b1219b08d27a069488bf32e323b6f6981b06091fcb6252b0d03cadb83df1653e6159f383a9c030198948b1674f641ea43b59acca3623f5960cb1bc23ac3f99655fbc4e27e32afaaae4f0f2c16ae738d793765e2bd5088204a0aea5d5bd993596cb76f50c5989faa5cd8e5dd54492696edd04461ef2925be57f58f306b77ae779b8ba1ffefa964497e685dc44527e8431bfcb9a484134e7b817e53213b50465000720de2b11b2b52bbda34c098cc9db5ae328c2ba61c03a97a19478e3ccf43ffe73508f6bfd9d4e3c377be4a4f56a54619dc15e9af623248c781e6e69b01ccdc2e92a47788782bd6a09d4a32095a974b40759cd31d85785b0ff78a45df2a07ed0bd50ae427508372c3fb140f53a6c8b62925c655867a732125797b4191af9c549c856d5e1d9477825d6e9c3a2406beed2f8cd17baa7c02cab0d1de9016562fcc2d5a9bdcefee4fd7bb343df3f8748a8d5c42e4711535576a24e84db053baedcd69849253d7a4e952defd4cbff6169605227c4912c0c63585147fd98afa0bbd0c8d53b087ce310276d545a7f61f7083b10707dc2155f52db52642b9ddc33a59c473e740a53baa957eaead9319f256ad244e95bc898b295b8eb0965976b07e91c49f12a160daeecf31a7d20cde9207b11f0a3711baa9e3ae99253bc3a2e057ce43355a368e8b977f0843]

theorem t12_b (a c : ℕ) (h : segR TR0 Tb_0 12 6 Ms_b gs_b a c = true) : Rng (NoCfg TR0 12 6) Ms_b a (a + c) := segR_sound symTR_TR0 (by norm_num) (by norm_num) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked_b : ∀ M ∈ Ms_b, NoCfg TR0 12 6 M :=
  Rng.mem ((t12_b 0 1 (by decide +kernel)).trans
    ((t12_b 1 2 (by decide +kernel)).trans
    ((t12_b 3 1 (by decide +kernel)).trans
    ((t12_b 4 1 (by decide +kernel)).trans
    ((t12_b 5 1 (by decide +kernel)).trans
    ((t12_b 6 1 (by decide +kernel)).trans
    ((t12_b 7 4 (by decide +kernel)).trans
    ((t12_b 11 2 (by decide +kernel)).trans
    ((t12_b 13 4 (by decide +kernel)).trans
    ((t12_b 17 1 (by decide +kernel)).trans
    ((t12_b 18 1 (by decide +kernel)).trans
    ((t12_b 19 1 (by decide +kernel)).trans
    (t12_b 20 1 (by decide +kernel)))))))))))))) (by decide +kernel)

end Case3
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1182.erdos_1182.variants.small_values.R2.H2.R2.H2.R1.H3.R1.H4.lean
namespace Case4
def Ms_b : List ℕ := [0xe0380445430c0aa1090514a09522a09522a, 0x2b02b0d452b0d4a2b0d45d4a09522a09522a, 0x22a2b0d452b054a2b0d4554a89522a89522a, 0x6108a89452b05422b054594a41522a09522a, 0x3042a8c418b05422b054514a41582a09522a, 0x2942a8d412b0d422b054594a41582a09522a, 0x18c2a8545a30c422b054514ac11a2209522a, 0x14c2a8545ab0542ab054514ac11a2209522a, 0x542aa8545ab0542ab054514a41522a89522a, 0x412aa85452b05422b054594841522a88522a, 0x580a60580a2aa5548a5150aa1550aa1550aa, 0x1c0260580a2aa15c0a5150aa1550aa1550aa, 0x1a0260580a0aa5548ac150aa1550aa1550aa, 0x1301c01c0e0a61562a84588a1550aa1550aa, 0x2301a09c060a61522ac4588a1550aa1550aa, 0x230230dc022a21522ad45c8a1550aa1550aa, 0x40ca305c022a21522a54548a9518a21550aa, 0x20c230dc022a21522a54548a9518a21550aa, 0x581301c060a215a22445c829050aa1550aa, 0x5c0a155c0a2aa15a2a1554aa1554aa1554aa, 0xc81a01a060ae158226550aa9150aa1550aa, 0x300300c55caa1552aa1552aa1552aa1552aa]

def gs_b : List ℕ := [0x33b2bc627209b078a8fd45bcb34232b3a3f5fc3a70e81e1e61efee152b2b902041befa3827924ebcf1a6c9123cffcb646e4991d10de7297e9d1af70da93694e263d5853aa149afcbdf109312b55df063c370100f6, 0x420792428e4e76f2bb497c81cbd0c7a867854e2dc7d967a70f700573f0d94ccda16034178b9dead23b53138428f90410075, 0x8b39b26fb136e37adfb85258fc6372f676a67bf8fd01b87d33b8a9d70a1fa7580d049e93bf49cce9ea87c8dc4d4ec5ea4c73f6a45ecbed2039a5ba52c242a2142bdb21930bd3b98294d587c808f7a33ce5d62dcc4bce79e749d7c63aec885eafe18ec149acd8f0d152a378d16a592943db5cf0088c66b5e7858e9694bb403cc30087aefe42c028f2e2d1f86a961caddeb7d8975f633862ff60ec1e9bf0a838101c6, 0x3998f938d0a4a45d8becc76b97a7c18ad41eb66d01cf01638aad4ab128b10a5c968b08a82baa2cf167b8ff13ca41c29fb093a0282354441f9ec59f117d1e403b225653173fb7da00d2f56017f03c123f63b7cd43667a201f3930c180eacd2171f19455839399ecbc2bff3511bdbb5176c9cd8355ecb4f046dd67ced88aee0c9c104b67f57d930d6f41d377288edfe2ca0617ef4ec1d17940f39eb15d55212d4e1ccfca23c881789cc6195f482160886e971247ec7ba9ae52b4125336f7d19d9f4791551988756707d24973ee47534acc1c0b10bde753f46879bc5bdf68f042a4005bb4d9273cf934bf0455650531fd6ea7177e0abd3b2fe0b461cc074d86b2025864c0a1ba15c6872a69b61bda16bb2247ebbb555d053fc014f192b640a771b22786b6b17fde09f4c1ba8cf4e654ae437d5403e427f3a0ba794d2efd5504b539896ea3346f9bd033c480c12fc906c0c49ea2aad2c9d188f25150898cf448bada0b5f01234c569fea189fef2ba69e0ba06156618653ff930ece6154b315ddcdf9d516befb28f38f621810f44ec20cd2e5dedfde6c15398e5ee179da1cdd9e86ba08a13c1bbca962b3b40922528e2a04e05e7ddcc674c99c7a8bc03249f1ab81b63b167f0d06df7aad30163b8f332d691acdb15f0d5dc00de4ca034150433e7f28525105b27e72eddcb32179fe3d2a5bd23f3bdc6904d88cca3390d31a27227a22f4fcb062545a6240d5f30a84da097f682dd2322086c6f0d885ccfe9c56c74662c9c1ef6358cf619e77953f98b1f665c6e1429d00e5f8d5878bce8f96897ee9d43c2f0b5315568d9d78db1f940a8b35dba42ce3b30ad4d1087f63b0f1b7d71fc49aafe1f73c8abff7e4f68f8cb8b7441b40922e6e66f21b6e2994c12c1d0812, 0x595790c68199c2a435d677ee3ae03782526176d20c4cd9c66259e89f0e6c5ba900442c85bfea850672bfa9729d11227d18ed7ae7df1b12e0d5b7346ff8743114896cb06667946c3864a189697ed7681ecf0b289160eaba62b5ee70de52b385457b9177027283332498370af28886b7e8e9007b1986e5731b861d7c10b28c02322b85c89570face95b97fa3799c9bf8ad4deb973d4932171d78f2e0d14749908fe8057b6f88b25b3352c7cb2b1c7b325ebb6dd293fb735510af5caba8b0682340439e3fb00ed904ba443b01b6dd84ead4c05aff02e98027b652ee8ded4aba8321284f01e7437bdf4e7160f7b0cd0f118c174de8cce8c3ab15811eaf8da39a173ed7e0358f82237773c876fba3535324d6c77e0587cc8a3e2f5b5c24c74f756b77a5a597bdba25b936ed638724d755e0001a68a7eeab9d2af9c392e0136fdf70855001376c8d7638ffc1dcf4a6aa633af97f210a2cd293e16fcd9b5ec924aa45b2fa054a70493d21f51a7fa6369c786f3e593b9d4d0c35222386cdf48547a39db8b7afb1b7d6ee645119601a9cf458418c28b750df82eddce73e0ba4482889f3440d3d20ab9b8957eea82fd3b281ed2e760b97d53faa3f3f5dca0288db11badc72d81f2b94212a7dcfd1f768c6f2cebfa25baa147d46f23152c997f1e956c1673520e6d9cf18a2bd85c4969cfa32fd5436083b2604163e3ea0b161f3f50ff1df75ff3e482df07018d33134e2537914c44b0b9b1b3fb515f2d0ba874fd44b3a5acf726c2df378d8813093489a15d2bc32cd2154bde0799c1c659521938c0e42de261b56155939a5e20b4fced81a0bc34986fc9e93019cf9d18d6c93dfbf09c200fb23c3a30386b192c4edf1357da2707e6c245f328a82056053c45a222879a18001f51559619baeae72bc935153d71ef6cd0dd6e68ee77a24fb8b40e42774f5adc7af3d35ed9710dd14bb7ccac31005d20d116316fcd75714ff279c76e96af38fdc65011909cdcec814405a91d01edd78b8c01eeec4451792c4686175d8e5b0e25bb64f1bb83bee328f9261a61535aee06b78a90863be1436a8c23cb0951bcfbc9010ed5ad53452a52ce20c0b91dfbaae6b0e3f982d091753868efffe0abbe78d5ef9da4d1bb2f265d944da56abe339eb998fdedde14b6de01d040401703571198c381d660c0c177cbbc32fc3b73438c678d21f983d88930ba3212c53441f889fe0e1c2b9a2439c7292bae17e385a3aac9834d74feee0669988b3b0074e235154560650b97605a634e5773b8afc74c109f2980b3eb73f481c4f60a050c958e44189d10d0ce56e1e6e1d8088b5c3bfa36bad6b5ce607cac9753d0260a5980de99531fac539a579a8c3f79ebb17077fd3c293b14dd59035f4d6cebac6f3e16cfa600c30c7c57af9beef16de80b271d13a93f8183ec504d1bd9a1b91628b4ccf4ce7d041024e8234fda44667165e340dd0af3ef51518a9d4012d466c9524a1602e2fc52e28675f4aa1a5b9b50083960782fed14d775e8aa41b20cf3b11e0a5a8c87e00c93e4826f46dfe4f5125f91c43c17b88a4e44f7f27d31c7705653f3319d577c24abdeba1e82316b70182d6355aab5666455783761378c70249272cc95a312b48d84d4224450cf9d24d8fc2e79dedaa8c21e51b5245d4736af16090f41529bec66dbc13c4e51c5968a515c3a390f437967d024ae2c4fab80dc8aa91a95d7ec099b7b3536a95fd9c897f49d9833a7573734d0bb7bcd6c85693592a0f8ff062f0dbf13daaf4d3bb8da36ca801f87baec2c149f54d4f1f479b6a441d9307a8b9d1a44de6ac0b8cb21debec71e0ab5ca784504e131f0cbfe855210f7cafae074d9b10ef58eb5984328b5165842f816c57446bfad6e1222d8657f362eec9d29159d32457ae3406d9b15aef99146f70a67a8f3320cda3268604d77d4866d58963bafecbf6a47a57c34e4e342b940c55a39fae3051961a45812dce5087e5a4ad104a4dd98f5d3e361c6a3aa1c04286352ae69d5848359cdfae0bdf0adee7c0e607492da3661896a7ff8d76ea75c5947b677e2f12b1, 0x9f576710ec811cf35ebb93355fcfaba9a7f3144083ea3a78a6aed46082dff94191d680914b4bb195b72fbe59aa0969c65d9b48818ebd93ae9d04d09fcd187429f8e6899411d9ea3ba3653f8890314c90c45141702fdd00611b2a2d4be1a38f672c3f36406a0c46d2ea3807529d117e544276941d64e24bb35d20784227a7f16c43c239e6840aa17520aae9407cf3a7859c4d697e0b0ec9a52e662cb81f98524f4956430cd4d1e9c71b04e0334c437a9dc8e8977f4baba12a9b7348d22363769c60f71ac62fadd3fae7b512d6fb285237e444d7416e46fd148fa0e73a807f9e1a7eff8b10290423a331f1ff81b13af49496f095fd138476d1419d43be9248090634fe1124fab260fc08dd5f4eec65b6e91756d3ccd908ace065167d95f97e14a82aa8e896c896307cdba745cd82d73c54002886f39eafc37a1c55418099fd2b0c4074093caafa3c04480c5d82274c086d1e5951923fbdc64bbb70ce325452cb2e1a365781fb4331125fdb90a77d4f530d3902e6fdef339390283cb8c3641da3359350e56fd074eacf2a269fe0a8c6ffd32e0ccab9a9d77e372e2e722653cacdea10d88f6a7ae3ce8261f5273d98672ba767b4c1cc845dd9c2985f5b0a7d753889bdae16bb0f9a34f901d1efe400640b62b58a72c8b851d1c89056b2a8c0ab013556338c24e06e7cf6cc6670261a7ee8555c3aa76e913c7e850ff7dfae8f4d46b77ebd683f04bc9be31c5ce061e2868287401eb4649f1426905fd8cbf5887849f57fcd6f840cbcaaf8ac912f6100a2462ee4a4b1d380167cc298f4424b56f1ccec49d9c2630dfb8bd40dce7614388160c7c5cb571f63f3fadcc6aada1f0ca5d983da556baa7f54ba2de6abffcf342b588d30cee241b72dd4a798756a2a853de6960cea8553e3bd6d23ef50b7b77b7bfe61313865fd91b72d35d74d6db090b19428cf3c23c5df6ebcde1e2c2c27c6600508e3256f993c773f8a96163ab7ee5412e19a5ecb4d51c1c77e30e3d1c18d5bf90cd3304e5e455f1942d3de87eedd3dbe48bed0e27e4f7a27ccb871cfa42960e5965d5df6a299c5d6d0467fa54e59deb892dd11247188723b1e809e0e8dbe292d66e7891e8ec4b017029e06a198083c8a52ba7e8aaed29bd33912e9b61e31c556a723a29e90092376a88ede18f8a2db0da8c3dd4d216a1f00745be267eb6e24b14f4253c61464db29907cb9f57e9a56917982a1e1e8cd777ea4625f5e6d5258e0d1a7e4c900396266fbf4205a865387384c83887a034056fc2309d1eac4539d479c381da868a6caf3e3465c8261e684360cfae96dc5e72a97fc2dc21c718854d09d5cb6d9ac451bf72c4ce161e0a5c64cfc904580872df45bea36f414b9f9bb7371742903a31aa131568074002bd49ee9774aaf6dbad257b6468bcc266414ef6a5cb47d132e4b726ffeaa91edbfc5660a6475a78078caf83318aca8e34b07859a49ac2b82fc228cb8923ce09bc0cf73e8750678e537780d35016d5d2244b25e8bed3bd2b588d59ed3e29dcb989e1286d901fe1828d0e4e361e87f458d17e82312de826ed4516186fcc41c41802bfb643619b0370ca4b33b22021f2b7cf7d0ca21075eb52c63d68dfeed6c61649434c7993b8b015fca5c1962e81b4ac50f674e88501461eb36b84af20dcbc9a6c455e31c3560ab96b9817bbcfbcb5b80601ca00ada2348dc21f6e2f5200f20e77f17d61b66aad86e39ca9928a833e0e31440ceb5c2174c21ded1bacae954d26e4245ed8ef9835de239f02f05029eb8c5588842bfab99cd77de2b2b3c6e9342ef175895a1e73c2fbad56e9d3861699e1a8b7a7ca0960a8b97fd1865203515f92b084e791fabc5d9b3890be97ec7a1c2103dca8ec2943ecab965fc4046e775847529d72fe7402c78e9abca0ead5289a1e567499f69daae542d62e0898ac0835bc3ab65b1bd11c15b92c9f1427c9a40588887aa3f9d11c7343cc0cda3cb73e8d3f875c12b86e8ca5caf9aaf7c5505d420fd494e5206ebe232e6a1fe0f81d3a0966a000decf9bb84709bd148c1da7d9b78cb322bce9756aa1876d29e1b4ce66bbe88c1f78bd84886553fdef5911655a52e495e0ab4f9329194ebb58c288d49527e9b7faf006d5d3ba6abf87dcfa2647e2922d2503926e98583e3f3689e3efabc800dd4e2a5db0dee87d6ecd405e64bb9b01acbf18e741c5ba71bb7b230120e0549d560c5e8b69d5577af75698c0c7801ffe21ac165618c3b56e1a99a4928b7039d441dd17025634800bedc885438fce9fc1d1f23b4a21d54054f70b48d2612e450b0cd8d84a40372cb96e06c619df4f35ec69ea4259cc926130b14c8b711ef0d4c925a100e8f073c9d164b451b05d7fb8656b6e75cf8634c77e70f2b6d7a03240af696947c995e0e487ef8491101, 0x16360cccecae2670b9e697743d770d830101803455c3248275ef5d7cd8c817f76eeda249aafbee02d0d75afa1b3c21c8550febfe3cc4d404fd62b298862a32d272f402e467bb5654bd0d8d8bfafe493d7e12fc9dc5a6fd175dc43bf814b2b535105aace79739ef2953c1834d7a25ab2948725095aa69d45b97567f85240f9f759037af44c1f6a542505e3f207a41023f3e083dd2b2040a3da320ff742e195ee8d7e73f024d4c4d54ca1e985e7b2c311f31fad7ba6dc22677da5b5cff635a446c8d8e37c16da3462f2d93e23afb7290f7d6ce2305cbd8ae528de4ccbf6a72e2f74f925ee43e72960f1075f3e50b148655bdf1d0393cbc1c810a519cba728fac3a19fc8fe4c9bb0ef98a7ca05c6667626aadab2257e804ac28ae00bfe7835e8ab8f3ab55acfedaf4934e10611f7cb7def6164e45b27860fa61a43f5553b142326e2f5dd19aa071a36d6d4eab6c65ff3ab8f14cbb8e4a80cfda88459a6956895c47bc221a65ec43ba71b4ff6eafb22a9329e6b405b933ff5c5f105c3bd6815d1ed3be37df6d9f9cc512e94829461e69f22450ff16c078ce9f9738f2c18d5e56bc8431da83e3188fb4e6ea8b0fd7496aa3e010518d60b1fd9c629c4684d834fb5345affffb81235d67a5dd073899ab6ec1d80f3391a93058e2f09b9446da73eec08e07a8339575017f9e7af596bf8c7eff2adda7653770d2f7602fcc2e151977a109ab870d8a745a5b35726c45d880b5bdc912a000a668a71b6ac838e9fa7fca604c904bd9477c722c93e4ce1db743e4f421c1a2e57c938a474655cbb8a47d2be8b430dc75e5d9b7bacb8438677de3582898d304496f73801a57e2af5ceb33e11533e0b2d7121832af11c49cba5c40da13bfd0e5352419dc8d3174071a556cf2cc16dd4c0bc023dc1af3a1f2c607f497bcab34d184d4064eef90e22250897b34bbf38f6469e70f830fa5d60618d42702ab31e8764724a602118c39403416b1b40ef36415fbbd704465a212aeaed2d7f50cdca2f4d8e61a707c00c2b0a1b05e074b0aefeafbffa5333ea481e6ccb8cedfb6e39be0d7313bbccfe61e9f08e6e65bdbe645e3b4f62c9027ea4b25beb0d9338dcd1ff621262d1669aa2aa968cc91e924af2a8fd12c2d23091b838f1b61cf8120285c7ca78e4f5590720d7d937d7e8c7e81999201cfdea8e59da6193db6a44b2dea02b9474247d1b90f12fd768f5b1674ba3dfdf299a896b9abb50238e4c5c990cca3630ae058af9ede775f5a93200da435080070ac13b518bf4139fba0103bacff5e0ada06cd96762c272836566add0b78dc2703731b26e124f1c6cc29e2e0b8f4f6b687a97141f3e4bca0077ee6d35a82f7c82b57f41c6fc3735e5fac8f4615688ce4926a11512cf1db86d159b2a74270a8c4be376609b9808b706bbc40098d926f4e162d1ad59a972f8eb2d7a1c996f40a109e86b6bec7de73e8732440a8629265ae5e159dcde15808071d747e275a58151850172b90921bd0b479bf9d762aa120007966ab8a97832524eba4fad828dff8edaff9b50c85956c7317e13987c106bd5d65dcd744ed804f39aac3c31fb130e86f3895239fcc0bc7ffe7dcd701327834eb8bda41e1e4c5972e1b85d79dc065d873b275c4211c568a94871a27f5002221a4dfcb92dcca925f0f9f5928608bb2c3257f53ff303eb2c8fca7ad1e87594c87e29633c6933ad010eebaeeac0b943f014ea72a85cbd24856b7ad147a31bbca989a0c7a4fe1d55f18513890ac2392ddfe80e840a192b3f22ea01ae960a8c87f855f8405f1fdb388ef652c162f7d2128262459eba845ecba5d57bdc30ab3102f4fc7d6518024ab2a6f24af5b35f2a33d691108bbd1f8aa4fcf51bf03648b9e5eb60263f974f34620ec8c3b0e8d0e2f513b2f00bcf3159f2bb563fd8989d02d4f9e914c78aa306b03708426e1d902f8c443acb7fec51e3971e4b7c89344c8a5e41bfaab41e0c577da53614f7a35fd5562704e4a35e9f326db8e455c100be4c0d0f7bd6b62e2b900c97c04ae509983c962ce6e976e156f9dc7a6c213c81f3a73364ac952eaf46be34c6fdcf3e48fd750a5d84428e3d953e1e4090d9a251e938ba90afaa51e977da37eddb199e6e000a5f52b8f686cdf8c54045eee38d071b1f8c426e4269197253a8c5d5166dddb219218b0fa620088d4ff75a77df54b3ec1ba9ee0ed62b7898e1f5d9f64b546971a5cfd25e49a65fab3afb27c98b545e51d945552039909b9483c90a31753d19ecb3e00d996c41a06db624883a2bd1e4707e68765da020443ec3135ba9eb3b2dfb6948c84260aa1a52e59fa0de927fca8459dc5f4a6919346fef784149eb3a6e587309da48b029e1467ec26890862f0de975477826c90f05f16d1e588dd7c789253e48e2834f156b574966c17c3a974b717dacb671729394adb5abb60069f1462ba71ac4d6093bb4aebe574cbfde00cd0ce65ca078c966c8aeba23852360c19a65f2092b7200c9d43712851ebb66e9a4ad80405ef79e3b8b16933485317bd657d01942791a37824504b0ff7b70f2f5460b82b9fef5b3fcc51a26fea1023f10cc69ab162461364a2f3123b07c61b5cb7fcb0ec08abe4a33aeae32abcbbc2a2f4ebe7161b7d1d93cbd96d6202dd36c2d72dbe94f57293f9992544c2ad898b7860831005c0af2877958dd9bb203bde7cf1a2312c851f3d057cf4f3e377acea8cddbcf78dedcf0d2c24eee0c1ed93bfd70fab9e0aebbd51c454055e6c65ee391e90c89587ea92be133c33463aad0697623bb7fc61b0d6dba6eaa83ddd8ee234e2d771d06fa9ea01fd74c5c0bfab665af80971e0081c1f965b4799321949a0fd51c5cbe1ae8f84db926aa08f6c89d2df9c5a83ff3379a24c3dc2b40794a94c6359ea3162d991564372b0d73537195082fedc52f9cab81d5d82666911f28435e8691da25752c9c4892cfdd4956edcfc44a4582be30a857f6902ab290cf559f1f8cd6f4f1c18800b4ec3102b16a5baa71e06810409e39810125856a75704fdaa29378dbbdd95747b1316ad68bfa28f30c9b0e802539c2570f77c056b605b7d8977df66ef0c35be90dcda6a8091e74627a7806f57697dea92e28361ce9301c6c99a2257ef7686bbbda913b4b7393ab977c6d983ef6604e74234eb23c5e2e8d5b0061dd1af62917a6ef683e846bcc7146b98daa6946429e1a94638906a2ba0e1894a2c25de40692979b18b3b25550e77c94731c6c0c877a75a0edd4f5642fb3a96999f571b50238950ccf807a2f4ae6def6c32f65e75328ca0c462c5d238a1dee32835c08c6344abbf5676f0ec83731db381b7b5dd601f3fd404c930a13d02c6d5193e007df72200ff2d99946aeee26eebba6d9007d2563522726b8d24c237ec79039ffed40a6a1e61a4290dabefc7735ad2152af059762ea026ea5cb3a1277added2f7a0d6e1711135168c92f54c0ad980e818875ceb5717d1de169b4b0a5984b5849f91a191be88dae03a15003ab54f103ed6b0e8d1ea1054d4c3c701c68361a0f7d0b8905d8b6d3b483f7fd7883d82c53c42a61c40716b493160eb11a60e79bb8f05c863d4d9af715e4036051a9ea65d85f26c36eca0cb4b4cd6e92e5084e72fd7449323b494322f6395d5b55cd39114b5ab68b5d5374412f2ca152822370ecbc2f22098e2adcfc50681566de0096196842bb5a65d7fdb6fc4e7067ea7127cebd00f8a002151458f8afb98d95e359a0152c57f42dd253454449f658f77baa4e050ddfed958d562e327b3dc6fc93547a7c4c7c12d510ae4f122df12118b1a4affe699771fdb59928fe965e4f6899274949293434583c401af08aad50735a82513228fbf4bd3c054ab3c5804af3e5de7299bff41d7b20e34750f781f63854d73a7a6fd63404346868160bf2957dacaa0aa30c67eaae2395e43fea1d922cbd370d760e5254cda36fb3950ebf77549b77c8024d7560a7d23f1c02c9688e2302da731279207a8b7e9781b1f2800904f67c4cd44ed6ef11f037be698ef822d6b8bfea4e8938998106ccbbb1b6ca02cd66435b230c1bed745e8a0e42f7af9321228eda31ee43b7261661690ef2ba314e3cd1c1d606a11da3a37507749c5076c0b34d6eb58aa417157f8b7e78a96c49923b8f601853d49cd32b5d79543cb223ff4d9ac70a7f206fa24e705d0045b4845a4708060d99876cc74b9762c12b5fb4b66ecc1f2a64b0a00ef829bfa1d9d977eb66b4771c8c8958549152c99fb045b8de2c407707212b5e22d3674e7579ba29de19b43c7dff2f4d2b7b151db799b400c3d252d921c28a688cd375e1f3f14fd0e0b261ae3f52e7d726540d1ee338b295607089f777043a6fde2b98ebbf107bde715d9c39a4e49a8baab2802bdf08e75191125dce55f70b6ee5afdeadacbc1f114e4bcfcd9e00ada3f5c4b5a29bb179fb4d3e02cb8e7f38189847301040f00cc0ff83ffc0c1954617376652492deef0729a6d34df31feb4c19489b32aebbb1921fe42b833976a784917259beca49f0985aa0baee3036f810fccd2f83e15594f99f45740d88dc7d0e7c4020318205ab917ac98a49eaad33c1f57969ff329dd6d3a3ac71f2d92c2abbf0a0487c0084853cf5aa7f8b7ff71930c7bb12e2bd8030173d3eb9f089e9325961d785dc8b2b376bca6bbebef34dc6ecaf40ef6da5c62562e4343b0877f26c6eb5dc314607efe811ca71a45d551ec5ca66823ff0dd0e305d44fc4aa0d51b71f1b41a7d8d989162fcd84e8a049bd6ba339a224ed7f425ab7ed14fcfc2e43b5bfd77a2ab782a46016ff6cfc6654728eb43636d6f78503fc44464a0cbca5e019b89953db68f1769c0d68374d8ded175fb1590ff7ecba0e3eef31552c95ef4e14771f46b7b0077b2a7070854fcc6e14666d4f08b1c77009ccaa8a4ef7dbc863f0be58606730b9a20b645604238c01753bf9cd550f4d4599fe04fac47a86aa83ea96050b4587049e87a4732b527515fc9edd24489563e9785a996046d50211ec4247c644d5bc19a0b3f8999d14511583fda828030324fc1f1b3110af57b5358c27be5ef9d8b7b720036d98ca9480e45d387e3c1417394308892a8c81718fa24a9cd9090b516b6d9bd14257a4c8c1bd563cb0f7e1a8e713cb9b07353f59c04eac7ae9becd59287bf5b14e3315d77d8d5ae4317cf32bbbe054913da99343157385e01f875056df3055849bb2419652badc311c28b829d3a38363303274fd57716b959c40055b4ac148cfd542777fed0d3a8a2b4f17f1, 0x49905d9888249aea705456b8dc5e6676bf5429a92d671566a522b57080f4079fe5f3f6c30b74090697912a0390f7aff857ef3aa07b28d9e23f730403ff54a84d35be38f3cd4c5db283a66900f469abc2779b0d9970673e68a816acca2e427fbfb8fa0511fbc25ac5eedda578be75f3d37c8ec1de8d7ce0975f799f71c164b45ea2b868a267be6e000de910f258cba9327bbad271841064fecefdd4b773e4acacc54a01bbef3cb0de5ceedbfbf08d0798db4cd7c918322463aae86ee376bd0a5af4b378a5b1e016e956a5dcaf2f67b2dfa4097e4346eaffbba5d7d6bb924ab0730c5386270a415426daf3dbffd3a17cdc553c96a50a77023f1bd9874b3ccb46e9a2234ca902d75e20dc69169ed3e1af7472ec16650029f6ef59621055437a2b34fa1898c0ba88e2bd4a2b9a487de23e25fd2f9936a7fca8d252f0deb4adf06fa262bff163b57d0e13b5176cc06a2dec0b9f981cbbb7ca05f87f3117a8bddcd54830cca99d267fe802e2580789ab38e5726b1e89c5785cc7bc336d4746c26d52a49d869c914495f3ab248e73d7fc4d1b71ba4a6f6a1d03a6a0e7a2a83701a54de9088002a93360bfdd354185666ef7c48747e1f53592e09d9d84510a3f76f710dde79fa154e592b06b082c465f805dee6045555d83410d799ddd563f9bd40d3d8db973c792d7890855e8e7c76c80172676b8d99ae25c7e92812407db99875691a961685c8b04aee29c2f599b6e0ca20476154c6c9fabc07d2ea2cf603f57126cf81ff6bb3b8797f39280f3ed9f7ac1fa0caba9a495d489c8c9e2334a7775b3cb125021addddd79b9a8d808aa541a80f7f860fe28730b8789756662dd14dae947042b41a9e2b5a59ab0c794cf7b38fd9d31b4fa7158bf2bc9ed6475cb117d5ce8eb94c446a3b8b43a7e19bc581bc50c4bfc2cc11bb33d6f3f62b5eb497f2aa1540345d519354e21c193b1b022abf8f9db06ab427b54ef9598368caefce8cd2547fcadcdb616eb00e21f9daf291f553a57ae0684c19f68e1af3f82087f2b109f13105be8b4560e7992dc59d10131ef22f0985628f431c54182775e2a0ade8580924d51e0910e0154fe6d06007ff30a67bd7b376d3c9ac23656fd53ccacc61e4c2fd7055738e8c95a3dd1288f76e63f9271baa9f8c30a13026bb7a98771e95a7565d6f58e4ac3ebf855d718f75d3578baa6c4ca8cc4bdae10cdb2f3bb5b8589d32e58a81b6474f88513932a9e02e5e64344df8d5d01d16640f577bbb823c4f630029d890c3fa6d0af3b32f77a343d82bc016fe45b2538884aef135b164c8c0c074780c2e3520e15a89ef1bf45fb5e051903d54e424c9329e3ead37fcb6a152fd461b1b1227f4f1d1c048d817323dbf9bcb7f93342da7c909bce00f72ac1db618f99e98021fc686bdcbf412c8d3c0925592f173552dc1dbdb6e9ee0888c65d093755e835c6ba3e2da178d57877a3314e170f8f6e0d58ce4ec57ecd34ed8546c84b4501cae308571475e105ad5d97b089359ecb60611df2dcd7bd599a1e3c05ba43502266ba7d35adb89d31ef4568f54b24697754349007e77d53ff784e58a0d70077ca87a5d71b306e9e9769b84dd6f9520747a315f07507fe80275fffd75c44b26b122411b7dc6f8cd01f096a418df374911724abf25696afb34c41c91e15e2f6213b62861963eab27058dab932d2995ac5756211c7d2d36f26c0f07857c3c11f1826e021e5438e349a2ad9f577713713aea15a6cde517ffe523929a1d32a563d76e50b47cf14cb518a4170064a9748484db703826469e29a8a7d9b12a3a9249f449fb6c022d674292d9b7f59a4f4de85edbb90ba71165ec545aebffd9170e65a204e551c61e2b1708efa88d8d182847722f24d88a46e18f12cf32ad9367a5611f63ab6d87a06db1680b1eb6e88367d91fdd1a91ed16f01edac78be1d8f703bfafb7e2a6e67e08dab76eeb346d01173e3e70e94cb17aaa12684f02ac12f6469d6a608efbb5fbb207657b2ad643a9e1b3c26b04b7e9e80da8654f7b97fb97cdf8c9ea56967f2aaac38a03b6467f4a51f224560198cdc334c141bdb242ffa1789dd54ee3b7ce612a914f9f14f62c0e2afdea8f9f40fcff9fb1409c8cfeeda1604bc4839a6b05ff5fd2f2eafb60f20428b1dfb82de352086605a3178bd4e6f9e9e7bf934dc93f839257d03cae264b58b09c4145f6d9105a217866148cd7ab93093b66221308ecea6d1e40cea3923c3f83aa71e90e86268d586babc995725e1c47bcddf296477b073a39999a12d99f4a58509ccea5c31271cfb5470a2194a9513cd93bb9049cf8c24dbea037dda7eb277e874c8eb29d3d6d1e8a6c7839bdd257514523e27ec6c17c24659908ef41179d8aab0c2307ca3595922d9539a4ac9342ab2e286ab6cb8562c9895f51731c2f96f6c465a3880fa6ad63841f78559391286d8d9e9bdeafbaf0e771e80f57a6272de6cf1aa1828758b6ce101563a226f6d15b253394b6b5f9fff17b0132c9a07f56a06f0a156a0c60bd05e6245224e2fa3c6b0852ca85c2bf6a898be60106b8bffdcc9ded23ad664431c23247c0f3ef9b152638c5ef98fd321855d5231c52f256a2cd98d1f1dbac89caa76a46db3ee9c08df704d369556363ec6edab5e911e82bf68ac2760de43f92cb920f33d314754239da5c6eab51d663341668a043e5630efac00733eebba1e6fe1cb6c75f8c4e3742b9304fa980b8a9f8842857a7a5dab8991e72469f932aff064260fafd3f6c4e092f750d6490d03e9d42809ba4058e66eb0a2fbbf7384802c034bd04ad535c6163dc8dc2c895c8f7210cb1b18907acad2683b8dc2287ad6659a48d7ff8d014fbd56b38e4679d95583d93b7a72fe9a720b5a8728263dd914ae1580f56d3987ffc77ef27076a69a4e029ac0be891902146777e7fb867c9242cc0256c60a9a818e495ac8b27a0fa2d40ee2bc8ac1f7286a853df891e692d0a859118f6adb7beb4461645235862b587efa4dea033259f3f57f314efde91bcb3ec1797b4277ed5093a10baf9d5a04d817158fbd5169a97b6183574dc47c79ae07a6616c609f726c8797d15f4ee304f68fff9006e1702d99cc9d5d837b9c30ddaf50b2ded65d4c982e3963a6f27975ab7e323f8392802f06ed364a37c93816d1a2cdd59f5c822156b13c2adf0e70e920a55dd44a7f57fc24f1c87d7d36719af3777eac3d00b810794524844c98e9a6748392c6cc44fd61895b166d351917ab3cdffad283ea893344c5204fee3a19b28b1398a571971730b71bdc02148190bfb613e7e81b53727d1dd70d0d5ca2606d607380840a58a1360f6963cb879e4d6ed1aabbb5d89939efedc40a712408fa706ca0f45db10f78215f8310b6f32675fbf0ce536880065bcf7d4d06097f20467d51ea4d4d2cd39b3ddfe727e6c5a2e226926e12d1265e25b8481817401e0817f94c5df823d4d07791266f7110f4fa268c2c408f6c2f34c0427bfe0eb049f2a0544c8a85eee2a0a76e6c561e14edecffdd13a69191241e399cac59240652398f619334d9f8c358b467fd7a65c68f9232e338bc4d71bcd88231347dd1ed63989fd8e3b84607250683ae02ae00a3083348112f35cf076b0e8356b5f19adaecec3747c8bb75b1a27fecf1996e98b51393c686c6a3fbcd2c57434fd1f03391c91b1d13ac200ce37ff56ccfebcc371253ef9def64b217d6dec94efac857a7f0c22e8dccfdce1a7bcdbe955ca364fc087df6ce0e4732339dfeb5ba5bec7e3ca1a5ad54aec24fff6e4ccc035eb7dc3b0180b6044720e33bdf0503f6770da8566f439ca404f619cda7c14e2bfc01c55dbc5b710c65b65d0ffe8869bd4fef334647fe67dd1d558f1306c30e57a3d874b024c1ad2e2a5e94922bbbabc33966650809a47cdfe81d73c66c1d877278f9062d19a4084a691e44b4c2c197cd839df4f1655f3dcc437f3c63d4cb9d4d4040b262bad3bfff93e9239c13471505b62bc58daf805f02865d35d0104e0e195ddc74bb2d0c34b6a4baa4b2fdbd5541137c69aff3adf876b95f8db174f1e218be0e14e930aedb3d544379aa8018d7290d0c5c420f3d9844db00c12f2c2865b274e1d4d960141d5ab4777b1ece6ecf49f09b3fe760330a91012ace06318ebc4f0b71453c8d60af497d04b08d6ffaf74536b57f5e60ac0c4b2959aed8cf1f720e04a45e2ebfa8328f452c01e6e585d1766d115fd988fda2211cfc66c09c37feadc9291fca0c10b261c16156ff31c8cb09d8306f271cbb177177edf765d976ede993a274e85f3de5a63cf54dc0f69ada8bc2a592df52780bda6a51c28b3db1635f64d9a8be2ded5200df945c036c0547186459cd1af6ee36708008c8d6ce154ecb1e6ebd0c2c94d99548549eefaf469cd615e3bfb3dabceb50ee0cf911be576eb92a69f6df5a38a8bef99c2e099dd585f0510d2bc0827453b1d7b9ed358b6107ee29fdc9710b30275d7916a5d2e98df8d1774cd6005eda241ebda60505d3f65cf8d775c480b25f21fa769c59acec89eb595db1da79e82bf7b39ba5cea4a761e34dd49be8598a5004115d466b3c84fe2b7ecb0c82829aa9809592868c4d536ba904eaae3e2f0540956a337e3e7e85e1b15d597ba5e2a8f1b4237f2a2e7decc4a5703c4f72a5ee9ec091acedcba8eee5787c7c31c9c0cdc128d62f9a33e6eb87336eb51e9a7ec94e666c2b1e177f158882100da6f90bc4416e902cd200d61899911f45054356602615ef08de7673646e9b2d89ee97e07dfe1633f98a7f59ef6019b8f1140159f6dad06d4a07ef78610e38be09202f209f8279c358262fd2973333b843ac28ee25c9d3ba2be6cbaabfb2781ffcba6f3c2b97c895ba3b13257ffd7ee254af3c51412cdadcdedc80a1c63abbf3fe6df677af54141a1b24b048c1a42b4bfadb84febebe379587bde4b0f0680a7cd8eb1982795543cf3dfe7ebcd02aed88ead1502a4be84486e085435bbc4f7843c7af0290c3e6a6373ced51b306306e3fc0644b4631795f482bf72cf98dd296378a269ed2a1b8881291b75472bc9d08dc43f0d51101899ea7364fc503e8c98573f235b8c78abf5bbbf2b733f6a997bf56c0e3dd5152533b363d86eb434dd4fe38b5cca50a05b7711697d99104bf447146ae2f7c8f7c1ed205d0a7a4a2af0a9a6b07b861a51383b8ce9e24f6db3def10c0676a159570ab5989a08d2beb29aaae4a75885d8c1589d05c6fc28978b2c91494b15fe3fbb605842bb1d0c476a3dfb088601423e3c2d9e018803bf6199897b78f31b819d279a791a233e5149d3393c42fa28b6f4baef5ada8d4b80ccb8c6715854058c07901873ceffabe964e1e4162625301b40e8d540e29a95aeb0b1807029880526a6562ea798bef32705fd8c2e5d49386d92d3e1bc9f8ad3fa9a7d7b13aab0e6416a9f272845592bcc694e020c0747e2a9f6178c6fb83def8d0e35938ed835b057b2356fc1390db001e3dc9472206ea0968857b774b2a682caa83841423d2211bd16c8f7551e0a244607590fb061c28c7d99f6656ee16dee8f321b233efc5f18eba56b23a0a1e329c34c220a89b26867ec9d5ff6164edadc080a03939c7650024c98472b90e08f37448a58e404825dac01e88121b7d4a2071fda2f7f17867334ad67dd88d995f1e5caebc3fc5d28fc41b9380053601cd51643e2e1b87761b2f77ee15320a9d499a9428786fbc3179b74adc5320c4ea3c8fc6292532abaabed8b48be0621f15cad1e698b5dc637376b867783e947fa1c9bbcf0d309115d7778fe97befce22182076eb4c64a22c1e0e00bd7569ffe5760bd3792e23569b2e52ffc3d8a46d8bd5e36bc1921a8e1cacffc51a4fe2d1161156d6154824e6e00da4d2f72cf3e2f67b1354fb921151bc85eb7f53d4d2348d3fa0dd0586b9d8f88d97ea2d7626def3e30a7b88dec698a60e405905aaf67da71275f4b1ddabf542968edd452a5b1f43ebd7ec806dd31154366b8add2bd189deff5fe9c288addfcf1dc658ed8369ea7e708e919658e918251bbc18e982da7d2a7cf3a635b34f4bd8e7843301e506ba8e79c240a0ed140c47b16775508d7e5f2002337171cc6a07b10992e0c94f17b1, 0xedcd42739f4bf991201ce08248b2191d0294305721ab499555e15f9f18f666a14927c5155b2f018e0338ea839ab42c89e6f75ef184559bf232fad428a28db190f442ece3dec9572190f9789278295e059db5d408835a7bad83d292b44caca32b1fa2964c2c5138beee5825f0c0857340051874d717a7ab6571cc3e900334f3cf4ae18e6d821644d293d334754603078fff6d3c4a7f4ee3f98d0efac7d7b9d15f4d2deac846cb217bcb6133980891b60032ad5b3cb7bdd05e77ec0f8d3608207218419b1a201412fd81174c08bfd9db2e2fcd75aae7224fe50d8ef79cc3e41468b80127cdcad2c772a2fc00b78fc698e67dbef380530f3b18c7b0b836d6cb0c916cfd0a2f92d0329ea6361306ed85cdf1bf374b7be2eb2df86153973c15f0cd484cc62b5e9e5d1977879b17f767263158b5413b20ca1acdfd0957697e8b84ee234d98392d148ab4b231a1f62e2a0316a2fa1f7c0e22ef71a1c70848fa311edc7735b2fca9d9b88f7c7ccea6d0ea7476fa1fbca3c7603af920fda176adace073a053c35f866445b9c4ad3e5c55779491149be87e9381a87f50625eb61d9759470dc9df0c14257645f181dea50412e30a162aef01a20981104d13c4d818eae6e6cc9a73e17b1edc29bafe4e871935e4aaf0f3d7c87d525d55b991bc30155cba022ac65834e0ffc9439d74641ea453127b09be65db88b0617bea7398ea3f8ada69c34edce6d7f2dce8b184b3931521bc1624ef0b8cf6f407f5b41b0b8b555da5cf494e0500d581aeafe74db43dc26d470a84e6221903fff2e928739b90e2560628ed8154d954dc3f9ce78874db6a97e2058827e1f5a132977e6e0e46761255c3a51ef8f5e8798b13bad434bfe4037d452bb1f058569bee16eb12821d79f225dc48f946093ea521393276906130ba6994cba45d1ebacda75fb227f38934aa21e381aba7346cb472070a62e7492df6c643d245f0e4e2b7fe7dffa4089138dc39fff3339b13973754e2db771a377a379e286f6b05dcda437476714e8435ce8f82217333f0ca599bd8d4872ce695fc99c15db1b3d571d629a7f191f475f6e9866f432bfacfd2c2421cacd042e7370c6b272e60876bda6245d0409d901ccf12e50b31c2b8e4f04b7c65093af958eef71a8432a8c23b99296329d88f4124f2eea342be4df08bcb30e18d4264ef6464fb07579bdcaba6f44074533173c63c1f7c450cd93ff274be40028ab499cbe3ff77d118ea8fbdc6faac892d4cc7d9978e621ec5ba2055fb0aee959dc673e2e33692de67c213e5f2dfedc1de508a2f87af14bd05cf4555fcc4913b5d0ca31850ae2c95dc15f34118ec79a76f26d2eb684bf2ca17f018f1319e69f5d3a6ef677034a0c8ed0f4957c51e9c10a1012b0d061c76b1d06b9f1ca6f81706ec3dfb358036a48084c2c10270d49b575821f7ebaee941fcac7ebc9fa8d5a5d21194548ab376d07fb7e076c5a5b4a80db7c738ee1a8340f74f10b02c87956393ff7ee4779729948440008160182f7e9e18e53fc0139d6c7dc7e54b5dd3e3f688e8ca3316e377fc93e71e3885d9965059dec9c655c74d0bf3328127f9d8e35525c69e95a5ef1ed677dc223f2e64e00477eaaed0540de0019b41df05ceb98433fc63a7a8da25262c135d10657b5ec28d74df05aa2c35791b84cac14116cb0292aa28ef6a3d98ff89071eb6d78a32bf719bd9c8fa0a290b0fb3eb70d5bb3f538efc29e813cd8a6ffa9a1db87db61fdf92d5cda81254b346e65be3a5ac308ae28feeed12a7602ce0debb669e4aab80bf77a72c2d6de579de024a9d7579c81170668167b3d6ca0162ceae3972073545e3e36ce75f0a2e178888e0b948ab3ebb6dc48b3afec84b8bc35545a429001408110b1a5f56516135b0c99380755cc7b79d1eb378198edbf2905741cf68e7c2eb2f204833aa8d9a15dfe4b0d0518ec4fb6d00e372915370a4cd66bfdc3d70f2b25d2b70859ea717b1260ad97102176a8ace78c6cc64cc37d0983c2a090661e01a0a7af1474ebe9429e0560f46f48566d721fd369b116f1c828ccb4a1d79ee702aa37c7765a3ed825d0b672d7fb502b0012d8979dc86fc6a181822107da1998c1dba62d2c1fcb056b110a2ba43fe1c9e90290e806be53beed7014bfc5b2041f8b11a031a69a60d13e37ea44f279cb9c3ac6ebe1ebef2064597188bdcc60b691563bd1348b84d9a7211d3eedb130a7f2d5235134f9b34a7a00238e2d8f5a93eafbe84ad496376a72750ff645549f6c8dac2460964726f7c7d2ccd17301f64a951ed521b3ea2787e3c12c97258019cb22e45c84e7e336f86db64dc385b6be35e36a96027a55d6a08be5f578f5697b8dcd49db813949e05ef5acb67f6531852233c26a418be15863a4b6468a7b4ce1dde758526b586ae9651c69938cb832b6fb21f390542f67f09c2805832b2d2d745397994ec5a3b76d970c96bfeb8addea3c66d0999079d89efbab628bbb5227222fa8bc8fffc10bb73f735d10a2fbf95c2328505606e0dbdd82290e709217e0e316134d6cd0305f7034ee15b045da3c8028cf51ec5a1dc14d45637f85d618d136842d82ef17097e513d9c3a88783fe1c26e5ed0399becbe6fb313abf41f77ede762ec25dcd6464111dfc70af7b6777d401a1e516bf8cdeb05602c6f804fb720f31876de9eaa08854101d4036e969698392a6eca4c16b93bacd738d483c82de1c1813ac2ac362c2cbdfe95e61db93aef26df5ddbb204ab30d63f95121876f9aaf053afd656c483fc4e398b18d901a7a987b914e0a622f784b6af9c20211a671fdf765f3a8214ba59605189b4e9576b2f253cd4fb5f0336664ad00e74471dd3cc11694259f0682907e502a70ec4d4dad787655da4a8822a4518cb0055a0d92ab9885602f6e5d305761ba968a43ac22b48d69e23ac2da2ddc457967215a1c44ca1ad72993e29681f6409da877d3e3b5e7f609e8b9abb3ff987da7c62181a560dfe7abcaf65722605a1f9828e010e52, 0x5e5ef0dc46a6c35e28cb4b769ae4a5d9916733064ddd124e2f15f1c0cc58a8a368834b0abb26e5dad7d391ac5e26fdbcf4ba4dc51bce9b4b91e3104989e27b6a55d00affc28dc6b078ac8cbfd28138d5fa380c33e277bea85728e5b1f43cb5afc5c0855c68f8f8a10ecae66fb4774a9318b7bba600674d3cf30bb5333d5c098c402bc956d9f54030c2d078273e429ed9569ad61208eb1c8e0ce0ebf07263b49e7d725c30ed2a6dba755d8f0b573304170664dbaf412b37e041b78842c0740da579d001e4c7e05d3d6225934d25525309b6902a80c75c06ae7040786afa026dbf9e13cb9552ec28017f3b15148c340c231fb6ad0c4c46043d14d006c38ed7df73a3a04ed45a3cde4a6b6c60b95e8e9b3153b9766179aa48ff1a2a6ac2bc0e3df65d73f283aebc2765525c47a1a7b2d408f9b7f3bcb594792b0533b1deb0f03fe6c4a79266ecbe32724a1de30eb771de775df849d7555b52f6f87e8c8c8cdc320e34136e4839d815d42ba91e3d65328f6ec0ae732eb403419d500c9086724dafd7834f960775db82466eda98acfd19553698a87ad434141af06c7ec38561a3f09f4047a02ab0fef736811ccc5646eae19beb275213e98db05ffc653fe337aa9b6b288b903d4ec0d45cf1afb7c1bbb55642d02a402e29bfebb42f8cd07940a8708f201303ebd60443259869fbe291905279e9ece7844dc7e4d728de667b08f00075642856fbeb6c38ea7cafb1457a1b554fb601ab0d422317e004376385c96d977e2a996f04d1eb0e2af4070e5430159ad48a14dd35c19e2e848b490cf1e1c8c2ff1a30a4fa91f63dfc249003cbf7f75312921b236afd4f5abaa9f03d4d014237772ecf5937b85ff59e606fd693aba6410f7e267f643ac28bb3074e752dd3fc3c57ef30e155867641b434c0b8cab1a977e87ff4a32f3157b8203a56e57e30606a93e9776c6992fe4d3f1dfb0cd8b06b5c12dd7852954eabccdf7d96005c32159a5782bb9500ba662cc5a90ef4c470cdabc02749465a18bc748219aac7541e0104121a5a09d1ee603dcadea9596e2e9109f2cb9f8cdec71003d414d700f304f1ed4954ac924acc320ed4d4e21a22eedce09c2c277c1cfd23815d8df81ea8c05c2f1b4dde4b1d40b0a30ccd19659456dfb45601df88363113c2e618fc5ef5d9bb52a2f9ce8ae2c4f610bca6553b528fddfed5488f16826aea2f89d87bdc543f37e738519cdfdc838482c98277827f947f2d9cd3f7f60d5293bf42b2838bb93d3bbbceec4ac3c4e8fa1e1deb5e6aac214bf42f75f7bebbfd3c311b9390e9cecfc6aea076da6e0ea2d70576563449c39b69b48a7845631cf082f8127abd700c76892c117960a39cf8789989c6aab4a164dba3a564e442309f6e86d19b02304dc8536486035ac43af9e39383a95b84093628670ab2, 0x8ce8349f036a36b117a399535f6142920a35c0a08ab92bfef4a8f8dc9ed340f7dea54c296008ab079afc829887468ccadf6ef7e31f6fb35e312fbaa91c3e07a65d81289d23c1e820172a1ec81a9115df6264b4085567072ae1d095ccaa597e2a71d3d3f0ae32202bed262452ca2fe450cb0fb299be863a932b81d035131bcd92df64f344d7a319b94e23da5380176049b63087e2895991a6e6ca72694c0673a06df3d25db747e41ff8d33b2680d8b3d5b83725fdcb232deefec7610303, 0x38dc5ac281767867188c8522dc817cf69606d7bfeaa103c49c42634a74e95be221f89faf7b2e517b7da9f943de0838b4475f4b94386afeff01c54549c4d26140fd1d65eaf298d0727193ca1373c75afaa09d9eb286d076bd0da6f1023ce5881f76274e063491929ff6a4c47a53bb11d09a3ca38b2611414e095a07df431b3e634ff76fce0237a80023f38f637b141cbd56009f263b9aa86888a29d4e4d1613eecbdc34cc7d28b2232a43226102e5, 0xd11cd13b48440ec7b09d408a2c658fbdd7d1c082aa831f920680dab1bb95032a2be222dafbaa5035aad6bf16a30480df551cffb4cd2a59d92bdf5a99c2ac9148f4020164, 0x4c9b0e708698c6416737f527dea29b4c403b823e713a5d145f5f7a7c59b8a6cf69edba7b1c5382a10ffc8afe2602b357b307f39440faaf73a59e583f1031ce3cefcc84a45caa8b8b6c35cc3cab4d682325a6281530c5a58e1e6f801b9c289d0c00b15e0fe0b430345d2973bdb0f4f76c50cef13b6a8c1b8794cdd11a596ae916065257cb9d52f92f1c1b6126891dc5ddba8c7e0b7d30c01e9b006c70c9f93e3a9f7a2b84e07cca974e83245c6d4391a78b5f3836e740991921d4b939a83dc1d2a5dc94cfc5def5e40be0b34ba06ab9047f6e01438a219a9672b4b7091e6a7bef437900df932215c06c460fe253dea8360c8db426ca155484ea687d796afd6cd4a1bcf6e343e1b924222b34c70de427780783c1a51f4988fe7bf83bc36a68aea2e8bf4e8d1d9ebac7eb4aa10bd42e65fbda06bdce98f0ae12c566cff2619abda0bdbaa4bebc7c7265ad3358ed0cfb159364593ff26a0e91205db52bc7dfee9fe51e6b2ff13f798a410414, 0x3693b8c28ba283b59ccc6a6f9ef5c2568ea125ffeba7a47624ec29b08a6776de13f0050b7eca390d55092d90bdafec7d9ce9bd90c343676c9d2b3ae2e6361c664f46fd7613a55c2f7fa3e9fb2bd112a5d5b020f6803bd66913e4fe9e0275b498708cd0e1795e7a91ccfc7c786753f51c8f55312349abec8413128e8098eb590710303, 0x12bdb873e58f95321985c1bf18248f1936e5f16cca30ad25f9e122ca599a8c4e4da0bc6ec260e97c7477b9d237d93e37cb106450d5b3a443626f39482b1fc742ba5238133bd1d25cfb1ef6a58db7b777283fcfa779e7de135c65ec6df3331fa0c6b987dd893c25d67bad80a3852b0885ab1c8e075dddc0012dbe52d4284248967ed33f6d49f5afbf186a16ba102b4, 0x3c6987ae4d4c7b0373305994bf9a14f18210215fb01eea52f5901ca1d2cc90fe597b5668c4731b778cfd2f4ff23038779ec0049d3280516983aa5ae59ef219b4a6d86eacdfc4652bd4e9dbbbc257752590f98e5f939bf3ceb03e02256f7cbb67a59bf4321d28a5ffae3704bec0ec0d6640414584387632bfb76ff02e9a91cab1baf8733c240f5d279fb7314d1a92d0d1d68504556a41f2a3950f9c1a110f3293937910029b5d6cebd75677c3638ccff9be10eb93c5c10e79e874b7bbd65f2e4137d3f5c12072acda0720fb2ec57023e8001141fe10f81ed10e5c21ac557c32bde5a0f9ef818aff79681bcd4d4123e946fef18bf804d11e015fdd7533f1fdccd8d25a8179e7be8b64c52eaea636b655dcdaf0f700211611bbf1d287b038ee24b315f019a3041bdd7d4fdda6916ca9dacc616f2eecc1f5501c4a3a37c126ab50e7738c57d30e0e3faa4f108a637a35a77b132fbeed055c8501193b115c16cbdf89286400e8a8c132055552d7007f50ec7dfe1c6b20c84ea9434b10eb9d7cb08a9996001fbc37b0ce66c3359060ebdcc1d1d9a92dab65be5c5f5f7bcaec153a017d7110238df5a59cdf5f2fda33f65f371150696ebe7737ed637ee17cf6321339a312290ae198f337fc17da1d23c101dfc0b25171d83707d3aebc87b130892dfcaccb18e7b0859386141c421cedc0dd8ed10ba0398062727f5b479eccbc88dbe64a76e12d13da2ba4714a666c9b8ec62b1f8301390c25ca023493aabd4d25b7cda02d55f117e202856fd527177eb6c7d6156d9816f514af7eb0113ab4a35c0f27cc3ac6f0fcabe557fb5213d226503bb86a572453d2248019d63564dfabdf19e53060e75f156979887da0e2fecefa547faee8a944c772914ee6a3cb53005dde87cd1b6cebd764a56fedccee75c5f47181fa797cf8221c27663a100bba706d0229578ae022edbcad4dfda356972f1e0015cb73e8d0e1c80b92d2f458852e87d9fb0508ea830b8d0aa21d59e9679da2bd245be0ec375e7ee799523aea31d83b646787e0020657fff312dd899d6919a8a15cc6cda4091ff9c6370e109217e86a4a459274e22b050e67194dce902969b9d5053d6bdbb8f063d8f67421d2cbad9d91942ab5f815380f66a187e6bbf0e008a469e23cef70ae173ed4996b748728911e6810a7d6dc25689d0e12d8dd826978ee9d966e35f069601f0780a8b46abdc6fb73c9164548d5cf651a7b13ac5257bec24afb61c2a9f04ea970c072c9cb01706c99a47694a68c405a68c734424203c49e85caa007c657cee9c79b1b2a057953df85d498308ed0922d526293971a17db820b67dc3901f140820a88bffba8fed30b9de29b73b41fe4b506c1e77ce55272f4e194d4f8616c6ee193d75afdae03b1329a296931a1308d0cb22ca25944e3b56f1521275c86898bac6d955c1a1f96adf1a0a94a41e236ef4fc30c2f6f6f002e59fc7f05217bf4dd6320673ef4a00abc9dcf5503277bea5553034c0b3bd48cf1d5a71fdf5ad6448f0649bd8584c713dcf24e6b36e7feb3b7c1088ae2db4eab91fe816d48f976b5d9f13a0aac07cb747f726854407f004e086eeaa13e4433d32325e158f99be058cb8f1e7d4130242b0ad811894db4c2134a39684ee0e11cc12d141d8643185ff410d33658a3b646411395f7e68c51028b36c892bfa18b02b1be7d72436d0de30b6483f75065d91d08a7b9c17f2d066a9241ae61e0c03a83493d8f4e67ff26181006e534b3dde10a99c538db32e64a3be0304f9e45c1ef5065cb6cb7edcb35a72090665c3fb56774974af9283dbd5a4b54174a573310afd40c2a0edf5519366c6ed2e66c737c8d0f50733f0b8cc394ca3498b49b3653fe3434387cafeea404dd3d86aead5371e10c6148f21f43957d07fbd531121, 0x12c704cf4eaf524ed5d97de079f29481f0c009b1c2af775bf94cddcba28abbf1d8793be51abb713f377e2fa68de0b1882f175520fdcd9459872eb2008f8fc5c865200849e7c63b992caba0f1d265892bf413b560b8f58ad75bc4a365622014188653142113d5def87e49c487ded99960b1b528d98faedfa5db793b6f9f708fa7d9064beeef65c69166ff87b45dd96aab0aea4f2781a3a15acb20ac4b318f6ec1c3c1b81190994fc9f198e4e975aaacdda736f23d4ed10463, 0x1012eaf53ef5538d7e2dddbe5718f826db924f23ced2a3cd174e6740ecf7d6e24e573f47da9c5e0fb3b8154b5cbe464732a63e40235c62786defd0a284d09db9792962c6ad68c7a8a53b3aa85f573a12fabf04cb4201cc85125f6eb88385dbeb3092e8cd2ea36d5e4de075a1d87138b5a5eaa8470469499af8630f0599ab095cd9037f08b174c41cde1a991601505fa6b43b771168928cc8947ef6120c956698840dd753d86809f8f8dadbdb001633b8b6c347adf9398d8c693634e4f02502ef199874d3641f5f2aa32c1b24b4c1717f49261459e2410e1684e49e3d8d73bffdf590572cb74d3968e19adacc16b9f46295cb6bfba3bb21aa585137aae101d698d3d19c34ebb49030ab684b5af7a68091aa60ce03c80a8ee48d5a3830f383ef803de32e9e3dd3e5c6aa22cc490d8f1511a6f529fe02c9af88de66e05da55942ca674b9299be81da736a2d2711391e2221aa6cd7bf757af7df206bc33ea3279fb5c0553, 0x136323d8799095c007a167f0f68982dc59bf60c03f0e63259049e95a4ac856c25c9d251ea3a57d470cb9d1a3f272ff1c8f4b22d688e2a4b58aed16e6d85a9c8a18eceaf547cf96ff24054c4e843c2e4a9c41e07ebbf807d2e7bcfe1aa32ec243094feb550a4e179d6fc0f76ea37890d9c531afb2194fd04e27749124b06ca95173ea9a97b39dc04528c8c2765725af0ced932c6b3171cece20adba003664770c52ebb73b01fcace71f7a34b5f9a985ca857e35e7aec995aa2a77afbe3d507c7236cab046f4cc05d27b41dd1be26e924f3ef40002cd1b1f165d2f81c78e414fe532cd80e97ece27119ff0a3a0ee9bade4e10556984550db3ba381a7de7b9167fba399b1e54911c09cd7b1115a6caa03c185feedf5ed7511a6ce15215fcebf1f5804b41364439c7587bc2001f1e830b1c0e7b38a2a5ec9a5e31cdf7abbf1719a11dac0046cefbd32ce26616d6636d9f870498b411f50475f20ee77c7b52378df89e01441bc88f96775012c10ae6b9e1eaba6692f04183e157348a9b9bd33174a172251f80c1f2fc408d78c803ffc7b5115614db6dd22532e118268f1df5649f9238e93972900eeca88ad5c8da980f5df76c82c9539ae0079c088f30bd3950effb2a3a373d37995ae8e1e95a10e96e631a91a238bb02c7bce0e56fdedd051725a86f40efd3009e192ab205469d0c5a378d1c456c810165507f0bc58735bb59f22ba17b0d08652aec921ee60492c7217183cb185004408bd106515529ec0731f086144f4c4d2940eabe00be22b86828304af424f69c8a729cfb3fe4ddc58d3038dd03e2979db8c33af030d7519ce6f5b03fe9a350a9d00e4a9dce5671d6f6547bb9d6e4c46e0244f06a373f9136898ffebef716f3c40d6d05e2e2383db5067440962266d42a7f23e59b0089a9813b816fe6bf0f328cffe0b984bdc049eccab975f43e263983fca5b2211fb0a86339477a94816f6a73cd4d2e6a16a8aa9b0cf28bc9109ce51c508c693b9ef89f0efe30d08eb1b15824511f04c2073640ebedba07e4ee9260d2f1fdb0e89dad6e9731a6e29bf59979d392bd91298f77ca9dd8bdf3131d616b706d47de28831a8e12f0ca79eae14f5374988e92b7180341bc06127c61e0cd41aedfbd5fcd995d71a43c29fae7dc62650771fb316344f22bb7047368a339ef97681feba9c0a837426969f9c82710d46f8e836aa56089c87a7f81deecabf50af716a3a4785acb0334307fc36e5cf97db9f5e609b5deb75a68c931178b6b2f7f888ffbde067c6208fd58826bdb62eb97632f3773b52f7ac4d9e40750a9375f3a080d87fce97a34c6e18c20367d3a16f9e35db5d3cc1008979b6fa05daec536124eb38ccdfdb870a84f7fff88d92dd7dae2a83baf577004b7cc07c2c68b444a99495f05c6c910188f073930e4ca014f89a3088d0bf96ed98fe2f48a4c957cdff64d47b14a8b2e5d101c70e60a7e531e678f7f7432e9689fb3118ce445437b1fc9abb6577ad15c7ef298f252958d14019d160a8f9399ca2e59c8f8038dfb2c708cc72fe3badb1702a5e2452a116bc132adeb885e393d4b34d304bcaf3cb996e10ae5895a11016d0f685bd5dc0bff8899b42328f8fb28e68ffaaed78577daffe04bb5dad8e3ea213d7adb95b964ea31c9c6ba5cb5ba14c1d9e22396cc9f1b45d0b0663099f200aef789a2d306a41f21adc7d6b02bdc8fa311bcb3fc9e997d691406f1e7aa7aa2ed4c8e707623e8069be3f9f96298b1366f50b40052116023eec88ef3a221751bc1b3850dd29afb1aaa76a7becd7273adc1a4fdf18b75e47b449f5350aebbe52cc10bd0cd7dd33ec4b8687bcd37ec39f078173ffa77d3d7d3005a0faeb79a20aed573621455ef9ef2d2bfcb321de5f499f57e6a261225938590def092c0b6cb901c6d5913396f26f97b19917fc6a7da40f8c7a34f4ed7ae5bf36a4b613c84c2f625f2126eb3346545a73f6f62519371473520f0bb0617aa4f1ae8184e49b4951fe0909ecb51ac0da6ede186f42f515d61582ecee2e041afe4a3d42084cfba74eff51aaa6de1a4c4be8243831fe0b6d12db1a0397b94ed5ef39ef0bdc5e3873a699a45cb5c4a125fac662beff3756ac5c2a4f069e3fd095985bc110b8a01a46510e12ceb7d2846b3a525c4859a20493b2a213fb22330067a659c21c74617b54cd245bfe39316136c1849015d38e8fd0ba47d8aa1b1894d241a0346a4356c03a2c08087bdac56d0c4c0403dfcae7136ded4afe17f3b837264b39ab39bce4753127541745fe810e00eb94d2448ea7acdf1f7b5ab04d0d5d4de933d117f7aaa46a54c074d02fd8b056adb7c91f55181957800752fc36785eb252ed5dc03a4f1a82409ef29a0c3331efcd44d3c9fc6adbe363aa4d119a8f1fda3c80502b18aad7f7c6aa2ef1fd364e6ae8c1f66bf006ad0072db0ead51af834f88f9f865322271e8964fd69687cc8ce5ee549e77562e8619322484107744804591056467413a38bd119b2ea1c78ce1ff4d025f76838be71cb344522b8b9d6b191aed717418817a5346b7525c2f384dd5427ad7a6f1aa627a9573e0a19bad20e517617980ada204ecc17c0baad462333801d179e0f4ab071d2a28b205cf73799b73328cddc617c61e4aec6eec0a0513a93ad96454e914b926aae0e67dcf61f53215820dcfa57ea7bf987e1d7fe340819e0bbc4ce7ff8d0e8efbea71953a16f1a283011e5f5c2946170c124c3a9bc2cabef3be9132e2df52b5a3ed07b1ca9b7509729710e5b48423dfd55e187e73b186fbaf504bed30b5974b23a94929c3433896f53c1e3646b46e76ee508042546fc1798e8e964ae7d42f65ca590e46a70a04d99822865e40e5902082ee1edab71981c773adc8eaf99d5646dc56363bb361e64ea70f2de043bc37dafe2b0a23eca49153ea6d043ac63aca97eabf9d384c8f87e68bc756523b6abbcbc11220217cd0cd1b792c2ba13368ced5bab7de2c8c342b36a035d9175341debd7a90c0c8408b1895a2544c7091b749a1bb6896c7309aae8b7dba30e42d87407b1957a5b7b951a3acdc1070788bd89cc76cd0dafd4486e4d1675686b59cbca8eea26061fc5bbcd17ffdce1d0e6d3ff7d9b9dedcbf068d947494f3facffb1768879cded394d6a9879cf8ef7764abb763a1d31864b05606655e61f9857ad4e5253f7cc87fa4ae84ad29c99499b8ef0d566797f688f1a54819a54e09b91502688bc6cef27d83998db5e8fd2befaba61e87cc49243953219af738c46f655b0d5099db0ee57c92be6ef92d07bec68cd77709ebcf591661b993974c8182021e890a96698bfc4848cfe4c91a5f2e36a6f4f57bb02038fd8a92884fc2baef81482f681db258f71125ea3c9a1c061f5024c3f007713c96c945df5ac1fefc1dfe8af34a587bead1a7bd7e341b58f331afd88447c9a5e8a59e95a9719d3073a281afb2ee950efbc09508b54b97284e04f767b22b599215fb66414217445c5a1a45955f0a54fc4b7ec04be29061bb6c379b1a2190392d78968aa6e70cd632fad80cc097c9d360f1415265971dded8c4abcd1d8f5d7a65ca8d5b07027f08c30889c15af222fa4665888056f3018a5765da43b9f4a6470c5180db6aa0b93b498b664e48a3f6a4640ab045c549fb4573813bd94d55623caf59aec276b26ff442c3ccbc288343d98efaee46332afda42b907e3fbc6c84568e7f4cb8ed021f0d8c13e3358a05629c87a35dd4f67be8600df8bcf39f8a2b0e1317e27ed85072fa7d99b2f63758e5c5cdaf9a97cafa3b7334ecf3d2fa7e84337ba40eb39ffb87248d3e8c0ba063121ba75e65e2324a25fd6793227d8390c17dc44f76a19acea0fcbdbe8cf033f15c7632fb6d3af4c4793cfdb27ec170a9928681d71d40b09948e5cdf00174f175d579f817e74ed650cf6eaf63c19a8cacbb0e8f281af2a00a895b09c768cacdd956e309eea3bc073efc8d013a8e9298d6046ae2b6877d63f553a23ea19189ece66f62b37a76ec83c6967d43fa740cd94dba43ead8b737c65a5e5baeaebc5ec9e09faee3e1cb6d3c7625f1b86415de2d3740319ab790e77e059bdc668493c8655b9bc86890e4d5aa726e03961e977ddf60afa554803f914927c425f6e051ff747914ed59ffd348315083c4c81c61f6132791698cb1384db7f237d69c229432f0ab2ff87138a877099d6f3e68de92c8ab2e211ab2238a4e4a65cdf271d7bbb24057a92941cfc53593e73b857da4949a65b07ade911f37d8c09c31b54cac5e6f3a576b0c74465770fade8bd59166b4679b873273560eeb4607adba9a7e01ed8fde510831a9fc5a08f0e8586d1cf0010f16c891e457ad193c19abfe9f21ad47bbff59b562acfb48c50bfa4db9ee1e13677fb2ed4fd94298ed7b0158dcf5bda8ce2eb9ade51aa988476014671fff71689ed46cb8cad981010756a62d12217d8947a40505a41f6576ea7fdd53d5b221798de414b2944f8521563f2ccb33a98a86723e88903bd8afe0662ed75c9e5e3919a3b4c9eb13ff99e2114e59e24e7aeedd517dc1a26b8ac2a234e42edb444685c36178a2fbea4f6a66c1d320bb8f3b572d960dabb8371183d10148aad48678aff8757bd4800dd76349b11db254418c4bdbafb385196d24c43bc0cb1370ffcf8e031a67e54beda1cdb120feb281f29778d3c09f4342809d48a486d544487aee0987450650ea5212909f49d2421ba2837e0ffa6dc33a51518b15c35baf06c8be784a338426e46bbfe6ca283199c1c1376aaa1f5082af32e0425c0e5ce9c34b95962cb2006d9655970f47f45835131326e529c7f03cb0f3e912f556f2cf457e4dc530f62b185412e7fa4bf1d2e820a61b5562edf69ebdaa563880dd0298c051700b639ea814c375a4297706957de021f771f13668b8c2d16d3b5af5fdd82a0582a3b00ec6fb497b0f365586bf0f9f7f5e75e83368f446c0c5f891f60450a3ce45eeddc49ba3e7d89862c5828db512563211e9bc398fce10b50fdab7e43d9931757c5510c7630917d30113dee54b54b18cb474bdcadcb453ca49c55a0fa8b44a6c1c1fbce67896254f0206b9bada078b085b625d64a2a8386208ea07371f628ff6710b84446d4eb4b84de5ff9b795746ad1134b4c82ca2cf5b6f3cd7840fbd96b0f1193d416f7827b1fe672de0590a13ef37c61ef38a73749909f741b3ed219f9dcd17b8f1ef918dd4fd40da7629d5dadc398cd42ddd4796a4a64ab0e554031da0b19ceb1da434750073284e05e5f0e029b83fb4e567884b44dda3687a4106cfcffd6d8781091b1a282e5ae4de682d471cdd36b9af36ebeae06ff4732edcc4fe63073197edd2c8f9154f330497b9d83237a6f8f746e37654b33fd027449fc4b595ef685723957136bcbc96efd9b03175aa7e8b2c82d0e345809ffdee6d2753773c7271abe28bed27eea1c0c85910fffc7023567109611646507b111dcdb706661c5275c1edfcc6432fc3c6766c4e025d4ae36a80afd7021b838f6ada424621b2e89b00a57ca7532c0dc3dc041a7a7b395bc06c0df7ef8dc71f574cfc358434de53bd47b4058094911eff2ada23ed234190050b688fa41a07679648b2b158862cb805d8ed3d0ff239e750f69bc60b163494404025088cdf98fff937c9e29f51f484e7150197022aaca990955ed0018f80762d3ea78271d2334d93c10cd50f552d85fc0eb64e0ce3d0906d5b493f980d0b70563d5341a76267e8b4bc80191d3ed9df6c02869e318cd87d76e6336ef45c79ffae346e902a5164f023ed30cf87dab0a0b3d0f0de1, 0x6acf377b2cc5987c0ec9fd109ce6aeb44f1fc54fed741ea41a5db5ada7b913200200a7, 0x57fddf8e078e0b6454e3c303975ba25a86a8be30fd7af7921c66ade30fa6cd7b3b7400a43d665b7588d9d8478df45b4530874bfc3942ec730d8881527621cfd236e197b85513040e68cd9eafab3ad6498257fddb5b849a8f32629606a13510f470c7efe9ef826eadd8c9bff3ac56f3e68be5db1026b8b7540cf64b01e25ad1059cd71612b8c8e911fc3fef83513b438f39982d0af690b105f74010c828902321d84f9c59e46925ac0d20deffc2ac538fda800bb9801b5eb3db7d0c8cde860c336fc7ad1869452e5baa59aa77a7ebd5b207ebedf0b06e9a4830255]

theorem t12_b (a c : ℕ) (h : segR TR0 Tb_0 12 6 Ms_b gs_b a c = true) : Rng (NoCfg TR0 12 6) Ms_b a (a + c) := segR_sound symTR_TR0 (by norm_num) (by norm_num) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked_b : ∀ M ∈ Ms_b, NoCfg TR0 12 6 M :=
  Rng.mem ((t12_b 0 4 (by decide +kernel)).trans
    ((t12_b 4 1 (by decide +kernel)).trans
    ((t12_b 5 1 (by decide +kernel)).trans
    ((t12_b 6 1 (by decide +kernel)).trans
    ((t12_b 7 1 (by decide +kernel)).trans
    ((t12_b 8 1 (by decide +kernel)).trans
    ((t12_b 9 7 (by decide +kernel)).trans
    ((t12_b 16 2 (by decide +kernel)).trans
    ((t12_b 18 1 (by decide +kernel)).trans
    ((t12_b 19 1 (by decide +kernel)).trans
    (t12_b 20 2 (by decide +kernel)))))))))))) (by decide +kernel)

end Case4
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1182.erdos_1182.variants.small_values.R2.H2.R2.H2.R1.H3.R1.lean
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem checked_cov12 : Cov TR0 12 L12_0 :=
  (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L11_0.length = 46) ((s11_0 0 23 (by decide +kernel)).trans
    (s11_0 23 23 (by decide +kernel)))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L10_0.length = 25) (s10_0 0 25 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L9_0.length = 14) (s9_0 0 14 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L8_0.length = 9) (s8_0 0 9 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L7_0.length = 6) (s7_0 0 6 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L6_0.length = 4) (s6_0 0 4 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L5_0.length = 3) (s5_0 0 3 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L4_0.length = 2) (s4_0 0 2 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L3_0.length = 1) (s3_0 0 1 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L2_0.length = 1) (s2_0 0 1 (by decide +kernel))
    (cov_step symTR_TR0 (by norm_num) (by decide +kernel : L1_0.length = 1) (s1_0 0 1 (by decide +kernel))
    (cov_one))))))))))))

private def memListB (M : ℕ) (l : List ℕ) : Bool :=
  List.rec false (fun x _ ih => Bool.rec ih true (Nat.beq M x)) l

private theorem memListB_spec (M : ℕ) (l : List ℕ) : memListB M l = true → M ∈ l := by
  induction l with
  | nil => intro h; cases h
  | cons x xs ih =>
    intro h
    change Bool.rec (memListB M xs) true (Nat.beq M x) = true at h
    cases hb : Nat.beq M x
    · rw [hb] at h; exact List.mem_cons_of_mem x (ih h)
    · exact (Nat.eq_of_beq_eq_true hb) ▸ List.mem_cons_self

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem l12_covered :
    allN L12_0 (fun M => memListB M Case1.Ms_b || memListB M Case2.Ms_b || memListB M Case3.Ms_b || memListB M Case4.Ms_b) = true := by
  decide +kernel

private theorem allN_mem {l : List ℕ} {p : ℕ → Bool} : allN l p = true → ∀ M ∈ l, p M = true := by
  induction l with
  | nil => intro _ _ h; cases h
  | cons x xs ih =>
    intro h M hM
    change Bool.rec false (allN xs p) (p x) = true at h
    cases hx : p x
    · rw [hx] at h; cases h
    · rw [hx] at h
      rcases List.mem_cons.mp hM with rfl | hM'
      · exact hx
      · exact ih h M hM'

private theorem l12_mem_split {M : ℕ} (hM : M ∈ L12_0) :
    M ∈ Case1.Ms_b ∨ M ∈ Case2.Ms_b ∨ M ∈ Case3.Ms_b ∨ M ∈ Case4.Ms_b := by
  have h := allN_mem l12_covered M hM
  simp only [Bool.or_eq_true] at h
  rcases h with ((h1 | h2) | h3) | h4
  · exact Or.inl (memListB_spec M Case1.Ms_b h1)
  · exact Or.inr (Or.inl (memListB_spec M Case2.Ms_b h2))
  · exact Or.inr (Or.inr (Or.inl (memListB_spec M Case3.Ms_b h3)))
  · exact Or.inr (Or.inr (Or.inr (memListB_spec M Case4.Ms_b h4)))

private theorem checked_six : ∀ M ∈ L12_0, NoCfg TR0 12 6 M := by
  intro M hM
  rcases l12_mem_split hM with h | h | h | h
  · exact Case1.checked_b M h
  · exact Case2.checked_b M h
  · exact Case3.checked_b M h
  · exact Case4.checked_b M h

end OpenTarget

open OpenTarget in
private theorem small_independence : ∀ C : SimpleGraph (Fin 19), Maximal (fun D : SimpleGraph (Fin 19) => D.CliqueFree 3) C → (∀ S : Finset (Fin 19), C.IsIndepSet (S : Set (Fin 19)) → S.card ≤ 7) → Fits m0Val C := by
  intro C hmax ha
  by_contra ho
  have hC := hmax.prop
  have hm := mtf_common_nbr hmax
  have h7 := deg_le_seven hC ha
  obtain ⟨v, -, hv⟩ := Finset.exists_min_image Finset.univ (fun v => C.degree v) ⟨0, Finset.mem_univ _⟩
  replace hv : ∀ w, C.degree v ≤ C.degree w := fun w => hv w (Finset.mem_univ _)
  have hc := nonN_card C v
  have h6 := parity h7 hv
  by_cases h : C.degree v = 6
  · obtain ⟨M, hM, f, hf⟩ := fit_of (show (nonN C v).card = 12 by omega)
      (goal_of tr0_spec hC ha ho checked_cov12 subset_rfl (by omega))
    exact ho (occ_of_noCfg tr0_spec hC hm h7 ha hv h (checked_six M hM) hf)
  have hv5 : C.degree v ≤ 5 := by omega
  obtain ⟨c13, c14, c15, c16, c17, g13, g14, g15, g16⟩ := checked_h2
  replace c14 := c14 c13; replace c15 := c15 c14; replace c16 := c16 c15; replace c17 := c17 c16
  by_cases hd : C.degree v ≤ 1
  · obtain ⟨W, hW, hWc⟩ := Finset.exists_subset_card_eq (show 17 ≤ (nonN C v).card by omega)
    obtain ⟨M, hM, -⟩ := goal_of tr0_spec hC ha ho c17 hW hWc
    rw [List.eq_nil_of_length_eq_zero (show L17_0.length = 0 by rw [L17_0, nfN_eq]; rfl)] at hM
    simp at hM
  obtain h | h | h | h : C.degree v = 5 ∨ C.degree v = 4 ∨ C.degree v = 3 ∨ C.degree v = 2 := by omega
  · obtain ⟨M, hM, f, hf⟩ := fit_of (show (nonN C v).card = 13 by omega) (goal_of tr0_spec hC ha ho c13 subset_rfl (by omega))
    exact ho (occ_of_noCfg tr0_spec hC hm h7 ha hv h (g13 M hM) hf)
  · obtain ⟨M, hM, f, hf⟩ := fit_of (show (nonN C v).card = 14 by omega) (goal_of tr0_spec hC ha ho c14 subset_rfl (by omega))
    exact ho (occ_of_noCfg tr0_spec hC hm h7 ha hv h (g14 M hM) hf)
  · obtain ⟨M, hM, f, hf⟩ := fit_of (show (nonN C v).card = 15 by omega) (goal_of tr0_spec hC ha ho c15 subset_rfl (by omega))
    exact ho (occ_of_noCfg tr0_spec hC hm h7 ha hv h (g15 M hM) hf)
  · obtain ⟨M, hM, f, hf⟩ := fit_of (show (nonN C v).card = 16 by omega) (goal_of tr0_spec hC ha ho c16 subset_rfl (by omega))
    exact ho (occ_of_noCfg tr0_spec hC hm h7 ha hv h (g16 M hM) hf)
end UnrestrictedTen

open UnrestrictedTen SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H3_R1.H2 := by
  classical
  intro C ht
  let fam : Set (SimpleGraph (Fin 19)) := {D | D.CliqueFree 3}
  obtain ⟨D,hCD,hmax⟩ := fam.toFinite.exists_le_maximal (show C ∈ fam from ht)
  have found : Fits m0Val D := by
    by_cases big : ∃ S : Finset (Fin 19), 9 ≤ S.card ∧ D.IsIndepSet (S : Set _)
    · obtain ⟨S,hs,hi⟩ := big
      exact large (n:=10) (m:=618970019714747783169716278) 0 (by decide) D hmax.prop S (by omega) hi
    by_cases eight : ∃ S : Finset (Fin 19), S.card = 8 ∧ D.IsIndepSet (S : Set _)
    · obtain ⟨S,hs,hi⟩ := eight
      exact fits_m0_of_indep_eight D hmax.prop S hs hi (fun I hI hi => big ⟨I,hI.ge,hi⟩)
    apply small_independence D hmax
    intro S hi
    have h₁ : ¬ 9 ≤ S.card := fun h => big ⟨S,h,hi⟩
    have h₂ : S.card ≠ 8 := fun h => eight ⟨S,h,hi⟩
    omega
  obtain ⟨f,hf⟩ := found
  exact ⟨f, fun i j hij hbit hadj => hf i j hij hbit (hCD hadj)⟩
