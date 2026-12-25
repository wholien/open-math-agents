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

private def m1Val : ℕ := 72057645653176374
private def matchLabels1 : Fin 10 → Sum (Fin 4 × Bool) Bool :=
  ![.inl (0, false), .inl (1, false), .inl (2, false), .inl (3, false),
    .inl (3, true), .inl (0, true), .inl (2, true), .inl (1, true),
    .inr false, .inr true]

private theorem fits_m1_of_indep_eight (C : SimpleGraph (Fin 19)) (ht : C.CliqueFree 3)
    (A : Finset (Fin 19)) (hA : A.card = 8) (hind : C.IsIndepSet (A : Set (Fin 19)))
    (hnine : ∀ I : Finset (Fin 19), I.card = 9 → ¬ C.IsIndepSet (I : Set (Fin 19))) :
    Fits m1Val C := by
  have hSmall : ∀ x y, x ∉ A → y ∉ A → x ≠ y → ¬ C.Adj x y →
      (contacts C A x ∪ contacts C A y).card ≤ 4 → Fits m1Val C := by
    intro x y hx hy hxy hn hu
    let U := contacts C A x ∪ contacts C A y
    exact fits_pair C hA hind hx hy hxy U U
      (Finset.union_subset (contacts_subset C A x) (contacts_subset C A y))
      (Finset.union_subset (contacts_subset C A x) (contacts_subset C A y))
      (fun z hz h => Finset.mem_union_left _ (mem_contacts.mpr ⟨hz, h⟩))
      (fun z hz h => Finset.mem_union_right _ (mem_contacts.mpr ⟨hz, h⟩))
      0 3 ∅ ∅ {1, 2, 4, 5} (by unfold validPairSlots m1Val; decide)
      (by simp) (by simp) (by simpa using hu) (fun h => (hn h).elim)
  refine fits_of_indep_eight_gen C ht A hA hind hnine hSmall ?_ ?_ ?_
  · intro x y hx hy hxy hdis hl hr
    refine fits_pair C hA hind hx hy hxy _ _ (contacts_subset C A x) (contacts_subset C A y)
      (fun z hz h => mem_contacts.mpr ⟨hz, h⟩) (fun z hz h => mem_contacts.mpr ⟨hz, h⟩)
      0 1 {4, 5} {2, 3, 7} ∅ (by unfold validPairSlots m1Val; decide)
      ((Finset.card_le_card Finset.sdiff_subset).trans hl)
      ((Finset.card_le_card Finset.sdiff_subset).trans hr)
      (by simp [Finset.disjoint_iff_inter_eq_empty.mp hdis]) (fun _ => by unfold hole m1Val; decide)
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
    by_cases hb : 2 ≤ (X ∩ Y).card
    · exact fits_pair (m := m1Val) C hA hind hx hy hxy X Y (contacts_subset C A x) (contacts_subset C A y)
        (fun z hz h => mem_contacts.mpr ⟨hz, h⟩) (fun z hz h => mem_contacts.mpr ⟨hz, h⟩)
        5 1 {6} {2, 7} {0, 3} (by unfold validPairSlots m1Val; decide)
        (by change (X \ Y).card ≤ 1; omega) (by change (Y \ X).card ≤ 2; omega)
        (by change (X ∩ Y).card ≤ 2; omega) (fun h => (hn h).elim)
    by_cases hx2 : X.card ≤ 2
    · exact fits_pair (m := m1Val) C hA hind hx hy hxy X Y (contacts_subset C A x) (contacts_subset C A y)
        (fun z hz h => mem_contacts.mpr ⟨hz, h⟩) (fun z hz h => mem_contacts.mpr ⟨hz, h⟩)
        5 1 {6} {2, 3, 7} {0} (by unfold validPairSlots m1Val; decide)
        (by change (X \ Y).card ≤ 1; omega) (by change (Y \ X).card ≤ 3; omega)
        (by change (X ∩ Y).card ≤ 1; omega) (fun h => (hn h).elim)
    · exact fits_pair (m := m1Val) C hA hind hx hy hxy X Y (contacts_subset C A x) (contacts_subset C A y)
        (fun z hz h => mem_contacts.mpr ⟨hz, h⟩) (fun z hz h => mem_contacts.mpr ⟨hz, h⟩)
        0 1 {4, 5} {3, 7} {2} (by unfold validPairSlots m1Val; decide)
        (by change (X \ Y).card ≤ 2; omega) (by change (Y \ X).card ≤ 2; omega)
        (by change (X ∩ Y).card ≤ 1; omega) (fun h => (hn h).elim)
  · intro U hU hdeg
    obtain ⟨y0, hy0, z0, hz0, hyz, W, hWU, hWcard, hyW, hzW, hisol⟩ :
        ∃ y0 ∈ U, ∃ z0 ∈ U, y0 ≠ z0 ∧ ∃ W ⊆ U, W.card = 8 ∧ y0 ∉ W ∧ z0 ∉ W ∧
          ∀ u ∈ W ∪ {y0, z0}, ¬ C.Adj y0 u ∧ ¬ C.Adj z0 u := by
      by_cases hedge : ∃ a ∈ U, ∃ b ∈ U, C.Adj a b
      · obtain ⟨a, ha, b, hb, hab⟩ := hedge
        let V := U.erase a
        have hbV : b ∈ V := Finset.mem_erase.mpr ⟨hab.ne.symm, hb⟩
        have hVcard : V.card = 10 := by rw [Finset.card_erase_of_mem ha, hU]
        have hb_iso : ∀ w ∈ V, ¬ C.Adj b w := fun w hw hbw =>
          (Finset.ne_of_mem_erase hw) (hdeg b hb w (Finset.mem_of_mem_erase hw) a ha hbw hab.symm)
        let V' := V.erase b
        have hV'U : V' ⊆ U := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        have hV'card : V'.card = 9 := by rw [Finset.card_erase_of_mem hbV, hVcard]
        obtain ⟨z, hzV', hz_iso⟩ := exists_isolated_of_odd_matching C V' (by omega)
          (fun x hx y hy w hw => hdeg x (hV'U hx) y (hV'U hy) w (hV'U hw))
        let W := V'.erase z
        have hWU : W ⊆ U := (Finset.erase_subset _ _).trans hV'U
        have hbz : b ≠ z := (Finset.ne_of_mem_erase hzV').symm
        refine ⟨b, hb, z, hV'U hzV', hbz, W, hWU,
          by rw [Finset.card_erase_of_mem hzV', hV'card],
          fun h => (Finset.notMem_erase b V) (Finset.mem_of_mem_erase h),
          Finset.notMem_erase z V', fun u hu => ?_⟩
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
        rcases hu with huW | hu_eq | hu_eq
        · have huV' := Finset.mem_of_mem_erase huW
          exact ⟨hb_iso u (Finset.mem_of_mem_erase huV'), hz_iso u huV'⟩
        · rw [hu_eq]; exact ⟨C.irrefl, fun h => hb_iso z (Finset.mem_of_mem_erase hzV') h.symm⟩
        · rw [hu_eq]; exact ⟨hb_iso z (Finset.mem_of_mem_erase hzV'), C.irrefl⟩
      · push Not at hedge
        obtain ⟨y, hy⟩ := Finset.card_pos.mp (by omega : 0 < U.card)
        have h1 : (U.erase y).card = 10 := by rw [Finset.card_erase_of_mem hy, hU]
        obtain ⟨z, hz⟩ := Finset.card_pos.mp (by omega : 0 < (U.erase y).card)
        have hzU : z ∈ U := Finset.mem_of_mem_erase hz
        have hyz' : y ≠ z := (Finset.ne_of_mem_erase hz).symm
        let R := (U.erase y).erase z
        have hRU : R ⊆ U := (Finset.erase_subset _ _).trans (Finset.erase_subset _ _)
        have hRcard : R.card = 9 := by rw [Finset.card_erase_of_mem hz, h1]
        obtain ⟨W, hWR, hWcard⟩ := Finset.exists_subset_card_eq (show 8 ≤ R.card by omega)
        refine ⟨y, hy, z, hzU, hyz', W, hWR.trans hRU, hWcard,
          fun h => (Finset.notMem_erase y U) (Finset.mem_of_mem_erase (hWR h)),
          fun h => (Finset.notMem_erase z (U.erase y)) (hWR h),
          fun u hu => ?_⟩
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hu
        have huU : u ∈ U := by
          rcases hu with huW | rfl | rfl
          exacts [hRU (hWR huW), hy, hzU]
        exact ⟨hedge y hy u huU, hedge z hzU u huU⟩
    obtain ⟨f, hfW, hfadj⟩ := pair_matching C 4 W hWcard
      (fun x hx y hy z hz => hdeg x (hWU hx) y (hWU hy) z (hWU hz))
    let g : Fin 10 → Fin 19 := fun i =>
      match matchLabels1 i with
      | .inl p => f p
      | .inr false => y0
      | .inr true => z0
    have hlabinj : Function.Injective matchLabels1 := by decide
    have hginj : Function.Injective g := by
      intro i j hij
      apply hlabinj
      change (match matchLabels1 i with | .inl p => f p | .inr false => y0 | .inr true => z0) =
             (match matchLabels1 j with | .inl p => f p | .inr false => y0 | .inr true => z0) at hij
      cases hmi : matchLabels1 i with
      | inl pi =>
        cases hmj : matchLabels1 j with
        | inl pj => rw [hmi, hmj] at hij; exact congrArg Sum.inl (f.injective hij)
        | inr b =>
          rw [hmi, hmj] at hij
          cases b <;> dsimp only at hij
          · exact (hyW (hij ▸ hfW pi)).elim
          · exact (hzW (hij ▸ hfW pi)).elim
      | inr bi =>
        cases hmj : matchLabels1 j with
        | inl pj =>
          rw [hmi, hmj] at hij
          cases bi <;> dsimp only at hij
          · exact (hyW (hij.symm ▸ hfW pj)).elim
          · exact (hzW (hij.symm ▸ hfW pj)).elim
        | inr bj =>
          rw [hmi, hmj] at hij
          cases bi <;> cases bj
          · rfl
          · exact (hyz hij).elim
          · exact (hyz hij.symm).elim
          · rfl
    have hgmem : ∀ i : Fin 10, g i ∈ W ∪ {y0, z0} := by
      intro i
      dsimp only [g]
      cases matchLabels1 i with
      | inl p => exact Finset.mem_union_left _ (hfW p)
      | inr b => cases b <;> simp
    have hbit : ∀ i j : Fin 10, i < j → ∀ pi pj : Fin 4 × Bool,
        matchLabels1 i = .inl pi → matchLabels1 j = .inl pj → pi.1 = pj.1 →
        hole m1Val i j = true := by unfold hole m1Val; decide
    refine ⟨⟨g, hginj⟩, ?_⟩
    intro i j hij hfalse hadj
    change C.Adj (g i) (g j) at hadj
    cases hmi : matchLabels1 i with
    | inr bi =>
      cases bi
      · exact (hisol (g j) (hgmem j)).1 (by simpa [g, hmi] using hadj)
      · exact (hisol (g j) (hgmem j)).2 (by simpa [g, hmi] using hadj)
    | inl pi =>
      cases hmj : matchLabels1 j with
      | inr bj =>
        cases bj
        · exact (hisol (g i) (hgmem i)).1 (by simpa [g, hmj] using hadj.symm)
        · exact (hisol (g i) (hgmem i)).2 (by simpa [g, hmj] using hadj.symm)
      | inl pj =>
        have hadj' : C.Adj (f pi) (f pj) := by simpa [g, hmi, hmj] using hadj
        have h := hbit i j hij pi pj hmi hmj (hfadj pi pj hadj')
        simp only [hole, min_eq_left hij.le, max_eq_right hij.le, hfalse] at h
        cases h

end AlphaEight
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1182.erdos_1182.variants.small_values.R2.H2.R2.H2.R1.H1.lean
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


def Tb_1 : Tab := (
  0x6321054798531206479874251306982103564798543210679874125306987613025498621305479841025367987310256498203156479897523016489832015647985213064797130256486432105798976302154897425130689813025647632015479865310247983210564798653012479894321506789623015478972305164853021647985402136798721305649851032647989873025164984215306798230156477321056498320156479853210647983102564798651302479876413025986230154798986301254743021567986521304798213056479843215067981032564798402153679871302564984215306798302156479873025164985213064798130256479863012547982301564798930215647898302156479730251648942153067896301254789130256478903215647892301564789876543210,
  0xfff76f200fff76f300fff7313d8fff5132f8fff520200ffff26160ff763f300ffff56168fff97f21876543f501f5421f400ffff26360fffff433cfff2132a8ffff3136cff762f300ff5213370ff63123fcfffff7301fff1022f0fff5133f8fff3122a8fff305294fff3212a8ff742f3f4ff63023b0fff6352acffff53270fff7312d8ffff35270fff6122e0fff2012f0ffff32274ffff1326cf542134ecff741f3e8ff761f3e4fff6123e0fff4102dcffff23274ffff3126cfffff3238fffff5230ff421334cff73013d8fff30136cfffff7334fff6322b0fff302274ffff021d4ff975f3d0ff765f401f9832f4ccff985f3c8ffff3434cff971f3c4f6432f4c0ff976f3bcff974f3b8ff981f3b4fff6323b0fff6353acfff76f201ffff56268ff32013a8fffff2224fff523270ffff62260ff765f301ff63053a4f73201478ff943f3a0ff962f39cff973f318ff972f398fff305394fff540290fff72128cfff510288fffff122cffff17240ff987f384ff984f380ff982f37cff983f31cfff76f301ff7321378fff302374fff526354fff523370fff304358ffff65268ffff12250fff30126cffff1316cffff65168f7641f464fffff9320fffff6328ffff26260ffff21250ff986f35cfff304258fff526254fffff423cfffff6228ffff12150ffff3424cfffff9220fffff7234f7654f401fffff7201ffff01148ffff10148ffff04144ffffff138ffff17140fffff413cfffff3138fffff7134fffff5130fffff9120fffff112cfffff6128fffff2124fffff7101ffffff122ffff8f11effff7f11affff4f116ffff6f112ffff1f10effff0f10affff2f106ffff6f103,
  0x2d12e130020a2ac2882140a52f007c27f2ef2bf23f07d0f907920f2e72b50f80db01f2e50e92cd0bb0dd0e50d521b2a603b03e03a23e2b72ed01724b23729723d0760f126201603f0a90b220626f0da0472eb2f506f2bd2af2b925905b0750bd0ad06b09d0ed22d0b906d05324d0b626604f0f62b626d28f25b0332760b50f428b2a523b0d92120d10ac02b09921524325126822c20108e0550630710c522a03909804501c0b803c0350d20a101a02e01e2040bc0cd04d0190a606506c08605601005907402f01d02d06122920d00f08b0b12b02942850640660c42a40910280800380310e00600250a222220502308525201805409000700b07e20320b2360142340150a803202c08d05c03000a2490f00810880c00120440200a00b00c109428904604907205828d20220922506204304a06a00e0890510d80132322b40360062240220410110840030d40522c900d0340c902608c0d004b0480240b404c2420290c80a405a00c02707824a02a070068009021050005042002008040004001000,
  257,
  0x2080c0c1e10cc1a00680ae1021a188a1718bc1a000c0804bc1a208a17308a177ca4232cb61a1c0c6908ac1a00440c08a81a0c026604021908021900520a040e19e09a1a1c4a5f3c0c5f04022b05002300200b108a1700320b30d41a18d21a30d81a10ce1a0ce21a08ce1a04ce1a00521100561100780c14f41a10ce1700006a0c7c1900300c00005b00e60e00c00e3c8a5e007c0e100c191c4a69002c11006e0d04084701000f00181014f41918f4191062190806170c0a6900be0d1c02690c3619009811883619184a6b683619000a573c0c6b00640e00c4103c10690008681c8e2310c41a04be1a1ca42308b61a14a81a10a81a004c0b14a21a000228084e1a08841a6c7c1a087c1a08062d18781a00760b246c1a0c621a00240a00aa0b08921a74b61d043c1e00b60a046a1e0c021b31e21a790a1e009a0a00900a3c102218cc1a11501a050022007a0a09281a05281a191c1a151c1a0d1c1a0cf41a08f41a10e21a2d501a0c3236000039182e1a000042014e0b102a1a10221a08461a10161a08141a04141aa4524514101a10101a100e1ae9521d14161a142a1a044e1a00040b11261a04082309261a00c80b00a4100c7819006c0a0014110c14233c0c66003e110050110d6019002a0d1c52231c0a6904cc1a18521a3ca42304b41718f41a0c98191d8e1d14b61d38801d95ac1d18801d00740e00360e001a0a000c0e01fa0b000c1000e40b008e0a009c0f0406220000466d501a00006d707c190402230c4a1a00a40d71761a04ce1918522c04be1900ba0b08181900002708881a1c0a66003c0b00841100380a14621a000a0a10621a0c461a044e19049a1a007e0920322c1c0a5f007a100c221a00740b04881a14181908ce19084e190c0e1a006a0e0c901b048a1b0c101a00420f000402001a0b28361904781a000076044a1a0c02361c022200ac0f00da0b01000a18d81a00001800dc113c0c6900800c3c522318a61a00820b009c0900d8090c9c2308be1a04a81a00004801160918a81a08ce17000608005610007e0d089a1a1c0a2300900d00004dfc14231c1423084a1a00580b00360a04341a008e0d0ca61a00960d0c421a0c0e1b60361900b00b3c142300520f00140c088a2c0c2a1a00060c183619040c1a04181934501a000035004a0b00640a000a0800140a004a0a00380e00660900640c00180d20942e0c881b15261a000040111c1a04941a0c781a0402473036190410190cce1704ce17050047008a1100006c00c40f08381a00007f00120f001e0900005a0044113c0269009a0b00340f048c1a08a61a006e10048a233c9c2300920b1d00230c022300080f01000d0c521a08341a3c0a6600c40b007c1100d60b00540f00460e00004f007c0c00c20b00be0f14a61a00003c00b60e04061b00920d00006800003a00c00f003e0c08101900005708be1900080b00006708421a04a61a00ac0b00461000420b088c1a008a0f00000520922e006a0a14521a000414080c1a003e0e08101a14421a00420d009a0e00620d01000b009011000a2000400f00006400940d08082e00940b001009080e1a00220b003a0b0000070006113c0a5f00140e00040f005c0b004e0d18421a08022e00500f000021008a0900100a00005600003304421a08d81a04021b000e0f1c0223040e1a00280d000004005a0b01260d08501a000a1100840d00560b00bc0d00002904d81a00a80d00860b00400b009c0b04221a000e0b007c0a004a0d04121a000411000a1000ac0d00001c000a0e00780d00860d08221a0052100000540c0a2300100c00720f000c1100380d00d80d00720b003e0a009c0d009a0d00120d007c0f00320f000032008e0b00060f008c0d00004100321100460a00300b00020b00640d00000000880d00a40b00004b00460d00180900520b00980f08121a00881100220d000c0a008a0d00560d002611000038003e0d04d61b00260d00005500060d00003d00020f000c0f00520d00000100140b00340d00080d000e0d00001500400d00300d00007e00800b00100f00140f00000600001600460f000a0b00500d00020d00040d00100d00060900640b00320d00001f000c0d00ce09000003000020007c0d000030000a0d00001400140d000002000012)

def L1_1 : List Nat := [0]
noncomputable def L2_1 : List Nat := nfN L1_1 fun l => ups 1 1 1 l 0x1
noncomputable def L3_1 : List Nat := nfN L2_1 fun l => ups 2 1 1 l 0x2
noncomputable def L4_1 : List Nat := nfN L3_1 fun l => ups 3 1 2 l 0x2a
noncomputable def L5_1 : List Nat := nfN L4_1 fun l => ups 4 2 3 l 0x5724
noncomputable def L6_1 : List Nat := nfN L5_1 fun l => ups 5 3 4 l 0x3720de6
noncomputable def L7_1 : List Nat := nfN L6_1 fun l => ups 6 4 6 l 0xabc32a293108
noncomputable def L8_1 : List Nat := nfN L7_1 fun l => ups 7 6 9 l 0x33977d0326d1aace37b749
noncomputable def L9_1 : List Nat := nfN L8_1 fun l => ups 8 9 14 l 0xde599cd44cdc7ddec3fa35f603b5b8ad7ce2a6c
noncomputable def L10_1 : List Nat := nfN L9_1 fun l => ups 9 14 25 l 0xc23786253a3c599a12c6871e2c0814472356a1a4ac8c7a0fbd1c4fa754d7bbd06ea1efb66e4df2a3
noncomputable def L11_1 : List Nat := nfN L10_1 fun l => ups 10 25 46 l 0x20be375913afca056377d616dfed5f521c9d2f1fb108cb7c6af9d60ec74fce544eb794c45adecf09162fbe6d63cdac65e2ccba56e7b2e4fa4d856b7fb67f77ae6d3d644666b496f5002535ce4c6a02a7ac1f35531
noncomputable def L12_1 : List Nat := nfN L11_1 fun l => ups 11 46 72 l 0x229688623eeffd8c31826ac9277e2df846c23d24597b1f29760d87384502f5b3787a11d13ed468944ddd56fc1220a5177c2f7cf02502c85192be4c9bfd32e406eeeca529ec4dbd50ea2f9c2462e81f7ec11727c9aaa5ea8b08def3e724da5b480b8da444f863fc7ae210010cd84eb0af9c2c95d9899caf9fb806d0782450424b1305973cbbe70b1b10cf77d9ee850eff6e5af3a110
noncomputable def L13_1 : List Nat := nfN L12_1 fun l => ups 12 72 64 l 0x6a6a75b85612c84d11418d24c73506326f73f4ec92385ccc1e2b0d9f093f02c1d4783a121a1be37741ca974dadd262777e44c0d283a9d814e10a2db4aee7f9ee8c8628343a80ca1e3fd82ae2886a0c12ec0f9c98800363a24bbf96f0bd7a0416f74878a8a033221394e8366c12cbf5f6095c64de868fd55ff402bea19cb4213e47583d4446a1cac0496cc881ca9779d6d80
noncomputable def L14_1 : List Nat := nfN L13_1 fun l => ups 13 64 22 l 0x1641fa483f6a07ed00fd1c1f3303e4607ce80f9e01f4683d8e07a980f6301eb403d98078464ec849de0579c02eba0c6aaa0857010
noncomputable def L15_1 : List Nat := nfN L14_1 fun l => ups 14 22 1 l 0x39dce
noncomputable def L16_1 : List Nat := nfN L15_1 fun l => ups 15 1 0 l 0x0

def c1_1 : List Nat := [0x10001]

def c2_1 : List Nat := [0xc00000010001]

def c3_1 : List Nat := [0x100010001]

def c4_1 : List Nat := [0x10001, 0x19640a0100010001]

def c5_1 : List Nat := [0x10001, 0x16cec06c0ba0f0100010001, 0x360290100010001]

def c6_1 : List Nat := [0x10001, 0x25530540100010001, 0x840100010001, 0xabd5cd20400010001]

def c7_1 : List Nat := [0xd23b0016, 0x244800c00000010001, 0xc0600100010001, 0x1870000010001, 0x16cf0380780400010001, 0x4fbc28803600500010001]

def c8_1 : List Nat := [0x3965e84380000010001, 0x3600100010001, 0x7800000f03b0016, 0x300010001, 0x7fb5f47ef423e0409f55742d0c8806a6b6274a139bc0c23eb8b8500010001, 0x8d64b33cbef1956f662203100600010001, 0x44eae940400010001, 0x200956f38700010001, 0x5a71a48616c07c22600c00010001]

def c9_1 : List Nat := [0x19d3a027b0026, 0x1467b0016, 0x1467b0016, 0x10001, 0xbb9ff25320e271fe6ec948f854295b49dcafd2680400010001, 0xd676c3e6e646088e0ceeb597da867f762b58159c329431450400010001, 0x11e1582b2136d9e051804540300010001, 0x25e963a4c404cf6734bd0500010001, 0xc00010001, 0x80b6ed250100010001, 0xcfe7438c010e3b0016, 0x15181000010001, 0x4a4da63e7c72fe86a1200010001, 0xe0dcf143df4f1a0f7801500010001]

def c10_1 : List Nat := [0x1d13b0016, 0x1deb7c2648cd522ec2a601b2b6e3b15aafc6b58984bfd8300010001, 0x7a9a303b0fc9a97fbdbfa21351d66bda2aa0800010001, 0xb9f9b6b2142f78606b5a03ca9cc356a0b00010001, 0x36dc822f808577962a483bd33198800010001, 0x1bd21762d59496a6a1f91f073ca2735d640300010001, 0xb60f1b50bf843c89b9e9e5b5830136200800010001, 0x25489524af8c2d2ae39cd797c8bc91c08fc80700010001, 0x2b19e13b833cf09c80a00010001, 0x99adb5bf5a4ef9341d7fc8e4ee23ea35fe2fcd38549994c45e011b65ec011d51bf601000010001, 0xad7fb80ddb81918e0801c23b0016, 0xa01920547898c01c23b0016, 0x2a33b0016, 0x4b03b0016, 0x62e08004a2860003b0026, 0x1300010001, 0x74e75908f826d486797f3d50027c4101400010001, 0x1f2324ee0d106308647849d9200010001, 0x1fa9c474fda7cb6e95c62cb50d20da8d8969e35b481c00010001, 0x1f4134ec018a9af355defa97cc6ac3c4f2349b00010001, 0xb9a01f00010001, 0x1769e9926ef33cf345708ce12269dd9200010001, 0x37d31c5afa22357fbdb2100010001, 0x387a97d142cc7ce6aa30012c3b0016, 0xb6a7c2a738248084de6ec8baa2802500010001]

def c11_1 : List Nat := [0x892c20626810026, 0x1963346a2810026, 0x368083190021, 0xadec7c71c10026, 0x8723020ca90022, 0x4dcbd69690022, 0x685a05a50021, 0x1b355fa3cc262b73e6c34ff0061, 0xfe916e50021, 0xf0caea06eecdba20037, 0x1bb3e231c10026, 0xfa3da65bcb579a0bd5b5f1dabc765c091160048, 0x4b007f8ed50031, 0x9bf9425110022, 0x7b8220016, 0x168480014, 0x26773d64002880000010001, 0x12a105406528415c71bcc8bbea4b7769055f203bb054e097704046e00200010001, 0x138194d0e2797508d42e1b9acd527fefdc283c42625fe584325ef3bea311af989997c1abdce2ef01f75de6ce3180c0f2f8d00010001, 0x5bba80014, 0x4a7932605323772be12fdb4528ea54a80034, 0x13531362955b035b7157e9d0028, 0x15a4123b228c2007322151b4239d60025, 0x49fb80014, 0xa7738fd680025, 0x4124e3273ae2d2166148e168d4f459d0048, 0x1e402577ae941f68a1531db3cf160025, 0x12623e9100ce7c3a20026, 0x2e52000cd2110a077e60be107d1bdc01fcef9641455fa89672b50a1ef816c0d9b58f13d157532a8625c65d6e3d44c39a777b7f4963bec500417d065d130cf9ba522563b462ca5b035de686c413353541c09a374ea1700010001, 0x4541380f63a1ee3067fff0062, 0x5283b0016, 0x57ae8c67b6aaefc126faecbda88770e1b0001d00010001, 0x237a40ed8987d4c10f129100010001, 0x17328b59471af2e95a62451aaa4a7a4077c1c03286f0017, 0x21dc37eb37fea4f1280866fedf05eff7b712b3a00b4160015, 0x5dd6a46c83d67f2cd564946cb8b5b888390ffdec0cf850038, 0x9ba3b97ddf9525ab68e7228d8b5f1f98924a076d43c717002943b0016, 0x51507645fd8fea80eb48d747adce2b4f4a510a0264a2ec1950002f00010001, 0x5dc08e0865fad9b960240daeef0017, 0x12e3e51c3f20b7ab89147a30ed73b61d2d8c3badb22600010001, 0x199ec0b9a3b0016, 0x60fa5b6dd371023cb38aaee8a03de3b0016, 0x1acd42398edff9e1c9bb18003b0026, 0x7c7403c00010001, 0x125a180486d5329055e9dba4580ee9c004100010001, 0x5b203531e8fcf9a09226c189d3f61a5514014a3b0016]

def c12_1 : List Nat := [0xa9b4379fe220028, 0x57adae42ac49f8ff0041, 0xd1b83490021, 0xf0d804099da190032, 0x2aec9e5ecc8cba20c10035, 0xdbce7b1c36a518c190041, 0x40dc7df90021, 0x28be13f6a08a497e8fd77f899631b61af0022, 0x18b53a102f0022, 0x7a0ce1a441cc8956e10044, 0x35a795ff50a96010031, 0x52e8cbb4b5b38444a30f18749df90061, 0x80b170daaf996d5c30f62a89f0b44981999be169d0525bc410062, 0x99f03d459c342a5f81cce41b05d60d5ed234e80064, 0x2bed27aaf30dc9ecfe9159894d99ccbfc9bd899e3cdff90071, 0xa1d7a1493b945f390051, 0x55a0de07f7bb54241bf79744153b7bd5988d35ae8ecfb8c63ee0874b91abb5b7ee6e31dcd65577100d2220047, 0xb83eea6734fd7a673902951a734139b680065, 0x110e5a090dd53398bc3be1486eecb62bc7263c9d0038, 0xa2f42edf4c5a5bd6c7f04a3b33c24bf39419167b2f4363fdcc7db1d1600a5, 0x10e0e61637a3320c9b17023a36ce82cdecce8ab728f513a8f46f294220057, 0x6833edc66cff9673abce405cd145b4202f0062, 0x31427ae7010026, 0x1ebeb9de18aa6e093694635ae76d74047b6592395bc71f3cd20a75ffa890cc667df5f93e92ea136f41d17f0064, 0x5a452c10021, 0x2724af93bd13e187f2e7b8370bf8dce0f9de2e6aef094b0fde1c331f6d922580dcddfb096864d834bbcc742d6e0be990d0fef93043a311218ca6f47c5bd7f962b2bb7e3a3419b31ba0e9ce16043c777caeb1d87cea087f0124, 0x952480014, 0x8b4da1e736af1bcba13b6941ba76332bc5694678b36a7422bc4b319ba803cec10e320b2ac25784803fffff00e1, 0x154dc1f9a53aa493ba690e58310041, 0x416867410021, 0x37b7f6810021, 0x3681ad874010026, 0x1037893ca110031, 0x189c80014, 0xd52ef22410022, 0x3c13e374620026, 0x4641216c10022, 0x354b9f410021, 0x1aa5cc84a010026, 0x8bb511976d10031, 0x20569eb94bfdb86d1edc10041, 0xa7828aedaf90031, 0x19186e603b7937c880025, 0xbdc11ace100992460010025, 0x29e83bc57ff88fc9494368809e4080038, 0x1038046beb8c10031, 0x4a8168d795681645a10051, 0x7fb1a64d4b08487aa8a32ee7d756c77703c65e5e412153881ffca3e4acb86159e290a6c9ac5957b871377d68ff80029, 0x1dc76783943081794cba2ecd68255dceadf887983e6713f889fe10ad4f2ee4748a8176459b16968894fb80edcf9829ef0027, 0x3dd3bcd3fa49b669f898eeebd486f748fc909afb160058, 0x24c52fdc784cc80035, 0x7efc80014, 0x782800510021, 0x3c900ec2810022, 0xc208c51810022, 0x48b43825010022, 0x5c67b73722110031, 0x4384030ebf2b3010035, 0xda065ec10021, 0x5a03b0016, 0xa5430f0b89da5f058705bcd4af74a243db936d201f00010001, 0x1afe5064680335f6f0017, 0x713e0959f89566b357e599a100bb49402f6f0027, 0x1e7b77d27f8ba3d774d1222650ab8ef64507ec101ef32183960027, 0x107dea285ac635bcf30ae43c241336612202f6f0057, 0x10b5c344d571fcbaf6859bd61caeefe0f80b0bd32f37663e5498115e048a875f1adbf071bea36f253c17dcc8aa95710454e27f0044, 0x3218d478563b00cc32d20c14ba45f4e84661e54df0200fe86f0017, 0x18c900ca83b0016, 0x86b32cd9ed8f995fd557889f09db03400010001, 0x96da090caefba0d8de89e07d5df46ac980003b0026, 0x2691375b510d5f315027b22b1e813b5daab3e15608e357d7d0ceb689f4a9afa3400010001, 0x14ea6ad55bb3ff3074363f10a4183d86428a9b81fa9a003b0026]

def c13_1 : List Nat := [0x1ce797e8efba440080038, 0x16563d25104bb00e3a10044, 0x1cc892c3a785080035, 0x6b3667401ca18c2010051, 0x2c187edbbe04c3f010041, 0x7c60446e77d554bcb324f531da9df100894010079, 0x2dedd0ef0b38add868010046, 0x46b941752e01d77ceea7c10061, 0x16cced9d32a2cbeac64c640314e31d4591a810064, 0x4052e31f372dae992bd7a472290041, 0x201fdf00c259d810041, 0x150bf59fb80929a10a0dea86c1c3be9644221b184387d010077, 0x5f18217620d80a90041, 0x6c33fc6c092d51e8b038cb6f7f9a389b10083, 0x399c8b12f29ea5d7d3f905b786add418502f3a52a3053fffff00e1, 0x1ce61c42c2f0022, 0x94b54fb31d5453129338971068024166bcaaf0022, 0x554b44910021, 0x21dfe5e2d3cec8a2080039, 0x554b33810021, 0x42bad117b78b681ee4728eac71010058, 0x18a27877001ed0032, 0x27754a74cbde673533db00ff0061, 0x5822fd790021, 0x2e3337d190021, 0x5a7d4d2a756e978d08ce10061, 0x4c95a5fab76d96b5ec3c08ba8dd90061, 0x7ac72b678e304c7dfaeadb0e082010059, 0x7eb8827bc290031, 0x967ef47e58a5a71fda49e010048, 0x1ff41c3f9b50cf10041, 0x2e0ee4950021, 0x3ff82d3d3010026, 0x15ad8db600edd0032, 0x10b585f6e91c9fc7f90041, 0x416447590021, 0x6bb15b231f50cc50c26c4ed79291528010068, 0x1baea372fd81da74c010039, 0x96d5e4ec242710032, 0x665ae0932fed0b0b40031d579b8c972e48d566010079, 0xeb67af02f0022, 0x1e42b6b70ba8fcd8ebb19acfd13477b94bc16a810077, 0x22d1b3500752310032, 0xb881e773d675c7a14ff154e977a0a9eefd998010059, 0x25f759a095edd0031, 0x9f2d12d0c6990031, 0xb6f9393ed0022, 0x2ae2265d610022, 0xe3b867da10022, 0x2b3d2084250022, 0x757c25b9b97d0031, 0x55d7153128297410035, 0x28ce94159ad46cb0b2a2d6010048, 0x648451e119bd80be363fa3a3b9f90061, 0xd3cef1c90021, 0x9798441548350031, 0x149eec03135490031, 0xdfddaf7a7320e09c050d9aa48080037, 0x6f0766f148285343d90051, 0x9104bdd31405c22430fd282ecaa669e14b5d8039b012a87d0cdaa220047, 0x3ffc0db63b0016, 0x23f81dd62fe4ee5ec8a3693574648c0db63b0016, 0x1271a30e9c913314a8fbae6a6f52f36eb24393a6c424876e0171661991f04286351e6287b0026, 0x428cb7ee54dadc409a472ed1b18fbeddcded8fa1d9b5a0718b238f38dfdea8ad5398003b0026]

def c14_1 : List Nat := [0xbff372fa50160c40080039, 0x6674ac8d4db806b9fdd10044, 0x91f9d6ee51460a1c5abdf76e9df6cd90081, 0x28e774ec975b90032, 0x2b3162ee9647550032, 0xbaf99b6ff8fc10032, 0x19f2accba91bd1caec2847977dae010044, 0x31bc0ab8410022, 0x18baf6c690021, 0x2a51583510022, 0xbd5689d656390031, 0x6883d81118b27258d50041, 0x6a085788e88390032, 0xfc793949cb3e010035, 0x1b83d5223f6b10031, 0x15b9213ce18e110032, 0x3150d651673e1f40c10041, 0x4159f23e4a557c10035, 0x238033cc8f7b50031, 0xc50efbe4bf01c3c10041, 0x11f29abdfe24b90032, 0x7e5944319704b810036]

def c15_1 : List Nat := [0x26d6da998bf9f9db73b080044]

def g12_1 : List Nat := [0x550e20a5d42afcd65badd9aa704708df15bb4f5b4dc163cfc72cccc3f0ad8d39e67b4d23cae393d84ec23f9bb64c48f39418d26150bff578772917aa8291c49988878c8da81fbf12e6805d203a61283fea5fd993e928a526e644b802661f089d8081ce0512e475c471fa7e156bcd7659de7ac8b197de7c8879dc44c49d9c73a8d99a3340a30a14405e92435ddb6842c0f78d48aa7fbb2dd2d2e54b90d75b802a4e4a9f9ec06a2d9b4bf6244feff958a50e41c2332fdc679edb7833696bc4c0a9ed721fb870801559f43c8c0d3ebdb691516cf49f9adfb0dca229100623307ee9b87475f7945f7ca7523fe638a467b392c7fdcf1ab4d83f9d3d60ba608f354919a78b683765db89fa04f487ccda1e7a998599e40171e00544, 0x7e63d0629f6dab99438d490799af4fc006ffc50bd6d290c40d8fbc8c33314c656b0a4c8bb14126b2dc90000c8, 0x48bfa853b8ed8bded027d29d2948ca0c97ebbb8facdf2af82ea6b26cda4dac73f9f8fff16bb73a0dd13703dd03e2e2e38606a181e324d4f26a7bee831900d6919596c6bb104f50e7b6c79eeee06a7a2f629982a9eb10196648d25bcd00d19bbff33881b7da6195aa303ae69f1b8e56c267565781c4dadd3d77446256c8c3e88e1f5f670f09e937aa77b6f18bb7e7dac352d9df4370236eb340e118b329517f5b4577d439561024be24ab05b2cf28aef2e126003e4, 0x52b31a6f4cf4bacbf6d7285b937676e04277e44b8797b6ecc357952f89a90e60a130068, 0x9efc624501539b3e610ce7ca982d4013139366711bd0c401090a924eff51fc27c96713358107659ea7f5dee89b5b5874e805320836479c470c00264c38ede93f2da0b4a0c326948f42953d777a4d055169973860a7b1856af556c768af1d97099f671182b18b8744928e941d124c00275, 0x18cbdf2c21e95f644a0af011a230cff4bc56216e5ea72f5aeac162ccaf9a6af6916a67cb0a0f6a3605e55cb51c7f340482c5d732ee35cfd152235b333badcf9af838e868f0d46db96a201d2652e8e3f71dadcad76223d8997de843206d3c2f77a8277d7ec59f19faae5fad2071b56aa4e04600214, 0x9a1ea5a7a164449dc556181def127ebbee67e6484ef13a0f912d54a33df525725c34acfdeac9efdccf5c114f8e887488c61960f56b4689769bdd392e13800365db2a9e6987e6d58b021b887ac84542347c200ab5651f0b62abee489d5ee574954b796873ba1c62735684f40516eb9f87616554d033c8a6c2fa53a08bd49f92cd0e7cb73f51fdaca42fba6402c8ecbf95bf9d96e24780a77878ac829cd23c8133d11a982ea993ecd0134818ffa8f84ccc6dd6b8a66462b9599dcf87ab3bd772f93101925bf9cdf95f4a5c72bb18dac43046c7ad1c5405ea810dcfd575cf771da650047e20424, 0x7521925ebe40817c181be03aeaccef78a0ea48fb7898dfd71e4dbcb039590bc4a0bbe4f313c96163276a4d64df76353d7e96f0ee50ca1c7934d38b566aef8dae52483283fd4076d6181f41f5385ab289f47fdfcc8ce26674e1cbb571fc6b65e7e73e3a4f6b9e15b0a0195362a7e2d8e718ad46f446f879d3d1e533c09493f07196f90d168371fa7b6d0551683b0bb057910ed0a494d06d2c154fdeef1c1b472293ec32723a8b28aefc0779a4ff12600394, 0x2d331005bac0b0c5000c469e1f7567077c04bb919f8c7dfc0544abc99cf4085432a9196762363667ed0ff13bd45dfd1ffac2f0627ba08059a8b155ef83af7d76f2cf80320ab47c910966dfe5582dc71779c23b01c2f2cc363ba3ce7ec111ff745c00175, 0x8e0174652492a52e5bcdfbbb2f2776a44dc1953644256be88bd627783cd2cbf32b86cdc9f104e265a8f773734bcac5d1a8986efcf24ccc28950e390797fff9d22c969f673187b636ac5285171933f8dccea659e6b78aa68f31e7efa0c176865eb1a16c82d79489cfa50a9aff350111770ef5a3b77bf9b774495c034e00314, 0x773c6e6698701943265bcf8d83b93ebf0bcd91e9bd9ac9395bf137b5e2fae12526d14bade0a14623a5d3d81638823b25e09273c0f4c3ef387e5a9e93e85731366ee350eabde7f3a2a214b3ffa29748bcba27e54fefff03aed953f41f54d204147b2eee0b4be304ac6ede78d179728175329f2a7e76d7d8e6121f64f202f3, 0x1bf6ccdf65bcbd750c444b460eef18b2f3224576973a7dce697de27411a6aae49404e5a446eab89a5000bd748ee5be41e47be11ff30ee1c5402a244d231eb93ec7aa094ad4651e0ddc9771f7a39cf925b543a1a65a313d93350dbc5e7019141d6487363e4140daf616b48fbd35d5c162e3c941b3a62b43da3382be12a198374e9773c4ceecb326fa34400275, 0xf3cfecb5c702f30d63b4f56d58508972af790fc337d8ba8d9fb1a47238be8fd99a684181765189e4e2ece6948b8a423d38c1851b21bbd26a795b959008d51ad36e95487d55f248382dc2c823a12afaf650fdac3eb0f010ff578f4862aa9af82357c39f82b5791230160f4f273df2d5f6198f5aa924a63ede90cd44e4742dd2e66e5397a4153b2dc514235261d773e9a24c98e3e5a400ca9b952fb81a4317b010588462da6414c2e3326f8d966c0a1296342f2ba4871c4194f74d17643a901028de7d836930a674a7018b4b162ab099a4deb65743f9899eb57059b65d8b5621801fb4fdf16545b4ed777d7da5afc36d19da05347d0c0ab80189ff8c6b7f28319618f1086dfb530c00a4151cecb34b1efc6f40bc3de81f7f508150b534b65fea34813e2ad67c5dd6789249b547cbfee62082f8952aa4cbba92f93bea60a03a8806ff4093f79942753eebaece846f6df6ad678a98aad651c498e63bc1ef58e8425c372c8c2a17b156e88918735a78f1b5a0114a9c4d0d91566057c5dfb98a3b2cc355ca4774cc9e495d196186838018af49988d0e2b450f9663da7c2c85f8a1347d7e693944cdba45cfa2ee9f40055b020703, 0x60366a2558402476e56a0204e5172ec468e4a5e9e7fec5feffaf7d22443a765b4d417c26f3786206bb06481eef3e26b9c7e0ef144fbbe7ae08a8d7bd6a3b45331c497c76b5c5f0b0b5b93bb0d027b0fc78f2b0b4c6e840f5f732610d441efc398729c86413910534a9a066baea303332a8a86446c00f47a78aa40314e292ff691a80d366a444cb2c06b9fdc8f8068c81745354dc2aa561f47a3d7befa508d04bd076bd3c44d26f7a4f31824035a44e2d46e12980985f0009952933906086f2ad602da65200b8284d1613ba5dd98fca0473b30b8e7a63410df981fe24df315e2391e44e34baeda2a97559b00523, 0x100f00dcbf5499b105a7d38fdcca8474ba0d74c76128dcf1d12d1acd2f9e99ac36c0bc5b171b73dae8688f2921d8d4d0b4e94b3164888db27ccf785503b5d3c1af3a93346c3f07e30e830f31a5526ec41dbece71186ae4d57ba14ac9064dc9583e6b17e4effe5f256f15137972b1d83b7f6ea680a4708cbf67d4a3b9d63e49dc53789aa637e30db2128f1e9d244a2e686cfc1922955a1173db2133e3b38cac912bd57a43305dbb026364b937357dc2b7c9531102f5888958fe692be9780340421b7ead467618582cb78315ef05f2ce6c987c03ba050fc3ea05fe59611a28c06e7e21886b905dedc018440868626ac376151cb3b2bc49d15298ffc543f58ac154155836e50043ebaa86308756e58c4a350fba9c99948bc347d090f5a886a981548069ede258ad1c5e7bd2dbb7c9d68833541c8f2ef6244484e0a8bac9d246b67ef21d934574643d063a1080cf85a46095a1759b2316d3881c2d537c8c0a85ba33753e89c3841679b3655968d324ab30bd226f7547c2f8e2cbf296e78523d19a0faff3951a02c3d0b8a6a01787edf9c888136b762ae8b17b39fe1fca5e0e16b21945213bda3279dd3f60a1d583b2c473f80832, 0x3ef06f98eb58a4465427d6fa675fc9c968453cf0575e9997b6707a294e616390eb614caae8a0e2e89cbc5638c71edebcd3399b41c35c4d956a972b72f0091b6e4227cefb6aa0fe90b3f36b78baf8cba969e71d2c819879f0bdc32eb820feb5ca60a23e64849b09bf1bdb30540b9fac0fb4438b7b17cc068eb58113ee7109dd772c48ff7ebae5d5eadb4cca5f182470179757f04cd2486ec07edcdabbee9015d670e972d70930572d5954f209374f864ce6eb6a72931666371a720da03ed38fc6a0f2fdde85345d0f85ae322e0ae06ee6bb30f53b043e97cf3a4086afe003ff4a8d039021938c96290e370f2e8016cd7d9f84be6d0c315a4d339033e506967cb6fc9058757b8a240793d0a347a634563e320ca825d4c316f285c862828767f8716fd11b19df79035f59441cb6cece5cc3a65aa57a921c3cb182f7df49d6cbc0f1d1f32ddf0c1c8840c788e23ee5f38986a79fd66609c458a1099a52212eb1d3deb2aca0be8f830a78e75a948c71109532af39c532fbd1f1bb3330bdda5874d4be7b43fa70dee890d6351bcef74798343d24f5487e4b139ed32cd7a46a674fd4207a2f324695f00349d1a610d25f213d9efcbd981b27f2b2bf47cd992aba3fb7475abd92a183c16148364625c339182cd360b3e7843eec198663fe5af387587d23b6f87e4ee8424ec79d8c51bc6cdf1047ea08b2, 0x1096ff63cf2d2147c48ff7b8985fc9d4245fae68f3066970da7cb65289e3c0e4c787cffdc41a53a07b87c24068069d61c3745dd144a6d143c37d5916e87c10d334dacd514e1d2585982a0f393254160f7242003f4ced44e5bd63d6e609ff47738cbb4b881c96d21aa4fb1ccbb8fd9e02f4d95f1e8559f2da743a72efeef011e14c7d2b6e936821642b8c99f37f44170e8a33754d807be918c5ece874c07bdd72b18d5bceb49181b7d1ce48d8ac257620522a9ed4de222ba1449a4dd690e5e70069a860e975900301d775b6eb283766ccfaffc407867da5cd7a95d60d57fca329c12f0760f12d41507153fb892afaf845755798111503130660f7aaf840b4ca0aecc74fb9aea18a25cf51c39fd57df807d5fff113079bc397548a6938b9e912011a190b82213e0beb6611bb4681a36969199347484ce6286044111f145c6ea25064d47d78fd47a13734da1caa5d0e8f7d3bef8ad9b944ddf14754cde001a22e00b24900d43681f5f1cba4aa1a17c8cb89a53cd28a0e4b1d3f9c7a3eb27d6f6e867c78bb7dd090eda6f13e9c4413eed6dfa45d3f9dc78275b52cfd4dd0659f23ba9d31e858fc11d6b1d8624b84c4e37f609fab85b424697748692171f096acb76111f2b76b2b0deae512cba5757e60713, 0x318091a8cc8a1cb871edf241ac84ec2f681ecb5d6c84de10c829a21eb57150104df8303310ab71db3a6c38740c44173e3ea489c54f07e6f5a9e6c9d66e0642e7178020561948984c12ccd0e3c00f38fe6481708d6cca685c934230892fd015a91fe27980f75f65f2b67454012476ff1bcf366cb43c6e7bc1d7586d9f2f1c099171da6432c3a139cc4bb9d61a18defcaebfe4c5f3f7472f7d967f9573d7abf1473e21bb0cd93a732a173c5cc8e07f154a4dded7031d55868ff760537717ea793a58d6526e47bd90df9f1d83b9054f35b609f481834d78ca9de75827ec63710d7f1bb43150003f4, 0x761a491308deb0e08e4a21d95047ee8a9927547fd07ac85eaeee527f455c17614020232f3dac2cc844b5c370209527d0ef91c0f28349b6aa8eeb45ea03391aa929bd14b52c02bcaa632d7c470239fd548d854c9e216fa1a65d6331edcb0501427aa67637f60cdc1e435d270a968925283889537d224ae698ea8f3f28e943d47bf9181b2b190b024ea1b191a7069064ac84d8cae59746e415d202b4, 0xb388d5adf932a2884d06ec1e5fb9bab0d827775df64471ff49d4c43f680a94c8bfac6bfb3f24e6ca38d1bab863dce3733a97843c8b1dd1983bd85dcf1e064b812ee36530d61b30afd414a70a80c72b6e6a3c3ed09a97e0cc8069d1cea4b34734393131e0dc4f07fb9a3167c4639c0313efb619d78c0ed4da78959c19aa2e6a27cbe0f7e07608da90a92649f05ab20cbd76660fb218a94fcddcc3d896936ca0ff7d5454b025ce4d4879c08a6eb714b2b881ae25e37e98773c215b91febb7aaae20d39f8c758705e353c1d5e4be8047b1a6dcd847754d30a9b33ffdd6ada1a458c250dd34451657866f1ac8912b18c5eff1de5f2cd532b6d28602cd369eb3081cbf516a68446076e54a8f033dbf358b2af4cc4c5d9ad0017bb03132a681f1ed12c828cf6fcca2d1a7cb8488d2659c9981af9d13fb32f09018c804d58df91bf54442f768e8e60431df800134c36a0605d3, 0x24a18ea1ffb4ed0473762cb6c9f49120f5c7c797bbfe469abbb17a692c7b70b7d62dee650a99db19b9c4ec5770a1a15fe3382eb310074f615109ced4f811a422c5ba21b8536de6f2776cc517f825c3478946fd91930146be6e8ad708cf52997fcb0b530a6618a7d315c4ffb857d2932707dcde23b06d0d3e6b9d7d28e0aac4b906cc7701cbc32d329ad1b387816df166907634ba4f0a57c7b239c4ae5145204fa4c212e9bf306faff9f4e5f807830b31644444c38a506890d4d629f35398316949853cb889d6fabecbb2d99fc96b3a715c990619796b10c9e8f4480d0d772666ddd413702b4bd49887db8aa09c1e107e51c2fc1993171ba16ba2167be07c57389f232644ef5852417323fa4c0dd957b0a5f1de666e35cedf8017f60fd743e826da7437b12289fb1ecd6ef116c36bf5fc071e4b54dbfd805ad515b971c0b533ea142a22daed060f4f9213a61638eacbb6bc1cc6968ca9ce67f0a33178f3d8480f94b53004aec08da4c5dfb16e595a61a7545ea3db998cb641acc8c44cee03f6f19fca3bbcd1f07c814e62fc4f8f858f8a0c079142dea3a37205d3, 0x5b28f050b98c546613e55b7e000ad42c97e10017e6b4d9b7d35fb9ea87f1b7d77a7761e42873972b36c4143d4cc09bb143e9c938174ba7637099ce02c4cb5759e5b7e5e39de5dff8834893411b8e28e7bbfdb32edd11e381455e9a4f227dfcb7cfb9c456cc22a2df275990db4932f7620e113ceb9791fa60f8c93710a48d89e0f89a4d55a5082008656c1d46138bd72b95cd820100354, 0x11f93b616573513344e6a4290a7c32026dc656743d47e247cf60f863fe36c695c6f69e77697669e573a89f5459b0a89b3bebbf71aff9632760c26b3d238ea15f2bbd9dfe204f27be04260253614546bb14c384b60d02c28b6642bf6d424c981e194fd8517a55dfbaa6a07df23ad94abf0200000225, 0x46092d9bd861b12dd78ad9597387c7b811446cfe7c3d6e7e1bc283786a9736c61bdc03de5201509d8d3c1007dd02d987f0a8fd104f3fd953584f07991c021d1d9c488b8415b4788b67f8c6cbe60981e0f81fb1e96796f0735e1a47520fb2dc2f55b21520df8d0b9d23b6de7a7336d58528e3f787d1ec09f80de7355cb840dec91bdcac274134f6c5d96acb38734532c784473ddb50c1edd62bea90308468f7fbb3c25cf40297e27d9348f2b81ab2000c90890fea1f7942e4e26ab8918ae879ed1488e186c38b9c85112dfd312aff9ea98211921e6055116c6b01abbb055c80cceb6ab9cf7200c649ac46e9a8b096aa24fdba20019648228217dd9c09b5518dce512f6a6ebdfc906226b859701283022b6926544478ae1e498b053678a41947e40fca35cbf1dc407aa9d80c71ef752e62b8212454c03bcde61733a703689d466260ceeedaf74d8f3a1605fd71fd74aac17df9710f1afeefe7b35f1ca8602d05899ee34e61fd1993eef0a36e49e218c37d453dfa7abf7b04f74083d3245ee472f34d550f5bd81d9c6c2b43c0afb47b5e33ef6a46134782d2cd66f6bd1128c487ebd1f6ae80dad584c4a18371cb6d891ec36e6e096f69b416031babaf691364380bde5c98857ad69f90667b23b4924eced9660987f4e1205355cddc7ec22675176fb1b2d4454b1dae4808f711bdf91a1cb4022f82ed1acea65c8adcc10a134edc1f8efc5a56e65ef6b7c2834662343c2a59ea2f1e2218150579b921c04bda1f5c8e8d757123d5289f2766fb822fc68090816fb50826bee5bd70a4c862ffc748a4f66cd868045d98e343355860c4948b8432fc1f18075709911b2dddfa0f1aee790bcd5907021f74c2b15546d58bdf4cb89c5001bac5353677b33ce80859a91e74e778a378dcdad9d0e2241766826898374b5d8d623f80bd811c7cbd7660b55c5f5abb14b0fb176ab201c312eb1722912cbe2a804bb17734feb81a442a6e47d65ff5b6704382ce08b604f405842a68bfefc950d5c34080acc70af2f8dd43bb141e578722b22e7ec5d020bb2, 0x39611fc4385bed96e1496a227c5888f16552f8b52e9a714f471b28ce6cea8c4c235724cfafa46c3ddae2da9528c46e9fd5ba5ab051218f61277e44c006e076d355349a06ab8436bfb87b11beb45bb0d6ecb7bc2e69a589487d582c46b93ad60a8a77626fcdd7828bc8599af81563fb6c50d5bdf94baf7e65452b6494e763f35265cc944c4f0d7750549bde408be5ce3e4bf1e68cc58fad14d71f5d8df9c5b2aacf5587bce5511e9315f0482, 0xbef24fe399e29f1decc1f0f75e48490b55a86e5de97de1a4eacfdd98f3debe7bdba7d080913eb1c57120a7b777348c7649cf155457790eb0fe7cb9cb44e8cf3dd97030c15c0558fcd4cd0f72b87023a2a5fe0086b0684e169db0cab20a65f1f3a97ed3680c1c771ad4df577acb43e872c4634dea2b1fbe0f32132d6d61d74340f6c82ea1e5470f1576eeb935018b09d9ef81b3538920125ff6304dee587c71d0b0ad51b3be50c9fd50a5f56261a9a74ab5536cfb2c64b59cac7044471fc95c39e2ca2e01757f2ace05a4550626966d6117b8beecc55eb09dbbec9959df10de09f8b478c4c9f509ee857326812c566be7871243579f554e47729f07e3e50eeec9e3518a12d0fc38d73717b0bac821ca43402e43798a530f6bc8cae9e108a4d19fb1d9cf34dc1ee9263a4a87ec573878cff5d8819a2e7e5ab61229e3e0bdd61a881bfc63a27e8d3f610a25d91ad01b9bf4f08864864cfa55b6d684743ed8b710f03d39c5ef18e3059ab4425a4a62b01c6a5f738dd6c68beb9240584bd4d221f9bf9f0c66d6b7fde5a1ed75cb52cab2ca90f0d5dbc642078265ed8d3f0fa4ca017e58fcd1b8f4b1383a9c09d863e96687997fa30950d866851c2ae0243383980fb37bce21631a4bbc00b271bc0f22da8b8c60e768aae40dbb45f63d592a394a784336357c2e383bea833c0610f4cfd4c9b38c14c642327c94343f949a2022d06be62d9343da650e331d8d4a41630d11ef588737c5f25a262a60466af2fcbe9560b74e14470e687949dd476362bdad8fddad4e3c8b8503cf8a72f2be08d53a13b972f7f157cd683ed31ec9ba0f56baa0bf56bc8c2ff64e86a47e0d62d7c39c40795d675e1e3e23d19462ec72ee4a086b73fd459ffa111632e142c82c881f647a5aedb2ffcea61aa350d1696438fc3dab988e9e94bd27d186f88cd374e4edcf7ac8e794f01d3b7606be1d3170ae706d52af5deea4bdea38b6f4643b8d26400a3cd5faab7a5c40711d0f8214b0a177111d69b4330bee5ba2e430a89e78ffbe2b6d46cc1127ea67fa40b7a50062c66dea658a5c853df222a59cb914fff7e4194351ab2ccd105b85b4dbd9907971d476cca91ffd4273a74e7719ab51ec9305f7fa594f959eeddca93c9909d27f0bcf946798449d7711e3d849a9eb0c4f6f6b848376ba25d17562656ba08f68bb7f862242c0e1fd565fccad43d108a00301e2c77cabd776eede66e2bef461a4725f0977d2695dec162188e1d258c38291ef6f9292d2f1cd014cfb90571a32b1543fbfd435fb760d7c63b85654fde3468b7a1e573d5871cde0b2e313dbbac17f3442be4644eb24223fc5555bc2d13f8ff83f2e0a94e184d3678cff9672dd5ff5d581bd64fc04065f6e2708952d2594aad4a3881298625129695b4a0c20b91348db6e27f5e32aa40c83d44dab8cde2090312cd8375bc7bc8e0385b9c3cc12514e69114f8c4653d181585079a92139e3ba66eccad157118512ad35d7c64e3c17579c7d5fb5a0d97eb1e86148ea05ff6452f3372e048e6922b8468f6f9ee4666ffbd1d921f6937e443e1ad5fb37742c8d865a0c4ab52357b3645c5cbfbd41483d0fb78ecbfcef60fb39d03019dde1172fd700367c6adca56adde886e06e6366a9778aa47e13ced54ea32277dc7b6a87cf1fa708ae6a635a6536ef93912c40586c67cd79eed91a78f8444f70da3a1e957718d9b946e0e76ec4ca60ef63ed9a8cb6b2ac9a3f39528d36f73576caf497e4ca258e4aca65f4e73cd2a3baf335b4df44313b4fc9b33c0756ab3eef55cc40d55594b46ba2f84af368bc48366266399521fe7a9dcaf3078df5ed8f2dd99f4051e5ca5f94b8a5382ca246dac4d452e9409d35528e274c55f6d52a2f7a4cc67db5fc42308e470795080edba5cdcff897796f62530f4af1d9d73379d4f27283b7215f2a3b1fd72e247e4bc668a35a46816e637cf0d08dd33b51771e86be335255f7d2628c36fcd5273af2f7f3d4ee532280d993756ea1fac2cde6d0ac19a926dfd0d52429da96278617bf69a646795399b3195b79b1f0444ed44268c68c03c3250573721889bccf34f43e6ea40e4d2219df9d7b017bf0871749b86240f7ddd8b022e72fac7a6b7c5bdb98768af1d9d55004cba3b7d9ec2131dc5fad31a059769cab28ddeb0af758cf5a6d3f87f6e9798cafeac1926c47174b10c471c81d90e865d477f55467a65a0150af5c4ff2178e9ce9b5c87525eda1c41aed6ef5a07ea217d59b02c60290f94b98ba4ddae63cbe4bbfefeca33b13950e8f1e5a27f458cf927a47b8fa5d3a44a0c089d1bbbe28663e648ce80116145b5b3a332855ecdceb1bb3cb357c5839c064ce90c36691ddbb274496698f9a0ecf766830d48028c6a1e6bdba749551d91be1d2d3ce648328989903b5c3d5e09c728fd54c3b96bfb94a9923447caf452fe7e41460572f8243e16ad5bc895d71afe0a4238b18c892af685db953fd6311e7601879a723d7b0592b320acb25a75abe57a2f91bbe19f1d23b81f956627fcd117acf2f536e41c378384d9c5b9b99422d881c7e6251a882cf7398b948f4f120fac21407ed1ae5d9d106bf98427b933be53cc8b2444a456c8f6e9f4a65a1e87739505f6a970bd5a2ebcdcd757d2b8e6bf0215474aa421716fa0b2f9ce58df68a119df62c7cb02926c83fd41eb11336d008a6e533e61d5d40a137fbbd5bc2c52db1f96e890c7a620c1ffb079c88f14610af09a7fc3285bd80d367e553ba71d6b3b473d0e0fc125fc3d5dc2e0bfa3fda9cc690801ed18529310c5567dfd1765ec11629bf68386f1a988a99d200dfb2b87817a8b88de4b8443d91f56a3365722ab6bf27e45fc341fad5c5bf1595c324102dc3762017f975ed9a98c7caaf3f6efd84f82f94d898ad2e516462b17c81f4a820503aa66f7fcf91a7869d293c46d8662b0efeb18e5d55e011c7b014c95e24e639da5e0ce5b9e716e77e6855d67c0067924220d662862a42b183d8fd54012cbc929ff49c02c03ad5a368a0f97692965f1e41, 0x15bb0030febee2e3f2c48cfb1f576a7207fe7480dd170721347a431d654a38714b6055b83592aafc78346f92880a80300c7, 0x1967383d4b27362c35650626b50938f077c070c4052b9f13a4d827d57f976bb69cf6bd58fce5f2ec7213b25d2b9a8688ee9b2da8a86a212250b5a83a0ce3a7a1f3639dc8225a98ed15327480df167afec83f4a126035b91a207ee95cf7a1fe07a5f1df00657b7c7e508020cf2809e5f034db47d889c1c6f1c14052d83fdd1159f5a89c3b99932712b18555ad41468fc98ab6b1d24240431b4efea7b7a46c94052a6ee38424fb435f259a602d1dce77af4f0681ec69f7ea852951fb0e33c3cb9156c9b912e9a80e45722ac08ab6d12fde927142921769fa0784e544347e3ac27a7ce16e20b20e28f56d2630977fc93defa0e76db67ad7267bc281288de0de0abbf1d322c1e9db03560e0c3bc84008fd733ee54d98434d943e56ec01ce4070b75c562032d951dc127d07954adc525a82d67eb7755d719d47d675cde72455a1adae427532143c379e5c2ef532bc1dc9c6993822df9aa790cc4642634974a7e55c24cadd504bdfcbd459a558e50ca584ad02bfaa25fb5be68f863342c4578149c804db77c2186df997ee713392807d0482d762175b5fcccef94056dc4ea8fe18270eb47d003c5383a15a47f2f0786517f9221a1d4c95c28dc1b3aeae4f5b40261e827c608eed93205e115e8d14d7f202ed08f061f60e444b30f3c24b41c8e7ff8a6f7eab1f2b09e34698ac2ec09104ce6e6d57fb9d1a449f0886c5275d7e39e84988832172ab13a4fb3d6992378bf64441eff07d6259cb8bdf4fcccc2a3609af0e11656a13f69fc1c19cb8a37d5613a1494d72fe7bc2bf956a0a92193fda6761a442a5e3a2d00e0382cfe2fab860699764c4b048c2d276e5250c1aec4abcac6b683a30ad9429f2229bcdfa20f014167685875b1c34dd9a6c3802821d7ba2180113ae11b1ca452bf2b4ac2723d69ce2889e549c8d7997a881bf6c4dff82de521b2c2f38a7801da416060a1b64e4c10728090a9c6d25f211cd823ca095378b6e44bb1d625248185b39581894e9cb2440de2bffaa13bcffabacb7d648e77061c12dfb9fdcb4f5b51e83631bf4c66993d99638443e639670a350a56df38f92ea22cbe5683b70ed2d1e787fa61e09ab7e20637f960b4212940af97436d383856d8c944a69c70ff2bc3aea7c84f4bc855d9a19105f5202b1877525bef8e898dc7b54324e27f3017eece9919ccec886b181fb5586e6de0bc4fd23367bac78d9b00f43b2f0a964515150902f5e0ea4e141ca1dc79c934eee6bfe881eba9e32bb599f479701d2d740254407a3dddeabfa07a14ea32246df5a7aae5f6ff6078f82a1a7d9955417b7c72928b25684ffaa56cc6b8d897622072edb7a96590158f93943cee73e83da4af887a39aaec670108138a6e0e5372233592f7feacf2d911bff6bf9d3cd6594940bde92c71c858938e4775f74b31e3cab27595ae03b27540ccd1b7c5d5ab66f8444006465231301b39c59810994a1cbcdfb2a20cdec36e37ae68e37776905beaafb9f510855544e11650bf0e92f1deb06e18a5431fedcaa615555eaa1dc2e4d641b5fbd0bb00e94d4722b2da250ea98e50f4e15f1c0f40b101bd442e7b4143e8f521eb6de96c2ff9b71cf22606263e56fdb9798ae4b5761131d96614b336f2bd5225fde66e74a74c25bf85b500125d9cf5235bf8e7263a9e71809c0f904451ca14a58c22133b4ecfa7627448fc0cd6f4882ab9afca1385b2db5c3634d4a673b865f18153faef91e8d6bbefbfda257febe7a8db370ee82bf60544a7b12bd8e0e600fdb430f8c421c9a189d41e7a226c944f83e4abc9bbcf4c21e50706b0b1cc314a62287f6a60dc8ceee69aff11a4025a7d515b964b2d42c56131e6c491aa1c40bbc1b0efeaf8680b1329d21581ffa9ffc8297657978ee8949077d45763b58dd5756d5a32efd785f41fc637d2e6e292b57cb17c27cbd1ac8b9a66f1be8f1df7a1e5f1251, 0x2cbd3d456367e47911db12ad44a07ab6cdfd11a7175e4652026b2ef1007b89238bfa003b6c93a6e156b863ccf8a38e10f7389aa012a3efa674f81cda2b09c9ed0879496fabc6352986f3c852a1616cacf10e1b18942bcf21092d5836776e4d61ad4f060d76d7c69564a7ae13f991574b8529cf45b017d350aab17e332ec30b556884ee9e7ea8a5655c1a157742492cf9d1c3354afa953ecaa7983c65f63cbc28e479dc442621ca9ffaf826a0a8ee6689634d6af92fb66ae1e62fc820fc84ed79125d92db359e321abea90f077db91424d265f227692ffecd4d488c9fa7440806fe99ecf912e2383c7d8c61b2fa6788af0c1d8772b4b97daa3e852cf12675d4c3e4e524f2c5a7ab45ed84da6110f780018175f5b9d3f8c4c998766dd732b01feb668b8b741c74a3d76166ccca8d12a3880ba7ba596c02b86e3beed20663, 0x1e4327d1165baf3897bb5f66d5e5d17c5fcb59c077f7d4bf4193d2564b6c11f7ad289126d56a97d5d9c2e4684bdb9c934a8c62e4be6bd6ae4426a8dd9013237a233aedda351978e4058fca277fc7371cb1f64a2ab5682b56850ef4833c86d4f69d2597270a7a629cf7a6c2f925af5e416a33d257a9fcc28c490fc00274, 0x1b30f0059a1f54e227c579e5ab6f790a6f689fb2d24ff585f76fb68791059d7c349289c46120be4e2a97f31a685221daa72ae0de23468a0a1d67925948c48b69d5601d4e998b9d7b290bdee48a28870aec8dcb23a216c779d2656291bfb6d17012bf7c6593b390d56d7113b328bf0dc22ba46b99852a857eb0306a553f6b639e738208310665967257aec775a3c819b5c73f6210dba9be0fb4faacbd38b078329b69b771155e630a3443a0259170753d203a4, 0x1bb0ba3f0a1ff14b42564c6bd77b79c0187df634ea8228c23b0f99483cffd09ff686e24f6341d922f08313ee75bd856f52fbc96b8515fbaa8245c539f12a4caa1d7ffd850e864925253f4be104e7211d0f55abb507d0001f5, 0x2565d5f7474da38cfb8101d7689e3b0b7113ecdea89a8442c5c3329b70ee735049c949cceedc5880623966651c91c3a1d34aba3d557956bd21bea6617e68f092a2b26a8861b8233f8214fd94c592c4eea12006c39f373a2354e59f34c5237e8ce713d400d49ad6846fffef3c67929d68e706ae64af7d6337b050f03401ce42e9b169957b61138a8c960941dbe818e7e6b5a6139f3bb3caf6762585cb9d0dc3fcde37264c4adbb29bf3f9367d61afc2a0003e4, 0x70d628073f554ce71b9a48813911f7694fee74395ac79c4d51be32d3991e5b578318b850fc0000c6, 0xa522540c6d073010ce3aedf7185e1be4327a4a9a382e8a4cc05ae4d8a940095ecbb40e442b6fea307e0000e5, 0x23a1ca73c5239769eb4e5b99ee321ed8354ad1680d5ab22099331660755d86f8fe2527cc92a008163810ff421498140e3c7f61bb25b6be9bd42cbddd490ba89101b44050d179603cc2962890aed3300c8b3024b02d0c27b0e69803d49b372000215, 0xbd82ddfe0662855ed93f06f03f9e953c95d65cdf261da84449ead7bc5c78b48a592cefafa596b3a63c706e2596fadc9e4be76707897882a100d0329b3aa6b3709f5d553f472f63af05719ef76e17c4d73fdd3b3569aecd320c8de352d9c56bd9722e5f7be58598f6347677acd101db68d1cb3567f80002c4, 0x4532fe8a2bc43d38e179f161ac5cd73c4cffd44e04375c28abb5761bf9967bb959ae1098f695ef590f120d21deff52669cc03240e236dbcba2211ebac3e2d06b9077c5b21d68fce69e5922720b8b883c2ef662f778f2f58c5974600370074e1203c17aec75468ccf85bb93434aa5a6cbecbab3bc862936fb0da77375b45930d85b0c7a2b3f43de497f3a854c6d12e79dea831f2874d00e987058f420344, 0x39c5da3e9e1d424688b6024553e74d9aa3a58db22020de6cb4a398addfdd78819126c753068c62b152d4c0fc0000f6, 0x8bf9e021ccd04fd24567be415dc79735f4f5b09de1ae4d79892cbbeee2cf14fc86f4772e0d47f2195b83b6b4f9042cde55a04912ba27310467399da270af68c0789b32b1904bf8995b125064590e98ab7fb22e0ce58b19e215395638cd4a43240670b28aeaf8cc9a652989b14d54f863caf6fa15ed725183ddad2ebe237a37e3c9a234e10527b4b49ac88b72413a91321cb81e62fa037ab5358d642f510d1b3e0a9c38aad4eba5654e4897b7b9f15ead42d420364, 0x5c1f91fa34dc7fcefd588fcfeee06a690443553ff5bf26db64a9c77e85a2b3b1dfb9b5e371baccffda1b515b461f4c8860af17e582db2ea186027f40c880a40a48acddbe1fde1b9c5f5cb5d0ca2087bb7a2ce46b42bced6ba81d1879e41ec8d829f4eabf24a83f9129da2c1764da7f5488f3da44d102d9935ef6ca84ef45df1679164e93c98ec9c3d843211801c8043063cf56e7146976bb1723bebf9bb1bf807f11a4d9ab6d7ed40f894af897c8ea4a4820414, 0x19dc381e56ee5c26110e3f0a5e78e7fe25c117d4991b8a136bb5592f30fe77297d29332463974cb10d3a6dda58e9509014e34c3caa6639ba8ba853b11e57ca1bdb60f01dab00272127aa45fefd0523f0bb6c7a7657e38d55022410e42d89d7b0835de3be144d513d84aa1951cc859659537a793a9b2a20c07ef897e48046d7e6cee9a99fa27f0be4c1440938745accbab4600364, 0x2343bb378414f99c769ff8465950628efe99e290ea7fab55ed1abbe61c6ed249679394920a4b1d4c07a00d16691a4ba65f906397cfb8e02dc1e398b397516c6aa2e206e68a16c97eb46388684f72d72b3a0fb14ccc00214, 0x1abc161aea310525b42f29244a00bb7c831aa1b00da19c5e9c7e05ac975f797fd8c5838e2ddc18af7598b38bf295a0b816f7ac54cc3c2b8bb833d5d89841381179f751813c559ed53006841893d1af0b1d5eb7608af531be43585dd22aeba21ebb39703773dd96b7faebe1eda2be22b6cc29e5d5e5ddbdd853515d2bf2460b3e2c2890bf6e1fbbaf9cc184d55f23d6f5bd80300368bb49adbbacb10976f2d2aa7eb35f2cebd911ca4d52c968a7ab13e819aa213f338d28d7f281240141e1c83e55d493d980e96d90197d1bec0551001d5c2495d40757d32f73c3c4c3e840a41aae4301ea2753610e99abcaaebb9b5aadbddec35134a4205f3, 0x27a5041f8af9c26123cbc48a49c18c75904fc76d569e0c952b08b0210f188aab2900e790d4300299179d27fa52a7d6a5db697b1841951adc5c4a28f48072908acb8f2b5cd1a6b5cdd5277d524741b22d8311ebf311106801711b6e6aa5b03491a7e3ea15e6ee233ef729fca74bbb5133eabf1a7c487d5f1846305554a2715f0fd83e1617f37c19181ba776f4bec64452767900bd5e8ccb46210c70150001c6, 0x8a976e4dd2c82e16e2f9364c0f2a68e502ff561541cb4258ec4ec7d705203de2c9a608ab363c510969de6e8d8b58f4526ee7252c63cf79915e5681a41195733000155, 0x2cd39af02af7f3e892a1fb404be206f4d03b12ecc1456ccb2e67ea29306f5af1882d8c5cdc6074f9045dfc0d13bc2afae7b64e2d1979fb014a2dc49c7ec53a3c5c7d3f2827497fae5c641dbf697606e8b318e01a54aca19bf3483211c43f36cfb21a8c672d21fd28b1e4df6ec5216a7bd69654b596309c25e5e0f3c5b78b0195902a8eca5ce8a558fc10b057c5521dfbbd9d6dfdf5aa7d3b5be9a32876bf3e1bd9656418c6d82e7d1899b1434adc2a295d7c163d69f9019d51ed1d5154f1fb7ac19d51fa9fa88088d4c97cb0a6a2ef33d2c840b6203f4, 0x2552ba9309eeaefa81c1d357e5811d91984f69c517798f33301edc229c737242bf03d8940056496eee54e3c35f5af91442dd343429298cb58b311714838c87295bed473e63ae1087670a6ca47c48cf534b9bf5726ec4be3fc6d686b6895bb433db110c0d23b21a832abde57834a898fc6e2e752b8021b97143e19838eaf02b86ae705e63fc796dfe1f9067facc7002b6e5f6def59af80b9c3c20d5ff3cafa409e9c4f1e5166715b28c1006b3a67f3aa9d1b31eb0aa78c9081f3785ad58317a1d465eb54e27ac21c83ae85c59144802b06c7d1c08838ffa56a6eea0e93c32a0257b4d0404aef5a6c6b5f83ac461ef53efd97aa8cb64e89d7ac9ae7fa3aa0fd38e7e3d80369600ce13df6a492ce8116a08db29a860e02735362947966f8f3ebcca9cc5447f9761f72c24ce2237080ee991446769cc71f070f7ae10df7d9d7f2ef524490b8f5df3085150d85ba6b0638cd5ad24352a8c8e81376ac6a940e8a3b86c23a971b4ecde3792d364cda26686a2cc0fb4eb6682c6a60da90589bdc48c1d2329bfeec9c29b184cd95b7f2a6222b7076691337a3c83102d3b9d594ab775491fb9003a7f1a8a318e12b006470360a0fe24b3dbea75868901535150cd4692f725aa509223765163a35922301355ec83ef0516f13688efe1cfb72220cabb0647901d9d6400bfdb112de9e1d01c7eff6bb933fa82a355b0cd9380745a1b1f8c160f483c26a350790b852be7946631652162f3868e5e0ed41dd7793efa1da04eef00b96261e7ea15825faa8303a86dfea4d0866018c48ba1c175497e22277916b21d46770989b8a9f01f3ada3452f8be3ffbfa2aa0f26c7c04d7bdd13275d85480f9a8df7c8874dec8676c6614caa8c6f5bdc2b8b2f93200e31627937804ca18c4343d51e4bb7b79d215e45ebe1b0f0ec3fd9979140de8a88d61325daab63b8b98c104f6760f04e297e6dda2dd860444, 0x13bb42731a9469cbf4a9402e839e3703ac0a4c19086f211aed023f27c128fc46080a719660eed507555c2b481b98990ff5de8a86c88d2a6b5ad4fc3fb12328bdfb1457c8252670a2b7cce40d046c28e8cac8fabce82a763d5bf3b09d6ac3c65b10d49c7c90b341ece63c5259de7dd6e6a55c8d685ad4942d309b83e60889346ac40dd86027c969a9cd67cacf4e32a2dfffe525d7221861adfbb6b0ab1d3d67f0655eecc8a52b94dd096e820861d7f8748970d034a0ab85ff21af419e7b7a5a14483921b68bb8292a5bb2741485d1ce28c9b75993072934f68ea6de8f3dcf47bcb48b940a2b268bd3edf87a694dd4907bc90544d740c14959cb70f77f1354adcb849c8653f3dfde98677f39cb14f6ecdfc1ab26e39a02d66577c425a309c3fc8c5691e449f039670a0559d45b3aad7d300b0a437dd979b20872fc0604fb78b955ba477bcfc520400dbb95cac864408b41259116cac6454545cfd73796ece2ed17dacae3e773aa1997c5b1ea67fee6519a2b3d7ff35321648295e298000bdbd8ec6128bac5a4ab552ff68143a7ccd554f45cff7eb0ce3977eed76169bf4b0b19f09d012ffec7bdda9082a7ad7f89525118d411350b90f807559ba215a5f187745801b64dfcf16a04b39c913ab44a3ce178ad4aae5269fa19596eccb2963a5ebeff3249c00a942066669751b81597989ed067b886adfa8dd0c1d4373d8fdde1c8485f1745d0f423cdfe783b812238f68fc9e31f82b1370752f79403c9c83e3cc765adf4cc2bde06b5f7ca67755633424d436797856323772f068a208a1be012be4f77396c48d3740283a53662ea51de05788f1241ae449cf6d83265435ebe60a65e52144b479a2110df72e4db99300acfb83ffb972ebdfef8cd456080901820435f17b9e9d634fc15ef25966e2340139c39e57162d659060a2aafa331ff358a4ce72256cb3f04af5112d6aedff3cffb188b3eac70c19f0f44d1d95371d539efd43b51d601b0dc7824470a9efd5aca02ef2b40cf08940e25a8bff7e69e7258472dd856433b0fad6035b32651ea60a5d8665775c20656bfd2e769cc13548cf3e7f1b90ef452953c78fbd242bbdc77982a558eab9ff8d66ac1858e29526bdb244fc1dcf9962cec42c911320eda2e07e663c4f8c80f53126136841f84c40601bf2b2c1589521e1444afe59eda7ee24b0e1ca63b69977b295b43edf09b916aa0b71e3b16ee5bb679528e6f23e931e4424e8ecbf0f0ae8a3af5644131932c4c2191efe352dde337bc284a5af3564b5219fa4ddac74276f23b6436f576413406003f6cee7105dbb46f419feab52e6733d2d1e32fcfb1b18d5b01633dadfecf40baba2833a616402eb71c46641909279409e8b231d4d06d6b5df573c3221936d69c5f21b700605aea500a952fcade36c4049972a38fb5e4a32164e480afaaaa92f8388dde76648bbfe93bf6752187cada21495979822890b521dff8aaf7b0b492d00801b05a847c20b22afbf695e5dfe1f8322570995e2252d94ec1daf035d3596c1914cb511b2fb6e8051402e3f2e9b77df378115d85ee4d158f2b23c820f85235c6993d42a75611fb8655db18cfdbb7c028ce2d148dbd4b30b859f557839dbe9c2e9cedd49c664a771012ed82ba036340745d99eb02ad4ce5272179a3f476bbeb256d5ba8a31df943a0b642fa21412c77daeda787e7464cca1bc5a57f57507a4dee208c3, 0x4fbea91d7d805700424def58057b051a2c738ebc5dadaf0d78d278c4010f976b3b5378352d92cfa689f9c949459f989a04327adbdb1c3c33579c21530e010c9e851b9f87542658545ebc6a19abcbea9b4d3386adfcc2e2f37b8bc394c4a0258bd8b0bf14d610f297e331157904bb63091b76e614a0dbbfc28cb5ba1ae62ef5ea86cc157d39fe48c8bcbef4d37d81c4262aa75667b5ea6943122806773882019a2f02cc7871fd044de03ef97a25b75678be84bb88f934f104ec9900a2a184ee19400e5baa7e10148e957aea8c82ee7bb52f8135d7b91b1795b9fc7d584938b115ecd5bc66e18cfd98bcbefac2366e9b972ab5e59f47b1195a1e007f7c207ffa5de3973e6c58b5b92a7382d0ace9587a3aebbdf9e2d9b7f4f6001017a837d4c3313cf91ea444cac61717cdb2c8022db8769522d92653a41509283cef408fb9a8e222a58b43d9706742cf7229d4af3d67955c4bd7ee8b6261fe6df801063e2c2665608fcc6247b6c28fe4d4e06ba7b4bd1567c5b1b5e0db70f079bdb20524, 0x25bd9439e25df653b9d74a960c671dc45989d63818754d0fe4fbbe7b8dd91634b2c788bdb576e68697add0799467356eb51de8bf5a98c25ef29a106eb527d48d2b8d89217fd2ebcf483b68f9e622d10b08fa1fc3587d99edffb607e190ccc77277dcfa2f5b84388b8c4ec12cb284858e602842f5051de5a6e656a63965f254ad0ee2b1265ba49f01b8cc05712fbaab75a1d028deb6d070450d679a3df1300d53aa06c4a61ca43305a080377d1af71e303841ba003d4, 0x21df3a4abb9b7e43d87387d122e735d842cf42a3c4c94486e558654fb15029bbcc0300b7, 0x3ab1639ddc8cfd0446b9140b57c7581f6fbc7ac4c4b8a8abd0f9ff29fab082f59f852af9c53e832290b053567b120b819138822e361c5c13f36b41b968234f39129023c980b1f63fb8d4719f5da2aca30ceca70a8d14dc401c5, 0x15d074668c94a4e4a2cc818645e946fbe2ca9a7de2d80656da9e0894507b0a0af8c0300a7, 0x76dae0ceafe2d9556f1e94bd6069f6e384c4610fb26dc639977d89b3ecbf53b2ce3034e40f4180900a8, 0x18286b4e295c284e0bca237cdff024375f06266511ea5dc89704c18f197c91bb211d1ed1eefb1331b06410300d6, 0x71b4e3df0395c1c7dd531aaf1f4ad1cf8d821b336fca3e6f4421df311d5eda50851ce324b7eb082814bddb35ce2b23f99eca546898cddbe0e2a1320048892c00154, 0x155b1b9d3c5012986de27b110390466a5ebf15bf4adbb337323839e46512a26c0c80fe1038394d1caf0a1b817777e22269a1c820dc57363e1b7c237b1ed8c313e26a52066b26c2fe8001a5, 0x92dc9c5202d23363a7266f63be91e9987941cf7ef94731ccfebda436fa9db293ee1a289d800e00b7, 0x2fdb1ea9ed3724514996c03533ed75089c0e8700d69c037ef2306a99ccce26f2b4599901ffbe0da40a4a812488700c7, 0x24aaf000e33fc662dc90268aba68b1851fc75a07baa614f4723ca9f4d740ee8aa2fa2baf9ff302cab9c3a1069ae20a3b95f12e327a8bb37614f0657ebe4ca379e4aba01f1bcef8ea066db3f28ef24142f103e18c90a56f8db52d3f7bdbe675494220b72424a8f71d8289b4aff771070a53f443395d20579b55551ed9df787c461121d6bfab2ddcdc473ba5a814a2191b2dc22cf296134d3863777badb0893aae66e1f12a23b17a17ae15fc837c5c5fa1eda9bb481676552c5b805b7a8b0c8b9b481f3463cd3852515678bac037c41f61e05b4c06c4fbe0e562f78358dbbf839d55f9f7098ed67799f3a9d48a6e234952946cf66d03146eb7323876166d2963332a2e629a56e74f41cf2fc8bb1942cd8c988710c755c3000f8b64cb0bf1f28e43daee4a5043c2bd56e75c390e405f0e6407e3abccfb9098f2d41f3f44af565b7de93c5461955dca686eaa4a06106fa0a1ea972e1d68a00940e0099e30c4a389b88b1645feddab1895993358ffeafd23ad109d9bf804a9106ba5e01100da2a44273be43b0b0b66d68c96476966607a7ad9847e21851c99509f389fa58a873f54fbd73946d272a7e8432398bce346339be75c503b08800b4b7c04f439dac370d9751b30f3338ae5b5f83f2565fd5738770edca9baa991b1be6d2d36335c95b7dc4b49e9b2310d04997d3419efdf024a4ce54a47653913656cebdebb0d6659a4e71cc3c43af921cac7efbab08ae670cc7973da1ac655911d494cec978de3b10e320dc7046644e5bd80e5cfc0449ab196cc07e1944bf797c3ac5df1db748606c30626805a3e35ca3820a3895f37279fa9603cda167f1995688d12f03b42bf7bd9a47a9796225d2e2edfad42596396ca14d6ca9cb71e783a20c2c4588d8227214c6cbd17d85362c2a38e8f961880913724a557a278b90ef93929d46575ea45b718a03701ac8fce80b7bb8fa04cbc1987a58f30083f9126bf0e07ebd25281f26d34b6a1243580e6c29151720e50983a5453d4b620c5c5426ffdb89b6d2c05a96ee54368d71c2214e73337d94f93e5fa05fc67483b7a440ba24460e3e2edbfae67af6586144abc2757e25e3401ef9c29ea5629e2bd8668b3c0fb9d2d279186bfbebc87d70a11e810888cdb9ea67a34f17cc26a86e6aa05e4ca88c259701ce87b36c535e461fc9c95338d7ebcffe6649b0c8eba295b8d03ea38e1b0473d2954c74334290f218f35f10e1b09af431d12d47cff0878b7870e9ed46064fb62670479202f6ad97a4072c8419c75ea76fd7117c8b174d9a54f2ca5988a9339bc15c08e2c8366efc8284dda301ca1c7a54e40b9ef445425d030a5d78f0c77e4200db5b230c16a3ab880929892d26e450650122ee449d8807fb65771fd5049c8ae28a957b3308efeb6f3c2f24d03fe04bcc5ee1c5830a05b1d6ca4860209ee684bc89167b180e21f1efe19ccdfb8ea85088eb1dc2f46f8d34bf2908b8b181522b953d6b70d219514fc23a270f7003ccf98ecc81e97c0b6d9fe9ca32c75b5b7d80b7bbbba3a0d3fb0601dacc76eb235fa04d2b4743ea3ec12281a0ebdd7d6f640877f3170c6d463a3ead90537480db1a2a0eec059784706cc3c4f5d0b6c11cfcbf480619c77caa7ca14efc5c4ebbad29e9839487ea64cd5ea06d3, 0x504485293a92121e99c4b588211ab749b20d2152476825c31fa7041c0af78e84feadfd1c8dc5b84b83802b5e9d798183d82306dee73f376fbc3488ecde6a6a963cf00ead54be3fe8ef8b4f3a24bd3374760339924ca12431d5b871f87aa117c6c7092b5049b5d9a9d73ed3fec4bea0cb4983141bd267e0de596e54256454c4a0c95ba714019dacad7faa3b7ca5e57e8b7efe203d145874b374614a1a88684d8fdb0f46eb1cb06c3b4c2a331543ac968b2484dc56c4d86f72b328990839266e518224633e800fadcffe30a08c32601e5, 0x48c4418f8aae212d0d7298f53c28cf4698b8326960677709b92ce7e0fd66f457a21177dec649e361f049026dfbc208ad621406d33485f050999d3a42573b0fcdd7a23b55f073a56a106a15ea35b79e3ddf40fc92a35a08ce10956f1589819ff63e187827324589da2ff74a07f577a637fed8227b17bc04cef905808994e1fad322088728aac8166b61e297fb4ee4d4208ad7f3517809c0e9b68b742ea44f0ff7f8179bede3f6986799fd4ba9bc6d4f433aa7a5d8ba985da5769050038928cbb43d4183ae989f76d6d20a376c7124b928e83ff912cf51f360503c5941b2357ebbbafd4b63fa9fe7b8c88acb688ba597903343a8fed8df9bdba1fcddc0ec40eacf62b0203626b1cc235258389615126fbabe21847fe5b69464d243ae316726074ecf60dbad3db02368dfaad8cf354766d17c4a4c7f1a7aaed00d394c10aa48fd0b23d63753955f95539b9b2771b67f23bcefaa8a1bb481f23d5a095739a79753e8829c54100eef5464bdbedbb1af8bbeec9d9856b976705014f2093f4c849d8aa880e9cb3a7e509eb276960c2bdbaf4122505ba662a00fd515bc43cdf58ed00111ae98b03e2310ed9f927e50155a85d63f8ed4dde5838d267480327e1aff6dc4279fcb6ce59303d6de6b5aa9f4604e3c814cb049492f00e566585827f15d67b7515b39a92f16cd4b5639e80304a2fa4b4942e0812399e03b4368eccc889e18ed85a4ad40d2179e1cb38ab9adb63ce50c44deea0613, 0x313fced5bdd6029be362ca02f91373e9c0a493eeaf69c1f00ed2090a2a0e5452cb1b8842f7a7392ea761f970f9a3c0669a74d3a32b76f6c7a55cf251fa79556f1010b7fca4c2ff7ae9cdd181360c34e21d8f9ef06b8c6d33352d89c8536fd3d43187d6c3a25f4368f4646d8c78dc00e99354e43158803d9e8af46384b79fe666e54057e254f895f762773fc6e5a1d2ee13b0b7d2035b630f29fe41c3a15798e27f6f72db2c924b482fddee3f825bc28d1deee0af945479174a323bf8e62c255746b4a2d5736700cac424c6579dadebc08798e5e27e24b2a79ae6b083f9cd5f1e5cf64157b3e035958bca7c2c445427e966b8ffe932198736c69528c2561751da7a48e18d43ff605989c1eebbb677ac81dc27b37ed2783e323397b093dad5c35d3b1609f809600b7b19308a876a4c001cda9da6e365e5ad65a055a63c3b6d70f51ea070daca0e861d7c3e16b39b7a59f37f3353a6c8d846b4354161d5c1a64df0ec16ff1eb5c6bb27947288047b713283606ecb62a05a0649280c738c7e942290b5ce80db7a2610a1d6d835818875ae2095485a03ce80089ff33ef9dd1f14f0074783b5ac6f8526476c4bf32ce59c012ae93b9581517de940b47a54fc52f786007af44e5100f15425cce2aa12ace2f0445f0aebeef006929bd353a0d1f07e497712327546da193776cbad3e4aa1e627092884653cc9b76ffba1e4be57d21277be0daa431971c3c67461d74beb0f773f5be45a5833a58dda33cbf9c697e994d266b9a09e5127e776a3dad244f98b056feba80f4954cc53218de8630f88ae7a44427948fbbe0a2a804ec70bf3a430b0abd9fb84a14eb80173a65faef10e41a5e0815ccca1878f82ddff82bc9d139e7a8bd311c78a0da80da0f71fb997d8e32f2e17e698056918195d1e90296d182dc7cea2f0c08f10703f5fad44d449f3ef2223208adf043631ff00ac86bfff0d33edd3349b058fa3083176ec592fb6941435dad666d1a856c83d3aa8eaf49a368a4d5a9c871c4d9c060fcf80a505d83024030738a04f90594aae968ee466e9a7ec8a02bfb7b66706982d2ab2f14ba646e909c89c0271957b1b4580e672f546166e844f388991e7bf2315a15839391f11a7c19a9ef84ec34fd9824cf46e02fed30c65360cccf76389cca5d43e888178ea5824120e67584b49adb1a403e1ff75b7985ab13652bd87e4cc102af207f2, 0x22177bcd6443e0ae9101767b28773976bc57252d3400d5d78cd9cb62bd8607a01009da6332a6defbb9c6760be69ae5cc73a61bd0159f56a32b4c31c4765a993be5012dfc6b4789461a77f6414eb5c7e2f9fbae3da43aabf019df07af2553c845a2e5cae23db574808d0302b515edc818081540a5b8baee635bf97ff913b1561e8dc6386aff29114ed6eee27a335ac9ae5a2b9e0fcfac2c63399fbf86fdea9e39540cd1c3e394a8cd9c63bcd67c0dbb292a4c1394bb7ae6db00b13c81ecdd9a34dd04adbbe2688130ab0cd20a6d9a616f3e63f776f08726f990e8c74c7db835b9fdbc2df6e25678c4a75ac5989ace9d72e4d039c32b733d673648c5d5bccf8bb61a81166fbc25a4acf81cd097a821c948a0f760c58685598d80f15935a107cf321ef281d858c00c65c943bacd910ddf02d7847a474d8d43bac65fbdb7cf2b8d33814937c95e5c70cd433c42590bc630db12c3c1056a8b902d79596045dbc0f7683850375f78eebeb2d5ee352552d0dd613a205c3, 0x392a1540aa653b8c592ceb361838059740150f33d6fb4614b30409122550a6275df6fef33113659e2bc3bd2daf1e4c079de1a4a469ed9077ee3dde50a76a4d333aa02c31cce396fd5b418607e026136d125a0d199f83b5534d34593891dd1d4ca73c9899455c7affce487d70ec2bd9a54ff5883fccaa95b2940b58b9050e7c7a6ff0499c3d73ad3d6d5c0c7548a5b9d26b248cde014e60e025539a314feac0ebcdafa3e4c5dc5daaeb90a82bdb1f1f5c144c600759e4740c70518c59db4ecc6eb755b60824c6d5521024360d78cbe51a73d518eb9f7bf3bc8280aa057d8c703b9286ce2be6796d7a110ed1358ca42af8d962d533e6f2336b298c97ec9b4b54fd732b8a9402c0d0f5d9c547c17423913863498a3233a85a510df0f5cb810689163459ebe2bd3899866476fe55dca5138692670e4637957b837540466488bb7d49fac5a24554f363e3cda4eaceab8ee46fc7a6e0f2bf557b803dc4e0354d1a2d4787860aad1f06028a11c65b80716221206e404586aaf92c37ac97bd9a54b16d271b11572f70975565279312bcdb984d552544a2b6d34b7017de73c472e8292e06b7af3db9e0d6b7d110eff41bbad0144e964ce5b1b506689fc4c68c058f910296b4748daa117b0106804bb7ec017fd36d58ecfa69c4731415129d9986a71dae238be47d2b6b7b760ace7547dfd779ee3d8144b235f5bdd410edd7d71a50e6058d49d0e7b36c5edeebb8ea958909201f10f388af8a016423b676700f4be894d34fd4992c832c467e1ff9a13e66edf906d3d91b055a8edc6304ea009da42bc9a89dd7c054879b36988f7583817ada1b2df69ae8afb4b3551af907119a0f669501dec050a41b7d378561672d2a87f577ef153bbe656d09fdcf3028cb63c99be796437e39b11a9bff1ec3b08b3407fdddd87b274b9cbd4a2c04a2a76fb87b682ac8b99aea2ed04be649b2773d2b585e788de2046c6f50548abd9be0ae254e75d08b02cf9f10bbae71821ddc12f8ead7b3f5fbb53edea82ba1a0d77f1067b9a0a40634e2a11a669a91194a39d8cdf1247700d50cecb66874627f029f0084c6d331caf62b9b0664f22be753a784f3b36403f6abcbab894284200c2c433331868ccfe9be9a9f7a1db3376d648c5d96269092b9252a5fdcdefda2f2cfc9374e142a0bd121d9e2215afde3dfce35d547fcb94af80076e3b90ee0c63a68f199a5c2b2dcf52b921873cd71512c0c5a62d773ea09e3845f4fd28f49f2a18bbcf59d472414b5fb15a9e573d8a7cdcbf4471ca83e5540ab2628ad0ce431709a59a595055c14b65a0841d72e499279a56296285450f45d6f82a2e75013372155234e9756d41b8915cbc423bdcf5b18e1409a1cea2d11f76e6f2c22fefb592dcc973ef4c8f359bbef72bada8d82868e13799f36b757b23441c05c7fbb78b078233c9198a4d98219468d3a807cf78e9701d32494e1278b015c45c1500e4c08d8641a20870fd1bcb6644ceb2d1bd75d9f0d1d3231cd32e99f20a45c2274db22640bfe28c20d39ecd9e6807245d776cb6a911b90f5a7c6dec85254b670b86d11f70276e85f77be736f4b97766cb953512bc3390368146284751cba55c999cbc6cbeacec6447ffe3b4481ba8c3c39f39d3819ad4e399997422a8c18dae3ebeedfae884c5741e0088fd032768250e814eeb09e2745ca750efe0500f1eca4c3096765317cdab3f5f59fc35f33a479802b6979e355e445dac6e54293ab25f48db728482987a8c5c4f9af061c5a021dcc5c122d2ca9b376ac859ee2fa25692bf4f47b16190e522154bb748a21cad9ba422fc1b6e17b47c9a716ffff9ed000d5d00435a8df0c02ac41413075e5825833ac3262f18683eb7fbfcef03b97627b628f8acbe53479ed97395c3da1f81c318ac03bf7f447e6f594d694d1a292ee6a2ffe311e8b6fc23b5f9204a1360d24926954b3a364a2c5d2d5aaecb4b1aa253a872beb6a804fb8ee21599649cc73dc2fa2150712464d92a00bd2d3babfefe70cadd2514a290512dc1dae6cc008be8601bbbab08f0872, 0xf3bcd1465e647201b36abd478fc1f3ff9616f49ec7979001d69806070cbe8d2bf572a12435cdcc0f587ca38216ddad7f58d41c0a56404b3a73589e128cd0101dee620e3e90da72e4ac67096e9cd35ceb837b384fda11014c4b2699d7b35554bc1db406ea5423227b19f5e300fafcba6a069d0abf8153c16fd9934f1cd03de624e3afcf13a01d5f4e84a90c2f6fc321f2c78ab0bd03ef182b402c8827d92a634ff199ddec1b261dd36edc1c13c228789d601cd8c5e39dd948e267e2771ed939da139b1c3a9312d0a10c1c02aa4653773ec1584d5c460f87b9f5aa5867728be28eb1015728c18ca95e86125f1c2362072499c9b6e73ca9332c054a94e08df25d14013642b71efa9be6ba0c3d2fe42eab14f89431489216139ef7f8c9f13474ca0efe0255d2166485ea22d2c24de69c396d03b05e0a8494c811a3702bf5829f4333b9c3116d0e9ac9de9c9cbba7064e84faa2054ca3963e234c96ad3f207df5d987bc6bba6b4e864b727943657e1bb358c2e04b1ef03f453ea0ca84c3421ee61f064f77528a2ff25ca35c7c8a98bcccd4501d06622489e0d827d003f6349b4e0ddd38de24ed602a74d7c3674b164ed830dde1657e5ca3cc33c2392f420917ebf9460496012122f3d37fee5da7d2f88218fe5f4c1a61bd47ec4791d2fa4eb55b98b274c5e2164b89ef59d2bfeb9f986699aeae045af83d1829f5c245371841a42241240afa4b2682a572b526a5deafad93bb19bbd3fb9b7438fc5ed692c67f551a1666935bb980b465e14a72191e53404876f5a6a4aac1e211f2fef42a32a38136e02229f9eb2b1eebd56c0b97e06415c1dbad1a15feb01e07d6aa81a29fab186f9f4c383ac3e5bb7978d049f7c2359bc2ed68aee37137da1ff031c52c19e407fe82c760d6d5c6437027f263fa6a71ac351b069ea4af6af039e9541044a31ee12da2b5dfff658f6da2009bb912070345, 0x2726d35349081d4c1f3f2521767376d241db9c9545cb56f8c75f7543831daf0eff6fb6302987d9f48fb4e2070dcf85af638efb152c7f28fdabfb911f8705fd26ca41a4e9880195d0e184d760f2f334ba86a3c3efa8d2897c36ab70cfe0ed4aaee95ad5da66ba9167e5d87de9db1958c991c173d8f9fe61e87c907016221eee6ee75ceeebe1fc1b0025e1ce1d9fd6888b31b67e9057bb821db02b1083f73953d06c5e37648bf40e0429f1e2d1a6e721aab088f3e6c8d4bb71dd66b3475b25736f5ca19f8d62e108a93b55930f79f87cf0885ef621ac72cf91d24e902ab23dcf539af62b0ee91dcc67c100e01c6, 0x7bd363bafe7b051af9224d4d001827940fb15d72913f8dfc9d379bf479865e3abe5d43755ccda8714b0ece27c552b92352bc2db1ce9fdda0e9039f9fd8a1de333c4ef0996991891b5da0a250673b3bffdcb6cdd9b01d28920b1f8a6c5a0cca3ec45e3932894c87560de7f13924eb8e4ba1c33d14fe9f993a9763596ea75f471cee5daea5e5569fa5fd2b4978e58d90bb79cc5be9948a20e5067095780a702529fb4fc0c288a9dca0f4fc97fccbb2636d46c352f1a7e35ec2eae70ece3a5253b879d0326b81d64d9ffbdabf84eae1728616a71ec08b494d30bc932331937c8bed6329d487210a5849164b7015a612c1d9967642a7d476323da763f2a1761f51afd103b4d1db32acdac909343e79232e4f47bb0dcbe997a0ef65d75cef7ae0a41e0bdf5f52673dbbece66f822ef3649986fda0d9fb1214e4f8b910ddc75ca090e39f24a791472acd77e7aa994ede39a8d6813ef7e4e9e31fd3aea8c33c173e4209d0c29f17681de39387066c952493b06b898dc015f18cf9b74caee17bb61818fc2e924ea0be599dfd3719f0f2b5aed27cb8c3c8dc924b65e9433269c5228303b448646bbaec57004b783396829c0f88d1e46e3b4ed2b0d0c37e245cae82b0eda7338fdfa052e68faa9112f3f0f6d41424c81c900b9d4b179dd45f48f478a75dd151f93265cd39fbe5814036ec3e23f99a1883e04321d87f2ab451048c97ff6e5c23b8aae6ff9be410fabb863bf0f6a1ddf894df05344a13796b8e9dba283bc436ac42d949b6aecda8ca93db8e516c036d7eebf086e6b55d9923e87b68179c81a5318c9ef6bc6e9a23b317517b96fd624eb04c42fd20845ac85b61fe850c2503d0e545f77f501d92d070395, 0x17306e274ad0dbd7ac594621d89e15f68da5bcd5b82414f8f24e0ed0ead721fafe0d2f7de81b2779d2dbdc6df4c6a92b6f4fcdc65a2b20413d39b0128d6da85b6ac76e9493e682bed46ec76faf0a71f02fcdd5d36ad8df14e8ca432d4fb4a7729310f7ed1ebfa7d2e83a4bedce0ba37e8defc2a616c607d492aed4b610ff99c7873667916abe4a6880568534f05160c0b3252801e9c52c76291bda211698c66614a6d181332344c8356e296e2dcae0b6c9ac010dc1928988bef03ff204350153527975c56ff09357c301a426c150dc3fbe351d5c1a774bc64b0a1034deaab78ee2b0b07e1e65964189b5f7e1f46edd7a13aa0ffaa37144463ae1cfc3a73eec9499d0040e962f2895bff2ad8168931af24fe073b59bc309556b176348bee7663679c71d0b9634096a70a45e84fa10bf245680c605906f9283bfcc3f59f38479a5319bee8e9dc19ac37acd44673b5561e8d4f5e7e68107204e4320fc8605177720a12bc835000bd1b455af9f03c100e0216, 0x314473617272b9d50e622bf1d65e898e5d0afb31c5c14fa1fbd69c5c8acf86876c916b9fe755d4ea4d30de7331f1fec6b7ac490520881c153c89b92ae8c13fd361734c8cf11380d0ccf948e394dc25fa1c7a0b8edc9cb5ef39855ad5e693502a6d8121b2caed15e9c04e7c05f8f7cc1674ff1240d6d78bce5ff8f0105cd81c5255a8ebf1bec73da188aae968a2dc8d07a7d7585ae7d0ffb8781bd4987dfc7079714605f38566aa684ba6f46826b6f62ea57a583fd64b035d4d5bd2951dde598a4b7bba20b9ada626a5f157c43b9d1b5862bf0be6f2ecc8837e03647baa85497c0aa6584e9dddc5bd980e6481a618f27494323be20fba81a1568a3404206e060efca8f4ab1ecba488952ca2eec06a5e6c8da10a8986ed63e9ed1f6c1ca7c14a8de1108041d019840911711961e6c40a34a9e5af455486638bcae60dad8cf2362853c8a3c2af4252cc0dfe36723f39cccadb3f24fa961295cfee342c25492181921439e47636c9c6dbbed06363cc4501e61920c6c88b21d0a05ee19e823bce99d3de1530c79fa2200afb2a0708820d65865da3f7315a744138b741ba7e2f1fd97c56dd1a83b07a755396b25036dbd6dbdb6e45222e439d6ac628e43e3c7f2d087090bb5bf6e011b0743252087220bb463169c42715668f22c869ab9245a62d4f7e571ab8ded81d16f9118d9d598939201be9e92686e1fd1caff18d8a0552b95516cd730a204ef77cf4f99ce5c89c558544504f2bc36399f4de9c81ad82862af87ebb7e058a0723127e29779474c68cf51eb6bfa22004af3dc4f029fca91ddceeb196eb01f17cba12b2fffb6ebdf3cb97834281fc366831c76129136c5aab6246a8289234eea589c562d0eb7f7c3ae48397c1f170e7deb07f91f2c928d8cae0b64fb95b76f766a0eb66bc00f79db024c09691480461bb467c9b8271b6a871cca207a6174b97d019443a486bf255fc652ac73f9688053a4ce431446b69689e07f110b3c4fd03504936ee20fe1da7459d35264338335a975c5c6cabe73034554d05b0479d5164a1e6fbba68f585a913a7b5451ba80801333cd2129073e2f8f31c7f7d68e12cb099a03b0a5d6d7f6984881be0eff5736845da588bd1b7598ae8d1424628f6a6e5c0e4e14cfc3de1f2511f732a5f49425c0606670916d945ff9b12b68f4a9f508e08a2768beafbebae3bc2c45187c3597bdfcb0345, 0x9e5b3222d4ffabf5e3f536233d88d5caaad0aa0d5e9536f81d7ddf475f3be28305560a4dca0e6b04ea42348b201a7fa71de43e0ac23f4a9a0f064b6ea40431b6f619f6a233309bc176475505951f9dce800b6bc3625f6a00b51b8bab3dba0285cbc1d203eb2bc4b1e12bc3f0dfad5ee17e5438b249798b31a7c1946666c0e4f10fb85292064ca5e2a1177b42eaa2a904aba18bdea7af7d562f51af24327a598ddfefc366b706ebf6ceece2761341a0b3727aa6199dcc6dfeca75de34eca76b027bfc4191fbea201e977911ffd10b47ff2acd2730677767cf3fb4d8d2d7c6e6e69495a9ea23e6f873e33411737b06aa7eb732c4c57672da9dde5cfbcb1b494632b896ec2119e647a80e8985da8d1e736ae0f9f21d5437508c1cbc95e879926d64f93895d0e1eb68cd4451b1f0892ec6c4df7728a3bcbe2a38441b02fc6965b20a0dfb20d058733a6cdfd64761f3d096ce70b8d49d08a8abad1a8f25f21d53765d302f5674ab766b6724159225f8755e93e853cb8e9e5bca2fc790f70d68caa40d6e193fd579afdf3beb99b4381af40b2cb7cb89ca0098007ffffffff0115]

def g13_1 : List Nat := [0x740d9f7a1ed35506ed0603e453d4849cfacdebb8009d50d2a4a371adef1773bcfeaa2c370d70d42273e835a849abbe674d4547b22200000116, 0x2d3e212fc8134098069f6bfe1c40e0566c49bf18e52433bdfee2d7b6ba3b3ae5bd8a8b04c0eae0f5339a7efd04d517d619262c06cbd7a319e257a5ea135a164dabdf52629259a7fca4502f9744dee766a76b9db5d130247db35dc09c001d5, 0xabc2078e6fe9590be267553fc28840d8b158ffda9565c9f69f75a2c8d840dd8cb14608f0f4bb0b97700d04db5801e022b923bf17f1dad3031db5d0e5d3246dc6747d42931ba5516c2682eff516714ad749e03df627682dfd5af8c50d92d88b857655ca5a2a589ae510e34a81400215, 0x14e98d52d99e17614b42f1e205d03d377303c80466172c3cd415b120b021cc589ce76539c941f85de86c0fa08ac4ba5093d761b664090b0805fec31c1308a2180934c2d4a3a8ca43032b6fd37a43bbdaf5054518a78e4ab21725d8017436d009b858fe23e2f2c869e12ba81ac41ec0e73e6ab57e5c890bb171f10b25ecc2b46998e9aebdc89f6f78ab6ab8c73b773771fef84ec7a56eeff05b1c539ca30334, 0x335c5ef9ef4e382cd5de110426f417069b381e3d64a24c4167372e4a10a6da11e8b2286407a9cbb5874e9705acee99e87c4659d271e02576996763098b00174, 0x1777175e9d5b1b20d6a6b2664d73182c0fd519db76e21b501e5469a608a212eb23ed745b66414f1fca9efd4a1c0b89c04ae46a91272878bcc2ab8fc567be8281811caa853690fafc536d5df1e0e1cb50d32069a718ea4dfb80c38e1cbf81f549948a73620f4b13ba58049186f4e30c0cc42703c4ef72f745d48ccca366b198ce61292493b60f3d9f96480626d67f77211aa136090ec66a6228cf7608b0a41374e575f84f1ab16ceacb61876a0372629c2613b13810fb4b34da482e5664639ffd77c87702f4, 0x1e7587e2f6091c36067b292c3ac1b23587740982075e06febd0b5fd0548d80c34eb930ac81f74a077c2499860bbd8add288a863ed3d8537df92907ea4a905e5e34431ee7065f5dfdb3aa350154f8dd489241d595ffa26b36044ccbbc7637449acae432f15850df51da91a728880f0d809907252d487341a24ac7725f27ec1a9c886fc56064d8bebe47ecb82ccbd33b4cd909065240694b306f3bd87a501c95f6a47825c0b88bcd71cedb52dfd66e5830a006fa6a7844d1b7439229892e741c9062d13b673d09294597af0f98ff0cb8988ca01584df19e3465c39290d0438944b61db8c28e1e786bad8731ff750ba30ce7ef0043febace2c3262158a7c368470d77ae919823bd156953672476e57d606019c871d422fef215fcb7737c010f62c1d197bdd3e68a1bf447078784d7d1345517de9b9411003099590ca27c720e1192d7d7c3cc3a3a98c74472bb87e1a8d30696921ca920df8be5434f2a1ec8aebf2d0f056461135e9fc402f0bfc31ada3c28bcaae7688bb60a8e1944c3c8af49db0b5bd20ce31952d447a8da2aed8ea0bf4badc8708e92902de96f4cc571e439bd79d4e103baf22d7fd13f0b1dce5ac337040977cdd052442f746f0126f9cd73d8cc1f6f42aac36db67be711bd670cd859bbb0842, 0xaad717e9e45cda29b8a1e083659a5540b059aceeb9c548652111310ce02b04300aab2b9bdce12072b9ba4f87e52fbba0771c7c89592ba9c98a0ba5c4fccf8cbe5dd72089b165fab2a4371e4c965ddfc74aa29862ad60f6249f94bac4e49694b04de6ea50c6acf802a2, 0x35908e501d7445f601dcec6d4c86e89e35274acad1187c8400c9e7c830494bc30eccb238f080db6aa8f6013a0717c58f69d20272b7734b3ee6fb46175223d4ae2b3e989815dd95d20d12921a98363343aadb84b63a5157a0072226781abc07c348f47d7529c111bf414efe0ab0b7b49501c8e657ccd3e446068826b8ef9c597719488da863b3400225, 0x13d45b6921e6f65b721f688adc1425d51212aa8b3765b40e1a1083c556d2cd9880a61e788775e552dac5e8028900aff571c1076910bed7b5f57f6aaed22ecba4eae1af4ec181afc1cd5bc001a5, 0x6b92689f6935e6f94d9e0fa4cb82f42cd11bf9d57828823f1f4c8d8275ebccc32f36fec3788281c06f2f4a2e6e4facb1290723973c0ed0843ca5f95178010014623200ec3e623172c7930a3daf6841321b0855ea04c570ec31b37df50b3d6a9d7187b81db9f479f97d4a6cfce34be50a4654f836de9d7057820225, 0x68e6774fba6ccc394515b7e3375cf2b234f11652703e6d2203854a259085b6691a4415e1aace2213d73c00dd9c057980574dcdb691a9052c3e93124de2c321ce0960373a1ff99682add2437c458e0f8cf05cae12ebeee39bd73db2deec876a8864aa001c5, 0x43850bebe59435e8f2199b44f2134a3d3470c2408275947075216e63d5aec4c1eac8b5945c6aa6e68374206f6518d115216c98a9ece80dc0a9b250ff1e1ddf59e25d3ed8b9707a076a1d70b6419d5a816022921dc6e9e6bbcc6d34e25aa0a3e254754830f2dc381f28320efe9a9ac1bce3e5d62e30284, 0x4f4eaf349fd227a41622ec9630f6910e2a67820f8a296d372afdbf4b8cefecf523c02a8f1a6ef83cfdf358536ccb604c063143bf1c99235133a21b5ccf666b5f5496cbc101061eaadcd815b88b23cfb4f085a904681a2e6142e523c82f9a19329f8856a29c16a02bb4ecebca320b027b50a414a9b70c0d60c7b346769db38865495fa02c96ead92fea1055fc81bc5122e7115bdd499d94de2d686af468bf1b0362d426c13e1107410b8eca7bd9a90705e91c5098494c012fd72a1fb982933b79c101d7633541725cb8a1da272ad84c4b83fdeffd203e4, 0x3ef40cc4cb7efe87c692f79e39eb7504681f9a41958c912d9737b909a2c22c6d249caf3340500cc58652d102c6a54d57aea8907757da24cbbb6443b0b8ca0b10ddea242db7dd7baa9db881225655e61bc810f501ad3654d1f1c81c3095824009884901c30b7c15564d4bf80eb11450110af2c46e16893726357350552cedd41a634d2774500d604fb5731ae9eccbf5d685cbe7ad2d10d7032d4db87d3f2e0288869f6aa06a2b39e8ce08cae7cad7af12aafa38eb3af645257fb351a44bee6f8fb7c4c4acc10c34976bb2086ba0eb2c697e98369ea73f23ee4261bda0448c2f99c45e50af531ca35e3ff6c8577a9d695bf2d0697c20c57fd17057e4ec490b82e7825180b2898bb0610f7392656b1890848b6be24482ddacb94bea424b40191347b3be3b701d96ccbaef42f2b927a1422214b2170d9beaed829b7210c1a45a3f802e12e5578f674b70a5d18eba587032fbad7ca8669090f47abd8e5f0ab2979c008539f7feb850db7510a942309be35f6fbf84dda21aec1ce84ea0cf1ad1bc4d105d1a670412715e581d677aa3b7984e76bffb2f05daa116968c4e03b9ea2c6d451f535df4fb19b10bda8592814a84d67f352ad28412a4522ee113146542cd3b281528b21b403d34ad973372f981a03db358b761b8c975b960fb5fcad5624715939e14ee698d0b24094dbcd3c54a634ef57981cc490e83789da81c0c627c640a0d22d55f19e1841d60f4f4a51475fc3be2b029ac716aa1fc03a5f1d7f40bd56429de67070d260590e456edc49f0c9b2fddb97d28ff011189ac172cec05c85d8a0596c9ace15edb28a7210ff4c976bbced7eb1d541331889731ce40fe3c15ad5a6d24216ee999d5c405bbc83e800995728532ba8aeda7312977d2ddf21c5d3dc5ff133a31c226d25cb4ffe042b529eba9883d94c4589092d8917015ecf3fd026063c7e2b626dad2d9b972766891ac647013b026f60956b854a1ca3db853e9585dd44e4e047776aa83d55689fc76ce1b90c358f141fbf8bfe7ddd356c66f45baff5f5592fca81a9eadfb1f2b4fb059ab3fafb999c72372dbc83afe559aea227c888f987bdbba772d08595cb673ead643042f563c544d436cfe18f03afe629de5fdcc2235126fb5247c89a1f3238adaf66c2053c40ac643afd85bfce99b9bc0207f73dd21e8f74620850695a48474d1da2ee31ee1c2b272bf6c8e1b707682a24bd7e4a9b8fd374c08bbda703018f716f759d2f7a261e54529d906397888c453c6eda9f87bf9e1b4e93563e57a227dfb2e975e40363a5af39b9299ed2537b672a559781a846750911cbae907072d14ad10edc5ce84bfab2229ea0415019c8463cc4dd249fe2108aa9e1edcf3d95ce01c6c47ca220c8b1b1d7d79c13f970c4c3e46e7f04c1cdb05d8c7d3b78562e987395cc4bfb34303c1a23a2656b4d8182f8b0bd271b8d4235c79e9115136e2beb7c838af34462254dd66590b1b1a3a500b6f7cec5e1e2b05aab6b10be01572a360ee9e4f65ea0db86cb5e2b00050c0cd0edd6240916826d4123b4152b079187f6863ec80bff7f8273d015da39652ae532820e6ef62c616e42dcddfd7c637c7bcf92752248b7bb2665f05e50fa41ec4237bd02f2eca1819ae69799b29fd35ca2075945ad6e9222310cf1e914e36ef2250a4197fc5b2631e81bb20ace514628f4a72b8fc03544f928b4326f2d02a70e30b3871391ffa3228620b8d0a2bd551b64d2fa81a61f9a1ad7524c623bb45c60accf08db112367c104bd01707a43fe83752c699d1c0d056debd992f9869fa8aca57f493412faeaaf37b06dd7fbace5ad4f0b981a1d9acd2c6c373e8c491ecb430f663206988eda68f449e32b940865fbea4b541e47fd5ae5468927479c7b6ee76ea0c7e2da0085d52c985763739d63a92db9475fee794d307b1ff962480734dbef70dcab554bcd70ced4d71725f89c9691662ac98ebffc2f9be4c317801e91d0a6d0ca6669903acf2a0ab20443f508e18991c986e05ee9baa813a33fede4b79d03dfd8db4c1591fc5229d922024b77be6e13f04bc6a07565090d99b7b6d672e82e6067ef15f2091, 0x95a0a936cb2ccb4c2ac30133123ffbfffff95a93a94fb5dc776ad2d3ce43e0ebed0d258ff33e834000077, 0x4ef12a3d32264404e85467840a962edfe3d90eacd0767e9b2d1e88cd3b027f1dff34ea8b323ad3bc7c78a65316d7acc0c18fe71981a10e5232705ebe91d5c0056539a9102cbc79e81b6989be6a388a29a3178405b0ab141912b9d3c79f534e8b4f96716822cb4b59056e5c5b09bee00bf7f52dfb8db0220452ef16c00186, 0x897b6d8725c27d2fbc5fe1fbd487f294cda83124227d7871fda47fb377bca251be1b64661fcb2bbd96a15df508e93015f8cbb18d4e1d071c2447e4a201cce702bf4b6c38bdf74fa90c8f00e6bd5f30a8b4325f9107878917e248df3014a46b9f2a23cabc6c276e359b32a17024999bea07d9e5982eb48875bd03a92d380ca61cc8dbbe9c864c0456929f83be6ff26a0db70e3c6ca1d726d526a159ca698c9cae52d8a971a935744de2928b6c9c63e5b0d6d75b49f827f33669daca60a3c0b150d9e8708c1981a7ac685f7420414, 0x15780af27e64b22b9f76893b55b8e86f644bc2d3ed3b3b4541e61059993ded8de88a0110000b6, 0x1539317d30f5659cdca5d122f4175ed0d7ff629b1a0ac3f9826d7c419bea8343c9a5b0b303cce89f86bc2fc9dbe64c1ff1cbf8e9ee52ec53d5c58e70384cde52051be5a5f51c6e594c19d1e4bb48990a5c5cd4fb296ba38bea76d4c519a3b9bffaf464276c4b5a4ac9e47d6cec83630d41294adda67ee07704d9a67f3811ecf2fc34c2fb692787903171c102391794d7fc5618ee223bbec612256d1fc00fb3ee0f7b144c7507143a0ac0d2a1f05ad7feb04a900384, 0x84f337377373d811016cb78664897102cfcbb015e946c1d886f6650636862d87401368fdbbde706daaa50fa4225948d4a297232800125, 0x8cbbe197f222ca90a58523a899d589023b3755cf363a856a0ef9f2b0eb237752671ddc5eeafde06ddeef57fdb59c3239912a2d9a841868543aac965f51703f247446f2de637c99565a0a8052d62d20bbfa4b265099a654e075afa096b56098ebd4cee2e3db0c9af70406a7364fd2086c40ff93a10551b93349480d56eeb4d9db67eecfe002e4, 0x8fbee508ded7e1ff0cc5b8fece0466c3ef794f915ba1e4d6629c4548ce62d0f21cf9087c86c3fa30073372d5396f3f87e2274b2138fbbd83121d2927c3b7cd53a8689df45a4bbd827a63d20cdf95bb405d6e8e625cff4c8e7cf56c1a267f4d8fd334e2e0b71ef11d85f65faf359431ad16fded540c57367dd79c5d9056ac30d89bfc7ccfa6322c3055e274b73bcef0dd0d7294e30308f6f542e874843748671dc9dfe61e40bc86a0d3176c34d74d4e61884c43841f944df240954af9d6d14c5b99f122abaa79271851decd87d7b142acb23b1741289fbd166408a47bad01c0855d87bc270a5feadda8b46f5b4edcd691f0873c24a62be395988261f7e5739b1166ea6d69bf4ad2135105ecec71b230cbf32d80593, 0x56b9112d5a2f62d79eb2686c2b221f5719869642f30e435b5e2b135038d8f887d323212a97dfff0f41d452daa85aa1bdd232897dc0e38b7d171562748186ea81d042396b402abcb719f86594c37169cf13b8dfa918976a107ad9955c72a65a300660123d6ba61cca7bfa266681d1beb8683f76340c4c7da732f840fb7afa2f3a1b24109d914415331838560da69c5c34027145445838d563bd8aa5817661972dd944756d8a25478506278d81139286008ec8413c1a29cefeb667e5e6152658cd9c3ebf34b163f6503f84c0ddf443eaeb2a86cc366ca645fa4a2046ff47f3f7d0711f68dcf18ed0939a7845189fd3c212c9e9cca551593276b1e4916fb271707901581da47b03d5bdb8a0976ea320594, 0x19145ba07afd5e4fecb830d09b51c04674c50b79b5ecc8824a31abb8ac0047ede7e0c18e56e007f55a43ae20afa6d86464cf2103fca14f6b2a00154, 0x17b4fb8c25f672814896f481ec79fe4d52cd31511bec3f3e2217dcb059d1c09bd513a422bbb966b71f4ee8d9aa9b999731b2d5f2e4207e61f23b2da83b0ebe168b862010918804eb869358beee685c5171674641a2231b61ac2c2ab9fdf35cba43968a77e63e80b3c7c8b5455641a39128e390c41f0fb967f00a1cb5d126d7ca9fdf8d412e18ff0fd658125e20af75cbdff96fc36cf938f78c779ddfbb41453bcb5df71fb3c74d87a8c98bb0e6c8a33087fefe121ebc630baec7bc86bb8a0433, 0x99ad0e19ab24aa062ee572f8c9bb6f3ced3d1d2812595fe8025a9f0c7f46fe38843ab9165a0de91fd8ef04e81b559d7a51e735f93bfa390831b6bd9d806d6ce7d7535c7bdad2d04c25014f57aa77f5415cd2e256b5ae49d2fa958e06b0aeb07c9377b55ef82746b194630d8a84290689fab710b2f8313a4f8546e8e603a002f3, 0x16b4ae8c91a6a2638a0b35bd3df93eb2d9446bb96ddf2fb4bb845093486525962409285c751b2095695b6238be5fde52fca0b186deea2b1a9e5bb3b81d3694f95062cc08bd5331be001b4, 0x468a0bb8eb1c9ba36f68ef1991b43478d5e6087e8943a3e8655fd0af39f8360ff8aab5e77c2e32a62c62c07fdc23dd8349d8a27efa3fb9d3ea9800882e273b5d52a5f17476ff08b7d6664adc6be29067a0ac79cf445564ff238275d87ec03bf624a674381c50afcc971e66913285ca6231ebabe09eceff91d656ec2e851199ae9b3be29ae277816b2ab5f513c69db10977b2582c349447d8054b0b4d4cd294a55b07f1fefb147c54fe380bc8adeb3d5dda84af3f626f9b8948595ad0fc556d2695d2be5ae6505a6b954555426ebc3c520428b884f18b1182694ce66e8176071701d6a274faf7cfe02ca1c8145dfa198c4be81372c81022e5aa833d6f5db3120523, 0x63426702363af20ce0fdf536873af091d93d4648e2ba8f97e7ce786e25ff42b31d8d52c75e20a2d1cd26a7947fa966c3a1f8b52bc09a9c506022bee792e069d318afc8e97fc5f3f3ab205b058efacad583888001d5, 0x5f470f948df181c509fbb073d71cd9e47524e19dfeb21bc715f230fe17aa2fd5d86abdcea4e32f488823e6c60ce8a945586861c622d4a3375c654f84a11a98100c7796af9dc6abc9a329c5e0d5302f44d3d47fc1c1a26e630d320e12073a16020ece500ab75ba00f172288c1db244d506a7cb4e9fd91a22ee1f8b083e29f78584436b4882d70150afeea0bea31b6ccc002a4, 0x3be0016d37f5f5aa0172ccaead69088e247cf75f0a6da8918202cc4a26174776d1776a4d6bb6ef95a4c380688118c05ef2da9e7fcfbfb14bd4862ccd21b1e60df8403c8a5cb6a4791bb3b4c950001a5, 0x75db0b62947e316b9b2ffb1a0964a8603ec45ceedc931ac4a545148e3b3d91908bd16416738a363e038af387d32b0a8826b160e437c807b2fd5ae5d00c36d6bb5667829a4205cbdf2d3e865ebc19b491aa272bcc54020f9390017b263a9b9426aeaded9b4c84d34ad8e40771d681e99600264, 0x12c3c19abac86366c70b32248424ec8c3bb196c774263ae3ab49518491a92641ed5972f8c4a1482401658e301de385bcb508cd8add48e826f38cf0b623ad5dad7fb69cbe732eae756a390453e37e81e1971c25cdcd7b24e6f65740bc294feae72e9ba401428971665521c934781bd2851c0f5e0c231fefc7c1999f563c66bf9ce86881a83cb2efc827fd3e78c4ecaff1c21948be0c56915218d86999613aa0cb67a829b2bc8ebfa65e6d8af15f48633b446a780c46798ed3d859bbf7c88404951dead61ba71edb6d1db12fac8001d2fbb9158704751d810186d9070a05eae101fe0b639b3be555c396ac9a645a9892e366f55044f8a2eb0920efef565ed1e4d05825d7f9f145bfd51f163b344051b32fb6344ca04819d57a8a23ea7cbeed3966d70d326138b7d5980ac4ef4528abb02c006a3, 0x740c5404ae70793709d9d8936d3907341f5b9bc6c4ba62299f792fff6768ade08a3fb72395980c8e9661dbe7d3011a1b4b82f440b165d6042ec1d9bcc62038df0b325cce56c00c91a9f2626ba0b25c05b1d87d7426dd070d2e3e8caabc69000137591c4f2f81e1df0a1f6a1ceca63e3c68a6ab319f543c0989cf1142c55ca8f3f332ad1779304e0b3fc1a3e4ec61ca4d5ea4b27963b800324, 0x8920b8daad4459c971764b832c191622d83e7a4b69a506bd8cb5df5f5f421707071af9a2bd8e8cee1e47c034c8bab26a900a0d3d9dfa539c9b5331dd8aa2d6ab3f1ef0983a16a890cba16c32f3ffa00d2cb77979a8c1cdb52f8bc38a64a5ca5456ed8d7d80a91cad327941c86c4560c292e93a3f94bd57d1ba6c8bb054ac7c851fea99ba85529f82aae01cd611a6d9590c1c69e55eac03cef7e82b4a480eb7acbbf554b785c13f1b2ad26c72added8c0efd40da2de644e4c8d76811021025fa040b6614b4333f27bc2defe7a44272e3008984561b2a84f67d3892f428685993e34c6b2fd0836d9215cc182b2f5d780d83fa332eaba80bb62a1a8480583, 0x1c2f68256984659143fe7409ab42a9d9dde5425f3151424992b4ed5f95cf6afeb41b0a8a2cb7bcab06583518d3ac88a858dc2e5bf89aff22b901dca7abab72cf8d300b4f64bb684ea24fcb0725c0dc795c8967ab8f37f55160ba10fa3e1b274223a07f428891573ee0d3fa499f08bc5e6bddf7432c1db5439e385e9a5ca981bc990d7ab320dba63d634481c7986245d00b09033d33541b3453cb55d6c6e05e767765ab0be0be61f44089dd06c055c6ce701edec270e691685791b3ec1547ee6621e7d819445845c936832432a200f44b2d438cfd0850e7398eb3c4bb8e16c56d4dc7739be84561f60eee7d54f21344aca1aa1c8f886fa6b4a14aede38cfaee399481d2068728e737842ed3caa4e9e7c275c7e2077e77938bd36afbcf4d484b75fee28f7a949993052e47591b5a58e4835f6b2f19e4585597b39f2784b1cb88207a1688e68c5f82a079dd613fa5b5504f5115b8878de1b680b723dddfbee5701318ce80cc740d4b411d19dae1539d734d34a4036661c60172297c661aeb75fcb0f1d43ec9cd599c5330b0a6fd1b13fd143dbbbb27d717f250cf5c4e9ef1a3367319003333a5befb00923, 0x2becfa6d3aa4c5c7211f3327933e98f620430d101ba2e519e47ddadd8a66c133ce0685ab3a1acbeee73856fb18361c65715d7c59858bf413fae6067df19c3e2984d9b8fb9576abff29199bef257712f8c41988f6dd0922c226b90d36541d7fd9030e579c9c81caf3b9fbb05c982de5acb519eb58e9b295efbf237a0036ba53532e781202b4, 0x10aa312d0e023171a24c37e8f1f0b4288545832d6a6d87cf7f3d328b737c4ce897c3778e29c407c39c5e257fdea5e4111ef051602fc1e73c039230be9300add8e49147914e51b5ee1b40aafdd8d1285c9b469fc4a049ab11eca7d414371fb923db52786195c3c011ddd1988f37a0bd8ee10e25866751af7385042e03580ea3164b1095d25883ee3fea5a167396248904ec253102d0445516be2b52cf632d800354, 0x4af1fdedcbd88c9dc3814202fcb65445b94ce0531047f5bd9dbdc8f56cc8291aafd4bf574c868436d003b70285a636d1624bdabfa8b2b1ed50a2cfc351e013bb7087017dbd530e89b6feb9edd8aaa46b064cfb112961abff0e3a51e90b690287f284fb6b1cfc6598b7c2a66ad57d108c2c702889902926e03fe55b36782359d9a2492fd40f81cc9096d0f0d8bf1f68dfde49fdc284e3cc3d009d5c29fd26e16d0b69b93ad7b413c1842bf838b7fa1bb44622bb6f8dac8046990f28f3895752b960b41491db0f9b411892afcc5e129bb99995e1ff4720d1e8ecde6ed7449652082c4873ef40dd701503bc1290d1be951f297583f5d6cf7229e5478864432363e7ed8004e4, 0x2d96b16d686d3d099bb112704640e77df505cfbdc0e67a9ef304857d9629b21b2f2f4692ad43268b78e7977d8d1e46a6e6120e5b0234fafbd67970ff4771114e87a343907afa3c6a6e60e5785543a861e42e1d31a958dff3cca73640e84259ef54aca6059b98281b13f62a9ce41d4c61088338af2e2a05e9050e561ffc1fdf7d76dfc96e0440254, 0xfbc17cbcdd6f6c75c7461952457bca9a9eb9dc12eee82e10e1625404274b0cb2e8f75ee7d3e8580c0dd47bc84cdeb885d5504de74eaedc92a7e21e42452d022380a59bc551faa02d84e6d32554dc7803b085d1e2ecd7daa5122af1c38774d6c377b8266981b9ec24db5bba9cf2202bc7b3a7c8c5220245, 0x67ffde48436e29082d81e48f785637e7377804e676a803f0082, 0x159f20ab91f365dbcdacc6e1fd66b6f72ba1adff52deeadd9a9ac0808d4d6c2914079502dab8ff7ae8943b6243107a52d59e9011cddb18f722393f30bdf511290610a60a08a8510dff6bbf2bd3c51f6789d678cf476878ee6dd20ebcf635dc55d0bf4c091dcb96f8ce06d5ac8f21fa1b6bcb8ff7153600214, 0x1b1d0f7e1193b7725ac5b7512f3fd2fcf1e4e9ce8aa87e52338169402f56f950b300b4, 0x1fcff969fefda8f99168aaa85d3eb348825a35597714dd79195ac541ec8729284c68079ecd6c1e2d8d086a6be9166ab276b49d74b5909eb172e485c55c52b7ccc0b5dbf6276b6001a4, 0x5d20a3b46617b959a9c12961633e14a8dcd329053c28ae79e5b47fd7c79688d95298c29dfca95ac6f3085b46892479bfe9b49809aad20114, 0xbecbbfbb22c5c61102d0d1de7f4973636180beb9d065ca351d8f53a089ff469be4c0ea818dad18dbf64147fe55e8300f6, 0x76def9dee48acf2f65016f54a70162672fc063bde62163d24a90084, 0x8baa755364d2fe2f369a8334094460e0657c208cc30540eafcf40dc3ef9e300a5, 0xedd9d668961dd68dd579a59b90aac5fcd40d84890c4d0b53b2881ecf31d69d63a0796ee4c97ee11e7d2787d818f8e5ec9e38e34aa1078269a8d8cae8a00165, 0x2c6e5ed159aecb3e532c848ee7a2f3a178a98cefeede95459876fb9d86934d2cb4538cf1c94f39ac722726bbeede28bbb20ab453118127f8b67be05602e61ac9ff90365f4bef56a7a12e2bbd3b05b001c4, 0x197bc7196f9a42e472b0fd81c6afe2095439c2e98621b1b7a8fc05bae3cd4c276e3d63a5d1e82d7d7d0b52eba2330d706deb66115516878269a8d8cae8a00165, 0x14ad5e5ae742353ede4c2adba4bcaec32379d3bf1b39474d5b6f8f2c7c1abd6c40275b87737a84ba979bbff4856dbec23e649868e89e39b5cc8366aec1a725043f9388d07172990f4b3ab0fa54b6e88fa606e725ce1dfdf8b8966c11c15988a1add971f2568cbda49636c74e966bfc208d5659e5ccaacecf55d6ea5ed92e381e4b2cb8891c4db568aacf3152031c7bc91add0e2bb2be16d6710d50419fa99ff29f6a1681b85f42c793ab46a118dcb96bf315e3ee4b32c47a6dd003d3, 0x28bb1dcb72d1b97aea18dcd78c911eb657a6edf9619107822245b52dec55300a4, 0x2a2747e57fc177a5a9e3f9500974c88ce5b0a389d2d1e6a75d8b03a7fca2fb3a90e00b4, 0x102e1a04f94f81378ad834bebc7c43642b032362b444b690150f25338aebe7b0123b504cba2418c48e04ecfd7881d3ba6cb50708d6eac68ed6330b39ba14e8127b66000166, 0x824c6ce54bde8f170e3d451d76a90a744ef51bdb3f6d4da6ce2d4be2a3ad3ea2e13f3923ade970c0e276db9947cfea8bc8481e5925fdb531523c597392560d22c052e515d2f141f26af8d3bb83fb8a40a79ce6e78399be4ba7c70f35603d1873922c585a9357e83d775159bea5d7e38fcf1616c00166, 0x6268c28809a556100783408174e12bf27b8b5bc0daa98643a551da575ba6fd3e9234dacd9900e6dab33cbac87625920710db7bc307a7dd16d45307c8767b9e909f840e2b5615762281653bebddbe05632a8ea434e240b17bb331eeacfd0a5d3f8703d8832a32adf71ef6be3d4ff2f9c026fc5ebb74c66949885ca37eb899d1989d89119ad5dc03c6f46da890e3858202e5, 0x7f6d83fd8e4328d6731ea38a054e3fc777e6b3f50b0b37a4c9614650f81fd0c4fcd0bc44a703c42b1a479cd8c490a6d4e570b7ca5403cc21e349fae3f88113f30d9b6b07e7dd568b27c2e56c426788bc1bd2ed46082934a17b5105bb2db46c10df93c9bf9956ae44c12a1c7b16dd69ce10c45a0c8dccd792399b8bd9622adff97c01ebcde0398d07f1ef6608ff70e32e341d03aa5150f0f8133612a1e95c6e193a194d7f08e4d760112115e1d1545ac7f23ea01b1b89a6a9656b323c5f39f94603e8c02bff39682471a0b2e1b94e8c02a812a4fee48734e85a6eea4ea1be28822465f474256656e0eb56645efb14459321af595eec144a641aa5ec0f869a02ec07d67a22c2d05571558efcce453d5e462af2e74041fceaa026f7b16e364f3cf3f4835abe86bb830d372c1370eb6cb994a2d36bdb623a7f26686b2964c9041c652a69fb29901f4bb7716ab003c984cb5119af1976d839f760b83623c0c3be5028df27b1e26321d5f8175dc19ae81bdca10e8a053256f36c6dbed5201734e2482feb55500c647aed734803953eefe4455beaa3e811c028c71f77c6d5cac8a0e5be66e35a6fc156fedb300cb1ffdda57d4a06e3, 0x3d40a7b2c94a24704e81f0081a8baebd0c049866469804df673dcd925908dc904015050ea2b44f5db8d4074f25963220a8d0c61ec4b21eaaead1e4da30f0e6fe2ad8096b4fdd6aa48e070106, 0x19b7cf39170ffb095433fd61d9a735ad94f8c1d0d9acb5b01713028f426ebdcb340f9de367479ba9d125965430bf4d02b00818eaa38b83a0a920dfc767eb5f4e80d9b25b8faf72233b95244f608cbfb2d68d6657726f6c70c08e4cf33600d9e3e90d4ff19859a13154ae30bdf08be78734ab643e7bf58f2dbf1ee859245a1c66aa1773bf8e5c5bd06983d961c1066cd74e8b71f7885f289070255, 0x4888aa69ecef828f122c3f51362c36c659d9b4a448422ed87b8be3f6e1b8ed11df0ef3c440feabd4755cd59f366c4554800b52410a36fa621c42f4208d8be8faa571567396c5365bd3c1363763a2b83cef212f31bd0c1eb222268e6416b5742858d28ade123111c51187884b87e19cc87f77714c785a3c552e01da59345a52d1ee698e03ee222b65dcd8dc2fa2b31ad99fb3dbf351b6775d6dded892de15dec53e64b5074a674bffe7a4261cd44fb0d031ac1a0317c9423b1ce2448f6272afd6dbbdc710d64571a97bcd93b186b834f18da8a9f6555d95c236f05f9c0e599288a4c75e2e1514cc7d495c14180b6db1b067a6b078b11dcfbf03a0ebe5fbdea031872b3d0ff46505877c02d075a4df927581bda89bc5005c7047a23e3f5907c4f54d7f9749fdfd52b42f437f5b732589032d27b5e6de1c5ccc386e65723598234d541c895610f3b4c5762b92db80d788ce107e2e79ab6ae5c9b834e56aec439dc037104bb03fc7dd684292052d3af75493467bd9da94bd726db54adc82c3bf2e091af2e67fdb6439010cab352a760fe0acab227649c7a67a40dd9a492d08441c3ad9d2cafef9a53dc33ae0a39505b4d3851b10bba74c606704c4, 0x1e89198c84670ca72d5b0d51138af51bfb3c00a691c51bfb7aec1408807fcc7045cd68615c6fe183f98ecc7ced67247090c981be277c58a8ef8dfd43d9dd519eafb073b75da1b19927e4c353eb0592968bd973426f0f54b1ed03fb363af814a6bf4d7c30baf04deadc6001bb7efabdb955d2a2d4e74a73cc845764fed76e87614eaff9203458e4a5a0cf69b1dbbbb43e631ef5f6f242579a6b86770b5c3f358513e1acb2a5b36492dfadce71a77b234418aae404030c5ed83a20f0371aa74d26af2e20a890d03a1e4c97408070245]

def g14_1 : List Nat := [0x36dfb366187c6991019fbedffffffffffe7d024ffcf39eacf7328b4a519c8a435cc454d6000068, 0x7462709225b007d5f114da57780e99893654047d9753cbfc843bb78bf76c802d5b44e462cbc4969546b4eaba3c7230280000e6, 0xb32a457881d381d94042af43d777d5f425f264fcf425157d293ae2e5de5cb3aac7f7d94580345c1278e6052e982016631d6e1946bc13c0a68d0e03b47e86264075bef9e8c964a2487f9f0996d77b84e26b865ad20e6860d9d496a76dc1a5584fcc2c4816388741f5f8f08469bf95fde990c27b412205e4a59bb2a384759d80ff94539cf6ac92040213d131155a595164b959591a6284e03d4a6e290440c45fa5681fbe6e2cfc7c51326af5eedda7e195a79a3875556f2321d61d296c8922170b4b062adc8b17df683f0afbe95b535f11b92c6057765e9286eb63d1a4bedb433a0400474, 0x893f3a9ddd42b5d066ca7a761e1091cdbf1221ba89a85d8525ba5857076ce924d17c2c4829a43cce92da1f8342c62bd1fc100dbc4e741fce457cc289889ee9255a12c847b2ea83c89375508ad07a958001d5, 0xbff22a68f18ec7c5c548f00459620f7f44e5a1e7c3d774d8bedd38478c10ac3e08f8000c4, 0xebb6f75a3591cf7ad6cbf9ea1181e9fc25777154104338c787ec448b1936b08eca85ef00ea1127d033af661845d07f91154bd94c0f762089444dad35c88169d9349b0695efd9fc17a8ecaca52381e74c3cb3ae561d9b887dfc0e5874f383f04cfcd79ffce95ecde12a2a001c5, 0x37bc995513f274bfc66828d13f5ba0263ba41a016ee0cb3fac326d7040a6db5d2cb2e17457e526ef0573f5b157bc122ac76958a70b015865eb7a3a5e8e397e9d45dbe7f69cd69d71d62f63ded19e3cf20f7ecf14b9315bba537738228f4d6b8099336a6ecfd2a6c20244, 0x18d137b0dd8db7dbc97c810e140f4a569b4c3605bb98b834b98d15022af43a12cff56f8300b6, 0x89a11b13524567ae1375f7d348b727f3af970da2a488e87d13a00e0087, 0x1a81fb4b8c003604d3e3adb77cabc76244601f873b4535cc3ec2480bbb4d07c11245c3c735570300c6, 0x51af2982795d19188c89dd435d3498774a01220f5d3f5d4b300ff913a00e0097, 0x1d4e9f65f364310fec8ce638e171ab216eec35a2ad230a68a4e15887e68d07542fb875bd90cd9d8ffd50a7b850ad1e1dd3e98a78ed8c15ae8a9f08dc49560adb78988800166, 0x4a32b7978fc744da6d870f29854ec0a31601991d519dac1f63a3668eb7e25eeff8c392c6ce6e1b0bd1cc88d25726d61cc247ea692fe3ff0eca00135, 0xb43a95f740bb5ecdaa99c825f1bffe886cb4ebf807217f9c3f0092, 0x617f129d92f06e514ad7af06f1914f96ec740df5571a5b61f9a60c6f49894075000b4, 0x9b2d491b87e38b998a41075e57dcc237d69a7153fa73be5f18be71a1d19e1616505bb8767e1c02852fc67d2c8cb4f9faa865b6a9acc8f7502f1e228d5df328400156, 0x2e8f511868281af14c0fc5156be35cdcba80ac423e86f41fb1337ed621ce979730474ab2375bd66605f7411f39c16935a10e05a9dfbd4416038f1cb964ccf4c73db8931f213c15179a36ed16406588769c13a9381650fa0628cb292b8f84eb2e2709e1851dff9386815f11335c63d198a0cba33d9f4a2029d589bade8e7ec598b6bb358d7fcc06200324, 0x486079f32a558e6452c8917bc11e74b14e7978341a0adba7ee2fbbfc48f0b07dd8ac6a52da4da90576892baac9583b065cbf63f07d07ece8db20acbb1e9db92a61b68c030176, 0x258447313ab04cd4aaf9dd5cea3601fa986988b3f7f82a48ce55f3ce404066eb0101cc4000b6, 0x616816a45f2bb514e5ff2924b84ca2beeaf772e1ec59cff91addc8cfdec908a40b2fae9ef887305688c9aa9ff812da9244f419ab7094c7f0ec385fa63f92024accccec800185, 0x94368e80d00929da327a6ba9a76f8a51fff82ef7a462b32b1533708fedd69fb4a1b57ed496be8a5920a5bdb664300e6, 0x57139494874afeddd2aa2d41e7b17867c7436eb60c4aca6ad620d2e0549d7b55f3fe89d00e00b6]

def g15_1 : List Nat := [0x9ca5a783f7ee045ada994a37884f02d9b373ce512055c62a82cc0ec55fd000087]

theorem s1_1 (a c : ℕ) (h : exts TR1 Tb_1 1 L2_1 L1_1 c1_1 a c = true) : Rng (Done TR1 Tb_1 1 L2_1) L1_1 a (a + c) := exts_done h
theorem s2_1 (a c : ℕ) (h : exts TR1 Tb_1 2 L3_1 L2_1 c2_1 a c = true) : Rng (Done TR1 Tb_1 2 L3_1) L2_1 a (a + c) := exts_done h
theorem s3_1 (a c : ℕ) (h : exts TR1 Tb_1 3 L4_1 L3_1 c3_1 a c = true) : Rng (Done TR1 Tb_1 3 L4_1) L3_1 a (a + c) := exts_done h
theorem s4_1 (a c : ℕ) (h : exts TR1 Tb_1 4 L5_1 L4_1 c4_1 a c = true) : Rng (Done TR1 Tb_1 4 L5_1) L4_1 a (a + c) := exts_done h
theorem s5_1 (a c : ℕ) (h : exts TR1 Tb_1 5 L6_1 L5_1 c5_1 a c = true) : Rng (Done TR1 Tb_1 5 L6_1) L5_1 a (a + c) := exts_done h
theorem s6_1 (a c : ℕ) (h : exts TR1 Tb_1 6 L7_1 L6_1 c6_1 a c = true) : Rng (Done TR1 Tb_1 6 L7_1) L6_1 a (a + c) := exts_done h
theorem s7_1 (a c : ℕ) (h : exts TR1 Tb_1 7 L8_1 L7_1 c7_1 a c = true) : Rng (Done TR1 Tb_1 7 L8_1) L7_1 a (a + c) := exts_done h
theorem s8_1 (a c : ℕ) (h : exts TR1 Tb_1 8 L9_1 L8_1 c8_1 a c = true) : Rng (Done TR1 Tb_1 8 L9_1) L8_1 a (a + c) := exts_done h
theorem s9_1 (a c : ℕ) (h : exts TR1 Tb_1 9 L10_1 L9_1 c9_1 a c = true) : Rng (Done TR1 Tb_1 9 L10_1) L9_1 a (a + c) := exts_done h
theorem s10_1 (a c : ℕ) (h : exts TR1 Tb_1 10 L11_1 L10_1 c10_1 a c = true) : Rng (Done TR1 Tb_1 10 L11_1) L10_1 a (a + c) := exts_done h
theorem s11_1 (a c : ℕ) (h : exts TR1 Tb_1 11 L12_1 L11_1 c11_1 a c = true) : Rng (Done TR1 Tb_1 11 L12_1) L11_1 a (a + c) := exts_done h
theorem s12_1 (a c : ℕ) (h : exts TR1 Tb_1 12 L13_1 L12_1 c12_1 a c = true) : Rng (Done TR1 Tb_1 12 L13_1) L12_1 a (a + c) := exts_done h
theorem s13_1 (a c : ℕ) (h : exts TR1 Tb_1 13 L14_1 L13_1 c13_1 a c = true) : Rng (Done TR1 Tb_1 13 L14_1) L13_1 a (a + c) := exts_done h
theorem s14_1 (a c : ℕ) (h : exts TR1 Tb_1 14 L15_1 L14_1 c14_1 a c = true) : Rng (Done TR1 Tb_1 14 L15_1) L14_1 a (a + c) := exts_done h
theorem s15_1 (a c : ℕ) (h : exts TR1 Tb_1 15 L16_1 L15_1 c15_1 a c = true) : Rng (Done TR1 Tb_1 15 L16_1) L15_1 a (a + c) := exts_done h
theorem t12_1 (a c : ℕ) (h : segR TR1 Tb_1 12 6 L12_1 g12_1 a c = true) : Rng (NoCfg TR1 12 6) L12_1 a (a + c) := segR_sound symTR_TR1 (by norm_num) (by norm_num) h
theorem t13_1 (a c : ℕ) (h : segR TR1 Tb_1 13 5 L13_1 g13_1 a c = true) : Rng (NoCfg TR1 13 5) L13_1 a (a + c) := segR_sound symTR_TR1 (by norm_num) (by norm_num) h
theorem t14_1 (a c : ℕ) (h : segR TR1 Tb_1 14 4 L14_1 g14_1 a c = true) : Rng (NoCfg TR1 14 4) L14_1 a (a + c) := segR_sound symTR_TR1 (by norm_num) (by norm_num) h
theorem t15_1 (a c : ℕ) (h : segR TR1 Tb_1 15 3 L15_1 g15_1 a c = true) : Rng (NoCfg TR1 15 3) L15_1 a (a + c) := segR_sound symTR_TR1 (by norm_num) (by norm_num) h
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem checked_1 :
    Cov TR1 12 L12_1 ∧
    (Cov TR1 12 L12_1 → Cov TR1 13 L13_1) ∧
    (Cov TR1 13 L13_1 → Cov TR1 14 L14_1) ∧
    (Cov TR1 14 L14_1 → Cov TR1 15 L15_1) ∧
    (Cov TR1 15 L15_1 → Cov TR1 16 L16_1) ∧
    (∀ M ∈ L12_1, NoCfg TR1 12 6 M) ∧
    (∀ M ∈ L13_1, NoCfg TR1 13 5 M) ∧
    (∀ M ∈ L14_1, NoCfg TR1 14 4 M) ∧
    (∀ M ∈ L15_1, NoCfg TR1 15 3 M) :=
  ⟨(cov_step symTR_TR1 (by norm_num) (by decide +kernel : L11_1.length = 46) ((s11_1 0 23 (by decide +kernel)).trans
    (s11_1 23 23 (by decide +kernel)))
    (cov_step symTR_TR1 (by norm_num) (by decide +kernel : L10_1.length = 25) (s10_1 0 25 (by decide +kernel))
    (cov_step symTR_TR1 (by norm_num) (by decide +kernel : L9_1.length = 14) (s9_1 0 14 (by decide +kernel))
    (cov_step symTR_TR1 (by norm_num) (by decide +kernel : L8_1.length = 9) (s8_1 0 9 (by decide +kernel))
    (cov_step symTR_TR1 (by norm_num) (by decide +kernel : L7_1.length = 6) (s7_1 0 6 (by decide +kernel))
    (cov_step symTR_TR1 (by norm_num) (by decide +kernel : L6_1.length = 4) (s6_1 0 4 (by decide +kernel))
    (cov_step symTR_TR1 (by norm_num) (by decide +kernel : L5_1.length = 3) (s5_1 0 3 (by decide +kernel))
    (cov_step symTR_TR1 (by norm_num) (by decide +kernel : L4_1.length = 2) (s4_1 0 2 (by decide +kernel))
    (cov_step symTR_TR1 (by norm_num) (by decide +kernel : L3_1.length = 1) (s3_1 0 1 (by decide +kernel))
    (cov_step symTR_TR1 (by norm_num) (by decide +kernel : L2_1.length = 1) (s2_1 0 1 (by decide +kernel))
    (cov_step symTR_TR1 (by norm_num) (by decide +kernel : L1_1.length = 1) (s1_1 0 1 (by decide +kernel))
    (cov_one)))))))))))),
  fun h => cov_step symTR_TR1 (by norm_num) (by decide +kernel : L12_1.length = 72) ((s12_1 0 20 (by decide +kernel)).trans
    ((s12_1 20 20 (by decide +kernel)).trans
    ((s12_1 40 20 (by decide +kernel)).trans
    (s12_1 60 12 (by decide +kernel))))) h,
  fun h => cov_step symTR_TR1 (by norm_num) (by decide +kernel : L13_1.length = 64) ((s13_1 0 20 (by decide +kernel)).trans
    ((s13_1 20 20 (by decide +kernel)).trans
    ((s13_1 40 20 (by decide +kernel)).trans
    (s13_1 60 4 (by decide +kernel))))) h,
  fun h => cov_step symTR_TR1 (by norm_num) (by decide +kernel : L14_1.length = 22) (s14_1 0 22 (by decide +kernel)) h,
  fun h => cov_step symTR_TR1 (by norm_num) (by decide +kernel : L15_1.length = 1) (s15_1 0 1 (by decide +kernel)) h,
  Rng.mem ((t12_1 0 10 (by decide +kernel)).trans
    ((t12_1 10 8 (by decide +kernel)).trans
    ((t12_1 18 7 (by decide +kernel)).trans
    ((t12_1 25 1 (by decide +kernel)).trans
    ((t12_1 26 1 (by decide +kernel)).trans
    ((t12_1 27 1 (by decide +kernel)).trans
    ((t12_1 28 10 (by decide +kernel)).trans
    ((t12_1 38 10 (by decide +kernel)).trans
    ((t12_1 48 10 (by decide +kernel)).trans
    ((t12_1 58 5 (by decide +kernel)).trans
    ((t12_1 63 2 (by decide +kernel)).trans
    ((t12_1 65 1 (by decide +kernel)).trans
    ((t12_1 66 3 (by decide +kernel)).trans
    ((t12_1 69 2 (by decide +kernel)).trans
    (t12_1 71 1 (by decide +kernel)))))))))))))))) (by decide +kernel),
  Rng.mem ((t13_1 0 6 (by decide +kernel)).trans
    ((t13_1 6 8 (by decide +kernel)).trans
    ((t13_1 14 1 (by decide +kernel)).trans
    ((t13_1 15 10 (by decide +kernel)).trans
    ((t13_1 25 10 (by decide +kernel)).trans
    ((t13_1 35 10 (by decide +kernel)).trans
    ((t13_1 45 10 (by decide +kernel)).trans
    (t13_1 55 9 (by decide +kernel))))))))) (by decide +kernel),
  Rng.mem ((t14_1 0 10 (by decide +kernel)).trans
    ((t14_1 10 10 (by decide +kernel)).trans
    (t14_1 20 2 (by decide +kernel)))) (by decide +kernel),
  Rng.mem (t15_1 0 1 (by decide +kernel)) (by decide +kernel)⟩

end OpenTarget

open OpenTarget in
private theorem small_independence : ∀ C : SimpleGraph (Fin 19), Maximal (fun D : SimpleGraph (Fin 19) => D.CliqueFree 3) C → (∀ S : Finset (Fin 19), C.IsIndepSet (S : Set (Fin 19)) → S.card ≤ 7) → Fits m1Val C := by
  intro C hmax ha
  by_contra ho
  have hC := hmax.prop
  have hm := mtf_common_nbr hmax
  have h7 := deg_le_seven hC ha
  obtain ⟨v, -, hv⟩ := Finset.exists_min_image Finset.univ (fun v => C.degree v) ⟨0, Finset.mem_univ _⟩
  replace hv : ∀ w, C.degree v ≤ C.degree w := fun w => hv w (Finset.mem_univ _)
  have hc := nonN_card C v
  have h6 := parity h7 hv
  obtain ⟨c12, c13, c14, c15, c16, g12, g13, g14, g15⟩ := checked_1
  replace c13 := c13 c12; replace c14 := c14 c13; replace c15 := c15 c14; replace c16 := c16 c15
  by_cases hd : C.degree v ≤ 2
  · obtain ⟨W, hW, hWc⟩ := Finset.exists_subset_card_eq (show 16 ≤ (nonN C v).card by omega)
    obtain ⟨M, hM, -⟩ := goal_of tr1_spec hC ha ho c16 hW hWc
    rw [List.eq_nil_of_length_eq_zero (show L16_1.length = 0 by rw [L16_1, nfN_eq]; rfl)] at hM
    simp at hM
  obtain h | h | h | h : C.degree v = 6 ∨ C.degree v = 5 ∨ C.degree v = 4 ∨ C.degree v = 3 := by omega
  · obtain ⟨M, hM, f, hf⟩ := fit_of (show (nonN C v).card = 12 by omega) (goal_of tr1_spec hC ha ho c12 subset_rfl (by omega))
    exact ho (occ_of_noCfg tr1_spec hC hm h7 ha hv h (g12 M hM) hf)
  · obtain ⟨M, hM, f, hf⟩ := fit_of (show (nonN C v).card = 13 by omega) (goal_of tr1_spec hC ha ho c13 subset_rfl (by omega))
    exact ho (occ_of_noCfg tr1_spec hC hm h7 ha hv h (g13 M hM) hf)
  · obtain ⟨M, hM, f, hf⟩ := fit_of (show (nonN C v).card = 14 by omega) (goal_of tr1_spec hC ha ho c14 subset_rfl (by omega))
    exact ho (occ_of_noCfg tr1_spec hC hm h7 ha hv h (g14 M hM) hf)
  · obtain ⟨M, hM, f, hf⟩ := fit_of (show (nonN C v).card = 15 by omega) (goal_of tr1_spec hC ha ho c15 subset_rfl (by omega))
    exact ho (occ_of_noCfg tr1_spec hC hm h7 ha hv h (g15 M hM) hf)
end UnrestrictedTen

open UnrestrictedTen SimpleGraph Finset

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R3_H2_R1_H3_R1.H3 := by
  classical
  intro C ht
  let fam : Set (SimpleGraph (Fin 19)) := {D | D.CliqueFree 3}
  obtain ⟨D,hCD,hmax⟩ := fam.toFinite.exists_le_maximal (show C ∈ fam from ht)
  have found : Fits m1Val D := by
    by_cases big : ∃ S : Finset (Fin 19), 9 ≤ S.card ∧ D.IsIndepSet (S : Set _)
    · obtain ⟨S,hs,hi⟩ := big
      exact large (n:=10) (m:=72057645653176374) 0 (by decide) D hmax.prop S (by omega) hi
    by_cases eight : ∃ S : Finset (Fin 19), S.card = 8 ∧ D.IsIndepSet (S : Set _)
    · obtain ⟨S,hs,hi⟩ := eight
      exact fits_m1_of_indep_eight D hmax.prop S hs hi (fun I hI hi => big ⟨I,hI.ge,hi⟩)
    apply small_independence D hmax
    intro S hi
    have h₁ : ¬ 9 ≤ S.card := fun h => big ⟨S,h,hi⟩
    have h₂ : S.card ≠ 8 := fun h => eight ⟨S,h,hi⟩
    omega
  obtain ⟨f,hf⟩ := found
  exact ⟨f, fun i j hij hbit hadj => hf i j hij hbit (hCD hadj)⟩
