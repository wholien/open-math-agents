/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve/open-math-agents).
-/
import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @wholien, converting the independence-nine argument to complement containment.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1182.erdos_1182.variants.small_values.R2.H2.R2.H3.R1.H4.R1.lean
section
namespace Erdos1182M1Alpha9

open SimpleGraph
open scoped Classical

private lemma no_common {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3) {x y z : Fin 21}
    (hx : C.Adj x z) (hy : C.Adj y z) : ¬ C.Adj x y := fun h =>
  hC {x, y, z} (is3Clique_triple_iff.mpr ⟨h, hx, hy⟩)

private lemma m1_mask_eq : ∀ i j : Fin 11, i < j →
    (9444734656926049394710 : ℕ).testBit (i.val * 11 + j.val) = false →
    (i.val, j.val) ∉ ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6),
      (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)] : List (ℕ × ℕ)) := by
  decide

private lemma embed_from_pair {C : SimpleGraph (Fin 21)} {I : Finset (Fin 21)}
    (hI : C.IsIndepSet (I : Set (Fin 21)))
    {x y : Fin 21} {ru rv : Fin 11}
    (hexy : C.Adj x y → (min ru.val rv.val, max ru.val rv.val) ∈
      ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6),
        (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)] : List (ℕ × ℕ)))
    {g : Fin 11 → Fin 21}
    (hgu : g ru = x) (hgv : g rv = y)
    (hgI : ∀ r : Fin 11, r ≠ ru → r ≠ rv → g r ∈ I)
    (hginj : Function.Injective g)
    (hax : ∀ r : Fin 11, r ≠ ru → r ≠ rv → C.Adj x (g r) →
      (min ru.val r.val, max ru.val r.val) ∈
        ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6),
          (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)] : List (ℕ × ℕ)))
    (hay : ∀ r : Fin 11, r ≠ ru → r ≠ rv → C.Adj y (g r) →
      (min rv.val r.val, max rv.val r.val) ∈
        ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6),
          (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)] : List (ℕ × ℕ))) :
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) → (i.val, j.val) ∈
      ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6),
        (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)] : List (ℕ × ℕ)) := by
  refine ⟨⟨g, hginj⟩, fun i j hij hadj => ?_⟩
  dsimp only [Function.Embedding.coeFn_mk] at hadj
  have hmin : min i.val j.val = i.val := min_eq_left hij.le
  have hmax : max i.val j.val = j.val := max_eq_right hij.le
  by_cases hi_u : i = ru
  · subst hi_u
    by_cases hj_v : j = rv
    · subst hj_v
      rw [hgu, hgv] at hadj
      have := hexy hadj
      rwa [hmin, hmax] at this
    · rw [hgu] at hadj
      have := hax j hij.ne' hj_v hadj
      rwa [hmin, hmax] at this
  · by_cases hi_v : i = rv
    · subst hi_v
      by_cases hj_u : j = ru
      · subst hj_u
        rw [hgv, hgu] at hadj
        have := hexy hadj.symm
        rwa [min_comm, max_comm, hmin, hmax] at this
      · rw [hgv] at hadj
        have := hay j hj_u hij.ne' hadj
        rwa [hmin, hmax] at this
    · by_cases hj_u : j = ru
      · subst hj_u
        rw [hgu] at hadj
        have := hax i hi_u hi_v hadj.symm
        rwa [min_comm, max_comm, hmin, hmax] at this
      · by_cases hj_v : j = rv
        · subst hj_v
          rw [hgv] at hadj
          have := hay i hi_u hi_v hadj.symm
          rwa [min_comm, max_comm, hmin, hmax] at this
        · exact absurd hadj (hI (hgI i hi_u hi_v) (hgI j hj_u hj_v) (fun h => hij.ne (hginj h)))

private lemma build_g {I : Finset (Fin 21)} {x y : Fin 21} (hx : x ∉ I) (hy : y ∉ I) (hxy : x ≠ y)
    {ru rv : Fin 11} (hruv : ru ≠ rv)
    (roles : Fin 9 → Fin 11) (hroles_inj : Function.Injective roles)
    (hroles_ne : ∀ k : Fin 9, roles k ≠ ru ∧ roles k ≠ rv)
    (vals : Fin 9 → Fin 21) (hvals_inj : Function.Injective vals)
    (hvals_I : ∀ k : Fin 9, vals k ∈ I) :
    ∃ g : Fin 11 → Fin 21, g ru = x ∧ g rv = y ∧ Function.Injective g ∧
      (∀ k : Fin 9, g (roles k) = vals k) ∧
      (∀ r : Fin 11, r ≠ ru → r ≠ rv → ∃ k : Fin 9, roles k = r) := by
  have hsurj : ∀ r : Fin 11, r ≠ ru → r ≠ rv → ∃ k : Fin 9, roles k = r := by
    have himg : (Finset.univ.image roles) = (Finset.univ \ {ru, rv} : Finset (Fin 11)) := by
      refine Finset.eq_of_subset_of_card_le (fun r hr => ?_) ?_
      · obtain ⟨k, _, rfl⟩ := Finset.mem_image.mp hr
        simp [(hroles_ne k).1, (hroles_ne k).2]
      · rw [Finset.card_image_of_injective _ hroles_inj, Finset.card_sdiff_of_subset (by simp),
            Finset.card_pair hruv]
        simp
    intro r hru hrv
    have hr : r ∈ (Finset.univ.image roles) := by rw [himg]; simp [hru, hrv]
    obtain ⟨k, _, hk⟩ := Finset.mem_image.mp hr
    exact ⟨k, hk⟩
  let g : Fin 11 → Fin 21 := fun r =>
    if r = ru then x
    else if r = rv then y
    else if h : ∃ k : Fin 9, roles k = r then vals h.choose else x
  have hgu : g ru = x := by simp [g]
  have hgv : g rv = y := by simp [g, hruv.symm]
  have hgk : ∀ k : Fin 9, g (roles k) = vals k := by
    intro k
    have h1 := (hroles_ne k).1
    have h2 := (hroles_ne k).2
    have hex : ∃ j : Fin 9, roles j = roles k := ⟨k, rfl⟩
    simp only [g, if_neg h1, if_neg h2, dif_pos hex]
    exact congrArg vals (hroles_inj hex.choose_spec)
  have hginj : Function.Injective g := by
    intro a b hab
    by_cases hau : a = ru
    · by_cases hbu : b = ru
      · exact hau.trans hbu.symm
      · by_cases hbv : b = rv
        · rw [hau, hbv, hgu, hgv] at hab; exact absurd hab hxy
        · obtain ⟨k, rfl⟩ := hsurj b hbu hbv
          rw [hau, hgu, hgk] at hab; exact absurd (hab ▸ hvals_I k) hx
    · by_cases hav : a = rv
      · by_cases hbu : b = ru
        · rw [hav, hbu, hgv, hgu] at hab; exact absurd hab.symm hxy
        · by_cases hbv : b = rv
          · exact hav.trans hbv.symm
          · obtain ⟨k, rfl⟩ := hsurj b hbu hbv
            rw [hav, hgv, hgk] at hab; exact absurd (hab ▸ hvals_I k) hy
      · obtain ⟨ka, rfl⟩ := hsurj a hau hav
        by_cases hbu : b = ru
        · rw [hbu, hgk, hgu] at hab; exact absurd (hab.symm ▸ hvals_I ka) hx
        · by_cases hbv : b = rv
          · rw [hbv, hgk, hgv] at hab; exact absurd (hab.symm ▸ hvals_I ka) hy
          · obtain ⟨kb, rfl⟩ := hsurj b hbu hbv
            rw [hgk, hgk] at hab
            exact congrArg roles (hvals_inj hab)
  exact ⟨g, hgu, hgv, hginj, hgk, hsurj⟩

private lemma partition4_enum {I A B C D : Finset (Fin 21)} (hI : I.card = 9)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hAD : Disjoint A D)
    (hBC : Disjoint B C) (hBD : Disjoint B D) (hCD : Disjoint C D)
    (hU : A ∪ B ∪ C ∪ D = I) :
    ∃ vals : Fin 9 → Fin 21, Function.Injective vals ∧ (∀ k, vals k ∈ I) ∧
      (∀ k : Fin 9, vals k ∈ A ↔ k.val < A.card) ∧
      (∀ k : Fin 9, vals k ∈ B ↔ A.card ≤ k.val ∧ k.val < A.card + B.card) ∧
      (∀ k : Fin 9, vals k ∈ C ↔ A.card + B.card ≤ k.val ∧ k.val < A.card + B.card + C.card) := by
  let L := A.toList ++ B.toList ++ C.toList ++ D.toList
  have hdisj_AB_C : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have hdisj_ABC_D : Disjoint (A ∪ B ∪ C) D :=
    Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hAD, hBD⟩, hCD⟩
  have hcard : A.card + B.card + C.card + D.card = 9 := by
    rw [← Finset.card_union_of_disjoint hAB, ← Finset.card_union_of_disjoint hdisj_AB_C,
        ← Finset.card_union_of_disjoint hdisj_ABC_D, hU, hI]
  have hlen : L.length = 9 := by
    simp only [L, List.length_append, Finset.length_toList]; exact hcard
  have hnod : L.Nodup := by
    have hnd : ∀ {S T : Finset (Fin 21)}, Disjoint S T → (S.toList ++ T.toList).Nodup := fun h =>
      List.nodup_append.mpr ⟨Finset.nodup_toList _, Finset.nodup_toList _, fun x hx y hy he =>
        Finset.disjoint_left.mp h (Finset.mem_toList.mp hx) (he ▸ Finset.mem_toList.mp hy)⟩
    refine List.nodup_append.mpr ⟨List.nodup_append.mpr ⟨hnd hAB, Finset.nodup_toList _, ?_⟩, Finset.nodup_toList _, ?_⟩
    · intro x hx y hy he
      rw [List.mem_append, Finset.mem_toList, Finset.mem_toList] at hx
      exact Finset.disjoint_left.mp hdisj_AB_C (Finset.mem_union.mpr hx) (he ▸ Finset.mem_toList.mp hy)
    · intro x hx y hy he
      simp only [List.mem_append, Finset.mem_toList] at hx
      have hx' : x ∈ A ∪ B ∪ C := by simp only [Finset.mem_union]; tauto
      exact Finset.disjoint_left.mp hdisj_ABC_D hx' (he ▸ Finset.mem_toList.mp hy)
  let vals : Fin 9 → Fin 21 := fun k => L[k.val]'(by rw [hlen]; exact k.isLt)
  have hinj : Function.Injective vals := fun i j h =>
    Fin.ext ((List.Nodup.getElem_inj_iff hnod).mp h)
  have hmemI : ∀ k : Fin 9, vals k ∈ I := by
    intro k
    have hm : vals k ∈ L := List.getElem_mem _
    simp only [L, List.mem_append, Finset.mem_toList] at hm
    rw [← hU]; simp only [Finset.mem_union]; tauto
  have hA : ∀ k : Fin 9, vals k ∈ A ↔ k.val < A.card := by
    intro k
    have hL1 : L = A.toList ++ (B.toList ++ C.toList ++ D.toList) := by simp [L, List.append_assoc]
    constructor
    · intro h
      by_contra hge
      have hge' : A.toList.length ≤ k.val := by rw [Finset.length_toList]; omega
      have hmem : L[k.val]'(by rw [hlen]; exact k.isLt) ∈ B.toList ++ C.toList ++ D.toList := by
        have e : L[k.val]'(by rw [hlen]; exact k.isLt) =
            (A.toList ++ (B.toList ++ C.toList ++ D.toList))[k.val]'(by rw [← hL1, hlen]; exact k.isLt) := by
          congr 1
        rw [e, List.getElem_append_right hge']
        exact List.getElem_mem _
      simp only [List.mem_append, Finset.mem_toList] at hmem
      rcases hmem with (hb | hc) | hd
      · exact Finset.disjoint_left.mp hAB h hb
      · exact Finset.disjoint_left.mp hAC h hc
      · exact Finset.disjoint_left.mp hAD h hd
    · intro hlt
      have hlt' : k.val < A.toList.length := by rw [Finset.length_toList]; exact hlt
      have e : vals k = A.toList[k.val]'hlt' := by
        simp only [vals]
        have e1 : L[k.val]'(by rw [hlen]; exact k.isLt) =
            (A.toList ++ (B.toList ++ C.toList ++ D.toList))[k.val]'(by rw [← hL1, hlen]; exact k.isLt) := by
          congr 1
        rw [e1, List.getElem_append_left hlt']
      rw [e, ← Finset.mem_toList]
      exact List.getElem_mem _
  have hB : ∀ k : Fin 9, vals k ∈ B ↔ A.card ≤ k.val ∧ k.val < A.card + B.card := by
    intro k
    have hL2 : L = (A.toList ++ B.toList) ++ (C.toList ++ D.toList) := by simp [L, List.append_assoc]
    constructor
    · intro h
      have hna : vals k ∉ A := Finset.disjoint_right.mp hAB h
      have h1 : A.card ≤ k.val := Nat.not_lt.mp fun hlt => hna ((hA k).mpr hlt)
      refine ⟨h1, ?_⟩
      by_contra hge
      have hge' : (A.toList ++ B.toList).length ≤ k.val := by
        simp only [List.length_append, Finset.length_toList]; omega
      have hmem : vals k ∈ C.toList ++ D.toList := by
        simp only [vals]
        have e1 : L[k.val]'(by rw [hlen]; exact k.isLt) =
            ((A.toList ++ B.toList) ++ (C.toList ++ D.toList))[k.val]'(by rw [← hL2, hlen]; exact k.isLt) := by
          congr 1
        rw [e1, List.getElem_append_right hge']
        exact List.getElem_mem _
      simp only [List.mem_append, Finset.mem_toList] at hmem
      rcases hmem with hc | hd
      · exact Finset.disjoint_left.mp hBC h hc
      · exact Finset.disjoint_left.mp hBD h hd
    · rintro ⟨h1, h2⟩
      have hlt' : k.val < (A.toList ++ B.toList).length := by
        simp only [List.length_append, Finset.length_toList]; exact h2
      have hge' : A.toList.length ≤ k.val := by rw [Finset.length_toList]; exact h1
      have hmem : vals k ∈ B.toList := by
        simp only [vals]
        have e1 : L[k.val]'(by rw [hlen]; exact k.isLt) =
            ((A.toList ++ B.toList) ++ (C.toList ++ D.toList))[k.val]'(by rw [← hL2, hlen]; exact k.isLt) := by
          congr 1
        rw [e1, List.getElem_append_left hlt', List.getElem_append_right hge']
        exact List.getElem_mem _
      exact Finset.mem_toList.mp hmem
  have hC : ∀ k : Fin 9, vals k ∈ C ↔ A.card + B.card ≤ k.val ∧ k.val < A.card + B.card + C.card := by
    intro k
    constructor
    · intro h
      have hna : vals k ∉ A := Finset.disjoint_right.mp hAC h
      have hnb : vals k ∉ B := Finset.disjoint_right.mp hBC h
      have h1 : A.card + B.card ≤ k.val := by
        have ha' := (hA k).not.mp hna
        have hb' := (hB k).not.mp hnb
        omega
      refine ⟨h1, ?_⟩
      by_contra hge
      have hge' : (A.toList ++ B.toList ++ C.toList).length ≤ k.val := by
        simp only [List.length_append, Finset.length_toList]; omega
      have hmem : vals k ∈ D.toList := by
        simp only [vals, L]
        rw [List.getElem_append_right hge']
        exact List.getElem_mem _
      exact Finset.disjoint_left.mp hCD h (Finset.mem_toList.mp hmem)
    · rintro ⟨h1, h2⟩
      have hlt' : k.val < (A.toList ++ B.toList ++ C.toList).length := by
        simp only [List.length_append, Finset.length_toList]; exact h2
      have hge' : (A.toList ++ B.toList).length ≤ k.val := by
        simp only [List.length_append, Finset.length_toList]; exact h1
      have hmem : vals k ∈ C.toList := by
        simp only [vals, L]
        rw [List.getElem_append_left hlt', List.getElem_append_right hge']
        exact List.getElem_mem _
      exact Finset.mem_toList.mp hmem
  exact ⟨vals, hinj, hmemI, hA, hB, hC⟩

private lemma pair_union_le6 {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3)
    {I : Finset (Fin 21)} (hIc : I.card = 9) (hI : C.IsIndepSet (I : Set (Fin 21)))
    {x y : Fin 21} (hx : x ∉ I) (hy : y ∉ I) (hxy : x ≠ y)
    (hdx : (I.filter (C.Adj x)).card ≤ 4) (hdy : (I.filter (C.Adj y)).card ≤ 4)
    (hu6 : (I.filter (C.Adj x) ∪ I.filter (C.Adj y)).card ≤ 6) :
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) → (i.val, j.val) ∈
      ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6),
        (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)] : List (ℕ × ℕ)) := by
  let P := I.filter (C.Adj x)
  let Q := I.filter (C.Adj y)
  have hPcard : P.card ≤ 4 := hdx
  have hQcard : Q.card ≤ 4 := hdy
  have hPQ6 : (P ∪ Q).card ≤ 6 := hu6
  have hPI : P ⊆ I := Finset.filter_subset _ _
  have hQI : Q ⊆ I := Finset.filter_subset _ _
  have hPQc := Finset.card_union_add_card_inter P Q
  by_cases hadj : C.Adj x y
  · have hdisj : Disjoint P Q := Finset.disjoint_left.mpr fun z hz1 hz2 =>
      no_common hC (Finset.mem_filter.mp hz1).2 (Finset.mem_filter.mp hz2).2 hadj
    have hsum : P.card + Q.card ≤ 6 := by
      have := Finset.card_union_of_disjoint hdisj; omega
    have go_adj : ∀ {x y : Fin 21}, x ∉ I → y ∉ I → x ≠ y → C.Adj x y →
        (I.filter (C.Adj x)).card ≤ 3 → (I.filter (C.Adj y)).card ≤ 4 →
        (I.filter (C.Adj x)).card + (I.filter (C.Adj y)).card ≤ 6 →
        ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) → (i.val, j.val) ∈
          ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6),
            (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)] : List (ℕ × ℕ)) := by
      intro x y hx hy hxy hxy_adj hpx hqy hsum
      let Px := I.filter (C.Adj x)
      let Qy := I.filter (C.Adj y)
      have hPxc : Px.card ≤ 3 := hpx
      have hQyc : Qy.card ≤ 4 := hqy
      have hPQsum : Px.card + Qy.card ≤ 6 := hsum
      have hPxI : Px ⊆ I := Finset.filter_subset _ _
      have hQyI : Qy ⊆ I := Finset.filter_subset _ _
      have hdj : Disjoint Px Qy := Finset.disjoint_left.mpr fun z h1 h2 =>
        no_common hC (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h2).2 hxy_adj
      let Rest := I \ (Px ∪ Qy)
      have hRestc : Rest.card = 9 - (Px.card + Qy.card) := by
        rw [Finset.card_sdiff_of_subset (Finset.union_subset hPxI hQyI), Finset.card_union_of_disjoint hdj, hIc]
      let pad : ℕ := if Qy.card ≤ 3 then 3 - Px.card else 2 - Px.card
      have hpad_le : pad ≤ Rest.card := by dsimp [pad]; split_ifs <;> omega
      obtain ⟨M, hMR, hMc⟩ := Finset.exists_subset_card_eq hpad_le
      let D := Rest \ M
      have hPM : Disjoint Px M := Finset.disjoint_left.mpr fun z hz hm =>
        (Finset.mem_sdiff.mp (hMR hm)).2 (Finset.mem_union_left _ hz)
      have hPD : Disjoint Px D := Finset.disjoint_left.mpr fun z hz hd =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hd).1).2 (Finset.mem_union_left _ hz)
      have hMQ : Disjoint M Qy := Finset.disjoint_left.mpr fun z hm hz =>
        (Finset.mem_sdiff.mp (hMR hm)).2 (Finset.mem_union_right _ hz)
      have hMD : Disjoint M D := Finset.disjoint_sdiff
      have hQD : Disjoint Qy D := Finset.disjoint_left.mpr fun z hz hd =>
        (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hd).1).2 (Finset.mem_union_right _ hz)
      have hU : Px ∪ M ∪ Qy ∪ D = I := by
        ext z
        simp only [D, Rest, Finset.mem_union, Finset.mem_sdiff]
        have hzMR : z ∈ M → z ∈ I ∧ z ∉ Px ∧ z ∉ Qy := fun hm => by
          have := Finset.mem_sdiff.mp (hMR hm)
          exact ⟨this.1, fun h => this.2 (Finset.mem_union_left _ h), fun h => this.2 (Finset.mem_union_right _ h)⟩
        constructor
        · rintro (((h | h) | h) | ⟨⟨h, _⟩, _⟩)
          exacts [hPxI h, (hzMR h).1, hQyI h, h]
        · intro hz
          by_cases h1 : z ∈ Px; · exact Or.inl (Or.inl (Or.inl h1))
          by_cases h2 : z ∈ Qy; · exact Or.inl (Or.inr h2)
          by_cases h3 : z ∈ M; · exact Or.inl (Or.inl (Or.inr h3))
          exact Or.inr ⟨⟨hz, by simp [h1, h2]⟩, h3⟩
      obtain ⟨vals, hvinj, hvI, hvP, _, hvQ⟩ := partition4_enum hIc hPM hdj hPD hMQ hMD hQD hU
      let roles : Fin 9 → Fin 11 := ![4, 8, 1, 0, 5, 6, 7, 9, 10]
      have hrinj : Function.Injective roles := by decide
      have hrne : ∀ k : Fin 9, roles k ≠ 3 ∧ roles k ≠ 2 := by decide
      obtain ⟨g, hgu, hgv, hginj, hgk, hsurj⟩ := build_g hx hy hxy (by decide : (3 : Fin 11) ≠ 2) roles hrinj hrne vals hvinj hvI
      refine embed_from_pair hI (fun _ => by decide) hgu hgv
        (fun r h1 h2 => by obtain ⟨k, rfl⟩ := hsurj r h1 h2; rw [hgk]; exact hvI k) hginj ?_ ?_
      · intro r h1 h2 ha
        obtain ⟨k, rfl⟩ := hsurj r h1 h2
        rw [hgk] at ha
        have hk : k.val < 3 := by
          have := (hvP k).mp (Finset.mem_filter.mpr ⟨hvI k, ha⟩)
          omega
        revert hk; fin_cases k <;> decide
      · intro r h1 h2 ha
        obtain ⟨k, rfl⟩ := hsurj r h1 h2
        rw [hgk] at ha
        have hk := (hvQ k).mp (Finset.mem_filter.mpr ⟨hvI k, ha⟩)
        have hlo : 2 ≤ k.val := by dsimp [pad] at hMc; split_ifs at hMc <;> omega
        have hhi : k.val < 6 := by dsimp [pad] at hMc; split_ifs at hMc <;> omega
        revert hlo hhi; fin_cases k <;> decide
    by_cases hp3 : P.card ≤ 3
    · exact go_adj hx hy hxy hadj hp3 hQcard hsum
    · have hq3 : Q.card ≤ 3 := by omega
      have hqp : Q.card + P.card ≤ 6 := by omega
      exact go_adj hy hx hxy.symm hadj.symm hq3 hPcard hqp
  · by_cases hu5 : (P ∪ Q).card ≤ 5
    · let A := Q
      let B := P \ Q
      let D := I \ (P ∪ Q)
      have hAB : Disjoint A B := Finset.disjoint_sdiff
      have hAD : Disjoint A D := Finset.disjoint_left.mpr fun z hz hd =>
        (Finset.mem_sdiff.mp hd).2 (Finset.mem_union_right _ hz)
      have hBD : Disjoint B D := Finset.disjoint_left.mpr fun z hz hd =>
        (Finset.mem_sdiff.mp hd).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp hz).1)
      have hU : A ∪ B ∪ ∅ ∪ D = I := by
        ext z; simp only [A, B, D, Finset.mem_union, Finset.mem_sdiff, Finset.notMem_empty, or_false]
        constructor
        · rintro ((h | ⟨h, _⟩) | ⟨h, _⟩); exacts [hQI h, hPI h, h]
        · intro hz
          by_cases hq : z ∈ Q; · exact Or.inl (Or.inl hq)
          by_cases hp : z ∈ P; · exact Or.inl (Or.inr ⟨hp, hq⟩)
          exact Or.inr ⟨hz, by simp [hp, hq]⟩
      obtain ⟨vals, hvinj, hvI, hvA, hvB, _⟩ :=
        partition4_enum hIc hAB (Finset.disjoint_empty_right _) hAD (Finset.disjoint_empty_right _) hBD (Finset.disjoint_empty_left _) hU
      let roles : Fin 9 → Fin 11 := ![0, 3, 5, 6, 1, 7, 8, 9, 10]
      have hrinj : Function.Injective roles := by decide
      have hrne : ∀ k : Fin 9, roles k ≠ 2 ∧ roles k ≠ 4 := by decide
      obtain ⟨g, hgu, hgv, hginj, hgk, hsurj⟩ := build_g hx hy hxy (by decide : (2 : Fin 11) ≠ 4) roles hrinj hrne vals hvinj hvI
      have hABc : A.card + B.card = (P ∪ Q).card := by
        rw [← Finset.card_union_of_disjoint hAB, show A ∪ B = P ∪ Q by ext z; simp [A, B]; tauto]
      have hA4 : A.card ≤ 4 := hQcard
      refine embed_from_pair hI (fun h => absurd h hadj) hgu hgv
        (fun r h1 h2 => by obtain ⟨k, rfl⟩ := hsurj r h1 h2; rw [hgk]; exact hvI k) hginj ?_ ?_
      · intro r h1 h2 ha
        obtain ⟨k, rfl⟩ := hsurj r h1 h2
        rw [hgk] at ha
        have hv : vals k ∈ P := Finset.mem_filter.mpr ⟨hvI k, ha⟩
        have hk : k.val < 5 := by
          by_cases hq : vals k ∈ Q
          · have := (hvA k).mp hq; omega
          · have := (hvB k).mp (Finset.mem_sdiff.mpr ⟨hv, hq⟩); omega
        revert hk; fin_cases k <;> decide
      · intro r h1 h2 ha
        obtain ⟨k, rfl⟩ := hsurj r h1 h2
        rw [hgk] at ha
        have hk : k.val < 4 := by
          have := (hvA k).mp (Finset.mem_filter.mpr ⟨hvI k, ha⟩); omega
        revert hk; fin_cases k <;> decide
    · have hu_eq : (P ∪ Q).card = 6 := by omega
      let A := P \ Q
      let B := P ∩ Q
      let C' := Q \ P
      let D := I \ (P ∪ Q)
      have hAB : Disjoint A B := Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_inter.mp h2).2
      have hAC : Disjoint A C' := Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp h1).2 (Finset.mem_sdiff.mp h2).1
      have hAD : Disjoint A D := Finset.disjoint_left.mpr fun z hz hd =>
        (Finset.mem_sdiff.mp hd).2 (Finset.mem_union_left _ (Finset.mem_sdiff.mp hz).1)
      have hBC : Disjoint B C' := Finset.disjoint_left.mpr fun z h1 h2 => (Finset.mem_sdiff.mp h2).2 (Finset.mem_inter.mp h1).1
      have hBD : Disjoint B D := Finset.disjoint_left.mpr fun z hz hd =>
        (Finset.mem_sdiff.mp hd).2 (Finset.mem_union_left _ (Finset.mem_inter.mp hz).1)
      have hCD : Disjoint C' D := Finset.disjoint_left.mpr fun z hz hd =>
        (Finset.mem_sdiff.mp hd).2 (Finset.mem_union_right _ (Finset.mem_sdiff.mp hz).1)
      have hU : A ∪ B ∪ C' ∪ D = I := by
        ext z; simp only [A, B, C', D, Finset.mem_union, Finset.mem_sdiff, Finset.mem_inter]
        constructor
        · rintro (((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) | ⟨h, _⟩); exacts [hPI h, hPI h, hQI h, h]
        · intro hz
          by_cases hp : z ∈ P <;> by_cases hq : z ∈ Q
          · exact Or.inl (Or.inl (Or.inr ⟨hp, hq⟩))
          · exact Or.inl (Or.inl (Or.inl ⟨hp, hq⟩))
          · exact Or.inl (Or.inr ⟨hq, hp⟩)
          · exact Or.inr ⟨hz, by simp [hp, hq]⟩
      have hABc : A.card + B.card = P.card := Finset.card_sdiff_add_card_inter P Q
      have hBCc : B.card + C'.card = Q.card := by
        dsimp only [B, C']; rw [Finset.inter_comm, add_comm]; exact Finset.card_sdiff_add_card_inter Q P
      have hABCc : A.card + B.card + C'.card = 6 := by
        have hB : B.card = (P ∩ Q).card := rfl
        omega
      obtain ⟨vals, hvinj, hvI, hvA, hvB, hvC⟩ := partition4_enum hIc hAB hAC hAD hBC hBD hCD hU
      let roles : Fin 9 → Fin 11 := ![2, 7, 0, 3, 5, 6, 8, 9, 10]
      have hrinj : Function.Injective roles := by decide
      have hrne : ∀ k : Fin 9, roles k ≠ 1 ∧ roles k ≠ 4 := by decide
      obtain ⟨g, hgu, hgv, hginj, hgk, hsurj⟩ := build_g hx hy hxy (by decide : (1 : Fin 11) ≠ 4) roles hrinj hrne vals hvinj hvI
      refine embed_from_pair hI (fun h => absurd h hadj) hgu hgv
        (fun r h1 h2 => by obtain ⟨k, rfl⟩ := hsurj r h1 h2; rw [hgk]; exact hvI k) hginj ?_ ?_
      · intro r h1 h2 ha
        obtain ⟨k, rfl⟩ := hsurj r h1 h2
        rw [hgk] at ha
        have hv : vals k ∈ P := Finset.mem_filter.mpr ⟨hvI k, ha⟩
        have hk : k.val < 4 := by
          by_cases hq : vals k ∈ Q
          · have := (hvB k).mp (Finset.mem_inter.mpr ⟨hv, hq⟩); omega
          · have := (hvA k).mp (Finset.mem_sdiff.mpr ⟨hv, hq⟩); omega
        revert hk; fin_cases k <;> decide
      · intro r h1 h2 ha
        obtain ⟨k, rfl⟩ := hsurj r h1 h2
        rw [hgk] at ha
        have hv : vals k ∈ Q := Finset.mem_filter.mpr ⟨hvI k, ha⟩
        have hlo : 2 ≤ k.val := by
          by_cases hp : vals k ∈ P
          · have := (hvB k).mp (Finset.mem_inter.mpr ⟨hp, hv⟩); omega
          · have := (hvC k).mp (Finset.mem_sdiff.mpr ⟨hv, hp⟩); omega
        have hhi : k.val < 6 := by
          by_cases hp : vals k ∈ P
          · have := (hvB k).mp (Finset.mem_inter.mpr ⟨hp, hv⟩); omega
          · have := (hvC k).mp (Finset.mem_sdiff.mpr ⟨hv, hp⟩); omega
        revert hlo hhi; fin_cases k <;> decide

theorem m1_alpha9_main {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3)
    (hm : ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 9)
    (I0 : Finset (Fin 21)) (hI0c : I0.card = 9) (hI0 : C.IsIndepSet (I0 : Set (Fin 21))) :
    ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) → (i.val, j.val) ∈
      ([(0, 1), (0, 2), (0, 4), (1, 2), (1, 3), (1, 7), (2, 3), (2, 5), (2, 6),
        (3, 4), (3, 8), (4, 5), (4, 6), (6, 7)] : List (ℕ × ℕ)) := by
  by_contra hno
  have hstruct : ∀ (I : Finset (Fin 21)), I.card = 9 → C.IsIndepSet (I : Set (Fin 21)) →
      let H := Finset.univ.filter fun x => x ∉ I ∧ 5 ≤ (I.filter (C.Adj x)).card
      let L := Finset.univ.filter fun x => x ∉ I ∧ (I.filter (C.Adj x)).card ≤ 4
      C.IsIndepSet (H : Set (Fin 21)) ∧ H.card = 9 ∧ L.card = 3 ∧
      (∀ x ∈ L, (I.filter (C.Adj x)).card = 4) ∧
      (∀ x ∈ L, ∀ y ∈ L, x ≠ y → (I.filter (C.Adj x) ∪ I.filter (C.Adj y)).card ≥ 7) := by
    intro I hIc hI
    dsimp only
    let H := Finset.univ.filter fun x => x ∉ I ∧ 5 ≤ (I.filter (C.Adj x)).card
    let L := Finset.univ.filter fun x => x ∉ I ∧ (I.filter (C.Adj x)).card ≤ 4
    have hHind : C.IsIndepSet (H : Set (Fin 21)) := by
      intro x hx y hy _ hadj
      simp only [H, Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq] at hx hy
      have h1 := Finset.card_union_add_card_inter (I.filter (C.Adj x)) (I.filter (C.Adj y))
      have h2 : (I.filter (C.Adj x) ∪ I.filter (C.Adj y)).card ≤ 9 :=
        hIc ▸ Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
      obtain ⟨z, hz⟩ := Finset.card_pos.mp (show 0 < (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card by omega)
      simp only [Finset.mem_inter, Finset.mem_filter] at hz
      exact no_common hC hz.1.2 hz.2.2 hadj
    have hHle : H.card ≤ 9 := hm H hHind
    have hpart : I.card + H.card + L.card = 21 := by
      have h1 : Disjoint I H := Finset.disjoint_right.mpr fun x hx => (Finset.mem_filter.mp hx).2.1
      have h2 : Disjoint (I ∪ H) L := Finset.disjoint_right.mpr fun x hx => by
        have hxl := (Finset.mem_filter.mp hx).2
        simp only [H, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, not_or]
        exact ⟨hxl.1, fun h => by omega⟩
      have hu : I ∪ H ∪ L = Finset.univ := by
        ext x; simp only [H, L, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
        by_cases hx : x ∈ I
        · exact Or.inl (Or.inl hx)
        · by_cases hd : 5 ≤ (I.filter (C.Adj x)).card
          · exact Or.inl (Or.inr ⟨hx, hd⟩)
          · exact Or.inr ⟨hx, by omega⟩
      have := congrArg Finset.card hu
      rw [Finset.card_union_of_disjoint h2, Finset.card_union_of_disjoint h1, Finset.card_univ, Fintype.card_fin] at this
      exact this
    have hLge3 : 3 ≤ L.card := by omega
    have hu7 : ∀ x ∈ L, ∀ y ∈ L, x ≠ y → (I.filter (C.Adj x) ∪ I.filter (C.Adj y)).card ≥ 7 := by
      intro x hx y hy hxy
      by_contra hlt
      have hxm := (Finset.mem_filter.mp hx).2
      have hym := (Finset.mem_filter.mp hy).2
      exact hno (pair_union_le6 hC hIc hI hxm.1 hym.1 hxy hxm.2 hym.2 (by omega))
    have hdeg4 : ∀ x ∈ L, (I.filter (C.Adj x)).card = 4 := by
      intro x hx
      have hxm := (Finset.mem_filter.mp hx).2
      by_contra hne
      have hx3 : (I.filter (C.Adj x)).card ≤ 3 := by omega
      have h2 : 2 ≤ (L.erase x).card := by rw [Finset.card_erase_of_mem hx]; omega
      obtain ⟨P2, hP2sub, hP2c⟩ := Finset.exists_subset_card_eq h2
      obtain ⟨y, z, hyz, rfl⟩ := Finset.card_eq_two.mp hP2c
      have hyE := Finset.mem_erase.mp (hP2sub (Finset.mem_insert_self y {z}))
      have hzE := Finset.mem_erase.mp (hP2sub (Finset.mem_insert_of_mem (Finset.mem_singleton_self z)))
      have hyL := hyE.2; have hzL := hzE.2
      have hxy := hu7 x hx y hyL hyE.1.symm
      have hxz := hu7 x hx z hzL hzE.1.symm
      have hyz' := hu7 y hyL z hzL hyz
      have hdy := (Finset.mem_filter.mp hyL).2.2
      have hdz := (Finset.mem_filter.mp hzL).2.2
      have hixy := Finset.card_union_add_card_inter (I.filter (C.Adj x)) (I.filter (C.Adj y))
      have hixz := Finset.card_union_add_card_inter (I.filter (C.Adj x)) (I.filter (C.Adj z))
      have hdj_xy : Disjoint (I.filter (C.Adj x)) (I.filter (C.Adj y)) :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
      have hdj_xz : Disjoint (I.filter (C.Adj x)) (I.filter (C.Adj z)) :=
        Finset.disjoint_iff_inter_eq_empty.mpr (Finset.card_eq_zero.mp (by omega))
      have hsub : I.filter (C.Adj y) ∪ I.filter (C.Adj z) ⊆ I \ I.filter (C.Adj x) := by
        intro v hv
        rw [Finset.mem_sdiff]
        rcases Finset.mem_union.mp hv with h | h
        · exact ⟨(Finset.filter_subset _ _) h, Finset.disjoint_right.mp hdj_xy h⟩
        · exact ⟨(Finset.filter_subset _ _) h, Finset.disjoint_right.mp hdj_xz h⟩
      have hsc := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hIc] at hsc
      omega
    have hLle3 : L.card ≤ 3 := by
      by_contra hgt
      obtain ⟨L4, hL4sub, hL4c⟩ := Finset.exists_subset_card_eq (show 4 ≤ L.card by omega)
      let d : Fin 21 → ℕ := fun v => (L4.filter fun x => C.Adj x v).card
      have hsum1 : ∑ v ∈ I, d v = 16 := by
        calc ∑ v ∈ I, (L4.filter fun x => C.Adj x v).card
            = ∑ v ∈ I, ∑ x ∈ L4, if C.Adj x v then 1 else 0 := by
              refine Finset.sum_congr rfl fun v _ => Finset.card_filter _ _
          _ = ∑ x ∈ L4, ∑ v ∈ I, if C.Adj x v then 1 else 0 := Finset.sum_comm
          _ = ∑ x ∈ L4, (I.filter (C.Adj x)).card := by
              refine Finset.sum_congr rfl fun x _ => (Finset.card_filter _ _).symm
          _ = ∑ _x ∈ L4, 4 := Finset.sum_congr rfl fun x hx => hdeg4 x (hL4sub hx)
          _ = 16 := by rw [Finset.sum_const, hL4c]; rfl
      have hsum2 : ∑ v ∈ I, d v * (d v - 1) ≤ 12 := by
        have hstep : ∑ v ∈ I, d v * (d v - 1) =
            ∑ x ∈ L4, ∑ y ∈ L4.erase x, (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card := by
          have hl : ∀ v ∈ I, d v * (d v - 1) =
              ∑ x ∈ L4, ∑ y ∈ L4.erase x, if C.Adj x v ∧ C.Adj y v then 1 else 0 := by
            intro v _
            let S := L4.filter fun x => C.Adj x v
            calc S.card * (S.card - 1)
                = ∑ _x ∈ S, (S.card - 1) := by rw [Finset.sum_const, smul_eq_mul]
              _ = ∑ x ∈ S, (S.erase x).card := Finset.sum_congr rfl fun x hx => (Finset.card_erase_of_mem hx).symm
              _ = ∑ x ∈ L4, if C.Adj x v then (S.erase x).card else 0 := Finset.sum_filter _ _
              _ = ∑ x ∈ L4, ∑ y ∈ L4.erase x, if C.Adj x v ∧ C.Adj y v then 1 else 0 := by
                  refine Finset.sum_congr rfl fun x _ => ?_
                  by_cases hx : C.Adj x v
                  · rw [if_pos hx]
                    have heq : S.erase x = (L4.erase x).filter fun y => C.Adj y v := by
                      ext y; simp only [S, Finset.mem_erase, Finset.mem_filter]; tauto
                    rw [heq, Finset.card_filter]
                    exact Finset.sum_congr rfl fun y _ => by simp [hx]
                  · rw [if_neg hx]
                    exact (Finset.sum_eq_zero fun y _ => by simp [hx]).symm
          rw [Finset.sum_congr rfl hl, Finset.sum_comm]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.card_filter]
          congr 1; ext v; simp only [Finset.mem_inter, Finset.mem_filter]; tauto
        rw [hstep]
        calc ∑ x ∈ L4, ∑ y ∈ L4.erase x, (I.filter (C.Adj x) ∩ I.filter (C.Adj y)).card
            ≤ ∑ x ∈ L4, ∑ _y ∈ L4.erase x, 1 := by
              refine Finset.sum_le_sum fun x hx => Finset.sum_le_sum fun y hy => ?_
              have hyE := Finset.mem_erase.mp hy
              have h7 := hu7 x (hL4sub hx) y (hL4sub hyE.2) hyE.1.symm
              have hdx4 := hdeg4 x (hL4sub hx)
              have hdy4 := hdeg4 y (hL4sub hyE.2)
              have hiu := Finset.card_union_add_card_inter (I.filter (C.Adj x)) (I.filter (C.Adj y))
              omega
          _ = 12 := by
              simp only [Finset.sum_const, smul_eq_mul, mul_one]
              rw [Finset.sum_congr rfl fun x hx => Finset.card_erase_of_mem hx, Finset.sum_const, hL4c]
              rfl
      have hineq : ∀ n : ℕ, 2 * n ≤ n * (n - 1) + 2 := fun n => by
        cases n with
        | zero => omega
        | succ m =>
          cases m with
          | zero => omega
          | succ k => simp only [Nat.add_sub_cancel]; nlinarith
      have htot : ∑ v ∈ I, 2 * d v ≤ ∑ v ∈ I, (d v * (d v - 1) + 2) :=
        Finset.sum_le_sum fun v _ => hineq (d v)
      rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, hIc, hsum1] at htot
      simp only [smul_eq_mul] at htot
      omega
    have hH9 : H.card = 9 := by omega
    have hL3 : L.card = 3 := by omega
    exact ⟨hHind, hH9, hL3, hdeg4, hu7⟩
  obtain ⟨hH0ind, hH0c, hL0c, hL0deg, hL0u7⟩ := hstruct I0 hI0c hI0
  let H0 := Finset.univ.filter fun x => x ∉ I0 ∧ 5 ≤ (I0.filter (C.Adj x)).card
  let L0 := Finset.univ.filter fun x => x ∉ I0 ∧ (I0.filter (C.Adj x)).card ≤ 4
  obtain ⟨_, _, _, hLHdeg, _⟩ := hstruct H0 hH0c hH0ind
  have hxH4 : ∀ x ∈ L0, 4 ≤ (H0.filter (C.Adj x)).card := by
    intro x hx
    have hxH0 : x ∉ H0 := fun hh => by
      have h1 := (Finset.mem_filter.mp hx).2.2
      have h2 := (Finset.mem_filter.mp hh).2.2
      omega
    by_cases hd : (H0.filter (C.Adj x)).card ≤ 4
    · have := hLHdeg x (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxH0, hd⟩); omega
    · omega
  have hNh : ∀ x ∈ L0, ∀ h ∈ H0.filter (C.Adj x), I0.filter (C.Adj h) = I0 \ I0.filter (C.Adj x) := by
    intro x hx h hh
    have hh1 := Finset.mem_filter.mp hh
    have hhH := (Finset.mem_filter.mp hh1.1).2.2
    have hsub : I0.filter (C.Adj h) ⊆ I0 \ I0.filter (C.Adj x) := by
      intro z hz
      have hzm := Finset.mem_filter.mp hz
      refine Finset.mem_sdiff.mpr ⟨hzm.1, fun hzx => ?_⟩
      exact no_common hC (Finset.mem_filter.mp hzx).2 hzm.2 hh1.2
    refine Finset.eq_of_subset_of_card_le hsub ?_
    rw [Finset.card_sdiff_of_subset (Finset.filter_subset _ _), hI0c, hL0deg x hx]
    omega
  have hdisjH : (L0 : Set (Fin 21)).PairwiseDisjoint (fun x => H0.filter (C.Adj x)) := by
    intro x hx y hy hxy
    rw [Function.onFun, Finset.disjoint_left]
    intro h hhx hhy
    have eq1 := (hNh x hx h hhx).symm.trans (hNh y hy h hhy)
    have hsub1 : I0.filter (C.Adj x) = I0.filter (C.Adj y) := by
      ext z
      have := Finset.ext_iff.mp eq1 z
      simp only [Finset.mem_sdiff, Finset.mem_filter] at this ⊢
      tauto
    have hu := hL0u7 x hx y hy hxy
    rw [hsub1, Finset.union_idempotent, hL0deg y hy] at hu
    omega
  have hbi : (L0.biUnion fun x => H0.filter (C.Adj x)).card ≤ H0.card :=
    Finset.card_le_card (Finset.biUnion_subset.mpr fun _ _ => Finset.filter_subset _ _)
  rw [Finset.card_biUnion hdisjH, hH0c] at hbi
  have hlb : 12 ≤ ∑ x ∈ L0, (H0.filter (C.Adj x)).card := by
    calc 12 = ∑ _x ∈ L0, 4 := by rw [Finset.sum_const, hL0c]; rfl
      _ ≤ ∑ x ∈ L0, (H0.filter (C.Adj x)).card := Finset.sum_le_sum hxH4
  omega

end Erdos1182M1Alpha9
end

open SimpleGraph Erdos1182M1Alpha9

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H2_R1.H2 := by
  intro C ht _ hmax hex _ G
  obtain ⟨I, hcard, hind⟩ := hex
  obtain ⟨f, hf⟩ := m1_alpha9_main ht hmax I hcard hind
  have avoid : ∀ i j, i < j → G.Adj i j → ¬ C.Adj (f i) (f j) := by
    intro i j hij he ha
    apply m1_mask_eq i j hij _ (hf i j hij ha)
    simpa only [min_eq_left hij.le, max_eq_right hij.le] using he.2
  refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
  intro i j he
  refine ⟨f.injective.ne he.ne, ?_⟩
  rcases lt_or_gt_of_ne he.ne with h | h
  · exact avoid i j h he
  · exact fun hadj => avoid j i h he.symm hadj.symm
