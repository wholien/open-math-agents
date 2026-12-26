import OMAReductions.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1

-- Credit: @wholien
open Polynomial

theorem OMA.solution : OMA.R_mo_503713_R1_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  classical
  intro m P hm hd hs
  let Q := P.map (Int.castRingHom ℚ)
  have hq : Q.Monic := hm.map _
  have hc : Fintype.card Q.roots = m := by
    rw [Multiset.card_coe, ← hs.natDegree_eq_card_roots, hm.natDegree_map, hd]
  let e := Fintype.equivFinOfCardEq hc
  have lift (x : Q.roots) : ∃ z : ℤ, (x : ℚ) = z := by
    have hx : Q.eval (x : ℚ) = 0 := (mem_roots hq.ne_zero).mp Multiset.coe_mem
    have ha : aeval (x : ℚ) P = 0 := by rw [← eval_map_algebraMap]; exact hx
    obtain ⟨z, hz, _⟩ := exists_integer_of_is_root_of_monic hm ha
    exact ⟨z, hz⟩
  choose z hz using lift
  refine ⟨fun i => z (e.symm i), ?_⟩
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [hs.eq_prod_roots_of_monic hq, ← Multiset.map_univ, Polynomial.map_prod]
  exact Fintype.prod_equiv e _ _ fun x => by simp [hz x]
