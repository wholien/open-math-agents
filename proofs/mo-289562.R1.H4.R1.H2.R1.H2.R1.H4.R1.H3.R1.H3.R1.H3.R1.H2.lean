import OMAReductions.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1

-- Step mo-289562.R1.H4.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3.R1.H3.R1.H2: hypothesis H2 of reduction mo-289562.R1.H4.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3.R1.H3.R1
-- Credit: @wholien
-- H2 := ∀ (R : Type) [Ring R] [IsNoetherianRing R] [IsNoetherianRing Rᵐᵒᵖ],     (∃ (A : Type) (_ : Ring A) (f : A →+* Rᵐᵒᵖ)         (E : ModuleCat.{0} A ⥤ ModuleCat.{0} Rᵐᵒᵖ) (_ : E.PreservesZeroMorphisms),       ¬ Function.Surjective f ∧ Nonempty (E ⊣ ModuleCat.restrictScalars.{0} f) ∧       (∀ C : ShortComplex (ModuleCat.{0} A), C.ShortExact → (C.map E).ShortExact) ∧       (∀ M, Nonempty (Retract M (E.obj ((ModuleCat.restrictScalars.{0} f).obj M)))) ∧       leftGlobalDim A < ⊤) →     ∀ J : Submodule Rᵐᵒᵖ Rᵐᵒᵖ, projDim Rᵐᵒᵖ (ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)) < ⊤

open CategoryTheory CategoryTheory.Abelian OMA.S_mo_289562

-- Adapted from @bigdegenenergy's Ext comparison and projective-short-complex
-- induction in proofs/mo-289562.R1.H4.R1.H2.R1.H2.R1.H4.R1.H3.R1.H3.R1.H2.lean.
private lemma dim_bound {A : Type} [Ring A] (M : ModuleCat.{0} A) (d : ℕ) :
    HasProjectiveDimensionLE M d ↔ projDim A M ≤ d := by
  let _ : HasExt.{0} (ModuleCat.{0} A) := hasExt_of_enoughProjectives.{0} _
  constructor
  · intro hM
    refine iSup_le fun N => iSup_le fun k => iSup_le fun hnt => Nat.cast_le.mpr ?_
    by_contra! hk
    exact not_subsingleton_iff_nontrivial.mpr hnt
      (HasProjectiveDimensionLT.subsingleton M (d + 1) k hk N)
  · intro h
    refine HasProjectiveDimensionLT.mk fun k hk Y e => ?_
    by_contra he
    have hnt : Nontrivial (Ext.{0} M Y k) := ⟨⟨e, 0, he⟩⟩
    have hle : (k : ℕ∞) ≤ projDim A M :=
      le_iSup_of_le Y (le_iSup_of_le k (le_iSup_of_le hnt le_rfl))
    exact (not_le_of_gt hk) (Nat.cast_le.mp (hle.trans h))

theorem OMA.solution : OMA.R_mo_289562_R1_H4_R1_H2_R1_H2_R1_H4_R1_H3_R1_H3_R1_H3_R1.H2 := by
  intro R _ _ _ h J
  obtain ⟨A, inst, f, E, hz, _, ⟨adj⟩, hex, hr, hfin⟩ := h
  obtain ⟨d, hd⟩ := ENat.ne_top_iff_exists.mp hfin.ne
  have hmap (k : ℕ) (M : ModuleCat.{0} A) [HasProjectiveDimensionLE M k] :
      HasProjectiveDimensionLE (E.obj M) k := by
    induction k generalizing M with
    | zero =>
      exact projective_iff_hasProjectiveDimensionLT_one.mp
        (adj.map_projective M (projective_iff_hasProjectiveDimensionLT_one.mpr inferInstance))
    | succ k ih =>
      let C := M.projectiveShortComplex
      have hC := M.shortExact_projectiveShortComplex
      have hK : HasProjectiveDimensionLE C.X₁ k :=
        (hC.hasProjectiveDimensionLT_X₃_iff k inferInstance).mp inferInstance
      exact ((hex C hC).hasProjectiveDimensionLT_X₃_iff k
        (adj.map_projective C.X₂ inferInstance)).mpr (ih C.X₁)
  let M := ModuleCat.of Rᵐᵒᵖ (Rᵐᵒᵖ ⧸ J)
  let N := (ModuleCat.restrictScalars.{0} f).obj M
  have hN : HasProjectiveDimensionLE N d := (dim_bound N d).mpr
    ((le_iSup (projDim A) N).trans hd.ge)
  have hE := hmap d N
  exact lt_of_le_of_lt ((dim_bound M d).mp ((hr M).some.hasProjectiveDimensionLT (d + 1)))
    (ENat.natCast_lt_top d)
