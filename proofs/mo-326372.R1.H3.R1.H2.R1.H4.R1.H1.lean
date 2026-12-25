import OMAReductions.R_mo_326372_R1_H3_R1_H2_R1_H4_R1

-- Credit: @wholien. Two shifted ternary partitions as suggested by @bigdegenenergy.
private lemma adjacent {x y L : ℕ} (hL : 0 < L) (h : x < y + L) : x / L ≤ y / L + 1 := by
  have hy := (Nat.div_lt_iff_lt_mul hL).mp (Nat.lt_succ_self (y / L))
  change y < (y / L + 1) * L at hy
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hL, Nat.succ_mul]
  omega

theorem OMA.solution : OMA.R_mo_326372_R1_H3_R1_H2_R1_H4_R1.H1 := by
  intro u _ cell σ
  let P (j k n : ℕ) := (σ n / 3^k + j) / 2
  have large (j : ℕ) (hj : j ≤ 1) : ∃ U ∈ u, ∀ k, ∃ F : Set ℕ, F.Finite ∧
      Set.InjOn (P j k) (U \ F) := by
    apply cell
    · intro k
      let L := 3^k
      have hL : 0 < L := by dsimp [L]; positivity
      refine ⟨3*L, fun c => ⟨(Finset.Ico ((2*c-1)*L) ((2*c+2)*L)).image σ.symm, ?_, ?_⟩⟩
      · apply Finset.card_image_le.trans
        rw [Nat.card_Ico]
        have h : 2*c+2 ≤ 2*c-1+3 := by omega
        have := Nat.mul_le_mul_right L h
        rw [Nat.add_mul (2*c-1)] at this
        omega
      · intro n hn
        change (σ n / L + j) / 2 = c at hn
        refine Finset.mem_image.mpr ⟨σ n, Finset.mem_Ico.mpr ⟨?_, ?_⟩, σ.symm_apply_apply n⟩
        · apply (Nat.le_div_iff_mul_le hL).mp
          exact Nat.sub_le_iff_le_add.mpr (by omega)
        · exact (Nat.div_lt_iff_lt_mul hL).mp (by omega)
    · intro k n m h
      simp only [P, pow_succ, ← Nat.div_div_eq_div_mul] at h ⊢
      omega
  obtain ⟨U, hu, hU⟩ := large 0 (by decide)
  obtain ⟨V, hv, hV⟩ := large 1 (by decide)
  refine ⟨U ∩ V, Filter.inter_mem hu hv, ?_⟩
  intro r
  obtain ⟨F, hf, iF⟩ := hU r
  obtain ⟨G, hg, iG⟩ := hV r
  let f := fun n : ℕ => (σ n : ℤ)
  refine ⟨f '' (F ∪ G), (hf.union hg).image f, ?_⟩
  rintro _ ⟨⟨x, hx, rfl⟩, nx⟩ _ ⟨⟨y, hy, rfl⟩, ny⟩ ne
  have ax : x ∉ F ∪ G := fun h => nx ⟨x, h, rfl⟩
  have ay : y ∉ F ∪ G := fun h => ny ⟨y, h, rfl⟩
  have h0 : P 0 r x ≠ P 0 r y := fun h => ne (congrArg f (iF ⟨hx.1, fun a => ax (.inl a)⟩
    ⟨hy.1, fun a => ay (.inl a)⟩ h))
  have h1 : P 1 r x ≠ P 1 r y := fun h => ne (congrArg f (iG ⟨hx.2, fun a => ax (.inr a)⟩
    ⟨hy.2, fun a => ay (.inr a)⟩ h))
  by_contra! h
  have hr : r < 3^r := Nat.lt_pow_self (by decide)
  obtain ⟨hl, hh⟩ := abs_lt.mp h
  have hxy := adjacent (show 0 < 3^r by positivity) (show σ x < σ y + 3^r by omega)
  have hyx := adjacent (show 0 < 3^r by positivity) (show σ y < σ x + 3^r by omega)
  dsimp [P] at h0 h1
  omega
