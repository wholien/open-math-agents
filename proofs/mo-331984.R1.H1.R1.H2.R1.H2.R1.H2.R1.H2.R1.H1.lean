import OMAReductions.R_mo_331984_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_mo_331984_R1_H1_R1_H2_R1_H2_R1_H2_R1_H2_R1.H1 := by
  have cover : ∀ i : Fin 75, ∃ p ∈ ([797,739,3,173,43,31] : List ℕ),
      p.Prime ∧ p ≤ 802 + 2*i.val ∧ (802 + 2*i.val - p).Prime := by decide +kernel
  rintro s lo hi ⟨k,hk⟩
  obtain ⟨p,_,hp,le,hq⟩ := cover ⟨k-401,by omega⟩
  have e : 802 + 2*(k-401) = s := by omega
  exact ⟨p,_,hp,hq,by dsimp at le ⊢; omega⟩
