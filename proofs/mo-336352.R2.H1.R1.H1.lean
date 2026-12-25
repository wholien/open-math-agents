import OMAReductions.R_mo_336352_R2_H1_R1

-- Allow prime divisors in the cover: the hypothesis rules them out afterwards.
private def cover : List (ℕ × ℕ) :=
  [(1, 2), (1, 5), (4, 26), (1, 17), (3, 19), (4, 116), (12, 364), (2, 19),
   (4, 146), (5, 3605), (3, 7059), (2, 4051), (2, 838), (2, 467), (3, 32403),
   (2, 20809), (3, 723), (2, 23329), (2, 166), (2, 30259), (3, 3319), (7, 371)]

set_option maxHeartbeats 4000000 in
private theorem covered : ∀ k : Fin 101, 0 < k.val → ∃ w ∈ cover,
    0 < w.1 ∧ 0 < w.2 ∧ w.2 ∣ (3 * k.val)^2 + w.1 ∧ 4 * w.1 - 1 ∣ w.2 + w.1 := by
  decide +kernel

theorem OMA.solution : OMA.R_mo_336352_R2_H1_R1.H1 := by
  rintro n hn hle ⟨k, rfl⟩ h
  obtain ⟨⟨b, d⟩, _, hb, hd, hdiv, hmod⟩ := covered ⟨k, by omega⟩ (by simp; omega)
  exact ⟨b, d, hb, hd, fun hp => h b d hb hp hdiv hmod, hdiv, hmod⟩
