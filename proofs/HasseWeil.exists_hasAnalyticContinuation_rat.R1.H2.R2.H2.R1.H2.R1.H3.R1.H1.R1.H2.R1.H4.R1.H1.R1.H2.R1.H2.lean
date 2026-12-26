import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1

-- Credit: @wholien. Uses @drdedge's reduction and the ancestor residueSize lemma.
open WeierstrassCurve Rat.HeightOneSpectrum
open OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro v Q ψ hQ E hE R k D cres W h₁ h₃ res good P hp x y h u w he hx hy
  have size : Nat.card k = (primesEquiv v).val := residueSize v
  let : Finite k := Nat.finite_of_card_ne_zero (by rw [size]; exact (primesEquiv v).property.ne_zero)
  let : Fintype k := Fintype.ofFinite k
  let : CharP k (primesEquiv v).val :=
    (CharP.charP_iff_prime_eq_zero (primesEquiv v).property).mpr (by
      rw [← size, Nat.card_eq_fintype_card, Nat.cast_card_eq_zero])
  have coeff : ∀ z t, cres z t → res (algebraMap ℚ (AlgebraicClosure ℚ) z)
      (algebraMap k (AlgebraicClosure k) t) := by
    rintro z t ⟨a,b,hb,hab,ht⟩
    refine ⟨a,b,?_,?_,?_⟩
    · rw [← hQ, RingHom.mem_ker, map_intCast]
      have hn := mt (CharP.intCast_eq_zero_iff k (primesEquiv v).val b).mp hb
      have hmap := (map_ne_zero (algebraMap k (AlgebraicClosure k))).mpr hn
      rw [map_intCast] at hmap
      exact hmap
    · simpa using congrArg (algebraMap ℚ (AlgebraicClosure ℚ)) hab
    · have hmap := congrArg (algebraMap k (AlgebraicClosure k)) ht
      rw [map_mul, map_intCast, map_intCast] at hmap
      rw [map_intCast, map_intCast]
      exact hmap
  have mul : ∀ a b c d, res a b → res c d → res (a*c) (b*d) := by
    rintro a b c d ⟨m,n,hn,ha,hb⟩ ⟨r,s,hs,hc,hd⟩
    refine ⟨m*r,n*s,?_,?_,?_⟩
    · simp only [← hQ, RingHom.mem_ker, map_mul] at hn hs ⊢
      exact mul_ne_zero hn hs
    · simp only [Subalgebra.coe_mul, ← ha, ← hc]; ring
    · rw [map_mul, map_mul, hb, hd]; ring
  have sub : ∀ a b c d, res a b → res c d → res (a-c) (b-d) := by
    rintro a b c d ⟨m,n,hn,ha,hb⟩ ⟨r,s,hs,hc,hd⟩
    refine ⟨m*s-n*r,n*s,?_,?_,?_⟩
    · simp only [← hQ, RingHom.mem_ker, map_mul] at hn hs ⊢
      exact mul_ne_zero hn hs
    · simp only [Subalgebra.coe_mul, Subalgebra.coe_sub, ← ha, ← hc]; ring
    · simp only [map_sub, map_mul, hb, hd]; ring
  have ny : res (-y) (-w) := by
    obtain ⟨m,n,hn,ha,hb⟩ := hy
    exact ⟨-m,n,hn,by simp [ha],by simp [hb]⟩
  apply (Affine.nonsingular_neg _ _).mp
  apply hp x _ ((Affine.nonsingular_neg ..).mpr h) u _ (neg_eq_iff_eq_neg.mp he) hx
  exact sub _ _ _ _ (sub _ _ _ _ ny (mul _ _ _ _ (coeff _ _ h₁) hx)) (coeff _ _ h₃)
