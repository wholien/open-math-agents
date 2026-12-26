import OMAReductions.R_oeis_a230107_R2_H3_R1

-- Credit: @wholien. Use the decimal crossing criterion of @treybeathard-jpg.
-- At c = 503 only offset 27 survives in the class divisible by nine.
-- Starting at the other exit targets 5029-u, follow all preimages of step,
-- adding 5030 after each inverse. Each checkpoint is a span of at most 600
-- possible targets spaced nine apart. The final checkpoint is empty.
namespace Gate503
open OMA.S_oeis_a230107
-- code (50 + r + digitsum r) = r+1 for the two low decimal digits r.

private def ds (q : Nat) := q%10 + (q/10)%10 + (q/100)%10 + (q/1000)%10 + q/10000
private def code (j : Nat) := (0xc803180c403080c002fdabd66ed8b95edd601568549f4e7529b46600971a54593124438f080417901dbf74f9cbd7001bb26cc5ab068bd9ae00b542c4ead32a4aa5200467911d427101b3e6801928609972458895200078a1c24688181c5860014004000c0020004000000000000000000000000000000000000000000000000000000000000000000000000000000000000000 >>> (7*j)) % 128
private def branch (f : Nat → Bool) (z q : Nat) :=
  let v := code (z + 50 - (q*100 + ds q))
  if v = 0 then true else f (q*100 + v + 5029)
private def walk (f : Nat → Bool) : Nat → Nat → Bool
  | 0, z => f z
  | n+1, z => branch (walk f n) z (z/100) && (z < 100 || branch (walk f n) z (z/100-1))

private def inside (b m z : Nat) : Bool :=
  let i := (z-b)/9
  z == b + 9*i && i < 600 && (m >>> i) % 2 == 1

private def Check (b m c r : Nat) : Prop := ∀ i : Fin 600,
  (m >>> i.val) % 2 = 1 → walk (inside c r) 40 (b + 9*i.val) = true

set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem initial : ∀ i : Fin 559, i.val ≠ 3 → inside 7 0x77ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (5029-9*i.val) = true := by
  unfold inside
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block0 : Check 7 0x77ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 200473 0x1f00000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block1 : Check 200473 0x1f00000000000007ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 400696 0x1000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block2 : Check 400696 0x1000000000000000000000ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 600784 0xffc000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block3 : Check 600784 0xffc000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 800764 0xffc00000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block4 : Check 800764 0xffc00000000000000000000000000001fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 1000744 0x1ff80000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block5 : Check 1000744 0x1ff80000000000000000000000000000000001ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 1200886 0x10000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block6 : Check 1200886 0x10000000000000000000000000000000000003ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 1400884 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block7 : Check 1400884 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 1600864 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block8 : Check 1600864 0x3ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 1800844 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block9 : Check 1800844 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2000725 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block10 : Check 2000725 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2200876 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block11 : Check 2200876 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2400874 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block12 : Check 2400874 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2600854 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block13 : Check 2600854 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 2800825 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block14 : Check 2800825 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 3000625 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block15 : Check 3000625 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 3200776 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block16 : Check 3200776 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 3400774 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block17 : Check 3400774 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 3600754 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block18 : Check 3600754 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 3800725 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block19 : Check 3800725 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 4000525 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block20 : Check 4000525 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 4200676 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block21 : Check 4200676 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 4400674 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block22 : Check 4400674 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 4600654 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block23 : Check 4600654 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 4800625 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block24 : Check 4800625 0xffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 5000425 0x2fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block25 : Check 5000425 0x2fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 5200576 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block26 : Check 5200576 0x1ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 5400574 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block27 : Check 5400574 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 5600554 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block28 : Check 5600554 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 5800525 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block29 : Check 5800525 0xfffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 6000325 0x2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block30 : Check 6000325 0x2ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 6200476 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block31 : Check 6200476 0x1fffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 6400474 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block32 : Check 6400474 0x7fffffffffffffffffffffffffffffffffffffffffffffffffffffffffff 6600454 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block33 : Check 6600454 0x7ffffffffffffffffffffffffffffffffffffffffffffffffffffff 6800425 0xffffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block34 : Check 6800425 0xffffffffffffffffffffffffffffffffffffffffffffffffff 7000225 0x2fffffffffffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block35 : Check 7000225 0x2fffffffffffffffffffffffffffffffffffffffffffffffff 7200376 0x1ffffffffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block36 : Check 7200376 0x1ffffffffffffffffffffffffffffffffffffffff 7400374 0x7ffffffffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block37 : Check 7400374 0x7ffffffffffffffffffffffffffffffffff 7600354 0x7fffffffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block38 : Check 7600354 0x7fffffffffffffffffffffffffffff 7800325 0xfffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block39 : Check 7800325 0xfffffffffffffffffffffffff 8000125 0x2ffffffffffffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block40 : Check 8000125 0x2ffffffffffffffffffffffff 8200276 0x1fffffffffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block41 : Check 8200276 0x1fffffffffffffff 8400274 0x7fffffffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block42 : Check 8400274 0x7fffffffff 8600254 0x7ffff := by
  unfold Check
  decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 8000000 in
private theorem block43 : Check 8600254 0x7ffff 0 0x0 := by
  unfold Check
  decide +kernel

private lemma peel (x : Nat) :
    (Nat.digits 10 x).sum = x%10 + (Nat.digits 10 (x/10)).sum := by
  by_cases h : x = 0
  · simp [h]
  rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) h, List.sum_cons]

private lemma splitStep (x : Nat) (hx : x < 10000000) :
    step x = x + x%100%10 + x%100/10 + ds (x/100) := by
  unfold step ds
  rw [peel, peel, peel, peel, peel, peel, peel]
  simp only [Nat.div_div_eq_div_mul]
  norm_num [show x / 10000000 = 0 by omega]
  omega

private lemma follow (f : Nat → Bool) (x : Nat) (hx : x < 10000000)
    (h : branch f (step x) (x/100) = true) : f (x+5030) = true := by
  have tab : ∀ i : Fin 100, code (i.val + i.val%10 + i.val/10 + 50) = i.val+1 := by
    decide +kernel
  have e := tab ⟨x%100, by omega⟩
  dsimp only at e
  unfold branch at h
  rw [show step x + 50 - (x/100*100 + ds (x/100)) = x%100 + x%100%10 + x%100/10 + 50 by
    rw [splitStep x hx]; omega, e] at h
  simpa only [Nat.succ_ne_zero, if_false,
    show x/100*100 + (x%100 + 1) + 5029 = x+5030 by omega] using h

private lemma backward (f : Nat → Bool) (n x : Nat) (hx : x < 10000000)
    (h : walk f (n+1) (step x) = true) : walk f n (x+5030) = true := by
  rw [walk, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at h
  apply follow _ x hx
  have hs := splitStep x hx
  unfold ds at hs
  by_cases e : x/100 = step x/100
  · rw [e]; exact h.1
  · rw [show x/100 = step x/100-1 by omega]
    exact h.2.resolve_left (by omega)

private lemma advance (p : Nat → Nat) (he : ∀ j < 1760, step (p j) = p (j+1)+5030)
    (bound : ∀ j ≤ 1760, p j < 10000000) (i : Nat) {b m c r : Nat}
    (check : Check b m c r) (h : inside b m (step (p (i+40))) = true)
    (hi : i+40 ≤ 1760 := by decide) : inside c r (step (p i)) = true := by
  simp only [inside, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  have hwalk := check ⟨_,h.1.2⟩ h.2
  dsimp only at hwalk
  rw [← h.1.1] at hwalk
  suffices ∀ k, i+k ≤ 1760 → walk (inside c r) k (step (p (i+k))) = true →
      inside c r (step (p i)) = true from this 40 hi hwalk
  intro k
  induction k with
  | zero => intro _ h; exact h
  | succ k ih =>
    intro hk hw
    apply ih (by omega)
    rw [he (i+k) (by omega)]
    exact backward _ k _ (bound _ hk) hw

end Gate503
open Gate503 OMA.S_oeis_a230107

set_option maxHeartbeats 4000000 in
theorem OMA.solution : OMA.R_oeis_a230107_R2_H3_R1.H1 := by
  intro C hc
  refine ⟨503,1760,27,by omega,by decide,by decide +kernel,?_⟩
  intro p u he hu hg
  change ∀ j < 1760, step (p j) = p (j+1)+5030 at he
  have bound : ∀ j ≤ 1760, p j < 10000000 := by
    have aux : ∀ j ≤ 1760, p j + 5030*j ≤ 5030*1761 := by
      intro j hj
      induction hj using Nat.decreasingInduction with
      | self => unfold step at hu; omega
      | of_succ j hj ih => have e := he j hj; unfold step at e; omega
    intro j hj
    have := aux j hj
    omega
  by_contra hn
  have hd := Nat.gcd_dvd_left (503+1+u) 9
  rw [hg] at hd
  have h0 : inside 7 0x77ffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffffff (step (p 1760)) = true := by
    rw [show step (p 1760) = 5029-9*(u/9) by omega]
    exact initial ⟨u/9,by omega⟩ (by dsimp; omega)
  have h1 := advance p he bound 1720 block0 h0
  have h2 := advance p he bound 1680 block1 h1
  have h3 := advance p he bound 1640 block2 h2
  have h4 := advance p he bound 1600 block3 h3
  have h5 := advance p he bound 1560 block4 h4
  have h6 := advance p he bound 1520 block5 h5
  have h7 := advance p he bound 1480 block6 h6
  have h8 := advance p he bound 1440 block7 h7
  have h9 := advance p he bound 1400 block8 h8
  have h10 := advance p he bound 1360 block9 h9
  have h11 := advance p he bound 1320 block10 h10
  have h12 := advance p he bound 1280 block11 h11
  have h13 := advance p he bound 1240 block12 h12
  have h14 := advance p he bound 1200 block13 h13
  have h15 := advance p he bound 1160 block14 h14
  have h16 := advance p he bound 1120 block15 h15
  have h17 := advance p he bound 1080 block16 h16
  have h18 := advance p he bound 1040 block17 h17
  have h19 := advance p he bound 1000 block18 h18
  have h20 := advance p he bound 960 block19 h19
  have h21 := advance p he bound 920 block20 h20
  have h22 := advance p he bound 880 block21 h21
  have h23 := advance p he bound 840 block22 h22
  have h24 := advance p he bound 800 block23 h23
  have h25 := advance p he bound 760 block24 h24
  have h26 := advance p he bound 720 block25 h25
  have h27 := advance p he bound 680 block26 h26
  have h28 := advance p he bound 640 block27 h27
  have h29 := advance p he bound 600 block28 h28
  have h30 := advance p he bound 560 block29 h29
  have h31 := advance p he bound 520 block30 h30
  have h32 := advance p he bound 480 block31 h31
  have h33 := advance p he bound 440 block32 h32
  have h34 := advance p he bound 400 block33 h33
  have h35 := advance p he bound 360 block34 h34
  have h36 := advance p he bound 320 block35 h35
  have h37 := advance p he bound 280 block36 h36
  have h38 := advance p he bound 240 block37 h37
  have h39 := advance p he bound 200 block38 h38
  have h40 := advance p he bound 160 block39 h39
  have h41 := advance p he bound 120 block40 h40
  have h42 := advance p he bound 80 block41 h41
  have h43 := advance p he bound 40 block42 h42
  have h44 := advance p he bound 0 block43 h43
  simp [inside] at h44
