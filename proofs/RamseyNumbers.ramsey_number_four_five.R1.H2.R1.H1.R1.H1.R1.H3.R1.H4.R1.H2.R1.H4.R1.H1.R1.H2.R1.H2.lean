import OMAReductions.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1
import Mathlib
-- Credit: @wholien
-- Resolution checker adapted from the parent reduction by @bigdegenenergy (#360860).
-- Replay only the dependency cone of the empty clause, using compact clause indices.
namespace CubeProof
private def g16Mask : Nat := 0xcb94e332f53ae143a3b6933356490b
private def edgeBit (mask i j : Nat) : Bool :=
  mask.testBit (j * (j - 1) / 2 + i)
private def symEdge (mask i j : Nat) : Bool :=
  if i < j then edgeBit mask i j else edgeBit mask j i
private def bit (v : Nat) : Nat := Nat.shiftLeft 1 v
private def sat (a : Nat → Bool) (p n : Nat) : Prop :=
  ∃ v, (p.testBit v = true ∧ a v = true) ∨ (n.testBit v = true ∧ a v = false)
private def validCl (a : Nat → Bool) (c : Nat × Nat) : Prop :=
  (c.1 &&& c.2 = 0) ∧ sat a c.1 c.2
private def allBitsBelow (nv : Nat) (c : Nat × Nat) : Prop :=
  ∀ v, (c.1.testBit v = true ∨ c.2.testBit v = true) → v < nv
private lemma testBit_bit (v w : Nat) : (bit v).testBit w = decide (v = w) := by
  change (1 <<< v).testBit w = decide (v = w)
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]
private lemma testBit_lor (x y w : Nat) :
    (Nat.lor x y).testBit w = (x.testBit w || y.testBit w) :=
  Nat.testBit_or x y w
private lemma land_comm_local (x y : Nat) : x &&& y = y &&& x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_and, Nat.testBit_and, Bool.and_comm]
private lemma lor_comm_local (x y : Nat) : x ||| y = y ||| x := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_or, Bool.or_comm]
private lemma testBit_eq_false_of_land_zero {x y : Nat} (h : x &&& y = 0) {v : Nat}
    (hx : x.testBit v = true) : y.testBit v = false := by
  have h0 : (x &&& y).testBit v = false := by rw [h]; simp
  rw [Nat.testBit_and, hx, Bool.true_and] at h0
  exact h0
private lemma exists_pow_two_of_land_pred_zero :
    ∀ d : Nat, d ≠ 0 → d &&& (d - 1) = 0 → ∃ v : Nat, d = 2 ^ v := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hd hland
    by_cases h1 : d = 1
    · exact ⟨0, h1⟩
    have hmod : d % 2 = 0 := by
      by_contra hodd
      let k := d / 2
      have hdk : d = 2 * k + 1 := by omega
      have hkp : 1 ≤ k := by omega
      have hpred : d - 1 = 2 * k := by omega
      have heq : d &&& (d - 1) = 2 * k := by
        apply Nat.eq_of_testBit_eq
        intro i
        cases i with
        | zero =>
          rw [Nat.testBit_and, hpred]
          simp [Nat.testBit_zero]
        | succ j =>
          rw [Nat.testBit_and, hpred, hdk, Nat.testBit_succ, Nat.testBit_succ]
          have h1' : (2 * k + 1) / 2 = k := by omega
          have h2' : (2 * k) / 2 = k := by omega
          rw [h1', h2', Bool.and_self]
      rw [hland] at heq
      omega
    let k := d / 2
    have hdk : d = 2 * k := by omega
    have hknz : k ≠ 0 := by omega
    have hkland : k &&& (k - 1) = 0 := by
      apply Nat.eq_of_testBit_eq
      intro i
      have hi : (d &&& (d - 1)).testBit (i + 1) = false := by rw [hland]; simp
      rw [Nat.testBit_and, Nat.testBit_succ, Nat.testBit_succ] at hi
      have hd1 : d / 2 = k := by omega
      have hd2 : (d - 1) / 2 = k - 1 := by omega
      rw [hd1, hd2] at hi
      rw [Nat.testBit_and, Nat.zero_testBit]
      exact hi
    obtain ⟨v, hv⟩ := ih k (by omega) hknz hkland
    refine ⟨v + 1, ?_⟩
    rw [hdk, hv, pow_succ']
private def resStep : Nat × Nat → Nat × Nat → Option (Nat × Nat)
  | (p1, n1), (p2, n2) =>
    let d1 := Nat.land p1 n2
    let d2 := Nat.land n1 p2
    match Nat.beq d2 0 with
    | true =>
      match Nat.beq d1 0 with
      | false =>
        match Nat.beq (Nat.land d1 (Nat.sub d1 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d1, Nat.xor (Nat.lor n1 n2) d1)
        | false => none
      | true => none
    | false =>
      match Nat.beq d1 0 with
      | true =>
        match Nat.beq (Nat.land d2 (Nat.sub d2 1)) 0 with
        | true => some (Nat.xor (Nat.lor p1 p2) d2, Nat.xor (Nat.lor n1 n2) d2)
        | false => none
      | false => none
private lemma resDir_sound {a : Nat → Bool} {c1 c2 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2)
    (hd2 : c1.2 &&& c2.1 = 0) (hd1ne : c1.1 &&& c2.2 ≠ 0)
    (hpow : (c1.1 &&& c2.2) &&& ((c1.1 &&& c2.2) - 1) = 0) :
    validCl a ((c1.1 ||| c2.1) ^^^ (c1.1 &&& c2.2), (c1.2 ||| c2.2) ^^^ (c1.1 &&& c2.2)) := by
  set d1 := c1.1 &&& c2.2 with hd1def
  obtain ⟨v, hv⟩ := exists_pow_two_of_land_pred_zero d1 hd1ne hpow
  have hdv : ∀ w, d1.testBit w = decide (v = w) := by
    intro w; rw [hv, Nat.testBit_two_pow]
  have hp1v : c1.1.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.1
  have hn2v : c2.2.testBit v = true := by
    have h : d1.testBit v = true := by rw [hdv]; simp
    rw [hd1def, Nat.testBit_and, Bool.and_eq_true] at h
    exact h.2
  have hn1v : c1.2.testBit v = false := testBit_eq_false_of_land_zero h1.1 hp1v
  have hp2v : c2.1.testBit v = false := by
    have h0 : (c2.1 &&& c2.2).testBit v = false := by rw [h2.1]; simp
    rw [Nat.testBit_and, hn2v, Bool.and_true] at h0; exact h0
  constructor
  · apply Nat.eq_of_testBit_eq
    intro w
    rw [Nat.zero_testBit, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_xor,
        Nat.testBit_or, Nat.testBit_or, hdv]
    by_cases hvw : v = w
    · subst hvw
      simp [hp1v, hn2v, hn1v, hp2v]
    · simp only [decide_eq_false hvw, Bool.xor_false]
      have h12 : (c1.1 &&& c1.2).testBit w = false := by rw [h1.1]; simp
      have h22 : (c2.1 &&& c2.2).testBit w = false := by rw [h2.1]; simp
      have h12' : (c1.1 &&& c2.2).testBit w = false := by rw [← hd1def, hdv]; simp [hvw]
      have h21' : (c1.2 &&& c2.1).testBit w = false := by rw [hd2]; simp
      rw [Nat.testBit_and] at h12 h22 h12' h21'
      revert h12 h22 h12' h21'
      cases c1.1.testBit w <;> cases c2.1.testBit w <;>
        cases c1.2.testBit w <;> cases c2.2.testBit w <;> simp
  · cases hav : a v
    · obtain ⟨w, hw⟩ := h1.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨_, ha⟩ | ⟨hn, _⟩
        · rw [hav] at ha; cases ha
        · rw [hn1v] at hn; cases hn
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
    · obtain ⟨w, hw⟩ := h2.2
      have hne : v ≠ w := by
        rintro rfl
        rcases hw with ⟨hp, _⟩ | ⟨_, ha⟩
        · rw [hp2v] at hp; cases hp
        · rw [hav] at ha; cases ha
      refine ⟨w, ?_⟩
      rcases hw with ⟨hp, ha⟩ | ⟨hn, ha⟩
      · left; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hp]; simp
      · right; refine ⟨?_, ha⟩
        rw [Nat.testBit_xor, Nat.testBit_or, hdv, decide_eq_false hne, hn]; simp
theorem resStep_sound {a : Nat → Bool} {c1 c2 c3 : Nat × Nat}
    (h1 : validCl a c1) (h2 : validCl a c2) (hres : resStep c1 c2 = some c3) :
    validCl a c3 := by
  rcases c1 with ⟨p1, n1⟩
  rcases c2 with ⟨p2, n2⟩
  unfold resStep at hres
  dsimp only at hres
  cases he1 : Nat.beq (Nat.land n1 p2) 0 with
  | true =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | true => rw [he2] at hres; cases hres
    | false =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land p1 n2) (Nat.sub (Nat.land p1 n2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        exact resDir_sound h1 h2 (Nat.eq_of_beq_eq_true he1)
          (Nat.ne_of_beq_eq_false he2) (Nat.eq_of_beq_eq_true he3)
  | false =>
    rw [he1] at hres; dsimp only at hres
    cases he2 : Nat.beq (Nat.land p1 n2) 0 with
    | false => rw [he2] at hres; cases hres
    | true =>
      rw [he2] at hres; dsimp only at hres
      cases he3 : Nat.beq (Nat.land (Nat.land n1 p2) (Nat.sub (Nat.land n1 p2) 1)) 0 with
      | false => rw [he3] at hres; cases hres
      | true =>
        rw [he3] at hres; dsimp only at hres
        injection hres with h3; subst h3
        have hcomm : p2 &&& n1 = n1 &&& p2 := land_comm_local _ _
        have hsym := resDir_sound h2 h1
          (by rw [land_comm_local]; exact Nat.eq_of_beq_eq_true he2)
          (by rw [hcomm]; exact Nat.ne_of_beq_eq_false he1)
          (by rw [hcomm]; exact Nat.eq_of_beq_eq_true he3)
        rw [lor_comm_local p2 p1, lor_comm_local n2 n1, hcomm] at hsym
        exact hsym
private inductive BTree (α : Type) where
  | leaf (v : α)
  | node (l r : BTree α)
private def BTree.mkD {α : Type} (a : α) : Nat → BTree α
  | 0 => .leaf a
  | d + 1 => let sub := BTree.mkD a d; .node sub sub
private def BTree.get {α : Type} : BTree α → Nat → α
  | .leaf v, _ => v
  | .node l r, k =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => l.get (Nat.shiftRight k 1)
    | false => r.get (Nat.shiftRight k 1)
private def BTree.set {α : Type} : BTree α → Nat → α → BTree α
  | .leaf _, _, x => .leaf x
  | .node l r, k, x =>
    match Nat.beq (Nat.land k 1) 0 with
    | true => .node (l.set (Nat.shiftRight k 1) x) r
    | false => .node l (r.set (Nat.shiftRight k 1) x)
private def BTree.All {α : Type} (P : α → Prop) : BTree α → Prop
  | .leaf v => P v
  | .node l r => l.All P ∧ r.All P
private lemma BTree.all_mkD {α : Type} {P : α → Prop} {a : α} (ha : P a) :
    ∀ d, (BTree.mkD a d).All P
  | 0 => ha
  | d + 1 => ⟨BTree.all_mkD ha d, BTree.all_mkD ha d⟩
private lemma BTree.get_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k, P (t.get k)
  | .leaf v, hv, _ => hv
  | .node l r, ⟨hl, hr⟩, k => by
    unfold BTree.get
    cases Nat.beq (Nat.land k 1) 0
    · exact r.get_all hr _
    · exact l.get_all hl _
private lemma BTree.set_all {α : Type} {P : α → Prop} :
    ∀ (t : BTree α), t.All P → ∀ k x, P x → (t.set k x).All P
  | .leaf _, _, _, _, hx => hx
  | .node l r, ⟨hl, hr⟩, k, x, hx => by
    unfold BTree.set
    cases Nat.beq (Nat.land k 1) 0
    · exact ⟨hl, r.set_all hr _ _ hx⟩
    · exact ⟨l.set_all hl _ _ hx, hr⟩
private def filterMaskAux {α : Type} : Nat → List α → List α → List α
  | _, [], acc => acc.reverse
  | m, c :: cs, acc =>
    match Nat.beq (Nat.land m 1) 0 with
    | true => filterMaskAux (Nat.shiftRight m 1) cs acc
    | false => filterMaskAux (Nat.shiftRight m 1) cs (c :: acc)
private def filterMask {α : Type} (m : Nat) (cs : List α) : List α :=
  filterMaskAux m cs []
private lemma mem_filterMaskAux {α : Type} :
    ∀ (cs acc : List α) (m : Nat) (x : α),
      x ∈ filterMaskAux m cs acc → x ∈ cs ∨ x ∈ acc
  | [], acc, _, x, hx => by
    simp [filterMaskAux] at hx
    exact Or.inr hx
  | c :: cs, acc, m, x, hx => by
    unfold filterMaskAux at hx
    cases h : Nat.beq (Nat.land m 1) 0
    · rw [h] at hx
      rcases mem_filterMaskAux cs (c :: acc) _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · rcases List.mem_cons.mp h2 with rfl | h3
        · exact Or.inl List.mem_cons_self
        · exact Or.inr h3
    · rw [h] at hx
      rcases mem_filterMaskAux cs acc _ x hx with h1 | h2
      · exact Or.inl (List.mem_cons_of_mem c h1)
      · exact Or.inr h2
private lemma mem_filterMask {α : Type} {m : Nat} {cs : List α} {x : α}
    (hx : x ∈ filterMask m cs) : x ∈ cs := by
  rcases mem_filterMaskAux cs [] m x hx with h | h
  · exact h
  · cases h
private def loadTreeAux {α : Type} : BTree α → Nat → List α → BTree α
  | t, _, [] => t
  | t, idx, c :: cs => loadTreeAux (t.set idx c) (idx + 1) cs
private lemma loadTreeAux_all {α : Type} {P : α → Prop} :
    ∀ (cs : List α) (t : BTree α) (idx : Nat),
      t.All P → (∀ c ∈ cs, P c) → (loadTreeAux t idx cs).All P
  | [], _t, _, ht, _ => ht
  | c :: cs, t, idx, ht, hcs =>
    loadTreeAux_all cs (t.set idx c) (idx + 1)
      (t.set_all ht idx c (hcs c List.mem_cons_self))
      (fun x hx => hcs x (List.mem_cons_of_mem c hx))
private def loadTree (depth : Nat) (cs : List (Nat × Nat)) : Option (BTree (Nat × Nat)) :=
  match cs with
  | [] => none
  | c0 :: _ => some (loadTreeAux (BTree.mkD c0 depth) 0 cs)
private lemma loadTree_all {P : (Nat × Nat) → Prop} {depth : Nat} {cs : List (Nat × Nat)}
    {t : BTree (Nat × Nat)} (hcs : ∀ c ∈ cs, P c) (hload : loadTree depth cs = some t) :
    t.All P := by
  cases cs with
  | nil => simp [loadTree] at hload
  | cons c0 rest =>
    simp only [loadTree, Option.some.injEq] at hload
    subst hload
    exact loadTreeAux_all (c0 :: rest) (BTree.mkD c0 depth) 0
      (BTree.all_mkD (hcs c0 List.mem_cons_self) depth) hcs
private inductive BitStream where
  | mk (cur rem : Nat) (chunks : List Nat)
private def BitStream.next (bits mask perChunkM1 : Nat) : BitStream → Option (Nat × BitStream)
  | .mk cur rem chunks =>
    match rem with
    | 0 =>
      match chunks with
      | [] => none
      | w :: ws => some (Nat.land w mask, .mk (Nat.shiftRight w bits) perChunkM1 ws)
    | r + 1 =>
      some (Nat.land cur mask, .mk (Nat.shiftRight cur bits) r chunks)
private def runChain (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (acc : Nat × Nat) (fuel : Nat) : Option ((Nat × Nat) × BitStream) :=
  match fuel with
  | 0 => none
  | f + 1 =>
    match st.next bits mask perChunkM1 with
    | none => none
    | some (tok, st1) =>
      match tok with
      | 0 => some (acc, st1)
      | sl + 1 =>
        match resStep acc (t.get sl) with
        | none => none
        | some acc' => runChain bits mask perChunkM1 t st1 acc' f
private lemma runChain_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat}
    {t : BTree (Nat × Nat)} (ht : t.All (validCl a)) :
    ∀ fuel st acc res st', validCl a acc →
      runChain bits mask perChunkM1 t st acc fuel = some (res, st') → validCl a res
  | 0, _, _, _, _, _, h => by simp [runChain] at h
  | f + 1, st, acc, res, st', hacc, h => by
    unfold runChain at h
    cases hnext : st.next bits mask perChunkM1 with
    | none => rw [hnext] at h; cases h
    | some p =>
      rcases p with ⟨tok, st1⟩
      rw [hnext] at h
      cases tok with
      | zero =>
        simp only at h
        injection h with hEq
        have : acc = res := congrArg Prod.fst hEq
        exact this ▸ hacc
      | succ sl =>
        dsimp only at h
        cases hres : resStep acc (t.get sl) with
        | none => rw [hres] at h; cases h
        | some acc' =>
          rw [hres] at h
          have hacc' : validCl a acc' := resStep_sound hacc (t.get_all ht sl) hres
          exact runChain_sound ht f st1 acc' res st' hacc' h
private def runSteps (bits mask perChunkM1 : Nat) (t : BTree (Nat × Nat)) (st : BitStream)
    (steps : Nat) (chainFuel : Nat) : Bool :=
  match steps with
  | 0 => false
  | s + 1 =>
    match st.next bits mask perChunkM1 with
    | none => false
    | some (dstTok, st1) =>
      match dstTok with
      | 0 => false
      | dst + 1 =>
        match st1.next bits mask perChunkM1 with
        | none => false
        | some (firstTok, st2) =>
          match firstTok with
          | 0 => false
          | h0 + 1 =>
            match runChain bits mask perChunkM1 t st2 (t.get h0) chainFuel with
            | none => false
            | some ((p, n), st3) =>
              match Nat.beq p 0, Nat.beq n 0 with
              | true, true => true
              | _, _ => runSteps bits mask perChunkM1 (t.set dst (p, n)) st3 s chainFuel
theorem runSteps_sound {a : Nat → Bool} {bits mask perChunkM1 : Nat} :
    ∀ steps t st cf, t.All (validCl a) →
      runSteps bits mask perChunkM1 t st steps cf = true → False
  | 0, _, _, _, _, h => by simp [runSteps] at h
  | s + 1, t, st, cf, ht, h => by
    unfold runSteps at h
    cases h1 : st.next bits mask perChunkM1 with
    | none => rw [h1] at h; cases h
    | some p1 =>
      rcases p1 with ⟨dstTok, st1⟩
      rw [h1] at h
      cases dstTok with
      | zero => cases h
      | succ dst =>
        dsimp only at h
        cases h2 : st1.next bits mask perChunkM1 with
        | none => rw [h2] at h; cases h
        | some p2 =>
          rcases p2 with ⟨firstTok, st2⟩
          rw [h2] at h
          cases firstTok with
          | zero => cases h
          | succ h0 =>
            dsimp only at h
            cases h3 : runChain bits mask perChunkM1 t st2 (t.get h0) cf with
            | none => rw [h3] at h; cases h
            | some p3 =>
              rcases p3 with ⟨⟨p, n⟩, st3⟩
              rw [h3] at h
              dsimp only at h
              have hcl : validCl a (p, n) := runChain_sound ht cf st2 (t.get h0) (p, n) st3 (t.get_all ht h0) h3
              cases hb1 : Nat.beq p 0 <;> cases hb2 : Nat.beq n 0
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · rw [hb1, hb2] at h; exact runSteps_sound s _ st3 cf (t.set_all ht dst (p, n) hcl) h
              · have hc1 : p = 0 := Nat.eq_of_beq_eq_true hb1
                have hc2 : n = 0 := Nat.eq_of_beq_eq_true hb2
                obtain ⟨v, hv⟩ := hcl.2
                rw [hc1, hc2] at hv
                simp at hv
private def checkInline (depth bits mask perChunkM1 steps fuel m : Nat) (L C : List (Nat × Nat))
    (chunks : List Nat) : Bool :=
  match loadTree depth (filterMask m (L ++ C)) with
  | none => false
  | some t => runSteps bits mask perChunkM1 t (.mk 0 0 chunks) steps fuel

private theorem refuteInline (depth bits mask perChunkM1 steps fuel m : Nat) (L C : List (Nat × Nat))
    (chunks : List Nat)
    (h : checkInline depth bits mask perChunkM1 steps fuel m L C chunks = true)
    (a : Nat → Bool)
    (hL : ∀ cl ∈ L, validCl a cl)
    (hC : ∀ cl ∈ C, validCl a cl) : False := by
  have hAll : ∀ cl ∈ filterMask m (L ++ C), validCl a cl := by
    intro cl hcl
    rcases List.mem_append.mp (mem_filterMask hcl) with h1 | h2
    · exact hL cl h1
    · exact hC cl h2
  unfold checkInline at h
  cases hload : loadTree depth (filterMask m (L ++ C)) with
  | none => rw [hload] at h; cases h
  | some t =>
    rw [hload] at h
    exact runSteps_sound steps t _ fuel (loadTree_all hAll hload) h

private def traceData : List Nat := [
  0x40b3fe01240c00040a4044024034071bd40b0004094033cd40a0004084024073cc4090004074024063cb4080004064023ca4070004053fe4013c94060004013fe3c84050004013fd0044040004013fd0024030004013fd0014020003fe3c7401,
  0xe336e4160003ff3fd40f40141141310f0fe0fc0fd2ef4150004132ee2f00be4140003ff40140f10e4130003ff3fe40b14d4120003ff3fd40111041100040f40100341000040d40240340740a1bc40f00040b3fe01140e00040b3fe01040d000,
  0x29f38a0990cc2bd41d0004114013fd4002d10e03a50fe17b37c41c0003fd4040f40f91d941b00040e40d40c1fd1fb02441a00024a26301d41900040d40c03604304d1fb4180003fe40b41213b0b20b12e84170003fd40f4014114130fc0fe0e5,
  0x1802fa2f62f90cd4200003ff4114120cc0ca2c82f618041f00040b4004133ff41141204f41b41d18e1a61922da2d42d01560de0952d20992bd0cc0ca2c82b42f60ce41e0004013fd4003ff4114133a50fe16417b15e37c29c29e2a11a30c3095,
  0x3ff0cb0cc18b2b74240001631791742a64230001a319f1912dc4220004013fd4004113ff4124203a50fe16417b15e37c29c29e2a11a30c20c50c309538a0cb2e42ed2ec0cd42100040040b41141218e1a61922da2d42d041c1560de09541f2c6,
  0x1562d14290003fe40b13b14514629e42800041142539318e1a61922d44270003fe40a40d40b41112b41802401d0a30a40a112504f03741a1f30301fc13424f08d41e41942109742242342442539318e1a61922d442600016417b15e2a1425000,
  0x41040740239b20242d1c101a39e42e00040a40e40d40c08206e08721221b32906642d0003fe13c14729c1622a12a615d42c0004002d01902d42dc18d42b00040b4001551562d142a00040c41240b40002402842720320501c30a428392155,
  0x2d11900de38f2fa0b80d03764310003fe3ff41214e42b42c15739243000040240740a40f40340440b3fd4103ff3fe02812b4184261d80071ce0061be00d02401d0a30a40a11250f40ae41902d02e1d324f0f108d09742b42e15742c42914e42f,
  0x40041241108d42f02812b4184261d80071ce0061be00d0240a30a40a112502d02e1d30f142e14e01b30a13442842a4300952c818043113c14729c29e37c1620c315738f2ed38a0d40d038b4320003fe3ff41140041214e2c81803a43751572d0,
  0x42a2af0cf2ba0eb1d11bf4340950b04351571994293911470b416b2a64360004002d02d12d20de4350004114122672c80ce1134333752e815e4340003fe40f41313c14729c29e0ff1030b52ea4330003fd40240740a40f4034044103ff40b3fe,
  0xb02ad4351811a71551992fd43800040f4040071d12440eb4370003fd40a4033fe40f3ff41040b41141340440740241242f0a312b4184261d80a11254324190e72bd0ca0cc08d0280071ce0061be00d0240a41d30f142e01501b30a018134428,
  0xcc0ca2ba09e24f0292032671fb2051374351a71551571972de2f718d4390003fe40240740a41040340440f3ff41141340b41242f02812b4184261d80071ce0061be01d0a30a40a112508d4324190e72bd0ca43702c1824362ba02909e267095,
  0x4184261d80071ce42f43843a02c02d43741943b00041040340440f4114130284181d80071ce01d43902e24c24f0e709e2bd2452ba18243a00040441040240340740a40f3ff41141340d40c40b4124181d80061be02401d0284190e74372bd182,
  0xfc16529829c29b0bc4400001621632ac2aa2a50b343f00040f3fd40a40341040740200600d1be1c130701b0f130a43e00040340440f1ce1cd00743d00040340440f02d04a1ce1cd00743c0003fe40b41040f40440301d02812b0a30a40a1125,
  0x41340012b0a40a112502801d02443b24e24b43c24d0ae1340a91fc03243d02e24c08d0b043e1d91d80fb0f103d3071d10ed43f44044144238e1911902cf2e30d32d84430004001931962cf2d02e30df4420003ff4110cb1802c844100040f401,
  0x19a2f844700040e40d41a1fe0294460003fe40b4104043fd40740240a40340e40d4130b008d0a90ae12b0a40a11251cd1d802e44143f1d900f0fb0f11be1c21c313a1fe4441903a038e0924404450004002cf2d01544440003fe40b40d410404,
  0x600d1be1c101b44b00040a4030fb0f11c344a0004002cf2d00d744900040b40f3fd40a4034104074023ff3fe41140e0b00a91340ae44312b0a40a112544500600d1be1c114e01b2c844603343d02d02e44143e20b183447444448000413190,
  0xcf39a2ba1aa1b109127527335208644f00002a02e43d44e00040b44312b0a31340a944c44b26802a02e43d44d00040d0450400321fc44c0003fe40b40440f3fd40a4034104074020a913444312b0a40a112544844919341a44602913a44a1d9,
  0x32539e08113a39c20b01a45100040140e3ff41040f40440d40c0cc0ca10f2b439a1aa1b127334001f1d835200708206d3250780842194500004104043fd40140e4114133ff44e26809908e25b03343d02d24f17c01f17d2af1d82ad0f42bd10f,
  0x70b045334a45201e45445534005305621245600040e40d40c40407f08021b28332506845500041040435232307f07b2834540004104040b045135232308145300040f3fd40200d00634c34a05c07e07f1df45200040f3fd40440e00d007082,
  0x1b39e39b42d45900040440a40340e41040740202b01f1d124d03744613a01b1c339e00842d39a30e05e4580003fd40f40340a4114134104074020061be00d44f0b002d45044e2bd09945601f24d03741a44642101b1c145700040f40e40d40a,
  0x22a45d00040a40305e05131234033b06245c0003fe40b41040444312b0a41251d81d901f44a24d13a03744645b00040f40a4074034023fd40e02d44f0b044e00600700d1be4570f40f945845334a45920b30a01a39e42d08035245a00041013a,
  0x4024103fe40a4031250a40a344344d44f08d44e12b0a102d45b00600700d3be45a1be03341a44601e13a01b24d44a1c345d02b03a39b20242d3bf3123c10530653c223045e00040440e40a4034104074021d00080ea39a45c30b30e061053065,
  0x24f0a424d12b1c30f145d42d03a31220206105306501321f27423007e4620003fe40b12504503241844c41a13401e24d4610003fe40b12b0a412544d45f04503241841a24d01e46000040e40d40a44345e1f443d03345f00040b40f3fd401407,
  0x41040440f3fd40a4074034021d800600700d1be01b4664670003fe40b4100a412524d12b0a139b46201a20203a46346446546600040a40d40e05305805621246500034027427107c46400008606d0752344630003fe40b41040a40340c39b125,
  0x3ff3fe4104074024114013fd1a61a32fe14e4241c10973a50fe17b10a29e46a00018417e1832b246900040a40d40e3fe40b1250a412b46144e41a01e4431f403024f08d24d0a14604354460a34674211a30974244271631792a72a60c7468000,
  0x9224646d0004013fd01e0fe42517b29f29c09217124646c0003fe40b40e40d41341140f40a4034044104074023fd4431f412b41a03001e4460a446144e4600a30a112543524d24f1a608d4681fc19b4692fb1181be46a01b1d81c100d46b000,
  0x1b1c100d1d81d946f0f10951c24702f639f0cb18015e1602f73721a516237d4710003ff4114120ca17f2c61802b92f91504700004124412f617f2fa19d2d81a546f0004002d02d219d46e00041140001e03a46c3a51a619218e2d02d22d419d,
  0x4024003fd40440a4030fe0c90c41091be01b1581c12f200d1541d91c20f147200040d40e3fe40b4074023fd41040440a4033ff4124111250a10a446012b41a01e4431f446b0ae0301341fc08d46d24e46e44646144e0a319218e0df1220e21be,
  0x4104040a412b46144e4430a312541a1f401e46b47325b26809e0e72451d802b4740003fe40b40a40d40e4114013fd4431f412b41a03046b1341fc0ae01e4460a446144e4600a112508d46d24e46e4713a50fe47229f29c171473000401410407,
  0x8332647900040432535327408447800040f3fd4040f400725f1d10eb4770003fe40b41040426843d1250ae13409e4751d802b01f2454760003fd40f4114133ff40140e40400700d0e739c2bd10f39a0830813254750003fe40b40e40d40a40f,
  0x41008208332647b0003fe40f41140b40140e4133ff43d12541b0e74752bd1340ca10f4502af39a0951b11aa2ad34017d47a0003fe40b4043fd40f41141340140e3ff41043d12526847624f01f01e1d800700d0f40e72bd10f39a1aa478082,
  0x24e03747d34a47f46532305905521b48000034034208047f0003fe40f3fd41040b00d00712547c24e03747d34a45539c32613446534047e00040f3fd40400d00747b32534205747d00040f3fd40400d00743d01f01e45247b32535347805947c,
  0xa112546046144e47403343d02d47908d4821d801f03724e4830003fe40b40f3fd40441047943d12500600700d47a47e0ae0f948001f01e48147b32508105732632927408648200040e40c40234a33407e07f05c1df48100041040440e40d40c,
  0x3fe3fd40b12b0a40a30a144348326641843d1254194840f426547502913424f08d47a4850003fe40b41040412b0a40a30a14434832664181254191d804f02b03724441a09e24f08d45b41b43541d1a64840003fe40b41040444312b0a30a4,
  0x40e40d40c3fd4104041fd2650370f41d84880003fe40b4104043fd12b0a40a30a144348326641812541943d48601f01e1d82650f44870003fe40b40e40d40c41040412b0a40a30a144348326641843d12541948503002c1fd4370371d8486,
  0x4114013ff40340a40e4104074024430a11250a34834194890f40e72bd10f3050061be00d0a426612b41848801e48702a03802b44625b24401b08d09e1c141e48a0003fe40b4034040a10a34434831254190a426612b41848801e1cd484030489,
  0x26641848702a48801e48900d0f40e72bd10f39a3051aa03048a47b48c24f1340a909e39c26c07448d0003fe40f4133fd41140b0f40a30e72bd12b0a112508d48b13409e43e24403a48c0003ff4131aa0ca3402af1b148b00040f4133fd3fe40b,
  0x5707833f21a06c49000040408308132548f00040140e40a3ff40d40c41040f40440324b10f39a3051aa02e33f34108608807a21906a06c2701ec06407d0071e248e0003fe3fd40f41141340140e40a4033ff40b12b0a30a40a1125443483419,
  0x1e905e05123933f0714960000830742394950004104022754650511de4940000660540672754930003fe40b41141340f40440312524b24e0ae1340a948e2bd0e91ce02e49134e34c34d08849200041040440248f49032508205e1dd49100040d,
  0x4910fb0e90fa30a2bd39c13a1aa08308133f33732408849800040e40a4044033ff40140f4114133051ce25710f0e90972bd4970003fe40b40a40440340f40e40c40241012524b49224d02d03c3953051ce00500700e4933344954940650641de,
  0x40b40e40d40412b0a30a139d21c33a0f10fb45539728207606932549a0003fe40b40e4040a412b0a112548d02641a03424b46102724e0a349649702d02e24d0ae13449834c34d08808433632413a44a49900040f4114133ff40c40424d24e,
  0x4a700040b0174a600040b0164a50003fd00f4a40003fd00d4a30003fd00c4a200040f0074a100040f0064a000040f00549f00040a40740340249b49d30b49c06549e00005f05b23d49d00040a40740340230b27806449c00008706007d27849b,
  0x40f0fc4b60003fd0f94b50003fd0f84b40003fd0f74b30003fd0f44b200040f0e94b100040f0e84b000040f0e74af00040f0e64ae0003fd4010e54ad0004010e44ac00040140f0e34ab0003ff0cc4aa0003ff0cb4a90003ff0ca4a800040b018,
  0x3fd1224c50003fd1204c400040f1194c300040f1184c200040f1174c100040f1164c00004013ff10f4bf0003fd10b4be0003fd10a4bd0003fd1094bc0003fd1064bb00040f1014ba00040f1004b900040f0ff4b80003fd4010fe4b7000401,
  0x4d500040b1534d40003fe3ff14e4d300040b1464d200040b1454d100040b13f4d00003fe13c4cf0003fe40b13b4ce00040b1344cd00040b1334cc00040b12d4cb00040b12b4ca0003fe1264c90003fe40b1254c80003fd1244c70003fd1234c6,
  0x4e200040340a40e1c44e100040340a1c34e000040340a1c24df0004024074101c14de0004024074101c04dd0004024071bf4dc00040240340740a1be4db0003ff1a94da0003ff1a84d90003ff17d4d80003ff17c4d700040b1564d600040b155,
  0x1d34f00004101d24ef0004041d14ee0004041d04ed0004031cf4ec0004034041ce4eb0004044031cd4ea0004031cc4e90004021cb4e80004024101ca4e70004024044101c94e60004021c84e50004024101c74e40004044021c64e30004101c5,
  0x1e44fe0004031e34fd0004034041e24fc0004044031e14fb0004031e04fa0004021df4f90004024101de4f80004024044101dd4f70004021dc4f60004024101db4f50004044021da4f40004041d94f30004044101d84f20004101d54f1000410,
  0x40a1f550c00040a40d40e1f450b00040a40d1f350a0004071f25090004071f15080004071f050700040740d1ef50600040740d1ee5050004041ed5040004044101ec5030004101e95020004101e75010004101e65000004041e54ff000404,
  0x51b00040c20551a00040c20351900040c20151800040c20051700040d1ff51600040d40e1fe51500040c40d40e1fd51400040d1fc51300040c40d1fb51200040d1fa51100040c40d1f951000040a1f850f00040a40e1f750e00040a40e1f650d,
  0x21552900040a40e21452800040a21352700040a40d40e21252600040a40d21152500040721052400040720f52300040720e52200040740d20d52100040740d20c52000040e20b51f00040c20a51e00040e20951d00040c40e20851c00040e206,
  0x40c40e22553700040e22453600040c22353500040c22153400040c21f53300040c21e53200040d21d53100040d40e21c53000040c40d40e21b52f00040d21a52e00040c40d21952d00040d21852c00040c40d21752b00040a21652a00040a40e,
  0x4134112bd5460004132bc5450004134112bb5440004134112ba5430004122b85420004122b65410004132b55400004122b353f0004122b053e0004132af53d0004122ae53c0004132ad53b00040e22853a00040c22753900040e226538000,
  0x4002cf5560004002ce5550004002cd5540004002cc5530004002cb5520004122ca5510004122c95500004112c854f0004112c654e0004112c554d0004112c354c0004122c254b0004122c154a0004112c05490004132bf5480004132be547,
  0x4132fb5660004122fa5650004132f85640004002f35630004002f25620004122f15610004134112ef5600004122ed55f0004122ec55e0004132eb55d0004122e855c0004132e555b0004122e455a0004002d25590004002d15580004002d0557,
  0x57300040e30957200040e30857100040340a30657000040340a40e30556f00040340a30456e00040240730356d00040240741030256c00040240730156b00040240730056a00040240340740a2ff5690004112fe5680004114132fc567000411,
  0x58000040431c57f00040e31957e00041031757d00040e31657c00041031457b00040340a31257a00040340a40e31157900040340a31057800040240730f57700040240741030e57600040240730d57500040240730c57400040240340740a30b,
  0x33458f00040e33358e00040c33258d00040c33058c00040c32d58b00040d32c58a00040c40d32b58900040d40e32a58800041032658700040432558600040432458500040441032358400041032258300040432158200041031f58100041031d,
  0x40037959e00040037859d00041137559c00041137459b00041137259a00041137159900041237059800041336f59700041341136e59600041336d59500041236b59400041336a59300040c33759200040e33659100040e33559000040c40e,
  0x41338e5ae00041338d5ad00041138c5ac0004123895ab0004113885aa0004123875a90004113865a80004113855a70004123845a60004134113835a50004133825a40004123805a300041337f5a200040037c5a100040037b5a000040037a59f,
  0x4013be5bd0003fe3ba5bc0004013b95bb0003fe3b15ba0004013b05b90003fe3a75b80004013a65b70004113a55b60004123a35b50004133a15b400041039b5b300040e39a5b200040340a3955b10004024073945b00004134113905af000,
  0x57e5464bf5cd0003fe3fb5cc0004013fa5cb0003fe3f65ca0004013f55c90003fe3f15c80004013f05c70003fe3ea5c60004013e95c50003fe3df5c40004013de5c30003fe3d45c20004013d35c10003fe3cf5c00004013ce5bf0003fe3bf5be,
  0x4a103e4aa4a84bf1894e157e2b401a0fa31a0664955cf0000a148d02602749902408d4ca41a0340a44c824e0b049e51a13a24b4610a324d0ae4cd0a95cd49849102e0fb0fa5b156e31a0740810630664fe27c0ea5ce0000a349a02e4eb0fb4b1,
  0x4ca49902451a0a40a14c841a03424b46124e0a308d0b013a49e5ce02d03e5b14eb4a10fb4b15cf5460ae0975404da33f5d35d40005d253006c06a5045d300051a5d15d001a31807e06a58c27705a5d20000664955d100049053150406a5d0000,
  0x7d07b4fc5da00051a28645539c33a01c51903d4ee2450ed5d900003424b02724e5d60a908e13224d02d4eb4a14e14bf4155d719359f16516f5952a315d5d80005a418d1a02d65d70005d55b44b616516629b5d60001934495d500048d027026,
  0x4ca02641a0345db01d2660270214eb02e48f34c59134e08513a58544a5dd0000670653515dc00048d4ca02641a0340270a30a40a14c824e24b46149902451a5d45d80994b14eb02d02e24d0ae4cd4915d95da33107707a2845db000455282064,
  0x2641a0345db01d2660270214eb02e02d0224c85dd33a5de5df58639e05707813a27252e06a0682715e000005e08257352158435105406906c2715df0004ca48d02641a5db02101d0340a30a434c34d34e08413a58544a5de0000a40a30a148d,
  0x2101d0340a30a458f34d59134e08413a44a5855e40005e248f58f34d0885e30003543520865e20004ca48d02641a5db02202101d0270a30a40a14c80ae5e05dc57306005f05b58634c35152d0570860682715e10004cd0ae0a40a30a148d4ca,
  0xc65e900052d52b05a5c14f45c25e800007808406c52d5e700008206d58607808452d5e60000a40a30a148d4ca02641a0345db01d2660220210270994b109a4eb02d02e5e15e35e448f35435208206d58607808452d5e50004ca48d02641a5db,
  0x52649306635c5ec5854fe02502e00856e5ed0004b55b64be0c528e5ec00023757f02502e00856e5eb0005e93550830822735840575ea0005e758446508207306d5e626c2384a13db3da3d65e807e1bb5044fb4930664b55b64b74be35c35e28e,
  0x4bf1bb1585b65aa5ec4be1215635f20000845e758f5f10004c835534d0830825840570782732714cd06952e5f00005ee35534d08707d5842710575ef00008808658f5845e75ee00041a02202101d5ea5b258f34d41507e0841bb58446506d075,
  0x210225f05f15840755ef2665b25f35eb03c5f500001d41a0210225ef2664355ed5f400058f0220215f158406d52606607e5b24bf5304654c80ae4cd54e39c4a300e5044eb4a402e4d84db34e01b5191835f25571934475f30004a44db07e415,
  0x5e449702e5f900007506d4650825e62385f752d5e805a3d62763da3db5f80004a107e4fb5044930fb5f700002641a02202101d0340274c85f05f158406d5f40ae4cd5f50825e63534a107e4fb06652e52105a5f60004c802602741a0345f401d,
  0x2735fb0000a908e53d5844650822732715861b10631af49f4a15465b15732c74d805a53b5270971325474e10d100e2b11374de4dd4a75fa0000a10a40a34ca48d5db5f64c802641a03401d2665e55d608e0a90220210275ee5f158406d5f827b,
  0x5054e35c15c95c25ca3d73f73d83f833b3f95fe0004e60375b005105e05a22d03a4e322b5b73aa5055b83a95fd00056902001f5144e60215fc0004ca0a30a40a14c848d02602741a0345db4d701d0210222665f65e55d60a95f934d5fa057081,
  0x5128405252f0690555696004e603d02f04b4e32385865b76010375055b83a93ab3ad24524608d4b12506020005ff5694c824b35502d24d4cd0fa56d6010004c841804a24b24d44c4cd60000056901f5fc4e60235ff00056933f4184e603702b,
  0xa30a40a14c85fe05105228452f05506960234d5b258f4184150310470304e602b0374e35155055065b70085b84a74cd0143a924f51b4df4a04a14db4fd5864e006413a23746e3ab1523ad3ae59d3af6030000a40a30a15fb5b04c84ca5ff5fe,
  0x41826602d44c24d4cd6070005ff5694c84e602b4e360526602d24d4cd56d50600a0ed0335b22464910fa6060005694e602b4e35b75ff5b00375145050470305b85063a90146040513aa33b3ac3ad60500058858e06a6040005fb5ff5695b04ca,
  0x880840522373aa60b00005b07007923760a0004224233a46090005fb0a10a44ca5ff0a36036076004e603d4e304b56902f4c824b24e02d24d0ae4cd0a956d5065095d54a300a0ed4e124544044408d0b019044143f5ae6080005ff5694c8606,
  0x46508607522a60f00005d07123860e0005ff5b05034a04a15bd4db58601b06005e53a2435be3c060d0000a10a40a34ca5fb5b05695ff6036076004e603d02f04b4e35b76080375fd5054635b83a960a60b52f53406c06a0155034db4a260c000,
  0x6114e35b75ff5b060c3aa3a95b850503733f23206005e61201b53006828408909b2536130004db5294a406239d23101c0305186120004e35ff5b060a60f61008406c52d52f4a605e0514db22b4a20090715006110005ff60f5b060e60d610000,
  0x61735058661805b61a0515fd23261b0002840645295794a600857861a00060c08c09b25361900034f5850fb6180005b005e05d60d06106e52661700023823706061600056902b5ff5b061461322b22a06061500005105205552f61400056902b,
  0x57922f06202d35661f00056902b61161c4e35b75b061d46505261460d61634f35007205b50100a5790645374a512f53561e00056902b5ff22b3aa2323a90375b850561d0005ff5b005e0515fd23261c00056902b6116194e35ff5b060c615616,
  0x5b006056902b5ff22a3aa3a95b850503733f4ad4ab5464bf57906223302d03022f50751806901953062000056902b6194e35b75ff5b060c61161b0a225d0ea61c61e06005d34f28661409e22a3aa3413a94ad4ab5b854627b5054bf068037,
  0x62500062308461453422b22d4a65c30713e04db5c44a250062400060e5865034a162300061f56902b4e35b75b060c62161d46505261435058649f6184dd05b4a553462200061c56902b6194e35b75b060c06062005261452f34f0690a2284621,
  0x61962604b03851451550503050601462808d12c2536270ea4db4df4a062900025b25d4ab12a24f62800050650525312a2514ab42842a5b562700056902b5ff5b060c61f62260a60f62406005e62534f5850f14a457b4db4a662600008406c52f,
  0x2a92a415e6310004ab4ad5435cb2d918e2df5b65cc15e3fc2a22a44b863000062e5b62e316415e0952a162f00019218e2d82d309562e0001621711032f562d0004b64b84b929b62c0004e24f30f162b0004a44a24f362a00060c5695ff02b4e3,
  0x44a4e000e1d463519019d4d42dd5ab08a17f18c53f6360006345a518e2d72d90da4d562e6350004c36332d918e5a85ac1866340004d50d85b562f4d16330004ad6314c06304d50d85b562f4d16320004ab4ad5435cb5b45a54b818e2d55cc3fc,
  0x12c08d6385b54d50dd46e5580b013a0a944a44143f4f35ae62c6390004ce4d129c1621714b829f5ae0b04416380004d45b54ce4d14d029c63700062902803851502762a4db01b12c50b01f51408d0a260c4ad4ab6324dd4a70194de4a34f30f1,
  0x12c51408d60c19019d6374dd63941b4b50974f34ed63a2db5a32dd11a4a90b05a655011163b00062c4c049f19d1904d50db46e2d413a18e4e05af62d4b74bb29b63a00062902803851502762a4db01b60c0a26366374dd4c050b02b01f244190,
  0xa260c5574d55b54ce4d159f0c20b929e09e09241944455644916262b4c45af2a115e63d00062902762a4db02803851450b08d0a260c63663b5575524d50d90da5b55564d141b62f63c00062902803850b02b01f0a263624451502762a4db01b,
  0x4de1d44a36410005a55a218e64000009b02762a4db01b12c08d0a260c63d6374dd63e5b54d50dd55809e09241963a46e4f313a44a63f0004c049f0274ce4d129c0c20b90bf29e09e0924191621711902a72f413a11c4e063e00009b62a4db08d,
  0x24b24441803604d12751064300008d0a262960c02702803850b51451502b62a4db01b63c09b63f4ad4ab5464aa4a84bf53f5b20950b053b6406416332e22d91b318e18f5735765b65a85ac4634251861ab3496420004c00d50d64dd2dd4a7190,
  0x43d64e0004650510574f764d0002472482490a964c00008108507b53764b0004a34a14a042d0650864fd64a0004eb50b0336490000266466480004d85ff53c4d764700003b64524464600003403b41a5101276450004ce16e59f6440000a50a2,
  0x62a4db4a60152074dd01f49f4ee5c23d76546554650873d822b65600057605f05b53465500065346564d57661405258624352f06b65400022a3d865300004504a51c65200064f65023304864e6510000315690296500005ff01e64f00003004e,
  0x6594db4de01b58665a61422b22d05a07007653a4fd05c06124165b00057357708506306223665a00065849d57357706706223965900008706007d4f757724108565800002d02c0304a765251751c01404c65602f4f251e4a00154db6570005c1,
  0x6306807652e6610004f24a34a14a04db4de01b65965f58665a6145bd65d5be3c122d3c222e07666000065e05e05d53006e06923f65f00057357707c06606223665e0006594db4de01b65b65c5735775d108053a65d00005e05d53a65c000,
  0x58f6660004e64f20254a04a14a34db4de4a601b65965f58665a6604d701d5f14fd66166266405a58f23e05c6650006144a04db4a651a4a34de01b39758c05c08532f31a66326d2720f16640001324776630004d34f24c84c953f26908e477662,
  0x4e43ec5c666b0006655140360215c54a566866905b05a58f23e0523ed3ec5c64e44f10254a351a01965f22b23207066a0005736675215774a358346506e06122b66900066657366752106b06a2324650554f76680005d106658f66700005a05c,
  0x365bc3bc3bd22e22922f07167000002f65702d02c03066504a6525144a55c502166a66e5b057366902566758c52e05406b22d66f00066551403602166c66d05d22b23207166e00022e66b06907c52e66d00064d05258f66c00022d22e0253ed,
  0x4fc4a167500046564d66c4f758f0596740004a567167222922f07167300057306466122a4f70616720003f43f35c54a566605d05c52d53506a01922f51f3ed5c73ec5c85c64f167100002d02c03002f66f02a04c5b05ff4e64e451451c66c5bb,
  0x3867a00008005d06b52167900067065702d02c03004a6525144a502103667467503867667708005d06b52167800022b23207167700067423022e07d06423260f5f15034fc4a16760006745c54a567323022e07707d3ed0643ec5255c60684f1,
  0x3767667f00058423f66167e00062a4db4a667967b01f4f24a14a34de01567c66605c52d58f58b06a0734fd58424166167d00057357706606258b67c0006743c251462a4db3c167a0374f24a35bd4de5be01b51f67b00067967451c514675677,
  0x4e602401d66068600046562a4db4f239901f01323022e60f51007d03723268500062a4db4a667d67f6816834f24a36840004de01501b67c68207332e58b05f68300058f24205f68200058423f07b07606852e68100006167e68000051401f038,
  0x66107606852568c00068662a4db4a66894a339950301351003768a23022e65568867268b00064d05505952f68a00062a4db4de01551067c03768823024361468900006049d32802461168800062a46568560f23022e4a107d0654fd687000,
  0x5864ad4c835361869300013013235569200024c24a2470a26910004a10130154e14de00e6900004a641a5104e30130154e14de00a68f00022b6773d20373d141a5104e35c05bf68e00068468601f62a4db4a668768b49f4a150250368c68d,
  0x56943d4ea0285bd50b50d5be0383c169646568a5846970003c23c369600003002c02d65767067862a4db4a668404c68601f68d67968e46568a5864f749f4a105c59268f0374e502449d69051769369169435324e0a869500012f61824b4cc694,
  0x7e52b69d00023050306569c0005c75bd5c85be3f33c13f469633e3c469b00056f6984154bf50d4ea62a6974db3c43c524c24a3c60a70945a02562554c14c41544cc0aa5675585590e169a00069504c04a43d6990004ab4ad4bf4ac546698000,
  0x6a14cb2642630ab6a200025626a2690956a10001304cc1352696a000003203343d69f00069569956f69850d50b5b169a04e6520366744a54a75c550e01369b69d33f22f1303ed24c24a33e3ec0a76795c63424f103869e0006745f169c07106a,
  0x4a34db4de01301b6a06a468168006552c24224306e06806d0812712742730a66a500050d62a4db0136a307106a07e52b6a40004a767950d62a4db4ea4a34de6a04d356f69841527435b1424d11475616a24af08e0a927353d1b06a300050b69f,
  0x28706d6a900069556969956f50b50d69869f6a565002502a51c67443d4a54a703602150c50e6a713212f24a6a800024e34213067933e6a70003ed3ee33d3ef6a600069569950b69f56f69850d5695b169e4d701e02102251c6744ea62a4a54a7,
  0x24e24609d6ad00004a6a850b03450e0486524a703c0495705186906ac0004a76a803c04901912f24e34224667909c26d6aa22f2290706ab0000640695316aa0004a74a56a803c04804924b33d2444cc68c0640a009d129518019531069677232,
  0x6796b06ae01951850f6906b10004a149f6a803c0480495d107c06650252f06e6b00006a803c04967723222b07550350268c6af0004a149f6796aa50206506e5316ae0005b16a803c04804904504a65256f50b67466769803450e6a96ac12f6ab,
  0x6a80496ad4eb49f6b14dd4a15695b103c0486796ae01b01c4db50f4a403450b41a0246b206450407633c64512c2462752720a96b30004db4a44a149f57506005e5045386256b20006a80496ad4eb4a149f5695b103c0484a54a741a0346af,
  0x50358467704f6b60005b16a804903c22b0616b16ad4eb4a149f56950267707103453850b06f02422d6b50006a803c04922b3d83d75b10616ad4eb49f6b14dd56904801b01c4db51850f4a45c10345c250b4ed02404f22d58407006f0765386b4,
  0x6b40616b84a64db6b54a406439d02522d07007623258404f6b90006a803c04804941a0346772325036255e76b80006a80496ad4eb4a149f03c0486b36b64a668f6af0346b70006b45b16a804903c22b0616ad4eb4a14db4a46b506453139d068,
  0x6b76b96a80496ad4eb49f6b14dd4a15695b103c04803450b41a5100245c30144e100e6ba06106506e23433b04f64512a1282612492754b10972546bb0004f805d50350207633c5003e65c43e53e26ba0006a80496ad4eb4a15695b103c22b,
  0x6c06c101a01c6ae6c20006a803c04804951850f0136c10006a803c04803425a2586456c00000806b06bf0006b96a80496ad4eb49f6b14dd5b103c0486b76bb6bd51850f0156be0004a101a01c4e100e6bc4f806065c6bd00006506e0825306bc,
  0x4d301c13757e55053f4a40fb1871ad0894db1ea5434a669056e6c354d0ea09c4dc12f6c44d04d12ab15d1741752e96c500036636517a6c40001ae11454f5480a66c30006a80496ad4eb4a149f5695b16b14dd6b96bf6be4ad4ab69856f4e1024,
  0xa06c94d04d12ab3771756ca00036655c15f6c90006c46c64d06c800016817a5962a84bd6c70003692ac4bd6c60006a80485b16c20546ad0495696740244eb4a146568a5034f705d49d6934c85923534e113201a23d03c2384d960e58464d49f,
  0x59f29b1b51665b46cb0006a80490485b16c20546ad4eb4a146568a5034f705d5923534e113201a03c23807256967402449d4d95844da64d49f4c86936c54de4dd0fa4a501912f41a57e4a40fb4db6c76c808a08b5415461871ad1504aa543,
  0x6cf0ac0a62836cb6d10006a803c04841a51025a2581276d00004a14e113201a6cd49f6a86ce4de4d301c13759c57e3694be0fb17229d6cf0006cd52f6a80486cc4dd12f6c60ab4a52836cb41a6ce0004b74b65966cd0004d313759c3694bd6cc,
  0x1326cd49f6a84aa18953d0905486d34dd0194d014157e55c11515c55f29d0b66d400001c13757e3693681150c80b50c355f6d30004a14e113201a6cd0ac0fa5464de4aa01c1373a459c57e1964be0fb5b429d1666d20004a14e11326cd52f6a8,
  0x6d06cd0496ad4eb4a146568a5034f705d5b105435303c23807259249d4d95844da64d4e11326ca6d51685b41945a015c17259355b08f1895466d60000246d06a86d16d26d454608f0ab53d3693681871720c80b555e6d50000246d06d14a14e1,
  0x4bf00e0f65400966d94d31376da1746d859541a0ba4a63634db4b36db0003693a417519f3a26da0004de4dd4a76d90001681745956d80006a80496ad4eb4a16c246568a5034f705d5b10540483536d64bf0f65466d70005696a80486c2674024,
  0x4a40fb4db4a668f56e6df0ac08f53d53f18918760c2c41141ac6e03693731726e100017416841455d0b76e00005846dc1896de34f60c0ae5455481146df0006dd3a417417a3646de00019f1961a42de6dd0005406d80966da6dc00049f6a8048,
  0x4ad02449d52f49f6e14dd4a501912f41a57e4a40fb1ea6e20ad6186c44ce4d06cb6e30005d624b6e20006a80490485b16c20546ad4eb4a146568a5034f705d59256964d6744da58403c60e2380726d76db4e113201a02423d49d4d94d301c57e,
  0x6e30b00ab1374de4dd0fa4a501912f41a57e5d84a40ad0a01ea6182446e44ce4b65b55b40d51945566e50006a86cb17016f2a06e40006a80490485b16c20546ad4eb4a146568a5034f705d59256964d6744da58403c60e2380726d76db4e1132,
  0x540486e64ab4b124e3533500ad6e70006a80496ad4eb4a16c246568a5034f705d6d74ad6e524e3500ad6e60006d74ad6a80496ad4eb4a16c246568a50303c4f705d2380720485b105459256967402449d64d52f60e5844da49f6db4e101a132,
  0x5696e801d6a850b03450e0490214eb49f56f00e6d901b0225b103c5840616bc2386e90005696a80480496ad4eb4a16c246567468a0245035844f705d49d6e703404f41a5854a64a44db6e80006a80496ad4eb4a16c246568a5034f705d5b1,
  0x2156f69867403c04926f27460c09c25e6ed00056f56e0084dc4a768c50205c66623b6ec0005696e801d6a850b03450e0490214eb49f56f00e6d901501b4a65b103c04823939606700832e56e0256eb0005695b106106532e39602500856e6ea,
  0x84dc12f35916c16f28a6ef0006eb5696a80486e801d50b02203450e4a60490214eb49f4a156f00e6d90156e903c01b6ea5b16674f86ec02569841567459139d06f5016ed0fb35d10d10428b6ee0005696e801d6a850b03450e4a60486e95f1,
  0x1d56f50b66703402102250e4eb4a649f4a100e6d901b0156e96ea4f86ec0256ef06005e5916f00006a80485696e801d50b02203450e4a60490214eb49f4a156f00e6d90156e903c01b6ea5b16674f86ec5186984156746ee05b0645016ed581,
  0x2d6a803c0480495105185170344a54a70195314de65c0695c76f201f02f3f25915c804202450361168a22f6f300031a4f86f002d6a803c04858124100b0523156f15912400250705ff2296f20000420244e66f10006a803c0480495b15696e8,
  0x2f5c16a80486f54a60154de2204a76525365850766f60006f002f01f6a803c4db4a250368a6256533d75c24ed04a0435906f50006a86f001f3f202f5c103c5c70135c84db5034a468a6256533d75c24ed04a0435906f40004f805d05e0606f0,
  0x6a80485145900346f90004f805d05e6a80486f36f75b36f10155144db0344a25905036256f80005c105d05e0606f06a803c04804901f02f6f46f64a44db4a60154de22057d4a74a16525364ee0690765c252f2373d70523d86f70006f46f0,
  0x6f84f805d05e0606f002d4db4a44a21eb5034bf69868a6256f904a4e601d6fa22f33f0764b04b333c5015460ef6fb0004f805e05d4db4a25036256f901d68a0604a41eb6986f86f002d6a804803441a4a55c35386ba07633c5010ee6486fa,
  0x5034a04a15bd4db5be4a653a51a0196525175364ee6165c10695c252f3d70523d86fe0006f84f805e0606f002d6a803c0480495b36fb4a601b51251a65c53003401a06931a58124100b0523156fc6250705842290216fd00022f2405ff01d6fc,
  0x6f86fd01f02f6fe68a62570022f0345124a54a65387010004f805e6f86f06fd01f02f6fe62505d0606a803c0690765305016ff4db6f94a400904a4ed7000000766a80480494a601b51a68c22001a6ff0006a83c005d05e0606f002d03c048049,
  0x4a74de7050004f76f002d6a80480496fc2400520426f102458d02f60d4a74de7040007024f76a803c0480430345845106f770300070108307c6f002d6a803c04868a64b6250854a54a76fc24165e0345125106f77020006f002d6a80484f805e,
  0x5127086fe70602f05224170900001f0215847080007010807025034a04db5bd4f706008307c6f070370470570601f5ff5b36f102501b5917070006f002d6a803c3c02295be0625287060006f002d6a803c0480496740520426f102458d02f611,
  0x5145100420246f15c15ff4e302f6535c23d770d0006f002d6a803c0486fc03451451004a5c170b41a5125b05ff4e30440606535c23d770c0004a54a653870b0004f750305d70a0006f002d6a804870108007c0837024f75034a05bd4db4a6707,
  0x53007604968c51a01401c57622005d7110004a54a768c7100006a87094a370a68a62570c07d70d03403c04970e0245b200e00a4ee70f0007094a370a68a62570c07607d6f002d6a803c5b04e305d00a5001eb00900b4e570e0006f06a803c048,
  0xee25e34713771500001501452452106c7140007094a370a68a6f002d6a803c04862570c07d7106525177114a64db4a47124e11eb0146797130006a803c04900e00a4ee7120006a80487094a370a68a62570c71065270f03c6f002d51707d069,
  0x7094a370a07808168a6f002d6a803c04804971451051851703401c01a4a57106ae6795e74f522f52401f01d7170217180004a350000b01c6a803c0497124ee5720257153457164c971700026e26d0f21302717160006f002d6a803c04960c0ea,
  0x480494a54a75c501952151a70d03471a71b22922a3ed02f0253ec4e45c671c0006a803c0495ff02102561671b0006257106fc71a0006f002d6a80487094a370a68a7137184e171204a6525144a57100340215e722f71900071305e5765735b0,
  0x1eb71405c71f00033b33c12771e0006a803c0486f002d71c5175c151c65271908206e52606108753046557f2375c202f51e4e601b01d4db3d74a44a23da5046790144e169833b3db71d00071908206e52652f0660610875304656f002d6a803c,
  0x4804968a22d07807607970b6fc5120347220005ff01d7210006f002d6a804871c51c71f5ff01d72000071d71946508262570c0766f002d6a804871c51c03c51706e52652f06606108753004922a02f6f151e01b01c4db51a4a44a271e6984e1,
  0x6a803c04804965251751c7217240244e356b5b749f5b85863a968a22b3aa7250006f002d6a804851c72103c51765272004972223858649f4dd39801572322d23d4650524f77240004db4a407006f07752958506102f5847230007206f002d6a8,
  0x4a15b86af5100347290007254a57206f002d6a803c04804968a22b3aa3a97277265b75b851003471a2325e772800068a7254a57206a804804904a4185f12327270007254a74a57206a803c0480494ee4e349f4a141a6af0347260007206f002d,
  0x6983426a912f72b0006a803c7200497254a572941867772822b2320755034a34a70704a14fc0623154de4a04db01b04a5c56f002d0481d65c600b3ec57231a3ed02f06724172a0006a803c04972022b3aa3a97287254a74a50487265865b749f,
  0x72502d72c12f24b2440a009c72d28527f06472369472e00049f4b30ad32061806472d00072b7284654f70526a804867404a72004924e3533500ad72c0007287254a57206f002d6a803c04922b7294186772320755034a04a14db39e4fc06272a,
  0x2d72f5795294bf69872c4b10f612f69454624b49d4b30244e57300006f072b4657286a804867404a58402f0497204f705259272502d72e4ad69335306412f34872f0006f072b4657286a804867404a58402f0497204f705259258603c238623,
  0x4a45850647314ad35334812f7320007286a803c04972004872b67404a2387300345105c17254a541a4e35c23d73d94654f70525926f002d3db24624412f7310006f072b4657286a804867404a58402f72004958649f4f705259203c62364d725,
  0x6f002d71a0787340007326a80487254a55ff41a0210347216f001f4a772003c04951839e5926904a14db3394a407e5e75ee5047330007254a77206f002d6a803c04804972872b46564d6744f704a6230525865845924a102f73003468f4db529,
  0x4a55ff41a03473571a7330197340815f171002101f4a703c3205814a407331b0093973150257125727360007326a80487254a55ff41a0217217206f003c0497082385860610734a15734fb58f05c7350006a80487254a57325ff41a034721674,
  0x4a24e14a462a5724ed0094e001951c51d0260135077390006a873773800004904803c6f002d7207254a54a77325ff72141a6740340217355f171a08173473301973649f4ee3280094a431e3150257125727370007256f002d6a8048732721674,
  0x84e832757806307406622f23601e73f00073873d4a44a273a4ed00900a4e04df01a30a4de01c73e00065051c4a773c73d00073b5694e602f73c00073802a02548f33173b0007384a256f73965002f51451c4f24e60354a702548f33173a000,
  0x5ff01e51c7424a774300073873e7405ff01e5140224db73d64d74173f56f68402748f32852e08205e0695b324157301b06733a7420004ee4e30274d701e51451c6840386a44ea6816834a374100073864d23122f0830634fd74000073864d00a,
  0x4db7457464a774900007308623774800074473d73e7434db5e77454a77460730862377470005e74f758405e6234fc03851501b5342220667460005e751c64f60f4f758405e62303851501b57b4dd65500b5857450004a54a651d74400073e740,
  0x4f24fd4a306539c22a4a701e51c74d00073864d74a08174b5b358701b4a35154f203474c00073803750b51501f01b23365574b00073864d4f758405e0374fc50b51501f01b53465506623374a00073d7475e77484f758405e62303851404762a,
  0x6508432933800a01a4e175400075265073d51c4a575300074775162a4db4a674c74975075200004703451475100064d08207374f0814fc23706575000073874e03750b51401f04723362a0654fd74f0004e674d02603451474e0007384e662a,
  0x33b75800060f50005c07106a52b5b80143a94e13ac6983ad33b7570007384db75364902e4a44ed00962a7514a251403548f75450050100a4e175533867907e07123975600001a01451875500073848f4db4a44ed0094a20820734fa23958639e,
  0x2e64d7592334a65e760f6554f701b05e51558603375a0004a664902e64d08348f07408103322a4fc51506565501b75900073875364902e64d4db4a44a262a4ed7515b700975664f0265b050975761c2310330745055b80143a94e13ac6983ad,
  0x4f905c01a32932f51f75c0eb34b1384514b52744c84ab41626908a64708d54418318475d15b16c16d2e775e00036028a14b75d0007384f234434345313975c0007387584a675364902e64d75923375a23175174c62a0820654fd75b000738649,
  0x4f550000b76100073848f4ee4a60825e607339e3284a20094df57801375506532e39c75f13a3563430ed7600003553440ec75f00073875375b5ff01e51403348f4ee64901f4d77584a602e64d75174c62a4f20825e60734fd4a323939e06539c,
  0x374a62315350887630007384a149f64d08305e70a5b04f84f500e07d06971056f5714e152102e23323501e03375576200073875364902e7584a675b5ff01e01f5140334ee48f75e7605845b35875f101b4a300a5724e14a475532868c05e679,
  0x57851833a0677693553531354b435276a0007380fa1373527690007510374f27680004a149f4a74dd7657644e100e0085017670000740812387660004dd4ed4dc4a40154db76500073801a75564f65176375102623161176400073862a4f24db,
  0x3b25035e75ba76f0004a149f5ff01e01f70876d50271068c7654a60094db76e0007385b339c49f76b3384a669068c5184f576905c3553531354b435276d0004a15006775ff01e01f76b5b376a76c00007107e23976b00073839c3384a669001b,
  0x7664a164d22c22b3aa3a97710410447446772315035e777200076176276649f76f5155147704a74dd76501b5b74db5b862a50502677100073850602662a4db4a601b2227700007387614a176876276664d76739c00e56f76c5b976e22c677231,
  0x73864d77422c2330400437442316555e70884f752d05e06a53550301c4a351558703877500073804665002a05051c5145ff4e64e74a54a70360354a352e23158306a7740007387617627667725ff01e51476f02202523c773000738761762,
  0x73864d77477677777850b5145157704a777902b76149f4a14dd76501b5b74db62a0097510262315b075777a0007384e65870264a34f27790007380380355874f24a37780007385ff01e0275140385874f24a37770007755ff01e021514776,
  0x74404071e4ad4ab4c927f12712c25977f00053477d4a549f5394fc06377e0005344dd4a577d00077a08107464d58405003850b51451501f02b22a76157f4a15b777b02662a4db4a601b65577c0007385065050145b84e13a96983ac33b3ad77b,
  0x74078300073857230a00e00a4ff78200050b51464f65004d51577f02b5b301b01c4db4a44a250307f5335355c37440405805c43e23e578069833c3e67810007385146504e11d701402650678000051465051504d64f4f722a05f77e01c533535,
  0x4a149f0330380354f178800006607f4fc4fb4a178700064d77a08307408177c78103602103303803574478552552d06678600008108364d7844a25034f106a49f22f4fc06378500008108364d7834a14fc74006306a22e7840005034f106a49f,
  0x5334a54a65c14db4a44fe5c278d51451c03378e00064f65022a3d578d0004fc49f78851464f65051578b5355334a65c14db52a4a460f0863d54fe5c278c00001c0194dd78b0007384a150656c4e701c00e5334e101478a0004e44f1026789000,
  0x79100078c06578e0330380357884ff5b778f64f65022a3a822e5b83f452b5323f306d01922f51f04d5c74f25c879000003503803351c2364a54a701952d58c06d03a22f5ff02102a4f262a51f39d4a34db3204de6a03494cb0f334f78f000535,
  0x6523104d03a75162a75e4db49f7884a651552778b79400073851403303803551c4a54a739c52e4a306d4f203602123179300073864f65023379200078607308264d08178778c06306578e79051464f65022a3d051578b01949f5324ff5c05bf,
  0x79b00073850679a0007384f07990007384e87980007384e77970004a67444db50e03202e4a458579600007308279464d64f65022d22b03a3d523206d0866510817875e84a67444db0404a458579500073864d78608279179364f65079222c086,
  0x7ab0007383077aa00073856d7a90007382627a80007382517a700073824f7a600073824d7a50007382487a400073823c7a30007382357a20007382337a10007382317a000073822c79f00073820479e00073851679d00073851379c000738509,
  0x7bb0007385f37ba00073843e7b900073842d7b800073839c7b70007383567b60007383547b50007383527b40007383407b300073833a7b20007383387b10007383317b000073858a7af0007383297ae0007383277ad0007385877ac00073830a,
  0x79652d06d2325ff02102558548f6937c17c04157bf56f7c20000fb4b53537c10005854a44db34f35d60c4cc10d35835b2890bb7c00004d85ff4d74ce15915a55a7bf0004d35ff4d74ce4cf15955c7be0003583e87bd00073864c7bc00073864a,
  0x257c551c02e44e56f4eb75100e49f50e6d97990150084dc7c60004a54a77b07c500022d7b33420410a60ac51c2654a74b47b77c400041556f7bf22d22b7a102b04102551c6a64e45c53ec5c67c300079551407308279464d08178749523d03a,
  0x32801c5194a67b17ca3553460f07cb00013913a7b67ca00023d7c84db4a439d58578b0843397c90007c54dd4a60157b039751a4dc01a0084e17c80007b77ae7994a400b4db4dd4a601b01551a52c01a06d51f7ad7517c70005147c45ff021022,
  0x4db4a44a25857687ce5923390847cf0004db4a458539d07308264d78b49f7cc06d5e608452b7cd13a26b35d12713e3587ce00026f26c1277cd0004db4a439d7b17ca35526f26c09c7cc00051423d7c57c74a37687c949f31e58639e00b08439d,
  0x39e5e603a3287d14a439d13a35d14c14a2907d40007a102149f4a17687d006d7d17d239d7ae0fa7b67b51387d30004a47ad0fb0fa7b67d200035526f26c09c7d10004a652e4a74dd01b01552c7d00007955147c264d7940827c67a10210737c3,
  0x7d90007d239d7d80007d649f4a178b33901b7c86d90250fa7b67b51387d700058639e3280194a24e101a7b14a601368c53252205c7d529128e2880bd7d600014c14a2907d50007c279551407308279464d7c37c67a10210227cb7cf4a67d3761,
  0x78b4e133901301b7d05184dd6d90687dc29128810c16928b7dd00014014a28d7dc0006984164c84ad39d7b24a44a74db7ad3284a349f7d84e14dd7d03503534d34c906857505c7da10d4be29059c1477db00029128e1437da00002e02551c7c5,
  0x52b27927a1277e20004a54a752e7e100051c7444a752e7e000079551408279464d7de0360212327df0007d469856f7c279551407308279464d61c7d97dd0377687cb4a103a7617de00069856f7d94164c85142320227cb7db7d67d749f4a1350,
  0x4a201a4e16987d11397b526e4b04b31272797e50007955140730827947c27d469856f7df06d7e17e351c03603776802e7cb4a103a7617e40007df06d7d469856f4ab4c84ad7c27955140730827947e003202e7e25e65e76183507e3000796084,
  0x4b47b526e35c4b309c32835710c16928b7ea0005b12324d84bf7e64a65787e75465400967b54b37ad32800e7e90004b10985863280684b02717e80000ac0ef26e7e70004bf4db7b11397b526e4b04b30f05464fa0f67e600052552b4a64db7b1,
  0x215927ad32849f00e78b4e15727ec7c14ad4ab3530fa4ba10c10d2a87ef00029028928b0bb7ee0004a04a37ad7ed00003a7d12325ff02501a7b77b10137eb5863280684a45325720197ec00003a0fa7b526e35c09c10c35728b1697eb00003a,
  0x5b45971941b71b21145624c711f5687f30004ba4bf6981087d14b10f65957f200023903a2325ff0255b17bf5140215927e57ef4a47f06987d17e87e97f10007ed4e157201a01978b7b149f0135865320687f000023903a7ed7ee2325ff025514,
  0x1373515dc05f5737f600022d22b23203a7f500064f5140210225847f400079464d0820737955147e40860655b157305f49d59223903a02b2325ff0217bf0257ee7f148f49f4a14ba78b4f27f24e15721444a47c110d4db4a669252d57829d4ab,
  0x52b52206b4a75007b100b01b5727f90007f379464d7f55ff64f4d77f45140810210227737a35b37ac03a0254d37be7ee7f67f710c28a28f15b0c055c1491473397f800039e32801c4a45727f70007f55b37be7a303a7ac64f69800e7d17ea39e,
  0x28f15b1472937fe0004187687fd0007f379464d7f808305e07d5b05735764f80674a37fa7fb4a601b4184467687fc0005245234a77fb0004f549f4f85765b07a064f5140214eb7d97f900a5740157b15234a77fa0004f84a34f54f75764e1714,
  0x5734f84460640674a37fd4f523264f7be23d7fe4bd10529728d1478000007fc0747f364d05e07d5b05735764f84f57fb0674a34a601b52d44606b50000b7fd7a064f7be02102258c4f20255724bf7fe4bd10756010516628c7ff0005765b028a,
  0x7e605f3553534b38060007f44a665580005f52d8030688050007f379464d22d23204303a77380400001b4d34a65ff64f4d77be44623d0227ac24180228a28f15b0c014755c8030004bd80116c0c329680200028d2971478010004a665501b5b0,
  0x1ba80b0007ac5b352d8091364c935d14813e28a2954bd80a0007ac3517b44b48090007f379464d7fc0747ff8045ff64f8055144db0210224a44a27a35b37680253397b101c5728060678071391377b48080003553534b38070006983394db573,
  0x80864d80408379f7a17a004480e0004db4a24a48087f379464d5ff64f7f45140810210227687a35b37ac7b10257be39d01c33905e7fb06980a80c7b480b28a29128f0c180d0004c913627535d14880b28a29315b80c0004b44cd4bd4d25b65b5,
  0x7f379464d80880e5ff64f7f480d5140810210227737a35b37ac03a02501b7be39d7b24a480f4b48103287d835380b28a29128f0c18110000817ac4b44a75b37a34a664d05e7fe80b35152d4c91350692715750f28100007b67b57b40af80f000,
  0x255b37be5e74a64db4a48127ac4a38094c94a551c7940217735c38134bd10781426e3e63e53e15c450007152b12835716913d2958150004bf4b40f559b8140004bf64d28a35c16c4b40f554609a35305e07d5753590f281300080a39d812000,
  0x5c30715c45008170008117f379464d5ff64f7f45140815e708406c0224a54a65c38097a35b37ac4db4c90257be4a34a48128154e157201c59205e07d7145220715005c43e13e53e67bd3e781600064d7f364f7f408181108406c5140225ff7a3,
  0x8879f3e07f356f4e11d77518180265b005e81901b01c79b5350145c35335c407150081a0007f35345b377d74402b49f0407618190007f35148175345b377d74402b49f03276181800081664d79f3e08117f379401c59205e70a7145e706c52b,
  0x81b3a83d781d65081e56956f02402a5194ec04f81f00065002f51e02e81e0004a34de4a781c7ae65364b46564d4f757905206353781d0006557bb81c0004a34de4a764f72151451c56f5b202102203302e48f5b37ae7bb81b00081181664d7a1,
  0x6a02449d32f0268250004a34db4a64de4a782282365081e56902a41a4ec4eb0368240004a381c7ae82300064b8210830747874fc53206382200057906306653782100064d07422a8200004a300b49f0094db4a60085b75c10155b85c24de4a7,
  0x79f07305a52c4f906d8290008275b156f06503d7ac82800065002e02b51c6f17ac79708708602a49d4f982700065051051703302e0324eb8260004db82401b4a34a67ab39d5724a77bb8227ac4f803d04b05b06005f51139e52d03701a7ed798,
  0x65082a02e02f79702a02541a82b4a77b782c57e64d48f08307408102141852c4fc78723206306d24182d0007b765849d57306306606524182c00082a82282682857e82982b0004db4a656902a4ec4eb41882a00064d65002e02b51c6f17ac721,
  0x280675b053505b83300072106007d70a5b057368a02406779f5370788320000870860654fd8310000134a682f8224a77ab4de01b8300007b77ae01a82e4f805b06005f53582f0007b806557a82e00000b49f0094db4a60084a381f82401b825,
  0x6a8380007a17925ff72141a5b28160210785858370004db4e10134a683165501b57272183283301a79d83506406783453253703964d06f79f8360004db4a64fc4fd5795e783500065506406753253706f7b004202477861161c83400039e57a,
  0x5727213bb3ec83983506406783a68a4f705b7b004277858683b0007216a64ad4c92850f20ee7b428004b03707a23283a00006007d70a67952168a06c22e7a00348390004db4a639d01b83746564d68a5b35765b21eb58570a04b05241852f328,
  0x6f141883f6911307a53490f28400004ad4c928527f0ee83f0004db4a658632841883e0007216a62294ad4c903d0392850f20ee7a883d00008308007c70a68a71a22e03483c0004db49f00b4e18305bb4a68388318366554a75c55bc01b79d5c6,
  0x2418430004db4e101300b49f83b82284039d0198410830801eb84200083506606253384100049f4db4e101383b8225c55c65bb5bc4a700b8304a683165501b57279d7213bb3ec83c83506306606252b83d68a5034f706a05b83e02804b0354e6,
  0x5a4f784900083184757383506084800006406724184700082a02f02e6504db4e10138448450830801eb84600065082a02e02f8448224db4a683584106284301952c57e06d08183e02a5ff4e6740418845000831843573835060844000063066,
  0x2a84e00082a02f4db4a784c01b01956c39e02a84d0008354db82a02e02f84665084884b0614e10134a657e52c84a06d07805a83e5b002a84c0006504a65b301b57e84984a7a34a76f151c84b0006505317b073c0428115f106a50484a000078,
  0x8308007c1e885100004b0280334e48500000094db4a600849f00b82d84265082a02e02f84684884b84e0825b257e6f101b51984f0004db82a02e02f84665084884b4654e101383506184d81e51c01b7216f157e52c79f06d07805a83e5b0,
  0x12f0ea34485500006007d4f58540008524e14db4a683165501b8350640674f550205b53552d01a06a79d7b01ea8116f102464d85061d8530004db4a683165501501b8224a779d8518350630660624f550252b05b06a1ea81164d7218507f5852,
  0x48f02b44c58185800072185002422d8570005b700900884f8318548534a34db4a66550158224a77a901b79d8350620670644f505b52d5b21ea72185002406c06a58c58602644c23a03d8557bc6430ea2458560000094db4a65354ad4c928527f,
  0x8548358530640674a34f505b8587ac7b74a739853785956f81681151502b75a03285a00064d72103d04b79f04202461161c85900000983184f0088548350644f505b5b78534a34db4a665501501b8220624a779d7a985664d85756f81679422b,
  0x6d901b01532e52c8224a779d7a985c64d84985756f79402b48f58144c85d0004db4a65b21ea03d06c58158444c85c0008350620660634db4e150201382284152b4a778b06a79d1ea08184983e81185085b00084f0094db4a60085b783165501b,
  0x7c57985f0668620000150136d94e14a386100083506306685f08106182284152b4a778b06d79d4f683e05a7948508600001ea52f06d85f0004db85d08307c8515798214a30660624a76d952f01b01585c32e85e0004db4a683506306285b4a3,
  0x72153e54386609a86754c24718618854954109386900004b6f153f5501ad86686754d2601ae18854f54c0a68680000f108c3623644be86700016b1735988660004b74173628650004d34ab4c95435501ad8640004db86185e862863000860083,
  0x86b00085a00900884f8635b27217a168a4f74d983505452f4da4db8614a64e183850306a1ea83e85004b0284e46f15847ac5b356979a5057a34184d301a80f5334b40ed4cd1318648681358691ac1ad5410934441901b91b556486a00004b6f1,
  0x5a58652002706d4f24f94a386e00000900884f85a86386c5b257986b7217a168a05470a52f4a30697b757c4a786d00064d8497a172181686c00000900883584f85a8634db5b27217a168a05452f86a4a36d97ac7b701b04b39e83e01a06a53a,
  0x826bc5798720004db86183506152c06d83e0681ea3980787c58710004db4a651901b84858186f84307c8358700007a37ac0768494a353070a50383e06a86f0000080094db84f86185a86386d4657a17925ff7215145b2816022021082073078,
  0x8671ad8668750008644db01b39d4a64184d385002851150a4e58681358691ad54109509355144411519c19019d5658740000080094db84f8614a686e65082a02e02f4e484802a02551901b87087283587106106606352c85f06d08183e873000,
  0x9487636216417759487700015d17417355c87600000884f86c0095795b27217a105452f8734a168a50306a1ea4f74d970a4da4e14db8614a65b37ac6f15844d301b7a341839d7d87b280f01a4b40ed4cd13153386487435524924613553f550,
  0x79a0374e544c5857d23553504cc8780000085b204b03d84f0095797217a105452f06a1ea4da68a8734a14e14db8614a64d301b7b251132e01a7550375357ad7d83554cc13013535053f04203250c4e50266914ad8640890ed09c7b654d1ae54f,
  0x4b8774dd6d94a77b278b53351887802479c03787903287b4cc87a87c0003557b50fa87b0000260088734a14e10094db1301386917b64ad4ab0ed5431ad54108a0935504aa5460896401961b61b52e187a0005857d23553504cc8790004db4a6,
  0x1b87d64d84987e85974b56f5157941d602b03277387f0008494db4a67a36f18115157fd5e71d658403287e0005790640675021ea52f06a87d0008734a10080094db84f8614a686c5b25797217a168a4da0544f770a50352f4d906a1ea87503d,
  0x2107805a87952006d8830004655b25797210657a18820000088734a14e184f0094db4a687f85188064d07408184978750353453552d01b01a06a79d8117887217f588100057906606352f5021ea06a8800008734a184f0094db4a600887c655,
  0x78888705a7f37f57218880005734f606388700072103d2320344184f288600057906606385f8850004654a14e18614a688208207388308606557305b05f7f353572178b01a7f579d8508840000730824654a14a67a17925ff72141a8167fd788,
  0x5690254cc6505927214d313555053f1511ad88b35354b4ad09c24988c00008f4b16de88b0005924a65b358480976941813535588a00002a0460504e48890000088734a14e10094db84f86188146588485188507408178752b53306d78b01a79d,
  0x8615b203d51058b6c75435461ac1124aa54453d5486c98671854d015d2e68910000686c44ce4d06cb4ad6c76c68900003534ad24624909c88f0000324a10685036504b112f88d0a024425c4ad88e0000686c41675b41961b61b52e188d00002f,
  0x72103d02f56902588f4b14a14e159201a7b70fa0094db4cc86151058b87d78b57e7c152f06850388c4dd12f88e43d8900a00ab8934ad25c8918940008925b54d45525561b88930004ce4d06cb8920000094db4a688865002f56902558c00884f,
  0x8980000085b27215790094db4a68734a18888967a068a05470a89589700065041804404f4f251203489600000884f0091ea5b27218888896508734a14e14db52f59206801a4f77b788a04f87b6928947a04d989500087388865084f8890085b2,
  0x72122d23207a06d07552c89d00056f1d602e89c00000984f8884db4a68734a189689965000889a85188008184978758c89b00000984f8884db4a68734a18968998896508987c884989a0000250414e58990008734a18976254f750305c06a52f,
  0x5b37ac6f15844e44ef4d301b4187d880f4b40ed4cd13186489f54155009313544446e19c1545a98a00001ad18854c89f00089d4db4a64df78b01a7b27b787d00a89e0000090084db4a684f8618734a188865088989689951a78b89b87246589c,
  0x8a300003d4db4cc0427217b25114a70324dd4e54d313502687653f6910894ad36216415e17755a8a20004cc7a168a4f74d95b380f4d301b1354b40fa0ed39d55053f8641ad24954c08d11554a8a10007217a168a50389d4a64df85004b02879a,
  0x70a5035338a05928a341877903d03750551102401b79c4dd4a78a40007217a168a4f74d94db0134a689d8797ad87b0424cc13056e8a103d8a201b1384dd7b64a74b40fa0ed79c8782464ab5431ad54155108a5504aa0d25460896404c31955ab,
  0xac09a5501ad8663623634bc8a700089d5b74e078b01a39d79d8540648504f505b7b00246f104261d58668a8a600089d4db4a64df01389e4e08a400e6d97ac7ad01b03703f5118a500089d4db4a689e4e04df0135b257987d7217a168a4da054,
  0x1c68a4da05470a58552f39e04285004b0285804ef5694e479a01453350503b80f4b40ed4cd1318648a85431ac1ad5410938a95525561988aa0001901b91b55648a90004b08a789f54155009509355146e14f4c24c511b5665530dc8a80004b0,
  0x7217a168a70a00a4e189d85004b02878a5b34ef4e479a01450503b80f4b40fa0ed4cd13189f8645410938ac19c19d5a95541988ad0005525561988ac0005014f87ae05b8ab0008a54a489d5b25794e17218a64a570b4dd0644d37ae39d1eb7a1,
  0x8a54a48ab00a5b27218aa4e157939d1eb7a178b68a4da0544f770a5854d90428ad59204d87b3394cc4b04b31300ec1384a601b5437b627d56e4dd5b31ad0fa02b4a754155124625944c08a0935504aa0d25460892526404c31955ab8ae000042,
  0x1a8b200007e06a52f8b10008af4a04a37ed4db6d97ac01b01503703f5118b000089d8a54a48ab00a5b25798aa8ae85406406770b4f557c65505b4a77c50246f103904256979a03703876c87b7b168a4cc4b30ec13535025d2850a78af00089d,
  0x7106a52d52b7e14a60145b87af8b47888b57218168b60003a822b8b50004db4a44fa0643980320334f339e31e03478b79b5720248b400064d81172179f0246f161d04b8b300089d8b06258b15034a04a14a34db5016d97b74a601b07a4e053a,
  0x7a105452f68a70a5034da4e18b649f89d04b0285b37ac6f15844ef5694d37a303579a4a701401a5375054e053303b4a680f4db5084b40ed0f24cd1314a48648ac39d8a98a81ac5438b700089d5b78b264d84986c5018544a300a5004e18b3088,
  0xed2592454ab8bb00049f39e01a7b20197b77a168a58683e4a601341879c44c6925175070266914ad4ab8b95438b875f34313a8ba0000ed0ec7b58b90004ab4c84ad1121ad54108a5504aa54608953d6400f24c01961b62e18b80005795b2721,
  0x6f18474ef7a302605b5b08bf00004b0356f14ef8be0007b78ab4a44db4a64df4e001a8bd0008b649f5b25794e17217a168a4da0544f750370a52f4d98b739e58601a0427b27b701c5b303d8ba7b103741804d8bb12c13a2493534ad8bc0007b6,
  0x3ae2453af0f32982991718c300072104b7a168a05283e5370698c20005b257972104b7a168a05483e5370698c10008b65bb49f89d8bd00a5b25798bc72106406770b5374e04a75bc0193bb79d8398be8bf0377a068a4f758605b0423978c0000,
  0x75150b7ca64f68a24351b23705d83e8c33ab3a95b85058c58c634e7b634f0aa8c70004a64181384b50f346e6421a619b5b659e17b16c29c8c600064f4a04db8c40eb24c24713863f8c50004a04db2451384b56422474af5445431ac8c40003ad,
  0x7ac4f772104b03d7a160a0524d941852f7980693442390eb02634b1384b50f324e6004ab28708b5464aa8763613624bb8c80008b649f89d5b78c04a04a37ed4db5014f87ac7b78ab03f4a605b0374a74e04187a201a8c14156988c259151474b,
  0x5b84db7af6794a48cb57281a8cc0007218be8b58cb0008498118b38326794a78ca00089d8c76258b15034a04a350107a8c87f42427a17516747980268c90008c76258b15034a37b789d50107a8b649f4a04db4a64e001a53a7ca4a75360708ab,
  0x4db7b15240684a404f50357e5b305c01c5928cf00072101a75559203d0390544ef7a003b8ce00065002a0460508898be6f14ef49f79a5124a70144a682650803b8cd00089d5b78c964d84986c5014a300a5004e18ca07e07106a52d52b4a6014,
  0x8cd8d24f770a8d149d0256f156902f8d300068a7a004489679f70b0768d20005b24e18cd5796508ce8cf8d004f02f7b15694a602556e8d10005b25794e18ce7215b36f14ef0347a07b168a05401b88a57e83e4a48d00006507af79a41a4a670b,
  0x5038d70004a04a14a382a7ac02f8d60008cc8d44a37ed7ac04f8d50008cc65089d8d35014f87ac7b705b05004f02f7ad5694a402556e4e94a670b49f50f07678b50370a57e05c4bf8071394b10f67b55464b38d40008cc65089d00a5b24e1721,
  0x79288200a7a17ae7214a458f5147ad4f905c0342428db00006557352905b4a65788da00089d5b78cc6508d68d764d84950150000a4e18d807e07106a58952b0145b86798cb8167748b58d900064d8117217a079f0448d80008cc8d68d56258b1,
  0x1380f316116a10255d28e16514a29c8e00008d946589d8da7928db8de4a300a8dc8df0008dd7a05ff7210255147990228de00004404f7998dd0004658da7925b25794e17210618cd7a004404f4ef03403b22b75506e7af8dc0008d946589d8da,
  0x8679206d53052f8b162507589d8827a27a141569800a0220215ff7214d77b77ae7992372434a74a403a03551c4db79601b4dd49f4ec4e04d801a4e28e00eb27235a1380f315c16a4b94bb5d52925af5ad1b48e10004a44db6984154bf26b357,
  0x215857684f24a40354db87983e8e60008d946589d8df06d0866258b15307928e18e37b74a78e44a44a25048e50008dd4db7984a601b02581e56e8e400089d4a300a5045b24a44db4a601b8e202f56956e0258e30006f15198e20008d94658df,
  0x867a27927a17ae0217214a481651c4db07905a03352058601549f6d98e90000828b305a5734f90654a47ae8e80008d98e50734655b74a300a4e18e606d0867a172181605a5215200148e70000824658b307805a5730657927a172156f51401f,
  0x79f52005a8ec0004a34e16508d807805a5b002a0258ea51456f02e02f51c4ef4a54a775151a5195247a002158649f87b89c4cc4b313535026712f8eb0005b002a5736507218ce7a05248964a68ea0008d98e50730824655b78e77b74a78e806d,
  0x6d7b74a78e50730825b78ee5b88cb3a88b577b02a8ef00052b52c08407e8e45044a48ee0008e96508d98e508246589d00a8eb06d8ec7f356f05a02e52151c4a78ed0008d989d4658e50828e900a8eb06d4a34e10735b77218cd22b8b50395b8,
  0x79c7886903398f30004a75b24e14db1ea01349f53383e0198be79d8f200089d8d94658e50738e96508ed7b78dd8de4a706d0868f08ee8ef0147f35144df0797968f10008dd4a04a179882a02502f7998f00007218d989d4658e96508ed8de086,
  0x8f522a2293eb5c64f585405b22b39704b6f18f60008f100a5790635b27218215c54a74a54a389d03d0394ef79c03503b8866fc8513eb5c68f50004a55b24f770a8f24a48f305b3970426f103904b6168f40004a74a539d5850190424184e0533,
  0x52b0145b88fa7f47948b58fb0007218cb8b579a0288fa00084964d8117217f504b6f15808f900000a8f15b257972106606252f8f746506506d8f522a8f80004a38f66258b15038f70008f100a5790630620665b27218215c54a54a389d8f468a,
  0x638ff06556f82023202b75103a4ef9000004e18fc0271d74a44db4a601353353201979d7fd03303822f4f20218ff0007218fd22b23203d03903b4ef8fe0000288be79a8fd00001401a5338fc0008f108308178707464d89d5b78495038f906a,
  0x135c28fa4db78d4a45141d75850350218b59020004a300a4e18f18f80830740817878fc8fb64d89d8fe7f305a5b05730630658ff90064f51402148f58549f4a44f69010004a300a8f864d8f108307408178789d4e18fc8fe8fb7f305a5b0573,
  0x7872328fc5924180720475829070007a97aa0249060004a670b5290639050008f168a4655030724f705270a89d4a78fc5374df0634a652990400004b0287979030008f189d5b74a300a4e18f864d0830740817878fb8fc90106d08652b5c15b8,
  0x90c0008f189d9094a04a14db4a69064e04a701a64b90a7874fc53706390b00008007c53690a0008f19086258b15034fb06d06652f9090009037218f189d9054df9064a790401a64b4e049f6d990708007c70a6b24fb6bc01b9080004a764b01a,
  0x620724fb91000089d8f19054df90290b5b269846568a6749044f750370a7f44de7a905207202690d01301b5337ab79d5914a47fd90e05b69283e24c4b50fb35527e28109c90f00078890c0644fd90e0004db59062a41890d0007fd033240,
  0x2650222e5c63eb91700008070a4fb06e06652f91600090591358f9149150007870859140007a94de64f02690d01b7ab79d5914a47fd90e23291300089d4df8f14a701401a64b4e049f6d991091108007c70a6b24fb6bc01b912000787533911,
  0x91c0005b269868a08558f64f02651f69b91b0004f70604fc83e06303803358424004391a0004a701a64b90a9144fc5370639190008f19176258b15034fb06d06652f91800090290b8f190590f9127a991508007c91608564b52f58f5c506e64f,
  0x7ab79d4a47fd88749f3280270380334f222f02191f0008f15730634a79125234a691e00072190322b03d03979991d0009028f189d90b9184a04a14db4a64e09194de7a97aa01b79d59191b8314f791a06005f8b14fc58f06302623e44c033586,
  0x275c151b5c203378d51492200089d90291c64d8f108307491d81105a5730639204a54a652392100090291c89d64d8f108307491d81105a91e4de8f95730650817aa91f01b01c4db4e09114a45c15855c204378d3395147889200005730635b0,
  0x58544c0212363d592500092189d90291c64d8f108307491d9140815b79124a64db4a492292306d08652b5855c15b85c28b578d0215149240007f45038b506a5b852b9230008f191c0839140748fc4a789d90264d91d79484907a05a06d5b052b,
  0x90291c64d8f108307491d9140815b79219244de9254a64db4a47ab01c9115c15c292608658578d51479603692700064d84992379492600092492189d90291c64d8f108307491d9140814df8fb06d0867f352b5e805a01378d5734db5140634a4,
  0x8f981183e83105a5b08870279284de7aa01501b5327ab79d32e51f03803303a22f0216a03494cb0f334f9290009274a04a18f191c08108383e89d90264d07491d81105a5b00278f98314fc0639144a78fc53251b5c10335c251478d92800089d,
  0x7a97aa01552b06a06d8497f479422b58603a44c4ec22e02b02684392b0009298f191c0810839274a14fc06389d90264d07491d9145b74a79225325865b88b564f02151492a0008f191c0810839274a14fc0634a04db4a689d90264d07491d914,
  0x8f190b00a57906206689d92d4a38fd92b65046568a91623903d58484344c92e0008f189d4a792c64d08307491491d8fc4a300a4e192d0008f190b82100a92c0008f189d90291c64d08307408191491d9274a04a14db4fc4a606392992a4de,
  0x8307491491d4a300a8fa4e15b88fb52b06d9330009318f190b6258b14a391650391406d52f93200092d8f189d92f64d0830749309310008fe91d4a393000092d72192b8f189d90b90592c4a300a8965c58fd57906392e23222f8513eb5c692f,
  0x4a567451489d81105a5b057302a0250635927aa4a300a7fd22f02148f49f89c80712f3483494b393600093392b6508f189d58f5b206607f08500a4fb8f093500092b65093351489d02e04169f56e7514a650e9340008f189d5b792d93193264d,
  0x4a567451489d5b77fd4df92606d7f352b5e805a5b80135b057350e02a02502f6678b579e3d67be3da9374ad3db3dc3573dd9380008f193508391492b6505b002a59257306393393451c35334812f9370008f193508391493392b65093451c4a7,
  0x36293f00059f64417116255f93e0008648ac93d00019c19019d11c8a95b562d11317759a93c0004b00f05441ac11354354f0a093b00093901501b4dc39d00b93a00089d92b9384a38f09390009368f193508391408107493392b65093451c4a7,
  0x93f5b51a119e5aa9440004cd4b40f293c9411314e14bf4156980f554e93e18694300009f09293f5b55941a11645b69420008645525561b894100004b5b34d302856958493d09f09286554153c18854209093e4c993f366365148940000173177,
  0x4a75370684f772193a4dd5b349f00b8c239e58639d01a0427ca4e13556980f024994600052f4a75370684655034f704b0285b36f15847a341805b80f93a5295084da0339445129450009394cd4b40285694a753752f9429434dc0144e14bf0f5,
  0x17611d3a294a0009394db04b6f17a352f4a75370685845b302850380f5084b40339448094c93b625a3b74b009a9484dc0144e14bf4150f53b829a59e17611d3a29490004b40f246e11e4c24c555556619d1135a89480005794fc00e94700052f,
  0x94d0009394a74a693a9464dd5b341849f03d4ee94c0009395b946552f4a753706872104b0289455b36f15844a65ba7a34db3b34a43b539d94903604d8094c91363b67b63b74b425a09a94a4e101413156a24c03b94b0004bf4150f53b829a59e,
  0x1a49f4e095100052f4a753706894f9474da06494e94b9500009394ff8fc00e4e194f0005b946552f4a753706872194c4db4a439d58504294d41804d5ba59223d3b301a7ca3b54e16982493b694e0004db4a439d33901a7ca4e13556980f0249,
  0x36709f19e17117637e95700019c19019d8a956514f1885519560000285690ac09a86554618a95495500093e19c19019d56595400002856952f06804b5849429408a91ac1ae5499530009394a74df4e001449f4dc9520009394a74a60154df4dc,
  0x13609a9590f24dc12a24595a16b17629995b0000f54b44bf5464b08143634bc95a00054e95418695900093f5b51a119e5aa9580009394cd4b404b5b34d302856952f4a75370685849470640141314dc56a0f29538094c91369559566449415b5,
  0x72104b0285b36f15844ef9514db4a439d95b04d03b80956a4c913612824595c00093995046504b5b34a753752f0689470649514db4a439d01c9520285696f14ef58058494f4da4f74d950372180f5084b44cd9574e14bf4156980f5546958809,
  0x95c95d03d95e4a64db4a439d58504295f04d5928ce7ca4e13536984b42497b612c9600004db4a439d33901a4e17ca69835524624909c95f0004df95201a95e0005b35849514db4a439d01c59233904d95d0009399504a753752f068947064465,
  0x6c5039670009647a196596600005f06757396500046568a0524f79640009390420390244e39630004a74659609039617ae94e4a495e4db4a696200093952f5370680770645294fc4a649f5344dc01596100046552f4a7537068721947064950,
  0x96b0005b96504a796372102a0460508895b35847a380949f4c99695088960365ba3b33b53b67a43b74b425a09a94a4e101413182624703b96a0004c94a61358967b524b0f29690004a796372196652f5370699679627a179f07796800006a06d,
  0x8898be5085b35844ef80903b8261282440f24ae7a47a725860c08c4b396d5b51a24d655896e00017817336396d0006509637215b996a59223d01a4e169800e83e96b04f8965b38095ba1373b32493b53b696c0005929637218071397b57a40f0,
  0x8963b45ba3b39700004a753752f06906894794f0610649679686509637218d195e69800e4a64db96e5924e902f81e4ef80913780703b82624612896f00095e4a64db4a753752f06906894794f0619689670648d100e69865096372102a046050,
  0x5c0614f79730009686504a772152f53706996797090359201a4e16989717ac4657b33421399720006984bf65090359296304f02f7ad80796b4e91394b10f67b55464b397100052f4a753706896706996896372194794f06196f5b996c7a079f,
  0x7b67b51389770007214b40f224b2444cc93b09f4aa9589760004f796304b0287a35b358479a05b0367b27b101b9750007214a79689729659736258b19675045304a44db4a601b95e4dd00b9740009399659648d27a08964a64db5294a45044fe,
  0x52f9677b101b9634a67b07214dd49f58644c0f297951725c0131294e124b69897a0009390f249f39e58652f96783e4ff4b403d9764c84ab6984e101356a9783550ac13a95893f4aa36687614a3639790000f093b5444aa1ac95854309f978000,
  0x9757b770a9474da4f74d95039637b14a679c7b005b7b201b5b303d9774b497a01939e59250c49f00e69087b8794e139656a4cc44c1300269426914ab5431ac1ad5445410f008a0933205504aa9580896401961b61b52e197b0009747b74b403d,
  0x97b97c4a54a670b5ba9614db3b37b24a458504d03659223d01c3b55b303d51097d4ad4ab25a25812797e00003d78b9637213b67a42494b40f20ac13a25a2454b009a09242454f54d1ae97d00041879c58403797c00093997472196652f96768a,
  0x8a0935502854aa9580896401961b61b52e198000093901303d56a3964b49634a679c52f7214dc49f0f258639e44c6925170266914c84ab9425431ad54108a5504aa9580896404c01961b62e197f00097472196652f96768a97570a7b79635b9,
  0x7214b435313a0ac24512709225a4b009a42460998100093997e97472196652f96768a9757b770a9474da4f74d95039637b14a639756e79c4df05b0137b201b9775b34b403d39656a97f01939e59287b8790264cc13044c6919424ab5431ad541,
  0x79f7a007770b41879c0370344f298400072196652f9679747b796368a70a97597e98097c4a54a69614db7b24a458504d03659278b01c49f5b34e903d5109824ad4ab25a2581279830007219669639817b67a412c98200003d5105924a64db963,
  0x7b54cc13588f53f12f98808908e0904ad4ab28388d9890009637217a409c2449880006504b43530fa82a4a495a57e9870007b14a670a6507b75b358480944c4c91359697b524b8890a635598600098446598398500072196652f9679749637a1,
  0x51701912f57e3484a483e87b88e7c198c00065005059203d96372198a7b57a488f9880ee12f4dd98b00002f0506504b43530fa0a90a682a24b2443484b04cc0a009288d53b09098a00002f56965005059203d52f9637214d301b015876517987,
  0x7b758643d49f00e69087b78b4e14dc4cc88f57e69212f0fa4b14a47c11ea8900a08934ad08a5435411ad98d0007219859738d270a65097498605059203d4f79637b14a67b005b79c7b79474da4d952f50344c98998b4ad4c86983534e1013692,
  0x7a35b35848095c30364c979a02a5921372493e63e43e25c44ef03b64524698f0009857218d29747b770a9474da9739637b14a698602f98d56e98c98e0009399857218d270a65097497398605003d23959202f4f79637b14a67b005b79c52f503,
  0x99146579f3e33e29859747b78d29737a052f89606e5c39475c40619309920009906258b15039910009856509749637218d297370a98f79f3b47a03b304f8965ba5b38095b94c98fd3425921379900009857218d270a97365097496398e04f896,
  0x2395b34b11370a90a68923516cb0ae09614135f2941619950009399054a795e64b91050370a07f94f4ff96153749f0636d952993a9940009639749856509919926258b19670865045304a44db4a601b79e05002f51a56e78b00b993000721963,
  0x99490591070a4ff49f99603d57f39644c69031b52906399700093996399390599479c91070a4ff78849f50307f52f97c4f772158444c7892414f151a49d8434fe5295797c16904156987a64dc99535324e2490ae09c27d9960009395b14ff788,
  0x99806e99d0009399999109164ff23278899c0009394a764b9109164ff91494f49f5376d94dc06301552999b00099390596372199479c99768a07b64b5c599971a9983eb0805c650299a0000360344f203799900068a71a232033998000939993,
  0x4f750370a4ff07f49f78852f51a23949d03d4fe5844a47c144c4db8802414f184341569899e7a57a44cc09c27d99f0009394ff49f78823903d5b34f796349d4fe4a44db0154dc7c172199535324e2490ae09c27d99e00099946599c08564b52f,
  0x7ed4f94184ee03d7ac46583179f65151a8e201a01c65c53a83e05c0765379a20009939a062596791652f9149a100099396372190599b79c99999d99f68a07b64b71a5c59983eb0805c65029a000093972199396390599b79c99d99a650999910,
  0x9a14a04db4a64a39039637219a26259a346508607506d6517a14fe53051a8f000b78b9a40009399a26259a14a37b74a74a04db4a64a19637218d696652f5370694fc4ff06407039753493a9a30009399a14a37b74a74a04db4a69034a1963721,
  0x8007c9a54a74de01b9a783106e5309a80004a04db4a34de01b4a69069034a183e5bd9637214f706097c4ec65c5be3c09a602e02f23f9a70004a04db4a34de01b4a62437ab44c00b3209a600007c5bd82190a5376985be9643c069b9a5000939,
  0x4de01b5bd7ab00b4f585465c2305be3c09aa0009399a14a04db4a39a49a864b4a74de01501b4a690696379c07b68a9034a17219984fd22d4180370340624eb57405b31300b5811ea02e6983417bc7b99a90009a49a14a39034a04db4a172183e,
  0x7219a868a08507b64b52f4a779c4de90601b0159ab83106e99839e4fd4180340624eb31300b1ea6983427bc12f0f133d34102e9ac0009a14a34a04db4a69a49a864b4a790607b08568a4a17219a90809aa65082a02e02f2419ab0004a04db4a3,
  0x9a15bd9ac6254f74a19a49ad0604a04db4a39a54a74de01b65c5be3c00154a690607c8b19039632437ab9aa44c00b05223f86303d4bf6983967bc69107060c0ef4b258c9589ae0009394fc4ff0629ad0009399a49a14a04db4a64a39034a1963,
  0x9b200093907805a06f4f49b10007219a14a04a14a34db9a49ac6259ad9a54a74de01b9af08606d5309b00009a14a04db4a37219a44a19ac6259ad9a54a74de01b07c8b14a69035bd9634f706097c4ec65c5be3c09ae02e02f23f9af000939721,
  0x4f750305c58f6504a79619b44a64db5904a404d5859b50009b25914a795e9b375141890d4f301b00b4dd9b40009b25915b259097701b4dd00b7ae0f534d34e1389b30009397219639b064d9b179f08307408191422d4ff0289034a178894f79a,
  0x6984157a15914da9b675197c41890d4ea4f35865849b71384b56429b85a117b17916d5b63685991920951843819b90001a619b1a35b65a72e016417b18409536c9b80009b234e7b634f0aa9b70009b25915b25909770f534d34e1389b60009b2,
  0x5294fc94749f6d94dc0159bc0009b24f750305c58f6509b59ba4a54a69614db7b14a404d5859bb0009b29b57b79475b200e4f750305c58f6509b906405b96153501979d7fd90c24058644c9ba0009b29b57b79475b200e4f750305c58f6507f4,
  0x4ff7b77514a60614a74187f48d67ac77896603f5145159614ed76501b9b700b57b1386424e001a7ca51b8c68c47a424709e9c00009b29be5b29bb9bd9bf0009479bc7b74a79be0009399b24650650617924ff4fe51400e4a49997ad9bd000939,
  0x6d901b9c30009b29c09c14a04a14a37ed7b74f97514a706005d24265082a02e51c9c20009399b29c070a46506e0875265885307920619994fe7a05907964a45ff02201b7ad5199b60259c10009399b25b26984159be9bf4a04a14a37ed4db83e,
  0x9c70000f34b54a44db1386984bf54e5f21835574c04479c60004a795e4dd00b9c50009399b29c29c34a04a14a34db4fc4ff7b74a60750704a77f48d650196653753406493a9c40009b29398b15b29674fb5030650615045304ff4a449f00e4db,
  0x52f9662420210220354eb9b75194d81389c712e9c90f59c82669ca00069841535c5ec1bb4c65589c90009b212e4b54a44db1385b26980f55f27ba5576379c80009b24a44db13800e01b79269841551c4dd00b0f34e013a9c60f535c4355ec1bb,
  0x29f9cd00052f5370699cc0009399b29c49c28b15b270a9674fb4650750875886bc4fe7929994a47964db01b9c57b700e9ca82a02f56c5190259cb0009399b25b29c470a0879c20754fe9675889997968b14fb6bc4a44db01b9c57b700e465792,
  0x59178251f99978805b69224c4b50fb24e2810a59cf0009399b25b24159c28b19c49cb4a04a14a34db7b74a64a79cc96496579251451c03303264902e5852434ee9b79665911387f401b0756d900b4e07ca9cd28828e16a9ce00069841514c14a,
  0x59165c6505be6743c069b9d20009cf4a04db4a39d04a74de01b9ce4a19ad06e6bc5269d10009b29ce9cf4a19ad9a59cc7f406606e5269d00009399b29ce5b26989109164f44ff9149c349f00e58f90599b6d964f6507a902690d69001b91179d,
  0x9997a05909b65ff0214a602a4eb68c02e2409d50009d26254a79d39659619d40009b24a79d262568a5b279251451c9990330327a05900224a67ac9b400e02e4eb9d30009b25b26989ce9cf4a04a14a35bd4db9ad9d04a74de01b9d17f44f7060,
  0x9d24a79d796552f5370689d80009b29394a79d262568a79251451c9990327a05905ff0224a69b402502e51964901549f4dc9d70009b29d262568a9d49d596558f96164f6504a57a075141890d4f274b9d60009b25b27b700e9d262568a792514,
  0x8558f64f64b6259999989db0009b25b29d268a6259d999b08558f65091500e64f90564b07b69859134101912e39e27190c13879a90d0269da0009b29d262568a5b29d69d87b79d500e96506557a52f58f06864f6505377a001999979d9d9000,
  0x9b29dc4a34a14a09d262564b7ed4f97519dd9659618319de0009b29d264b68a79251458f51c05c69f24202e9dd0009b29d262568a5b29d908564b90599b58f65091500e9da9db51579a01902653557a90d05b06501b5769dc0009b29d29d9,
  0x6989e06799e19d508507b64b52f58f5c506e64f6505025913415c612e3eb33d9e20009b29df9d268a96508706085407d58f9cc5b05bb64f0265bc22e3bb9e100099b9d89e00009b29d29dc4a04a34db9de4a77b74de7a908501b58f91b6509df,
  0x9e48169e90009e69b29e48119e80009e69b29e47f39e70009e49b19e60009e464d9e50009b29d29e24a04a34db9e34a77b74de7a908501b58f91b6509e40009b29e24a34a09df9d262564b9cc7ed4f99657519dd9e30009b29df9d262568a5b2,
  0x7152b9ec85407d0144e16987b34b40f212a27c9ed0009e79e69e89e99e59ea79f3e09674a79eb08852d5c35c45000715018fc4e169800e3427b339e1399ec0009e99e69e49e79e59b279f86c79204151c9eb0009e69b29e47949ea0009e69b2,
  0x5c399905e4db5c474479b50e50004004181967762a02b0265928094c91373429ef0009e49e59ea9e99e69b29e708307408191422d22b52b77e52d03a01574450e04002b5849ee0009e69e89e79e99e54a796779f3e09eb08852d5c35c4501500,
  0x9f79e69ea9e99e522d9f80009f69e405e9f70009f59e74f79f60009f49e49e85e79f50009f34a69f40009f04db9f30009ef4a39f20009ef4a19f10009ef4a09f00009e89e49b29e69e79e59e99ea9679ee79f7e19eb9ed3e008852e7af5214a6,
  0xa04000a019fd9b2a0051ba03000a009fd9b251ca020009fe9f901aa010009fe4a7a000009fc9f09f27989ff0009fb9f27b79fe0009fa9f80409fd0009fa9f80439fc0009f79f59f19ad9fb0009f79ea9f19f55869fa0009f79f19ea39e9f9000,
  0xa03a029ff026]

end CubeProof

set_option maxRecDepth 50000 in
set_option maxHeartbeats 16000000 in
theorem OMA.solution : OMA.R_RamseyNumbers_ramsey_number_four_five_R1_H2_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1_H2_R1.H2 := by
  intro a hF hC
  refine CubeProof.refuteInline 12 12 4095 63 1540 65 0xf000000000000000520000000000000000000000000000000000000000000000000000000064480000000000000000000000000000000d4800001b52000037f480000dfd2000000000000000000000000000000000000000000000000000000000d4800000000000000000000000000000000000000000000000000000000000000000000000019530000000000000db52000000d480000d752000037d4800000000000000000000000000f0ee5f60480000441102001e124104630020000001000040001f2c14410563002000ff1040001000ffff79e4b000000fff0714358e000000eb86a4860000000804c129004aad008040120004aad00002228a120200000000009000900400064a37920001a2140e09be6e7dc3ffbe27d30001a0181400bcfe510a40000408ff67deb4a00098ffeff7f4e71078fffbbff8400000ff73df9ff5b9380003ff9ff5b938000eb5601a8fc0000eb5601a8fc00000010001c4a700004100008458060001044208600400b27b7094a4f9d600028ccc48804508305bf4f48e79ff8320e0210200000000000a0800000030e3e0ed810000030e3e0eda720000301c0410da59800008000008c400004cdc0c1288918004cdc0c16de798004c0c6e3113a008006008080004108592ef2790bd08817fbbfbe57fb685ffffffffffffff7ff7fffffffe7f60953300000150846048c700012a
    _ _ CubeProof.traceData ?_ a hF hC
  decide +kernel
