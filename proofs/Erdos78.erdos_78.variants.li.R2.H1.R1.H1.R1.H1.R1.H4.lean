import OMAReductions.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1_H1_R1

-- Step Erdos78.erdos_78.variants.li.R2.H1.R1.H1.R1.H1.R1.H4: hypothesis H4 of reduction Erdos78.erdos_78.variants.li.R2.H1.R1.H1.R1.H1.R1
-- Credit: @wholien
open BitstringEncoding
open List (foldr take)

private abbrev B := List Bool
private def left (z : B) := (undelimit z).elim [] Prod.fst
private def right (z : B) := (undelimit z).elim [] Prod.snd

-- Run the fold on the payload first. The delimited counter is empty by the
-- time the header is processed, so the header leaves the state fixed.
private def step (s bd : B → B) (z : B) : B :=
  let a := left z.tail
  let x := left (right z.tail)
  if a.headD false then
    delimit (left a).tail ++ take (bd x).length (s ([z.headD false] ++ delimit (right a) ++ x))
  else a

private lemma run (x t : B) (b s bd : B → B) :
    let input := delimit x ++ t
    let bound := (delimit t ++ bd x).length
    let init := delimit t ++ take (bd x).length (b x)
    right (foldr (fun c a => take bound (step s bd (c :: delimit a ++ input)))
      (take bound init) input) =
      foldr (fun c a => take (bd x).length (s (c :: delimit a ++ x))) (take (bd x).length (b x)) t := by
  intro input bound init
  let act := fun (c : Bool) (a : B) => take bound (step s bd (c :: delimit a ++ input))
  let out := fun y : B => foldr (fun c a => take (bd x).length (s (c :: delimit a ++ x)))
    (take (bd x).length (b x)) y
  have h : ∀ y : B, y.length ≤ t.length → foldr act (take bound init) y =
      delimit (t.drop y.length) ++ out y := by
    intro y
    induction y with
    | nil =>
      intro _
      simp only [List.foldr_nil, List.length_nil, List.drop_zero]
      apply List.take_of_length_le
      simp [init, bound]
    | cons c y ih =>
      intro hy
      rw [List.foldr_cons, ih (by simp at hy; omega)]
      have hn : t.drop y.length ≠ [] := by
        intro he; have hl := congrArg List.length he; simp at hl hy; omega
      rw [show (c :: y).length = y.length + 1 from rfl, ← List.tail_drop]
      cases he : t.drop y.length with
      | nil => contradiction
      | cons d l =>
        have hlen := congrArg List.length he
        simp only [List.length_drop, List.length_cons] at hlen
        simp only [act, step, input, List.cons_append, List.tail_cons, left, right,
          undelimit_delimit, Option.elim_some, List.headD_cons]
        rw [show (delimit (d :: l) ++ out y).headD false = true by rfl, if_pos rfl]
        apply List.take_of_length_le
        simp only [bound, List.length_append, length_delimit, List.length_take]
        omega
  have done : ∀ y : B, foldr act (delimit [] ++ out t) y = delimit [] ++ out t := by
    intro y
    induction y with
    | nil => rfl
    | cons c y ih =>
      rw [List.foldr_cons, ih]
      simp only [act, step, List.cons_append, List.tail_cons, left, right, undelimit_delimit,
        Option.elim_some]
      rw [if_neg (by simp [delimit])]
      apply List.take_of_length_le
      have ho : (out t).length ≤ (bd x).length := by cases t <;> simp [out]
      simp only [bound, List.length_append, length_delimit, List.length_nil]; omega
  change right (foldr act (take bound init) (delimit x ++ t)) = out t
  rw [List.foldr_append, h t le_rfl, List.drop_length, done]
  simp only [right, undelimit_delimit, Option.elim_some]

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1_H1_R1.H4 := by
  unfold OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1_H1_R1.H4
  intro E
  have loop : ∀ it b s bd, E it → E b → E s → E bd → E (fun x => foldr (fun c a =>
      take (bd x).length (s (c :: delimit a ++ x))) (take (bd x).length (b x)) (it x)) := by
    intro it b s bd hi hb hs hd P i z co tl de fst snd sq k head rv a b' xw aw par tk dr cond comp ap br recu
    have I := hi P i z co tl de fst snd sq k head rv a b' xw aw par tk dr cond comp ap br recu
    have F := hb P i z co tl de fst snd sq k head rv a b' xw aw par tk dr cond comp ap br recu
    have S := hs P i z co tl de fst snd sq k head rv a b' xw aw par tk dr cond comp ap br recu
    have D := hd P i z co tl de fst snd sq k head rv a b' xw aw par tk dr cond comp ap br recu
    have L : P left := fst
    have R : P right := snd
    have A := comp _ _ L tl
    have X := comp _ _ L (comp _ _ R tl)
    have J : P (step s bd) := by
      have next := comp _ _ S (ap _ _ (ap _ _ head (comp _ _ de (comp _ _ R A))) X)
      exact cond _ _ _ A (ap _ _ (comp _ _ de (comp _ _ tl (comp _ _ L A)))
        (tk _ _ next (comp _ _ D X))) A
    have start := ap _ _ (comp _ _ de (comp _ _ I L)) (tk _ _ (comp _ _ F L) (comp _ _ D L))
    have bound := ap _ _ (comp _ _ de (comp _ _ I L)) (comp _ _ D L)
    have result := comp _ _ R (comp _ _ (recu _ _ _ start J bound) (ap _ _ de I))
    have eq : ∀ x : B, left (delimit x ++ it x) = x := by intro x; simp [left, undelimit_delimit]
    simpa only [eq, run] using result
  refine ⟨loop, ?_⟩
  intro n b s bd hn hb hs hd
  have st : E (fun z => s z.tail) := by
    intro P i z co tl de fst snd sq k head rv a b' xw aw par tk dr cond comp ap br recu
    have S := hs P i z co tl de fst snd sq k head rv a b' xw aw par tk dr cond comp ap br recu
    exact comp _ _ S tl
  have h := loop n b _ bd hn hb st hd
  convert h using 1
  funext x
  simp only [List.cons_append, List.tail_cons]
  induction n x with
  | nil => rfl
  | cons c l ih => rw [List.length_cons, Function.iterate_succ_apply', List.foldr_cons, ih]
