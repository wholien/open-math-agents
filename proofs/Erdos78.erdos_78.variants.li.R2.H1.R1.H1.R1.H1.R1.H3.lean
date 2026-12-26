import OMAReductions.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1_H1_R1

-- Step Erdos78.erdos_78.variants.li.R2.H1.R1.H1.R1.H1.R1.H3: hypothesis H3 of reduction Erdos78.erdos_78.variants.li.R2.H1.R1.H1.R1.H1.R1
-- Credit: @wholien
open BitstringEncoding
open List (replicate zipWith foldr foldl tail reverse take drop headD)

private abbrev acc (z : List Bool) := (undelimit z.tail).elim [] Prod.fst

private lemma mapFold (u : Bool → Bool) (x : List Bool) :
    foldr (fun c a => take x.length (u c :: acc (c :: (delimit a ++ x)))) ([] : List Bool) x = x.map u := by
  suffices ∀ y : List Bool, y.length ≤ x.length →
      foldr (fun c a => take x.length (u c :: acc (c :: (delimit a ++ x)))) ([] : List Bool) y = y.map u from
    this x le_rfl
  intro y
  induction y with
  | nil => simp
  | cons b l ih =>
    intro h
    rw [List.foldr_cons, ih (by simp at h; omega), List.map_cons]
    simp only [acc, List.tail_cons, undelimit_delimit, Option.elim_some]
    apply List.take_of_length_le
    simpa using h

private lemma aligned (op : Bool → Bool → Bool) (x y : List Bool) :
    let z := x.take y.length ++ y.take x.length
    zipWith op (take (z.length / 2) z) (drop (z.length / 2) z) = zipWith op x y := by
  dsimp
  have h : (x.take y.length ++ y.take x.length).length / 2 = (x.take y.length).length := by
    simp only [List.length_append, List.length_take]; omega
  rw [h, List.take_left, List.drop_left]
  clear h
  induction x generalizing y with
  | nil => simp
  | cons a l ih => cases y with
    | nil => simp
    | cons b r => simp [ih]

private lemma boolFold (op : Bool → Bool → Bool) (e : Bool) (x : List Bool) :
    foldr (fun c a => [op ((acc (c :: (delimit a ++ x))).headD false) c]) [e] x =
      [foldr (fun c a => op a c) e x] := by
  suffices ∀ y : List Bool,
      foldr (fun c a => [op ((acc (c :: (delimit a ++ x))).headD false) c]) [e] y =
        [foldr (fun c a => op a c) e y] from this x
  intro y
  induction y with
  | nil => rfl
  | cons b l ih => rw [List.foldr_cons, ih]; simp [acc, undelimit_delimit]

theorem OMA.solution : OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1_H1_R1.H3 := by
  unfold OMA.R_Erdos78_erdos_78_variants_li_R2_H1_R1_H1_R1_H1_R1.H3
  intro E
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f c hf
    have h : (fun x => replicate (f x).length c) = (fun x => (f x).map (fun _ => c)) := by
      funext x; simp
    rw [h]
    intro P i z co tl de fst snd sq k hd rv a b xw aw par tk dr cond comp ap br recu
    have hstep : P (fun l => c :: acc l) := by
      have ha := comp _ _ fst tl
      exact comp _ _ (co c) ha
    simpa only [List.take_nil, List.cons_append, mapFold (fun _ => c)] using comp _ _ (recu _ _ _ z hstep i)
      (hf P i z co tl de fst snd sq k hd rv a b xw aw par tk dr cond comp ap br recu)
  · intro f hf P i z co tl de fst snd sq k hd rv a b xw aw par tk dr cond comp ap br recu
    have hstep : P (fun l => (!l.headD false) :: acc l) := by
      have h := br _ _ (comp _ _ (co false) (comp _ _ fst tl)) (comp _ _ (co true) (comp _ _ fst tl))
      convert h using 1
      funext l; cases h : l.headD false <;> simp [acc]
    have h := comp _ _ (recu _ _ _ z hstep i)
      (hf P i z co tl de fst snd sq k hd rv a b xw aw par tk dr cond comp ap br recu)
    simpa only [List.take_nil, List.cons_append, List.headD_cons, mapFold not] using h
  · intro f g hf hg P i z co tl de fst snd sq k hd rv a b xw aw par tk dr cond comp ap br recu
    have F := hf P i z co tl de fst snd sq k hd rv a b xw aw par tk dr cond comp ap br recu
    have G := hg P i z co tl de fst snd sq k hd rv a b xw aw par tk dr cond comp ap br recu
    simpa only [aligned] using comp _ _ xw (ap _ _ (tk _ _ F G) (tk _ _ G F))
  · intro f g hf hg P i z co tl de fst snd sq k hd rv a b xw aw par tk dr cond comp ap br recu
    have F := hf P i z co tl de fst snd sq k hd rv a b xw aw par tk dr cond comp ap br recu
    have G := hg P i z co tl de fst snd sq k hd rv a b xw aw par tk dr cond comp ap br recu
    simpa only [aligned] using comp _ _ aw (ap _ _ (tk _ _ F G) (tk _ _ G F))
  · intro f hf P i z co tl de fst snd sq k hd rv a b xw aw par tk dr cond comp ap br recu
    have F := hf P i z co tl de fst snd sq k hd rv a b xw aw par tk dr cond comp ap br recu
    have hstep : P (fun l => [or ((acc l).headD false) (l.headD false)]) := by
      convert br _ _ (k [true]) (comp _ _ hd (comp _ _ fst tl)) using 1
      funext l; cases h : l.headD false <;> simp [acc]
    simpa only [List.length_singleton, List.take_succ_cons, List.take_zero, List.cons_append,
      List.headD_cons, List.foldl_eq_foldr_reverse, boolFold or false] using
      comp _ _ (recu _ _ _ (k [false]) hstep (k [true])) (comp _ _ rv F)
  · intro f hf P i z co tl de fst snd sq k hd rv a b xw aw par tk dr cond comp ap br recu
    have F := hf P i z co tl de fst snd sq k hd rv a b xw aw par tk dr cond comp ap br recu
    have hstep : P (fun l => [and ((acc l).headD false) (l.headD false)]) := by
      convert br _ _ (comp _ _ hd (comp _ _ fst tl)) (k [false]) using 1
      funext l; cases h : l.headD false <;> simp [acc]
    simpa only [List.length_singleton, List.take_succ_cons, List.take_zero, List.cons_append,
      List.headD_cons, List.foldl_eq_foldr_reverse, boolFold and true] using
      comp _ _ (recu _ _ _ (k [true]) hstep (k [true])) (comp _ _ rv F)
