import OMAReductions.R_Erdos617_erdos_617_R1_H3_R1_H2_R3_H2_R1

-- Step Erdos617.erdos_617.R1.H3.R1.H2.R3.H2.R1.H1: hypothesis H1 of reduction Erdos617.erdos_617.R1.H3.R1.H2.R3.H2.R1
-- Credit: @wholien
-- H1 := ∀ r:Nat,7≤r→∀ (G:SimpleGraph (Fin (r^2+1))) [DecidableRel G.Adj],   (∀ v,G.degree v≤r)→   (∀ A:Finset (Fin (r^2+1)),G.IsClique (A:Set (Fin (r^2+1)))→A.card≤r)→   ∃ A:Finset (Fin (r^2+1)),A.card=r+1 ∧ G.IsIndepSet (A:Set (Fin (r^2+1)))
-- Credit: @derek1403
-- Brooks theorem in the regular case, by strong induction on a vertex set: a longest path
-- yields a cycle through all neighbours of its first vertex, the rest is coloured by
-- induction, and the cycle is coloured greedily in an explicit order.

open Finset
open scoped Sym2

namespace OMA.Brooks617

section Generic
variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}

/-- `f` is a proper colouring of the vertex set `A`. -/
def ProperOn (f : V → Fin k) (A : Finset V) : Prop :=
  ∀ u ∈ A, ∀ w ∈ A, G.Adj u w → f u ≠ f w

/-- Every entry of the list is special or has a neighbour later in the list. -/
def Good (sp : V → Prop) : List V → Prop
  | [] => True
  | v :: t => (sp v ∨ ∃ w ∈ t, G.Adj v w) ∧ Good sp t

theorem properOn_mono {f : V → Fin k} {A B : Finset V} (h : ProperOn G f A) (hBA : B ⊆ A) :
    ProperOn G f B := fun u hu w hw huw => h u (hBA hu) w (hBA hw) huw

theorem extend_avoid {f : V → Fin k} {A : Finset V} {v : V} (hf : ProperOn G f A) (hv : v ∉ A)
    (c : Fin k) (hc : ∀ x ∈ A, G.Adj v x → f x ≠ c) :
    ProperOn G (Function.update f v c) (insert v A) := by
  intro u hu w hw huw
  rw [Finset.mem_insert] at hu hw
  by_cases hu' : u = v
  · subst hu'
    have hw' : w ≠ u := (G.ne_of_adj huw).symm
    rcases hw with hw | hw
    · exact absurd hw hw'
    rw [Function.update_self, Function.update_of_ne hw']
    exact (hc w hw huw).symm
  · by_cases hw' : w = v
    · subst hw'
      rcases hu with hu | hu
      · exact absurd hu hu'
      rw [Function.update_self, Function.update_of_ne hu']
      exact hc u hu (G.adj_symm huw)
    · rcases hu with hu | hu
      · exact absurd hu hu'
      rcases hw with hw | hw
      · exact absurd hw hw'
      rw [Function.update_of_ne hu', Function.update_of_ne hw']
      exact hf u hu w hw huw

theorem exists_color {f : V → Fin k} {A : Finset V} {v : V}
    (h : ((A.filter (G.Adj v)).image f).card < k) :
    ∃ c : Fin k, ∀ x ∈ A, G.Adj v x → f x ≠ c := by
  have h2 : ((A.filter (G.Adj v)).image f).card < (Finset.univ : Finset (Fin k)).card := by
    simpa using h
  obtain ⟨c, -, hc⟩ := Finset.exists_mem_notMem_of_card_lt_card h2
  refine ⟨c, fun x hx hvx hfx => hc ?_⟩
  exact Finset.mem_image.2 ⟨x, Finset.mem_filter.2 ⟨hx, hvx⟩, hfx⟩

theorem card_img_lt {f : V → Fin k} {A : Finset V} {v w : V} (hdeg : G.degree v ≤ k)
    (hvw : G.Adj v w)
    (hsub : (A.filter (G.Adj v)).image f ⊆ ((G.neighborFinset v).erase w).image f) :
    ((A.filter (G.Adj v)).image f).card < k := by
  have h1 := Finset.card_le_card hsub
  have h2 := Finset.card_image_le (s := (G.neighborFinset v).erase w) (f := f)
  have h3 : ((G.neighborFinset v).erase w).card = G.degree v - 1 := by
    rw [Finset.card_erase_of_mem ((G.mem_neighborFinset v w).2 hvw),
      SimpleGraph.card_neighborFinset_eq_degree]
  have h4 : 0 < G.degree v := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.card_pos.2 ⟨w, (G.mem_neighborFinset v w).2 hvw⟩
  omega

theorem extend_list (hdeg : ∀ v, G.degree v ≤ k) (sp : V → Prop) :
    ∀ (q : List V) (A : Finset V) (f : V → Fin k), ProperOn G f A → q.Nodup →
      (∀ v ∈ q, v ∉ A) → Good G sp q →
      (∀ v, sp v → ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ G.Adj v x ∧ G.Adj v y ∧ f x = f y) →
      ∃ g : V → Fin k, ProperOn G g (A ∪ q.toFinset)
  | [], A, f, hf, _, _, _, _ => ⟨f, by simpa using hf⟩
  | v :: t, A, f, hf, hnd, hd, hg, hsp => by
    have hvA : v ∉ A := hd v (by simp)
    have hvt : v ∉ t := (List.nodup_cons.1 hnd).1
    obtain ⟨c, hc⟩ : ∃ c : Fin k, ∀ x ∈ A, G.Adj v x → f x ≠ c := by
      apply exists_color G
      rcases hg.1 with hs | ⟨w, hwt, hvw⟩
      · obtain ⟨x, hx, y, hy, hxy, hvx, hvy, hfxy⟩ := hsp v hs
        refine card_img_lt G (hdeg v) hvx ?_
        intro z hz
        obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 hz
        rw [Finset.mem_filter] at hu
        by_cases hux : u = x
        · rw [hux]
          exact Finset.mem_image.2 ⟨y, Finset.mem_erase.2 ⟨fun h => hxy h.symm,
            (G.mem_neighborFinset v y).2 hvy⟩, hfxy.symm⟩
        · exact Finset.mem_image.2 ⟨u, Finset.mem_erase.2 ⟨hux,
            (G.mem_neighborFinset v u).2 hu.2⟩, rfl⟩
      · refine card_img_lt G (hdeg v) hvw ?_
        apply Finset.image_subset_image
        intro u hu
        rw [Finset.mem_filter] at hu
        refine Finset.mem_erase.2 ⟨?_, (G.mem_neighborFinset v u).2 hu.2⟩
        rintro rfl
        exact hd u (List.mem_cons_of_mem _ hwt) hu.1
    have hf1 := extend_avoid G hf hvA c hc
    obtain ⟨g, hg'⟩ := extend_list hdeg sp t (insert v A) (Function.update f v c) hf1
      (List.nodup_cons.1 hnd).2
      (fun w hw => by
        rw [Finset.mem_insert, not_or]
        exact ⟨fun h => hvt (h ▸ hw), hd w (List.mem_cons_of_mem _ hw)⟩)
      hg.2
      (fun u hu => by
        obtain ⟨x, hx, y, hy, hxy, hvx, hvy, hfxy⟩ := hsp u hu
        have hxv : x ≠ v := fun h => hvA (h ▸ hx)
        have hyv : y ≠ v := fun h => hvA (h ▸ hy)
        refine ⟨x, Finset.mem_insert_of_mem hx, y, Finset.mem_insert_of_mem hy, hxy, hvx, hvy, ?_⟩
        rw [Function.update_of_ne hxv, Function.update_of_ne hyv]
        exact hfxy)
    refine ⟨g, properOn_mono G hg' ?_⟩
    intro x hx
    simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
    tauto

theorem good_append (sp : V → Prop) {r : List V} {y : V} (hy : y ∈ r) (hr : Good G sp r) :
    ∀ l : List V, (l ++ [y]).IsChain G.Adj → Good G sp (l ++ r)
  | [], _ => by simpa using hr
  | a :: l, h => by
    show (sp a ∨ ∃ w ∈ l ++ r, G.Adj a w) ∧ Good G sp (l ++ r)
    refine ⟨Or.inr ?_, good_append sp hy hr l (List.isChain_cons.1 h).2⟩
    cases l with
    | nil => exact ⟨y, by simpa using hy, List.isChain_pair.1 h⟩
    | cons b l => exact ⟨b, by simp, (List.isChain_cons_cons.1 h).1⟩

theorem rot_aux {x a b : V} {L l1 l2 : List V} (hc : (x :: L ++ [x]).IsChain G.Adj)
    (he : x :: L = l1 ++ a :: b :: l2) :
    ∃ T, (a :: b :: T).IsChain G.Adj ∧ (a :: b :: T).Perm (x :: L) := by
  rcases l1 with _ | ⟨h, l1⟩
  · simp only [List.nil_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    exact ⟨l2, hc.left_of_append, List.Perm.refl _⟩
  · simp only [List.cons_append, List.cons.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    have h1 : ((x :: l1) ++ a :: (b :: (l2 ++ [x]))).IsChain G.Adj := by
      rw [show (x :: l1) ++ a :: (b :: (l2 ++ [x])) = (x :: (l1 ++ a :: b :: l2)) ++ [x] by simp]
      exact hc
    obtain ⟨h2, h3⟩ := List.isChain_split.1 h1
    refine ⟨l2 ++ x :: l1, ?_, ?_⟩
    · have : ((a :: b :: l2) ++ x :: l1).IsChain G.Adj :=
        List.isChain_split.2 ⟨h3, h2.left_of_append⟩
      exact this
    · exact List.perm_append_comm (l₁ := a :: b :: l2) (l₂ := x :: l1)

end Generic

theorem first_change {α : Type*} (P : α → Prop) :
    ∀ (l : List α) (a : α), P a → (∃ b ∈ l, ¬P b) →
      ∃ l1 x y l2, a :: l = l1 ++ x :: y :: l2 ∧ P x ∧ ¬P y
  | [], _, _, ⟨b, hb, _⟩ => by simp at hb
  | h :: t, a, ha, hb => by
    by_cases hh : P h
    · obtain ⟨b, hb1, hb2⟩ := hb
      have hbt : ∃ b ∈ t, ¬P b := by
        rcases List.mem_cons.1 hb1 with rfl | hb1
        · exact absurd hh hb2
        · exact ⟨b, hb1, hb2⟩
      obtain ⟨l1, x, y, l2, he, hx, hy⟩ := first_change P t h hh hbt
      exact ⟨a :: l1, x, y, l2, by rw [he]; rfl, hx, hy⟩
    · exact ⟨[], a, h, t, rfl, ha, hh⟩

theorem last_split {α : Type*} (Q : α → Prop) :
    ∀ t : List α, (∃ x ∈ t, Q x) → ∃ m e s, t = m ++ e :: s ∧ Q e ∧ ∀ x ∈ s, ¬Q x
  | [], ⟨x, hx, _⟩ => by simp at hx
  | a :: t, h => by
    by_cases ht : ∃ x ∈ t, Q x
    · obtain ⟨m, e, s, rfl, he, hs⟩ := last_split Q t ht
      exact ⟨a :: m, e, s, rfl, he, hs⟩
    · obtain ⟨x, hx, hq⟩ := h
      rcases List.mem_cons.1 hx with rfl | hx
      · exact ⟨[], x, t, rfl, hq, fun y hy hy' => ht ⟨y, hy, hy'⟩⟩
      · exact absurd ⟨x, hx, hq⟩ ht


section Cases
variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}

theorem good_cons (sp : V → Prop) (v : V) (t : List V) :
    Good G sp (v :: t) ↔ (sp v ∨ ∃ w ∈ t, G.Adj v w) ∧ Good G sp t := Iff.rfl

theorem good_single (sp : V → Prop) (v : V) (h : sp v) : Good G sp [v] :=
  (good_cons G sp v []).2 ⟨Or.inl h, trivial⟩

theorem exists_cycle (hk : 3 ≤ k) (S : Finset V) (hS : S.Nonempty)
    (hst : ∀ v ∈ S, G.neighborFinset v ⊆ S ∧ (G.neighborFinset v).card = k) :
    ∃ c0 c1 e : V, ∃ T : List V, (c0 :: c1 :: T ++ [e]).Nodup ∧
      (c0 :: c1 :: T ++ [e]).IsChain G.Adj ∧ G.Adj c0 e ∧
      (∀ x ∈ c0 :: c1 :: T ++ [e], x ∈ S) ∧ (∀ x, G.Adj c0 x → x ∈ c0 :: c1 :: T ++ [e]) := by
  classical
  let P : ℕ → Prop := fun n =>
    ∃ l : List V, l.length = n ∧ l.Nodup ∧ l.IsChain G.Adj ∧ ∀ x ∈ l, x ∈ S
  have hbd : ∀ n, P n → n ≤ S.card := by
    rintro n ⟨l, rfl, hnd, -, hS'⟩
    rw [← List.toFinset_card_of_nodup hnd]
    exact Finset.card_le_card (fun x hx => hS' x (List.mem_toFinset.1 hx))
  obtain ⟨v, hv⟩ := hS
  have hP1 : P 1 := ⟨[v], rfl, List.nodup_singleton v, List.isChain_singleton v, by simpa using hv⟩
  have h1 : 1 ≤ S.card := hbd 1 hP1
  obtain ⟨l, hlen, hnd, hch, hlS⟩ := Nat.findGreatest_spec h1 hP1
  have hmax : ∀ l' : List V, l'.Nodup → l'.IsChain G.Adj → (∀ x ∈ l', x ∈ S) →
      l'.length ≤ l.length := by
    intro l' h1' h2' h3'
    rw [hlen]
    exact Nat.le_findGreatest (hbd _ ⟨l', rfl, h1', h2', h3'⟩) ⟨l', rfl, h1', h2', h3'⟩
  have hlen1 : 1 ≤ l.length := hlen ▸ Nat.le_findGreatest h1 hP1
  obtain ⟨c0, t, rfl⟩ : ∃ c0 t, l = c0 :: t := by
    cases l with
    | nil => simp at hlen1
    | cons c0 t => exact ⟨c0, t, rfl⟩
  have hc0S : c0 ∈ S := hlS c0 (by simp)
  have hNt : ∀ x, G.Adj c0 x → x ∈ t := by
    intro x hx
    by_contra hxt
    have hxc : x ∉ c0 :: t := by
      rw [List.mem_cons, not_or]; exact ⟨(G.ne_of_adj hx).symm, hxt⟩
    have := hmax (x :: c0 :: t) (List.nodup_cons.2 ⟨hxc, hnd⟩)
      (hch.cons (by simpa using G.adj_symm hx)) (by
        intro y hy
        rcases List.mem_cons.1 hy with rfl | hy
        · exact (hst c0 hc0S).1 ((G.mem_neighborFinset c0 y).2 hx)
        · exact hlS y hy)
    simp at this
  have hk0 := (hst c0 hc0S).2
  obtain ⟨x0, hx0⟩ : (G.neighborFinset c0).Nonempty := Finset.card_pos.1 (by omega)
  rw [G.mem_neighborFinset] at hx0
  obtain ⟨m, e, s, rfl, hce, hs⟩ := last_split (G.Adj c0) t ⟨x0, hNt x0 hx0, hx0⟩
  have hNp : ∀ x, G.Adj c0 x → x ∈ c0 :: m ++ [e] := by
    intro x hx
    have := hNt x hx
    rcases List.mem_append.1 this with h | h
    · simp [h]
    · rcases List.mem_cons.1 h with rfl | h
      · simp
      · exact absurd hx (hs x h)
  obtain ⟨c1, T, rfl⟩ : ∃ c1 T, m = c1 :: T := by
    cases m with
    | cons c1 T => exact ⟨c1, T, rfl⟩
    | nil =>
      exfalso
      have hsub : G.neighborFinset c0 ⊆ {e} := by
        intro x hx
        rw [G.mem_neighborFinset] at hx
        have := hNp x hx
        simp only [List.nil_append, List.cons_append, List.mem_cons,
          List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl
        · exact absurd hx G.irrefl
        · simp
      have := Finset.card_le_card hsub
      rw [Finset.card_singleton] at this
      omega
  have heq : c0 :: (c1 :: T ++ e :: s) = (c0 :: c1 :: T ++ [e]) ++ s := by simp
  rw [heq] at hnd hch hlS
  exact ⟨c0, c1, e, T, hnd.sublist (List.sublist_append_left _ _), hch.left_of_append, hce,
    fun x hx => hlS x (List.mem_append_left _ hx), hNp⟩

theorem finish (hdeg : ∀ v, G.degree v ≤ k) {S A : Finset V} {f : V → Fin k}
    (hf : ProperOn G f A) (q : List V) (sp : V → Prop) (hq : q.Nodup) (hd : ∀ v ∈ q, v ∉ A)
    (hg : Good G sp q)
    (hsp : ∀ v, sp v → ∃ x ∈ A, ∃ y ∈ A, x ≠ y ∧ G.Adj v x ∧ G.Adj v y ∧ f x = f y)
    (hcov : ∀ x ∈ S, x ∈ A ∨ x ∈ q) : ∃ g : V → Fin k, ProperOn G g S := by
  obtain ⟨g, hg'⟩ := extend_list G hdeg sp q A f hf hq hd hg hsp
  exact ⟨g, properOn_mono G hg' (fun x hx => by rcases hcov x hx with h | h <;> simp [h])⟩

theorem case_one (hdeg : ∀ v, G.degree v ≤ k) {S A : Finset V} {f : V → Fin k}
    (hf : ProperOn G f A) {x : V} {L : List V}
    (hc : (x :: L ++ [x]).IsChain G.Adj) (hnd : (x :: L).Nodup) (hdis : ∀ v ∈ x :: L, v ∉ A)
    (hPx : ∀ y ∈ A, ¬G.Adj x y) (hb : ∃ b ∈ L, ∃ u ∈ A, G.Adj b u)
    (hcov : ∀ s ∈ S, s ∈ A ∨ s ∈ x :: L) : ∃ g : V → Fin k, ProperOn G g S := by
  obtain ⟨l1, a, b, l2, he, ha, hb'⟩ := first_change (fun v => ∀ y ∈ A, ¬G.Adj v y) L x hPx (by
    obtain ⟨b, hbL, u, hu, hbu⟩ := hb
    exact ⟨b, hbL, fun h => h u hu hbu⟩)
  push_neg at hb'
  obtain ⟨u, hu, hbu⟩ := hb'
  obtain ⟨T, hch, hperm⟩ := rot_aux G hc he
  have hnd' : (a :: b :: T).Nodup := hperm.nodup_iff.2 hnd
  have hmem : ∀ v, v ∈ a :: b :: T → v ∉ A := fun v hv => hdis v (hperm.subset hv)
  have haA : a ∉ A := hmem a (by simp)
  have hau : a ≠ u := fun h => haA (h ▸ hu)
  have hab : G.Adj a b := (List.isChain_cons_cons.1 hch).1
  have hf1 : ProperOn G (Function.update f a (f u)) (insert a A) :=
    extend_avoid G hf haA (f u) (fun y hy hay => absurd hay (ha y hy))
  refine finish G hdeg hf1 (b :: T).reverse (fun v => v = b)
    (List.nodup_reverse.2 (List.nodup_cons.1 hnd').2) ?_ ?_ ?_ ?_
  · intro v hv
    rw [List.mem_reverse] at hv
    rw [Finset.mem_insert, not_or]
    exact ⟨fun h => (List.nodup_cons.1 hnd').1 (h ▸ hv), hmem v (List.mem_cons_of_mem _ hv)⟩
  · rw [List.reverse_cons]
    refine good_append G (fun v => v = b) (List.mem_singleton_self b)
      (good_single G (fun v => v = b) b rfl) T.reverse ?_
    rw [← List.reverse_cons]
    exact List.isChain_reverse.2 ((List.isChain_cons_cons.1 hch).2.imp (fun _ _ h => G.adj_symm h))
  · rintro v rfl
    refine ⟨a, Finset.mem_insert_self _ _, u, Finset.mem_insert_of_mem hu, hau, G.adj_symm hab,
      hbu, ?_⟩
    rw [Function.update_self, Function.update_of_ne hau.symm]
  · intro s hs
    rcases hcov s hs with h | h
    · exact Or.inl (Finset.mem_insert_of_mem h)
    · have := hperm.symm.subset h
      rcases List.mem_cons.1 this with rfl | h'
      · exact Or.inl (Finset.mem_insert_self _ _)
      · exact Or.inr (List.mem_reverse.2 h')

end Cases

section Cases2
variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}

theorem case_two_a (hk : 3 ≤ k) (hdeg : ∀ v, G.degree v ≤ k) {S A : Finset V} {f : V → Fin k}
    (hf : ProperOn G f A) {c0 c1 e : V} {T : List V}
    (hnd : (c0 :: c1 :: T ++ [e]).Nodup) (hch : (c0 :: c1 :: T ++ [e]).IsChain G.Adj)
    (hce : G.Adj c0 e) (hdis : ∀ v ∈ c0 :: c1 :: T ++ [e], v ∉ A)
    (hP : ∀ v ∈ c0 :: c1 :: T ++ [e], ∀ y ∈ A, ¬G.Adj v y)
    (hc : ∃ c ∈ T, G.Adj c0 c) (h1e : ¬G.Adj c1 e)
    (hcov : ∀ s ∈ S, s ∈ A ∨ s ∈ c0 :: c1 :: T ++ [e]) : ∃ g : V → Fin k, ProperOn G g S := by
  obtain ⟨c, hcT, hc0c⟩ := hc
  obtain ⟨T1, T2, rfl⟩ := List.append_of_mem hcT
  have hperm : (c1 :: e :: (T1 ++ (T2.reverse ++ [c, c0]))).Perm
      (c0 :: c1 :: (T1 ++ c :: T2) ++ [e]) := by
    rw [List.perm_iff_count]; intro z
    simp only [List.count_cons, List.count_append, List.count_nil, List.count_reverse]
    omega
  have hnd' := hperm.nodup_iff.2 hnd
  have hc1 : c1 ∉ e :: (T1 ++ (T2.reverse ++ [c, c0])) := (List.nodup_cons.1 hnd').1
  have he1 : e ∉ T1 ++ (T2.reverse ++ [c, c0]) := (List.nodup_cons.1 (List.nodup_cons.1 hnd').2).1
  have hq : (T1 ++ (T2.reverse ++ [c, c0])).Nodup := (List.nodup_cons.1 (List.nodup_cons.1 hnd').2).2
  have hc1e : c1 ≠ e := fun h => hc1 (h ▸ List.mem_cons_self)
  have hc1A : c1 ∉ A := hdis c1 (by simp)
  have heA : e ∉ A := hdis e (by simp)
  let z : Fin k := ⟨0, by omega⟩
  have hf1 : ProperOn G (Function.update f c1 z) (insert c1 A) :=
    extend_avoid G hf hc1A z (fun y hy h => absurd h (hP c1 (by simp) y hy))
  have heA' : e ∉ insert c1 A := by
    rw [Finset.mem_insert, not_or]; exact ⟨fun h => hc1e h.symm, heA⟩
  have hf2 : ProperOn G (Function.update (Function.update f c1 z) e z) (insert e (insert c1 A)) := by
    refine extend_avoid G hf1 heA' z (fun y hy hey => ?_)
    rcases Finset.mem_insert.1 hy with rfl | hy
    · exact absurd (G.adj_symm hey) h1e
    · exact absurd hey (hP e (by simp) y hy)
  have h1 : ((c0 :: c1 :: T1) ++ c :: (T2 ++ [e])).IsChain G.Adj := by
    rw [show (c0 :: c1 :: T1) ++ c :: (T2 ++ [e]) = c0 :: c1 :: (T1 ++ c :: T2) ++ [e] by simp]
    exact hch
  obtain ⟨h2, h3⟩ := List.isChain_split.1 h1
  have h4 : ((c :: T2) ++ [e]).IsChain G.Adj := h3
  have hT1 : (T1 ++ [c]).IsChain G.Adj := (List.isChain_cons.1 (List.isChain_cons.1 h2).2).2
  have hT2 : (T2.reverse ++ [c]).IsChain G.Adj := by
    rw [← List.reverse_cons]
    exact List.isChain_reverse.2 (h4.left_of_append.imp (fun _ _ h => G.adj_symm h))
  have hc01 : G.Adj c0 c1 := (List.isChain_cons_cons.1 hch).1
  refine finish G hdeg hf2 (T1 ++ (T2.reverse ++ [c, c0])) (fun v => v = c0) hq ?_ ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_insert, Finset.mem_insert, not_or, not_or]
    refine ⟨fun h => he1 (h ▸ hv), fun h => hc1 (h ▸ List.mem_cons_of_mem _ hv), ?_⟩
    exact hdis v (hperm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)))
  · have g0 := good_single G (fun v => v = c0) c0 rfl
    have g1 : Good G (fun v => v = c0) [c, c0] :=
      (good_cons G _ c [c0]).2 ⟨Or.inr ⟨c0, by simp, G.adj_symm hc0c⟩, g0⟩
    have g2 := good_append G (fun v => v = c0) (y := c) (by simp) g1 T2.reverse hT2
    exact good_append G (fun v => v = c0) (y := c) (by simp) g2 T1 hT1
  · rintro v rfl
    refine ⟨c1, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), e,
      Finset.mem_insert_self _ _, hc1e, hc01, hce, ?_⟩
    rw [Function.update_self, Function.update_of_ne hc1e, Function.update_self]
  · intro s hs
    rcases hcov s hs with h | h
    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    · rcases List.mem_cons.1 (hperm.symm.subset h) with rfl | h
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · rcases List.mem_cons.1 h with rfl | h
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr h

theorem case_two_b (hk : 3 ≤ k) (hdeg : ∀ v, G.degree v ≤ k) {S A : Finset V} {f : V → Fin k}
    (hf : ProperOn G f A) {c0 c1 e : V} {T : List V}
    (hnd : (c0 :: c1 :: T ++ [e]).Nodup) (hch : (c0 :: c1 :: T ++ [e]).IsChain G.Adj)
    (hdis : ∀ v ∈ c0 :: c1 :: T ++ [e], v ∉ A)
    (hP : ∀ v ∈ c0 :: c1 :: T ++ [e], ∀ y ∈ A, ¬G.Adj v y)
    (hy : ∃ y ∈ T, ¬G.Adj c0 y) (h1e : G.Adj c1 e)
    (hcov : ∀ s ∈ S, s ∈ A ∨ s ∈ c0 :: c1 :: T ++ [e]) : ∃ g : V → Fin k, ProperOn G g S := by
  have hc01 : G.Adj c0 c1 := (List.isChain_cons_cons.1 hch).1
  obtain ⟨l1, z, y, R, he, hz, hy'⟩ := first_change (G.Adj c0) T c1 hc01 hy
  rw [he] at hnd hch hdis hP hcov
  have hperm : (c0 :: y :: (R ++ e :: (l1 ++ [z]))).Perm (c0 :: (l1 ++ z :: y :: R) ++ [e]) := by
    rw [List.perm_iff_count]; intro w
    simp only [List.count_cons, List.count_append, List.count_nil]
    omega
  have hnd' := hperm.nodup_iff.2 hnd
  have hc0 : c0 ∉ y :: (R ++ e :: (l1 ++ [z])) := (List.nodup_cons.1 hnd').1
  have hy1 : y ∉ R ++ e :: (l1 ++ [z]) := (List.nodup_cons.1 (List.nodup_cons.1 hnd').2).1
  have hq : (R ++ e :: (l1 ++ [z])).Nodup := (List.nodup_cons.1 (List.nodup_cons.1 hnd').2).2
  have hc0y : c0 ≠ y := fun h => hc0 (h ▸ List.mem_cons_self)
  have hc0A : c0 ∉ A := hdis c0 (by simp)
  have hyA : y ∉ A := hdis y (by simp)
  let zc : Fin k := ⟨0, by omega⟩
  have hf1 : ProperOn G (Function.update f c0 zc) (insert c0 A) :=
    extend_avoid G hf hc0A zc (fun w hw h => absurd h (hP c0 (by simp) w hw))
  have hyA' : y ∉ insert c0 A := by
    rw [Finset.mem_insert, not_or]; exact ⟨fun h => hc0y h.symm, hyA⟩
  have hf2 : ProperOn G (Function.update (Function.update f c0 zc) y zc) (insert y (insert c0 A)) := by
    refine extend_avoid G hf1 hyA' zc (fun w hw hyw => ?_)
    rcases Finset.mem_insert.1 hw with rfl | hw
    · exact absurd (G.adj_symm hyw) hy'
    · exact absurd hyw (hP y (by simp) w hw)
  have h1 : ((c0 :: l1) ++ z :: (y :: (R ++ [e]))).IsChain G.Adj := by
    rw [show (c0 :: l1) ++ z :: (y :: (R ++ [e])) = c0 :: (l1 ++ z :: y :: R) ++ [e] by simp]
    exact hch
  obtain ⟨h2, h3⟩ := List.isChain_split.1 h1
  have hl1 : (l1 ++ [z]).IsChain G.Adj := (List.isChain_cons.1 h2).2
  have hzy : G.Adj z y := (List.isChain_cons_cons.1 h3).1
  have hR : (R ++ [e]).IsChain G.Adj := (List.isChain_cons.1 (List.isChain_cons_cons.1 h3).2).2
  have hc1m : c1 ∈ l1 ++ [z] := by
    cases l1 with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at he
      simp [he.1]
    | cons h l1 =>
      simp only [List.cons_append, List.cons.injEq] at he
      simp [he.1]
  refine finish G hdeg hf2 (R ++ e :: (l1 ++ [z])) (fun v => v = z) hq ?_ ?_ ?_ ?_
  · intro v hv
    rw [Finset.mem_insert, Finset.mem_insert, not_or, not_or]
    refine ⟨fun h => hy1 (h ▸ hv), fun h => hc0 (h ▸ List.mem_cons_of_mem _ hv), ?_⟩
    exact hdis v (hperm.subset (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hv)))
  · have g0 := good_single G (fun v => v = z) z rfl
    have g1 := good_append G (fun v => v = z) (y := z) (by simp) g0 l1 hl1
    have g2 : Good G (fun v => v = z) (e :: (l1 ++ [z])) :=
      (good_cons G _ e _).2 ⟨Or.inr ⟨c1, hc1m, G.adj_symm h1e⟩, g1⟩
    exact good_append G (fun v => v = z) (y := e) (by simp) g2 R hR
  · rintro v rfl
    refine ⟨c0, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _), y,
      Finset.mem_insert_self _ _, hc0y, G.adj_symm hz, hzy, ?_⟩
    rw [Function.update_self, Function.update_of_ne hc0y, Function.update_self]
  · intro s hs
    rcases hcov s hs with h | h
    · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem h))
    · rcases List.mem_cons.1 (hperm.symm.subset h) with rfl | h
      · exact Or.inl (Finset.mem_insert_of_mem (Finset.mem_insert_self _ _))
      · rcases List.mem_cons.1 h with rfl | h
        · exact Or.inl (Finset.mem_insert_self _ _)
        · exact Or.inr h

end Cases2

section Main
variable {V : Type*} [DecidableEq V] [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}

theorem main_step (hk : 3 ≤ k) (hdeg : ∀ v, G.degree v ≤ k)
    (hclq : ∀ s : Finset V, s.card = k + 1 → ∃ u ∈ s, ∃ w ∈ s, u ≠ w ∧ ¬G.Adj u w)
    (S : Finset V) (hS : S.Nonempty)
    (hst : ∀ v ∈ S, G.neighborFinset v ⊆ S ∧ (G.neighborFinset v).card = k)
    (ih : ∀ t ⊂ S, ∃ f : V → Fin k, ProperOn G f t) : ∃ g : V → Fin k, ProperOn G g S := by
  obtain ⟨c0, c1, e, T, hnd, hch, hce, hpS, hNp⟩ := exists_cycle G hk S hS hst
  have hAS : S \ (c0 :: c1 :: T ++ [e]).toFinset ⊂ S := by
    refine ⟨Finset.sdiff_subset, fun h => ?_⟩
    have := h (hpS c0 (by simp))
    simp at this
  obtain ⟨f, hf⟩ := ih _ hAS
  have hdis : ∀ v ∈ c0 :: c1 :: T ++ [e], v ∉ S \ (c0 :: c1 :: T ++ [e]).toFinset :=
    fun v hv h => (Finset.mem_sdiff.1 h).2 (List.mem_toFinset.2 hv)
  have hcov : ∀ s ∈ S, s ∈ S \ (c0 :: c1 :: T ++ [e]).toFinset ∨ s ∈ c0 :: c1 :: T ++ [e] := by
    intro s hs
    by_cases h : s ∈ c0 :: c1 :: T ++ [e]
    · exact Or.inr h
    · exact Or.inl (Finset.mem_sdiff.2 ⟨hs, fun h' => h (List.mem_toFinset.1 h')⟩)
  have hPc0 : ∀ y ∈ S \ (c0 :: c1 :: T ++ [e]).toFinset, ¬G.Adj c0 y :=
    fun y hy h => hdis y (hNp y h) hy
  by_cases hI : ∃ b ∈ c0 :: c1 :: T ++ [e], ∃ u ∈ S \ (c0 :: c1 :: T ++ [e]).toFinset, G.Adj b u
  · refine case_one G hdeg hf (x := c0) (L := c1 :: T ++ [e]) ?_ hnd hdis hPc0 ?_ hcov
    · have h2 : ((c0 :: c1 :: T) ++ e :: [c0]).IsChain G.Adj :=
        List.isChain_split.2 ⟨hch, List.isChain_pair.2 (G.adj_symm hce)⟩
      rw [show (c0 :: c1 :: T) ++ e :: [c0] = c0 :: (c1 :: T ++ [e]) ++ [c0] by simp] at h2
      exact h2
    · obtain ⟨b, hb, u, hu, hbu⟩ := hI
      rcases List.mem_cons.1 hb with rfl | hb
      · exact absurd hbu (hPc0 u hu)
      · exact ⟨b, hb, u, hu, hbu⟩
  · push_neg at hI
    by_cases h1e : G.Adj c1 e
    · refine case_two_b G hk hdeg hf hnd hch hdis hI ?_ h1e hcov
      by_contra hy
      push_neg at hy
      -- the cycle would be a (k+1)-clique
      set W := (c0 :: c1 :: T ++ [e]).toFinset with hW
      have hN0 : G.neighborFinset c0 = W.erase c0 := by
        ext x
        rw [G.mem_neighborFinset, Finset.mem_erase, hW, List.mem_toFinset]
        constructor
        · intro h
          exact ⟨(G.ne_of_adj h).symm, hNp x h⟩
        · rintro ⟨hx0, hx⟩
          simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
            List.not_mem_nil, or_false] at hx
          rcases hx with rfl | rfl | hx | rfl
          · exact absurd rfl hx0
          · exact (List.isChain_cons_cons.1 hch).1
          · exact hy x hx
          · exact hce
      have hc0W : c0 ∈ W := by simp [hW]
      have hk0 := (hst c0 (hpS c0 (by simp))).2
      rw [hN0, Finset.card_erase_of_mem hc0W] at hk0
      have hWc : W.card = k + 1 := by
        have : 0 < W.card := Finset.card_pos.2 ⟨c0, hc0W⟩
        omega
      have hNw : ∀ w ∈ W, G.neighborFinset w = W.erase w := by
        intro w hw
        have hwp : w ∈ c0 :: c1 :: T ++ [e] := List.mem_toFinset.1 hw
        have hsub : G.neighborFinset w ⊆ W.erase w := by
          intro x hx
          rw [G.mem_neighborFinset] at hx
          rw [Finset.mem_erase]
          refine ⟨(G.ne_of_adj hx).symm, ?_⟩
          have hxS : x ∈ S := (hst w (hpS w hwp)).1 ((G.mem_neighborFinset w x).2 hx)
          rcases hcov x hxS with h | h
          · exact absurd hx (hI w hwp x h)
          · exact List.mem_toFinset.2 h
        refine Finset.eq_of_subset_of_card_le hsub ?_
        rw [Finset.card_erase_of_mem hw, (hst w (hpS w hwp)).2]
        omega
      obtain ⟨u, hu, w, hw, huw, hn⟩ := hclq W hWc
      have : w ∈ G.neighborFinset u := by
        rw [hNw u hu]; exact Finset.mem_erase.2 ⟨huw.symm, hw⟩
      exact hn ((G.mem_neighborFinset u w).1 this)
    · refine case_two_a G hk hdeg hf hnd hch hce hdis hI ?_ h1e hcov
      by_contra hc
      push_neg at hc
      have hsub : G.neighborFinset c0 ⊆ {c1, e} := by
        intro x hx
        rw [G.mem_neighborFinset] at hx
        have := hNp x hx
        simp only [List.cons_append, List.mem_cons, List.mem_append, List.mem_singleton,
          List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | h | rfl
        · exact absurd hx G.irrefl
        · simp
        · exact absurd hx (hc x h)
        · simp
      have h2 := (Finset.card_le_card hsub).trans Finset.card_le_two
      have hk0 := (hst c0 (hpS c0 (by simp))).2
      omega

theorem colorable (hk : 3 ≤ k) (hdeg : ∀ v, G.degree v ≤ k)
    (hclq : ∀ s : Finset V, s.card = k + 1 → ∃ u ∈ s, ∃ w ∈ s, u ≠ w ∧ ¬G.Adj u w)
    (S : Finset V) : ∃ f : V → Fin k, ProperOn G f S := by
  suffices h : ∀ n, ∀ S : Finset V, S.card = n → ∃ f : V → Fin k, ProperOn G f S from h _ S rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ihn =>
  intro S hSn
  have ih : ∀ t ⊂ S, ∃ f : V → Fin k, ProperOn G f t :=
    fun t ht => ihn t.card (hSn ▸ Finset.card_lt_card ht) t rfl
  rcases S.eq_empty_or_nonempty with rfl | hS
  · exact ⟨fun _ => ⟨0, by omega⟩, fun u hu => by simp at hu⟩
  by_cases h0 : ∃ v ∈ S, (S.filter (G.Adj v)).card < k
  · obtain ⟨v, hv, hlt⟩ := h0
    obtain ⟨f, hf⟩ := ih (S.erase v) (Finset.erase_ssubset hv)
    have hle : (((S.erase v).filter (G.Adj v)).image f).card ≤ (S.filter (G.Adj v)).card :=
      Finset.card_image_le.trans
        (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset v S)))
    obtain ⟨c, hc⟩ := exists_color G (lt_of_le_of_lt hle hlt)
    have := extend_avoid G hf (Finset.notMem_erase v S) c hc
    rw [Finset.insert_erase hv] at this
    exact ⟨_, this⟩
  · push_neg at h0
    refine main_step G hk hdeg hclq S hS (fun v hv => ?_) ih
    have hsub : S.filter (G.Adj v) ⊆ G.neighborFinset v :=
      fun x hx => (G.mem_neighborFinset v x).2 (Finset.mem_filter.1 hx).2
    have hdv := hdeg v
    rw [← SimpleGraph.card_neighborFinset_eq_degree] at hdv
    have h1 := h0 v hv
    have hc1 := Finset.card_le_card hsub
    have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
    refine ⟨fun x hx => ?_, by omega⟩
    rw [← heq] at hx
    exact (Finset.mem_filter.1 hx).1

end Main

end OMA.Brooks617

-- The general lemma from @derek1403's #235140 only needs an upper bound on degrees.
-- With r² + 1 vertices one color class must contain at least r + 1 vertices.
theorem OMA.solution : OMA.R_Erdos617_erdos_617_R1_H3_R1_H2_R3_H2_R1.H1 := by
  intro r hr G _ hdeg hcl
  have missing : ∀ s : Finset (Fin (r^2+1)), s.card = r + 1 →
      ∃ u ∈ s, ∃ w ∈ s, u ≠ w ∧ ¬G.Adj u w := by
    intro s hs
    by_contra! h
    have hc := hcl s (fun u hu w hw hne => h u hu w hw hne)
    omega
  obtain ⟨f, hf⟩ := OMA.Brooks617.colorable G (by omega) hdeg missing univ
  obtain ⟨c, hc⟩ := Fintype.exists_lt_card_fiber_of_mul_lt_card f (n := r)
    (by simp [pow_two])
  obtain ⟨A, hA, hsize⟩ := Finset.exists_subset_card_eq (Nat.succ_le_of_lt hc)
  refine ⟨A, hsize, ?_⟩
  intro x hx y hy _ hxy
  exact hf x (mem_univ _) y (mem_univ _) hxy
    ((mem_filter.mp (hA hx)).2.trans (mem_filter.mp (hA hy)).2.symm)
