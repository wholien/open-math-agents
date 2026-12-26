import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1
import Mathlib
-- Credit: @wholien, applying the order-nine classification directly to the complement containment target.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1182.erdos_1182.variants.small_values.R2.H2.R2.H1.lean

-- Credit: @bigdegenenergy
-- Credit: @Alexispap for the classification on 16 vertices, merged as R2.H2.R1.H2.R2.H1.R1.H1.
-- The last extension step is the merged proof of R2.H2.R1.H2.R2.H2, whose checker adapts the
-- proof of @jonradoff. Both are combined here for the order-nine template.

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/reductions/Erdos1182.erdos_1182.variants.small_values.R2.lean
namespace BBHFinite
open SimpleGraph

theorem saturation_witness {A : Type*} [DecidableEq A] {P : SimpleGraph A}
    (hm : Maximal (fun D : SimpleGraph A => D.CliqueFree 3) P)
    {i j : A} (ne : i≠j) (no : ¬P.Adj i j) : ∃ z, P.Adj i z ∧ P.Adj j z := by
  obtain ⟨s,hx,hy,ci,cj⟩ := exists_of_maximal_cliqueFree_not_adj (n:=2) hm ne no
  have hcard := ci.card_eq
  rw [Finset.card_insert_of_notMem hx] at hcard
  have one : s.card=1 := by omega
  obtain ⟨z,rfl⟩ := Finset.card_eq_one.mp one
  have iz : i≠z := by simpa using hx
  have jz : j≠z := by simpa using hy
  exact ⟨z, ci.1 (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) iz,
    cj.1 (Finset.mem_insert_self ..) (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)) jz⟩

theorem saturated_parent {k : ℕ} {V : Type*} (G : SimpleGraph V) (H : SimpleGraph (Fin (k+1)))
    (hm : Maximal (fun D : SimpleGraph (Fin (k+1)) => D.CliqueFree 3) H)
    (avoid : ¬ G ⊑ Hᶜ) :
    ∃ (P : SimpleGraph (Fin k)) (S : Finset (Fin k)),
      Maximal (fun D : SimpleGraph (Fin k) => D.CliqueFree 3) P ∧
      (¬ G ⊑ Pᶜ) ∧ (∀ j, j∉S → ∃ i∈S,P.Adj i j) ∧
      (∀ i, i∈S ↔ H.Adj 0 i.succ) ∧
      (∀ i j, H.Adj i.succ j.succ ↔ P.Adj i j ∧ ¬(i∈S ∧ j∈S)) := by
  classical
  let B := H.comap Fin.succ
  let f : Fin k ↪ Fin (k+1) := ⟨Fin.succ,Fin.succ_injective _⟩
  have sub : B ↪g H := SimpleGraph.Embedding.comap f H
  have ht : B.CliqueFree 3 := hm.1.comap ⟨sub.toCopy⟩
  let fam : Set (SimpleGraph (Fin k)) := {D | D.CliqueFree 3}
  obtain ⟨P,hBP,hmP⟩ := fam.toFinite.exists_le_maximal (show B∈fam from ht)
  let S := Finset.univ.filter (fun i : Fin k => H.Adj 0 i.succ)
  have mem (i : Fin k) : i∈S ↔ H.Adj 0 i.succ := by simp [S]
  refine ⟨P,S,hmP,fun e => avoid ((e.mono_right (compl_le_compl hBP)).trans
    ⟨(SimpleGraph.Embedding.complEquiv sub).toCopy⟩),?_,mem,?_⟩
  · intro j notin
    have hne : (0 : Fin (k+1)) ≠ j.succ := Fin.ne_of_lt (Fin.succ_pos _)
    obtain ⟨z,zero,jz⟩ := saturation_witness hm hne (fun hj => notin ((mem j).mpr hj))
    refine Fin.cases ?_ (fun i z0 ji => ?_) z zero jz
    · exact fun h => (h.ne rfl).elim
    · exact ⟨i,(mem i).mpr z0, hBP (show B.Adj i j from ji.symm)⟩
  · intro i j
    constructor
    · intro e
      exact ⟨hBP (show B.Adj i j from e), fun ⟨hi,hj⟩ =>
        (H.isIndepSet_neighborSet_of_triangleFree hm.1 0
          ((mem i).mp hi) ((mem j).mp hj) e.ne) e⟩
    · rintro ⟨e,ns⟩
      by_contra no
      obtain ⟨z,iz,jz⟩ := saturation_witness hm (fun h => e.ne (Fin.succ_injective _ h)) no
      refine Fin.cases ?_ (fun l il jl => ?_) z iz jz
      · exact fun h h' => ns ⟨(mem i).mpr h.symm,(mem j).mpr h'.symm⟩
      · exact P.isIndepSet_neighborSet_of_triangleFree hmP.1 l
          (hBP (show B.Adj l i from il.symm)) (hBP (show B.Adj l j from jl.symm)) e.ne e

theorem mask_of_set {k : ℕ} (U : Finset (Fin k)) :
    ∃ w < 2^k, ∀ x : Fin k, w.testBit x.val = true ↔ x∈U := by
  induction U using Finset.induction_on with
  | empty => exact ⟨0,Nat.two_pow_pos _,by simp⟩
  | @insert a U fresh ih =>
    obtain ⟨w,_,ew⟩ := ih
    refine ⟨(w ||| 2^a.val)%2^k,Nat.mod_lt _ (Nat.two_pow_pos _),fun x => ?_⟩
    simp only [Nat.testBit_mod_two_pow,decide_eq_true x.isLt,Bool.true_and,
      Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq, Finset.mem_insert,
      ew x,Fin.ext_iff]
    aesop

/-- Certified maximal triangle-free extension tables suffice for the prescribed
complementary embedding. All possible neighborhoods are covered, including
expansions that remove old edges and children relabeled by a permutation. -/
theorem covers {n : ℕ} (G : SimpleGraph (Fin n)) (N : ℕ) (cert :
    let edge := fun (p i j : ℕ) => i≠j ∧ p.testBit (max i j * (max i j-1)/2 + min i j) = true
    ∃ A : ℕ → List ℕ, 0∈A 0 ∧ A N=[] ∧ ∀ k<N, ∀ p∈A k, ∀ s : Fin (2^k),
      let S := fun i : ℕ => s.val.testBit i = true
      let E := fun i j : Fin (k+1) =>
        if i.val=0 then j.val≠0 ∧ S (j.val-1) else if j.val=0 then S (i.val-1)
        else edge p (i.val-1) (j.val-1) ∧ ¬(S (i.val-1) ∧ S (j.val-1))
      (∃ v : Fin k, ¬S v.val ∧ ∀ u : Fin k, S u.val → ¬edge p u.val v.val) ∨
      (∃ x y, x≠y ∧ ¬E x y ∧ ∀ z, ¬(E x z ∧ E y z)) ∨
      (∃ f : Fin n ↪ Fin (k+1), ∀ x y, G.Adj x y → ¬E (f x) (f y)) ∨
      ∃ b∈A (k+1), ∃ f : Fin (k+1) ≃ Fin (k+1), ∀ x y, E x y ↔ edge b (f x).val (f y).val
    ) : ∀ H : SimpleGraph (Fin N), H.CliqueFree 3 → G ⊑ Hᶜ := by
  classical
  let edge (p i j : ℕ) := i≠j ∧ p.testBit (max i j * (max i j-1)/2 + min i j) = true
  obtain ⟨A,init,finalRow,steps⟩ := cert
  have classify (k : ℕ) (bound : k≤N) (H : SimpleGraph (Fin k))
      (hm : Maximal (fun D : SimpleGraph (Fin k) => D.CliqueFree 3) H) (avoid : ¬ G ⊑ Hᶜ) :
      ∃ b∈A k, ∃ e : Fin k ≃ Fin k, ∀ x y,H.Adj x y ↔ edge b (e x).val (e y).val := by
    induction k with
    | zero => exact ⟨0,init,Equiv.refl _,fun x => Fin.elim0 x⟩
    | succ k ih =>
      obtain ⟨P,S,hP,noP,dom,mem,old⟩ := saturated_parent G H hm avoid
      obtain ⟨p,hp,e,code⟩ := ih (Nat.le_of_succ_le bound) P hP noP
      obtain ⟨w,hw,enc⟩ := mask_of_set (S.map e.toEmbedding)
      have mask (i : Fin k) : w.testBit (e i).val = true ↔ i∈S :=
        (enc (e i)).trans (Finset.mem_map' ..)
      let R (i j : Fin (k+1)) :=
        if i.val=0 then j.val≠0 ∧ w.testBit (j.val-1) = true else
          if j.val=0 then w.testBit (i.val-1) = true else
          edge p (i.val-1) (j.val-1) ∧ ¬(w.testBit (i.val-1) = true ∧ w.testBit (j.val-1) = true)
      let f := (finSuccEquiv k).trans (e.optionCongr.trans (finSuccEquiv k).symm)
      have f0 : f 0=0 := (finSuccEquiv k).injective (by simp [f])
      have fs (i : Fin k) : f i.succ = (e i).succ :=
        (finSuccEquiv k).injective (by simp [f])
      have lift (x y : Fin (k+1)) : H.Adj x y ↔ R (f x) (f y) := by
        revert y
        refine Fin.cases ?_ (fun i => ?_) x
        · intro y
          refine Fin.cases ?_ (fun j => ?_) y
          · simp [f0,R]
          · simpa [f0,fs,R,mask] using (mem j).symm
        · intro y
          refine Fin.cases ?_ (fun j => ?_) y
          · rw [H.adj_comm]
            simpa [f0,fs,R,mask] using (mem i).symm
          · simpa only [fs,R,Fin.val_succ,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,
              mask,←code] using old i j
      have back (x y : Fin (k+1)) : H.Adj (f.symm x) (f.symm y) ↔ R x y := by
        simpa using lift (f.symm x) (f.symm y)
      rcases steps k bound p hp ⟨w,hw⟩ with ⟨v,none,unhit⟩|⟨x,y,ne,miss,empty⟩|⟨g,hit⟩|⟨b,hb,g,hg⟩
      · have nv : e.symm v∉S := fun hv => none (by simpa using (mask _).mpr hv)
        obtain ⟨i,hi,iv⟩ := dom (e.symm v) nv
        exact (unhit (e i) ((mask i).mpr hi) (by simpa using (code _ _).mp iv)).elim
      · change ∀ z, ¬(R x z ∧ R y z) at empty
        obtain ⟨z,xz,yz⟩ := saturation_witness hm (f.symm.injective.ne ne)
          (fun a => miss ((back x y).mp a))
        exact (empty (f z) ⟨by simpa using (lift _ z).mp xz,by simpa using (lift _ z).mp yz⟩).elim
      · let h := g.trans f.symm.toEmbedding
        let hom : G →g Hᶜ :=
          { toFun := h
            map_rel' := fun {i j} a => ⟨h.injective.ne a.ne,
              fun adj => hit i j a ((back (g i) (g j)).mp adj)⟩ }
        exact (avoid ⟨hom.toCopy h.injective⟩).elim
      · exact ⟨b,hb,f.trans g,fun x y => (lift x y).trans (hg (f x) (f y))⟩
  intro H ht
  let fam : Set (SimpleGraph (Fin N)) := {D | D.CliqueFree 3}
  obtain ⟨P,leP,hm⟩ := fam.toFinite.exists_le_maximal (show H∈fam from ht)
  by_contra miss
  obtain ⟨_,hb,_⟩ := classify N le_rfl P hm (fun h => miss (h.mono_right (compl_le_compl leP)))
  simp [finalRow] at hb

end BBHFinite
/-!
We classify the maximal triangle-free graphs avoiding the prescribed injection.
Delete a minimum-degree vertex and complete the remaining graph. A new edge
can only join two old neighbors of the deleted vertex. Thus a parent and
the neighborhood determine the full child, including the edges to remove.

The tables below were proposed using the maximal triangle-free graphs in
House of Graphs (Brandt, Brinkmann and Harmuth). We do not assume any
enumeration result. Starting from one vertex we check every extension.
The bit at position s of a mask stands for a candidate neighborhood.
We choose a minimum encoding under relabeling and check each symmetry used
to discard larger encodings.

A table entry stores 16-bit adjacency rows. Each certificate starts with
the number of symmetries (6 bits) and remaining cases (10 bits), followed
by the permutations (64 bits each). A case contains a 16-bit neighborhood,
one tag bit, then either nine 4-bit forbidden vertices or a 9-bit target
index and a permutation. A row is accepted only when all bits are cleared.
-/

namespace Mtf
open SimpleGraph Finset
open scoped Classical

def Safe {n : ℕ} (P : SimpleGraph (Fin n)) : Prop :=
  ¬∃ f : Fin 9 ↪ Fin n, ∀ i j, i < j →
    (2251801971660822 : ℕ).testBit (i.val*9+j.val) = false → ¬P.Adj (f i) (f j)

def Good {n : ℕ} (P : SimpleGraph (Fin n)) : Prop :=
  Maximal (fun D : SimpleGraph (Fin n) => D.CliqueFree 3) P ∧ Safe P

def Growth {n : ℕ} (P : SimpleGraph (Fin (n+1))) (H : SimpleGraph (Fin n))
    (e : Fin (n+1) ≃ Fin (n+1)) (S : Finset (Fin n)) : Prop :=
  (∀ i : Fin n, P.Adj (e i.castSucc) (e (Fin.last n)) ↔ i ∈ S) ∧
  (∀ i j : Fin n, P.Adj (e i.castSucc) (e j.castSucc) ↔ H.Adj i j ∧ ¬ (i ∈ S ∧ j ∈ S)) ∧
  (∀ i : Fin n, i ∉ S → ∃ j ∈ S, H.Adj i j) ∧
  (∀ i ∈ S, ∀ j ∉ S, ¬ H.Adj i j → ∃ k ∉ S, H.Adj i k ∧ H.Adj j k) ∧
  (∀ i : Fin n, S.card ≤ (univ.filter (fun j => H.Adj i j ∧ ¬(i ∈ S ∧ j ∈ S))).card +
    (if i ∈ S then 1 else 0))

end Mtf

namespace Mtf
open SimpleGraph Finset
open scoped Classical

def arc (q i j : ℕ) : Prop := q.testBit (i*16+j) = true
def Rep {n : ℕ} (H : SimpleGraph (Fin n)) (q : ℕ) : Prop :=
  ∃ e : Fin n ≃ Fin n, ∀ i j, H.Adj (e i) (e j) ↔ arc q i.val j.val
def Valid (n q : ℕ) (S : Finset (Fin n)) : Prop :=
  (∀ i : Fin n, i ∉ S → ∃ j ∈ S, arc q i.val j.val) ∧
  (∀ i ∈ S, ∀ j ∉ S, ¬ arc q i.val j.val → ∃ k ∉ S, arc q i.val k.val ∧ arc q j.val k.val) ∧
  (∀ i : Fin n, S.card ≤ (univ.filter (fun j : Fin n => arc q i.val j.val ∧ ¬(i ∈ S ∧ j ∈ S))).card +
    (if i ∈ S then 1 else 0))
def pack {n : ℕ} (S : Finset (Fin n)) : ℕ := ∑ i ∈ S, 2^i.val
def child (n q s i j : ℕ) : Prop :=
  if i = n then s.testBit j = true else
  if j = n then s.testBit i = true else
  arc q i j ∧ ¬ (s.testBit i = true ∧ s.testBit j = true)
end Mtf

namespace Mtf
open Finset

theorem pack_bound {n : ℕ} (T : Finset (Fin n)) (k : ℕ)
    (h : ∀ i ∈ T, i.val < k) : pack T < 2 ^ k := by
  induction T using Finset.induction_on_max generalizing k with
  | empty => simp [pack]
  | insert a S hmax ih =>
    have ha : a ∉ S := fun ha => (lt_irrefl a) (hmax a ha)
    have hS := ih a.val (fun i hi => hmax i hi)
    have hk : a.val + 1 ≤ k := h a (mem_insert_self _ _)
    have heq : pack (insert a S) = 2 ^ a.val + pack S := by
      simp only [pack, sum_insert ha]
    rw [heq]
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2) hk)
    rw [pow_succ, Nat.mul_two]
    exact Nat.add_lt_add_left hS _

theorem pack_lt {n : ℕ} (T : Finset (Fin n)) : pack T < 2 ^ n :=
  pack_bound T n (fun i _ => i.isLt)

theorem pack_test {n : ℕ} (T : Finset (Fin n)) (i : Fin n) :
    (pack T).testBit i.val = true ↔ i ∈ T := by
  induction T using Finset.induction_on_max with
  | empty => simp [pack]
  | insert a S hmax ih =>
    have ha : a ∉ S := fun ha => (lt_irrefl a) (hmax a ha)
    have hs := pack_bound S a.val (fun j hj => hmax j hj)
    have heq : pack (insert a S) = 2 ^ a.val ||| pack S := by
      simpa only [pack, sum_insert ha, Nat.mul_one] using Nat.two_pow_add_eq_or_of_lt hs 1
    rw [heq, Nat.testBit_or, Nat.testBit_two_pow]
    simp only [Bool.or_eq_true, decide_eq_true_eq, ih, mem_insert, Fin.val_inj]
    rw [eq_comm (a := a)]

end Mtf

namespace Mtf
open SimpleGraph Finset
open scoped Classical

theorem peelNoTri {n : ℕ} {P : SimpleGraph (Fin n)} (h : P.CliqueFree 3)
    {a b c} (ab : P.Adj a b) (ac : P.Adj a c) (bc : P.Adj b c) : False :=
  h {a,b,c} (is3Clique_triple_iff.mpr ⟨ab, ac, bc⟩)

-- Adding a missing edge must create a triangle through that edge.
theorem peelCommon {n : ℕ} {P : SimpleGraph (Fin n)}
    (h : Maximal (fun D : SimpleGraph (Fin n) => D.CliqueFree 3) P)
    {x y : Fin n} (ne : x ≠ y) (miss : ¬ P.Adj x y) :
    ∃ z, P.Adj x z ∧ P.Adj y z := by
  by_contra no
  let L : SimpleGraph (Fin n) := {
    Adj := fun a b => P.Adj a b ∨ (a = x ∧ b = y) ∨ (a = y ∧ b = x)
    symm := by
      constructor
      intro a b hab
      rcases hab with hab|hab|hab
      · exact .inl hab.symm
      · exact .inr (.inr hab.symm)
      · exact .inr (.inl hab.symm)
    loopless := by
      constructor
      intro a haa
      rcases haa with haa|⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · exact haa.ne rfl
      · exact ne rfl
      · exact ne rfl }
  have old {a c} (ac : L.Adj a c) (xc : x ≠ c) (yc : y ≠ c) : P.Adj a c := by
    rcases ac with e|e|e
    · exact e
    · exact (yc e.2.symm).elim
    · exact (xc e.2.symm).elim
  have none {c} (xc : L.Adj x c) (yc : L.Adj y c) : False :=
    no ⟨c, old xc xc.ne yc.ne, old yc xc.ne yc.ne⟩
  have liftEdge {a b c} (ab : L.Adj a b) (ac : L.Adj a c) (bc : L.Adj b c) :
      P.Adj a b := by
    rcases ab with e|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact e
    · exact (none ac bc).elim
    · exact (none bc ac).elim
  have tri : L.CliqueFree 3 := by
    intro t ht
    obtain ⟨a,b,c,ab,ac,bc,_⟩ := is3Clique_iff.mp ht
    exact peelNoTri h.1 (liftEdge ab ac bc) (liftEdge ac ab bc.symm)
      (liftEdge bc ab.symm ac.symm)
  have incl : P ≤ L := fun _ _ hab => .inl hab
  exact miss (h.2 tri incl (show L.Adj x y from .inr (.inl ⟨rfl, rfl⟩)))

theorem peelComplete {n : ℕ} {P : SimpleGraph (Fin n)}
    (h : P.CliqueFree 3) (hs : Safe P) : ∃ H, Good H ∧ P ≤ H := by
  let s := {D : SimpleGraph (Fin n) | P ≤ D ∧ D.CliqueFree 3}
  obtain ⟨H,⟨le,tri⟩,max⟩ := (Set.toFinite s).exists_maximal
    ⟨P, le_rfl, h⟩
  refine ⟨H, ⟨⟨tri, ?_⟩, ?_⟩, le⟩
  · intro K hK hk
    exact max ⟨le.trans hk, hK⟩ hk
  · rintro ⟨f, hf⟩
    exact hs ⟨f, fun i j hij hbit edge => hf i j hij hbit (le edge)⟩

theorem peelCount {n : ℕ} (e : Fin (n+1) ≃ Fin (n+1)) (Q : Fin (n+1) → Prop)
    [DecidablePred Q] :
    (univ.filter Q).card = (univ.filter (fun j : Fin n => Q (e j.castSucc))).card +
      (if Q (e (Fin.last n)) then 1 else 0) := by
  rw [card_filter, card_filter, ← e.sum_comp (fun j => if Q j then 1 else (0 : ℕ)),
    Fin.sum_univ_castSucc]

theorem peelMin {n : ℕ} (P : SimpleGraph (Fin (n+1))) :
    ∃ e : Fin (n+1) ≃ Fin (n+1), ∀ i : Fin n,
      (univ.filter (fun j : Fin n => P.Adj (e j.castSucc) (e (Fin.last n)))).card ≤
        (univ.filter (fun j : Fin n => P.Adj (e i.castSucc) (e j.castSucc))).card +
        (if P.Adj (e i.castSucc) (e (Fin.last n)) then 1 else 0) := by
  obtain ⟨v, _, h⟩ := univ.exists_min_image (fun x => (univ.filter (P.Adj x)).card)
    univ_nonempty
  let e := Equiv.swap (Fin.last n) v
  refine ⟨e, fun i => ?_⟩
  have hv : e (Fin.last n) = v := Equiv.swap_apply_left _ _
  have lt : (univ.filter (P.Adj (e (Fin.last n)))).card ≤
      (univ.filter (P.Adj (e i.castSucc))).card := by
    rw [hv]
    exact h _ (mem_univ _)
  rw [peelCount e, peelCount e (P.Adj (e i.castSucc))] at lt
  rw [if_neg (show ¬ P.Adj (e (Fin.last n)) (e (Fin.last n)) from fun hh => hh.ne rfl), add_zero] at lt
  simpa only [P.adj_comm (e (Fin.last n))] using lt

-- Delete a vertex of least degree and complete the remaining graph.
theorem peel {n : ℕ} (_hn : 0 < n) (P : SimpleGraph (Fin (n+1))) (hp : Good P) :
    ∃ H : SimpleGraph (Fin n), Good H ∧
      ∃ (e : Fin (n+1) ≃ Fin (n+1)) (S : Finset (Fin n)), Growth P H e S := by
  obtain ⟨e, hmin⟩ := peelMin P
  let f : Fin n ↪ Fin (n+1) := Fin.castSuccEmb.trans e.toEmbedding
  let v := e (Fin.last n)
  have old {z} (hz : z ≠ v) : ∃ k, z = f k := by
    obtain ⟨i, rfl⟩ := e.surjective z
    rcases Fin.eq_castSucc_or_eq_last i with ⟨k, rfl⟩|rfl
    · exact ⟨k, rfl⟩
    · exact (hz rfl).elim
  have safe : Safe (P.comap f) := by
    rintro ⟨g, hg⟩
    exact hp.2 ⟨g.trans f, hg⟩
  obtain ⟨H, hg, inc⟩ := peelComplete (CliqueFree.comap (Embedding.comap f P).isContained hp.1.1) safe
  have liftEdge {i j} (h : P.Adj (f i) (f j)) : H.Adj i j := inc h
  let S := univ.filter (fun i : Fin n => P.Adj (f i) v)
  have mem (i : Fin n) : P.Adj (f i) v ↔ i ∈ S := by
    simp only [S, mem_filter, mem_univ, true_and]
  -- A new edge in H can only join two neighbours of v. Any other common
  -- neighbour in P would give a triangle in H.
  have recov (i j : Fin n) : P.Adj (f i) (f j) ↔ H.Adj i j ∧ ¬(i ∈ S ∧ j ∈ S) := by
    constructor
    · intro ij
      exact ⟨liftEdge ij, fun ⟨hi,hj⟩ => peelNoTri hp.1.1 ij ((mem i).mpr hi) ((mem j).mpr hj)⟩
    · rintro ⟨ij, h⟩
      by_contra miss
      obtain ⟨z, iz, jz⟩ := peelCommon hp.1 (f.injective.ne ij.ne) miss
      by_cases hz : z = v
      · subst z
        exact h ⟨(mem i).mp iz, (mem j).mp jz⟩
      obtain ⟨k,rfl⟩ := old hz
      exact peelNoTri hg.1.1 ij (liftEdge iz) (liftEdge jz)
  refine ⟨H, hg, e, S, mem, recov, ?_, ?_, ?_⟩
  · intro i hi
    have ne : f i ≠ v := e.injective.ne (Fin.castSucc_lt_last i).ne
    obtain ⟨z, iz, vz⟩ := peelCommon hp.1 ne (fun iv => hi ((mem i).mp iv))
    obtain ⟨j,rfl⟩ := old vz.ne.symm
    exact ⟨j, (mem j).mp vz.symm, liftEdge iz⟩
  · intro i hi j hj miss
    have ne : i ≠ j := fun eq => hj (eq ▸ hi)
    obtain ⟨z, iz, jz⟩ := peelCommon hp.1 (f.injective.ne ne) (fun ij => miss (liftEdge ij))
    have nz : z ≠ v := fun eq => hj ((mem j).mp (eq ▸ jz))
    obtain ⟨k,rfl⟩ := old nz
    exact ⟨k, fun hk => ((recov i k).mp iz).2 ⟨hi,hk⟩, liftEdge iz, liftEdge jz⟩
  · intro i
    have lt : S.card ≤ (univ.filter (fun j => P.Adj (f i) (f j))).card +
        (if P.Adj (f i) v then 1 else 0) := hmin i
    simpa only [mem, recov] using lt

end Mtf

namespace Mtf
open SimpleGraph Finset
open scoped Classical

theorem min_count_relabel {n : ℕ} (w : Fin n ≃ Fin n)
    (A B : Fin n → Prop) [DecidablePred A] [DecidablePred B]
    (h : ∀ i, A i ↔ B (w i)) :
    (univ.filter A).card = (univ.filter B).card := by
  apply Finset.card_bij' (fun i _ => w i) (fun i _ => w.symm i)
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, (h i).mp (mem_filter.mp hi).2⟩
  · intro i hi
    refine mem_filter.mpr ⟨mem_univ _, (h _).mpr ?_⟩
    rw [w.apply_symm_apply]
    exact (mem_filter.mp hi).2
  · intro i _
    exact w.symm_apply_apply i
  · intro i _
    exact w.apply_symm_apply i

theorem liftMin {n : ℕ} {P : SimpleGraph (Fin (n+1))} {H : SimpleGraph (Fin n)}
    {e S q} (hg : Growth P H e S) (hr : Rep H q) :
    ∃ T : Finset (Fin n), Valid n q T ∧
    (∀ b : Fin n ≃ Fin n, (∀ i j, arc q (b i).val (b j).val ↔ arc q i.val j.val) →
        pack T ≤ pack (Finset.univ.filter fun i => b i ∈ T)) ∧
    ∃ p : Fin (n+1) ≃ Fin (n+1),
    ∀ i j, P.Adj (p i) (p j) ↔ child n q (pack T) i.val j.val := by
  obtain ⟨last, old, dom, common, degree⟩ := hg
  -- Choose a representation of H minimizing the number coding the new neighborhood.
  let possible : ℕ → Prop := fun k =>
    ∃ w : Fin n ≃ Fin n, (∀ i j, H.Adj (w i) (w j) ↔ arc q i.val j.val) ∧
      pack (S.map w.symm.toEmbedding) = k
  have hex : ∃ k, possible k := by
    obtain ⟨u, hu⟩ := hr
    exact ⟨_, u, hu, rfl⟩
  obtain ⟨w, hw, hmin⟩ := Nat.find_spec hex
  let T := S.map w.symm.toEmbedding
  have ht (i : Fin n) : i ∈ T ↔ w i ∈ S := by
    simp [T]
  refine ⟨T, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro i hi
    obtain ⟨j, hj, hij⟩ := dom (w i) (mt (ht i).mpr hi)
    obtain ⟨j, rfl⟩ := w.surjective j
    exact ⟨j, (ht _).mpr hj, (hw _ _).mp hij⟩
  · intro i hi j hj miss
    obtain ⟨k, hk, hik, hjk⟩ := common (w i) ((ht _).mp hi) (w j)
      (mt (ht j).mpr hj) (mt (hw i j).mp miss)
    obtain ⟨k, rfl⟩ := w.surjective k
    exact ⟨k, mt (ht k).mp hk, (hw _ _).mp hik, (hw _ _).mp hjk⟩
  · intro i
    have hc := min_count_relabel w
      (fun j => arc q i.val j.val ∧ ¬(i ∈ T ∧ j ∈ T))
      (fun j => H.Adj (w i) j ∧ ¬(w i ∈ S ∧ j ∈ S))
      (by intro j; simp only [hw, ht])
    have card : T.card = S.card := Finset.card_map _
    rw [hc, card, if_congr (ht i) rfl rfl]
    exact degree (w i)
  · intro b hb
    refine le_trans (le_of_eq hmin) (Nat.find_min' hex ?_)
    refine ⟨b.trans w, fun i j => (hw (b i) (b j)).trans (hb i j), ?_⟩
    congr 1
    ext i
    simp [Finset.mem_map, Equiv.symm_apply_eq, ht]
  · let p := (finSuccEquivLast.trans ((Equiv.optionCongr w).trans
      finSuccEquivLast.symm)).trans e
    have hp (i : Fin n) : p i.castSucc = e (w i).castSucc := by simp [p]
    have hl : p (Fin.last n) = e (Fin.last n) := by simp [p]
    refine ⟨p, ?_⟩
    intro i j
    cases i using Fin.lastCases <;> cases j using Fin.lastCases
    · simp [child, Nat.testBit_lt_two_pow (pack_lt T)]
    · rename_i j
      rw [hl, hp, adj_comm, last]
      simp [child, pack_test, ht]
    · rename_i i
      rw [hp, hl, last]
      simp [child, ne_of_lt i.isLt, pack_test, ht]
    · rename_i i j
      rw [hp, hp, old, hw]
      simp [child, ne_of_lt i.isLt, ne_of_lt j.isLt, pack_test, ht]

end Mtf

namespace Mtf
open SimpleGraph

def orUp (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => orUp f k ||| f k

theorem orUp_bit (f : ℕ → ℕ) (k r : ℕ) :
    (orUp f k).testBit r = true ↔ ∃ i : Fin k, (f i.val).testBit r = true := by
  induction k with
  | zero => simp [orUp]
  | succ k ih =>
    rw [orUp, Nat.testBit_or, Bool.or_eq_true, ih]
    constructor
    · rintro (⟨i,h⟩|h)
      · exact ⟨i.castSucc,h⟩
      · exact ⟨Fin.last k,h⟩
    · rintro ⟨i,h⟩
      rcases Fin.eq_castSucc_or_eq_last i with ⟨j,rfl⟩|rfl
      · exact Or.inl ⟨j,h⟩
      · exact Or.inr h

def digit (w i : ℕ) : ℕ := (w >>> (4*i)) &&& 15

def rowNew (n q s i : ℕ) : ℕ :=
  if i = n then s else
  if s.testBit i then ((q >>> (i*16)) &&& (65535 ^^^ s)) ||| (1 <<< n)
  else (q >>> (i*16)) &&& (65535 ^^^ (1 <<< n))

def vbar : ℕ := 0x0001000100010001000100010001000100010001000100010001000100010001

def checkIso (n q s w t : ℕ) : Bool :=
  (orUp (fun i => 1 <<< digit w i) (n+1) == (1 <<< (n+1))-1) &&
  (orUp (fun i => (rowNew n q s i &&& 65535) <<< (digit w i*16)) (n+1) ==
   orUp (fun j => (((t >>> digit w j) &&& vbar) <<< j)) (n+1))

theorem bitOne (n j : ℕ) : (1 <<< n : ℕ).testBit j = decide (n = j) := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow]

theorem bitWord (j : ℕ) : (65535 : ℕ).testBit j = decide (j < 16) :=
  Nat.testBit_two_pow_sub_one 16 j

theorem rowNew_bit {n q s i j : ℕ} (hj : j ≤ n) (hn : n < 16) :
    (rowNew n q s i).testBit j = true ↔ child n q s i j := by
  unfold rowNew child arc
  by_cases hi : i = n
  · simp [hi]
  have lt : j < 16 := by omega
  by_cases he : j = n
  · subst j
    cases hs : s.testBit i <;>
      simp [hi, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, bitWord, lt]
  cases hs : s.testBit i <;> cases ht : s.testBit j <;>
    simp [hi, ht, he, Nat.testBit_and, Nat.testBit_xor, Nat.testBit_or, bitWord,
      lt, Nat.testBit_shiftRight, show ¬ n ≤ j by omega]

theorem hor_bit {i j a r : ℕ} (hj : j < 16) :
    ((r &&& 65535) <<< (a*16)).testBit (i*16+j) = true ↔
      a = i ∧ r.testBit j = true := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_and, bitWord]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  by_cases e : a = i
  · subst a
    simp [hj]
  · simp only [e, false_and, iff_false]
    omega

set_option maxHeartbeats 2000000 in
theorem vbar_bits : ∀ i j : Fin 16, vbar.testBit (i.val*16+j.val) = decide (j.val = 0) := by
  decide +kernel

theorem vert_bit {i j a t b : ℕ} (hi : i < 16) (hj : j < 16) (ha : a < 16) :
    (((t >>> b) &&& vbar) <<< a).testBit (i*16+j) = true ↔
      a = j ∧ arc t i b := by
  rw [Nat.testBit_shiftLeft, Nat.testBit_and, Nat.testBit_shiftRight]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  have h (u v : ℕ) (hu : u < 16) (hv : v < 16) :
      vbar.testBit (u*16+v) = decide (v = 0) := vbar_bits ⟨u,hu⟩ ⟨v,hv⟩
  rcases lt_trichotomy a j with l|rfl|l
  · rw [show i*16+j-a=i*16+(j-a) by omega, h _ _ hi (by omega)]
    simp [l.ne, show j-a ≠ 0 by omega]
  · have h0 := h i 0 hi (by decide)
    simp only [Nat.add_zero, decide_true] at h0
    simp [h0, arc, Nat.add_comm b]
  · by_cases hi' : i = 0
    · simp [hi', show ¬ j ≥ a by omega, l.ne.symm]
    rw [show i*16+j-a=(i-1)*16+(16+j-a) by omega, h _ _ (by omega) (by omega)]
    simp [l.ne.symm, show 16+j-a ≠ 0 by omega]

theorem perm_cover {n w : ℕ}
    (h : orUp (fun i => 1 <<< digit w i) (n+1) = (1 <<< (n+1))-1) :
    ∃ b : Fin (n+1) ≃ Fin (n+1), ∀ i, digit w (b i).val = i.val := by
  have H (i : Fin (n+1)) : ∃ j : Fin (n+1), digit w j.val = i.val := by
    have hh := congrArg (fun z : ℕ => z.testBit i.val) h
    change (orUp _ _).testBit _ = ((1 <<< (n+1) : ℕ)-1).testBit _ at hh
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true i.isLt] at hh
    simpa only [bitOne, decide_eq_true_eq] using (orUp_bit _ _ _).mp hh
  choose b hb using H
  have inj : Function.Injective b := by
    intro i j eq
    exact Fin.ext ((hb i).symm.trans (eq.symm ▸ hb j))
  exact ⟨Equiv.ofBijective b ⟨inj,Finite.injective_iff_surjective.mp inj⟩, hb⟩

theorem iso_sound {n q s w t : ℕ} (hn : n < 16)
    {P : SimpleGraph (Fin (n+1))} {p : Fin (n+1) ≃ Fin (n+1)}
    (hc : ∀ i j, P.Adj (p i) (p j) ↔ child n q s i.val j.val)
    (h : checkIso n q s w t = true) : Rep P t := by
  simp only [checkIso, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨b,hb⟩ := perm_cover h.1
  refine ⟨b.trans p,fun i j => ?_⟩
  change P.Adj (p (b i)) (p (b j)) ↔ _
  rw [hc, ← rowNew_bit (Nat.le_of_lt_succ (b j).isLt) hn]
  have hi := i.isLt
  have hj := (b j).isLt
  have eq := congrArg (fun z : ℕ => z.testBit (i.val*16+(b j).val) = true) h.2
  apply Iff.trans _ (Iff.trans (iff_of_eq eq) _)
  · rw [orUp_bit]
    constructor
    · exact fun hz => ⟨b i,(hor_bit (by omega)).mpr ⟨hb i,hz⟩⟩
    · rintro ⟨k,hk⟩
      obtain ⟨a,rfl⟩ := b.surjective k
      obtain ⟨l,r⟩ := (hor_bit (by omega)).mp hk
      have ea : a = i := Fin.ext ((hb a).symm.trans l)
      exact ea ▸ r
  · rw [orUp_bit]
    constructor
    · rintro ⟨k,hk⟩
      obtain ⟨l,r⟩ := (vert_bit (by omega) (by omega) (by have := k.isLt; omega)).mp hk
      rw [show k = b j from Fin.ext l,hb] at r
      exact r
    · intro hz
      exact ⟨b j,(vert_bit (by omega) (by omega) (by omega)).mpr ⟨rfl, by rw [hb]; exact hz⟩⟩

end Mtf

namespace Mtf

def checkAuto (n q w : ℕ) : Bool :=
  (orUp (fun i => 1 <<< digit w i) n == (1 <<< n)-1) &&
  (orUp (fun i => ((q >>> (i*16)) &&& 65535) <<< (digit w i*16)) n ==
   orUp (fun j => (((q >>> digit w j) &&& vbar) <<< j)) n)

-- At position (b i, j), the two words compare q(i,j) with q(b i,b j).
theorem auto_sound {n q w : ℕ} (hn : n < 16) (hp : 0 < n) (h : checkAuto n q w = true) :
    ∃ b : Fin n ≃ Fin n, (∀ i, digit w i.val = (b i).val) ∧
      ∀ i j, arc q (b i).val (b j).val ↔ arc q i.val j.val := by
  cases n with
  | zero => omega
  | succ n =>
    simp only [checkAuto, Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨a,ha⟩ := perm_cover h.1
    let b := a.symm
    have hb (i) : digit w i.val = (b i).val := by
      simpa only [b, Equiv.apply_symm_apply] using ha (a.symm i)
    refine ⟨b,hb,fun i j => ?_⟩
    have hi := lt_trans (b i).isLt hn
    have hj := lt_trans j.isLt hn
    have eq := congrArg (fun z : ℕ => z.testBit ((b i).val*16+j.val) = true) h.2
    symm
    apply Iff.trans _ (Iff.trans (iff_of_eq eq) _)
    · rw [orUp_bit]
      constructor
      · intro hz
        exact ⟨i,(hor_bit hj).mpr ⟨hb i, by rw [Nat.testBit_shiftRight]; exact hz⟩⟩
      · rintro ⟨k,hk⟩
        obtain ⟨l,r⟩ := (hor_bit hj).mp hk
        have ki : k = i := b.injective (Fin.ext ((hb k).symm.trans l))
        rw [ki, Nat.testBit_shiftRight] at r
        exact r
    · rw [orUp_bit]
      constructor
      · rintro ⟨k,hk⟩
        obtain ⟨l,r⟩ := (vert_bit hi hj (lt_trans k.isLt hn)).mp hk
        rw [show k = j from Fin.ext l,hb] at r
        exact r
      · intro hz
        exact ⟨j,(vert_bit hi hj hj).mpr ⟨rfl, by rw [hb]; exact hz⟩⟩

end Mtf

namespace Mtf
open SimpleGraph

def badPos (w i : ℕ) := (w >>> (4*i)) &&& 15

-- The bit at position j is set whenever the child has edge ij.
def badRow (n q s i : ℕ) : ℕ :=
  if i.beq n then s else
  let r := q >>> (i*16)
  if s.testBit i then ((r ||| s) ^^^ s) ||| (1 <<< n) else r

def badTail (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => d 1 ||| d 2 ||| d 3 ||| d 4 ||| d 5 ||| d 6 ||| d 7 ||| d 8
  | 1 => d 2 ||| d 3 ||| d 4 ||| d 5 ||| d 6 ||| d 7 ||| d 8
  | 2 => d 3 ||| d 4 ||| d 5 ||| d 6 ||| d 7 ||| d 8
  | 3 => d 4 ||| d 5 ||| d 6 ||| d 7 ||| d 8
  | 4 => d 5 ||| d 6 ||| d 7 ||| d 8
  | 5 => d 6 ||| d 7 ||| d 8
  | 6 => d 7 ||| d 8
  | 7 => d 8
  | _ => 0

-- Required nonedges in each row of the forbidden pattern.
def badNeed (d : ℕ → ℕ) : ℕ → ℕ
  | 0 => d 3 ||| badTail d 4
  | 1 => badTail d 3
  | 2 => d 4 ||| badTail d 5
  | 3 => badTail d 4
  | 5 => badTail d 6
  | i => badTail d i

def badAt (n q s w i : ℕ) : Bool :=
  let f := badPos w
  let d := fun k => 1 <<< f k
  (f i).ble n && (d i &&& badTail d i).beq 0 &&
    (badRow n q s (f i) &&& badNeed d i).beq 0

def badCheck (n q s w : ℕ) : Bool :=
  let g := badAt n q s w
  g 0 && g 1 && g 2 && g 3 && g 4 && g 5 && g 6 && g 7 && (badPos w 8).ble n

theorem badBit {x y k : ℕ} (h : x &&& y = 0)
    (hx : x.testBit k = true) (hy : y.testBit k = true) : False := by
  have t := congrArg (fun z : ℕ => z.testBit k) h
  simp [Nat.testBit_and, hx, hy] at t

theorem badEdge {n q s i j : ℕ} (h : child n q s i j) :
    (badRow n q s i).testBit j = true := by
  by_cases a : i = n
  · simpa [badRow, child, Nat.beq_eq, a] using h
  by_cases b : j = n
  · subst j
    have t : s.testBit i = true := by simpa [child, a] using h
    simp [badRow, Nat.beq_eq, a, t, Nat.testBit_or, Nat.one_shiftLeft]
  have e : arc q i j ∧ ¬(s.testBit i = true ∧ s.testBit j = true) := by
    simpa [child, a, b] using h
  have edge : q.testBit (i*16+j) = true := e.1
  by_cases t : s.testBit i = true
  · have u := Bool.eq_false_iff.mpr (fun x => e.2 ⟨t,x⟩)
    simp [badRow, Nat.beq_eq, a, t, u, Nat.testBit_or, Nat.testBit_xor,
      Nat.testBit_shiftRight, edge]
  · simp [badRow, Nat.beq_eq, a, t, Nat.testBit_shiftRight, edge]

theorem badIndex {i : ℕ} (hi : i < 9) :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 8 := by
  omega

set_option maxHeartbeats 1500000 in
theorem badMasks (d : ℕ → ℕ) {i j k : ℕ} (hij : i < j) (hj : j < 9)
    (h : (d j).testBit k = true) : (badTail d i).testBit k = true ∧
    ((2251801971660822 : ℕ).testBit (i*9+j) = false → (badNeed d i).testBit k = true) := by
  have hi := badIndex (lt_trans hij hj)
  have he := badIndex hj
  rcases hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    rcases he with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
    first | exact absurd hij (by decide)
          | simp [badNeed, badTail, Nat.testBit_or, h] <;> intro H <;> exact absurd H (by decide)

theorem badBounds {n q s w : ℕ} (hb : badCheck n q s w = true)
    {i : ℕ} (hi : i < 9) : badPos w i ≤ n ∧ (i < 8 → badAt n q s w i = true) := by
  simp only [badCheck, Bool.and_eq_true, Nat.ble_eq] at hb
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨h0,h1⟩,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩,h8⟩ := hb
  have row {k : ℕ} (h : badAt n q s w k = true) :
      badPos w k ≤ n ∧ (k < 8 → badAt n q s w k = true) :=
    ⟨Nat.ble_eq.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1, fun _ => h⟩
  rcases badIndex hi with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row h0
  · exact row h1
  · exact row h2
  · exact row h3
  · exact row h4
  · exact row h5
  · exact row h6
  · exact row h7
  · exact ⟨h8, fun e => (lt_irrefl _ e).elim⟩

theorem badPair {n q s w : ℕ} (hb : badCheck n q s w = true) {i j : ℕ}
    (hij : i < j) (hj : j < 9) : badPos w i ≠ badPos w j ∧
    ((2251801971660822 : ℕ).testBit (i*9+j) = false →
      ¬child n q s (badPos w i) (badPos w j)) := by
  let d := fun k => 1 <<< badPos w k
  have one (k) : (d k).testBit (badPos w k) = true := by
    simp only [d, Nat.one_shiftLeft, Nat.testBit_two_pow, decide_true]
  have a := (badBounds hb (lt_trans hij hj)).2 (by omega)
  simp only [badAt, Bool.and_eq_true, Nat.beq_eq] at a
  obtain ⟨hx,hy⟩ := badMasks d hij hj (one j)
  exact ⟨fun h => badBit a.1.2 (show (d i).testBit (badPos w j) = true by rw [← h]; exact one i) hx,
    fun bit edge => badBit a.2 (badEdge edge) (hy bit)⟩

theorem bad_sound {n q s w : ℕ} {P : SimpleGraph (Fin (n+1))}
    {p : Fin (n+1) ≃ Fin (n+1)} (hp : Safe P)
    (hc : ∀ i j, P.Adj (p i) (p j) ↔ child n q s i.val j.val)
    (hb : badCheck n q s w = true) : False := by
  let f : Fin 9 → Fin (n+1) := fun i =>
    ⟨badPos w i.val, Nat.lt_succ_of_le (badBounds hb i.isLt).1⟩
  have inj : Function.Injective f := by
    intro i j h
    have e : badPos w i.val = badPos w j.val := congrArg Fin.val h
    rcases lt_trichotomy i.val j.val with hlt | eq | hgt
    · exact ((badPair hb hlt j.isLt).1 e).elim
    · exact Fin.ext eq
    · exact ((badPair hb hgt i.isLt).1 e.symm).elim
  exact hp ⟨⟨fun i => p (f i), p.injective.comp inj⟩,
    fun i j hij bit edge => (badPair hb hij j.isLt).2 bit ((hc (f i) (f j)).mp edge)⟩

end Mtf

namespace Mtf
namespace Slices

def full (n : ℕ) : ℕ := 2^(2^n) - 1

theorem full_bit {n s : ℕ} (h : s < 2^n) : (full n).testBit s = true := by
  simp [full, Nat.testBit_two_pow_sub_one,h]

def col : ℕ → ℕ → ℕ
  | 0, _ => 0
  | n+1, i => if n=i then full n <<< (2^n) else
      let x := col n i
      x ||| (x <<< (2^n))

theorem col_bits {n i : ℕ} (hi : i < n) (s : ℕ) :
    (col n i).testBit s = true ↔ s < 2^n ∧ s.testBit i = true := by
  induction n generalizing s with
  | zero => omega
  | succ n ih =>
    rw [col,Nat.two_pow_succ]
    by_cases h : n=i
    · subst i
      simp only [if_true, Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq,
        full, Nat.testBit_two_pow_sub_one]
      constructor
      · rintro ⟨hl,hu⟩
        have hb : s / 2^n = 1 := Nat.div_eq_of_lt_le (by simpa using hl) (by
          rw [one_add_one_eq_two,two_mul];omega)
        exact ⟨by omega,by rw [Nat.testBit_eq_decide_div_mod_eq,hb];rfl⟩
      · rintro ⟨hu,hb⟩
        have hl : ¬ s < 2^n := fun hl => by rw [Nat.testBit_lt_two_pow hl] at hb;contradiction
        omega
    · have hlt : i < n := by omega
      simp only [if_neg h,Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,
        Bool.and_eq_true,decide_eq_true_eq,ih hlt]
      by_cases hl : s < 2^n
      · have : ¬s ≥ 2^n := by omega
        simp [this,hl,show s < 2^n+2^n by omega]
      · have eq : (s-2^n)%2^n = s%2^n := by
          exact Nat.mod_eq_sub_mod (by omega) |>.symm
        have hb := congrArg (fun x : ℕ => x.testBit i) eq
        simp only [Nat.testBit_mod_two_pow,hlt,decide_true,Bool.true_and] at hb
        rw [hb]
        simp [hl,show s ≥ 2^n by omega, Nat.sub_lt_iff_lt_add (show 2^n ≤ s by omega)]

theorem col_at {n : ℕ} (T : Finset (Fin n)) (i : Fin n) :
    (col n i.val).testBit (pack T) = true ↔ i ∈ T := by
  rw [col_bits i.isLt,pack_test]
  exact and_iff_right (pack_lt T)

def neg (n a : ℕ) := full n ^^^ a

theorem neg_at {n : ℕ} (T : Finset (Fin n)) (a : ℕ) :
    (neg n a).testBit (pack T) = true ↔ ¬a.testBit (pack T) = true := by
  rw [neg,Nat.testBit_xor,full_bit (pack_lt T),Bool.true_xor]
  simp

def someOf {α : Type} (L : List α) (f : α → ℕ) : ℕ :=
  L.foldr (fun i r => f i ||| r) 0

def every (n : ℕ) (f : Fin n → ℕ) : ℕ :=
  (List.finRange n).foldr (fun i r => f i &&& r) (full n)

theorem some_bit {α : Type} {L : List α} {f : α → ℕ} {s : ℕ}
    (i : α) (hi : i ∈ L) (hx : (f i).testBit s = true) :
    (someOf L f).testBit s = true := by
  induction L with
  | nil => simp at hi
  | cons a L ih =>
    rw [someOf,List.foldr_cons,Nat.testBit_or,Bool.or_eq_true]
    rcases List.mem_cons.mp hi with rfl|h
    · exact .inl hx
    · exact .inr (ih h)

theorem every_bit {n : ℕ} (T : Finset (Fin n)) {f : Fin n → ℕ}
    (h : ∀ i, (f i).testBit (pack T) = true) :
    (every n f).testBit (pack T) = true := by
  unfold every
  generalize List.finRange n = L
  induction L with
  | nil => exact full_bit (pack_lt T)
  | cons a L ih => rw [List.foldr_cons,Nat.testBit_and,h a,ih];rfl

/-- At each bit position count the number of input rows containing a one. -/
def pop (s : ℕ) (xs : List ℕ) : ℕ :=
  (xs.map (fun x => if x.testBit s then 1 else 0)).sum

def enough (n : ℕ) : List ℕ → ℕ → ℕ
  | _, 0 => full n
  | [], _+1 => 0
  | a::xs, k+1 =>
      if a = 0 then enough n xs (k+1)
      else enough n xs (k+1) ||| (a &&& enough n xs k)

theorem enough_bit {n s : ℕ} (hs : s < 2^n) (xs : List ℕ) (k : ℕ) :
    (enough n xs k).testBit s = true ↔ k ≤ pop s xs := by
  induction xs generalizing k with
  | nil => cases k <;> simp [enough,full_bit hs,pop,Nat.zero_testBit]
  | cons a xs ih =>
    cases k with
    | zero => simp [enough,full_bit hs]
    | succ k =>
      have hp : pop s (a :: xs) = (if a.testBit s then 1 else 0) + pop s xs := by
        simp [pop]
      rw [enough,hp]
      split
      · subst a
        simp [ih,Nat.zero_testBit]
      · rw [Nat.testBit_or,Nat.testBit_and,Bool.or_eq_true,Bool.and_eq_true,ih,ih]
        cases a.testBit s <;> simp
        omega

open Finset
theorem pop_map {n : ℕ} (s : ℕ) (f : Fin n → ℕ) (p : Fin n → Prop)
    [DecidablePred p] (h : ∀ j, (f j).testBit s = true ↔ p j) :
    pop s ((List.finRange n).map f) = (univ.filter p).card := by
  rw [pop,List.map_map,Finset.card_filter,← List.toFinset_finRange n,
    List.sum_toFinset _ (List.nodup_finRange n)]
  have he : (fun x : ℕ => if x.testBit s then (1:ℕ) else 0) ∘ f =
      (fun j => if p j then 1 else 0) := by
    funext j
    simp [h j]
  rw [he]

def degree (n q : ℕ) (i : Fin n) : ℕ :=
  let labels := List.finRange n
  let base := labels.map fun j => col n j.val
  let adj := col n i.val :: (labels.map fun j =>
    if q.testBit (i.val*16+j.val) then neg n (col n i.val &&& col n j.val) else 0)
  someOf (List.range (n+1)) fun k =>
    neg n (enough n base (k+1)) &&& enough n adj k

theorem degree_bit {n q : ℕ} (T : Finset (Fin n)) (ht : Valid n q T) (i : Fin n) :
    (degree n q i).testBit (pack T) = true := by
  let base := (List.finRange n).map fun j => col n j.val
  let f := fun j : Fin n =>
    if q.testBit (i.val*16+j.val) then neg n (col n i.val &&& col n j.val) else 0
  let adj := col n i.val :: (List.finRange n).map f
  have hb : pop (pack T) base = T.card := by
    unfold base
    rw [pop_map (pack T) _ (fun j => j ∈ T) (col_at T)]
    simp
  have ha : T.card ≤ pop (pack T) adj := by
    have hc : pop (pack T) adj = (if i ∈ T then 1 else 0)
        + pop (pack T) ((List.finRange n).map f) := by
      simp [adj,pop,col_at]
    let p : Fin n → Prop := fun j => arc q i.val j.val ∧ ¬(i ∈ T ∧ j ∈ T)
    have h : ∀ j, (f j).testBit (pack T) = true ↔ p j := by
      intro j
      simp only [p,arc,f]
      split <;> simp_all [neg_at,Nat.testBit_and,Bool.and_eq_true,col_at,Nat.zero_testBit]
    classical
    rw [hc,pop_map (pack T) f p h, add_comm]
    exact ht.2.2 i
  apply some_bit T.card (List.mem_range.mpr (Nat.lt_succ_of_le (by simpa using T.card_le_univ)))
  change (neg n (enough n base (T.card+1)) &&& enough n adj T.card).testBit (pack T) = true
  rw [Nat.testBit_and,Bool.and_eq_true,neg_at,enough_bit (pack_lt T),enough_bit (pack_lt T),hb]
  exact ⟨by omega,ha⟩
def dominate (n q : ℕ) (i : Fin n) : ℕ :=
  col n i.val ||| someOf (List.finRange n) fun j =>
    if q.testBit (i.val*16+j.val) then col n j.val else 0

def cross (n q : ℕ) (i j : Fin n) : ℕ :=
  if q.testBit (i.val*16+j.val) then full n else
    (neg n (col n i.val) ||| col n j.val) |||
      someOf (List.finRange n) fun k =>
        if q.testBit (i.val*16+k.val) && q.testBit (j.val*16+k.val)
        then neg n (col n k.val) else 0

theorem dominate_bit {n q : ℕ} (T : Finset (Fin n)) (ht : Valid n q T) (i : Fin n) :
    (dominate n q i).testBit (pack T) = true := by
  rw [dominate,Nat.testBit_or,Bool.or_eq_true,col_at]
  by_cases hi : i ∈ T
  · exact .inl hi
  · obtain ⟨j,hj,hij⟩ := ht.1 i hi
    refine .inr (some_bit j (List.mem_finRange j) ?_)
    unfold arc at hij
    simp [hij,col_at,hj]

theorem cross_bit {n q : ℕ} (T : Finset (Fin n)) (ht : Valid n q T) (i j : Fin n) :
    (cross n q i j).testBit (pack T) = true := by
  unfold cross
  split
  · exact full_bit (pack_lt T)
  rename_i h
  rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_or,Bool.or_eq_true,neg_at,col_at,col_at]
  by_cases hi : i ∈ T
  · by_cases hj : j ∈ T
    · exact .inl (.inr hj)
    · obtain ⟨k,hk,hik,hjk⟩ := ht.2.1 i hi j hj h
      refine .inr (some_bit k (List.mem_finRange k) ?_)
      unfold arc at hik hjk
      simp [hik,hjk,neg_at,col_at,hk]
  · exact .inl (.inl hi)

end Slices

open Slices

/-- Bit s describes the candidate extension with neighborhood encoded by s. -/
def mask (n q : ℕ) : ℕ :=
  every n fun i => degree n q i &&& dominate n q i &&& every n (cross n q i)

theorem mask_sound {n q : ℕ} (T : Finset (Fin n)) (ht : Valid n q T) :
    (mask n q).testBit (pack T) = true := by
  apply every_bit T
  intro i
  rw [Nat.testBit_and,Bool.and_eq_true,Nat.testBit_and,Bool.and_eq_true]
  exact ⟨⟨degree_bit T ht i,dominate_bit T ht i⟩,every_bit T (cross_bit T ht i)⟩

end Mtf

namespace Mtf
open Slices

/-- Compare the two low k-bit prefixes. A fixed point contributes no constraint. -/
def lexUp (n w : ℕ) : ℕ → ℕ
  | 0 => full n
  | i+1 =>
      let j := digit w i
      let z := lexUp n w i
      if i = j then z else
        let a := col n i
        let b := col n j
        (neg n a &&& b) ||| (neg n (a ^^^ b) &&& z)

def lexMask (n w : ℕ) : ℕ := lexUp n w n

theorem nextMod (s k : ℕ) :
    s % 2^(k+1) = (if s.testBit k then 2^k else 0) + s % 2^k := by
  let t := s % 2^(k+1)
  have ht : t < 2^k + 2^k := by
    rw [← Nat.two_pow_succ]
    exact Nat.mod_lt _ (Nat.two_pow_pos _)
  have hd : t % 2^k = s % 2^k := by
    exact Nat.mod_mod_of_dvd _ (pow_dvd_pow _ (Nat.le_succ k))
  have hb : t.testBit k = s.testBit k := by
    simp [t,Nat.testBit_mod_two_pow]
  change t = _
  rw [← hd,← hb]
  by_cases h : t < 2^k
  · rw [Nat.testBit_lt_two_pow h,Nat.mod_eq_of_lt h]
    simp
  · have hl : t ≥ 2^k := by omega
    have hu : t / 2^k = 1 := Nat.div_eq_of_lt_le (by simpa using hl)
      (by rw [one_add_one_eq_two,two_mul];exact ht)
    rw [Nat.testBit_eq_decide_div_mod_eq,hu,Nat.mod_eq_sub_mod hl,
      Nat.mod_eq_of_lt (show t - 2^k < 2^k by omega)]
    exact (Nat.add_sub_of_le hl).symm

theorem lexUp_sound {n w : ℕ} (T U : Finset (Fin n))
    (b : Fin n ≃ Fin n) (hb : ∀ i, digit w i.val = (b i).val)
    (hu : ∀ i, i ∈ U ↔ b i ∈ T) (k : ℕ) (hk : k ≤ n)
    (h : pack T % 2^k ≤ pack U % 2^k) :
    (lexUp n w k).testBit (pack T) = true := by
  induction k with
  | zero => exact full_bit (pack_lt T)
  | succ k ih =>
    let i : Fin n := ⟨k,hk⟩
    have hbi : digit w k = (b i).val := hb i
    have ha : (col n k).testBit (pack T) = (pack T).testBit k := by
      exact Bool.eq_iff_iff.mpr ((col_at T i).trans (pack_test T i).symm)
    have hc : (col n (digit w k)).testBit (pack T) = (pack U).testBit k := by
      rw [hbi]
      exact Bool.eq_iff_iff.mpr ((col_at T (b i)).trans ((hu i).symm.trans (pack_test U i).symm))
    rw [nextMod,nextMod] at h
    have ht := Nat.mod_lt (pack U) (Nat.two_pow_pos k)
    rw [lexUp]
    dsimp only
    split
    · rename_i hfix
      rw [← hfix,ha] at hc
      rw [hc] at h
      exact ih (by omega) (by omega)
    · rw [Nat.testBit_or,Nat.testBit_and,Nat.testBit_and,
        Bool.or_eq_true,Bool.and_eq_true,Bool.and_eq_true,neg_at,neg_at,
        Nat.testBit_xor,ha,hc]
      cases he : (pack T).testBit k <;> cases hf : (pack U).testBit k <;>
        simp [he,hf] at h ⊢
      all_goals first | omega | exact ih (by omega) (by omega)

theorem lex_sound {n w : ℕ} (T : Finset (Fin n)) (b : Fin n ≃ Fin n)
    (hb : ∀ i, digit w i.val = (b i).val)
    (h : pack T ≤ pack (Finset.univ.filter fun i => b i ∈ T)) :
    (lexMask n w).testBit (pack T) = true := by
  let U := Finset.univ.filter fun i => b i ∈ T
  apply lexUp_sound T U b hb (by intro i; simp [U]) n le_rfl
  rw [Nat.mod_eq_of_lt (pack_lt T),Nat.mod_eq_of_lt (pack_lt U)]
  exact h

end Mtf

namespace Mtf

def tab (d i : ℕ) : ℕ := (d >>> (256*i)) &&& ((1 <<< 256)-1)

def Covers (n m d : ℕ) : Prop :=
  ∀ P : SimpleGraph (Fin n), Good P → ∃ k : ℕ, k < m ∧ Rep P (tab d k)

def data16 : ℕ := 0x7f80807f807f807f807f807f807f807f807f7f807f807f807f807f807f807f8018e328dc4723871cc70038c038c038c0c700c700a01c502350235023a01ca01c7e0081f081f08139813981c681c67e00660966097806780618c60639063918c604cf0337042701870247a3104c8854489230893060c844c88330f800f800f8000475038b0613060d01e1b18070604c144c148a0a8a0aa188507091826064f8007f00801e802d804b808780f080f080f00f0817042702470170806840582038107c00839082a283418384807878085822684114862505440706070878215810b87f00800f80368055809380e880e880f00f04170227013908461070806840582000f903270c1e003f21a12261449848588a068506dc00b300b30070c070c0dc0030a630a6c059c059018d0293046c0872cc403380c30135043a02ca10c5083c207f0080cc803380aa80968069805580f05901470235042b0854104a20384026807c008226821980e1814c819261c00e21160c1a125118246428a24891444931067c00818c8292832183c08078380c581268210c071486250546034270216810d8114a21894246828503e003d03c08cc045c02ac01081c0423c2203120a09050507f00801b802780cc807280b180d880e417021b012d084e045220311068806440109a2095406a806506a0090909060650c84031803810c120a4045208a20154027c0083818342829482b0816878086414584224850c0719030607116820b840787f00808e80398055806380b880d480e247011b082d04360264405220491038807c00827082928321838481c878081c122c2144075086610506070878216810d87c00811a82258348838480f0381258210c0b1407250a460550a4285842e021d07f00800f806c8093807880b280d180e417082b022d011e046880611054405220

def target16 : List ℕ := [0xfe0000781b024c3c164d1e41010500,0xf80008d0894d21c21e01221163a960,0xf8001380a48c85c239008124239978,0xfe0004700e415431970d4e20241080,0xf8001c08d08a51582d008148429cf8,0x213504a81a81975021306508004021,0xfe0000d809c33039162d8e4040a100,0x22950c48918a15f07a00804040f0c0,0xf8000c60a48c85e00f00c124239958,0xf8001130864384a6325c0211896113,0xfe0006600cc2a84b0d255f00211200,0x614d8530164164c6d266c728000510,0x1f2193b0780fcd0cc298580c30000,0xfe0000780d8154499d0e8f00810600,0xf8001c80a88d05c20f0082282315f8,0xfe0000f00b412c439e0f0f01020840,0x8ea1c5984d834f0b0060142852a04,0x99e19b909c61d23e2088486182200,0xfc000f807c04e49cb8dc60012499b3,0x31c746e1c8dc7380180c0c000070de,0xff0003f81fc1fc3f8fe7f7ffe00000]

theorem target16_mem : ∀ k : Fin 21, target16.getD k.val 0 ∈ target16 := by
  decide +kernel

/- Conversion from 16-bit adjacency rows to the problem's triangular encoding. -/
set_option maxHeartbeats 3000000 in
set_option maxRecDepth 4096 in
theorem table16_bits : ∀ (k : Fin 21) (i j : Fin 16),
    (tab data16 k.val).testBit (i.val*16+j.val) = true ↔
      i.val ≠ j.val ∧ (target16.getD k.val 0).testBit
        (max i.val j.val * (max i.val j.val - 1) / 2 + min i.val j.val) = true := by
  decide +kernel

theorem finish (h : Covers 16 21 data16) :
  let c := fun a b : ℕ => max a b*(max a b-1)/2+min a b
  ∀ P : SimpleGraph (Fin 16), Maximal (fun D : SimpleGraph (Fin 16) => D.CliqueFree 3) P →
  (¬∃ f : Fin 9 ↪ Fin 16, ∀ i j, i<j → (2251801971660822 : ℕ).testBit (i.val*9+j.val)=false → ¬P.Adj (f i) (f j)) →
  ∃ q∈([0xfe0000781b024c3c164d1e41010500,0xf80008d0894d21c21e01221163a960,0xf8001380a48c85c239008124239978,0xfe0004700e415431970d4e20241080,0xf8001c08d08a51582d008148429cf8,0x213504a81a81975021306508004021,0xfe0000d809c33039162d8e4040a100,0x22950c48918a15f07a00804040f0c0,0xf8000c60a48c85e00f00c124239958,0xf8001130864384a6325c0211896113,0xfe0006600cc2a84b0d255f00211200,0x614d8530164164c6d266c728000510,0x1f2193b0780fcd0cc298580c30000,0xfe0000780d8154499d0e8f00810600,0xf8001c80a88d05c20f0082282315f8,0xfe0000f00b412c439e0f0f01020840,0x8ea1c5984d834f0b0060142852a04,0x99e19b909c61d23e2088486182200,0xfc000f807c04e49cb8dc60012499b3,0x31c746e1c8dc7380180c0c000070de,0xff0003f81fc1fc3f8fe7f7ffe00000] : List ℕ), ∃ e : Fin 16 ≃ Fin 16, ∀ i j, P.Adj i j ↔ (e i).val≠(e j).val ∧ q.testBit (c (e i).val (e j).val)=true := by
  intro c P hmax hsafe
  obtain ⟨k, hk, e, he⟩ := h P ⟨hmax, hsafe⟩
  refine ⟨target16.getD k 0, target16_mem ⟨k,hk⟩, e.symm, ?_⟩
  intro i j
  have ha := he (e.symm i) (e.symm j)
  rw [e.apply_symm_apply, e.apply_symm_apply] at ha
  exact ha.trans (table16_bits ⟨k,hk⟩ (e.symm i) (e.symm j))

end Mtf

namespace Mtf
open SimpleGraph

-- Each approved relabeling gives a lower bound on the least labeling.
def trim (n q : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => mask n q
  | k+1, z =>
    let m := trim n q k (z >>> 64)
    if checkAuto n q z then m &&& lexMask n z else m

theorem trim_sound {n q : ℕ} (hn : n < 16) (hp : 0 < n) (T : Finset (Fin n))
    (ht : Valid n q T)
    (hm : ∀ b : Fin n ≃ Fin n, (∀ i j, arc q (b i).val (b j).val ↔ arc q i.val j.val) →
        pack T ≤ pack (Finset.univ.filter fun i => b i ∈ T)) (k z : ℕ) :
    (trim n q k z).testBit (pack T) = true := by
  induction k generalizing z with
  | zero => exact mask_sound T ht
  | succ k ih =>
    rw [trim]
    split
    · rename_i h
      obtain ⟨b,hb,ha⟩ := auto_sound hn hp h
      rw [Nat.testBit_and, Bool.and_eq_true]
      exact ⟨ih _,lex_sound T b hb (hm b ha)⟩
    · exact ih _

-- Clear one bit per certificate. Failing to account for a bit rejects the row.
def scan (n q m d : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0, a, _ => a == 0
  | k+1, a, z =>
    let s := z &&& 65535
    let r := a ^^^ (1 <<< s)
    if z.testBit 16 then
      let i := (z >>> 17) &&& 511
      i.ble (m-1) && checkIso n q s (z >>> 26) (tab d i) && scan n q m d k r (z >>> 90)
    else badCheck n q s (z >>> 17) && scan n q m d k r (z >>> 53)

def checkRow (n q m d z : ℕ) : Bool :=
  let t := z &&& 63
  let k := (z >>> 6) &&& 1023
  scan n q m d k (trim n q t (z >>> 16)) (z >>> (16+64*t))

def batch (n a m d : ℕ) : ℕ → List ℕ → Bool
  | _, [] => true
  | i, z::zs => checkRow n (tab a i) m d z && batch n a m d (i+1) zs
end Mtf

namespace Mtf
open SimpleGraph

theorem scan_sound {n q m d s : ℕ} (hn : n < 16) (hm : 0 < m)
    {P : SimpleGraph (Fin (n+1))} {p : Fin (n+1) ≃ Fin (n+1)}
    (hp : Safe P) (hc : ∀ i j, P.Adj (p i) (p j) ↔ child n q s i.val j.val)
    {k a z : ℕ} (ha : a.testBit s = true) (h : scan n q m d k a z = true) :
    ∃ i : ℕ, i < m ∧ Rep P (tab d i) := by
  induction k generalizing a z with
  | zero =>
    simp only [scan,beq_iff_eq] at h
    simp [h] at ha
  | succ k ih =>
    rw [scan] at h
    by_cases e : (z &&& 65535) = s
    · split at h
      · simp only [Bool.and_eq_true,Nat.ble_eq] at h
        rw [e] at h
        exact ⟨_, by have := h.1.1; omega, iso_sound hn hc h.1.2⟩
      · rw [Bool.and_eq_true,e] at h
        exact (bad_sound hp hc h.1).elim
    · have h' : (a ^^^ (1 <<< (z &&& 65535))).testBit s = true := by
        rw [Nat.testBit_xor,bitOne,ha,decide_eq_false e]
        rfl
      split at h <;> exact ih h' ((Bool.and_eq_true _ _).mp h).2

def RangeOK (n a m d lo hi : ℕ) : Prop :=
  ∀ i : ℕ, lo ≤ i → i < hi → ∃ z, checkRow n (tab a i) m d z = true

theorem rows {n a m d lo hi : ℕ} (zs : List ℕ)
    (len : hi = lo + zs.length) (h : batch n a m d lo zs = true) :
    RangeOK n a m d lo hi := by
  induction zs generalizing lo with
  | nil =>
    simp only [List.length_nil] at len
    intro i le lt
    omega
  | cons z zs ih =>
    rw [batch,Bool.and_eq_true] at h
    rw [List.length_cons] at len
    intro i le lt
    by_cases e : lo = i
    · exact ⟨z,e ▸ h.1⟩
    · exact ih (by omega) h.2 i (by omega) lt

theorem joinRows {n a m d lo hi mid : ℕ}
    (l : RangeOK n a m d lo mid) (r : RangeOK n a m d mid hi) :
    RangeOK n a m d lo hi := by
  intro i le lt
  by_cases h : i < mid
  · exact l i le h
  · exact r i (by omega) lt

theorem extend {n t a m d : ℕ} (hn : n < 16) (hpos : 0 < n) (hm : 0 < m)
    (prev : Covers n t a) (step : RangeOK n a m d 0 t) : Covers (n+1) m d := by
  intro P hp
  obtain ⟨H,hH,e,S,hg⟩ := peel hpos P hp
  obtain ⟨i,hi,hr⟩ := prev H hH
  obtain ⟨T,ht,hmin,p,hc⟩ := liftMin hg hr
  obtain ⟨z,hz⟩ := step i (Nat.zero_le i) hi
  exact scan_sound hn hm hp.2 hc (trim_sound hn hpos T ht hmin _ _) hz

theorem start : Covers 1 1 0 := by
  intro P _
  refine ⟨0,by decide,Equiv.refl _,fun i j => ?_⟩
  have he : i = j := Subsingleton.elim _ _
  subst j
  simp [arc,tab]

end Mtf

namespace Mtf

def data1 : ℕ := 0x0

def data2 : ℕ := 0x10002

def data3 : ℕ := 0x300040004

def data4 : ℕ := 0x6000900090006000000000000000000000000000000000000000000000000000100010001000e

def data5 : ℕ := 0x600060019001900060000000000000000000000000000000000000000000000030006000900180014000000000000000000000000000000000000000000000001000100010001001e

def data6 : ℕ := 0x190026002600190019002600000000000000000000000000000000000000000006000600060039003900060000000000000000000000000000000000000000000300030006000900380034000000000000000000000000000000000000000000010001000100010001003e

def data7 : ℕ := 0x260059002600260059005900260000000000000000000000000000000000000003001900260026001900580064000000000000000000000000000000000000000600060006000600790079000600000000000000000000000000000000000000060003000300060049007800340000000000000000000000000000000000000003000300030006000900780074000000000000000000000000000000000000000100010001000100010001007e

def data8 : ℕ := 0x5900a6005900a600a60059005900a600000000000000000000000000000000000a00260059002600a4005900d10026000000000000000000000000000000000026002600d90026002600d900d900260000000000000000000000000000000000580083001900a600a600190058006400000000000000000000000000000000004c00830019002600a20091005800640000000000000000000000000000000000030003001900260026001900d800e4000000000000000000000000000000000006000600060006000600f900f90006000000000000000000000000000000000006000600030003000600c900f800340000000000000000000000000000000000030003000300030006000900f800f400000000000000000000000000000000000100010001000100010001000100fe

def data9 : ℕ := 0xa6015900a6015900a600a60159015900a600000000000000000000000000000007005900a6005900a600a60158015801a000000000000000000000000000000003005900a6005900a600a60059015801a40000000000000000000000000000000a000a00260059002601a4005901d100260000000000000000000000000000000a0026002600d90026012400d901d10026000000000000000000000000000000260026002601d90026002601d901d900260000000000000000000000000000005800580183001901a601a60019005800640000000000000000000000000000006400580183011900a600a6011900580064000000000000000000000000000000d0010c01030019012600a200910058006400000000000000000000000000000058004c01830019012601a20091005800640000000000000000000000000000000300030003001900260026001901d801e4000000000000000000000000000000060006000600060006000601f901f90006000000000000000000000000000000060006000600030003000601c901f80034000000000000000000000000000000030006000600030003000600c901f801340000000000000000000000000000000300030003000300030006000901f801f400000000000000000000000000000001000100010001000100010001000101fe

def data10 : ℕ := 0x15902a6015902a6015902a602a60159015902a6000000000000000000000000000a00a6015900a6015900a602a40159035100a6000000000000000000000000000e00a6015900a6015900a602a00351035100a600000000000000000000000000a600a6035900a6035900a600a60359035900a6000000000000000000000000000b00a6015900a6015900a602a40159035002a400000000000000000000000001a00207025900a6025900a600a60158015801a000000000000000000000000001280207005900a6025100a602860158015801a0000000000000000000000000002a0007005900a6025100a602840158035001a0000000000000000000000000010c0203005900a6005900a602a20251015801a400000000000000000000000000030003005900a6005900a600a60059035803a4000000000000000000000000000a000a000a00260059002603a4005903d10026000000000000000000000000000a000a0026002600d90026032400d903d10026000000000000000000000000000a00260026002601d90026022401d903d10026000000000000000000000000002600260026002603d90026002603d903d900260000000000000000000000000058005800580383001903a603a60019005800640000000000000000000000000019005800580183001903a603a60019005802640000000000000000000000000183026402580183011900a600a60119025802640000000000000000000000000058006400580383011902a602a6011900580064000000000000000000000000005800d0010c03030019032602a2009100580064000000000000000000000000013002c0010c01030209020600a2009100580064000000000000000000000000010c02d0010c01030019012602a2029100580064000000000000000000000000004c00d0010c03030019012602a202910058006400000000000000000000000000580058004c03830019032603a200910058006400000000000000000000000000640058004c03830219012601a2029100580064000000000000000000000000004c0058004c03830019012603a20291005800640000000000000000000000000003000300030003001900260026001903d803e4000000000000000000000000000600060006000600060006000603f903f90006000000000000000000000000000600060006000600030003000603c903f80034000000000000000000000000000600030006000600030003000602c903f801340000000000000000000000000003000300030003000300030006000903f803f4

def data11 : ℕ := 0x2a6055902a6055902a6055902a602a60559055902a6000000000000000000000007015902a6015902a6015902a602a60558055806a0000000000000000000000003015902a6015902a6015902a602a60159055806a4000000000000000000000214040a00a6015900a6015904a202a40549035100a600000000000000000000000a000a00a6015900a6015900a606a40159075100a60000000000000000000002a0040e00a6055900a6055900a602a00351035100a6000000000000000000000023000e00a6015900a6055800a602a003510750048400000000000000000000000a00a600a6035900a6035900a604a40359075100a600000000000000000000000e00a600a6035900a6035900a604a00751075100a60000000000000000000000a600a600a6075900a6075900a600a60759075900a600000000000000000000000b00a600a6035900a6035900a604a40359075004a4000000000000000000000350040b04a6015904a6015904a602a40159035002a40000000000000000000002a4040b00a6055900a6055900a602a40559035002a400000000000000000000001c000b00a6015900a6015904a206a00541035002a4000000000000000000000214040b00a6015900a6015904a202a40549035002a400000000000000000000000e000b00a6015900a6015900a606a00551075002a400000000000000000000000b000b00a6015900a6015900a606a40159075006a40000000000000000000001a001a00607065900a6065900a600a60158015801a000000000000000000000025105280207005904a6025104a602860158015805a000000000000000000000021305280207005900a6025104a402860158054805a000000000000000000000029005280207044900a60251042602860158015801a00000000000000000000001a001280607045900a6065100a602860158015801a0000000000000000000000034002a0007005900a60641048202840548035001a000000000000000000000002a002a0007005900a6065100a606840158075001a000000000000000000000000b002a0007005900a6025100a606840158075005a0000000000000000000000230050c0203005900a60449048602a20251015801a400000000000000000000010c010c0603005900a6005900a606a20651015801a400000000000000000000000d010c0203005900a6005900a606a20650015805a000000000000000000000000300030003005900a6005900a600a60059075807a400000000000000000000000a000a000a0026002600d90026072400d907d1002600000000000000000000000a000a00260026002601d90026062401d907d1002600000000000000000000000a002600260026002603d90026042403d907d10026000000000000000000000026002600260026002607d90026002607d907d900260000000000000000000000580058005800580783001907a607a60019005800640000000000000000000000580019005800580583001907a607a60019005802640000000000000000000000430183026402580580011900a600a60119061806240000000000000000000001830183066406580183011900a600a60119065806640000000000000000000000580058006400580783011906a606a60119005800640000000000000000000000640058006400580783051902a602a6051900580064000000000000000000000058005800d0010c07030019072606a2009100580064000000000000000000000091005800d0050c03030019072602a2009100580464000000000000000000000019005800d0010c03030019072606a2009100580464000000000000000000000103013006c0010c01030209020600a2009104580464000000000000000000000058010c02d0010c05030019052606a2029100580064000000000000000000000064010c02d0010c05030419012602a206910058006400000000000000000000010c010c06d0010c01030019012606a20691005800640000000000000000000000e0004c00d0050c07030419012602a2029100580064000000000000000000000064004c00d0010c07030419012602a206910058006400000000000000000000004c004c00d0010c07030019012606a206910058006400000000000000000000005800580058004c07830019072607a200910058006400000000000000000000005800640058004c07830219052605a202910058006400000000000000000000004c00640058004c07830219012605a2069100580064000000000000000000000058004c0058004c07830019052607a2029100580064

def data12 : ℕ := 0x5590aa605590aa605590aa605590aa60aa6055905590aa60000000000000000000a02a6055902a6055902a6055902a60aa405590d5102a60000000000000000000e02a6055902a6055902a6055902a60aa00d510d5102a6000000000000000002a602a60d5902a60d5902a60d5902a602a60d590d5902a60000000000000000000b02a6055902a6055902a6055902a60aa405590d500aa40000000000000000001b02a6055902a6055902a605590aa40aa405590d400aa4000000000000000006a00807095902a6095902a6095902a602a60558055806a0000000000000000004980807015902a6094102a601590a260a260558055806a0000000000000000004880807015902a6095102a6015902a60a260558055806a00000000000000000008a0007015902a6095102a6015902a60a2405580d5006a00000000000000000000b0007015902a6015902a6015902a60aa405580d500ea0000000000000000000070007015902a6015902a6015902a602a60d580d580ea00000000000000000040c0803015902a6015902a6015902a60aa20951055806a4000000000000000000030003015902a6015902a6015902a602a601590d580ea40000000000000000001c0214040a00a6015900a601590ca20aa00d41035100a60000000000000000021402140c0a00a6015900a601590ca202a40d49035100a6000000000000000000160214040a00a6015900a601590ca002a40d490b4100a6000000000000000004210a14040a00a6015900a6095804a202a40549035108860000000000000000000a000a000a00a6015900a6015900a60ea401590f5100a6000000000000000002a002a00c0e00a60d5900a60d5900a602a00351035100a6000000000000000000340023000e00a6015900a60d48088202a00b41075004840000000000000000000e0023000e00a6015900a6055800a60aa00b510f50048400000000000000000414080a00a600a6035900a6035908a204a40b49075100a60000000000000000000a000a00a600a6035900a6035900a60ca403590f5100a6000000000000000004a0080e00a600a60b5900a60b5900a604a00751075100a600000000000000000023000e00a600a6035900a60b5800a604a007510f5008840000000000000000000a00a600a600a6075900a6075900a608a407590f5100a60000000000000000000e00a600a600a6075900a6075900a608a00f510f5100a6000000000000000000a600a600a600a60f5900a60f5900a600a60f590f5900a60000000000000000000b00a600a600a6075900a6075900a608a407590f5008a400000000000000000444080b00a600a6035908a2035900a604a40b19075004a400000000000000000045000b00a600a6035908a2035900a604a40b1807500ca000000000000000000007000b00a600a6035900a6035900a604a40b580f500ca00000000000000000000b000b00a600a6035900a6035900a60ca403590f500ca40000000000000000035003500c0b0ca601590ca601590ca602a40159035002a40000000000000000021403500c0b04a6015904a601590ca202a40949035002a4000000000000000000160350040b04a6015904a601590ca002a409490b4002a4000000000000000004070b50040b04a6015904a6015904a602a409580b500aa00000000000000000040b0b50040b04a6015904a6015904a60aa401590b500aa4000000000000000002a402a40c0b00a60d5900a60d5900a602a40d59035002a40000000000000000021402a40c0b00a6055900a6055908a202a40d49035002a40000000000000000001502a4040b00a6055900a6055908a202a40d4803500aa0000000000000000006a0081c080b00a6095900a6095904a206a00541035002a400000000000000000068001c000b00a601590886091104a20e800541035002a400000000000000000214001c080b00a6015900a601590ca206a00d41035002a40000000000000000001c001c000b00a6015900a601590ca20ea00d41035002a40000000000000000000e001c000b00a6015900a6015904a20ea00d410b5002a400000000000000000031001c000b00a6015900a609480c8206a0054103500a84000000000000000005200a14040b0886015900a6085904a202a40549035002a40000000000000000032002140c0b0886015900a6085904a202a40549035002a40000000000000000021402140c0b00a6015900a601590ca202a40d49035002a4000000000000000000160214040b00a6015900a601590ca002a40d490b4002a4000000000000000000070214040b00a6015900a6015904a202a40d480b500aa00000000000000000000e000e000b00a6015900a6015900a60ea00d510f5002a400000000000000000421080e000b00a6015900a6095800a606a0055107500a8400000000000000000023000e000b00a6015900a6095800a606a005510f500a840000000000000000000b000e000b00a6015900a6015900a60ea005510f500aa40000000000000000000b000b000b00a6015900a6015900a60ea401590f500ea400000000000000000158025105280a0700590ca602510ca60a860158015805a00000000000000000038002510c280807085904a6025104a602860158015805a00000000000000000029002510d280207084904a602510c2602860158015805a00000000000000000028602510d280207085904a6025104a602860958095805a0000000000000000005280a5105280a07005904a60a5104a60a860158015805a000000000000000000032025105280207005904a60a410c8402860158094805a00000000000000000042a0a5105280207005904a60a5104a60a840158095005a000000000000000000029025105280207005904a60a5004a60a86015801580d800000000000000000005902510528020700590ca602510ca60a86015801580da00000000000000000002a021305280207005900a60a5104a40a8401580d4005a00000000000000000021302130d280207005900a602510ca4028601580d480da0000000000000000004490a9005280207044908a6025104260a860158015809a0000000000000000004430a9005280207044908a40251042602860158091809a0000000000000000004070a9005280207044900a60251042602860958095809a00000000000000000029002900d2802070c4900a602510c2602860158015801a000000000000000000190029005280a070c4900a602510c2602860158015801a00000000000000000012801a001280e07045900a60e5100a60a860158015801a00000000000000000002a0034002a0007005900a60e4104820a8405480b5001a00000000000000000002a002a002a0007005900a60e5100a60e8401580f5001a000000000000000000007002a002a0007005900a6065100a6068409580f5009a00000000000000000002a000b002a0007005900a60a5100a60e8401580f5005a00000000000000000000b000b002a0007005900a6025100a60e8401580f500da0000000000000000005c00a30050c0a03081908260449048602a20251015801a4000000000000000005840a30050c0a03085900a60449048602a20a51015801a40000000000000000050c0a30050c0a03005900a6044904860aa20a51015801a4000000000000000002c002300d0c0203081908260449048602a20251015801a40000000000000000023002300d0c0203005900a60c490c8602a20251015801a4000000000000000001300230050c0a03005900a60c490c8602a20251015801a400000000000000000603090c090c0603005900a6005900a606a20651095809a40000000000000000010c010c010c0e03005900a6005900a60ea20e51015801a40000000000000000040a0805010c0203005900a6005900a60aa00650095005a00000000000000000010c000d010c0a03005900a6005900a60ea20e50015805a000000000000000000203000d090c0203005900a6005900a606a2065009580da000000000000000000007000d010c0203005900a6005900a606a20e5009580da000000000000000000580084301830a640a580580011900a600a60119061806240000000000000000004a01830183066406580981011900a608a401190e1006640000000000000000000e01830183066406580183011900a608a009110e500664000000000000000000a60183018306640e580183091900a600a609190e5806640000000000000000004301830183066406580980011900a600a601190e180e2400000000000000000183018301830e640e580183011900a600a601190e580e64000000000000000000580091005800d0050c0b0300190f260aa2009100580464000000000000000000190091005800d0050c030300190f260aa2009100580c64000000000000000002060103093006c0010c01030209020600a208910c58046400000000000000000103010301300ec0010c01030209020600a200910c580c640000000000000000010c0058010c0ad0010c0503001905260ea20a9100580064000000000000000000190058010c02d0010c050300190d260ea2029100580864000000000000000000580064010c02d0010c0d03041909260aa2069100580064000000000000000000640064010c02d0010c0d030c19012602a20e91005800640000000000000000004c0064010c02d0010c0d03041901260aa20e91005800640000000000000000004c00e0004c00d0050c0f03041901260aa20a9100580064000000000000000000d00064004c00d0090c0f030419092602a206910058006400000000000000000064005800640058004c0f830a19052605a20a9100580064

def data13 : ℕ := 0xaa615590aa615590aa615590aa615590aa60aa6155915590aa6000000000000002705590aa605590aa605590aa615580aa60aa6155815581a80000000000000000705590aa605590aa605590aa605590aa60aa6155815581aa0000000000000000305590aa605590aa605590aa605590aa60aa6055915581aa4000000000000000f05590aa605590aa605590aa605590aa61aa0155015501aa00000000000000814100a02a6055902a6055902a6055912a20aa415490d5102a6000000000000000a000a02a6055902a6055902a6055902a61aa405591d5102a60000000000000aa0100e02a6155902a6155902a6155902a60aa00d510d5102a60000000000000830100e02a6055902a6055902a6154912860aa00d510d5102a60000000000000032000e02a6055902a6055902a6154912840aa00d511d4102a6000000000000000e000e02a6055902a6055902a6055902a61aa01d511d5102a6000000000000000a02a602a60d5902a60d5902a60d5902a612a40d591d5102a6000000000000000e02a602a60d5902a60d5902a60d5902a612a01d511d5102a600000000000002a602a602a61d5902a61d5902a61d5902a602a61d591d5902a6000000000000000b02a602a60d5902a60d5902a60d5902a612a40d591d5012a4000000000000001b02a602a60d5902a60d5902a60d5912a412a40d591d4012a40000000000000854100b02a6055902a6055912a2055912a20aa415090d500aa4000000000000001c000b02a6055902a6055902a6055912a21aa015410d500aa40000000000000814100b02a6055902a6055902a6055912a20aa415490d500aa4000000000000000e000b02a6055902a6055902a6055902a61aa015511d500aa4000000000000000b000b02a6055902a6055902a6055902a61aa405591d501aa40000000000000d40101b12a6055912a6055912a605590aa40aa405590d400aa40000000000000864101b02a6055902a60559128215190aa40aa415190d400aa40000000000000844101b02a6055902a6055912a205590aa40aa415190d400aa40000000000000145001b02a6055912a2055912a205590aa40aa414180d401aa00000000000000045001b02a6055902a6055912a205590aa40aa415180d401aa000000000000006a006a01807195902a6195902a6195902a602a60558055806a0000000000000082816800807095902a6095902a6115102a612860558055806a0000000000000042806a01807095902a6095902a6195102a612860558055806a0000000000000002a06a00807095902a6095902a6195102a612840558155006a0000000000000082616800807095902a6095902a6115902a602a61558155806a0000000000000080b16a00807095902a6095902a6095902a612a40558155016a0000000000000080716a00807095902a6095902a6095902a602a61558155816a00000000000000e2010981007115902a6094102a611590a260a260558055806a000000000000006a004981807115902a6194102a611590a260a260558055806a0000000000000056004981807015912860941128610190a260a260558055806a0000000000000046004981807015902a60941128611190a260a260558055806a0000000000000086214980807015902a60941128411190a260a260558151806a0000000000000081314880807015902a6095102a6015912a40a260558154816a0000000000000080714880807015902a6095102a6015902a60a261558155816a00000000000000a1014880807114902a6095102a6015910a60a260558055806a0000000000000061004881807114902a6095102a6015910a60a260558055806a0000000000000048804881807015902a6195102a6015902a61a260558055806a0000000000000008a04880807015902a6195102a6015902a61a240558155006a0000000000000008904880807015902a6195002a6015902a61a26055805581620000000000000000b04880807015902a6095102a6015902a61a240558155016a00000000000000094008a0007015902a6194102a6015912220a2415480d5006a0000000000000008a008a0007015902a6195102a6015902a61a2405581d5006a00000000000000032008a0007015902a6095102a6114912840a2405581d4006a0000000000000000b008a0007015902a6095102a6015902a61a2405581d5016a0000000000000000b000b0007015902a6015902a6015902a61aa405581d501ea0000000000000000700070007015902a6015902a6015902a602a61d581d581ea00000000000000830140c0803015902a6015902a6114912860aa20951055806a4000000000000040c040c1803015902a6015902a6015902a61aa21951055806a4000000000000000d040c0803015902a6015902a6015902a61aa21950055816a0000000000000000300030003015902a6015902a6015902a602a601591d581ea40000000000000214001c0214140a00a6015900a601591ca20aa01d41035100a60000000000000214021402141c0a00a6015900a601591ca202a41d49035100a6000000000000001a021402140c0a00a6015900a601591ca012a40d49134100a60000000000000016021402140c0a00a6015900a601591ca002a41d49134100a6000000000000080c10120214040a00a6015900a601590ca012a015410b4100a600000000000004c004211a14040a00a611191026095804a202a4054903510886000000000000080a14210a14040a00a6015900a6095804a212a405491351088600000000000000680045000b00a600a603591882131100a614840b1807500ca000000000000002a4035003501c0b0ca611590ca611590ca602a41159035002a40000000000000015035003500c0b0ca601590ca601591ca202a41148035012a00000000000000860121403500c0b04a60159148611190ca202a40949035002a40000000000000260021403501c0b04a60159148611190ca202a40949035002a40000000000000214021403501c0b04a6015904a601591ca202a41949035002a40000000000000b4010160350140b14a6015914a601590ca002a409490b4002a40000000000000ca010161350040b04a6115904a611590ca002a409490b4002a40000000000000c0910161350040b04a6015904a601590ca012a409490b4012a4000000000000006200160350040b04a60159148411190ca002a409491b0002a4000000000000021400160350140b04a6015904a601591ca002a419490b4002a4000000000000044400161310040b04a6015910a201590ca002a419090b4002a4000000000000001600160350040b04a6015904a601591ca002a419491b4002a4000000000000080a14050b50040b04a6015904a6015904a612a4095813500aa0000000000000081a14050b50040b04a6015904a6015914a412a4095813400aa0000000000000021404070b50140b04a6015904a6015914a202a419480b500aa000000000000002a404070b50140b04a6115904a6115904a602a419580b500aa00000000000000a3014070b50140b04a6015904a61149148602a409580b500aa000000000000008a214050b50040b04a6115904a6115904a602a4095813500aa0000000000000003204070b50040b04a6015904a61149148402a409581b400aa0000000000000082a14050b50040b04a6015904a6115104a61284095813500aa0000000000000020504070b50140a04a6015904a6015904a602a419580b5018a00000000000000aa4140b0b50140b04a6115904a6115904a60aa411590b500aa40000000000000a14140b0b50140b04a6015904a6015914a20aa411490b500aa40000000000000805140a0b50040b04a6015904a6015904a60aa411580b5012a00000000000000015040b0b50040b04a6015904a6015914a20aa411480b501aa0000000000000080314080b50040b04a6015904a6015904a60aa40159135012a4000000000000001b040b0b50040b04a6015904a6015914a41aa401591b401aa4000000000000040b040b1b50040b04a6015904a6015904a61aa401591b501aa40000000000000038001502a4040b00a6055900a61541188212840d4803500aa00000000000000015001502a4040b00a6055900a6055918a202a41d4803501aa000000000000006a006a0181c180b00a6195900a6195904a206a00541035002a4000000000000006806a0081c080b00a609591086191104a216800541035002a400000000000004a206a0181c080b00a6195900a6195904a206a00541135002a4000000000000021406a0081c180b00a6095900a6095914a206a01541035002a4000000000000003106a0081c080b00a6095900a61948148206a00541035012840000000000000f001068101c100b10a601590886091104a20e800541035002a400000000000001880068001c000b102610510886091104a21e000541035002a4000000000000001c0068001c000b00a601590886091114a21e801541035002a4000000000000000b001c001c000b00a6015900a601590ca21ea00d41135012a40000000000000e801031101c100b00a6115900a609480c8206a0054103500a8400000000000000310031001c000b00a6015900a619481c8206a0054103501a8400000000000004c005201a14040b088611191026085904a202a40549035002a4000000000000052005201a14040b1886015900a6185904a202a40549035002a4000000000000032005200a14140b1886015900a6185904a202a40549035002a400000000000004210421180e000b00a6015900a6195800a606a0055107501a84000000000000000b0023000e000b00a6015900a6095800a616a005511f501a840000000000000380015802511428180710590ca602510ca60a860158015805a000000000000002900158025115280a0710490ca602511c260a860158015805a000000000000002510158025115280a0700591ca602511ca60a860158015815a00000000000000380038002511c281807185904a6025104a602860158015805a00000000000000290029002511d280207184904a602511c2602860158015805a00000000000000190029002510d281207184904a602511c2602860158015805a00000000000000412028612410d280207085904a6025110a402860958194805a00000000000000290028602511d280207184904a60251142602860958095805a00000000000000190028602510d281207184904a60251142602860958095805a000000000000005a0028612510d281207185904a6125104a602860958095805a00000000000000251028602511d280207085914a6025114a602860958095815a0000000000000000b028602510d280207085904a6025104a612840958195015a0000000000000038005280a5114281807105904a60a5104a60a860158015805a000000000000005a005281a5105281a07105904a61a5104a60a860158015805a0000000000000023005280a5115080a07005904a6184114860a860158015805a00000000000000b401032025114281007005914a60a410c8402860158094805a00000000000000d081032125105281207005904a60a410c8412860158094805a000000000000009481032025105281207005914a60a410c8412860158094805a00000000000000c841032125105280207105904a60a410c8402861158094805a000000000000008491032025105280207005914a60a410c8412860158094815a000000000000004420032121105280207005910a40a410c8402860158190805a000000000000000320032025105280207005904a61a411c8402860158194805a00000000000000158042a0a5105281207005914a60a5114a61a840158095005a00000000000000a84142a0a5115280207105904a60a5104a60a841158095005a00000000000000980142a0a5105281207105904a60a5104a60a840158095005a00000000000000286042a0a5115280207105904a60a5104a60a841158195005a000000000000008a4140a0a5105280207105904a6125104a60a841158095005a000000000000005a0042a1a5105281207105904a61a5104a60a840158095005a00000000000000230042a0a5115080207005904a6184114860a840158095005a00000000000000a501029025115280207005914a60a5014a60a86015801580d8000000000000000290029025105280207005904a61a5004a61a86015801581d800000000000000032005902510528020700590ca612411c840a86015811480da00000000000000d40102a121305281207005910a60a5104a40a8401580d4005a00000000000000950102a021305281207005910a60a5114a40a8401580d4005a00000000000000a90102a021315280207104900a60a5114240a8401580d4005a0000000000000002a002a021305280207005900a61a5104a41a8401581d4005a000000000000006400213101319280207005910a602510ca4028601580d480da00000000000000158021302130d281207005910a602511ca4128601580d480da00000000000000380021302131c281007105900a602510ca4028601580d480da00000000000000190021302130d281207104900a602511c24028601580d480da000000000000002c0021302131d2802071019102602510ca4028601580d480da00000000000000286021302131d280207105900a602510ca4028611581d480da00000000000000251021302131d280207005910a602511ca4028601580d481da0000000000000054804491a9005281207044918a6025104261a860158015809a0000000000000015804490a9005281207044918a6025114261a860158015809a000000000000009a014490a9005281207144908a6125104260a860158015809a0000000000000052804491a9005281207044908a6125104261a860158015809a0000000000000015804430a9005281207044918a40251142612860158091809a00000000000000a8414430a9015280207144908a40251042602861158091809a00000000000000a9014430a9015280207144908a40251142602860158091809a0000000000000042c04431a9005280207044908a41251042612821150091809a0000000000000080d14420a9005280207044908a40251042612821150091811a0000000000000092814070a9005281207044900a61251042612860958095809a0000000000000052804071a9005281207044900a61251042612860958095809a000000000000000a604070a9005280207144900a61251042602861958195809a000000000000001a0029002900d2812071c4900a612510c2602860158015801a0000000000000080c15c00a30050c0a03081908260449048612a21251015801a4000000000000082615c00a30050c0a03081908261449048602a21251115801a400000000000000a605c00a30050c0a03181908261449048602a21251115801a4000000000000080d15c00a30050c0a03081908260449048612a21250015811a0000000000000040d05c01a30050c0a03081908260449048612a21250015811a0000000000000054805841a30050c1a03085910a60449048612a20a51015801a400000000000002c005840a30150c0a03181910260449048602a20a51015801a40000000000000a3015840a30150c0a03085900a61449148602a20a51015801a4000000000000013005840a30050c1a03085900a61449148602a20a51015801a4000000000000083815840a30050c0a03085900a61441148612820a51015801a400000000000002a205840a30150c0a03185900a61449048602a20a51115801a4000000000000058405841a30050c1a03185900a60449048602a21a51015801a400000000000001a405840a30050c1a03185900a61449048602a21a51015801a40000000000000ac0150c0a30150c0a0310191026044904860aa20a51015801a40000000000000a30150c0a30150c0a03005900a6144914860aa20a51015801a40000000000000130050c0a30050c1a03005900a6144914860aa20a51015801a400000000000001a4050c0a30050c1a03105900a6144904860aa21a51015801a4000000000000050c050c1a30050c1a03005900a6044904861aa21a51015801a40000000000000059050c0a30050c0a03005910a6044914861aa20a51015811a4000000000000023002c002301d0c0203081908261449148602a20251015801a40000000000000203023002301d0c0203005900a60c490c8602a20251115811a40000000000000c0c11301230050c0a03005900a60c490c8612a21251015801a400000000000000a60603090c090c0603105900a6105900a606a21651195809a4000000000000000f0603090c090c0603005900a6005900a616a01650195019a000000000000000070603090c090c0603005900a6005900a606a21650195819a00000000000000e10104a11831183066406580981011910a608a401190e10066400000000000008a4104a01830183066416580981111900a608a411190e1006640000000000000981104a01830183166416580981011900a608a401190e10166400000000000000d0004a018301830664160819010119102608a401190e100664000000000000004a004a01830183066406581981011900a618a401191e10066400000000000008a0100e01830183066416580183111900a608a009110e500664000000000000004500a60183018306640e581182091900a600a619180e5816200000000000000302004301831081146406580980011900a600a601191c180e2400000000000000a202060103093006c0110c01031209020600a208911c580464000000000000020902060103193006c0010c01030209020610a208910c581464

def data14 : ℕ := 0x15592aa615592aa615592aa615592aa615592aa62aa6155915592aa600000000000a0aa615590aa615590aa615590aa615590aa62aa4155935510aa600000000000e0aa615590aa615590aa615590aa615590aa62aa0355135510aa600000000002e0aa615590aa615590aa615590aa635510aa62a80355135510aa6000000000aa60aa635590aa635590aa635590aa635590aa60aa6355935590aa600000000000f0aa615590aa615590aa615590aa615590aa62aa0355035502aa000000000000b0aa615590aa615590aa615590aa615590aa62aa4155935502aa400000000001b0aa615590aa615590aa615590aa615592aa42aa4155935402aa4000000001a80202725590aa625590aa625590aa615580aa60aa6155815581a80000000001098202705590aa605590aa625410aa615582a262a26155815581a80000000001088202705590aa605590aa625510aa615580aa62a26155815581a8000000000028a002705590aa625510aa625510aa615580aa62824155835501a8000000000008a002705590aa605590aa625510aa615580aa62a24155835501a800000000010a8200705590aa605590aa625510aa625510aa62a06155815581aa0000000001098200705590aa605590aa625410aa605592a262a26155815581aa0000000001088200705590aa605590aa625510aa605590aa62a26155815581aa000000000008a000705590aa605590aa625510aa605590aa62a24155835501aa000000000000b000705590aa605590aa605590aa605590aa62aa4155835503aa0000000000007000705590aa605590aa605590aa605590aa60aa6355835583aa000000000100c200305590aa605590aa605590aa605590aa62aa2255115581aa4000000000003000305590aa605590aa605590aa605590aa60aa6055935583aa4000000001aa0200f25590aa625590aa625590aa625590aa61aa0155015501aa00000000010b0200f05590aa605590aa625490aa625492a061aa0155015501aa0000000001030200f05590aa605590aa605590aa625492a861aa0155015501aa00000000000b2000f05590aa605590aa625490aa625492a041aa0155035401aa0000000000032000f05590aa605590aa605590aa625492a841aa0155035401aa0000000000033000f05590aa605590aa605590aa625482a841aa0155035403a8000000000001b000f05590aa605590aa605590aa605592aa43aa0155035403aa000000000000f000f05590aa605590aa605590aa605590aa63aa0355035503aa000000000014c001b02a602a60d5922a20d5922a20d5912a432a02c111d4012a400000000004d001b02a602a60d5902a60d5922a20d5912a432a02d101d4032a0000000001d002054200b22a6055922a6055912a2055912a20aa415090d500aa40000000015202854100b228605592286055912a2205912a20aa415090d500aa40000000009300854300b02a605592286055912a2244932820aa415090d500aa40000000008340854300b02a6055902a6055912a2254932820aa435090d500aa40000000008540854300b02a6055902a6055932a2055932a20aa435090d500aa40000000000560854100b02a6055902a6055932a0055932a00aa435092d000aa40000000001310854100b02a605592286055912a2244832820aa415090d502a840000000000310854100b02a6055902a6055912a2254832820aa415090d502a840000000000550854100b02a6055902a6055932a2055932a20aa435080d502aa00000000000170854100b02a6055902a6055912a2055932a00aa435082d402aa0000000000031001c000b02a6055902a6055902a6254832821aa015410d502a840000000011602814100b02a60559228605592286241912a20aa415490d500aa40000000010682814100b02a6055902a605592286251112a22a8415490d500aa400000000101b2d40101b12a6055912a6055912a605592aa42aa405592d402aa4000000000d400d40301b32a6055932a6055932a605590aa40aa405590d400aa40000000010442d00101b12a6055912a6055922a205590aa40aa425190d400aa40000000010072d40101b12a6055912a6055912a605590aa40aa425582d402aa0000000001d002064201b22a6055922a60559128215190aa40aa415190d400aa40000000015802864101b2226055922262059128215190aa40aa415190d400aa40000000011882864101b02a6055922262451128215190aa42a2415190d400aa40000000010232844101b02a6055902a6055912a225580aa40aa415192d402a84000000001c002145201b22a6055912a2055912a205590aa40aa414180d401aa0000000000d400145201b22a6055932a2055932a205590aa40aa414180d401aa0000000001c202145201b2286055912a2055912a221590aa40aa414180d401aa00000000004680145001b2286055912a20559328221110aa42a8414180d401aa00000000000680145001b02a6055912a20559328225110aa42a8414180d401aa00000000008640145201b02a6055912a20559328225190aa40aa434180d401aa00000000004210145001b2286055912a2055912a221580aa40aa414180d403a800000000004290145001b2286055912a2055912a221500aa42a8414180d403a800000000000680045001b02a6055902a60559328225110aa42a8415180d401aa00000000000450045001b02a6055902a6055932a205590aa40aa435180d403aa0000000000089082816800807095902a6295002a6115102a632060558055826200000000016a0280b16a02807295902a6295902a6295902a612a40558155016a0000000001054280b16a00807095902a6095922a2095922a212a42508155016a000000000040a080b16a02805095902a6095902a6095902a632a40558315016a0000000000428080b16a02807095902a6095902a6295102a632840558155016a00000000004a8080b16a02807095902a6295102a6295102a632040558155016a0000000001460280b16a02807095902a609592286291902a612a40558155016a0000000000845080b36a00807095902a6095922a2095902a612a42518155036a000000000080b080b36a00807095902a6095902a6095902a632a40558355036a0000000000d400e2030983007115922a6094122a611590a260a260558055806a00000000011602e0010981007115922860941228620190a260a260558055806a00000000010602e0010981007115902a60941228621190a260a260558055806a00000000010682e0010981007115902a60941228621110a262a060558055806a00000000004680e2010983007115902a60941228631110a262a060558055806a00000000010432e2010981007115902a6094122a411590a260a260558251826a00000000010072e2010981007115902a6094102a611590a260a262558255826a000000000194126a024981807115922a6194122a611590a260a260558055826a000000000049806a004983807115902a6394102a611592a262a260558055806a0000000001028268004981807115902a6194102a621510a262a060558055806a000000000100b26a004981807115902a6194102a611590a262a240558255026a0000000001288256004981807215112862941128610190a2628260558055806a000000000108a256004981807015912862941128610190a262a240558255006a00000000006a0056004983807215912862941128630190a260a260558055806a000000000004b056004981807015912860941328410190a262a240558251026a0000000001b00246024981807205920a60941128611190a260a260558055806a000000000100d246004981807015902a60941128611190a262a222550055826a0000000001700286214982807205920a60941128411190a260a260558151806a0000000001680286214982807215902a62941128411190a260a260558151806a000000000008a086214980807015902a62941128411190a262a240558351006a0000000000460086214982807015902a60941328431190a260a260558151806a00000000000ac086214980807015902a62941128431110a262a022550151806a0000000000468086214982807015902a60941328431110a262a060558151806a0000000000941086234980807015922a60941328411190a260a260558151826a0000000000843086234980807015902a60941328411190a260a260558351826a000000000004b086214980807015902a60941328411190a262a240558351026a0000000001940201324880807015922a6095122a6015912a40a260558154816a0000000001044281314880807015902a6095122a2015912a40a262518154816a0000000000412081314882805015902a6095102a6015932a40a260558314816a000000000041a081314882805015902a6095102a6015932a42a240558314016a000000000108c281314880807015902a6295102a6015912a42a222550154816a0000000001488281314882807015902a6295102a6015912a42a260558154816a0000000000492081314882805015902a6294102a6015932240a260558314816a000000000009a081314880807015902a6294102a6015932242a240558354016a0000000000860081334880807015902a609512286211912a40a260558154816a0000000001460281314882807015902a609512286211912a40a260558154816a0000000000813081334880807015902a6095102a6015932a40a260558354836a000000000008b081314880807015902a6295002a6015912a42a2405583540362000000000001b081314880807015902a6095102a6015932a42a240558354036a0000000001488280714882807015902a6295102a6015902a62a261558155816a000000000108a280514880807015902a6295102a6015902a62a241558255016a0000000001430280714882807015902a6095102a6214922860a261558155816a000000000008b080714880807015902a6295002a6015902a62a2415583550362000000000001b080714880807015902a6095102a6015922a42a241558354036a000000000000b080714880807015902a6095102a6015902a62a241558355036a0000000000087080714880807015902a6295002a6015902a60a26355835583620000000000807080734880807015902a6095102a6015902a60a263558355836a00000000010892a1014880807114902a6295002a6015910a62a260558055826200000000011032a1014880807114922a4095102a6015910a60a260558245826a000000000100b2a1014880807114902a6095102a6015910a62a240558255026a00000000010072a1014880807114902a6095102a6015910a60a262558255826a00000000009200a103488080711492286095102a6205910a60a260558055806a00000000002420032008a0007211902a6095120a4114912840a2405583d0006a00000000014c02830140c2803015902a621192226114912860aa20951055806a400000000140c2830140c2803015902a6015902a6114912862aa22951055806a40000000008c00830340c0803015902a621192226114912860aa20951055806a40000000004300830140c2803015902a6015902a6314932860aa20951055806a4000000001803240c240c1803015902a6015902a6015902a61aa21951255826a400000000040c040c040c3803015902a6015902a6015902a63aa23951055806a400000000000d040c040c1803015902a6015902a6015902a63aa23950055826a000000000100a2005040c0803015902a6015902a6015902a62aa01950255016a00000000009800860321403500c0b24262059148611190ca202a40949035002a40000000008600860321403500c0b04a60159348631190ca202a40949035002a4000000000b400ca030161350240b24a6115924a611590ca002a409490b4002a40000000011122c0910161350040b24a4015904a601592ca012a409492a4012a4000000000b400c0930161350240b24a6015924a601590ca012a409490b4012a4000000000ca00c0930163350040b04a6215904a621590ca012a409490b4012a4000000000aa00c0930161350240b04a6215904a621590ca012a409490b4012a40000000013202c0910161350240b2486015904a620590ca012a409490b4012a40000000012142c0910161350240b04a6015904a601592ca012a429490b4012a40000000010162c0910161350040b04a6015904a601592ca012a429492b4012a40000000000170c0910161350040b04a6015904a601592ca012a429482b4032a0000000001244280a14050b50240b04a6015924a2015904a612a4291813500aa0000000001260280a14050b50240b04a601592486211904a612a4095813500aa000000000080a080a34050b50040b04a6015904a6015904a632a4095833500aa0000000000c48081a30052310040b04a6015920a6015914a432a4095813400aa000000000081a081a34050b50040b04a6015904a6015934a432a4095833400aa0000000001340281a14050b50240b24a6015924a6015914a412a4095813400aa0000000001244281a14050b50240b04a6015924a2015914a412a4291813400aa0000000000254081a14050b50240b04a6015924a2015934a012a4290813400aa0000000000214081a14050b50240b04a6015904a6015934a012a4294813400aa0000000001460281a14052b10040b04a601592086211914a412a4095813400aa0000000001260281a14050b50240b04a601592486211914a412a4095813400aa00000000008a2081a34050b50040b04a6215904a6215914a412a4095833400aa000000000042a081a14052b50040b04a6015904a6215114a43284095833400aa0000000000017081a14050b50040b04a6015904a6015934a012a4294833402aa00000000011492a3014070b50140b24a6015924a61149148622a409580b502aa000000000104b2a3014070b50140b04a6015924a41149148622a409582b102aa000000000080a0a3034050b50140b04a6015904a61149148622a4095823500aa00000000002050a3014070b50340a04a6015904a61149148602a429580b5028a00000000010452a3014070b50140b04a6015924a21149148602a429180b502aa00000000000150a3014070b50140b04a6015904a61149348202a429480b502aa0000000001428288214052b50040b04a6115904a6215104a62284095813500aa0000000000aa008a234050b50240b04a6315904a6315904a602a4095813500aa000000000140928a214052b50040b04a6115904a6115904a622a4095813502aa00000000000c2003204070b50040b04a6211924241149148402a409583b000aa0000000000419082a14052b40040b04a6015904a6115120a63284095813502aa000000000040b082a14052b50040b04a6015904a6115104a63284095833502aa000000000080c020524030b50140a04a6015904a6015904a622a031500b5018a0000000000205020504070b50340a04a6015904a6015904a602a439580b5038a00000000002120aa4140b0b50340904a6115904a6115924a40aa4115929400aa4000000000b500aa4340b0b50340b24a6115924a6115924a60aa411590b500aa40000000003510aa4140b0b50340a24a6115924a6115924a60aa411590b5028a40000000000550aa4140b0b50140b04a6115924a2115924a20aa431080b502aa00000000014a22a14140b2b50140b04a6215904a6215914a20aa411492b500aa400000000140b2a14140b2b50140b04a6015904a6015914a22aa411492b502aa40000000002420a14140b0b50340904a6015924a4015914a20aa4114929100aa40000000011602a14140b0b50140b248601592486201914a20aa411490b500aa40000000010602a14140b0b50140b04a601592486211914a20aa411490b500aa40000000012602814140b0b50240b04a601592486211914a20aa411490b500aa4000000000a600a14340b0b50340b04a601592486211914a20aa411490b500aa40000000010622a14140b0b50140b04a601592484211914a20aa411492b100aa4000000000a140a14340b0b50340b04a6015904a6015934a20aa431490b500aa40000000002030a14140b0b50340804a6015904a6015914a20aa41149295028a40000000004070a14140b2b50140b04a6015904a6015914a20aa431482b502aa00000000012a02805140a0b50240b04a6215904a6215904a60aa411580b5012a000000000104a2805140a0b50040b04a6015924a4015904a62aa411582b1012a000000000140a2805140a2b50040b04a6015904a6015904a62aa411582b5012a00000000008050805340a0b50040b04a6015904a6015904a60aa431580b5032a00000000000380015040b0b50040b04a6015904a6214134822a8411480b501aa00000000000610015040b0b50040b04a601592486211814a20aa411480b503a80000000001408280314082b50040b04a6015904a6015904a62aa40159135012a4000000001440201b040b2b10040b04a6015920a6015914a41aa401591b401aa4000000000188006806a0081c080b202628511086191104a236000541035002a4000000000068006806a0081c080b00a609593086391104a236800541035002a4000000001284203106a0081c280b00a6295900a61948148206a0254103501284000000000031003106a0081c080b00a6095900a63948348206a0054103503284000000000f000f003068301c300b30a601590886091104a20e800541035002a4000000000a840f003068101c300b10a621590886091104a20e802541035002a4000000000a140f003068101c300b10a601590886091124a20e802541035002a400000000011c0f001068101c100b30a201590886091124a22e802441035002a400000000101c2f001068101c100b10a601590886091124a22e802541035002a40000000008860f003068101c100b10a621590886091104a20e802541235002a400000000010e0f001068101c100b30a001590886091104a22e802441225002a4000000001e0021882068201c200b102610510886091104a21e000541035002a40000000003500e801031101c300b20a6115920a609482c8206a0054103500a840000000002a40e801031101c300b00a6315900a629480c8206a0254103500a840000000000a60e801031101c100b00a6315900a629480c8206a0254123500a8400000000100e2e801031101c100b00a6115900a609480c8226a0254123500a8400000000080e0e803031101c100b00a6115900a609480c8226a0254123500a8400000000100b2e801031101c100b00a6115900a609480c8226a0054123502a8400000000035005a0028612512c283007185924a6125124a602860958095805a00000000003500b401032025134283007005934a60a412c8402860158094805a00000000010c02b001032025114281007201924260a410c8402860158094805a00000000005a00b401032225114283007205914a62a410c8402860158094805a00000000002070b401032025134281007005914a60a410c8402862158294825a0000000000a840d083032125125281207205904a60a410c8412862158094805a00000000010322d081032125105281207005904a62a412c8412860158294805a00000000005a009481032225105283207205914a62a410c8412860158094805a00000000005280c841032325105282207105904a62a410c8422861158094805a00000000000b20c841032125105280207304904a62a412c0402861158294805a00000000010322c841032125105280207105904a62a412c8402861158294805a000000000044208491032221105280207005930a40a410c8412860158290815a000000000020708491032025125280207005914a60a410c8412862158294835a000000000190824422032121105282207005910a40a410c8422860158190805a000000000180924422032121105280207005910a40a410c8422860158190825a00000000005a00a84142a2a5115282207305904a62a5104a60a841158095005a00000000000340a84142a0a5115280207105904a62a4124820a843148095005a000000000100b2a84142a0a5115280207105904a60a5104a62a841158295025a00000000002070a84142a0a5135280207105904a60a5104a60a843158295025a00000000000340286042a0a5115280207105904a62a4124820a843148195005a0000000000a050286242a0a5135280207105904a60a5104a60a843158195025a000000000161028a4140a284121280207105904a6125120a60a841158095005a000000000041408a4140a2a4105280207105904a6125120a20a843148095005a000000000095008a4340a0a5105282207105924a6125124a60a841158095005a000000000150828a4140a2a5105282207105904a6125104a62a841158095005a0000000000a8408a4340a0a5125280207305904a6125104a60a843158095005a000000000120328a4140a0a5125280207105904a6125104a60a841158295025a000000000140a2230042a2a5115080207005904a6184114862a840158295005a00000000018842230242a0a5115080207205904a6184114860a842158095005a00000000018412230242a0a5115080207005924a6184114860a840158095025a00000000002300230042a0a5135080207005904a6384134860a840158095005a0000000000a840d40302a121325281207205910a60a5104a40a8421580d4005a00000000000590d40102a121305281207005930a60a5124a42a8401580d4025a0000000000a840950302a021325281207205910a60a5114a40a8421580d4005a000000000102a2950102a021305281207005910a62a5114a42a8401582d4005a0000000000a050950302a021325281207005910a60a5114a40a8421580d4025a00000000014052950102a221205281207005910a60a5114a40a8421580d4021a00000000002130950102a021325281207005910a60a5134a40a8401582d4025a0000000000d400a90302a221315282207104920a60a5114240a8401580d4005a00000000009500a90302a021315282207104920a60a5134240a8401580d4005a00000000001580a90102a021315282207104920a60a5134242a8401580d4005a00000000002920a90102a021335280207304900a60a5134240a8401582d4005a00000000014242a90102a221315280207104900a62a5114240a8421580d4005a00000000001380a90102a021315282207104900a62a4134042a8401580d4005a00000000000b20a90102a021315280207304900a62a4134040a8401582d4005a0000000000a050a90302a021335280207104900a60a5114240a8421580d4025a0000000000a9009a034490a9025281207344908a6125124260a860158015809a000000000042609a014492a9005281207144908a6325104260a862158215809a00000000014222a8414432a9015280207144908a42251042602861158291809a00000000001580a9014430a9015282207144928a40251342622860158091809a0000000000a18042c24431a9025200207044908a41251242630821150091809a0000000001150242c04431a9005282207044928a41251242612821150091809a0000000000918042c24431a9005282207044908a41251242632821150091809a0000000000158042c04431a9005282207044928a41251242632821150091809a0000000000522042c04433a9005282205044908a43251042612821150281809a0000000000a50092834070a9025281207044920a61251242612860958095809a0000000001290292814070a9025281207244900a61251242612860958095809a0000000000990052824071a9005283207244900a61251242612860958095809a00000000009a0052824071a9005283207244900a63251042612860958095809a00000000012c0280c15c00a30250c0a03281928260449048612a21251015801a4000000001130280c15c00a30050c2a03081908262449248612a21251015801a40000000012c0282615c00a30250c0a03281928261449048602a21251115801a4000000000130082615c00a30050c2a03081908263449248602a21251115801a400000000050c082615c02a30050c2a03081908261449048622a23251115801a4000000001250280d15c00a30250c0a03081928260449248612a21250015811a00000000012c0280d15c00a30250c0a03281928260449048612a21250015811a00000000011a0280d15c00a30050c2a03281908262449048612a21250015811a00000000001a4080d15c00a30050c2a03281908262449048612a23250015811a0000000000838080d35c00a30050c0a03081908262441248632821250015811a0000000000138080d15c00a30050c2a03081908262441248632821250015811a0000000000251080d15c00a30250c0a03081928260449248612a21250015831a0000000000a03080d35c00a30250c0a03081908260449048612a21250215831a0000000001250240d05c01a30250c0a03081928260449248612a21250015811a0000000000918040d24c01a30050c2203081908260449248632a21250015811a00000000012c0240d05c01a30250c0a03281928260449048612a21250015811a0000000000682040d05c03830210c0a03281908260449048612a21250215811a00000000001a4040d05c01a30050c2a03281908262449048612a23250015811a0000000000826040d25c01a30050c0a03081908262449048612a23250215811a0000000000807040d25c01a30050c0a03081908260449048612a23250215831a00000000002c0054805841a30250c1a03281930260449048612a20a51015801a400000000111822c005840a30150c2a03181910260449248622a20a51015801a40000000001580a3015840a30150c2a03085920a61449348622a20a51015801a40000000002c00a3015840a30350c0a03281920261449148602a20a51015801a400000000080c0a3035800a30150c0a03085900a61449148622a22251015801a4000000000a030a3035840a30350c0a03085900a61449148602a20a51215821a4000000000548083815842a30050c2a03085920a61441148632820a51015801a4000000001380283815840a30240c2803285900a61441148612820a51015801a4000000001282283815840a30250c0a03285900a61441148612820a51215801a4000000001441283815842a30050c0a03085920a61441148612820a51015821a4000000001241283815840a30250c0a03085920a61441148612820a51015821a4000000000a300ac0350c0a30350c0a0310191026244924860aa20a51015801a40000000011242ac0150c0a30150c2a0310191026244904860aa22a51015801a400000000020c0ac0150c0a3035000a03101910260449048628a22851015801a400000000121128c0150c0a30250c0a0310191026044924860aa20a51015821a40000000010192ac0150c0a30150c0a0310191026044924862aa20a51015821a40000000000590ac0150c0a30150c0a0310193026044924862aa20a51015821a40000000014032a30150c2a30150c0a03005900a6144914860aa20a51215821a4000000000a030a30350c0a30350c0a03005900a6144914860aa20a51215821a400000000015801a4050c0a30050c3a03105920a6144924862aa21a51015801a400000000050c0059050c2a30050c2a03005910a6044914863aa22a51015811a40000000005840c0c11303230050c2a03205900a60c490c8612a23251015801a4000000000a410c0c31301230250c0a03005920a60c490c8612a21251015821a4000000000a030c0c31301230250c0a03005900a60c490c8612a21251215821a400000000090c00a62603090c090c2603105900a6105900a626a23651195809a400000000104a2e10104a11831183066406582981011910a628a401192e1006640000000008a40e10304a11831183066426580981211910a608a421190e10066400000000190120d0204a018301832664160819010119102608a401190e102664

def data15 : ℕ := 0x2aa655592aa655592aa655592aa655592aa655592aa62aa6555955592aa60000002715592aa615592aa615592aa615592aa655582aa62aa6555855586a800000000715592aa615592aa615592aa615592aa615592aa62aa6555855586aa00000000315592aa615592aa615592aa615592aa615592aa62aa6155955586aa40000000f15592aa615592aa615592aa615592aa615592aa66aa0555055506aa000003540401b4aa615594aa615594aa615594aa615592aa42aa4155935402aa40000010d001b0aa615590aa615594aa215590aa615592aa46aa0545035406aa000000145001b0aa615590aa615594aa215594aa215592aa42aa4541835406aa0000020435098202705590aa605590aa625414aa415582a262a26155855185a80000015501aa0600f25594aa625594aa625594aa625594aa61aa0155015501aa0000000391aa0200f25590aa625590aa625590aa665404a865a80155015505a800000201b5aa0200f25590aa625590aa625590aa625594aa45aa0155055405aa00000204b50b0200f05590aa605590aa625494aa425492a065aa0155055105aa0000030c04033400f05590aa605590aa645194a2625482a841aa0155035403a8000000c28014c001b428642860d5922a20d5922a2415112a472802c111d4012a400000468014c001b02a642860d5922a20d596282491112a472802c111d4012a400000461014c001b02a642860d5922a20d596282491812a432a02c111d40528400000071004d001b02a602a60d5902a60d5962824d08528432a02d101d40728000001d001d006054600b62a6055962a6055912a2055912a20aa415090d500aa4000005061d002054200b62a0055962a0055912a2055912a20aa4500948500aa40000099015202854500b228605596206444912a2205952220aa415090d500aa40000340949304854300b42a605592286055912a2244932824aa415090d504aa4000009c009300854700b02a60559620644195222244932820aa415090d500aa40000118109304854300b02a605596206445812a2244932820aa415090d504a240000112109304854300b02a605596286055912a2644832820aa415090d504a8400000d8001310854500b422605596206405912a2244832820aa415090d502a84000009c001310854500b02a60559620644195222244832820aa415090d502a840000009801310854100b02a605592286454112a2244872024a2415090d502a84000020c840310854100b02a6055902a645115222254832824a2415090d502a840000201a40450854100b02a6055902a6055932a2055952a04aa435084d402aa000002c1051602814500b42a60559228605592286241952a20aa415490d500aa4000014c011606814100b42260559228641196206241912a20aa415490d500aa4000010c110686814100b02a6055902a645186206251112a22a8415490d504a2400002d4050072d40501b52a6055952a6055952a605590aa40aa425582d402aa00000015411882864101b02a6055962222451528215194aa02a2454090d400aa4000020075c002145201b22a6055912a2055912a205590aa40aa454184d405aa0000020c85c202145201b2286055912a24511522221590aa44a2414180d401aa0000020075c202145201b2286055912a2055912a221590aa40aa454184d405aa00000059004680145001b6206055952224049328221114a242a8414180d401aa00000048104680145001b6206055912a24158328221110aa42a8414180d405a200000219040680145001b02a6055952224449328225114a242a8414180d401aa00000018800680145001b02a6055952224451328225110aa46a0414180d401aa00000248148640145201b4226055912a24158328225190aa40aa434180d405a20000020c844210145001b2286055912a24511522221580aa44a2414180d403a80000000c804290145001b2286055912a24511522221500aa46a0414180d403a800000049104290145001b6206055912a2414812a221504a242a8414180d407a00000004c104290145001b6206055912a24118522221500aa42a8414180d407a00000025085054280b16a04807095942a6095922a2095922a252a42508155016a00000280b5460280b56a02807095902a609592286291902a652a40558555056a0000021905460280b16a0280709594226484922862919422612a40558155016a00000100b11606e0010981007115922860941228620190a264a240558455046a00000100711606e0010981007115922860941228620190a260a264558455846a00000201350602e0010981007115902a60941228621194a240a260558454846a00000110310686e0010981007115942a40941228621110a262a060558445846a00000101310686e0010981007115902a60941228621114a242a060558454846a00000100710686e0010981007115902a60941228621110a262a064558455846a00000104304684e2010983007115902a60941628431110a262a060558451846a000000c60194126a060985007115922a61941628651190a260a260558055826a00000008b194126a024981807115922a6594022a611590a264a2405584550662000000528100b26a00498580711594286194102a650510a266a040558255026a000000a601288256044981807611112862941508650190a2628260558055806a000000922108a256044981807015952842941128650190a262a240558645006a000002805508a256044981807015912862941128610190a262a244558255046a0000012881b00646024981807605120a64941128611190a2648260558055806a0000010981b00646024981807205920a64941128611194a264a260558055806a00000108a1b00646024981807205920a64941128611190a264a240558455006a00000100b1b00646024981807205920a60941128611190a264a240558455046a00000208a5700286214982807205920a64941128411190a264a240558551006a0000029415680286254982807215942a62941528411190a260a260558151846a0000030904468486214982807015902a64941328431114a262a060558151806a000003680404b486214984807415902a64941328411190a262a240558351026a0000010c41940601324880807015922a649116222015912a40a264518154816a00000108c1940601324880807015922a6495122a6015912a44a224550154816a000002412508c281314884805015902a6295102a6015952a42a222550514816a000002083500c281314880807015902a6495002a6015912a42a22255055485620000028075488281354882807015902a6295102a6015912a42a264558554856a0000028605488281354882807015902a629514286411912a42a260558154816a00000300c4492481314882805015902a6294102a6015932244a224550314816a0000030604492481314882805015902a629414286411932240a260558314816a000003104409a481314880807015942a2294102a6015932242a244458354016a000002920409a08135488080701594286294102a6405932242a240558354016a0000029115460281354882807015942a609512286211952a40a260558154856a0000028075460281354882807015902a609512286211912a40a264558554856a000002b005460281354882807405940a609512286211912a40a260558154816a000002844408b081354880807015902a6295042a2015912a42a2445183540362000001488008b481314884807015902a6695002a6015912a46a2405583540362000002860408b081354880807015902a629504286411912a42a24055835403620000028075488280754882807015902a6295102a6015902a62a265558555856a00000048c108a280514884803015902a6695102a6015902a66a205150255016a0000028075430280754882807015902a6095102a6214922860a265558555856a0000008131430280754882807015902a6095102a6214962840a261558554856a00000001b1430280714882807015902a6095102a6214962844a241558554056a00000284450892a1054880807114902a6295042a2015910a62a264518055826200000286050892a1054880807114902a629504286411910a62a2605580558262000002920500b2a105488080711494286095102a6405910a62a240558255026a000002b0054c02830540c2803405940a621192226114912860aa20951055806a400000f0014c02830500c6003405940a621192226114912860aa20951055806a4000028c0540c2830540c2803015902a641194226114912862aa22951055806a40000140c140c6830140c6803015902a6015902a6114912866aa26951055806a40000240c5803240c240c5803015902a6015902a6015902a65aa25951255826a400002a4051122c0950161350440b24a4015944a601592ca012a409492a4012a40000221451022c0910161350440b24a4015904a601594ca012a449492a4012a40000224451122c0910161350440b24a4015944a201592ca012a449092a4012a400000c2813202c0950165350240b2486015904a660510ca0528409490b4012a40000292052142c0950161350240b4486015904a640592ca012a429490b4012a400002b4050162c0950161350440b44a6015944a601592ca012a429492b4012a40000084a1244280a54050b50240b04a6015964a0015904a652a4291853100aa0000033004c48481a30052310440b44a6015920a6015914a432a4095813400aa0000014280c48481230056310040b04a6015920a6415114a46284095813400aa00000022c0c48081a30052310440304a6015920a6415114a47080495013400aa00000280a4254081a54050b50240b04a6015924a2015934a052a4290853400aa0000014050254481a14054b50240b04a6015924a2015934a012a4690813404aa0000022145460281a14052b10440b04a601592086211954a012a4494813400aa0000028284017081a54050b50040b04a6015904a6415134a05284294833402aa0000024284017081a14054b50040b04a6015904a6415134a05284294833402aa0000012441149683014070b50440b24a6015964a21149148622a449180b502aa0000018821149623044050b50140b24a6415924a61149148622a4095843502aa0000000e211492a3014070b50140b24a6411964045109148622a409584b102aa000003500404b4a3014074a50140b40a6015924a41149148622a409582b102aa00000241850432a3014074b40140b04a6015924a41149508642a409582b102aa000001304104b683014070b50440b44a2015924a41149148622a448582b102aa00000291850452a3054070b50140b44a6015924a21149548642a429180b502aa00000210a50452a3014070b50140b44a4015924a21149148642a429184a502aa00000201a50452a3014070b50140b04a6015924a21149548442a429184b402aa00000003110452a3014070b50140b04a6015924a25148548602a429180b506a8000002a805428288254052b50440b04a6515904a6215104a62284095813500aa000000a900419082a54052b40440b04a6414904a6115160263284095813502aa00000340b4b504aa4340b4b50340b24a6115924a6115924a64aa411594b504aa4000006030b500aa4340b4950700824a6115924a6115924a60aa41159495048a40000095803510aa454030b50340a64a6115964a6115964a642a411590b5028a40000013800550aa4140b0b50140b4486115924a2504164824a8431080b502aa00000012900550aa4140b0b50140b4486115924a2505024a24a8431080b506a800000025214a22a14140b2b50540904a6215944a4215954a00aa4114969000aa400002a1454a22a14540b2b50540b04a6215904a6215954a20aa451492b500aa400000252140b2a14140b2b50540904a6015944a4015954a02aa4114969002aa400002a60540b2a14540b2b50540b04a601594486411914a22aa411492b502aa400002a14540b2a14540b2b50540b04a6015904a6015954a22aa451492b502aa40000006611602a14140b0b50140b248601596480601914a20aa451094b100aa40000298052602814540b0b50240b442640592486211914a20aa411490b500aa40000126012606814140b0b50640b04a601596486611914a20aa411490b500aa40000003312602814140b0b50240b04a601592486610854800aa411494b404a84000031094a604a14340b0b50340b44a601592486211914a24aa411490b504aa4000031804a604a14340b0b50340b442640592486211914a20aa411490b500aa40000138010626814140b0b50440b442640592484211914a20aa411492b100aa40000021610622a14140b0b50540904a601592484211954a00aa4514969000aa4000030604a144a14340b0b50340b04a601594486411934a20aa431490b500aa40000286042030a14540b0b50340804a601594486411914a20aa41149295028a40000340842034a14140b4b50340804a6015904a6015914a24aa41149295028a40000281442030a14540b0b50340804a6015904a6015954a20aa45149295028a40000314844074a14140b2b50140b44a6015944a6015914a24aa431482b502aa00000302844074a14140b2b50140b04a6015904a6415114a24a8431482b502aa000000a44104a2805540a0b50440b04a6015964a0015904a62aa451182b1012a000000ac0104a2805540a0b50440b04a641196424015904a62aa411582b1012a000002a10410c0f005068101c500b30a201590886091144a22e802441035002a400003090410c4f001068101c100b30a241490886091144222e802441035002a40000042a011c0f0010685014100b30a201590886491124a26a802441435002a400000468010e0f0010685014100b30a001594886491104a26a802441225002a400002811410e0f005068101c100b30a001590886091144a22e802441225042a400001e001e0061886068601c600b102610510886091104a21e000541035002a40000203250c02b001032025114281007201924264a414c8402860158494805a00000280950c02b005032025114281007201924260a410c8442860158094845a000002380580924422032121144284007405910a40a410c8422860158190825a000000429180924422032521005280207005910a44a400c846286015819086180000025a0500b2a84142a4a5115284207505904a64a5104a62a841158295025a000000988100b2a8454220a5115284207505104a60a5104a662041158295025a000002130500b2a84142a0a5115284207105904a64a4144862a841158295025a000000207140a2230042a2a5155080207005904a6184114862a844158695045a00000223058842230242a0a5155080207205904a6584154860a842158095005a0000030824a18442c24431a9025200207444908a41251242630821150491809a0000002070a18042c24431a9065200207044908a41251242630825150491849a0000024495290292814074a9025281207244940a61251242652860958095849a0000022c05130280c15c00a30450c2a03481948262449248612a21251015801a4000014411130680c15c04a30050c2a03081948262449248612a21251015841a40000211852c0282615c00a30250c4a03281928261449448642a21251115801a40000213052c0282615c00a30250c4a03281928265449448602a21251115801a400000819050c082655c02a30050c2a03081908261449448662a23251115841a40000340242c0480d15c04a30250c0a03281928260449048612a21250415811a00000088c12c0280d55400a30250c0a03601128260449048652225250015811a00000212452c0280d15c00a30250c4a03281928264449048612a25250015811a00000240341a4080d15c04a30050c2a03281908262449048612a23250415851a0000008260918040d64c01a30050c2203081908264449248632a25250415811a000003500420c4ac0150c4a3035004a03101910260449048628a22851015801a400002830420c0ac0550c0a3035000a03101910264449448628a22851015801a40000102610196ac0150c0a30150c0a0310191026444924862aa24a51415821a4000028a4504a2e10504a11831183066446582981411910a628a441192e100664

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r1x0 : RangeOK 1 data1 1 data2 0 1 :=
  rows [0x400100010040] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r2x0 : RangeOK 2 data2 1 data3 0 1 :=
  rows [0x40801000100000000000000010041] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r3x0 : RangeOK 3 data3 2 data4 0 1 :=
  rows [0x213000c000c000000000000c0840100040080] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r4x0 : RangeOK 4 data4 3 data5 0 2 :=
  rows [0x10c8400100010040,
    0x4321000c000c000000000010c840050006000000000000230100000000000031200082] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r5x0 : RangeOK 5 data5 4 data6 0 3 :=
  rows [0x150c8400100010040,
    0x150c840030003000000000003401200000000000120340042,
    0xd5004803000300000000005432100140018000000000150c84007001900000000000342100000000000040213000000000004312000c3] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r6x0 : RangeOK 6 data6 6 data7 0 4 :=
  rows [0x1950c8400100010040,
    0x654321000c000c000000001950c84005000600000000005423010081,
    0x365401200c000c000000001950c84007000600000000004532100000000000534210000000000054021300000000005431200084,
    0x6543210024000c0000000019148c040b00190000000000543120000000000053421000000000004523010083] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r7x0 : RangeOK 7 data7 10 data8 0 6 :=
  rows [0x1d950c8400100010040,
    0x7654321000c000c000000015d8d004805000600000000065423010081,
    0x1d58d004805000300000000056340120041,
    0x3765401200c000c00000001d950c840070006000000000564321000000000064532100000000006534210000000000654021300000000065431200085,
    0x1d950c840090003000000007654321002c013000000001d950c8400d00580000000006452301000000000653421000c2,
    0x76540213044000c000000019509cc040d000b000000007654321003c009800000001d950c840130059000000000456321000000000065342100000000006540213000000000624351000000000065431200105] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r8x0 : RangeOK 8 data8 16 data9 0 8 :=
  rows [0x21d950c8400100010040,
    0x87654321000c000c000000161d8d004807000600000000765423010081,
    0x876543210014000c00000021d950c8400700060080,
    0x38765401200c000c00000021d950c8400900060000000067543210000000007564321000000000764532100000000076534210000000007654021300000000765431200086,
    0x21d950c8400b00030040,
    0x57261834003c001c00000020804d1d580d00190000000076452301000000001320465700000000457621030083,
    0x572863104034002c0000000e1891d4400f000e000000085074312604c006400000021d950c8401100640000000076243510000000005074312600000000765342100103,
    0x21d950084c170003000000008741536204c002c00000021d950c84015002600000000675432100000000074563210000000007653421000000000765402130000000076243510000000007654312000c6] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r8x8 : RangeOK 8 data8 16 data9 8 10 :=
  rows [0x21d950c84019000a0000000028317645034021400000014211c8d841300a400000000745632100000000076503214000000007624351000c3,
    0x21d950c8401b00030000000876543210074001c000000219d148c041f00590000000076540213000000007654312000000000765342100000000074563210000000006745230100c5] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r9x0 : RangeOK 9 data9 30 data10 0 8 :=
  rows [0x426c912ae00010040,
    0x9876543210004000c000001661d8d004805000600000008765423010081,
    0x25e158d004803000300000007856340120041,
    0x897654321000c000c00000261d950c8400500060080,
    0x3987654012004000c00000261d950c84007000600000007865432100000000867543210000000087564321000000008764532100000000876534210000000087654021300000008765431200087,
    0x261d950c8400900030040,
    0x6124d9d4811000b000000298653471005c00340000026151d8c0480b0019000000987654321003c016000000261d950c8400d0064000000895476301205c01c000000065098e15c01300b00000000176543280000000085476301201c2,
    0x48765932100540058000002481c51960c17001900000098765432100440130000002540e11885c130064000000086754012300000002071465830102] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r9x8 : RangeOK 9 data9 30 data10 8 16 :=
  rows [0x659342807104c0034000001e61950c8400d004c0000009876543210064016000000261d950c8401b01830000000816543270000000078645230100000008765342100103,
    0x81493675202c002c000001e45950ca0017000e00000098765432100740064000001e61950c8400f004c000000987654321007c016000000225d950c84019006400000007865432100000000816543270000000087624351000000008765342100184,
    0x261d950084c230003000000098741536207c002c00000261d950c840210026000000078654321000000008675432100000000874563210000000087653421000000008765402130000000876243510000000087654312000c7,
    0x261d950c84025000a000000029831764503c041400000142611c8d841f0124000000086754321000000008745632100000000876503214000000087624351000c4,
    0x261d950c84027000a0040,
    0x98765432100a4000c00000261d950c8402b010c00000008745632100000000876534210000000085674321000000008762435100084,
    0x2409850dd6031000700000009624173850bc002c00000261d950c8402d002a000000087456321000000008765342100000000876543120000000002614375800c4,
    0x261d950084c39000300000098765402130dc001c00000261d950c84033000b00000098765432100d4029800000261d950c8403b015900000006785432100000000874563210000000087653421000000008765402130000000856743210000000087624351000000008765431200147] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r10x0 : RangeOK 10 data10 53 data11 0 8 :=
  rows [0x1508da69e00006a864d34f0000600000098765423010081,
    0x18dd6681200006c6f2950a000060080,
    0x18de1269400006c680f4b1200060080,
    0x10c296259c0006608eb34d00006000000897654321000000097865432100000009867543210000000987564321000000098764532100000009876534210000000987654021300000098765431200088,
    0xed12494a600030040,
    0x22a4084d95d00b000b000002a95386401705c003400001e865950ca0009000e0000089a0213657400c006400002a244c0991d401004c000000917654328000000089130264750142,
    0x71a9645230802c003400002a61d950c84003004c00000a98765432100140160000022a551d8c048190070000001a94263857004402c0000016680e11885c1300d0000000917654328000000089764523010182,
    0x16a5c858e01009000b000002a98653471006c0034000026a151d8c04801001900000a987654321001c0160000026a1d950c840050064000008a95476301206c01c0000006a5098e15c00f00b000000089765432100000009176543280000000985476301201c3] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r10x8 : RangeOK 10 data10 53 data11 8 16 :=
  rows [0x285e0c0992540b001900000a9876543210024013000002a61d950c8400d00e00000009503846217000000178302649500c2,
    0x16a19d2440c815001600000a927014385604c0064000026940e11885c0b004c00000a9876543210044019000002a61d950c8400f010c00000092701438560141,
    0x292560840d9c150058000000135746908200000049851267030042,
    0x2a61d950c840170019000001a783026495024013000002a61d950c8401b0058000009a50384621704c019000002a61d950c840190091000001a93642570802c0380000012a560840d9c150130000000950384621701c1,
    0x1a964d0a01c40f000d000000a91384625704c003800001ea61950c84005004c00000a987654321007c016000002a61d950c8401d0064000000789654321000000098165432700000009076543218000000987653421000000098762435100145,
    0x29610a5c58c023000d0000078923a64510114016400002915ce2580482100a600000045738960120000009876243510000000981654327000000098765342100000009786452301000000548279610300c6,
    0x16a5ca18c41001000b000007a91654328005c003800002a2541d0c498250019000000987624351000000097865432100000008950743126000000987653421000c4,
    0xa814936752004002c00001ea45950ca001b000e000009a876543210094006400001ea61950c84007004c00000a987654321009c0160000022a5d950c8401f0064000000897654321000000097865432100000009816543270000000987624351000000098765342100185] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r10x16 : RangeOK 10 data10 53 data11 16 24 :=
  rows [0x2a61d950084c2b0003000000a98741536209c002c00002a61d950c8402900260000008976543210000000978654321000000098675432100000009874563210000000987653421000000098765402130000009876243510000000987654312000c8,
    0x2a61d950c8402d000a0000002a9831764501c08140000142a611c8d842702240000009786543210000000986754321000000098745632100000009876503214000000987624351000c5,
    0x2a61d950c8402f000a0040,
    0x10f340ac84000a0040,
    0x2a61d950c8403100030040,
    0x2a259d1440c833000700000a98765432100d4043000002a259d1440c837013000000098674523010000009874563210000000897654012300c3,
    0x2a25d890144c3b000700000a98765432100e4002c00002a61d950c8403d003400000038567491200000009874563210000000092674815300c3,
    0xa962417385104002c000026805890dd60330029000008a3561407290e400a800002814ca05d9243f0128000002310a957648114081c00002a61d950c840430213000000987654312000000005328176490182] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r10x24 : RangeOK 10 data10 53 data11 24 30 :=
  rows [0x8a2370516490cc00a40000228d58501ca43b002a000009a8765432100fc04a000002a61d950c8404701a0000004538a096712084081c000002a58905ce1445020b000000087654321900000098765431200000009874563210000000987653421000000098567432100185,
    0x2a61d950084c4b000700000a9876543210124002c00002a61d950084c4f001500000a987654321013408500000261da9148c0445025400000a98765432101440a9000002a61d950c8405303500000009678543210000000987456321000000098765402130000009856743210000000987624351001c5,
    0x2a61d950084c5b000300000a9876540213164001c00002a61d950c84055000b00000986745a3210144006c00002a61d950c8405700a6000000897654321000000096785432100000009874563210000000987653421000000098765402130000009856743210000000987624351000000098765431200148,
    0x26a1d950c8404b000b00000a382614975017c003800002a61d950c8405d00230000009678543210000000987456321000000098765032140000009876543120000000382614975000c5,
    0xa98765432101840028000026a1d941048c630205000000967854321000000098745632100000009876503214000000985674321000000098762435100085,
    0xa9876543210194000c00002a61d950c8406700070000097856243a1014c003c00002a259d148c046901590000009876543120000000987654021300000098765342100000009874563210000000967854321000000089674523010106] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r11x0 : RangeOK 11 data11 110 data12 0 8 :=
  rows [0x2a06dd4248001702a0f5724000d9705ba481000740d3ac958000660542ac9e4009902a1564f2005881a95b270003240d4ad938001c20542ac9e401a10352b64e000e000000a78965432100000089a7654321000000a91765432800283,
    0x29ec065610001b4f621092a004c81ba59270002c000045d4aa3b180902a00e1036eb254000d000000798a654321000000a917654328000000a89764523010143,
    0x1034e1652a000da81b59270000740d5ac9380013206ac165c800b000017530eca86420008032000045d4aa3b180902e00e000003734846cb00e04805840d582bc90034000016ea40d2099c40f00e00000089a7654321000000a917654328000000a08765432190243,
    0x4c0dbd0290002e0541eae48001b02e5360b4001981509b27a002c40cd02db90019205ca6c16800e103340b6e400b0000009a87654321000000a897654321000000a917654328000000a985476301201c4,
    0x2a5e02d0540033520af6830004cb1508a297002c54bc02a58801900002ae61d950c8400500e000000a95038462170141,
    0x172f00a942004cb1875a290002c505ca41b8801900002ea61d950c8400300d000000b1a56274389014038000026ae1d950c84007010c0180,
    0x2ea61d950c84005004c00000a1056723498000001a9364257080042,
    0x5ba86749103204400580002ae49c050e1580f001997ab45601002600004dd281c2310b81200c92f560c82a010c00000a92701438560141] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r11x8 : RangeOK 11 data11 110 data12 8 16 :=
  rows [0xeea1a49c05501300160000ba987654321001c01300002ea61d950c8400b00580000ba987654321002401900001eea1a48c0550130130000009a5038462170141,
    0xba98765432100340066854224adc009942a11256e00580000ab987654321002c019000026e881c51960c0301090000ba987654321003c04300001eea1a4c8411413013001c0,
    0xba789632540104c02440002ea61d950c84011010300000a987645230100000a413629758000000a78962345100083,
    0x2949c6e2580033230eb6540004c0000ab9876543210054024400026ea1d950c8400d010c000009a2701438560101,
    0xba987654321005400640002ea61d950c84017005800001a9b6342807501c03800000eade09465900130130000009a5308471260101,
    0x1230eb4560001991508b2a7002648a84595380162461d6ca8000c800015730eca864200b8048c8d402bd90038000012ea560840d9c11013000000a950384621701c1,
    0x156326904cea07800680003dd4c32a19080020098e3360b504005800000a789654321000000a9816543270000009a78645230100000a987653421000c4,
    0xe3341704a000d971b582a0000738cd02dc100131c66816e0800b0e3340b7040064000009a87654321000000a789654321000000a981654327000000a907654321800000a987653421000000a98762435100146] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r11x16 : RangeOK 11 data11 110 data12 16 24 :=
  rows [0x2ea5e19148c041f000d0000ba987654321006c010c0002ea5e19148c0421004500007b98a026415317c01640001eca18669410c6700870000ba987654321007402980002ea61d950c84019018300000a987624351000000a9076543218000009a87654321000000a687954321000000a987653421000000a981654327000000a978645230101c7,
    0xb6910a45238708c010c0002a2cca5d914402b0281000006901a5432780081,
    0xa53174ce2000b871b5a290000738c2d581480065c628ae5400098e314572a000580000089a7654321000000a978654321000000a981654327000000a587694321000000a987624351000000a98765342100146,
    0x21c6e6809400170e36b4520000e71892ab50000cb8a84594d00131c4822d66800b0e3140b7240064000009a87654321000000a897654321000000a978654321000000a981654327000000a987624351000000a98765342100186,
    0x2185b4d3c0000d902de8e2400166090d56f20026000009a87654321000000a897654321000000a978654321000000a986754321000000a987456321000000a987653421000000a987654021300000a987624351000000a987654312000c9,
    0x20341dcbd00029902de68e0080a8074d36f0042400000a897654321000000a978654321000000a986754321000000a987456321000000a987650321400000a987624351000c6,
    0x80d0f5672000a0040,
    0x80d2f6714000a0040] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r11x24 : RangeOK 11 data11 110 data12 24 32 :=
  rows [0x1315648ea600030040,
    0x17530eca86420128003dd4c2b0ba000340002ea61d950c84029010c0000ba987654321009c080c0002ea61d950c8402b040a0140,
    0xab896745103209c001c0002ae61d950c84029000d0000ba98765432100b4043000022ea59c0550c83301300000ba98765432100bc180c0002ae61d950c84037063000000a986745230100000a98745632100182,
    0xba98765432100c404c00002e269d840c9503302030000ba98765432100d40b000002ea61d950c84037050c0000ba98674523010e415200002ea61d950c8403b05c00000089a670123450181,
    0xba89762405130fc001c0002ea61d950c8403d000b0000a0b96241738512404a00001d900eea4609437078000000a89762405130101,
    0xba9876543210104001c0002ae61d950c8403f000b0000ba987654321010c00a80002ae61d950c84045003400000a987456321000000a90261437580102,
    0x2ea25d890144c450007000009a876534120000000492678a5130042,
    0x9ba01624375809400a400022e8d58501ca43f002a0000ba987654321011c04a000026e04dc1499283d0190a0b94236100d0000005aa39cc310d09605214172846c2038000000a9876543120000000987654321a00000a987456321001c3] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r11x32 : RangeOK 11 data11 110 data12 32 40 :=
  rows [0x2ea61d950c8404901900000b0547398621a12c06800002ea61d950c8404d04070000189a265037b413c102c0002ea61d950c84051044900000a9876543120000000547398621a0142,
    0xb476980a3125154003400002ea5851d4e0839001b00005ba78241936013c00ac0002dd8aa54060d053005900000189742605a30000067489310a52000000a9624713850103,
    0xb28976140a53164002c0002ca25d850294c5b002700005ba78241936013400ac0002ea61d950c8405d00320000ba987654321015c016400014dd205a42e885301380000ba987654321019c05600002ca25d850294c63019000004502137a8b960dc06c00002ca25d850294c5f02070000ba98765432101840a18000020a51d96acc48703500000ba98765432101940e0000026ea159cd08405103900000059876a4321000000a987456321000000a98765431200000028976140a530384,
    0x15216846c2002900008ba35614072910c00aa42ad08d840251215664c8201a000000a9876543120000009a87654321000000a087654321900000a987456321000000a987653421000000a98567432100106,
    0x2ae61d950084c6b00070000ba98765432101a4002c00026ea1d941048c81001500009ba8765041232fc08140000296c8c619e50610614000009a87654321000000a967854321000000a987456321000000a985674321000000a987624351000000a98765402130146,
    0xba98765432101ac002c0002ea61d950c84071000e0000ab98765432101fc00700002ea61d950c8406d00230000ab98765042132ec08300002ae61d950084c7302140000a9b8765031242fc100c0002ea61d950c8406f04210000236b0a48791514c18c00002a42d89054e1c6706a000000a967854321000000a987456321000000a98567432100283,
    0x2ea61d950c8407300070000ab987654021320c00540002ea61d950c8407500160000ba98765432101dc08500002ea59e150c8407902600000a05b23186794184102c0001d8ae6816050c5304230000ba96785432101ec11800002a619d14c086c3904610000a98b6745230115c12880002a62d9d148c0451056000000a967854321000000a987654021300000a985674321002c3,
    0xb9a876503124204002c0002ea61d950c8407f000e0000ba98765432101f400c40002ea61d950c8408500680000ba987654321020c085000026a19cc92d4403906600000ba987654321021c1a80000260e9950482dc5b0740000009a87650312400000a967854321000000a98567432100203] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r11x40 : RangeOK 11 data11 110 data12 40 48 :=
  rows [0xb81a7350629422c001c00025c2d89068e1467000f0000ba9876543210224005400028261d952c84c87001d0000b81a7350629423402980000ee5e158a900497035000000a985674321000000a987624351000000a987654021300000a987456321000000a96785432100000081a735062940186,
    0x2ce5e158a900493001500008b3a6541709216c005c0002ce5e158a900491001b0000ba9876543210254085000022a59d082c54c6102340000b3978562a40125c0a900002ea61d950c8408f040b00000a967854321000000a987456321000000a987624351000000a985674321000000a9876540213000003978562a40101c6,
    0xba987654321026c001c0002ea61d950c84099000b0000ba987456321027400540002ea61d158c8409f0414000098b76a45230115c1150000206e9cd418a508d04a400000a897654321000000a967854321000000a987456321000000a987654021300000a985674321000000a98762435100186,
    0x2ea61d950084ca700030000ba9876540213294001c0002ea61d950c840a1000b00001ba370586294234006c0002ea61d950c840a300a6000009a87654321000000a897654321000000a967854321000000a987456321000000a987653421000000a987654021300000a985674321000000a987624351000000a98765431200149,
    0x2ae61d950084c9b000b0000b3982614a7502ac00380002ea61d950c840a9002300000a897654321000000a967854321000000a987456321000000a987650321400000a9876543120000003982614a75000c6,
    0xba98765432102b400280002ae61d941048caf040500000a897654321000000a967854321000000a987456321000000a987650321400000a985674321000000a98762435100086,
    0x26ea1d950c8406d000b0000ba98765432102c400380002ea61d950c840b30034000009a87624051300000a967854321000000a9874563210000003a82674015900c4,
    0xab38261497502c4008c00026d2098429d4cbb002900009b382614a7501c408840002ea61d950c840b502a000000a9b6241538719c102c000150ade864e01819040e000003987654a21000000a967854321000000a987456321000000a987650321400000a987654312000000a98567432100186] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r11x48 : RangeOK 11 data11 110 data12 48 53 :=
  rows [0x2ea61d950c840b7000a0040,
    0xb9a8765341202ec00380002e6a1d94d0480bf001a0000ba98765432102f408500002e6a1d94d0480b9022100000a967854321000000a987054321600000a9856743210000009a8765341200104,
    0xba9876543210304000c0002ea61d950c840c3040c00000a987653421000000a987456321000000a967854321000000a89674523010084,
    0x2ea61d950c840c500070000ba987654321031c002c0002ea6159d0c840c9002a0000ba985674321032c10a00002ea6159d0c840cd0438000009287654ba1324412a00002ea61d950c840cf06a000000a967854321000000a987456321000000a987653421000000a987654312000000a789654321000000a985674321001c6,
    0x2ea61d950084cd900030000ba987654021335c001c0002ea61d950c840d3000b0000a8967453b21033c003c0002ea61d950c840d1001b0000ba98765432103540a980002ea61d950c840db055900000a789654321000000a985674321000000a987624351000000a98765431200000089a7654321000000a967854321000000a987456321000000a987653421000000a987654021301c9] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r12x0 : RangeOK 12 data12 201 data13 0 8 :=
  rows [0x1c62832e54001ae13639508004c7098bc41a002c384c5e20d001c241f2e9060016120f97483000d00000b89a765432100000ba91765432800000ab89764523010183,
    0x48560bdc20013242b05ee1000c9412696f9000e00000ab105672349800c1,
    0x480a5645b80132429c6e31000b1034b3816400d00000b89a7645230100c1,
    0x500a5e43c8013282dc6631000b14029790f200640000b9a50384621700c1,
    0x28071ed260002d4029790f2004ca0b7198c4002c500a5e43c801928052f21e402194028f793001300180,
    0x1418e33168004cb1057ca98002c50638cc5a00190001ef2a1a4c841140101300000b9a5038462170101,
    0x28d594e438006546ade32480098a356f1924010c0000ab927014385600c1,
    0x28d63c5c9000668415f2e600098a358f1724005897b10a4c500324bdd0620a804265c16f106802192e0a37948013001c0] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r12x8 : RangeOK 12 data12 201 data13 8 16 :=
  rows [0x298d4ae71001234c487936a01030000ba98764523010000ba41362975800000ba78962345100083,
    0x197530eca86420018051531a95ce20040c0032ae2551d8c04801010c0000ab895476301200c1,
    0x519b2ca87000ca8cd96543801614662f1ca801a0a3365950e01090000b9a8675401230101,
    0xa3365950e0019519b2ca87002c28cc5e39500246066cb294001c122b85714e01300000ba95038462170141,
    0x12d5658a68000da96c24b530021d4b62a15980116a6d89314c00b32d566b884008796ab35c4200534b55926298060c002ea71e19148c040f02450000ba98762435100000ba90765432180000ab98765432100000b9a8765432100000ba68795432100000ba98765342100000ba98165432700000ba97864523010208,
    0x54db126298010c0026eb21d950c8400502810000b9a87654321000006a901b5432780082,
    0xcab457389601201c0036d0f1a2a40001d687930d40004a0000c2136795ab481ec0134002d2a61d970c84011005a43bc986a000330003de54b2c109a0162010e8778d152000a60000ba68795432100000ba98165432700000ba98762435100000ba98765342100000b9a8765432100000ab45738960120206,
    0xc3a981624b5700240038002e619c81328c5519003200003a981624b5700081] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r12x16 : RangeOK 12 data12 201 data13 16 24 :=
  rows [0x32ea61d950c8400b004a000cba98765432100340340001d30618a5682cc930885000cba9876543210044229000280858df26d6107b0911000cba987654321003c26040006312965d82c8c510a050002304a59c6b1781d428440032ea61d950c840130e100000b9a8765432100000ba98762435100000ba90765432180243,
    0xb69c350420140db64920a981600002ea30ca5d914401708430000ba978645230100c1,
    0x2e3291cd94000f5396ac2e8010c0000ab89674510320081,
    0xb8ca473650003e544a3db280036e3291cd94040771588e6ca040a0100,
    0xa9bc561740003d4de0b3aa00036a6f059d5002197358ac2e8040a0100,
    0x19356ac2e8010c0000ab8976540123000098ba765431200042,
    0xa9bc470650003d4de0b02a00036a6f01d054021953780e8c201300000ba98745632100000ba98674523010102,
    0x32ea61d950c840150007000cba987654321005c003c0032ea619d148c041900590008cab96701543206c0cc00021d8072ea548d02903500000ba98745632100000ba98674523010000b9a87654321000007645ab9821030144] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r12x24 : RangeOK 12 data12 201 data13 24 32 :=
  rows [0x197520e6c20130000cab896745103206c300c00031d0962ce86583f0cc00000ab897654012300c1,
    0x2eb20985cc026000197530eca864200e8101dd61840b1008c0002f2a61d950c8401f02c00100,
    0xcb89a7610325407c080c002b2ce5e1590840c9020c00008b9a107632540081,
    0x8561ca3b724930c00740032ea61d950c8402100590002cb13a054687924c04700032ea61d950c8402701300009cb1874536a201d404d00032ea619d148c04250158000b9ac87654321006c0cc0001e680f185214ac7303500004c072a185b3690fc0f000032ea61d950c84023050c0006c531b20a79480c41520000f15865c28ad204305c0000cb89a761032540a4280c0032ea61d950c8402b0ac000009ab8765432100000ba98674523010000b89a670123450383,
    0x32cea0595e508cb001d000c61352b8497a00bc029800246f219d168c0895011c000acb503241968723c04b00032ea61d950c840350130000a650b2394871c15404d000272c611cd69808730138000c61352b8497a00dc05600032ea61d950c8402d01a40007c24a308615b914407400032ea61d950c8403102a2000cba98765432100e40b0000032d51e04da4a87102c1000c61352b8497a00cc0d40001301ca8616cda43d03c0000cba98765432100ec1520000f0595e612ca804105c0000061352b8497a00000b89a76103254000065312ba097840443,
    0x32ea619d148c04410059000cb89a761032540f404700032a62d508c05d8450130000ca98b453210670fc04d00032a62d14c8419c43015800009ab8235467100000ba9867452301000002475896a1b300008ba9016754320144,
    0x545e23cb28001ea2f11e594001753788f0c401280000ba897624051300c1,
    0xa8cb765940003d465bb2ca0002ea6f11e188005553788f0c401280100] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r12x32 : RangeOK 12 data12 201 data13 32 40 :=
  rows [0xb8c63a5490003dc653b2ca0002ee130e95a4006970992cf4600920000ab89762405130000ba98745632100102,
    0xa9b60c2480003d4db061240002ea422f091800555210984d600340000ba98745632100000ba90261437580102,
    0x32128ed5a4000f7210984d4002a0000b89a761032540000b0942658371a0082,
    0x54860b592000a642ac9b050005521562d84801280000ba98765431200000b0987654321a0000ab053281764900c3,
    0x2c2a588f0403216152c478201a00000b0547398621a0081,
    0xba05326c100c800065d4c3b2a190808e0341740a64d82029000c0,
    0x17091e605aac0c3f001b000c4a76980b321513401640032ea61d950c8404900a6000305419c26ab78154068800319e90224ec8544b0251000067a40893b215000065930ba4821700004a76980b32150000ba98765431200000450b9376821a0145,
    0xc054167a9238b15401640032ea61d950c84057015800052470a931b86c0f40688000e099f2552e8404f01c2000c65930ba4812714c0944003226acc915d8045102d0000065930ba4812700007a42b059183600003956814a0b72000089ab32457601000024a71895b0630185] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r12x40 : RangeOK 12 data12 201 data13 40 48 :=
  rows [0xc2450139a6b7817c01640012059ea56c8f007100aa000cba987654321017405600005ea62d950f0805701980000239a765b8c141d406a0003091404e69ade05b0207000c2450139a6b781640944001329da602cc8544b04070000b0547398621a0000ba987654312000002450139a6b780203,
    0x32e814ca05d92465000d0000cba9614753820bc006c00130d5a2ea409c4310027000cba05328176491a400a40032e814ca05d92467002a0009c2417056ab8315c00ac002b08c541da6e1057002dbac53768200190002e140bd4b05a18ae00740017864d41128ae231802c8005e133cd0c28218d6014c000b82641536e8d04980590002e25018b14c5b9220254000b94ec300865362980990000655918c2bb2486e027000178a1446ed0328308103dd629bb410084c001301da6ae0c5482d0245000cba05328176491b41014001719ea04c812e455040d0005c981470a263b2541094002cb19e6861410c7304290004ca76813905b21541114000314c6ca69d1a03b0449000bc189742605a31d4301400059140ef0a629c810c440000ab98765432100000ba05328176490682,
    0xcba98765432101bc00a80032c99e6861410c8d0260000cba98765432101cc25400005830d2ae0a55c3f0990000cb762a95018341d42a100032ea61d950c840710a90000b0261a95c73841442e0000194a05ea702d0c550c840000b762a95018340201,
    0xb7c1598a2000580025659cc300a9381e001e00039264156aec903f801380006254b158b9c2892005600197530eca864203b80195be28d49400164002dea631950c8408f00b20007b826a9304c5118404e0872e681d402b0438f3416a0190000a608947b51c320c406c0000b2cc42a55d9209b02070000c8294765ab313440d40001709024c5aade05f039000042b05137a8c96164264000060e6d9c16b109050b800000b59876a4321000007a98b65432100000ba98765431200000b28976140a530000ba98745632100405,
    0x32ea61d950c8407900290004a80532b17c69124254000061950dc2e728853099000074165c823a90b25428480032ea61d950c8407b0a500004795b280a6c131d42a4000186dc26908f1603d0c120007a05618934c2b15c344000090e61ae9d70045b0d800000ba98765431200000ba98745632100242,
    0x30588c291626dc85000b0000624ac318597b134006c000308e459d2e960810027000c7628ba4539011f400d0001ea60ad430590c71003500010593c4a6827b1cc00e40030588c291626dc7f0059000907ba16238c540ec04e00032ea61d950c840890158000c16230a4589b721c081c002c63281d964d08cb0234000cba987654321020c0a1800172cc40a69d1a02b029200007628ba4539010000ba9874563210000016230a4589b70343,
    0xcba987654321022c00c80032ca25d850294c8d006400016c079a5284b30f420340032ea61d950c8408f0849000cba987654321024c2520001081e855a0e72c5109c0000cb28976140a5325428140008c205165f1ae8730a84000cba987654321025c2d000018b1c564d02a2c710b8000037b18456ca9021c430140032ea61d950c840910c840000b28976140a530301,
    0xc26130a458b97274002c000f2851a242d49c13000f0001c9320ab5764821c009ee70059c900052000f912b646348c0258015800613098522c5cb932006400078c308b6f41243a8019800259cc32d3960084a007200184c26148b172e4d802c80045a54b3810e1a8c60270438f3416a0158000b9ac87654321025408c800066ae1d950f0808903500000b59876a432100000ba98765431200000ba9874563210000026130a458b970344] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r12x48 : RangeOK 12 data12 201 data13 48 56 :=
  rows [0xcba987654321027c002c0021b14c92ac1c6437001b000bc28976140a531fc009c002b1940c90662dc4d002b000cb59876a432102a400c8000f0205165c9ae873003a000cba98765432102940640000305094de2ae582901b00006c547b8201a9304c0740002f0a25d850294c9b02070005cb4781a923601ac084c0032ea61d950c840a10251b3c84a065014300065d4c3b2a190814e0520000b96620534e8d01081490003653a5c481a9082205a000147928502c0eb68381a859e42503280e0000270a29584c2dd05b0390000bca987654321020c10a80032ea61d950c840a305a000042c896b0713a516c202c000632908e419d6d03082900003a987654b2100000b59876a432100000ba98745632100000ba987654312005c4,
    0x32ea61d950c840ab0190000cba98765432102b40a400019f290224ec8544b080700081c4537ab260914c202c001d256ca029b04c75082900065c930ba4812714c210c000931404e69ade0590849000249a718c5b063144218800186cd50a61f0282509480000b59876a432100000ba98765431200242,
    0x32d4c5a081ea500d0089000cba98765432102bc0e000014f2c9e865a01013080700005cb96247138a244204c0009b1c564d02a2c7108320000ba98765431200000b28976140a530000ba98745632100143,
    0xb21c9a07500058005d144bb0a06298f6001e436eb81520029000ac80532b1764912400aec871e5680006400165530eca8782049801b10de4d03a8016400131661daacc4809300b221bc795a0009c10de2cd380056086f165e80032000098a0426f5172c1180d80002e5a3c0d491b00c6042600197530eca8642058812880065d4c3b2a190816605200003966a8530e0d412814900006414a3b2d5989aa06a000197530eca864205a81c00004e5d42b39a1080ba072000179530eca8642044821510dbcd062814a0002f0a25d850294ca105a000002a9876543b100000ba98765431200000b59876a432100000ba98745632100584,
    0xa9bc478650003d4de133aa0002ea6f1609d8002b75388f0ca02050000ab98765432100000b9a8765432100000ba96785432100000ba98745632100000ba98567432100000ba98762435100000ba98765402130107,
    0x153788f0ca000b648c0b3a900074326059d480070002f2a61d950c840b70023648a0b3c901065cd623c328100c00270ee098529d40b9042100009ab8765432100000ba96785432100000ba98745632100000ba985674321001c4,
    0x32ea61d950c840b7000b648c0b3a9000732459d06481084001d01b0eea56084230e800000ab98762405130101,
    0x649dc130a53a81720016c918741720023000b05ac3281964715c2850002c16b0ca06591c5d0a840000ba96785432100000ba9874563210000093b82614a7500103] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r12x56 : RangeOK 12 data12 201 data13 56 64 :=
  rows [0x3245861d48002d902630eac001d0c1298756001c648b0c3a90011b204c5e1d0083219328e6c00428c9161875204030000ab98765432100000ba98567432100000ba96785432100000ba987456321001c4,
    0x10c95673800007cba967385000ac3582649d0085000016eb0ca05d924570c280001845c73ba62901543180002c2a709850dd60490ca00000ba96785432100000ba98567432100182,
    0x19752ce10a001600005a4c318926b724c308400150eea240b1c580f0ca00000ba98567432100000ba98765402130000ab137054829600c3,
    0x436025c9d0001eeb00614d8002b75820ec6a0016bac107635010a1863540da00980002ae619d14f0840250c600000ba96785432100000ba98765402130000ba98567432100183,
    0x30b8a61c4010a18525e0b400b00002f2a61d950c840bb0520000ba8947650c1230c432080026a2d08d4305d8430cc00000ab94762835100141,
    0xcba98765432102ec0c800032ea61d950c840bf04c0000cba98765432102f414800020514df2e98a405508070004a7698cb02351134202c0002a4c5b114a2dc730815000a05b73289c64124c205800015059f268cae0550883000245013ca9b68717c221800091c05a6ad4e303d08c1000ba9847653c210094285000184d62c91f2428370a50000ba9847653c2100b42a10002a62cd508305d8430ac00000ba98765402130381,
    0xc9ab876134250304002c0032ea61d950c840c30e8000009ba8761045230081,
    0x4325061dc8002e182530ee8001d7592ce10a02140000b9a87650312400c1] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r12x64 : RangeOK 12 data12 201 data13 64 72 :=
  rows [0x197530eca86420628005c304a59e50003aeb25605d8003800159730ec480a266080188005e54c3b2a190818e00d17592b02ec02140000ba96785432100000ba98567432100182,
    0x655cb38428003b2ae5605d80039974630a0c02140006710cba9384520a4300c002a40f18515e2c8730c600000ba96785432100000ba98567432100142,
    0xcb9a87650312431c002c0032ea61d950c840c901880008512c73b469a030c3a000032ea61d950c840cb0f0000009ba8701635240101,
    0x25d03184caae1493002b0009615c7b2438a00bc00b80032ea61d950c840cd0031000b3a987654c21030c00e40032ea61d950c840d30068000859b7620ac34125c01a4003204adcd51a680d500a60005ca9876b4321030c05a00032ea61d950c840cf02140009248b67351a0c17c08d00032e6a1d940c490d102a40003cb978562140a41c0d4000270e29951cac048907400000b9a8765031240000ba98567432100000ba96785432100000821b73506a940344,
    0x10c96781520007000cba987654321035c00540032ea61d950c840d9003800031bac207698540b420a8002632dda8c941048f086800082b9c74563a1034422880008f21a916c1c647f0b400000ba98567432100000ba96785432100000b81a7350629401c3,
    0x14619702c80007a30c6b481000a9854260b580058c2adb12040428615896d02026000032c6b0a985417184208cc2a2f059010c0000278b649120f4c16843098545e0b202288002a722d9d148c045d09600000ba96785432100000b3987654a2100000ba98765402130000ba98567432100284,
    0xa30cb81460003b245e1cd00003e8c31ad204002a00138950eca1624668800e800165ca3c2b1d081aa00aa614d7829000a630ab4c861010a1855a643080950c2ad3218405486156990c203500000ab98765432100000b3987654a2100000ba98765402130000ba96785432100000ba98745632100000ba98567432100000ba98762435100287,
    0xcba9876543210384005400232ce99505c248870017000cba9876543210374006c002d60a9e719040c130035000c9ab87654321037c080c00326ae1d950c840e30205000b93c78562a40140c08540032ea61d950c840db040b000cba987654321039428500032ea61d950c840e70aa40000ba96785432100000ba987456321000009ab8765432100000ba98762435100000ba98567432100000ba98765402130000b3978562a4010287] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r12x72 : RangeOK 12 data12 201 data13 72 80 :=
  rows [0x30dc229852c964f500150003c186a45b072920c005c000f2c2a0589d254f1001b000cba98765432103b400c8002c16589070dea081003a0004c39287651b0a40c0154002c2a58b050dd60910072000cba98765432103a40814000321c904e6e9954b0215000cba98765432103cc0a90002f0e5e158a9004dd040b000c3708a614b2593bc10a80032ea61d950c840f9080a000cba98765432103dc20680032ea61d950c840eb082a0000b198765432a00000ba96785432100000ba98745632100000ba985674321000003708a614b25903c5,
    0xcba98765432103ec00580032ea61d950c841010062000cba98765432103fc08500032ea61d950c840fd044400089c547b1362a00cc2184000c414ade6311a8370a6000093186a45bc7201fc2a800032ea61d950c841070b40000cba987654321040c3024000eca1951f02864810c21000985b673a0c21424431800032ea61d950c841050ca00000ba98765402130000ba96785432100000ba98567432100303,
    0xbc3978562a4013fc00540032ea61d950c841090214000cba987654321042c09800032ea61d950c8410d086000013c5b248907a60dc2184002a4a1ad1cf14405b08e00000ba96785432100000ba98765402130000ba98567432100000b3978562a4010184,
    0xcba987654321043c0056e8714c9c0002c00078114ca8e37243f800b8005e1cbc2b152009e60036000983304cf66b4083801b50de299380085000232a59d082c54ca10234a1bc53270012a00065d4c3b2a19082220549437846ea00350000bac987654321041c1058002f0e5e158a9004e70c0b0000ba98765402130000ab98765432100000b198765432a00000ba98567432100000ba98762435100000ba96785432100000ba98745632100307,
    0xc9127781400076489a3cb00005c3261d84d000559224328ec080b0d28178740c140000ab98765432100000ba89765432100000ba96785432100000ba98745632100000ba98567432100000ba98762435100000ba98765402130147,
    0x190ea3026c000ec91279614000b863a4c09b000ab24485e1d000a990ea2f024080b0c9937406041464890bc3a0405324485e1d020a21a502f0e81860c912178740ca00000ba89765432100000ba96785432100000ba98745632100000ba98567432100284,
    0x210e9b026c000f08d678134000b983a4c06b001880065d4c3b2a190822600d10926d94160444000351cb20794a860bc30c00020872dc14d2a58d50ca00000ab98735461200000ba89765432100000ba94765832100000ba985674321001c4,
    0x108d739406000784936ca0b0022c249b650580118c2db2461008610926d9416044484960cb3a0405c24b0659d0208e61302acd81060000a639653408f0c178418c24b0659d0228800114308e686da1c5f09300000ba89765432100000ba94765832100000ba98765402130000ba985674321002c4] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r12x80 : RangeOK 12 data12 201 data13 80 88 :=
  rows [0x190ee30268000ec91219476000b863b4c09a000ac3264d5818205262902f0d810a8c9121787408a40000b9a8765432100000ba89765432100000ba96785432100000ba98745632100000ba98765402130000ba98567432100000ba98762435100187,
    0x8618d57120003430c6ab890003b206459cd0002e1a68310ec00366092d791400a60000ab98765432100000b9a8765432100000ba89765432100000ba96785432100000ba98745632100000ba98765342100000ba98765402130000ba98567432100000ba98762435100000ba9876543120014a,
    0x3206459cd0002d01a4f2a2c001cc8187751200230000b9a8765432100000ba89765432100000ba96785432100000ba98745632100000ba98765032140000ba987654312000003a982614b75000c7,
    0x101a4f2a2c0014c8191567208050000b9a8765432100000ba89765432100000ba96785432100000ba98745632100000ba98765032140000ba98567432100000ba98762435100087,
    0x32448651d8002d902cf2628001d0c167589200340000ab98762405130000ba89765432100000ba96785432100000ba987456321000003b982674015a00c5,
    0x19030eae240046c819167520029640c8ba390210a0341d65c81281922432ce8101680d279714080e00003a987654b2100000ba89765432100000ba96785432100000ba98745632100000ba98765032140000ba98765431200000ba98567432100187,
    0x80d317874000a0040,
    0x604b8ca39000730449e5a5000698224eb2d008290c189747204210000ba89765432100000ba96785432100000ba98705432160000ba98567432100000ab98765341200105] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r12x88 : RangeOK 12 data12 201 data13 88 96 :=
  rows [0x648b0c39a0005b20545e1c80039922c30e6800470c147789200340000ba96785432100000ba98745632100000b0985674312a0103,
    0x10c1479692000e00009ba876230154000034a82679051b0042,
    0xa30cb81460011b206459cd000a68ef108184044280d51927602a00000ab98765432100000b3987654a2100000ba98765431200000ba96785432100000ba98745632100000ba98765032140000ba98567432100107,
    0x80d518736000a0040,
    0x64d5c3b0a0129a2a04430c1679492040a000cba987654321045c1300002e26b19c094d04210a140006531c2ba947800bc2a10002e26b1d84d0940410ac000009ab8761402530000ba96785432100182,
    0x301cc652580059822cf12a4003400179530eca864208d810a30459e254810280032ea61d950c84119080c0140,
    0x182312ce68001c00197530eca864208d800b00065d4c3b2a190823a003400179530eca8642090800e00065d4c3b2a190823e04290c18972740221000ba98c7653021406430280022e6b19c094d04210c210000ba96785432100000ba98705432160000ba98567432100203,
    0x608c4b39a000765cd03c32800700032ea61d950c841210214000bc9a8765341204741028002f2a61d950c8411908120140] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r12x96 : RangeOK 12 data12 201 data13 96 104 :=
  rows [0x32ea61d950c8412300030040,
    0x32ae259d1440c9250007000cba987654321049c10300032ae259d1440c92904300000ba98745632100000ba96785432100000ba89674523010000ab987654012300c4,
    0x32ea61d950c8412b0007000acb89674523014b4002c002b2e6158901c4d33002a000acb89674513024941028002f2a6159d0c841430c280000ab98765432100000ba78965432100000ba98567432100000ba96785432100000ba98745632100000ba98765342100000ba98765431200147,
    0x32ae259d148c052d0007000bac89654723014bc0054002f2a61d950c48125040a000bca98567432104dc10a0002f2a6159cd0841450c300000ba78965432100000ba98567432100000ba98745632100000ba96785432100000ab89674523010145,
    0x32ae6099501c4d330007000cba98765432104bc002c0032ea61d950c841310032000cba98765432104d40250002f2a61d950c8413b04880007601423b8c59a51c30c00002e5e09953068cef0e200000ab98265407130000ba96785432100000ba98745632100000ba587694321001c4,
    0x32ea61d950c84137000b000cba98765432104e402240032ea61d950c8413b008a000cba58769432104fc10c00032ea61d950c8413d0488000cba987654321050c201c0032ea61d950c841450813000cba587694321050420c00019c052ccb2166947083200019024a8c6375b3dc21c000141d0a84f261ad4b0a300000ba96785432100000ba98745632100000ba98765431200000ba587694321002c4,
    0x31c092cc61a56949000b0009bc874562130a40c003c0031c092cc61a5694b001b000a6745c139280b51c012c0016611cf18aac0433006a0000bc287614395a53c021c0026f21c158a90c4f7008b000c0742a139586b53412600000d52a46c9e1b0f104a80000ba967854321000000742a139586b0000ab89056214370000ba98765431200000ba98765342100245,
    0xcb281654397a554009c00302a61d950c86d5b0029000cba987654321055c00a800272de15850ca80ef002b0007ca9453b8621053c00e400272de15a8c085105003a000cba987654321056410a0002f2a6159d0c8414d04380000c9287654ba133cc12a00032ea61d950c8415d06a0000cba9876543210544201c0032ea61d950c84153080b00000a987654321b0000ba96785432100000ba98745632100000ba98765342100000ba98765431200000ba78965432100000ba98567432100307] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r12x104 : RangeOK 12 data12 201 data13 104 110 :=
  rows [0x30524dc16a0ad9630007000ac8967453b21054c003c0030524dc16a0ad967001b000c1493705a82b6594009c0032ea61d950c8415f00450002b8967a504c1358401340029d24d70a186c14f00650000ba96785432100000ba78965432100000ba98567432100000ba98762435100000ba98765402130000ba987653421000001493705a82b601c7,
    0xcba98765402135ac001c0032ea61d950c84169000b000cba98765402135bc00540032ea61d950c8416d081400061453209ca7b859420d00032ea61d950c8417108540000ba98765402130000b89a765432100000ba96785432100000ba98745632100000ba78965432100000ba98567432100000ba98762435100187,
    0xcba98765402135ec000c0032ea61d950084d790007000cba98765432105d4002c002ea259d143084d83000f000cba98765432105cc006c0032ea61d950c8417702a60000ab98765432100000b89a765432100000ba96785432100000ba98745632100000ba98765342100000ba98765402130000ba78965432100000ba98567432100000ba98762435100000ba9876543120018a,
    0x2f2a61d950c8416b000b000cba98765432105f40038002f2a61d881144d7f0023000cba987650321460420840005914c82eb25e1650831000ab8562413c97055422840032ea61d950c841830aa00000b89a765432100000ba96785432100000ba98745632100000ba98765032140000ba98765431200000ba78965432100000ba985674321001c7,
    0xcba98765432106140028002f2a61d941048d8708050000b89a765432100000ba96785432100000ba98745632100000ba98765032140000ba78965432100000ba98567432100000ba98762435100087,
    0x32ea61d950c8418b0003000cba9876543210634001c0032ea61d950c84189000f000cab896745230163c006c0032ae259d148c059105590000ba98765431200000ba98765402130000ba98765342100000ba98745632100000ba96785432100000b89a765432100000ab89674523010147] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x0 : RangeOK 13 data13 319 data14 0 8 :=
  rows [0x152df361a80206a96f9b0d4010c000acb02746583910081,
    0x877815b0c00a2000acb59840367120041,
    0xa538da35600430006cab7094523810041,
    0x43ba6d09c0022a1b68545c805810ef42a1a42145687a150d2110a43bd0a86908c15a1eb44d0048290ed82a3642444876c151b21620000c4a98765b3210000cba9876534210000cb9a876543210000cba98165432700204,
    0xc34d09186001961a6b4148002510f35a2a4011412d487a596100e0100,
    0x32f5029e240095969a14f1200d00080,
    0x1b69814f12004a00764d18c295a0b32ec60140372ea61d950c840011901000cba9876243510000cba9076543218000bc52836a1794000c3,
    0x1528ada7960047a9246d5cb0025a96b0d3e4801665ab0d7508010fa87730d4000a652dabc7960085a96e0d3b4804665ab09354c0306007b0994b36c0e42348122803edd4c632a19080020d118c4634bb20e10000cba9876243510000cb9a876543210000cba9076543218000a1c68795342b002c4] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x8 : RangeOK 13 data13 319 data14 8 16 :=
  rows [0x54b5969aa0003f10f661a80009c879b30d400066a96b453d20043a1e6b45480029b0d3661a8001a12d5a6b8840183006d8c5a39471b0210c08340336ea61d950c840030e10000cba9076543218000cb9a876543210000cba9876243510000a1c35748690b20244,
    0x305f4a194001a0a5ac34f920119008d3495ac6b70121c4081c00b1e529436d84e089020b000cb27361da59483140864000e49f1ab456e10c1024ad6359c4a10442806e5d4c3b2a19080061148a5ac34f920911d6231a5c904c0800ec6252cbb05918de140a005a6094b38d62f04a8508e0eb829c1038400372ea61d950c84005104a000cba98762435100001ba98765432c0000cb9a876543210000cba90765432180384,
    0x32669d5c48001d933628ee4001ac99b14772100a00c0,
    0x6e22c535c8003dd77228ae400b2c99b361501005000cba9867452301000c7645ab98210300c2,
    0xc99a74112000764cd8a3b90005b266c51dc8003d93342e4e0014d8c9a17346033064cd0b9a301d00066b3aa5d44819080e0c078c9a1727006300006ba987c543210000cba9874563210000cb9a876543210000cab8976540123000cba98567432100205,
    0x6b8c165d28016745c26d7280239a2e136b94015800dcba9867452301034152001031f486ace16584f05c000dcba9876543210024280c0372ea61d950c8400b0a4100ad9cb84532760117c2b000035f09214ee5a84530cc0000a9cb86732540100061708ca43259b0242,
    0x209cf356ac04070596fab4602c0000bc89a761032540081,
    0x415bd69e28080f2822f44d8041945037a78e0230000c8a9b1054327600c1] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x16 : RangeOK 13 data13 319 data14 16 24 :=
  rows [0x31c61764a8003a009b0ac539662f406b801738e695d2c801671d68627480238005b9626148b0d2e63809638e695ad4804c002772c61d14da88095013471cd2b5a9009c38e695d2c805631c60a76940660e38a575b20350c17d5a9b201e0006e5d4c3b2a190801e0a18e39a574b20548c17d2ba5902e063ad0ec940280c0336ea61d950c840170ac0000c9ab8765432100007ba98c6543210000cb89a761032540443,
    0x36158728edc924dd001d00cdba987654321003c0166e41535b040239739a0e8c20130b9cd07461009a5c82a6b60805632e741d1840661960a9ad220350cb054d69101e05c82a6b6081432e41535b040a91720a9ad8205c0000bca9876543210000c9ab876543210000cba9867452301000cb89a670123450304,
    0x6c2b0e51db9249b6003b80c276952002e60cd3ba4900536030cea5d004730186752e80258c19a76952013060cd3b4a9009a6030cea5d004e00372ea61d950c84011015860cd3ba4900d26030cea5d00cc001f6680f185214ac91035060c43bad901d06036a54d980f019340ee324080f7228b8fa0040dc0613b4a9020732681dc648120d8334ee924090d72281af8a04c1b9145c7d002865c8a2e3e8015218334ee9240b0980da7749205c060c43bad903410026e1380d4b1dac08e0d8180c33a9740a3000adb89c450123670642b00018b164ef502a1c46314030000ba987654321c000c9ab8765432100742,
    0x30186acf6402600195b712ce8a2064048a01dcee03a3085030001f709214ee5a845514c00100,
    0x1ec0b165a4ba851c2003bae30b92540059d1709c5ba008e6830d59e4804c34186acf240269a2e138b740158cad8261730198003ecd01e30a429591606a0005ae188d30b67422881e0000e8433d65ca91a0160c0600fb26158c570a284783208026e13850b4d9c28a60d8000da638b6490f2141a83a0006e5d4c3b2a1908026140795a6102c40a3000cdba98765432100842b000372ea61d950c840151403000abc9876543210000cba9867452301000c9ab8765432100443,
    0x372ea61d950c84017005900dab89c541032760640560029605342da5f0c8eb020700dcba9876543210074083002c1d1624a84db70e5020d00207dc48569b3a114c0cc0036ae2715040c9d81b035000dabc984567230107c152000f70595e612ca805b05c000dcb89a76103254084280c02b36ce5e1590840e30a0c000cba9867452301000c9ab876543210000abc98456723010008bc9a0167234502c4,
    0x2e9d64bb1245881de003ac0739b49600a660cb3da49008e30659ed24804b180e73692c0260c0739b496013460cb3da49009c5864a69b08056180e73692c034961278c3a801d0634a0dbc80141b0621dd6c80a8ac3127458c0580001b96a8f026d254418160e05d0b4e980b4302e85a74c06a161893a2c603c06439dc8b00203b0659ed248103980e73692c090d6927acb8004c1b0c94d36102a45849e68b201702c3127458c0d80c873b916014030000ba987654321c000c61352b8497a00642,
    0x9b967304caf40278800eb01cee5258029ac32534d84023961929a6c2012c6039dcab40098301cee55a004d2c32534d84027161929a6c201586039dca4b00d2301cee55a006c2c24f1875003a1698d3aa060283005d6182b394c7a039c0a46c31a7450c054561893a2c602c0cb410d3950160d8634e8a180cc32c1534e4406a1618d3a28603a0b0c49d16301e05864a69b081432c32534d840a9161279a28c0584b093cd16402e0321cedc600201f02f524d84101992821ad6a080dc0934bd610407301cee5258209801618749f250ee80d9180c000bca9876543210000cb89a761032540782] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x24 : RangeOK 13 data13 319 data14 24 32 :=
  rows [0x306a1dd6480299834d326e80258c1a877592013060d43bac9009a000865a996c2353c81a0270c1a87759201a460d43bac900d8003ee12518430adc8da03a0c6941b7900283005d6182b394c7a03c40a458c2136f28054586109b6d402c0c34a0db680160b1e026c5d00cc002b42255d06ccb18270350634a0cbd801d061a5045eb00f02c35a7050c0b0961ad3828605c0009d23c86ab7540126c1d000123286df48da540df0780634a0dbc80403e32506d9c0202f1820f6d28101cc1b6735880826634a0dbc80501b18426de50288802ad04dcb61a57001f180c0003ba987654c210000cb89a761032540702,
    0x2e9d64bb1245881d6003a0124ce0a3a6915964f80176b041e5a50029b4186712e8025801ac411298ae36741380ac6830d59e4806c0018536549cee28307101d000b28d501c43697a1fc0b4001b70c56ca5e1028290350009dc81b4702a635234102c00c50b72821add649d040d00da4c31205b978608c11240372ea61d950c8402b05480024a6bc0d17538939433000372ea61d950c840251441000620894c571b3a00007613ba52849c000a4c31205b978603c3,
    0x6039cbad400980030e5a996c2053c81a250401521970a846ce3a27896000656dc4b3a28819016280761279a2c814c0000c61352b8497a00141,
    0x6dca3985427b013a40075834d326e8014c013a3790ce8b460464808e3069a64dd004b34186acf240261a0c3567920134009dcb184735a60224404e00372ea61d950c84033015860d34c9ba00d26830d59e4806c001f70928c21856e46f01d063d04c8ba01418026933856589c4a9ce0522c610997b402a2cad3081620158006e5d4c3b2a19080620581946e4db0002c1000dc45b782a69132040b432b60985cc066000db862b652f08141381a80056944a3600a9db97a074000fb848076d2350a2281e000433811d6ada60c8ea0c06015a0b30e98c6436118320b184265ed01a08013709c285a6ce144106c0009d23c86ab754012741d0000099e16b4d2472c9f0780006db180ac3492571b4201c0035cc5aea72114827080b00dcba98765432100bc203000360986710d5ee885080d007db618ac2543090ec20380036058a72e95d0c89081c63084cbda041300268b5c1e12bd04876105995a4300e60834cad308162041c006e5d4c3b2a190805a1406c610997b40a22cad30816205180001bc13568ca62d8ea1806c610997b40c0600c16d352b8497a00d43030018a06c2750eb1d4651403000abc98765432100b41,
    0x66dd1cbc1232881f20419b82656b4002c00085ca39b624d71036440980372ea61d950c84035111800a0cb547813692d20c4490026832e1508d9c744f11300024c07da185b369104600c00e9d88132c76254ed1822000cb89a761032540201,
    0x9b967304caf40277800edc82a6b6080472c3525870c026161a92c3860134c1d95b27000ac60eacb859005c2e41535b0403a001b97530eca864201b81600006e5aa3c09b49510e058200b89416472d0e3a65819860ecad93800d4001f70900eda46a143903c0b9054d6c1028660ecad93801522e41535b040b80001ae62d753908a4158405e48a2ebd80203306496f5c0101b92a03af68080e006724d0b31ac95806c20a802b0ef65e1590840ed180c000cb89a76103254000bca98674523010542,
    0x345ecb296400b3a8d67901200a6c9d5476b10096000e55ba4ab418690960271a2520f56a015800dcba98765432100f40690033584d6c921e4283f0243dc4759b860203e2eca3c588103403362ea441d9148c4d0443c5d9478b10224ea359e4048121803704d59225e82c84304c2d1925bc7002a4003e92064b0d42d98960c0601b97530eca864201f8341006e5d4c3b2a1908072100e01b97530eca864201d8413006e09ab244bd0590822261a2520f56a115000dc13564897a0b211446800025ce91a36cb144e5180a000c13564897a0b20581,
    0x1ae30b92540059d64a0c9380053006bdb0c65291a480960259a2520f56a015800dcba987654321013c069003052adf4a56180c4b024300dcba9876543210124094402a1d8810ec73654e502c800d739a5c182b46011c1124035ce697060ad180550486d1925bc7002a46e2b3c8c202034035ed8632948d2404d082c00dcba987654321014446800372ea61d950c8405312c0000c31657984b2a00007b618ca523490000739a5c182b46003c3] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x32 : RangeOK 13 data13 319 data14 32 40 :=
  rows [0x601cb6d258029b01acf6924023980d67b492012cc0396da4b0098601cb6d25804d301acf692402718072db49601a4c06b39ad4019860359cd6a00e8301acf69240a198072db4960584000cab8954760123000c9ab823546710000c8ba91076452302c3,
    0x340e5aeb10014c019b7134ec2064a81d808e6325044e9804b00372ea61d950c84059013000cd165348b2a09711c04d001f6694e092c1b0455013800cd89ab1023457613c05c340e5aeb1003498c941126e01b000cd5613a02b48790f4078318212a4dc0507a610996d402a200cd9ab8324576011240b080372ea61d950c84057050cd093bc14602c2632506c9c0201f1821364e810198c941b270080dc6084d93a0407630426c9d020980372ea61d950c8405b12c0000c207496583b1a0006ba987c543210000cb89a76103254000c2470961a3b580544,
    0x6e03b5248820300372ea61d950c8405d1130000cba98674523d113c45400372ea61d950c8405f12c0000cba9867452301000c356179a0b284000cb89a761032540103,
    0x282f05b48c0320c19a7374801a0000bc0547398621a0081,
    0xbae8583134d60623800db1a546de000298015e2498f52b2c044d0152c60b3da4900c931a546de0006898d2a32f40040ec7909a174021383ba6d4c50121b1a546de000a198e0136f280524c788175b0052264b03d8c90294621cb6c058150b4269893041251a134c498209a00006ba987c543210000cba9876543120000c89ab5673421003c3,
    0xbae8583134d6062a800d806e32c985d2410b8c600b2c960791b200a664b03c8d900d15a33c61ec8082c01470f5a691e2c084b034264b03c8d902135a33c61ec810aad35a31ce4088601b8cb261749042e308224e483a1368814a3241c758900a85920e84da205480009bac876543210000cba9876543120000c65930ba482170343,
    0x2eba160c4d35818a60036019acf481127642a33802ce04d312688029b02687509803258134c49a201a200014c5693bd827a274082c00f7092a01586de475040bd4679b0c802150066a285c9bb410d0c60893920e84da20528c907426d102a40046c923b2d6098587e10178134c49a2082ac09a624d1049410ee3d2c80454000169061f588e72c41118200805a419d7b2c6316c46400372ea61d950c840651290000cba9876543120000c3708a456b2190482,
    0x355e8b2c6000b3b078956ca020700037628ba45c901000c24a71895b06300081b65c37a29400000cba9624178350084] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x40 : RangeOK 13 data13 319 data14 40 48 :=
  rows [0x56e18b3844a295896003baf62b90520059c4986b0d70053006e5d4c3b2a19080d602b0003975308e6a40da2180d1006e02a0b3d491c58da040e015a6e1196ac82523e8106806e02a0b3d491c58e2042a0145a72a388f0c165c8131624c3586b8101f1261ac35c081b8930d61ae0426c4986b0d702166db9944aa0110f5ec5720a4089201b97530eca86420348291624c3586b8203401741d0ae04ea7183f0819001405c36ba92d871c445080372ea61d950c8406f1150000c054167a9238b0501,
    0xd5287c1ba002ce9c0265b5002980372ea61d950c840730158ca130826500d165028eb118070b28147588c03a1aa50f83740251d3804cb6a014365028eb1180b0b28147588c05a001283b4a516f806c1f826100149e2b40a505be8d60b4000da8316a52618f42582e06b042649d02293418aa4f041321940a3ac460a90000abc9876543210000c7a42b05918360402,
    0x61c056ab20029b0e9235580034587491aac001c2ca31568d000e841ee255b28081f0e921974004879462ad1a0025183dc4ab65014361c056ab200b0b0e029975005a1b08a76d8e0407005d937bc241068a10410370e02b5590084d8c115a268042c000d8529476ba3c13ac1d031a90344e0101b94ca301a60819c608ad1340416306e0a4d18229329946034c12318d48103a60928ca31568d004c8306e0a4d1826830e9219740140b9462ad1a00a11c380ad564054261c0532ea02a4001b544f12a61ec084d0c0500ad405b826793c11fc30270e02b55901848003135789acae0642488510003dd20ae14e9c3096218400c33a8f7944b0067688c8306e0a4d1846800372ea61d950c84075142208c0,
    0x21cd9a075002c90e683d4a8056002741d08d6ac5a303b01a2c21d597a000e110e6acbd00074356e8a1f0c04878436b35ae0251005db7390614c2a81140b0b086d66b5c05a000bb26f784820d141c82068066dd4c3b2a19080d6085984b23b4f60443c21b5da7902248066b2c985d240938da0a458436bb4f20528c21d07a9502a110e683d4a8152304b6681d4101a439b340ea0819c12d7a590041610e683d4a824634269b10481251a152d86240990d09a6c41204d0610d83d4a828440336ea61d950c840730a900002ba9876543c100681,
    0x13608259729ecc4f5003921db5ca79002ce485a1368802a887702ea5c02b043aeb95720198c90b426d100d410ebae55c8074000a74f146e9e01906d020b004681d7a95b23c01f40a2887642eb1c06a000d9ab261749042e308203e483a13688109b241d09b440a5043b2f8b6005480009bac876543210000cba9876543120000c289a16503b740383,
    0x5a317526e0cb881f804580461ba102d58eb487601338134c49a200aa21d90bac700ac604d312688066302698934403500038e0a96730da543980e8003cc1329e520ed81920522009b00b744cf27824481610026402dd133ce9892e05a001b97530eca864203b82136ca105b63810ab64502cb1c0a5043b2f8b600548c09a624d104c8604d31268826800372ea61d950c840790a900000ba987654321c000cba9876543120000c7a98b65432100443,
    0x10ace6d3d80167087669ec0015442b39b4f601582159cda7b00cc10e485d6b806a30875ea6d40486438eb75b20251c21d5ba79020590ace6d3d8112485672eb5c13204392175ae09a00002ba9876543c10000cba9876543120000c7a98b6543210000cb0547398621a02c4,
    0x8567729ec00b39248163ae00aa2159dca7b00ac10acee55b806608725f56c0035042b3b956e01d0b7c29d415012190e5ce83a809440136016e899e4f047b02c221cb9d07501a85bace94608101edf2475490084c4392fab6005282195cd07b02a45bacee4108402c8567729ec2032439af2b60102800a481db673920c536440a8018b41d224d6f2842d1211000cba9876543120000c289a16503b7404c2] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x48 : RangeOK 13 data13 319 data14 48 56 :=
  rows [0xeb965a350000d7528cd1ab000dd41bdeb2e0009dcb546e72800538e50ba356002bc5287b1a30016e3942e8d5800cb1ca1746ac0074e5b8372b40059a8bc376d500593a94566d880449d4a2b36c402358b054e762013272d51b9ca009c396e0dcad0056296f0a35cc03214b7851ae60192bac528d7300d83a94668d58084e960af4df005254b7851ae60390b837ad65c0212e2b9d695c0301715ceb4ae01888ea51963b40e40000cab9876543210000bc54781a923600642,
    0xa5b83d2c70006d2dc3e1698006d8f352c228004f8c7a97014002ac63d4b08a0015e31ea5845000b60d96b36d0006586ca96114003aa5b83d2c70026b1e6a5c050029a0d96b36d0016586cb1a9560112ba568d73c008d631ea5c05004ab0d952c228026586cb1a9560190c3658d4ab00c931e6a5c050068b0d952c2280360c79a9611402078365cd4ab0109c1b2e6a5580a4ae15ab5cf0081ac70097b940c05001d647c980a3b2528c311002f704c81669d1a0950e40000cab9876543210000bc3184567a0920682,
    0x174bb186e40228a582bd37c016052dc3e1698401e9609f36cc201b4b057a78e1013a582bd3c7080cd41baee5b0409aa0dd772d82065746ebb90c1112ba563dc87088c5d1baee430448ae0dd77298280b6b055a78e1409000cab98765432100341,
    0x5d2b4691e00416e95a35cf0032174ad18fa6100b00cbda053281764922c409802c34915cc62a7186f10290061d0c34ab8295714440a8032f5d14608ea418951049a5bd28c730920805068a2b99464db10e2c096b5a518e61640000cab98765432100281,
    0x1747ab8f0c0089c3d6a45b001c05d2b463e98401e96f4a31cc2026c7b8970141026000bd261a95c73841bc40aae974a31cc20640141a50eb629386c42881c5d2b143e18411402c3461d709268d86b1405000cab98765432100281,
    0x1d74ab22c4001b4b6e5a790000fa5bd8c372000db9668dacd000a6e97630dc8005574bb186e4002bc72d1b59a001680596d4c3b2a1e08116005d74ba518e60032ba5d8c372001d39668dcad00166e974a1f0c016585a2b34e00112c2d159a70008d000ee21182b544db98a025400bb94ec3008653639809939668dacd004e1cb346e56802b0001b9530ec4862b61980d13ae95645880916e958a31cc05898e5ab3562040db5ad782c30222800eb23e4c051d9294a1888e4b237b940e40000cab9876543210000bc23150749a860642,
    0x3a94658ed01902d5ceb0b60200f6ae719b44100d7528cd1ba0809ba94668dd04064002f458a69cd71206b1029b837ac6d508195ac1561eb84249d4a2b36c422256b5851ae61118b5ac28d7308c80030da46e1cd02b907a300aea519a37418090340,
    0x2db342a520005596da1529002600080] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x56 : RangeOK 13 data13 319 data14 56 64 :=
  rows [0x1b50578cea001b0049dc358b7216a00fc00e80368324c595209ec870059d6084c9b30053006e5d4c3b2a19080fa016401b97530eca864203f809c006e5d4c3b2a190810a02b1b14876ace0207da825b3c7010980691d32c63a0dc81a204c1ac7615890028600dcba987654321020c0a4b418532e4c0949a02d3848605a0004cb1a28739506d3941920014984f52a61c32cb9082500dcba98765432101ec28140036d508dea461b0710c44d3c4185060642006e5d4c3b2a19081121a81a02d384860d8000dcba98765432102045090008ee269d97710407f1444000a0c931654827b05c1,
    0xcb613da428957034006c024b01d852a0f56c6b003a72dc9ab15002c8066cb859229c0d30e2016585a2b34e0011a0058c4a031629db733404ab49c2f2a440270e5b93562a015800bd90ca613724850fc064802dc324c5a9209749f01a2007c2813ba40659d10c06c00372ea61d950c8408b021300dcb9a0261347582fc098001b6e08eb1411c64b90264000dcb245398617a0d40a480232c99ea55074c0830449d9071b4c2029469380dae481523424c58b100b40001a596628b0cf52758412e0e9039ca825430b5c68254132001b97530eca86420478502806e5d4c3b2a19081261508019b7530eca864204385480056ca0b061bc5928a6180a019b6ec552a030683d8620e0e9039ca8311001b54a05ea702d0c750c84c1d20739506a068498b16203600030c4165099ef628cb100b00dcba987654321024440a9cb726ac542092014ad167a8418e320d89208066dcd01309a3ac17224c001b97530eca86420468a028009ac5b9654b6820822813b3620ec8414280005674a98132cbd0fc511001059f63294ca6c03d14480a40,
    0x1b97530eca864204a802c800b8549932a46de0d60235208578da2012ad2701b5c900ac001381ea35c4ad6089603248126d97a201a2c19d2457001300056d9cc3623a80917604c80040eb91b74862d23881890036055909bec4aa07e07040010a5a38e7568d26c8224a049b65e881292410af1b440a51208578da2054840936cbd102d060e9039ca8254002b6432d04d49a1c47099000cdb762a950183424c28140372ea61d950c840970a8400cdba98765432102242a400036cde152b188646d0b8000ad94160c378b25154301707409164c1883208437b8c0c4440936cbd1064260ec839a103501024db2f441b01208578da2102a0001ba98765432c00701,
    0x1caa4756f000656e385ab340064a7b52dc180806b9548e2ed84124876e681d4229043af3416a11c0a7b52dc180902db942e0d484d0000df6c6115b2a408811405000c7a98b6543210000cb28976140a530242,
    0x42f95ab7200290040,
    0x721dab5c9001990bed5ae4800e485f56f2a400b201184b5627208fac21805910b82ed64804e085f56f2a402b042fb56b9201b0a5c7823d1010390b82ed648146001f6eb126180d48401068821705dac904a862d00eb918264000b50e61ae9d7004790d80000cba9874563210000cba98765431200002873ba6149c500343,
    0x372ea61d950c84099023000dc28394765ab013e4190003702a4c595209ec9d100700b85314dc0962a7104402c0205159f66ac8f007b104900cb476298531da0394430800e963259d0af404ef114800dcba987654321027c502802151d8a72cc7680db1508007c426589db13a006c60140372ea61d950c8409b1841000c0a931654827b02c1,
    0xc9661b3900027b9d0267c40015c865968a3000d001f6a60ad430590c7b0035c90d624b1001cc865930ea000ea432c98750027121964c3a8015890cb261d400d8604eb1258808c0032c2a4c595209f49f0231007db562a9c0183420408c802b41cec60927158e7023464b30d9c80143000ee59aa14c38350420525813ac496202b090cd261b4021548669358a014a243349ac500b4000fa84cb179227400f8412802e85498a63413d93e106381262c5a80834c093162d4045260498b16a024c3024c58b5012a1219a4d6280980c093162d404c848669358a026800336ea61d950c840b70a8400cd7628ba45390129c2a4000635d288d42f25969100b0000ba987654321c000cba9874563210000cb59876a4321007c3] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x64 : RangeOK 13 data13 319 data14 64 72 :=
  rows [0x3265869cc0003c00f69863151ee408ab001d64cb0d3980013b265869cc000ac02dc226988f153448d0039001a507c92483b6d06c00e801ec609164c1b2b47f003c009c56d84732ab010ac04e1932c34e60040ec811793a6028600dcba98765432102a4105002c64e8a1d171834eb041c00c956748d310ab22ec1150034208ed59d26870a30528001c7628b54a390d21c1643424c58b100b4000daa6e9179205420f8412802edd4c3a63190813a1062008cb302f85417a63a8498006e5d4c3b2a190814e12a1a1262c58809a000d0823b56749a1c2942814034208ed59d26870a1100b000cba98745632100000823b56749a1c05c2,
    0x3234d2ad940016001ac4958630b2f632800db25986ce40009c00370e698a0552dc67002b00dcba98765432102bc00d001f6a60ad430590c870035001dc423056a89b723c00e992cc36720040ec96713b80020b000d16a9c247b385294084f0f6128194050c00fb56620538ac900b814932045e4e9810a80135cd5a2ea40b041f082500dcba98765432102b4281592cc36720204a002db94847210eb6b388148063d498815eab240362068c8117b386142400bca81d37659042514601402eb0e761c145909511821000cba9874563210000cb59876a43210000c0a931654827b0543,
    0x60498b16a0260001d97344aea420d015100b008bac267390415d10440d000164f2d8a1e9344cb1038000c7628ba453901000cba98745632100102,
    0x66940ca3b2d81d2c2001f4a307a58e001d64d03b8c90013806e5d4c3b2a190816a006800fb53056a182c8644801a8061bb145d22ec8093a0078003ae8516ad472184980d8006e5d4c3b2a1908162040e017a51928ecb460274811a61ec2503280a1801772cc40a69d1a0190292001d456789ab23c02140ac00372ea61d950c840b705a000cdba987654321028c22930f612819413000019046ea83735ac3184c861ec2503282a100372ea61d950c840b3100b000cb59876a432100003ba987654c210000cba9874563210000c7628ba4539010484,
    0x1cb356c6a40016e59ab6352001bc2701ba590015e096bcad0000d309c06e964006a017505b2ec280b8666801b10e3ae854800e70875e56800074439b340ea005900b8a3d107c5264936c02c88735e56800270439ab34e00158000d16a9c247b38528c084c871e74168046184e03ab36023200ad58c96742b3013bc08d001b6ac804e711d60190292c2701d59b0215486d930e2014a00162b3441cec9924db10340002ba9876543c10000c0a931654827b000cb59876a43210000cba98745632100504,
    0x32f4c289a00065965a14d2e0064000cb28976140a530081,
    0x1b6d873500003200dcba98765432102e460240372ea61d950c840bb1908000bc423056a891700c1,
    0x6c3d804a912b751a4003dcaa47572c003600f6b305b41828c64f8013800eae14bdb0245189a005ae5523ab96003372a91d5cb002c806ba2cc6355989017e00c800db7530f8a864205c807239548eae5804e08772681d402b001b97530eca864205e810380291d05eb3cc60a1a606a043af3418a09c0c5187d2a405420036950bacc25e180f6170182b25b4e80c8400082cb5a7341d691f4470002904166dda334c829138000074598c6ab3120000cb28976140a530482] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x72 : RangeOK 13 data13 319 data14 72 80 :=
  rows [0xc46d3958000320056d9bb44a0862917600d801b97530eca8642061805900163d8c22b1d48690e0360012276cb14fa49803880e8006e5944bb0a052998a040fa70096b8c0286006d481759a2b3c01fc0e4001f7020aea54590c9b0407001d6c079a5284b311420374564b29d01093a2b2594e80948009d3b658a7124c01b42703560528f1c140b89a6102ca0a84001d873ba62095c433c2d0001b4a85d6612f0c0810b80c4d0165930602e269840b2832100372ea61d950c840c110320004ba98765c3210000cb28976140a530502,
    0x9436e84de1a71043000f72a91d5cb000db9548eae5800e88736681d400b3825af2b400064006dba987c5432102ec03908735e56800270439ab34e00158da5b28173012880040e591ba4aeb51be06a0013ab02996c06f442682058042d96cbb0a056199a08540150b9a20e7648d26d821610e3cd06a814a00372ea61d950c840c705a0c12d9a075040690e6cd03a821248735669c01290439ab2f4009c0d5a4187c30502e0922cbe80290400b4c205165f1ae8910a84c124597d0056060922cbe802d03049165f40170182b25b4e80c0521c79a0d50604e096acd38030330564b69d01908439ab34e00d08c124597d006c039548eae5840c80336ea61d950c840bb14420001ba98765432c00841,
    0x1c6136f1648d82871000f72d19abc5000d8038da6c62b51c810d60074e5a33578a0059d21b0ac97009c10ee2cd38005600032a1659d0af4c4ef0350001dcb320a957648274101c027560532d80de884b040bc9d10764202150032858c51c926be1d60c25832a5a0e8080dc124597d0042490ee2cd3802520875e683141380003b7264158aec90658502e0922cbe802907049165f4015818248b2fa00b4000dcba987654321032440c80336ea61d950c840bb14420001b6230a4589c70541,
    0x35ca16c6a400b201ab23604d868f50688032690d8564b804e00372ea61d950c840cd020700dcb28976140a5333c0a180372ea61d950c840d30350000591b026c347a8000185b3a6c0472900074130c62b95a800023c8456190a7b0184,
    0x21709d5bc011810b84eade0190085c2756f01820e43b578b2100b217dabc59082490b84e2ed8452085f6af164238042e138b74140900cba65032419d87334502885c27176c2a1001974ca064833b0e5e8ac0006593098522c6cb98a3082006f2a14578d1a28448c6010b84e2ed8650002e1cc5ab0253494451980000cba987654312003c1,
    0x64d03b8c90013dc868b612000a6e43498710005721783a84c0032b9c026d140019dc86b1260800e642f05b490027121782da48015890bc16d2400c8485e0b692006c242f05b49003a1613ac49820230004c56a031b29d872f408c6c3249b4500465613ac498202b0b0c916d2401a8584e8b61200e02c27589304072121784da28042a90bc16d240294485e0b692016800075a91e256cb0c0b70a90c09d16b2405c0000c6ba511a85e4b2d62017721a2d8481029000cba9876543120000c9ab8765432100000ba987654321c000cba9874563210000cb59876a432100645,
    0x58648b69200e02e74059c90205361384da281032b09c16d24081c584e0b692050a0022c4ddab0253494451830000cba9876543120000cba9874563210000cb59876a432100183,
    0xb8c34ad650005e46dab3d202016e0f1ab514206800159b6b046e2c924988c85c1e2b6d2048529770ac5e024a167b0940ca1284b83c56da4094859ec2503284e00001d7586a4b2e0d0451814000cb59876a43210000cba98745632100282] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x80 : RangeOK 13 data13 319 data14 80 88 :=
  rows [0x2971c74ca000174b8e3a650001b83bda65c40013dc1ed32e2000af2974a05cc006594ba562f0003a004cd189762b05a331c02ca97346dc8c032194ba36e4601b0a5cd1b72300e841deab6520081e9734a05cc04274b9a30e46025183bd56ca4014352e68c39180a4001772cc40a69d1a00f0292a5cd18723016852e68db9180d42ce355b29007014b9a36e46039000b2dc8976140a5331c10ca9461ecb0c101794bb046e20829000c3a987654b210000abc9876543210000cb59876a43210000cba9874563210000cba987654312005c5,
    0x19340f22e4004e00f9b12b646348c0338015e026cd8b1800c800f3586116de82488b0033c0d49b16300c8606a4d8b1806c001b7151ee0806a4c0301d0b3d84a0650143006e5d4c3b2a19081aa06a181b2846c20380009cdba8567342101dc0e40007632908e419d6d650829000cb59876a43210000cba9874563210000c3a987654b210000cba9876543120000bc28976140a530305,
    0x6e028dc9180642ce31a9354052001419b6b046e2c92498805801cedb2c0bd12600de20c54bb836e461241000cb59876a43210000c3a987654b210000cba98765431200143,
    0x59c6b5262806420ef5a93140521077aad9481007b83d56ca408058002ee20b3d491c58e620876700dab881062000cb59876a43210000c3a987654b210000cba98765431200183,
    0xb34c8da60003159c026d360104acd31b68200889707aad948100db3804ca650812801be840a2ce15b510e20596700995ac10a40023db184567a09c22c4680024f5d962ac493006f11c083bd56ca409028065e8c4bb12052998e2483077aad9481284b3804cad609600065e8c4bb12052999e2681671aad9481380000c3a987654b21003c1,
    0x18172c47a20190000bc28976140a530041,
    0x87702a6d40321679aad50002900080,
    0x32c3508d840113619a64c8203800080] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x88 : RangeOK 13 data13 319 data14 88 96 :=
  rows [0x1c8756f2a40016eb583b650000f721dab5c90015b90ed5ae4800cb2975e06cc006c42f6bb9520059b21d9c70a005910bdaee54804e085ed772a402b042fab79520190217dab5c900d810bd5ecae00d4085f6f2568070042fb792b40390000cb59876a43210000cba9874563210000cba9876543120000c2a9876543b10000bc28976140a530385,
    0x21bd0ac9500c810de854e280a42c8756729c2016436a1538e1029b21d59ca7082190dbaee5484126c8742b25c20c4437a0f92a1148000cb59876a43210000c2a9876543b10000cba98765431200203,
    0x85f02a6d40112437a1538a0380b21d59ca70809d90e8564b840c886f42b25c2070436ebb9521428000c2a9876543b10000cba9876543120000cb59876a43210000cba98745632100184,
    0x3245d684e0002d92342cea4001cc91a781720421000cab987624051300c1,
    0x32461e85c8002d90e6342f00047679a850c2042100c0,
    0x304a6db8c01901830d6c6581480c186b236c30286094db79018c00100,
    0x1830d646d80c80c1b63292c0981699a12c64052000c0,
    0x304d6ca8b020a1845b6d2601300032a4d4090761ed8d91806000bca965874321000c1] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x96 : RangeOK 13 data13 319 data14 96 104 :=
  rows [0x2a771e16d80017739acf5040031000cb9a8765031240081,
    0x8295f60725acd0bb008b0078512dc3b469a038c02640372ea61d950c840dd00a600dc9ab87613425036408d00372ea61d950c840df02a400dcba98765432103840d434f2c600980d41b8046ac280e8000dcba987654321035c402c0372ea61d950c840db100e0037604d8cb259a13c44098032144b5ced1a680e311c0000cab9876240513000c9ba8761045230302,
    0xa9bc58d760005c304a59ed0003aa6f19f61400635378baed00068000bc9a876503124000cba9678543210000cba98567432100103,
    0x54e6adbb40002ea7356dda0003994137a30c0188000c9ab87014325600c1,
    0x6c955e23a8002c0372ea61d950c840e31e000009cba1078536420081,
    0x372e6a1d940c490eb010b00dcba987654321039404380372a6e1d080c558e702a4002dcb3086a415792e40b400372ae61d098d440ed066000dcab98742635103bc1a80034eea5e158b1004f10e8000dcb9a8765031243a4402c0336ea61d950c840e31188000cb9a8765031240003ba978562c401000ca9b8742031560243,
    0x6e5d4c3b2a19081e600630db87417210860089dcb7023a16452e443200372ea61d950c840f51284000cba9678543210000c821b73506a940102,
    0xc2f1b52040428c1179b468102a0026cb7a9845310d20c41a0019f1536e24e8048131403000c812b735469a0000cba9678543210000cba98567432100103] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x104 : RangeOK 13 data13 319 data14 104 112 :=
  rows [0x1923036ce40056c117b9486002eb34d6c0820018805e9cd43b2860921be0072c119a9566003c846d0c3b9003462411e85c801a4003726c99e294d04d300786084dca3b0053625c941eb005a0c2e3705900468616db829002a443bc0d8620201a1de06c310108d0ef036188094487781b0c4054130bcd814603a00066dcd43b2818921ea20626171b82c812140004ba98765c3210000cba9678543210000c812b735469a0000cba985674321004c4,
    0xdcba98765432103dc01a00372ea61d950c840f901880081cabd7693425037c4218026372dcc8285914b910910062cb7a9845310d20c4850008f2e299e545034d312840028dc36a014957b27c4c40032b6e61d098d440ef1700000cb9a876503124000c821b73506a940202,
    0x648cd39b00015b045ee521800bacc35b12040063967a3004c0039b03d4c6810034659e8c012001a402f6048df151a680dd007130b6cd148005365811eb0a005a0c2f136184042861789b0c2023430bc4d8610138185e26c3080a90c2f13618406a061789b0c2066030bc4d8610350185e26c3081d00007614b1d24dae80df0868000bca9876543210000c3a987654b210000cb9a876503124000cba9678543210000cba98567432100485,
    0x31c5266858001d8e2ad3700002b0c7a189560038000cba9678543210000cba9856743210000cb81a7350629400c3,
    0x431e06a5580056182cf52b009210d52981b6188200cabd987624351037c6a00032a6175d88d06c0e71c02000bca98762405130141,
    0x1d4b66b2c4002b739ab04ec0017b9cd28756000ddce2143ab000d72e7499d500406ea5b753820205752dba9c1010a8006dd4c133a1a8e20a044b739a4cea8040b00c9dab87654321041428140336ea61d950c8411d1a14000cba9678543210000cba9874563210000bca9876543210000c9ab876543210000cba9876243510000cba9856743210000cba9876540213000cb3978562a40102c8,
    0xea5b563920016752dab1c9000ba93ed58e48006e1b524f2c0006cea5b35962004500b0d39261c7a4853140195d4b6ea704040aa4f93a3740212752dba9c1010ae5ceac13b008580036ea6091d8d471070225752dba9c10122dce6ac13b0101ee734a1d5808160119b274c28ae1645182228061ed8540b13a4aa6a0892a4f93a3740a1200cdb3978562a40142c2851d4b66b2c4208aa4fb35962114100cd9ab87456321041c4816e734a1d582803739ab04ec140500dcba98765432103ec5100032f4e5e158a90052d144100badc1370548296554511002cf702a0589d2550915400037dc5ba914820650c691001d2098f42f2a5451d1b40000c9ab876543210000cba9678543210000cba9856743210000cba9876243510000cba98765402130745,
    0xbcd1a8967435205dc0828036f0661d9500a8cfd0803000bc198765402a30081] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x112 : RangeOK 13 data13 319 data14 112 120 :=
  rows [0xeb8437b52001500dcba987654321040400e00372ea61d950c840ff0061752c9adb10825004c6e2a3995b0d004a20c40131b96ed464a0826088343a960ded484521d4b2af4642484ea5935b62140a000c9ab876543210000cba9856743210000cb198765432a0000cba96785432100244,
    0x1b93570eca86420958106006e5d4c3b2a1908206100a01b97530e8ac642083880d43269de04840c802c64f1e150a98356f123000dcba98765432104244a800372ea61d950c84105140a000cba9678543210000cba9874563210000cba9856743210000cb198765432a001c4,
    0x3ae90de548005402372ce99505c248b3001700dcb3978562a40142c006e87094f5c0003a01b97530eca86420868101805ec8e43a2b19502be040e017b278f0ac54802b2810a806e59cbc2b15200a360442017b2390e84c6b40ae8111805ec9e3b122d400ace04c201b97530eca8642087850a006e5d4c3b2a190822614c000e7b8b74833040ca18825806e5d4c3b2a190822e20c001b9672f0ac54802888830806e59cbc2b15200a3221c001b9672f0ac548028f88a4800de1cbc2b15206ade244201b97530eca864208a8930186e3524084a800372ea61d950c8411d140b000cba9678543210000c9ab876543210000cba9856743210000cba9876540213000cb3978562a4010545,
    0xc30d6a481000ac32685e1c8005a1934ec324002e01b15638e6a0c52890800ee186b5240800d40322a44df5418ad109005600d8ab1c7350629449c080c00ee8721d95024b5f70207002bc1a6947805d37f4084c00f6872259d2d481ff02a600dcba987654321048c0d459234ec324080e008514da7612f82a8e8207b24685e1c812980372ea61d950c841250b50000c9ab876543210000cba9856743210000cba9876243510000cba9874563210000cba9876540213000cb198765432a0000cba96785432100008ab1c7350629403c8,
    0x6e5d4c3b2a1908252040a01b97530eca8642095840643581ee248406a18e53702c2064c9167a192140a000cba9856743210000cba9678543210000cba9874563210000cb198765432a0000c3708a614b2590145,
    0x21934f02e4002e01b78330ec480b4697800db246de49800a900372ea61d950c8412d040b000cba9678543210000cba9874563210000c3708a614b259000bc198762405a3000091c82674ba530105,
    0x10c729a178003200dcba98765432104c4030800c7414add22a5b023104586394cd0b0902c32605e9c84a1219324f6c028130c72981b61484864c0bd390a44004c6adb5190638a18629810c9817a721888000cba9678543210000c3708a614b2590282,
    0x86394d0bc000bc3659e8248006e18e5342f000630c729a1780033000da81237b5c46956401c61936f24c00468c91b7926002a464398d0bc0203b2461ed848102d92342cf2408550c729a178043086394d0bc0218c326859e4810e0031ce629b5146c089b0470648c3db0904050066dd4c3b2a19082921034c9187b612082a00cd3708a614b25951c20e001e825904ee314b5bf0a3000dcba98765432104d42a8002f6a05cd40b11a559103800dcba98765432104cc50240372ea61d950c841371428000cba9678543210000cba987456321000039ab87654c120000cba985674321005c4] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x120 : RangeOK 13 data13 319 data14 120 128 :=
  rows [0x1b97530eca864209c800a8020b141e04deabd2ce002e01a6f0b5632588c09d800d8069bc2d58c9623027a00630da8178720032000b4238c67ad19575c00cc017661ca84f2d181d9003586d40bc39001b50e291eb8000e402f416589070dea0a1003a008dba967420c1532b408d0c371a920405480160ad44630fb89252816260190c6d300d121b4d326c0085401b97530eca864209f8405005ee1cbc2b15200aa61034017a0e702d498a5297841560698c153020e002f70e5e099690054b084ac0d3182a6044400669b840b52592ca5e1114014e12c827718a5adf8451002cd5c3b6190a068561184017b502e046b88d2a38464186e3524082a80026c4f1e150a98356f0c0a00dcba9876543210504412c030de16ac64b59015d10c800dcba987654321050c452402f0e421d8528975a51888000cb198765432a0000cba96785432100003785ab192c46007c3,
    0x30c35a9204002b0c9a761920017c30b4d16800194326859e4800e801370e4a1d946c296d0055c30b4d16800396186a543080814c335a92040429861ad4902021530cd6a481011a6185eb0c200950c3352a1840548c9167a1920407648d0b3c90215601ea5430820a19232f64c0105586163148c0832c03d6a481041c32465ec9802288c335a92041460619a950c20aa000cb32a87654091d7dc602802f0e42059d289759b18280003ba987654c210000cba9678543210000cba9874563210000cb198765432a0000cba985674321005c5,
    0x61e8355c0800570f41aae0404280027578410cfb28a1188310066dd4c3a2b19082be30140174f0328a6580dad68c14001d930a83cd6e2414230c061b8d490218a0000cba9678543210000cb198765432a0000cba985674321001c3,
    0x6e5d4c3b2a190828a002fb396b04ec001b86d40bc39001b006e5d4c3b2a190829e042801b7872f0ac54802a8811a6cde33a428102c0372ea61d950c84147042a0001b5942d768ca323411a00372ea61d950c84157081a009d32b8561407ac4bc20a802366ad9d083144ca1083200dbc3978562a40153421a00372ea61d950c8414908a200dbc3978562a40154c28c0036f0e5e158a90054b0a6000dbc3978562a4015542a8002f72a61d158c841070c0a00dcba98765432105643120024636b1cd518ac0ab0c60000cba9678543210000cba9856743210000bc3978562a40104c3,
    0x1b97530eca86420ad84050055e26cc2b13818b5a202a01b97530e8ac6420af890a006e5d4c3a2b19082ba2460019743b12ca864e0cd8a028065d0ec4b2a193834a28230c9a178721430000cba9856743210000cba9678543210000cba987456321001c3,
    0xcbd609a38000b1836a60c580188c372a06d8042860db715880444000cba9856743210000cba96785432100102,
    0x60d9715a8001600cb96274581d30a3ac6084032e825e158b50c4e11b00000bc198745632a0000cba9856743210000cba987654021300c3,
    0x30cda81b6000b1866b55c08085002a408db106355ec911860000cba9678543210000cba985674321000c2] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x128 : RangeOK 13 data13 319 data14 128 136 :=
  rows [0x306c4d18b000b1825b68c60060800ea56e1d0834718e71a8000852417cb3ad06935c6c00008e13299ec742549b1c80000bca98742635100141,
    0x1b97530eca86420b0800bece5ac13b0006dd74a6af0400aa011b9674c20ae9244e8031801842b2566cd8938e200cb0c97279a00407864b93cd00205c325c9e680108c031c2f508c6a2559ed0614008d9c547b1362a008c21840299d53226c08f44650a6000dcba98765432105a42a800372ea61d950c8416d0b40dc91476250604804ec55b3a28610994a184201b97530eca86420b586500065d3ec4b28190a35a202601b97530eca86420b1880b432586e1c8408c0372ea59e150c8416f10520039a80c62b154d72344184008f2429b605d2d551106200dcba987654321059448500372ea59e150c841671260000cba9678543210000cba9876540213000cba98567432100603,
    0x431ca6865800ce182534f2c006c60da963900062003dc08a67b5149226c018c020e7151ec758a8029007130d418ac6011a186b258e40099002194a51ec43728c27027030dc18a460152432586e1c8102cc1b6f2a10088800fb7895120ca6240082a2001e2a095bcd683405a14c061b83148c0aa000dcba98765432105c42d000336ea61d950c8416b0c09000cba9678543210000cba9876540213000392b87650ca14000cba98567432100404,
    0xca1d53270002b650e91ab80018802372ce98415d2489f00630091b28673a4d5c033c01980172825e2d8b50c4e100e230d418ac6010a50e6a9938009500272ca19ce935440c7026430d418ac6015250e691ba800d4306b54c9c008880167412f0ac5a982708223001e594354ba6a8819e08c40170482e6b95a0d26b823260d206a990218687348d5c014c061a83158c0aa0a1cd2375005a00066dd4c3b2a19082da1812013b156ce8a18426538610e0d691ab8031800336ea61d950c841710ca000ca0d962418b75335440580160905f2ceb41a4d71062000cba98765402130001ba98765432c0000cba9856743210000cba96785432100604,
    0x143786fa0a001530bc18da6010a185e0c6d30098002ae7619d14f0840111860000cba9876540213000cb3978562a401000cba98567432100103,
    0x617a3194c021430b4cd18601c0185ec53608218001d030acc69761a4571980000bca98742635100101,
    0xc2f229b4404c001b97530eca86420b98430006e5d4c3b2a19082ea130000153a78c28a516e48880a8003a692c598cd36076230201753b0ce8a7842008890a186e0c5d204a10011c3086acd761a4571380000cba9876540213000cb3978562a4010202,
    0x50db9682e0005684b2f415c00714258ba0f60061a1bd07235010a5d0e839928412ae8748d5c020c543640e7aa1068a1bd0732508a450d9039ea8498286c81cf542541437a0e64a1340000cab9876543210000cb198765432a0000cba9856743210000cba967854321002c4] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x136 : RangeOK 13 data13 319 data14 136 144 :=
  rows [0x50de9b862800570c35ad228002f43640f86a001d30cd6b48a001b18668c5d300850c33462e980468619a2d74802a4000cba9678543210000cb198765432a0000cba9874563210000cba9876540213000cab9876543210000cba9876243510000cba9856743210000bc3978562a40101c8,
    0x4236069cd0002c032ae761d098d440dd1c80000acb98731405260081,
    0x3205c6e1c8102a182ce6b5024290094db38612c0000cba96785432100009abc87620351400c2,
    0x100d87b492040a0009cab8137402560041,
    0xc0791b6940214000bc9a876534120000a9cb8765342100042,
    0x306b8d4ac000b301ec625580068c1ae352b00428c07b17894100c0100,
    0x603c8d4ab000b30459ea560006980f2352ac0428c07b17894100c0100,
    0x180f62f128001c60d71a9580016603d8c4ab000d301ec625580070c1ae352b00428c61b178940221000cba9678543210000cba9870543216000cba98567432100183] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x144 : RangeOK 13 data13 319 data14 144 152 :=
  rows [0x608c3d4ab000730461ea558007180ee352b00428c07719a9408120100,
    0xa4f73a35800030040,
    0x32469e0558001dd46a76cb0001a019b7530eca86420bc82063ace0e95d0200c0372ea61d950c84177100a0140,
    0x19234f02ac000e01b97530eca86420bc8006806e5d4c3b2a19082f608190c9a79416043000dcba98765432105f4600c0336ea61d950c841831830000cba9874563210000cba9678543210000cba89674523010183,
    0x1b97530eca86420bf8218432606d9d0200c0372ea61d950c8418108c000dcba987654321060c50300372ea61d950c8418514c0000abc8967012345000cba96785432100142,
    0x436b8d0ac0003b21ec60558002d90f62f0280054c87b19416040a000bca9876543210000cab9876543210000cba7896543210000cba9856743210000cba9678543210000cba9874563210000cba9876534210000cba98765431200108,
    0x32469e0558001dd4aa746f00016eb385a3740015972a5d1bc00153a954e68d8102a5d76cab040850c914781b60805000bca9876543210000cba9678543210000cba9874563210000cba7896543210000cba985674321001c5,
    0x32469e0558001e54a9f472c0016c916187b40488000cab982654071300c1] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x152 : RangeOK 13 data13 319 data14 152 160 :=
  rows [0x863b0dc4a0003806e5d4c3b2a190830e04850c1479a961e00000cba9678543210000bac982673051400c2,
    0x1923034ee8000ec9181a774000b860a3cd4b001932054669d8022a1828f352c0128c81519a760488000cba5876943210000cba9678543210000cba98745632100183,
    0x10c761b8940007000acb98265041730041,
    0x4abde15688002d923430ee801152b82fb456048800adbc89356270416bc60500336e961da50c8418d1830000cba5876943210000cba9678543210000cba98745632100143,
    0x6e55a4c3280224032f40a1d850d669911812000cba9678543210000cba9874563210000cba9876543120000bc0287614395a0084,
    0x1923034ee80016c8151b678008adbc10942502440066dd4c3b2a190833e300b0c149b7861830000cba9678543210000cba9874563210000cba58769432100143,
    0x4ae8be5158002f2c350a184011397a21284a008ab0cd6248102185866a14308122002f2852414dca1b5991830000cba9678543210000cba9874563210000cba9876543120000cba58769432100184,
    0x436f9a0b20460b0dc624810244606db11c08284001c1a6872e1490f5cd1860000bca7896534210000cba96785432100102] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x160 : RangeOK 13 data13 319 data14 160 168 :=
  rows [0x1a196c4702061000dcba96785432106242182182936cf0142001b97530eca86420c58803806e5d4c3b2a190831a201601b9752cf0a86420c788218030c86256941abda9a20c401b97530eca86420c88844c305265e984228001da60716ac90f5cd146000cba1390547286d6645220032e84e4151ca1b5a314a0000cba9678543210000cba98765431200302,
    0x1b97530eca86420cb8005804ee5bc132a0509a0a001e01b97530eca86420cc800d806e5d4c3b2a190832a010f2bae396540089648d0c3ba0045006e5d4c3b2a19083360116c91a18774008e864d3bac002090005e6c120b2c9d3b2208350c9a77580043200adcb85426193076441148036af261d950c8419f048a00dcba987654321064c201c02b6f224d589d005a70813864d0cb3a041843268659d020c800364508ded6a1b1550870864d0cb3a051800655eac3b4a19083161860c906197b40e2000dcba987654321067450c00372ea61d950c841a11488000cba5876943210000abc9876543210000cba9678543210000cba9874563210000cba987654312005c5,
    0x95d27bac10006804ee5bc122b0509a0e001e01b97530eca86420d1800dcae93dd6080136575c72ca8011201b97530eca86420d28045806d5e449ab13a00b5a011b0da619694008e00dcba98765432106dc10480372ea61d950c841b5041a00dabc89356274016e410c002b72d6258811c4d8d043200bdca985473612073c11c002c37208c595d2a591048a00dcba98765432106bc1248036af224d589d005b30498000cd928547b6a1357412c0003365e0916da84d5f063000dabc893562740169c201c01b5c052ccb21669cb083200dcba98765432106ac218000067492ade0d7194b0864000d914735b2a86c54c258002f7296259cd08418d0c3000bdca569378421063c3180036af224d589d005bb0e2000dcba98765432106a451800372ea61d950c841b11488000cba5876943210000cba9678543210000abc89356274010703,
    0xb13a8e63654c18118007806e5d4c3b2a190837a00968740d9b0e008700dcba9876543210724022802772de05950ca814d008b0071ac390d42b68574c02380008f1aa761d52c551009a00dcba987654321071402b0009604eb2c1f5924eb012c00a67d14bc9805237140a280372ea61d950c841c7046000dcba987654321070c11a0006e994e43121cb54b04a843c60ad870270005ee54a29bc31083ae0ac0878d5af0006a043c6ad780039021e3543e80201c0372ea61d950c841bf084343c6a87d00482a1d066bc3024900372ea61d950c841c1094143a0cd786058021d066bc302c10027440930ea19d6d470c6000cdab890562143779c35010f1ab5e001c40878d5af000f0000dcba987654321072c5a000372ea61d950c841cd170000cbad89074216357a47400026804caf51d5a31591e00000cba9876534210000abc98702435160802,
    0x21b7c90d5023010dbe684a81c03701cca10410c001b97530eca86240e788058003eb0a2c59d14e38621140013a285746eb0d8a4884c00286ba11cd0e435bae2510436f9a12a130800ba3147d209586c6cc64040372ea61d950c841d11b00000cba9876543120000cba98765342100282,
    0x6e5d4c3b2a19083a6009600960a46f83153ac3f812510e2dc86b8126086df342540c90436f921aa066000dcba98765432107541a80006da8cb701d522553084300dbca945378621075c21888716f425c1283b8e029246096000dbca945378621076429800336ea61d950c841ed1e00000cba9678543210000cba9876543120000cba9876534210000bca94537862100304,
    0x685d4c3b2a190e3ba0052001b87502ca964f2a38015803e6d4a2c59b1083ce00d200bb12e82d96054613803543681e5258021e1b4c2af100114013b96f02ca86540a48045e01db12408023801f36a52cd618841ef0099009dcb78a65302145ac026a1b4c2af10015581ad68306046000cdab890562143770411a00372ea61d950c841df0498c0db6248102540066dd4c3b2a19083aa0ac181ad683060660c0db62381035021eb563c00218002b44dd300a1a56db3086143d6ac7800431004ed211e00c33adac612c087ad58f000a60009d0142ba37586c55c3180876d71e401a8181b6c47020e2000dcba987654321076c402c02cf25e0997528411f180700bac987426d530150c610c0372ea61d950c841e119410000ba987654321c000cba9876543120000cba9678543210000cba9876534210000cba58769432100785,
    0x1a0f52966b0c438f58014800edd1b82b16244ab2005600f9b528a770c420f6801c803e6d4a2c59b1083d200d200bb12e82d96054614803543051ee25802a80372ea61d950c841e7046800d07a94b358621c7bc1263432d892040951a196c470206a043ca6d0870403a1e5368438210d0f29b421c10c28794da10e094100dcba987654321078c401c0341ea52cd618871e5100b000cba9678543210000cba9876543120000cba5876943210000cba987653421000007a94b358621c0405] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x168 : RangeOK 13 data13 319 data14 168 176 :=
  rows [0x86db181740027643d8c0ba0014b21e865c5000a990f6302e8005600fb9528a770c420f1801cc31e8625d000e990f6302e8015286d01b7580403643d8bac00205005eb64d3c29810a46a083486d01b75804216483bcd0a0214b21ec5d60010a90da2af700100ec90757b80080b64830cdba0a1400659cbc2b16a50823e287086d019b7416a0000abc9876543210000cba9678543210000cba9874563210000cba9876534210000c0a987654321b000cba9876543120000cba7896543210000cba98567432100488,
    0xc91a781740027648d0c3ba0015005e9cbc2b1260d026600570c9a781740031864d3c0ba001a803ee54a29dc31083ca0072017a1530a8e6c438f28038b246861dd002aa1934f02e8016201b97530eca86420fd8205006e5d4c3b2a19083f2085000db42a8472196f10d8215005ee54c2b3a19083b6087001b97530eca86420fb82543241d5e680201c0372ea61d950c841f1080b00dcba98745632107cc2055920c372e8200b0c9b57860101400bc4d9a785361208b44055920c372e8204a01743912ca6e481add8818c326d5e18040d00372ea61d950c841fd105400dcba98745632107d450c0032ea61db5148c0543147000abc97856240d1348c55400372ea61d950c841ff16a0000cba9678543210000cba9874563210000cba7896543210000cba9856743210000c0a987654321b0705,
    0x21b606dc50021d9028f6e300114c87b18174008b860a3db4c004d321ec6558010a21b2cf69000870c87b1956004a843680cdba035021b606dc50201d923036ce810168614d9b700c20640a8cdb3061421b406e5d0400d920eaf700201686d01b9741083000cba7896543210000cba9678543210000cba9874563210000cba9876534210000cba98765431200000ab281654397c03c6,
    0x32051edc6000aac0f360590006960789a2d00092648b3da0c0214321e45ed00421618f2af50021230c14797a81094640a3cbd80942431e056da0524190f02b6e02d00c87917b401805000c0a987654321b000cba9678543210000cba9874563210000cba789654321002c4,
    0x32459ed06000a5922cf68300055619a850c20428b0cd6248102485866b12408424002eb4524d41ca1b1a31091864d0acb308490004e8a15b9ad4362ae21a1619ac49021290000cba9876543120000c0a987654321b000cba9678543210000cba9874563210000cba78965432100245,
    0x6e5d4c3b2a19084020113a178850c20428640a3db8c041443051eda602241920c372e8200e0157b912ca64e802dd8809805d68a49a83943636a21230c14797a8109200abc1490532786d68c5240032e80a059d0e575951680000cba9876543120000cba9678543210000cba9874563210000cba78965432100284,
    0x21b406e5d0009d90f6302ac0053607b9028c002a643d8c0ab0015e586b11c0800e6c310608d80075619a846c20428b0cd62381021c5866a11b0812a2c334c99040d40017b80502ce872b4ca8414a1b406e5d0601c0336ea61d950c841ff180b000cba9876543120000bca9876543210000c0a987654321b000cba9678543210000cba9874563210000cba9876534210000cba7896543210000cba98567432100348,
    0x54361e8258001c0372ea61d950c84203004500dcba987654321081401a0032f6a61cd5904822f101a0061d4502a93cb7886440a8032f6a59cca10542331128000cba7896543210000cba9856743210000cba9876534210000c1493705a82b60184] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x176 : RangeOK 13 data13 319 data14 176 184 :=
  rows [0x3484251cd61b2ea15000700d2109473586cba84c006c03484251cd61b2ea11002700abd8945326071c79400ac0372ea61d950c8420d0068005cba9678d3421083c01a4016f2a4dd361848207007800ad74932c1805b67a403a00372ea61d950c84209042100dcba987654321081c10a40295f2508c61b6c1ed04a100dcba987654321082c219002b09a6dc161074df30944000bca9473586120000cba9678543210000cba7896543210000cba9856743210000cba98765342100002109473586cba0346,
    0x861b9430c0007430d8c6a100229825368c600118c13235a841088609ad9142092000dcba987654321085c408cc12b346182240002ce6b0596813b50c88909825668c3046800059e960b2d0e7421b1520000cba9876534210000cba9876540213000cba7896543210000cba9856743210000cb89a765432100285,
    0x861b9430c0007a86cd3b400007a186e50c30009d0c3631a84008a878d03b400047002db8967a504c1384401350c3631a8400ca6094da3180066430dca18600438066dd4c3b2a1908416028a861ad91420185304c8d6a10432182646b5082510c135b22841300609ad91420984304d6c8a105c0182646b5083500c13235a841b00018826a05b350f6d1c88419825668c3046000372ea61d950084e191181304acd18609411825668c304e000372ea61d950c8421b1580304acd1860cc01825668c306a000372ea61d950c8421d1d00000cba9876534210000cba9876540213000cb89a76543210000cba7896543210000cba987624351006c5,
    0x430d8c6a100228068dd4c3b2a1960442008c017a4d28e0b503871780238016dc4b3d282609c26009a861b18d420065006dba582c94371087401980336ea61d950c842130145304d8c6a104221826c63508219002b44e6dc1618b11f1094400dcba987654321088c35000372ea61d950c8421f100700bc9785624da03148c403c0372ea61d950c84225101b0001ba98765432c0000cba9876534210000cba9876540213000cba7896543210000cba9856743210000cba9876243510000cb89a76543210000cba96785432100388,
    0xc91479a160007648ab3dc00005c3269e05580055922836cf0100b0d4819a761814000bca9876543210000cb89a76543210000cba9678543210000cba9874563210000cba7896543210000cba9856743210000cba9876243510000cba98765402130148,
    0xc9141b876000b640b8d3ac00074305a69d6000719228370ec0046c81719a74080c864dacb30040a324506e1d8400d9228370ec20430d4819a761830000cb89a76543210000cba9678543210000cba9874563210000cba7896543210000cba98567432100245,
    0x10c995b606000786a34db0c000ac351a6d860005a1a8d36c3010286189b430c086086a40dc3b0805c35206e1d8408ea1b42f0d020c001b97530eca80427138830d43685e1a043800372ea61d950c842291160000cb89a76543210000cba9678543210000cba9876540213000cba7896543210000cba985674321002c5,
    0x864c0d3ab0005c305a69d6000380372ea61d950c8422b0031a80b4d36c0034435026d9e020500336ea61d098d442271860000bca9876503124000cb89a76543210000cba9678543210000cba7896543210000cba98567432100185] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x184 : RangeOK 13 data13 319 data14 184 192 :=
  rows [0x2a34132d8c000e01b79530e6a0c2491a8007806e5d4c3b2a190845a002e01b79530e6a0c24917800dd468265b18009c0372ea61d950c84231003100cba985674d23016ec00cc006ae51609b5c0f1b500b100dcba98765432108cc04c40372ea61d950c84239083400dcba98765432108dc2150c36318690124001b97530eca864211d8498186c630d202680036f2a61cd4184923d0d2000cdba94782635108a464800372ea61d950c8423f1d00000cba9874563210000cb89a76543210000cba7896543210000cba9856743210000cba9876540213000bca98735061240446,
    0x21aac350f0000f0d561a878000f86ab0d43c000dc35586a1e0009ea1b4f012c008a01b97530eca86421208026d4369e025801940372ea61d950084e430145304adb186082218256d8c304190c12f6069822886091b62d412a4001a3896745dbc207fc551000b2a2da51f4d442531d40000cab9876543210000cb89a76543210000cba9678543210000cba9876534210000cba9876540213000cba7896543210000cba9856743210000cba98762435100388,
    0x190f2342ac000ec9141b678000b863c4d0ab000ac326d5e01840521936af00c2069516819a6c1054000cba9876540213000cab9876543210000cb89a76543210000cba9678543210000cba9874563210000cba7896543210000cba9856743210000cba98762435100188,
    0x2186b5e450000d0c35af228000ec81b18756000b640d8c3ab0007c35586a1e0006cc129b062c00b66094d9b1602a6000cba7896543210000cba9856743210000cba9876243510000cba9876543120000bca9876543210000cab9876543210000cb89a76543210000cba9678543210000cba9874563210000cba9876534210000cba987654021301cb,
    0x3206c61d58002d01a8f6e30001cc81a797140023640d8bc3a0810c31e55e82040c590362f0e821428078d7b1412a0000cab9876543210000cb89a76543210000cba9678543210000cba9874563210000cba9876503214000cba9876543120000cba7896543210000cba985674321001c8,
    0x101a8f6e300014c81b178741005000cab9876543210000cb89a76543210000cba9678543210000cba9874563210000cba9876503214000cba7896543210000cba9856743210000cba98762435100088,
    0xc81b18756000b406a8cd3b000732069e5458008d903632ce81006c9141b9661821000bca9876543210000cb89a76543210000cba9678543210000cba9874563210000cba9876503214000cba7896543210000cba9856743210000cba98765431200148,
    0x30261ed45800398228f712c00350c1a778940025860d3bc4a0041b01dc66a5020c218ed334283102c07699b141a80000bca9876234510000cb89a76543210000cba9678543210000cba9870543216000cba789654321001c5] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x192 : RangeOK 13 data13 319 data14 192 200 :=
  rows [0x30451ee258006980ee371280064c1147b8960038608a3bdc404184306a659d022061a90370ec2016c1147b896100e860d3bc4a0840c3069de250420ea0ec3719021830c1a778941281000cb89a76543210000cba9678543210000cba9870543216000cba9876543120000cba789654321002c5,
    0x640d3bc8a0011b206c61dd000a5903630ee8005680d47b916002e860d3b4ca0019c3525e681800e5903632ce810430d461b6980831640d8cb3a0450a0341dee502a819228370ec201680d47b916100e000cb89a76543210000cba9678543210000cba9874563210000cba98765032140003ba987654c210000cba9876543120000cba7896543210000cba98567432100308,
    0x80d519a76000a0040,
    0x604c8db3a000730451ee25800698228ef71010290c1a996740821000cb89a76543210000cba9678543210000cba9870543216000cba7896543210000cba9856743210000bca98765341200106,
    0xdcba9876543210914003c0372ea61d950c84247001b00dcab896745230192c00c40372ea61d950c84249003300dcab896745230193401c4032e69e15890c7423f007200dcba987654321093c40c00372ae259d148c0651107000ba9856d473c21078443c00372ae259d148c06531550000cba9876540213000cba9856743210000cba9876543120000cba9874563210000cba9678543210000cb89a76543210000cab89674523010287,
    0xdcba9876543210954000c0372ea61d950c84257100c000cba9876534210000cba9874563210000cba9678543210000cb89a76543210000cab89674523010085,
    0xdcba9876543210964001c0372ea61d950c8425b000b00dcba985674321097400a80372ea6159d0c8425f102800dcba985674321098440e00372ea61d950c8426310a8000cb89a76543210000cba9678543210000cba9874563210000cba9876534210000cba9876543120000c9ab876543210000cba7896543210000cba98567432100188,
    0x34168a05ad0e5f269000b00cdab896745230191c003c00369609852e4f1e6b001b00d05a2816b4397c9b4009c0372ea61d950c84265008a003c9a78b614d52099c02380336ea6099cc14524d009a000cba7896543210000cb89a76543210000cba9678543210000cba9874563210000cba9876534210000cba9876543120000cba987624351000005a2816b4397c01c8] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r13x200 : RangeOK 13 data13 319 data14 200 201 :=
  rows [0x372ea61d950084e7b000300dcba98765402139e4001c0372ea61d950c84271000b00dcba98765432109cc003c0372ea61d950c8426f001b00cab896745d321094c007c0372ea61d950084e77002700dcba98765432109d42a980372ea61d950c8427d1559000abc9876543210000cb89a76543210000cba9678543210000cba9874563210000cba9876534210000cba9876540213000c9ab876543210000cba7896543210000cba9856743210000cba9876243510000cba9876543120024b] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x0 : RangeOK 14 data14 185 data15 0 8 :=
  rows [0x149b9e87640096a432dcfb8005952196e7dc008c84752b91a4ee58b005a048bc6281b90c08a400dcba907654321800dbc52836a1794000dcba987624351000534d68b2a719c00144,
    0xc16e2d753006869830cc620081d8f4a71284041ac7bc99522088543de68a90045260f316ba9824458f7932a441303821cfa5060a05c1e62d7530508e0f186bc30384037b2ea61d950c84001304a003cba987654d21000d1ba98765432c000dcb9a87654321000dcba987624351000dcba907654321802c5,
    0x807ebc4d1006829730d3e48046423b4d256b1adc048210207529e6d1ab0105a9738eb65808643b72ea61d950c8400128a400dcba987624351000dcba907654321800582a9c74d63b0100dcb9a8765432100184,
    0x32074e6d18001d903b34e68001680d59c73a000e640ecd39a0007a0364f6d180299813ab274c066080d93db4603a000dcb9a87654321000dcba987456321000d6ba987c54321000dcba985674321000cd7645ba89123001c5,
    0xe54a3b7d00059d8e52c3740501b9528edf40290761bab1cd0158189cd12ba00cc000da9cb86732540100d61708ac3452b90142,
    0x38f6965d280165c7b4b2e9402b1ae305d4b8023471e52cbd902a462eca3c70817034a961cf841505a5035c6ea0ac07518cd9e206066940d71ba833035cb16b8602806e4315d7aa1441007c3a41d059b28600da9cb87623451002c2,
    0xc0737d5a800a660d94e3cb008e3025cee71804b1836538f2c02712196dc9a201586039bead400d23025cd6698104e432db93440a90c0737d5a8058490cb6e4d102e0306a1e5f482a0b701539a44158121b82d7c80cc0b0da169e308a8586d0b4f184702c3685a78c258120c39c9b6201c6039bead410133025cee71880b241873936c4070c0737d5a8280600d61708ac3452b90541,
    0x28bde714e80076e479f5700005ca2f93db640059517bce29d008e38af6694d804b1c57a736c80260e2bd9a5360134715e9cdb2009c28be4f6d900561c57af27480660a2f93db640350517ebc9d201e028bde714e8143145f27b6c80a90a2fd39b6405c000bcda987654321000dc9ab87654321000d7ba98c654321000dcb89a7610325403c4] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x8 : RangeOK 14 data14 185 data15 8 16 :=
  rows [0x1237ab9ce0001d90bc16ed4008e30671da54804c18338ed2a4026921782dda80158b09e6d4c1019858648b76a00d42c27935b040781237ab9ce0040d90bc167d40260c85f0b6e20143242f05bb500a9121782dda805c090ba6d4c10360600b4f6dd028c02b7ae2715040c9d8030ac000d0ba987654321c00dc9ab87654321000cdba98674523010403,
    0x1519a5ce6c001d72815cdea002cd139e70c680cc1ca94773a006a1459afc30603c072c51dae803a04139ef2d60280e0b71f968c158104e7b8bd4140300dcba986745230100dc9ab87654321000dabc987654321000cdb89a670123450244,
    0x1ca05737a800b304e7b8bd4060372815cdea03208276e13850b4d9c281a0d80eba2571d207408273dc5ea0501f030ce25d084300e69950bb42dc7202921c000dcba986745230100dabc987654321000dc9ab876543210008bc9ad673254010204,
    0x51de2bc79002ca8ef15e3c805634861725e8040fa2bcf9364033051d72bce901a828ef15e3c815214778adf240b81054b9c7ae0a0300dabc985476321000dc9ab87654321000d8bc9a107632540203,
    0x147b4af1e400b2a3da578f20158d75a1e9280103c152e69f38082dc754baa6c0418e3aa5d536020dd75a1e928010738ea9754d809320a95f8f70051411d67592ac49ae201b814668bf2d4d900b228ba1f074c0660e3aa575d2035051ed2bc7902a44152e69f38280f5c60ba5681418e3bc574b210190edcba987654321000c4099c778ae9642231ae2d3cb74112471de2b5a908986b8f2d4d90480dc754aeba42423504c7b9ce1222007cba98d654321000dcb89a7610325400dc9ab8765432100603,
    0x28f395e6c80165479caf36402b00ca1397ce55063a81f816270ad3e5e900d428b7061f8c074145b830fc603c0d75a1eb280403c152e69f38202f5c60bad68101b054b9a7ce0a0382a5cd3e7056038f295d6c84066a0dcbb358204ce3ca575b21118da732e186089238f295d6c844c34a961cf842407a5035c6ea1211a8263ecd70911062d9d44f3126b8806e2e01054b9a7ce280a0d4a2076ec9538b10eca033871e681485091054b9a7ce28c000dcb89a761032540601,
    0x76838de53008301628e72c90435f983721500edcb89a76103254014a00c3b72ea61d950c84007350000dcba986745230100d8bc9a107632540102,
    0x20769de348029b841eaf36402b081da778d201a4d60e4a9b30103b06a1f54d808336d843925c041ac1a87d536020e0ce54d810b327a690ec09174186792e80661d4265af80035060d43bae901d06837254d980f0103b4ef1a4090d720edc9a2054840ed3bc6902c220731de6c81703418678ee81419a0c33c9740a30d0619e4ba088c306f1dd24844918378ed2a42261720edc9a2201c0ae58d410b327c690ec8852e51db8354480681da778d2248200dc9ab87654321000d8ba9c105432760642] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x16 : RangeOK 14 data14 185 data15 16 24 :=
  rows [0x1c2f8bb2540059e107abcd900ac516e0c3818081f6823384d8041945b830e06020dda08ce136010e51c06716b008d28b1e38f440661c2f8bb6540350a2dc187e301e04163d71ea8180c36b2fa61d950c84005060c82c7ae3d50320c163d71ea8280f6823384d8141945039c7ae0a30e1709d5ba088c7030d59ec844c027b2eb61d950c84005170000dcba986745230100acbd987654321000d8ba9c0145236700dc9ab87654321004c4,
    0x38f12e4ed00075c7897276802b145b91c6e201d0a2dc873e101515140ef1be00ac20a95fb34c05a0e4315bd8a033072185ceda01a8516e471b880e81ca0573b680817cbb28f162040d72185ceda0224b90c2e76d01523496862dcc100ee502b9db4080b71e25c9da0406b8f12e4ed02131c86172f681188e502b9db40a037281adec50511390c56f62828c20a95fb34c1580e502b9db40c03d25a18e7306603940ae76d0480dc86173b682483054afd9a6128282a57ecd30960390c2e76d04d034968639cc2700e502b9db4140372185ceda0a20b90c2e76d05501ca0573b684806e430b9db4240972815ceda1401b940d6f628a089ca0573b685804e430b9db42c0809c0,
    0x71e25c9da000eb894e6d72805601b8536549cee28302101d082e75c3da0168390c2e76d00d41ca0573b6808176926adda0040d7129cdae50224b894e6d728152355f862e481980e430b9db4144100d620894c571b3a00d07613ba52849c00da4c31205b978602c3,
    0xc1c69b374002e60e43bad9005330721dd6c806918390eeb6403600dc29b2a4e7714180f80e83076d5e1a00a898c213af680561a6109d6d402d0a2e87d1c3019851743e8e180d4183b6af0d0074168ca7c1b2040b64e30d9b8020721b2df06c0201e0a95f738c1016c1d6735a80826d6083eb4a04154152bee718280d0f5a2d780144545d0fa3860a3083de4a652056041751e2eb8300d82f8e6b50180cc17c735a80c82d3084abe6066069842559304055813a772cc222807d340b6850f8da21188a830274ee59846420a95f738c2407054afb9c612414365be0d809413184275ed04a410ee1b8354258087b6ad1c013404365bd0e809c021b2df06c0500d0ee1b8354288361cd3a2861540003cba987654d21009c1,
    0xc27bd17952e408a17804cb0721dd6c80299838d366e8025961b29c6c20138b0d94e36100ac3076d5e1a00a8b42e8f9184066168ca7c1b20489b0d94e3610286586ca71b081523a808f1b441460c09d3b9661114e25a18d730920da1c876b285104149a6920f739ec042d1814003c4a91705bd2860002ba5873946c1d00624a517d9b0c8303c3,
    0x38e29756c8007642f1b5384005d2178da9c2012c7129cead500ac485e36a708069242f1b5384036123bcb8f6001d0c1da079e2016838e296d7480d42c3a534d840740e58a3d5b0040b71c52ead90206b894e756a81125c4a73ab540a90e58a3d5b0080b71c52ead90406e0ed03cf102b01cb147ab601807a2b8fd6520cc072185cdea0920b894e756a85105c714bab64402b2178da9c2203400d07613ba52849c05c1,
    0x2a334b9cd8003b04e698bb4009560e34c9ba0053416e3f2d180a0e0b71f968c052305b8fcb4602a282dc7e5a30160416e3f2d180b0689cf386340660e54a3b9d00350a2cd7e18301d05166bf0c180f01cb1476ba00e80c61a997d4078083da6c4e20403c16d3e2f18202ea334b9cd81019519a5ce6c080da8cd2e73604073184265f5020998e01336e81218c61099d740924a273ce18d04984139ef2d60280e09cf796b0144504e7b8bd4140300dabc987654321000cdb89a761032540682,
    0x301ea65cd00a234186713a81019c0c356792213071ed5c29a10a83076a61cd086818f81322e84407519ccfa64223001c0] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x24 : RangeOK 14 data14 185 data15 24 32 :=
  rows [0x60da99374020c30d64ceba01601836a675d0809b2808f9b44423060da99d742124306dabec4109851643e8f18a00cc1b533ae8504460db57d8828300240,
    0xe3bcb8534001d60e34c9ba0017700b4e6dd00471838d326e80259c02d39b740130e0169cdba009a700b4e6dd004e1c778a729402b0c1c69937401a4d17e29ca500e868bf2e49500b0345f9724a8058394043cda602c2d17e5c92a016838ef2e49500d4345f9724a80780e3a4b93d40641c2ae187d3036038e92e4f501d0018bb5e93200ee4541d340300dabc987654321000cd61352b8497a00502,
    0x147b4af1e402b161c8d9b2601b0b09e4d361010601f6d03a36428cd9066041bc1562db8602b0e0ab16dc3019868f483d5a80d4147b4af1e40892a3da578f20548b0e916cd402c258731ee248170033b584d4a612de8005084cea023d6c105185cea070b28500ee41535b84280dafc334ca4180360eb3da490c116c8b3daf0060c01060bada41ceb1740f282800badc984567230104c1,
    0xb0419e3cd01065820cf36680b014738af5e44231609c79ad2213000dbca986745230100dcb89a761032540102,
    0x385ecb296400b3a8cb31d86012ce46b3cd0900d2622b4f5ec0101f115a7af60081b8930bb7cc0443c4985dbe60224b2769e0448121b126176f980985b88ed270a300a00cdab894567103200cd31657984b2a000dc13564897a0b20283,
    0xe0396bad400534a605eaf3004b3a70075ed80271c072d75a801a4d86e3ca470121b26f1e0448101f126176f98081b8930bb7cc044364de0c93802434a605eaf30130a5302f57980a19c1277a28c0584c4e95d8b60301b26f0649c01a099378f0224100f8930bb7cc080dd6894e3c7040cb26f0649c02099937830e601059ac109d2740838c4985deb6048606f65d4c3b2a19080121230c9bc79012092486de3ca470501c36f1e2538284433a19c086cd256b439104aea072d3160898701cb5d6a0468358213a4e83014c9bd138601c02006cba987d5432100781,
    0x681cb75258029b41acfa9240239a0d67d492012cd0396ea4b009a68359f524804e247ad75f0002b1a072dd49601a494b6cd5e00203ca5b66af00103740e5ba92c090da072dd49604c2d0396ea4b02c2681ca575b01a0b40e52bad80d81a8d679c120807d46b93ec00406e81cb5d72020d364305bad01071c0637a85412c0009047d2a13b586c04c1,
    0xe0394adb60053701ca56db0069394b076de004a388ad3b7d00407c4569dbe80206daf60e94a0112593b4324e0090d69b2187ca050ce1925bc7002a4705b4e8a181612d36430f940b81a6841cd700603d3420e6b80320e984135f201a0b4c209af900d8188ad3b7d0080764ed0c938041369a10735c0280f9e06b1894142261da4d56811a0e0ba29d3108e06984135f2049434c209af9025800164ed90683d34ba1c8c0504874296be5a3509872408788ad3b7d0210ce093ab164109232768649c0a09016e2b188d3a5c4343d30420740] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x32 : RangeOK 14 data14 185 data15 32 40 :=
  rows [0x146dcb37a400b3a174649c200a6d0ba3e42100ac6818df2150069146dcb37a404a2a36e59bd20449d3082eba4024328db966f48152340c6e93880b0961da2924605c0d3240eab80301a8db966f4819074c20bae900d05a063749c406c006d4b58c23e0179a0ec22334c903aae01407a4277ca140a1109b1a650c42d3e780cc2a2340c6f90a82261a0637c854115030ed4a6b208d058768a4918470340c6f90a824a1a0637c85412c00ae43709db6825c10dc602b4c20bae90380443dab4f602118c9e5476b1109203284c691d58bf26016426145da30e0628300780,
    0x145ecb37a400b243da0f74a015891db5e7c000d228bd966f4809454709fa76c05912b9c37ae8040d0c975628ebda34100b410ca476d79f000a1923b6bcf800584c5987b1e40403e2cc3d8f2020343b72ea61d950c84009082621ed07ba508a848edaf3e0046814649fb36c238043da0f74a125000cd2470961a3b580401,
    0x10ef5583a801648779ed680027043bc0f74a0158d21eab075012190ef5583a80945d784b23640886a2f659db20449b5e19d4c2026110ef03d5a8152146dcb3b640b81cb1658fa80603517b2ced90320f184135ea01a0946dcb3b640d80a2f659db2081971e52cad9041c10ef03dd28246349687ade01406a2f659db20a11e013bd92a08987009dec9504543804ef64a82341c0277b25411c021de07ba509287018dea1504b0348781ce943015a4b4f7d021c0206c0,
    0xe25a1db78002cf1a506db40029a1e9739b480487c4b43b6f0025187da2c536016462ba4e8f40110dd708767a00893c8ad3b7900486e4658c3d90403e2ba4e8f4020361a9339f4c104d0d499afc6082cc5749d1e8048653741e06b82490339289ae2435c4d43909c086a4ce7d30501f1b106a540288b60b2b8dd41581c6481b57012c0008cba9d7654321000d7b618ca52349004c2,
    0xa2f73b9c4005971c25e9da009c10f6d583a8056349687ade00486e2b59d3a40251d25a1eb780141e8962f5bd00b075d6a33884080ea2f73b9c4040d517b9dce202a438ad66cf1020374568b2f9c2581ae30b92542288007298bad3106c5400dc31657984b2a00342,
    0x71c25d9ea002cf0359ed248029b441cbaea40259a1c334d64013821ed7b5a000ac70359ed2480691c709767a804a323ab781ce040d098e6147b2dc5a030e4104dc709767a8089323ab781ce050c71c25d9ea02a4705b4a0e9816131b9e352a4101ae384bb3d40819c6e78d4a904136883975d4820b3441cbaea41070e384bb3d40a11e6a40cd38051153e146b70828c3438669ac82261c174273a41150d0e19a6b208d070559eb10848c087b5ed68024a0014f0b79a2846d3c1e8a0938e12ecf508905c709767a848838e2d3cbb429040780,
    0x1c709767a800b38d12fd5a800a6d1709ace2009638e12ecf50056346a430b9c03498d12fd5a8040d71c25d9ea0224e8b84d67101431c709767a80a918d12fd5a80807c6897ead40406b8e12ecf5020671a25fab50104da2e1359c4082cda182e07c056068d4861738468002c96453a30db5e8391c02007abc26d80349150441,
    0x1a072dd49600a6d06b3ea49009668359f524804e384a41ead402b1a072dd49601a404deb816ca90375203c091432b4c596dd20a4380502c40ae8762043b1cd950dc0b2351ae7b00c080fa8d7279c0040dd0396ea4b024368359f5248143386481f6d40a91ac941d278080dd60c4e39a041670d48616b820e340e5ba92c2261a072dd496115030edab26408d07018dea1504b0340e5ba92c29041db97530eca864200592019876d59320c80824aae3719c0550f819340200dc31657984b2a00601] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x40 : RangeOK 14 data14 185 data15 40 48 :=
  rows [0xc37aac990014da07d564c8012cd0ab3e62100ac186f5593200693404cafaa40591a072dd4960486b0de2931402a47325064ec020b0c3789ae90234061bc94d6412c000dc31657984b2a000d7b618ca5234900282,
    0xe15a2cbd7002ce85d192708029b42e8f908402b1a0637c85401a4e15a2cbd70128e85d1f21080b239460b2f5c0893a6105d7480486e12907db502a4076e5d4c3b2a190801e111809cc327b4a18f7041c84646818df215044c340c6f90a822a061da94d6411a0d031be42a09286818df21504b036c1478c902815a6105d748148221ed5a7b0108c076e5d4c3b2a190801a424808e0ad75a625193c0590981876a53590c0883b72ea61d950c84011340200dc31657984b2a005c1,
    0x877aac1d400b243bcf6b40013821de07ba500ac690f5583a8090c877aac1d404a243bcb4f6002c875e12c8d90221a8bdcee710112487781ead40a90e2b59b3c4081971e52cad9041c7009dec95044c3804ef64a822a1c0277b25411a021de07ba509287018dea1504b0348781ced42815c6104d7a8148200dc31657984b2a00481,
    0x80d67b9d200a690de6b4c1008e486f25e30804b18338f52a40260c19c7a952013490de6b4c1009c60371ea54805c101acf73a40348c19c7a95201b040936edcb00f0486f25e308143319283a4e010178c109d274080cc64a0e9380406e3042749d020383b72ea61d950c84013081900cd31657984b2a000d6ba987c54321000dcb89a761032540403,
    0x180e73a9340260c1869b3d42282c6390ead41201c876b5a608903180e73ab50500d8c107da94280c00dc207496583b1a0181,
    0x304adcbe600530676c4d58811a2bb01602e06095b97cc01a4304adcbe600f0056c3b101a0df62c87604986095b97cc02a2304adcbe60161201cde6f301610162eb8524334d9c811084cc6084e93a044618256e5f304b003b72ea61d950c8401721184039bcde61092076e5d4c3b2a190802a42618c109d274280c00dcb89a7610325400d6ba987c54321000dc2470961a3b5803c3,
    0x7094bed2d80167805a76f280239c20f3b79401580e70816bd93452ac064480c33b62ea441d9148c1b140300cd47021ab3859600a937051cb482d600dcba986745230100165dc3a084b2790144,
    0xe15a2cbd7002cf082e6d4d805602bb60515f258cac03d024c0aed3741b50c29680140b10079adc22b0d14b64191130ed132b5a008a876811da5084b000216b852e7718c9c11301100dcba986745230100cd74203ba1968500dc356179a0b28400dcb89a670123450204] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x48 : RangeOK 14 data14 185 data15 48 56 :=
  rows [0x60de3ca49005332059e6c48044d8378f12a40324c1bc7949201a260d84ac930181b06a1e57480e0a43349b8500855219a2dc48052890cd16e2402a4306d9e5248202e43349b8501055219a2dc48092800d9bac87654321000cd3708a456b21900dcba98765431200303,
    0x3405a68b0c003643aeb95d2005960d43cae90053690f4d0628044e4334790980324c1a8795d201a2001e65c4b398d27a08c104d92c0f3a240a06c1a879d52051260d43cae9029148670b692014a24335b90480a8443aeb95d2054890ce261d40415306a1e5748228a43385b4901251219cc49a2099060d43cae904d0306a1f54e0282a43385b4904850c1da78952282290ce16d24141410ef0564a8a120373a01cd52ad88641d324100d9bac87654321000dcba98765431200602,
    0x1087562ec800e4878275f2800b341b8c47c200a6a0dc623e100d15c71a6bb28082e837188f84114541b8c47c20990a0dc623e104d031c026f5d0280e837078c98141541b8dc6240a4221ea5c7d00528506e311f082a0a837188f84152043d813b4e115063d40bae808c169b2d7045846420d96f93682521abd465702144163d40bae80a810572149ac5be8e3002e2a810774dc9aa22410edcba987654321007491258e0137ae850078134c49c22822c09a6e412142131c026df50a8082f12a414cb45e1b88d2a4000dcba98765431200701,
    0x3041ca6b50003642f59d3aa0059c01e9d42a00c910e6874d38112702698938410558134c49c208a2c09a624e10494604d3127082643026989384134181d22d4480aa02107cea9d08a810e74eb8504640876971f80252043b21d58e14412107cea9d0aa010bd674ea8c04432d2a414cb45e1b88d309000dcba987654312000cdb0547398621a0442,
    0x30769e5248029a4345b930802b0c9861d3b0042694cd76eb00221864e91f2ba5085c305a206321a2dc984115000cd65930ba481270049bac2705d381600cd7a42b0591836004965d107ac832b0184,
    0xd12e9a075000e90ef4d03a8016487781ea5402b121c2da98401a2c7e94d8b10106eb8d974ae008565ec71534804c58930d61ce040d9107cd6e20216692c8f53d8110e470839b5c089321c2da984052290ec162d40294690f03d4a8150887781ea540a91a25d340ea080d21de9a075040c884d36e71020704269b738810582134db9c40918109a6dce20494084d36e7102680435a78b28141821ad3c5940a18d21e07a9508a110ef03d4a84543487965e80230523841adce24900700,
    0x48ee0713380074877a681d400b22134dd9a4015860e19d4ca00d163f4a6c588083437b015059ea48e2c1f021591dc0e2670206c883e6b71010b2470839b5c0893a20f34d84049490e16d4c2029108314ee75014a348781ea540a8421b2595cc054810629dcea02c848ee0713382034877a681d410322134db9c4081c109a6dce20416084d36e7102290418a7b368123020c53d9b4092810629ecda04d064838db6a02814435a78b28141820c53d9b40a1810d69e2ca0542684d0f631045084269bb34822a1a03cd59241182001cba98765432d00781,
    0x1a25d340ea001d21de9a075002c90ef03d4a805624385b53080345aa5c374e60215d20539ea10131692c8f53d8110f486d7a9e4089219ca734902da16e419824a4870b6a610148a4385b53080a51a40a3d346054221de07a9502a469028f4d181640877a681d410322134db9c4081c109a6dce2048c084d36e71024a04269b7388134021d2595ac0a1852de7a1b308a110ef03d4a8454380e49ab502305a40a3d3461282002cba9876543d100601] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x56 : RangeOK 14 data14 185 data15 56 64 :=
  rows [0x10d92cae600ac076e5d4c3b2a190803e040fcf8b1a962020d0ae2d3951c47860b0bc09881fa85b708c1526e0330268e6083da4c0143624c35873810371261ac39c0859ce3659ab2044910629dcea0294086c965730152183b066b501058c1d22958608a410629dcea048c08314ee75024a0418a773a81341a3c40ed4a0a0cd1ea05c62050c30748a56182a104364b2b9822a1b5c2ad040128210629dcea0e80002d465b769ca10b87a402a05a86f18dca035361c904a08314ee7508680418a773a84a4121cc2858625400edcba9876543210084c20887b41e694628020c53b9d431800780,
    0x87703a69400b2420bbd3580158a0ce261d300d169028f4d60070884177a6b003a0a5bcf8374024321dc0e9a50128e9028f4d600b0884177a6b005a043b40f38a04c210269cdea02d01082ef4d601702873439894101a43b81d34a081910a92ecd6041608134e6f502460409a737a81250204d39bd4099010269cdea04d010ee074d28284683385b48c152043b81d34a0c09002cba9876543d1000dabc98765432100582,
    0xc1c87b59200a643dc86be00103a1ee435f00090d0e037adb0050cc6109db9402924380deb6c016121ee435f00101d93703a4e0081a8701bd6d804266408de93c021621ee475b001d01838d327681058c1d82934608a460e34c9da049430760a4d1826810e01b7b2c180ac9b81d2700c0960e49c1d3061221ee475b003c018c213b72821248701b97cc10a24380dcbe6086170315698c8464183b05268c23408701b97cc128263084edca094821c06e5f3050898c213b72834218d481c270200d634a0edc81102b1a546f600901590237a4f050188701bd6d82c040840,
    0x4863a13688022d8334fa9240154c19a7d49201a8c06e4a9d30161301ce7526810998334fa9240a51219c84da2054800d0ba987654321c00cd289a16503b7400dcba987654312001c3,
    0xc60e4d39a004590874ebe500265833934e680155419a2dc460158a0cd16e2300cc3067269cd006a283345b88c04d147bcd018a0291087c3d4205ab1e69024122683345b88c1320c19c73b4809a000dcba987654312000d0ba987654321c00dc7a98b654321000cdb0547398621a02c4,
    0x2971e38f4800374b8f1c7a4005963c48ead0005341b2ef2560081e0d97792b0042706dd5ab88026063c48ead0014341b2ef25600a4b818532e4c0949ab027d58e064883da6c4e50412c1b2ef256028158f123ab40190987ab1cd420d40e0169c24306c041eb572e205092971e38f48403506cbbc958209263c48ead0105161ef42b50889403788e99631d06e4031226000da0c931654827b0541,
    0xa8e35d7c6000de831659f4800eb2b54f9a0800b2c1a8779d200a6d062cb3e9009c656a9f341005620d96bb710040ec1a8779d2028660d43bce902d0063945329f6a0d84862104ac1a8779d20d800063b89a7d52c41000da0c931654827b02c2,
    0x3a8a1f36d40037a04d3c378003a72ed1b59a002ce84e1758b0029b409a786f00165a04d3c378013821ed7c59000ac75143e6da8084f409a786f0052521629adc404a490b14d6e202d069038f64d81920178984f52a61c32c2f082507e23a658cd41b900cc20c643506cb981a8121a8365cc0d8090b14d6e20a1210f6be2c80b10242c535b88680921629adc4344000da0c931654827b0501] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x64 : RangeOK 14 data14 185 data15 64 72 :=
  rows [0x2db9226b4000748126db7c200a660e43bcd900594858a7369004e20f9ab5710040f06dd5ab8802600db5916207cea4380cc09c10358ec7a4050c80c33d7a604a440619ebd302d0206c8df1b019235039a6cc4104a19cb22c40fb74870198418c1f356ae202815024dbaf44188880c33d7a60c8440936ebd106a02030cf5e98360101867af4c28488126dd7a21444004cba98765d321000da0c931654827b0502,
    0xa582ce3d7000deb401f565800ea960b38f5c00b2c7019d5a800a6e062cb3d9005970134e8de004e32b54f9a0802b106cbda9580207c365de08a0109e1b746ad0009818e033ab50050d86cbbc1140292e06139dc40252700b4e121816802b960906cdc327583706488365ed4ac0502f0309cee203213805a7090c1b001bc30ad46f96481218913041b2f6a560a016960b38f5c5082c7019d5a82c0400da0c931654827b0581,
    0xe5bcb6352001bd2071ec9b001d10ef4e03a801672b94f5a08016443bcf8b20013821de07c9500ac693e0f4ad0084f481c7b26c04c01b6474cb18e83d2019813265729eb4100a4a42c535b880b4043bc0f38a0648d12e07c95062210ef03e4a8350243ac987501b0121625cda81444002cba9876543d1000da0c931654827b0402,
    0x3487a701d40037a43cf8b20003a21de9c075002ce5729eb41002cb48781f254023443bcf8b20013821de07c9500ac690f2cbe00064b708c2b8540345a246193ca01b0d27c1e95a0109e88296749809834414e7b0804c987d4da10a029210ed394c202d010ef03ce2819230d7868360104a43bc0f92a095021de597c004c861f52c0eb028174414ba70c1509a20a5d3860a90d1052e9c30622700b1cee20321043b4e53081a8021da729840d80a5d87c2e30822b976cd58a841274414ba70c288843bc0f38a26080780,
    0x43bd380ea0059d21e07c95008d48720d96b004e087781f25402b1a03c72984019240936dbe100d1086f1ca61006c043789270c04c021bd3848604a410de24c9302d010ef03ce281923441ca7150104a21bc72984095010de394c204c861f2c6b50828174414ba70c1509a20a5d3860a9010de9c2430622086f4e1218321043789324c1a8021bc499260d8000e5cd4167a9283b084411744903b25c209219d26b142ce1a5681c898168839764a04d01024db6f842849208437dac1444001cba98765432d006c1,
    0x3965ce8f50006dcb2e747a80074e59c3b2b40059da285ec7b00593965ce8f500469cb2e747a80254e59c3ab34013872ce1d95a00ac7165d4ae80064b9acc36528034584fc3ab3401b0a573ce2d80109b92f0ece50098368a16f19c04c94b90fc5a6029272c51d9ea0224d2ebc61d90209707881ce5412a184fc3b2b4099075e2ac8d10502d2e43f16982a1309f87656815218ae63a5d40c0572c51d9ea0620d2ebc61f10402e9ca17b36c2054e59c3b2b4104972ce1d95a0920d2e43b1698498355ceb8b20280ae59cb35a2140900acbd987654321007c1,
    0xe75b2dca8000ddb7206d4c000d9cbb26ac5400b21631a9580e6a4dd21e809a72b9d69640084c1bb6e08eb1411c642f0264e195dc4720224f4868d923014a38654b431c0a91c1262c58805a064d03b8e9054270ace69938310784e735410190983c40e72a0d40e093162c406c072b98d16c0490433b6e680984d1d602f126064b30d9e809c0704d362590828b80e5b29044340c9661b3d0228200761395dc82a4b00541,
    0xeba5591c2001b72ec9ab15002ce0af16cb9809829721f8b4c0525a7ca349900825c1e20739504a860f39684a826434f94693201509a7d4b038c0a90e1c4395d006423ae9564708402dcbb26ac542092eb43bd1841241a5c8762d309306a9b8d76405015d74aba3042812eb43bd184324000cdb762a95018340441] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x72 : RangeOK 14 data14 185 data15 72 80 :=
  rows [0x1ca6b347ac0036e5359a3d6003a729acd1eb002cc903de768802c9ca6b347ac023521da4d968012a90e2bc6d1009c394d668f580562481ef3b44032521da4d96801a290e2bc6d100d853942ee758084dca787572c04c0e534ba3960264db269e70a014939748eae5811264090773ac0a5120483b9d6054890241dceb02d049385e7688402e481ef3b442054e5d93562a1049a7285dceb0920b94d2e8e584982db503aa60280b24e03bd96140990241dceb0a144903de368851124090773ac289120483b9d61c4000bcda98765432100781,
    0x29720f8b5c009a19db2e1648a7034c0f805962d096f39806482f9c324c5a9209742501a209edb05324a8617c02406c29721f4b8c0427820a5bd260260c10539ed2013269f53604280a484310f8b64089821893a5c605a0d30e165c40412e08296cf1825430414b678c1321a7c02cb880a05d3e408c160542608296cf182a434c39b2904180b83ca5b2e60c4110c49d2e3062208624e97183210431274b8c1a8021893a5c60d80a5ec378d20920e0a816bc9849819380ee364280a81cc763b21444003cba987654d21006c1,
    0x2195ce07d002cb92cef50e0046a410af1b840254432b9c0fa015892cb0d1e700c910cf3e2e80098306783491c04c8e5aa3d39403122195ce07d0224c8215e370814a2410af1b840a90432b9c0fa09502195ce07d04c83aef0d164028148736781d41521825d3a0ea0c052195ce07d0620c8210df63031108657381f41a81208578dc2102a007cba98d654321000d1ba98765432c00502,
    0x839f6c572a5a0d021004dc01e394d200c9201c8f6e30068b0414b7a4c04c1820a729a4026443d01e8c601c108674e921812904338e534812a0219c729a4099043de08c160542608296cf182a430414b678c1700219d3a4860c8400d1ba98765432c000cdb762a95018340342,
    0x303786cc98046181bc76c2406400080,
    0x217e5cd9a002c90bf2e6cd00561d7687a4a0040ee43cb93b4024307edab310c92564801c0b0885f6bb164083242eb5d93a0640d5378a4e1032128ed174b98281792256cf58200ee43d5b8b2100b217daec590824ea8f153c98430885f6bb1642291c930da16a140a217daec590a8428d4ef1938601485f6bb164308242f4bd3b8223000dc0a931654827b04c1,
    0xa3525c6fa001d0a183c07629b54ed03c00f18390ef364036107dad588a0207e3cd0a618011a71e68530c00ac00962cf442b1f91a43702c20dea58c96742b3010e410558390ef3640868c1c8779b205a009ed4ac85376b1200cc1b00879e7016812a1c02d385a60990a15c37de20502d0ae1bef102a128570df788152142b86fbc40ac064db0e3980803b26d871cc0402d46a75cf882093a872ad1c010c251a9d73e208a432045ecf18502b5194f82242a11c1262c5a8158051a9d73e20c02a8d4eb9f10610546a75cf883108a353ae7c41940e093162d40cc03970ce5ad0802e0fb5ab1144406c8117b3c622220edcba987654321008c88c001d8e4aa16c753b03b264008c0,
    0x1cb8573668003760c53c9b8003a72e91da5b002cd8314f26e004e0879e7016802b01db97530eca86420128103f3942e6d58084ec18a793700465ce50b9b56024307edab310c9256480140b0ac18a79370085521da4c368052890ed261b402d0394f0ed2d819000fb6c5c0a71929603306c092701d5eb06880011d43edac8a7360661c81a930dc16a1007d4986e0b50805b9748ed2d841275261b82d42184e5d23b4b61148d4986e0b50a054876930da0542243b4986d02b01a930dc16a1805d4986e0b50c20b2045f4e98621249c0757ac328121d64c3a81980b0629e4dc10984876930da08682c18a7937044600139cb6da9506e241d92028411d03edac8a736066482243cf380b429800900] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x80 : RangeOK 14 data14 185 data15 80 88 :=
  rows [0xc97913bc0000f75ab2e1d8000ec1ee532f20009d92f2277800056e5ca3b356003983dca65e40103c1ee532f200a199022f278c085507b95ca8c061483dcae546034832041df6481e020f7299790104b07b89cad4083183dca65e40502c1ee532f202a120f72997901520c81077d920b807528ae1db0805d2e89bc7104641d4a2b876c2406c811793c61282a5d1378e2094832041df6484e019022f278c2814c811793c61482e2b159d700a84321d86e74056019022f278c2c04ea515c3b6161064083bec90b8032045e4e988035d6acb87604038c811793a620290ba81cde7350629424490520fb52b194500b4ae63a5d0281400dcba98745632100901,
    0xc81d967b2000fa5183e2d7000ec1ef532e20009d813b2cf64007907bc958ca020783de4ac6501432030cede180a498138ef7240828c09d967b2041cc03916de4022a30271dee48164101b8ef7240b4107b95ca8c061483dcae546034841ef532e2020968794df3481062c09d3b7860834406e9dbc3045230274ede1824c300e45b79012a0c09d3b7860990406e9dbc304d041ef25632828160f792b194150907bcd498a0a90604e3bcd908c841ef256328480e0f792b1942505a6119c28c1290406e3bcd90a4120371de6c856034c23385182c0587a8142d01610003cba987654d21000dcba98745632100842,
    0x640ecd39b0007e95883a4a8007749c26f8540057a12a84d62003940619cbd3001d3027669cd800f1813b34e6c027080dd9a736042a406ecd39b029420374e6d981681813a72f4c126121b82c5c80950604e9cbd304c820374e5e982681903a72f4c180ae4b23d5b6100b90db261e408c86958acf380480f4278986d02505a13cc4962129090dc26b140a03486f130da0502a4378986d0290521bc4d628150890de26b140ac0684f130da05809c9647ab6c401680d39a7d6202a40619cbd31019486f31258880e037026badd960c850a3283000dcba987456321007c1,
    0xa1d53ec27000ee01c8f6a3000d8875d782a400738126dbc82003ac09316ed4001e601c8f6a3002cb024c5bb50027180722dda80414c0391ed46020b60498b76a0107240b136d8408a921d82c5a80528c03916ed402c848760b16a016834428b254c104a43aebc1520831c03916ed40498601c8b76a0254243b058b50134143aa6f9c40a05001cba98765432d000d0823b56749a1c00dcba98745632100503,
    0x1824d3af340828c09b39d66202a40e96b3c210513026ce759884a318e536380504380722dda8294000d0823b56749a1c0181,
    0x75da2eb18000eb265871cc0081c2f5288e559e387003b02c26408bc9e3021530721dee4810d382746f0980a50c1c877b92059060e43bdc902d071ee0c28301851c9647b6ac2016e4b23db56200b003289ba45c7160d0016ab897c2405d3000598ab4267dc3102c3,
    0xc9907c1b6000b64c83e0db0007d2ec1f0e38006e0f352b994004f079a95cca020783cd4ae65014341e6ab75200a4a9460f8b5c201b079d4cba81025da813ec570814c1ee25732850920f392b594300b079d4cba8182100cd7628ba45390100dc0a931654827b00dcba987456321000dcb59876a432100344,
    0x3059a74e6800d101ba70acc088969c0d3184200b83ce6ad451101b0269df6488a09813673acc481481d6d2784248200dc0a931654827b01c1] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x88 : RangeOK 14 data14 185 data15 88 96 :=
  rows [0xa5371dc280007d28c1f163800760f352b994004f079a9ccb4003483cd4e65a001ad29b8ee14000f29474f8b1c0239079a95cca020783cd4e65a011a41e6a573280a1a0f355ba900525b07c958ca100b00cd0a931654827b00d3ba987654c21000dc7628ba45390100dcba98745632100304,
    0x1afc4b7152000fa5183e2c7000edce8173a3000f2e74099f900331d07a958ca0207c3e84a065014332041f4e580a2a9461f88f005301db97530eca864201484c46b945d4f28402e9460f8b1c40380c47633ca95a0f9029901a076e5d4c3b2a190804e42601db97530eca864201592d061f4250328a6003208f996e9f452401d299000d3ba987654c21000dcba987456321000dc7628ba4539010403,
    0x306a1df64800d101ba70acc0889079cd5a8a2203604d3bec9114120734e15989209039a70acc4b001b9c2c46148b136e1294a030269df648a6018134efb24550186114c3a82c010280,
    0x19038ef724004e81ad38566003440d69c2b3001aa0311de6c800f18138ef724036080da7d936022a604ebc9d30118065f05498b2a413e84a046280c3397a6023240d69c2b3011a306a5e749808e101b4efb24050c80c3397a60292604ebc9d3015820369df64816830c3859750104a0bbc1526298d04f6128418a06b4e159820d101b4efb241148c09d397a60930d03916ce404a820369df6482601813a72f4c132080da77d9209a0406d3bec90542306a1df6482a4037b2ea61d950c8402b300b00d3ba987654c210000cba987654321d00dcba987456321000dcb59876a4321006c4,
    0x2c8e1f7aa7019450330027729abdce10019b92c8f56e0016487b6681d402b1d07a958ac02070edcba98765432100b410a6474099f900a51a2b25d4e808497528ae1dc0520850c364a702e9b958621681a2b25d4e80c8491d0267e406c010f3cd06a866003b72ea61d950c8402f238000dbc59874a6321000764598dcab31200382,
    0x43bd340ea005921de59a7000ac39748e2ed80d40877a681d41093a248b2fc00a41d124597e005a010ef4d03a860248779669c03211204d7b9c2203200dcb6230a45891700dbc423056a89170242,
    0x75ac82ed10007b9548f2e58006e0f792d5a8004f4ebc3a590002d72a91e5cb0019b9548f2e5800e5caa47972c0074e5523cb960059a75e1d2c800326c1e2732d003920f792d968040f07bcb694c021375ac1de280128bad60ef1400d431d78768a008520fd6a851b4d8720212821542e1d73ea0130a0f79aad1415090b499cfa60ac0d38e6ab4505c060ac9753a032120f792d9682581a71c96cb41380008cba9d7654321000d74598c6ab312005c2,
    0x1c9647ab340884e4b23b5d820190a0bc732e59d16840cc8095cb2e78768442243cf3418a298000d74189c62b05a30141] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x96 : RangeOK 14 data14 185 data15 96 104 :=
  rows [0x6093bc2d40032301c966da001b180e6f3b500164c07379da801b009e13b658a7d24c008407418e0137b2c040ec0729bd9602866039bced401c831c026f658101d80e53b2f41320c07379da8103200bcda987654321000d4ba98765c321000dcb28976140a5302c3,
    0x1824ef0b5000c8c07379da800b26039bced400d86049a70b6807418e0137b2c040ec07379da803900003924b76a8d15c00cd4189762b05a3003085b47619ca2d0183,
    0x819adc722006440cd6e39100363049a76e5802c9824d3b72c036121bc3698401d060cb3d4e901c832671e8448101d018738e74085880dd383a60442c46e3d0890221a030e71ce814a1018738e740b41881cda722080d91de2c0740424a066b71c8825210335b8e441380819adc7220b404061ce39d05c032671e844830164778b01d0181280c39c73a0c0c4061ce39d06422030e71ce83421018738e741b00c1269db961032009cbad87654321000d4ba98765c32100642,
    0x121a43c996003a90246cbd100324812365e88039243786d098027121a43c9960158d09e1b4c201a868498d9230102d036478f18085481bcd8722042c40de6c3910294206f0b6498168240937ac7012912049bd63809c040de169c3054268124f58e02b0340927ac70168081bc2d3860b8091cd2e704060290e48756b830250379b0e44181881bc2d9260c8440de6c3910684206f0b6498360243487932c2065204d79da2144200d1ba98765432c0000cba987654321d0642,
    0xfc309b78b246c140f8007b970cd5e28006e409b347ac0074e5343b9d600599026cd1eb009c10f62cd3800561cba87716c06a003db9664152aec90118203c9385e7688102e409b347ac085524e03b5960612721e9abc50405c8135f0ee0302a481ef3b442065204d79da2144200bcda987654321000d1b6230a4589c703c2,
    0x626c8f2830003d0365b8f0400d8c1c8797b201b0c09d162e400e8600b4f126808e1472b5d38806a1802d3c49a039064e03c8d90203a030ef1e4810b1018778f240b40a395ae9c4080d51cad74e20424a06cb71e0825210365b8f041380a395ae9c40a4151cad74e2056060aca3ef103015018778f24181880c3bc7920c844061de3c906c0009f2c493dd06e3201a4806c9da1138624220014ba67895c23d00581,
    0x3ad70ee14001674d2979a3000c94ae65a390006ca5c81d273009941ef25b2d0081e0f796d2980427a7189ccb4025143ed6c085014369c72da5300c49d6bb4a30406a1a6951ccb8038243ed6c085054269a54732e02e010fb5b0214190907bc96cb430c000d74503c6ab812903c1,
    0x40de396c10032486f0da13004e3427092f8402b1a096739cc028621ce5da7001a8680f263490110836e832505960c9f833044340de6c3910294206f0b6498168340927ac70129081bc2d3860a84d40e16c93060290e48756b8302503785b24c190881bcd87220d08000cba987654321d00d23a485679bc1003c2] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x104 : RangeOK 14 data14 185 data15 104 112 :=
  rows [0x343a52cc482181ce50b635220190edcba98765432100cc80c83b5d140f1aae04a431231000d74130c62b95a80101,
    0x42f5db2b80059c12e7d5a0003210b8672ec804e085c33976402b0eb5bc51820207a5cd1e723014310e6af53800d4085ebb65701092a395da8e40a050de185b3a6c047290c48191472bb51c8500a42f5db2b8280900dcb28976140a5300da0c941658327b0302,
    0x3013a6c58c0065ab4036e460033c04d1b923001b60274d8b1802cb03b46e48c036167c811b8c028621de5ca7001a860748b69200e0303b4c9ac40721809c73b6c2032c04e39db6104860271cedb0824832b4fa50a0581d6c9f380900dcb59876a4321000dc3a987654b21000dcba987654312000dbc28976140a5300dcba98745632100345,
    0x39270a35580117b254bc8f60099864e0d3c9004e324706e1c802999238f43240846c91c1b87204a2e25b1dc7902a0b24706e1c8320aa7799ee1420170c941a7d2100ea9de67b85080e324706e1c8409a1938370e42069b254bc8f611c000dcab98762405130381,
    0x20646f2b1802998238f532804688191bcac602a440cd6e385040720671ec32822190335b8e141290819c7b0ca0a8440ce3d86507403246871e48402d0339b4e14201cc91a1c792102340ced8563081320636f29c08222192838f644112c119bd486223000dcb9a87650312403c1,
    0x39271634980117b348b1cec0099608e3dc4a005330471ea65008d18238f71280548819adc70a080e40cd6e38504432066b71c2825210335b8e1415090c941c7b2100b6084dcae3080743071ee250408d8238f7128204d0c7a1d8961031d9a4587e608e030426751e85882a779e16d84063c7963004c223000dcb9a8765031240481,
    0x32468761c8022c1fa148770ec1aa50350099608d3ec4a00531864768b2008d0c31bb45200548618dda29006a030c6ed148074032468761c8402d8234fb128201cc11a7d894102600dcab987624051300dc9ba8761045230282,
    0x3246f1ce00022cc31b78520014c619a9d0c2023430cd4e86101521866a743080d410f23b49800846618dbc29004a230cd4e861035018636f0a403208c3353a1841d00c11a7d894100e608d3ec4a080e18676c0a304098c339b52042069a074319cc11c030c6de1481048431d0726d882450f23b49804806618dbc2902c0200dcab987624051304c1] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x112 : RangeOK 14 data14 185 data15 112 120 :=
  rows [0x1a204b94e60099c03e6d481004e186736a40808d0c33936184054843bc6f96a0350d21e37cb5022190ef1be5a81504c339361840d41806a3cda80c4230ce4d861074068ad9763d04070c339b52042069a204bd58611c000dcba9678543210001cba98765432d000dcab98762405130343,
    0x1c0315b96602a4e0413c6db0350076e5d4c3b2a190806a3c01d255788ea200b00dcba978562340100dacb924785360100d9cba1078536420103,
    0x395da74ab00217b3d4d68ae010ee04a6dc8b0116076e5cd43b28189207204d081cd1b67802a4e71d5b2ca01a80732c2059ee5389486e0e81cacf947b20906e567ca3d90488f584c68a5041a3840a32acc44a1d00437468306000dcb9a8765031240065840b3dca71290302,
    0x396719eb480216c1a91d478010e60d48ea3c00951864768a300a90c3239875005a0c1a91d478032430c8ed146035030466f51a022198f23517801122c1a91d478090663dc0e84504889864768b202850c323b45181508c1a71d4980b1030c8ed1460740306a4751e03c0193603b0e42016c7a99ca101083d63a0e4850848ec25071b4843060129b8f6c21c1ac0a7c9941188006cba987d54321000dcb9a8765031240582,
    0xebc25b394010ba9de6b8570087738caee55804736826385ac0254c1d07b89402a451e72d3ca01686cd72dbb40102e01ad34fa80855c0c27b1940a1460e83dc4a054254ef2dbb40402ea7796dda02039b4137c30c118800d3ba978562c40100acbd987654321000dc9ab8701432560343,
    0x75d21eac90085eabb570ce0043b45c2b96f00239c02d597a602a451e72d3ca0168700b565e980c91479cb4f2806a0eba43d592040b0edcba98765432100ec10a80b870ee0299f65142f0522715b2dcea02a0b8ad96e7501d038184f5328150983ca7a04e0f0075d21eac90805eb8caf655840736865f816c2123b4337c0ea1094715b2dcea112838ad96e75091043b72ea61d950c8403f2a10a9ed6b8571801b8ad96e750c1043b72ea61d950c8403d309000dc9ab8701432560601,
    0xc3237859005486191bc2c8066030c8de164035018646b0f202850c3237859015086191bc2c80e80d0613e8ca080e06f65d4c3b2a190807e4218c791bca08240300d3ba978562c40100d39ab78102c4650242,
    0x60d48ea3c008768309f26500470c32378518054861b89d0c2032430dc4e86101a818646f0a3012890f2398b4009826191bc2c8066030c8de1460350186e2743081d00c3237851814286191bc28c0a8430dc4e861058818646f0a303a00c3713a1841e00c1b07d894101c63d4ce508084183738421d94e2ed086e2183a0c27c994118843c8ed260120198646f0a309088185e010ef34966b83f309000dc9ab8701432560581] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x120 : RangeOK 14 data14 185 data15 120 128 :=
  rows [0x616a9f20b8042f7014f9058021c61d89b0c202a4c1d32e7500168609bea87100c9085cfb6d7006a061cd903a8066030ec4d861035010b9f6dae01d00c3b1361841d01826fbc04a0f0000dcab987426351000dc9ba87016352402c2,
    0x183bc5566e00310040,
    0x3246f1cd80022e1aaf367800132c11a7d694009c30b6de1480053020c2cb75b8651e90620192617a9d0c2023430bd4e8610152185ea743080d40c2db785200944616dbc290148200badc987624051300dc3a987654b21000dcba96785432100081dc2b739405a60284,
    0x1022f1bb4c00d0811cda778018800dc821b73506a940081,
    0x10235b8ef000d160827add8360000cdba96587432100081,
    0xa4fc375b21440846d3be091003ba974e6dd08059d4b86f6a4420b08da77c12220500dc9ab87654321000dcba985674321000dcba987624351000dcba98765402130144,
    0x290f3ecd5808294865faaf42810a4f37c3b8280300dcb3978562a40100c1,
    0x50ae9703e0005684b1781f40302a5ce36152310800cdba987426351000c1] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x128 : RangeOK 14 data14 185 data15 128 136 :=
  rows [0x285771cf88002ae4bb35d62304200cdba987624051300dcba967854321000dcb198765432a00083,
    0x190fa36430041987bc950c208050080,
    0xea59357c2001b64098de3b01063246871dc8101d923438ee40816c91a1c7720807752c1eba90409c304a71de820ca182538ef420350c129c77a1032725eba9d109183245869f484a81902638ef42814c9137c1b8280500bcda987654321000dcba985674321000dcba967854321000dcba987456321000dcb198765432a00345,
    0x42371d8648011d49faac76400970812dc77a006684096de3b01064204db769809319238ec324080f08da1c772040b752c9abe1020cc236871dc8201d49f6ac7a41086ea5d357a2084584096e3bd04314204b71de822a03b72ea61d950c840430a440edcba9856743210104298149faac7642094e4bd563b21062725eba9d10918392f5d4e8849834ae97a5c025410812dc77a140adb90285e40a0c43271de04850c21025b78ec4418c91c761922405846d3bc091204ba964d5f089046193832ce44860eb345d7b8280500dcba947658321000dcba98567432100742,
    0x431da7606800cf40f858a900419a61c950c20825d30e6a4810418986f35240828c38ae9765c02035a0769c2d0103230de6a4810918186f2543084a81922c38f642814c9061d7b82805000cba987654321d00dcba967854321000dcba987456321000dcb198765432a000dcba985674321002c5,
    0x61f0356c0800561938ec364002f73bcce90a001b648d3b0e90103b2469f04d8082b0f81ab604042b0c9d673a0021686d03e94c010d32469f04d808aa11bace74004850da0997260243db9e476850125006f59c942a3d36088204a508dd673a0026200deb3978542a6c110c0d099238ec364080f87c0d5b020a14846e3bd090831423759ce80490ae7799d21440350c987d3a0220a0cde93b78542a60110c884a87081cf94445019bd276b048f4c022091215cef23c328c0283b72ea61d950c840453028846e3bd0918301876352408c2803b72ea61d950c84047314800dcba985674321000dcba967854321000dc9ab87654321000dcb198765432a00744,
    0x3a960f4d68080dd478b2e681014ea5d57a32201c864c0d9e31206076e5d4c3b2a190809250281db97530eca86420269430392f55e8c8c1803b72ea61d950c8404b340800dcba985674321000dcb3978562a4010202,
    0x50e69bf02800570c3aa0758002eebc25b358001ba1c207d35000ee187540eb0080f0c3aa0758040f439a6fc0a0215c0d3185a60110e0698c2d30088f00d5aa34404c2619a31d4c0a1430cd18ea6053006e75d4c3b2a1908092240781a630b4c122130ce8a6d1093018670c6d304a803b72ea61d950c8404f306000cdba987654321000dcba985674321000dcba987654021300dcb3978562a40100dc9ab8765432100445] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x136 : RangeOK 14 data14 185 data15 136 144 :=
  rows [0x437205e1c800583988d41076a2f1e453001786e40bc39001b426b1df048011dd7886f2a400aa1bc46e094c3178b22f802b426b05f1c801980788f02935ade254a50072846d0e93b0103876e5d4c3b2a19080a2042ce4bb3c3740243725d9e1ba0129426b05f1c8098a11b43a4ec050708da77c120407304c8ad61020b437205e1c810d0c1a863b100a6061cc315880a6084d60be3908313972cd6d88458213582f8e424c143d8a64e0134000dc9ab87654321000dcba9876540213006235041da8bc7905c3,
    0x1861d503ac0203a1c2073d50103d0e1039ea8085685fb341480503861d503ac0283c0378a6d101c098670c6d302850c313786181700619d14da21060a1d5073c2083086e75d4c3a131a8809a2406619d14da21260a1d57e0c2094098670c6d304a80c35b3861027001db97530eca864202b9884876e5d4c3b2a19080aa6300619c31b4c328000dcb3978562a40100dc9ab87654321000dcba987654021300cdb3978245a6010484,
    0x3b72ea61d950c840590033a107cd352001a9866c5370800da11b43a4ec040f439ae6bc0021530cd8a6e1050a1874668b202e01cb946f6a420c21bd9672acf0548022988c0b92e8f4d58480c3b72ea61d950c8405b1260846d0e93b094098760c6d304a803b366ae1d098d4405d138000dcba987654021300dcb3978562a40100cd9ab8742635100383,
    0x396a8df54841834b9e692c42300ebc437952201506dcb397e582140a17c8605c976af864440708da77c12228100dc9ab87654321000dcba987654021300dcb3978562a4010183,
    0x2e4b91db54008f439ae6bc000550edcba987654321017c0199c9747aa6c0486e5ab57c32026272d59aeb10831186735240842534b9e692c421c0e5aa37d52116000dc9ab87654321000dcba987654021300dcba967854321000dcb198765432a00054ab1320dc87960245,
    0x30c46e18d01211836e70c201c00c1b862b101881861d15ac220150dce93b58247a6011049014c311b46284828619d15ac22814a1ec5327014881862368f40a481c97aaf464624143d8a64e0390000dcba985674321000dcba987654021302c2,
    0xea5d35b620015b9de58276000bdcef1422b0006e87094f9c0003a07db814f12ca49625f802da93f4d6d8805676e78a15180407b73c8e4ca0207752eba9d1010ab92f5d4e8808876e78a151804461db9672f0ac54802328112b92f5d4e880985923ace740054c1b79d530eca8642025850180ce69dbb2c152070ca144373bc50ea8104b725e9adb10830392f4d6d88418611ba4f6c021c0a4fd35b621149725eba9d10910b92f5d4e884980c3b1a9204254173bc50a8c140b0edcba9876543210184a8503b72ea61d950c840632a6000dcba967854321000bcda987654321000dc9ab87654321000dcba985674321000dcba987654021300dcb3978562a40106c6,
    0x864e0bd39000b43271d86c8005e1b524fac000370c9c761b20031864e3b0d90019c3271d86c800d619382f4e4006c18ed502a7c057a922b802d87411b86d20b5e2c8d200e3b09c16c720072648d0e93b0101b2468749d8081e1b50ef82404270c9d673a00216648d0e93b0111c36a1df04808c4c3a336990054cc91a77c120407304c6ad81020b324685f1c81298c3b1ab604146861d8d49020aa404eda81735c2b06911c2d802388ec2b4531da54671149d46e0b83908b050f62993804d0007a26ad9d343094c2b136000dc9ab87654321000dcb198765432a000dcba985674321000dcba987654021300dcba96785432100082370da416bc5906c6] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x144 : RangeOK 14 data14 185 data15 144 152 :=
  rows [0xeba535d620017c30e6a481001ae1868f254000db00f9a920400700ba77530e9cd842036801cc327059e4800e9d7486faa400aa0ba77530edc9842035803c618725430804843b72ea61d950c8406b0129a10d5c27300d0e1868f25400859d4b47aa6c0434c91c76192040700dc9ab87654321000dcb198765432a000dcba985674321000dcba98745632100026ab107c534d980385,
    0xea5d563b20016752eab1d9000bba970ded480075d4baac764003d0c9c178720036c03e6a481001e293e8f4d58080e8779709cc040bb43cb84e60207527d1e9ab0109d0ef2e139808576879709cc042d43a058ea602250d3abc978562140e1bc0a9a8778b1d4c06a2c91c76192040704e28a6d3b097c1518c103d49f47a6ac0c06619cd49020a1430ce6a481051a18672543082a9149faac7642036a4fb753c2140b00d3ba987654c21000dcba967854321000dcba987456321000dcba987624351000dcba985674321000dcb198765432a0000a9cb78562143d05c7,
    0x50ef1b862800570c39b5228002f43a40f86a001da1d02c753001a986736a45000db0c39361a8040743bc6e18a0205c30e4d86a01038766d9cbc2b152008e2041743a40f86a020da1de370c5010a986726c3500a98c338636981428619c31b4c0a3430ce16da40552293f558ec8406c3b72ea61d950c84073340b00acbd987654321000dcb198765432a000dcba967854321000dcba987456321000dc9ab87654321000dcba987624351000dcba985674321000dcba987654021300d3ba987654c21000cdb3978562a401044a,
    0xc321385b40424609c3158c0c10c30e4a6811022e1870c52309014c31062b9850886188315cc294000d3ba987654c21000dcba987654021300dcba985674321000dcba987624351000dcba96785432100185,
    0x10db2382f4040ac87d1b618080c0080,
    0x190f63ac30040b0c169da72301200dcba967854321000dcba987456321000dcba985674321000cd0738a614925b0084,
    0x43271e05c8005dc972b47a400370c9c1b8760216648e3c0b90203b246df1ce0102dc972b47a41034c91c1a792082a72e59acd1041c432706e1c822499238370e41144e4b93c3b40a12009cbad87654321000dcba967854321000dcba987456321000dbc198762405a302c4,
    0x42371e05c8011dc972b47a400970c9b3c778022c0cd09ae82476b15326409319238f02e4080eea563d5b2040b75192eadb020cb247059e4810aa19382cf2408710c9c1787204b072da1ce590318396d2f48e020a9cb697a4701070e4b95a3d2084a72da5e91c0434396d2f48e028c03b72ea61d950c840750a9075192eadb0822a8f3d699584a41d464bab6c280aea325d5b61411648e0bc390a42432705e1c85241cb68739642c20c91c781722007725cad1e91021c23705e1c88119c972b47a45084ea325d5b6300500dcba96785432100741] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x152 : RangeOK 14 data14 185 data15 152 160 :=
  rows [0xc1b53863000648616da3d0320400cdba98547632100081,
    0x86394e0bc000bba958f56c8006e18e5382f000630c729c178003300ec18a237b5d64926c01c590e6382f0080ec9187d612040b648e0b3c902153247069e48202a193834f241034c91c1a792082a864e0d3c9041c3247069e4830282fb0629cd40b59249b103875192eadb0a048675839c530a6a948ee2850c8731c1782007752b1ead91009c31ca705e0805a18e5382f040630c9d7926022140493507e1a2c6db8334a8c0224d41f8b06936d8bf2aa000dcba967854321000dcba987456321000d39ab87654c12000dcba985674321005c4,
    0x18d3a342f00063a18274c840033864ebd39c001ce98745260801c4c3353a1a80468619a9d0d402a4c03ed8a460215182766d34010c0c372a0518086261b95028c0438308acde460238601f26c350202b00f9b52281035807c9b0d4082ac03e6d48a041c1866a7435028c0c3353a1a81541a07cd49021038643e0bcd80a14431ca705e080c4260d41f8b06936d8bf3409000cba987654321d00dcba967854321000dcba987456321000d39ab87654c12000dcba98567432100545,
    0x864ebc3d9000db2059f64680a9192303b4e408170c167d89a0490863d0ec4b0248868a39ad9744b65000e09a10c129c79a081a64098e3cd04154304a71e6822603b2c1ce2985354a477140900cd3708a614b25900bcda987624051300dcba967854321000dcba9874563210003dc708a624915b0285,
    0x1438a5c0fa0015a12d7e05c044085d7626cb2c138189a6501581c63054c282800dcb198765432a000d3785ab192c4600102,
    0x5cf22c3eb0005dd74a6af8400361db97530eca864203c80188075a11b643d68ca9ee006601d684718cf5b22a7c801ad0ae1be81000e76f9161e4c00ab0872dc17a00650de7490316b8a25c38c01c687881cf14048908736dda00245a1e2073c5012a18763524080a920f99336c0058942fd9a64a08c8a1e72d0c5056071e8255c084313579e692c421916927bcb0c1180b493de58608c15a6b4c2f184622d24f61798238169ad3cb061380846d3e0b90c0542369f05c86220334d61c6ea4b91807519800edcba98765432101ec80683b72ea61d950c8407d210a86e34c9b0120560718c1530a2203b72ea61d950c8407f291800dcb198765432a000378a6bc904d21507c2,
    0x1438a5c0fa0205c03e182a6040643059f6248806b0c35aba04406581c63054c283030ec6a481145050e2968738a30210e5bb42c618061d8d4902388000dcba967854321000dcb198765432a00242,
    0x343b1a92081014157d89b2cb04e06269900ad10ebe728080c7038c60a98446143c40e78a2244a21d07ec51160392e6f4d08904619382f4e44861443a0fd8a30c000dcba96785432100241] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x160 : RangeOK 14 data14 185 data15 160 168 :=
  rows [0xebc5357a20015b9e4587d6000b8720c85ab3c691e510a0067438a47ce000390e2650791bad4c3820c00e81fb6870e61590ac0cf005b72e51dca900acb9752e4e881064399424c52a30af5c810438001905c628a347db0078ab2cd051394600378a6bc904d12500d3785ab192c46000a8732dc915b06400bcd3978245a601004265809cb31d7a003dcb0a826174950248,
    0x284bb341d4002baae837452001772e15c9da000d90d3af06e000c75d78ac6a40067aebc36552003521a75e0dc001cd10f3e2e8000ea84bb341d400ab443cf8ba00062d75e2b1a90031ebaf0d954801943aa43720984d1d6c870066a21e7c5d0003510d3af06e001c486bb341d402b3425d9a0ea0205a12ecd075010a875486e41309a3ad912044a434ebc1b80231a12e5cd70012250976683a8091684b9735c004a9425cf8ba00264a12e5c7d0016260190c75300d1086bb341d406a2049bc772cf0a3418a38213c371a64d8010a886b9f174014e0435cb8fa00ac006531e207d9b4ca83342b8086b9735c016a0ea5735da20c0ab4e96d3850902876e5d4c3b2a1908116248861d8d4902128405e0b2439678dc1a0744b1287b08d5c0268169d2da70a140775d29abe10a05da74b69c2852180aa14def2479b41057148a005cba9876d4321000dcba967854321000dcb198765432a000a90dc82613475b0ac4,
    0x3acd6e5f10005dd4b6b872400370c729c17a0036dbe967385010a431cda768008543a72cb61d94d28408d0234752dab1c9040b3a96d70e48206a1934f82e410550c729c17a08a2752d9e1ca05093a96d58e4828503a72cb61d94d28408f0a30009cb2d876534a1000dcba985674321000dbc3978562a4010343,
    0x864e3d0b9000bc36ca705e0006e182538f70012cc91c7a1720407864c0e3d90205b247059ec810ab9cad77064089308dc167b20468860bdec4303084305ef62181850037b2e4a1d9690c4990650860bdec4303486173d682c8206992342cfa41054e5cb35b820868c2e7ad05904493246859f48228a134dba6c014c0c91a167d20aa0846e0b3d9083442375ec98049819238f42e4280b0c987b6121409648e0b3d90a1442371e85c8510611b82f4e428c108dc17a7214c0648b3d0e91003e4f6942bb0804dd78872ea4402ac91c17a722086860bdec43110a4304a71ee0a04a182538f7051050c981a7d22a800bdec0978265a431264b102182538f705900c9167a1d2300500dcba96785432100981,
    0x431ca705e8005f0aa75c39400378552bc0fa0033d03c6e48a001b5160876ab801c740f1b92280468c8731c17a0407648d3eb090205b247059ec810aa11b82cf6408d18553ae1ca081ad0ec6a4820415681e37245020ca8b041f79410d1a078dc91408a2d03c6e48a0518681e372450298340f1b922815410872dc17a1061846e0b3d9083470689d4210498192382cf6428508616ddb02146075e21cba9100ad16083ef2881a0017719c904e6ea38f12214a2c107de511184326071ec89026182538f7048508616ddb02320400dcba967854321000dcba98567432100782,
    0x1a6163d490003643b06de81010386703b6918a4ac55a12042661c8315ac021430e418ad6011a18720c56b00a5340c863a90062908db7d260042a72ea5d9c10224986b257408118a12c1ba4f408d144e03cbb8082aa2701e5dc041968709d4210218b438c60a9010d1a1c27508408a2d0e3182a4053018720c56b02a40c39062b58154144380fbca0b8072ea5d9c1062468d71bd8103183438c60a9020d1c3746e9aa1105d1e0247a308a0e89f55b8204623438c60a9024c143c40e7aa1304a1e2073d509a068f18595204e010e0439b6c280b08db673c01409846dbe9300a1421c08736d8510747a81d0c828c108db7d260148843b018ed60a80a1858c76b056010ec063b58420a861631dac21840162ba945d783ce02448850c3b529a044508861631dac2304430b18ed612c02185b6f408a20a88701f794530061da94d022a800bc0,
    0x437205e1c800d90ec1b7a04080f08da7d612040b846d0be390215426b49f580112612c1ba4f408d108da17c72048ab4d63e18902c4423685f1c820a83aeb704dc092165891083272e51cda904342185b6f408228b87681d0c814c061c8315ac0aa0846d0be390605426b05f1c831210c2c63b5818c0861631dac0d8043810e6db0a02a1c08736d8510611b42f8e429108616dbd02288200badc13702485960581,
    0x340f2a07980428ea39bd74406080cdeba9874563210274a028186c8e551f72a03891286000dcba967854321000dcba985674321000dbc3978562a4010103] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x168 : RangeOK 14 data14 185 data15 168 176 :=
  rows [0x27af135e15a88c048d0017752dca9e1000dc37205e1c800db46acdc39400ab43a40fc6a006ce03ca81d6011a68d59b87280953a6f19d214080e0960546319caed3a1e82983a8e6f5d101821d4737ae880c301d59652cf0a87a204b83143a96e54f08206b830db4a28106543a40e7ca0868e03ca81d6051850e9039f282983808dab1041540ea395d65a0c480ab02e318c45769d0ec318346acdc394208ba3566e1ca12440edcba987654321024c50143b72ea61d950c84095280a00dcba98567432100012ba9476583cd00602,
    0x27af135e15a88c048f0017d30b1ea48001b21c0def300011e87494f9c0009ba3566e1ca005530e418ad6011a68d59b872809510ec1b7a04080fa3566e08a061830e418ad6051818720c56b02a8287481cf941640eb5c397a40c48d1ab370e50822d0e9039f2844a346acdc3942283a3566e1ca1244a1d2073e5099050e9039f284d010e0439b6c280b08db673c01409846dbe9300a1421d80c76b054050c2c63b582a40861631dac2520430b18ed6149021d80c76b0c4050c2c63b58624087021cdb6340100dcba98567432100741,
    0x21d846f308011f46acdc39400aa86163dad0006630e418ad6010a18720c56b008d287781c8d404a8a4fc395b20449430b1ed680231392f0e56c811a1c97ab076410c543a40e7ca086830e418ad6051850e9039f282980c39062b581541a35c0e64a0c48d1ae23570063068d59b8728411687481cf9420d1a3566e1ca1141a1de07235092250e9039f28498287781cc942680876031dac1405b4e36d9810a04da71b6cc0850a347ad509cc2883a35c46ae01460001cba98765432d000dcba985674321000dcba967854321006c3,
    0x3a97568e48005d49f6b872400370dc8178720036752e9adc1002aba97654e88085037af0e5e158a9004930234752eca9d1012a43701eda60101d49f6b8724081785af5c0b2042a527dae1c90224e16bd702c811a149f6b87241034e4bd5a392082a725ead1c90419392f4d6e0821a30aa75c3941144e4bd953a20a30725eca9d10530516083ef282a8149f6b87241814a4fb5c3920c48c2d7ae05906303a974d66884055c97a6b34420d01bd97530e8ac64204e890a51380eaf6048c149f6b872428130c129a7d8142800cdba987654321000dcba967854321000dcba98567432100743,
    0x527ead1c9000dba8c9756d80155d472bacb40418ea395d65a021c0edcba987654321025c08b1d472bacb404a9d37a8ed0a0407752b1eda90205a93f568e482069c97ab47241064e4bc39b520928725ecd9a10518616d2f4b802a81c97b366841641d92050bac0c0a725e9acd10894293e8e57484505d6b472f882488e5b4bd3821260e1ad0732509a03a8c9756d850143b72ea61d950c840991428527d1cae90a20c27305e9c85181d464bab6c600a07b97530ace9c4204b98143a8c9756d8c4043b72ea61d950c8409b330000dcba985674321000cdb198745632a00702,
    0x181bc950c4080a0040,
    0xe9cb582740025c205b6e498081e102db724c0486c91c16792042a72ea5d9c10224986b257408118a102dbb0f408d10816dd87a060ce0cd4a682041551380f2ee0212b837128e0810c5a1c6305480868e0cd4a682045168718c1520298288701f794152061da94d020aa00aebc4d9658270313444054336c1ce05a9394a4991098a1e2073d5090a68718c152049834c2c62b90252108da1d87614050ceba1d89654327031450442baf03660995d0c4c91441d1ea37b020a3042059f636852234c2c62b902920ebc4397522015864e0bc39104a423685e1c88850c3b529a0445090c9c178722490a2701e5dc140532471e5848a20a88701f794512061da94d022a8000dcba94765832100901,
    0x42371e05c8011dd784b66ac009743a4a7ce0004d648e3c0b90203c205b761e81822102dbb0f40c18eb5c5b38206180edcba9876543210274212a87481cf94146061da94d020aa0d1ab370e50822d0e9039f2848c346acdc394248908da1d87614050ceba1d89654327032450474c2c62b9028610c9c178722430ec0928a64140543271e5848a0c211b6f24c0606108da79d60340100dcba985674321000dcba94765832100542] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x176 : RangeOK 14 data14 185 data15 176 184 :=
  rows [0xeb59a57c20017752dac1e9000dbad6695f08015766f179da000c7b378bced0006575acd2be1010ac31ca6f0580895d4ba6af04108bb396f1cac0861752dac1b90502c31ca6f0582885d4b6b06e41488ea5b583720c05c9ed582760604c31ca6875830878c36a06d82428eb59257a2261000dcba967854321000dcba9856743210009bc4d7856a23010443,
    0x3a6f1635d8002eeb345b9d6001b75e29abc1002a8476e59d3082ba4904600c607c10ac959b3624e0f8032c31ca68758101e192e4f38008170c729a1d60423db9e58a76030a3a974d5e0821142fa46b21d158cb40a50a4486394d0eb0602bacd16e758404f6f98268e0202d0c1c9b8761023759a2dceb08294304a69e584184c1b93462c20c461db5036c121430e64d18b09304304a69e5860842b99d53226c08f441d2a600bc2381ea05967d40acaa803b72ea61d950c8409f2b4000bcda987654321000dcba985674321000dcba967854321000dcba98765402130604,
    0x6987540db0005dd784b672800370c97279c0040730d46ab81020b186a0c75301850c35062b9814c061a8315cc0aa030d418ae605a006f5e1cbc2a15300886180ba61d5036c101330dea81b6080b6987540db0408cc36db862820a5a06ad51621061306e4d18b0831186f355c084850c35062b9824c01b93d570eca86420289031076e5d4b3c2a190814250c10c961d87230030decba967854321029cc108c37a29ac460c143daa64e0314000dcba987654021300dcba967854321000dcba985674321005c3,
    0x61b03748c0123864b93ce002119825c70b681488c13862b580c29a34846fc0092130d84b1e60550186c258f302b00c379aad04164043cf9a8b40b400edcba987654021328c3084c3612c798194061b0962d40d200ceba7d896503214344404cc361385ac202da61c962d41023d30e4b16a0841e81b8da5304304c3606e9182225a34846fc01121304b8e16d0891186f0da5304850c12f785a025806097b03cc1320304bde1680a2000f65cd1bb28216c13228826097bc2d01444304bde1680a6043720659c88059d78a6af0440a86097bc2d020c430de1b4a6110a50f691ab808940c12f785a04508188e60ba375305cc47946050f691ab80a900c379aad045501d88b04d222c8000dcba98765402130941,
    0x10c9c781b200336481c39d00031e81925430801948729791f400e2c91c781b2042321cad74e50430986a0c57302980c37862918154061a8315cc0b40d03c18a460811986f0c2530485032c8e07a81659f502b301600dcba967854321000dcba98765402130041b9a3705d82c600dcba98567432100304,
    0x30a45f7950006785228fdaa0063c291476d50032e10ca76ab801c59234f3824080f85228fdaa040bc29147ed50211e10ca3f6a8218708651fb5414c061da3148c0aa021ec5da7405a0610ca3f6a8302708651fb54184384328fdaa0ca0648d0ec390811c26b1e70484184c1b92c76020c461cc963b01260004cba98765d321000dcba967854321000dcba987654021300dcba98567432100484,
    0x344bab015c00aae4bd583b2006321d50c4a7003298270c56b01850872b7915c10c24395bc8ae0a6030e418ad6055010e56f22b82d0087717a9d0181243b8bd4e80c2121dc5ea740650293ee748d04148875f3916820c3b43c46ae0106230e418ad6090a10ebe722d0498037b2ea61d950c8409f3016001cba98765432d000dcba987654021300dcba985674321000dcba96785432100444,
    0x752eac1d9000bba970ee5480155c97ab076402470c97279c00407752b9dcea0205c325c9e700108dc978772a41242e4bd9b2340b20527ecd91a05a03acd1766d84059d4ae7b368222405c7921ad502e96a4a88911875c68b504850c3a06e918264060dd715a81440306eb8ad40a223a95cef6507101d4ba6b704402aea5d35b8220450edcba987654321029c88503b72ea61d950c840a52244752b9ecda11284230e1cf0090143b72ea61d950c840a92a4000dcba985674321000dcba98765402130602] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x184 : RangeOK 14 data14 185 data15 184 192 :=
  rows [0xc07935b2800c5a2049478a0063301e4d6ca00336881251e2801c4c07935b2801c4609c31b8c0234304c18ed60132182746b60809c0c138637180548609831dac0444304c1ed68022318260c76b01190c128633580a88609831dac0a60304e18dc6055018260c76b02d008779729d0181260983dad02062001cba98765432d000dcba987654021300d392b87650ca1400dcba985674321000dcba96785432100485,
    0x180c5ed7600980c33463a9010c0611cdb698098000c0,
    0xc139b6e301028611add698086000cdba96587432100081,
    0xc8191da76040c00cdab987654012300badc98765431200042,
    0x648c0e3bd0003a8be4f15e8003545f278af40818c81b19c76200a0100,
    0x640e8cd3b0003a8be4f15e8003501b238ef40818c09d19a76043000dcba987456321000dcba967854321000dcba89674523010103,
    0x19238f02ac000ec91d587b6000f864e0dbc306180766d5c4b3a2881915630070c9c1b674183000dcba896745230100dcba987456321000dcba967854321000dbca987654321000cdab89674510320145,
    0x301dc7626810c218ec3b35060070076dd9a830c000dcba967854321000cdab896745103200c2] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x192 : RangeOK 14 data14 185 data15 192 200 :=
  rows [0x249707b5e81007458bbc72e0b0000adbc98107632540081,
    0x971a5eb2c000ecbae0d5f1010718238f532c0860c11c7a9960434860a3bec406184037265e9833003b72ea61d950c840ad140c806e3dc4b0a6043260759d0a00c3b72ea61d950c840af28c000bcda987654321000dcba896745230100dcba967854321000dabc89670123450284,
    0x4e9e5c2b5738a0112e00d500da7d896041c803b6ec4d0218401db7626810d201b4ef39018601db97530eca8642058878040369f625850303b36ae25159c40c8b3170000cdab985476012300dcba896745230100bcda982354671000adcb98107645230204,
    0x86da1c314000700abdc28907365140041,
    0xc0991d67a092000cdba54769832100041,
    0x759ca2de1000dc3069f62580269923834ee80514eb395da240452860d3ec4b030931a6476850201d8e293837010270698dda140843834c6ed0a043131c706a650284a10edba83428850876dd41a1460648d3e0ab0a4431c206e75052808796f025c48c1c178c4902248800dcba967854321000dcba987654312000abcd78965342100403,
    0xa4f63d93a001b860a4eb3c004d293d8f64e80869923834ee805150c149d6780292521d7ec9b024c290ebf64d8186382f1892040d10eb385da340807752a9e1dc0409bace1768d02115d4aa787701424c91c7a1561007527b1ec9d0805c2371e8558411611b836ce820c8c91c1a774108a846e3da0b0a30290ebf64d852219238f682c29410c1c99b662085860a4cbd3104890f2de04b89183832c60c984c20eb385da3428440edcba96785432102d4a181d4aa78770542108dd57a60304400dcba96785432100701,
    0x13b79c4c30e08b464c8049a90ebf64d8026549ec7b2740a24a4f63d93a0612527b1ec9d0381290ebf64d81c418d32bb6000e40c69951bc00807a3e6cd7840422b1a6546f00240d8d32bb600124400c33d0e6b7949a44884b031d0276c6028498d32bb6001604a43af79d20b1000e76981c5ab243d3ac51814875fb26c2910c8771d41a14a0527b1ec9d0a81321dc750685482039af050c48c1c178c4902248800abcd32456798010581] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x200 : RangeOK 14 data14 185 data15 200 208 :=
  rows [0xedba58196004c90a83f4e581263832c61c980c31c178c49020688e0cb623810348705e3124081a82575c7aca8100e42bd397ae0828521e9cbd7042190af4e5eb821a21828fad301450a43cfb9361043846e0db3a083176d5a4c32842248579f726c28c042a0fd3961488648e3da0b0a5043052759e08038857a736dc48c1c19630e4c2610e0bc624811310076e5d4c3b2a189017250841db97530eca864205b943043052759e0a84211baaf4c0608442f6139ca342000dcba987654312000dcba96785432100682,
    0x190fa342b00016c87d1a158000fca3e6d487000da1b6470568021d90fa342b00112c87d19a14008a643e8d0ac0045b21f46685002398d3a3683008250c9c1a778041a634e8da0c02196e571ca3a8114990fa36830091486d91c15a0807634e8d0ac0409b1a746685020c18d3a334281065479a9d0ce0870634e8cd0a051831a746d06030c10dba368301c410c9c775a014120decba98765432102fcd0c037b2ea61d950c840c3348800cdba987654321000dabc987654321000dcba587694321000dcba967854321000dcba987456321000dcba98765431200606,
    0x2193ab4f2c003686d91c15a0087643e8d0ac0044b21f468560022d8d3a3683008250c9c1a778041a634e8da0c02196e571ca428114990fa36830091486d91c15a0807634e8d0ac0409b1a746685020ca18ed3a8342824c91a7c1561488643e8cd0a10054327061dd080682bb72e6099501c4cc1240a863b4ead0120931a7466850a0498d3a33428506086dd19a142a2000dcba587694321000dabc987654321000dcba967854321000dcba987456321000dcba98765431200545,
    0xc9187c15a000b648e0c3ba00454abd9756889052193832ce850290c9c19674283000dabc987654321000dcba587694321000dcba967854321000dcba98745632100144,
    0x957bd2ae10007bacf160ed0006e55ef7a884009b0c9b5c7960087648e0c3ba00454abf160ed0022d923830ee8011ceb3a583d4041a95d17bca202194ae89575b8122b28f5b921c100eeb3c583b40813864e0cb3a04194ae8bdd71021165d78b346810e12af7459a20c300decba98765432102ec50c25745fa8ac29110c9a187742085864d0c3ba1402a1f3060c50a1110f983062850c0eb3c59a34294000dabc987654321000dcba967854321000dcba587694321005c3,
    0x255f4b07a80036c87b1c1580087648c3e0ad0045cabe960f50106a18f5382b00864c91c1a778048a643d8e0ac0403cabe960f50204e18f5382b0102b0c7a9c1580832648dae3cb0a4443271dd6009052193832ce850290c9c19674283000dcba587694321000dabc987654321000dcba967854321000dcba98745632100384,
    0x76e5d4c3b2a190817600360197db04c292a74e5b820d431da7506810ca0db936b000884159bd70ac292460e5c82250566f5c130a4a98396e0a8506dc9b58006420edcba98765432102f4204f43ad88e04106043aaf7d200831638e0c4da04196875b11c0830c20db936b001885a1d6c47020e2021d5be09707206875b11c0850c086df782542c801db97530eca864205f9403866f5d4c3a2b190819a50860ed483c6a05b97302b94a0b1c7066a50a81a0db8335285480c70819bd42e0000dcba967854321000bcda985673421000dcba987654312000dabc987654321005c4,
    0x3246871dd0002d923438ee8001f2bc259b6e001b643d8ec0a0043876e5d4c3b2a19081820918c87b1d8140807863d4ec0a0409c3052759e820ca18f53b2802861d7a21284a1488860a4eb3d0c0943052759e860c21938336cc4860c91c19b66262000dcba967854321000dcba987456321000dcba587694321000abcd98265407130384] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x208 : RangeOK 14 data14 185 data15 208 216 :=
  rows [0x3247569e58002d923ab4f2c001f2bc2fb456001b648e3d0ab0043b247569e580225923830ee80114c91d5a796008b648e0c3ba00474a8f3ed158104a5479f68ac08350c9c19b660432951e7da2b02296df084a128122a193832f4c1825a17cc49020c30d0be428610710586f31240850c2c3790a18429101db97530eca86420619403866f5d4c3b2a19081b650270c9c19674283000bcda987654321000dcba587694321000dcba967854321000dcba987456321000dcba987654312000dabc98765432100546,
    0x3ace970e50003d49ee7b0740036eb3a5c394004d95dc2eb7a0043a94ebf0e5802294a75f872c01172bb85d6f4008e529d7e1cb004d43721de50002c949ee7b074083524bc3b6f80430925e7d1cb0219492f0edbe011c14a75f872c0914a53c3af780498925e1d7bc025800766cbc122db50993a0c60eb3a5c3940807752a9e1cd0409cb952f0e6820c9d674b8728108b24bc3b6f80870925e1db7c06183ace970e504015d674b8728201aeb3a5c3941045759d2e1ca08264ae89763d842154a75f872c21132ba25d8f6108c529d7e1cb0a44656f2c3cb082164979ef7044860175db9126ace48026e92483ace170ed0a0165ca9787705060eb385c3b42844972a5e1dc1430294b8edf60a50255ecbb344600b2af65d9a2304400dcba967854321000dcba58769432100a42,
    0x14a79f472c00372a54fc39a008b529e7d1cb020d492f3e8e5810ca54a876df009152afa5c3940807863d4e0ac0419076e5d4c3b2a190818e291124bd79a2e24300edabc8935627401324a0c03b72ea61d950c840c5286000dcba587694321000dcba967854321000dabc893562740102c3,
    0x759d2e1ca0006bace970e50003dd4aa787340036eb3a5c394004d638e4d0ac0043a94f0ebde0022654a9f873401152a54fc39a008b952e1d7bc0046c31f26d060023a54a9f873401252a54fc39a0093529e1d7bc004cca953f0e68026a1b90ef2800164ea553bc380412752a9de1c020d492f0edbe010c254a876df0086524bc3b6f80470952a1db7c02454a950edbe012494a7875ef0093124bc3af7804b0dcae78536031831c7268560201dd4aa7873410272e54bc39a0832836e4d0ac0422c92f0edbe021820db93683010c924bc3b6f80870925e1db7c04b041b726d0602982497876df0186124bc3b6f80c60638e4da0c071031c52687604015d674b8728201aeb3a5c3941045638a4d0ec0842ca953f0e6842260dba93340308906dd499a0186052971dbec0ca031c5268760c014372afa24d589d004bd30440deabc8935627401334d18037aaf224d589d004db348800cdba987654321000dcba587694321000dcba96785432100c43,
    0x95e27bac10026c92ebf60d8104a4975fb06c083524f6bd83a043240b36e18d023168720c159811c2c39060b58096161c8305ac06100aedcb26985047132d4184ac39060b580c60436fbc12a071083e46dca004196875a11c0821808755efa4010c307cc19a940864925d7bce106096875a11c0831808756f825c1c2081ad7c3060e2040d6be18307802059ec0f30518102cf786182e001db97530eca8642066940381ac1276b603d58c9ca520a1db97530eca86420679488876e5d4c3b2a1908196560108147bcd62e0000bcda985374621000dabc893562740106c2,
    0x921c5eb7d043051e26f3c302c020d31b43a8400f2bc4f7582200d921c5dbe71044d1e26f3c3084160db433928482506da19c94261000dabc89356274010201,
    0x952e7d1cb0007a94f3e8e58006e54b876df0009b0c149d67a008e952a7e1cd004d43052759e802ca497876df008e0a53c3af780498925e1d7bc02584abe970e50201e54a9f873410270c149d67a0832925e1db7c0438492f0edbe030c254b9f706c201b2a5cfb836104c860a4eb3d0846758e84a12852238d31e0698500a1db9752cf0a86420689430430526d9e0c0143b72ea59e150c840d3304400dcba967854321000dcba58769432100582,
    0x18e39342b0010f2a385d6f4008d952a1eb7c0049c31da7506812494a7875ef009312a54f7d820c12925e1db7c0630431f56e20042324979f706c28c10c9a7d41614880edcba987654321035cc0303b72ea61d950c840d5306000dcba587694321000dcba967854321000cdab89056123470303] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x216 : RangeOK 14 data14 185 data15 216 224 :=
  rows [0x4a970e6db8003654b9f472c001ea53cfa396001b952e1cdb70026caf38e5950022437b2ea61d950c840c7008bdb0e182460046c371865a5002394a79f472c0824a53cfa396041ab0de184260218492f3e8e5810c88796e435c08e1b63c1284a048a864e3da0b0249586f0c21301262c37861098096161bc3084c0630952a1cdb70609685f0c213030c342f909a0418c081d6da7020e2040e6b81d30a30586f0c213052203b72ea61d950c840db2807054132deb70c968a3a4a0c83b72ea61d950c840d9286000bcda987654321000dcba967854321000dcba587694321000dabc893562740106c4,
    0x648d0e3ba0006b246871dd0003e5784b71ec00372bc439b6e004d648d0e3ba0043b246871dd00235902a3acf4011d0c149d67a0092863da4ce00049caf38e5950026618293acf401350c149d67a00b2951e7da2b020d6df084b228122a18f6bb100092561c8305ac0498b0e4182d602583246871dd0201e134c3ada8108b0814dd67a0864648d0e3ba0806c2053759e84131039ae074c20c8c8151d67a108c40e6b81d30a3058768c12305221923438ee8300b0814dd67a1844840a6eb3d0c3006f65d4c3b2a19081c232801db97530eca864206e9041c305275e9882483b72ea61d950c840df2412053be01826c4d97a3d490c001739cc9268761ace724600badec893567204135c924103b5ace044c410814dd7a6286000dcba587694321000dcba96785432100982,
    0xeb385c3b4000f527b9ec1d000dc3701ed258021d49ee7b074083524bcfa3960432925e1db7c0238294ebf0e58122a54a9ef704182524bc3b6f80c60951d7ea2b080a4a8ebf515840721938ef28020692a3afd456108c925e7dc1b0a30294ebf0e58522249ed7b34460c0a4f73d9a2314000dcba967854321000dcba587694321000cdab98265407130443,
    0xa4f73d83a0412951d7ea2b080a3ace170ed080365470bade8410b2a385d6f42089759c2e1da1402c1b7066a50a18249ed7b34460c12a54397ce308800dcba967854321000dcba58769432100242,
    0x102cf6079820890876db5c02083846dabe301044a059b6f408822a0e81b73904124175bd912c46ea0826a921858f6849228922102cf786184a412ebc39a54292000dcba58769432100241,
    0x3acf0e16d0013654a9f873401852a54fc39a00c3951c2ed7b0062a90e3f6cd803241f2b78e5ae0950050900e2952a7e1cd00e1293d8f6ce0114a4979f076c08c443b6bcf200470951c2adb702613ace9760d0201d4a5c7af7010272e54bc39a0832759e1c2da0422cb952f0e68218a48717b6dc10e1c3b6a8f20104c0edcba987654321038442303b72ea61d950c840e310c421db5e7900a3010edaf3c805221d674bb06830892e54bc39a1860752a9e1cd0ca04abd8f6960801e5470bb5ec401aa4f63db382013521c7ed9b100cc93d8f6ae080ca5470bb5ec408a1795bd12ce64a802849032290e3f6cd882265470bb5ec4118a4f63db382412521c7ed9b120c490e2f6bd890c248717b5ec48c0a438fdb36248800dcba587694321000dcba967854321009c2,
    0x2131a8f780001f24f7ab9c2004b43a06ce870043c2506769b0022a131a8f780011709419da6c008e021cbe7058a36d940fc04b212833b4d80515098d5da60048a92d17ec5b0254521ec73638210c3a9db5172e248c04e5349000cd0742a139586b00dabc987024351600ad6745c139280b0303,
    0x1087cda158000fa43e8d6c70025a1c386b650021e10f8371a80114870e1ad94008b843e0dc6a004700711e354ec3aa5892a0135087c1b8d4028ac43e78ad002254972bde68811810e3035ba808c525caf79a20468843e6da0c024521c606b75013824b95ef3440ac0871cda15808074387ae6cd0421a1c736856024150e38371a81248875b1cd8e0941438e0dc6a058021c706e3502c110e3035ba818c0879b1c14e0d40438c0d6ea071021c736d0603c035eb8e71143a00870f5cd9a1e00438eacd60109221e3476d0094810e3ab35805200871d59ac02904438eacd60158021e3476d00b40026188c311f7aac54cd368000dcba987653421000dabc987024351608c2] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x224 : RangeOK 14 data14 185 data15 224 232 :=
  rows [0xa43e78dc60007c970bde6a8012d0e81b3a1c010e8740f1b8c008ba34578cd6009610f2de84b811808796f425c08d0878c15d0e04e021e5bd09702b021e3573c001c810eb9e3718100e875d1ad8e084343c6a87e00482a1d0673c3024925ca978770128287419cf0c0b0043a0ce786058221d746b63831825d70b47a81a80875cf1b8c0e2043c6ae780078010f4de82b85c035eb8e71143a00875cf19ac1e000dcbae69074218353ec822837b2ea61d950c840e93680007cba98d654321000dcba987653421000dabc98702435160683,
    0x84c60ed3a0007c93def60a8012e49ef7b05400a724f7ab9c2006a92d57ec1b004590dbec872811a3835860ad0095101c8db67806a0d21c09be7063010eadf04b835008756f825c1e0001aa76c3d905348e778806863d0b2a7059c496a12204a436ebc13a1029b1e2096d508467036a59c085a0086df782542e0043ab7c12e1d0021d5be0970f000766d5c482b10a1b9ce600a436fbc12a330000cdab89056214370541,
    0x51f2362c38005d0e81b3a1c010f00d9bd686009286d30eb4a0049c0366f5a18025a01b352f8c0158870f59cc000c3d0e86c1b40096687325e40811a201b352f8c0950878d50fc00807846c0ed3a0406c0361f5a6820b10f1aa1f80120a87419cf0c092400dabc9870243516006ab3587024c91d0003bc287d94a51603c3,
    0x10dbec8728118249ef7b054401708147dad8208a43c60ed8a1480a185476b60ac010e1eb5bb0600a436fbc12a330000dcba987653421001c1,
    0x40366a5f18022a01b37ad0c406908147bcd82460806cdeb43131021e3543f00a0150e8339e18560108147bcd8360000dabc987024351601c1,
    0x10c29b361c010ec1b07c296008a430a6cd870045b06c1f0a5802398206d3b4c0134c1bc9670200ac430a6cd780061c0731ee258118341b92ce0408d0c1bc9670204a880e63dc4b027068371dc20815820398f712c0cc0c1bc7708206a060de3b841039068371dc2081d010c29bb630160086d81db140b01430a6ed8c058221c03756e0318087ad75e401a81a1d6c47020e20436c0ade80780306f1dc2085a018378ee1042e0043d6baf201d00d0eb623810f0042360769d0803583792ce0440581bd97530eca86420729025c2051f6b60822983792ce044119624cbd3a020980896230c47deab15334a10c3b72ea61d950c840e9294100dcba987653421000dabc987024351608c2,
    0x5cb0275960fac921d809668730a1598118086df7816408d0c1b1683c604a8d0e6142b3027068730a15981583439850acc0cc0c1b1683c606a0d0e6142b3039068730a15981d014766f989c120a43b37c0ae0941d1265e7b0058010ecadf3802c074540b9ed8160843b37c0ae0c6021d9be05706a068932f3d803883449979ec01e00c1b1683c61680d0e6142b30b8028dbef314880343b72ea61d950c840eb208ab1502e9d6104658932f4e80826086df7816448c0c1da7708224a000dcba987653421000dabc987024351606c2,
    0x48bd9762e800b64571fb4ac009b2af7bd424005321b75e09c0034c8bd9762e801b246df37894015922b8fda56048c21c5b90e7024c4896bf62d812a245ed72b480c06438b721ce0688917b2ec5d0806cabdef5090404e46dd73b4821192ba4fd4361092912d7ec5b084c437206d9d04a4086df382542610436f9c12a1310912d7bce50c8086f65d4c3b2a18901da3601225af79ca1d000cedba9876534120424780244b5739ec6120436f9c12a311000cd7014b328659a0641] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x232 : RangeOK 14 data14 185 data15 232 240 :=
  rows [0xf036c134879c5aa07812570668a59181583833452c8c0cc042b8fdb360688e06c3bd48035070668a59181c008571fb66c0e11c19a296460720e0cd14b2303a070668a59181e003b72ea61d950c840ed100b0edcba98765432103bc42283b72ea61d950c840f110980edcba98765432103cc4a210c2a3b1b42701cbb344ce2190100dcba98765431200007589ac6b4321d00dcba987653421000cdab65098214370404,
    0x124b83d6fa004b957bdea21002acabdef51080456cb14782740495243ab8cf60254925c1eb7d0225493d8f62e811888716e439c0931243b780ae060521b7c90e50330492e0f5be8210e49ef3785410c5243abd6f8096000dbca945378621000175026c8b349da0342,
    0x10cf5e02b8092740edb1204049561bc3184c0498d04b6e38c0324606f0a59181982c378630980d41a0d8770820862c0de14b2304b010e2cf05b82907037852c8c14c1a17c3184c1e0000dcba9876543120000cba987654321d00dcba967854321000dcba987653421000dbca945378621002c5,
    0x925cbed170025c95baf68e001aaca40797340154438b721ce0498b21d09ce5025470598c16301a4380edb12040d410c147d69a082a925cbed170421876e5d4b3c2a19081ee10c5256eb9bc2100b95e27da1b080a90dbe704a84066ca40797342115ab75305cc1094b21d09ce5084c590e84e7284a421828f792c3c0000a7b6c503d3948e79900ac3056f5a18885382cc60b184c21c076d890226200edcba98765432103d4a01486df382546022436f9c12a321000dcba96785432100641,
    0x58768c613012608572fb65c0c90436ebdb380660b0ed18c26034458768c61301a808572fb65c14901db97530eca864207c85306af5b15408602743ad89204341042b8fbd363c0000dcba967854321000badc42310978650282,
    0x4325871e6800ae1938f432800630c9c7a194003507ecda9458b3621040401a42f836a6151cd8871010071648e3d0ca0043d970ae6c80022a192c38f3401172ba2fd456009595d17ea2b004cb247069e5002aa1938f432801621db9752cf0a864207d82345970ae6c80122acb8573640093181d6c490204a8846e3d0ca0430cabde95708402e55ef7a884202b2af7bd44220150ba1ec896537240d38c80c700edb920440a8c9061db9420850ba1ec893567240d384824700edb920441298076dc9022460c03b6e48112483241876e50a0150f9ab1e00508887cd58f00286021eb5c79014a000592a1f33c4e6d083a52c087d158ec02a2400dcba967854321000d0ba987654321c00dcba58769432100843,
    0xb0dc189260104b025c71e6840a2c370638982420157bd912ca64e80271900990db84e6a8824582313b4ec4124c1189da762490804b6e3dc13203025c71ee09a010f9ab1e00548181d6c47022e0000dcba967854321000dcba987654312002c2,
    0x586e0c293000a6c370614980057618ac51a2006960813d4cb003543071ee258021d8231378ec0115643d921aa008b608c4de3b004710deae748002658232d3b4c0134c1189bc7600aa608cb4ed3024c304626f1d812a2c33588e04105365a2b9d20100b00dcba967854321000dcba587694321000dcba987654312000d0ba987654321c00dcba987653421000cd0742a139586b03c6] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x240 : RangeOK 14 data14 185 data15 240 248 :=
  rows [0x42bd7a12e00290bd3c9785624e1a022400ac857af425c00d21512268ec419db6a6f803543701e5258021c3b72ea61d950c840fd008bc0e6b4183023010f2de84b811a087ad7364009b0184957302ca1bce674827410f5ae3c8015608796f425c0ac009bcceb9625015260083b0076e5d4c3b2a19081fe18c043d6b8f200d400aed942816c3075b27c35800e1c8369853b2e546718070024ab98165c0d7300dcba98765431200042ba89356d7c0100dcba987653421000dcba967854321000d0ba987654321c00cdab89056214370447,
    0x643e8d0ca0014b21f46865000ac1fb36a514ee188410b003907ecda9458b3621040c01a610f835b2800d4c87c1b91400aa957b1ea2d0225321f46568012290dba34328100e86dd1a1940843436e8d0ca0430a1d6376c3825050da2b3b40200ec90759da0100b00acbd987654321000dcba967854321000dcba587694321000dcba987654312000dcba987653421000d07a94b358621c0386,
    0x421f36865000a610f9b4328005a0fd9b528a770c42086801c83f66d4a2c59b10820e00d20fd9b530a966c42082809486f65d4c3b2a190820208d0871cda19408074387ae6dc0421a1c706b65021890e39b4328120a871cda194092143ac78de604a0a1c3d736e031090e1eb9b7018c12af63bc540d404386acde00803cabd8ef150403654a9f876c208615d202657a8ead184d883105f66d4c2a3b190820a20d0871c1b8d41086843e0dc6a08464a953f0ed8426210f8371a821512af63bc541105438e0dc6a089021c706e350449037b2ea59e150c8410711280becda945378621043445810e38371a826412af63bc54200d0de07a93b458621c42480a610fab358041192af63bc54210c43860edca1402a1d63c6f30a4050e3ab358052092af63bc542d0000dcba987653421000dcba58769432100982,
    0x8754272dc005642f7b39ca0069d0cb824e100354036a71e5802a885ef7b254041201bd86b02d4964f24c810590bdef64a8086485ef7b2540613a197049c20468806d4e3cb024c4036a71e5812a201b538f2c0d2100da9c79606a0217bdec95038821e5370438210c8754272dc10c243aaf79d209410ed07a94b358621c404402f832d88e04452042f7bd92a2310e0cb62381124810bdef64a8944303b508e044d008794dc10e290100dcba987654312000d07a94b358621c0602,
    0x8575fb26c04121d97a051482c6eb24b810590aebf64d808642509a0f72ad5c3842f0252e0dc18b240234705e0c693012a08575fb26c0ca1c17831a4c06a043ca6e0870421a1e537043821888575ef3a41283c19a847020c60e0cd423810710076e5d4c3b2a1908206200e1ce0b527ad690438838805876e5d4c3b2a190820a202708147d8da10a800705a93d6b4821c00bcda985476321000dcba98765431200443,
    0x85ed7b27420c042bafd93613000edcba9876534210424802e1028fb358411442f6bb9d22209e0cb62381134021d63c6f30a407b01cc99045a00870f5cdb82e0000dcba987654312000dcba98765342100242,
    0x8575fb26c04921095920ec57a27ca17812510aebf64d8192382f0634980d408758f1bcc0843430a6ec8d043110aebde74825048575ef3a41483c19a64c820e200edcba987654321042c401c3b72ea61d950c8410d100b00705a98d6b4321c00dcba987653421000dcba987654312000dcba967854321000507a94b3d8621c02c5,
    0x42bd7a12e0069d1235c970003510ed84e72811a3832c63498093181c7b028c04a8c0ed32841027060769932081a8303b4ca10418c043bcb92e00d40957b1ed2a082190af3de6c841810f3835a1c20c442bcf79b210680ae13c87b269540d3844308876c2739421c1b80e64c82306000dcba987653421000dcba987654312000dcba587694321000dcba967854321000cdab89056214370405] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x248 : RangeOK 14 data14 185 data15 248 256 :=
  rows [0xc91c7a1580027648e0c3ba00154b952f0e6800ae1938f42b000630c9c7a1580035972a5e1cd001ce2ed3b14a001c5923830ee801550c9c7a15800b1648e0d3bc02053247069de010a1923834ef008550c9c1a7780438648e0d3bc025432471e8560201dd4aa787341016eb3a5c394081564830ecba0802bace970e504055920c3b2e8204b0c9c7a1741031640a3db8c1802c32755e180c05037b2ea61d158c84111343000cdba987654321000dcba967854321000dcba987456321000dcba789654321000dcba985674321000dc0a987654321b0606,
    0x871cda1740027843e6d0ba0015c1a73685d000c65d78734a800732ebc39a540069834e6d0ba0058cbaf0e695004c50e1abb42c084308da7c1580429975ecda210218cbaf66d10811a10e1abb42c0942870d57bc00807846d3e0ac0405a1c73685d040960d39b42e82062871c1ad741044843c0db6a0822a1c706b5d041925f497ab0428c0870c1db7430210186943e02ab5dc751cd0c01d92a34efa43094463351000dcba947658321000cdba987354612000dcba789654321000dcba985674321000dc0a987654321b05c5,
    0x21b6c75058009ec0fb605180055087cda156002b438b6ea0d0030985c370a68018ac358608d000c68716dd41a006530b86e14d00334bf28e695001a6c358608d000d5607db028c00aab03ed81460205581f6c0a3010aac358608d008946170dc29a0462b03e4d6810234581f26c3081222c0fb605180915607cda9020498b03e4d8610254581f26c3081a225f8976b04108a43aaf7d200861436d8ea0b0802985ea7340840520d39b42ac202a86db1d4161025438b6ea0d0822985ea7340841510e2dba83420c2617a9cd021064436d8ea0b0842c1a73685584244c2f539a042128617a9cd02111430bd4e6810a30185ea7340852410db62eb80300a870c1db742087648e0c3ba104502a4b38f6e151d8419a41166171bc28c2090864e3c0ba1048985c6f0a308252193830ee841301db97530eca864208790c8185c6f0a308a18c2e378518452108da15d66240ab0de183241244185c6f0a309240c2e3785184d00870c1db7428070edcba9876543210444a02c205a50f82e89771d47281543860edba1802985c6f0a30c050c2e378518612043daf6b20311000dcba947658321000dc0a987654321b00dcba78965432100ec3,
    0xc87b1d4160027648d0e3bc0015c31ea7505800d6193ab4f2c0072c91a1c77800aa863d4ea0b0118d86f31240810e2c3790a1840950c91a1c778080b640e8dc3b0812b2401ed5e040c6c0f53a1842069607a9d0c21430b03d4e8610b0832470659d08819d7a470ca84422c87a15d70260264830ecba1802c327056d98c051920c3b6e8640961bcc4902321000dcba967854321000dcba987456321000dc0a987654321b00dcba98567432100544,
    0x34b85ef240005561bc850c20428864e3c0ba1048b2418765d0c01619382b6cc602961bcc4902309000dcba967854321000dcba987456321000dc0a987654321b00dcba78965432100184,
    0x1923438ef00814c87d17940100c64830edba1012c3271e05d080c5920c3b6e8500b0c9c15b66303000dcba967854321000dcba987456321000dcba789654321000dcba985674321000dc0a987654321b0185,
    0x834d0e6ba0013c1b68725d000d65d78734a80073607cda9020438834d0e6ba0403868d994d3b2a47602962214617cda902143030be4d8610a903241071de090a03b72ea61d950c84113250800dc0a987654321b00dcba789654321000dcba985674321000dcba987456321000a16d937b5082c40285,
    0x10da03b6e8004f607db028c002a643e8d0ab0015b1a746855800c58d3a342ac006b0c9d5a7960039db0e324810038d81f6c0a3002a98d3a342ac0162616dbc29002a6b03ed81460205581f6c0a3010a81fb7008c62d92568bf047804edcba9876523014bc1560c2db785200d4486d01db74082743680edba0802b1a746855840550da03b6e8204a617a9d0c2105400ab19876542e3cd1bc4544c2f53a1842548617a9d0c2155000dc0a987654321b00dcba789654321000dcba985674321000dcba987456321000dcba96785432100082619d7b503ca405c6] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x256 : RangeOK 14 data14 185 data15 256 264 :=
  rows [0x215cd9be70044c3051e5f20c0482f2b8de098502574c1360000cd0a985674321b00dcba967854321000dcba987456321000dcba987654312000c4,
    0x21c536f060001f0779525cc008b087c1ad58006800dcba789654321000dcba985674321000dcba987653421000dc1493705a82b600c4,
    0x421e8735600116a030f993401a12e58bbc36301200cdba987624051300dcba789654321000c2,
    0x5976bc2cb0006e5ec737948004f2e583dab6002b0a57e49826dc3b10434024c2afb526081d8c5710700c50edcba987654321046403201c96ea5ba300f4511500c90ebcd498761a325045403465c6cbb570028a0fb97531cca864208b80e4076e5d4c3b2a190822e09232e597bca2102a0025ba9876c03d1400dcba967854321000dcba78965432100021d49876c03b5a0304,
    0x68f63a149810843b72ea61d950c8411b20c800dcba789654321000dcba967854321000dcba98765342100083,
    0x430eda1860003a1876d0c30009e90f9b4230005687421b0d80047430e8d6a100329825370c68019900fa35a8400d1a87c34190006940d683ea1003560eaba749801e10c3b68618010f83dae8b260145430e6d8a100c2cb8de76a9011850c39b6a040942609b1cd420864304d8e6a104a2182736c508261100fb6861820546094dc31a106243a8dec061003a1d46f6030820f07b5d164c420a6095bc30c218043a10e6dc10c098256f0c308610373aea61d940c8512d2188304ade18611c0076e5d4c3b2a190823a4902083ac47c1752f18aa3980d050e9ba70644935a99e61146095bc30c328200dcba987653421000dcba789654321000d1209876543bca0803,
    0x25c6cb797000d01db79528e6b0c2408f80684baede7108801e5cb07b56c40261db97530eca864209090c806f65d4c2b3a190823649032e36bbc58290400dbca947358612000dcba789654321000d2109473586cba01c3,
    0x972c1ed5b000d856bf1cc132a658820a01160fb97531cca8642092806487092b49bd58466a24601a0179aed3420490bc68a8068cb8de6a2900b439030f628410c92e36bbc580944001256937ab08cd400cdb89a7624051300dcba7896543210002153967ac04bd800bdc49a731805260205] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x264 : RangeOK 14 data14 185 data15 264 272 :=
  rows [0x10c3b685a0004f0c1c9a744002b403e8d6a1007421d68c6030101f8771d0a4c084260915c2da0426e2db781960214e8210c1f3011a0c135baa0410c8609add50208c4304d6ea8104a21826b754083180c135baa041a80609add5021c200edcba987654321049c801c0158f12ac638b65c7f20876084de23a1045076e5d4c3b2a190825241906091bc2d4228600dcba967854321000dcba789654321000dcba987653421000dbca947358612004c4,
    0x759c1e2db0023e0ef3a2c9801950c3079b6800cc807d1ad420068d12c5e0790034cb960f6ad801a94771d0a4c00f0807d1ad4200e8c1de5497300a2e8967483a805a30779d164c0843a258bc0f20429c1de745930230e8967483a811a34431509cc0942609d1ad420864c1de5497304a260ef3a2c9831830779525cc1a80ea3659bd21418403e6da810a14182736d4087000c139b6a043840eb383c5b62007001cba98765432d000dcba987653421000dcba789654321000dcba985674321000dcba96785432100605,
    0x609add5021c000edcba98765432104ac801d8213788e840552e365dab8206800dcba789654321000dcba985674321000dbca947358612000dcba98765342100104,
    0x201f650c30003a10f9b0368001f0d5a7c096001e430eca1860013a1874635080114c129b8630008c86d903b40004784a3cde060026a06341f50801390db20768000c6861d18d420065304a6e18c0033201f650c3002390e283b1b42047081a7d8d4108a43a60ec8d08909825670c3046029034fb218231060959c30c11a0304ace18609c02186c7653056010e283b1b4304260959c30c1920304ace1860cc02186c7653074010c3728618611060959c30c328000dcb89a7654321000dcba987653421000dcba789654321000cd1493702a85b606c4,
    0x5207361ec0003d00fa31a84009805db712cf4a07828948026a0360d69c0013900fa31a8400d8807d9430c008e403e8c6a10066076e5d4c3b28190a25a028a81427cd9a014c403e6c8a100c620509f366807210c39b2284060a19db7134eca804268e822618264735082510c139b22841300609cd91420984304c8e6a104e018273645082e00c13239a841a8060991cd420f0040a63ec8d084520531f646846214b5ee5b84240660959c30c128252b1de69709809825670c304e00c123386982c00a563bcd2e1601403d1ace60b801825670c306600c12b386183500807a359cc1d003048ce1a60f002187650c30801e0f1b91e804026861d18d422045430eca1861101a958ef34b89804c13239a845880609cd95022e00304ace18619011824670d30d800c12b38618740060919c34c3c0000dcba987650321400dcba98762435100b02,
    0x430ead6c100a2a1870d6e300c14c1306b7a01288609c35b8c0984304e1adc605c018260d6f403500c1306b7a01b00a5af72dc2120330486cdea09412958ef34b84c04c1386b3582700608d1d95a1580430e6cd8a1003a1870d6e4081150c39b36284406609835db03a0000dcba987653421000dcba987654021300dcb89a7654321000dcba98762435100404,
    0xc1307b628020c609035b8c0107304c1ed8a009370ee3a2c9805150c386b718030a60983db140186304e1adc8043218260d6f402510c1386b7181308609835bd00d4052db7e196084198240d6e304608c121b37a82504861cd9b14200700dcba789654321000dcba987653421000dcba987654021300dcb89a7654321000dcba98762435100016ba582c9437d00386,
    0x861d18d420045a86e3d04b0023a186b70c5001890c35b862800cd2ebc5a396006a430d6e18a00713acf0e965805150c35b862802c4861cd95020805304e8c6a1042221874635082114c13a31a8410c8861bd034c094486ad3e04b0803c357069a5840a9d6487b72c4034807cd9502202886a4deb3010154baf5e690880e10c346b1a040c4807d18d422068403e6ca8110541827463508a180c13a31a8451c015bc2736e0508b8c8894b01827365408aa803b72ea61d950c8412f2d4000dcba987653421000dcb89a7654321000dcba967854321000dcba789654321000dcba985674321000d1ba98765432c006c6] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x272 : RangeOK 14 data14 185 data15 272 280 :=
  rows [0x609a3d9140106304e1adc8042218270d66c04110c1386b3582240861d19b4c2023430e1adc6109098240d66b08488c1386b7185240608d1db582d0000dcba987653421000dcba987654021300dcba789654321000dcba985674321000dcb89a765432100245,
    0x304bb6415c008a609d1ad580046430e8d6ac002390e6a9cb800137075424c9c00ca609d1ad580066c12ed905700a298270d6e402110c1386b72010c983bc0e86a0944c1de0543206a018230d6e40411837b2ea61d950c8412f300700cdba987654321000d1ba98765432c000dcba987653421000dcba987654021300dcba789654321000dcba985674321000dcba987624351000dcb89a7654321000dcba96785432100349,
    0x21874635080115d4ba7472c008cea5d3a3960047752e1dc9b0026a93f4e8e58016d0c3a31a8400cb50dc1a8760066752e9d1cb00a3293c8f65e8200dd64b3786c100ea4f23d97a08437592bced10803bac95e7688403d49e6f3b4420370d5c7a096102700dcb89a7654321000dcba967854321000dcba789654321000dcba985674321000dcba987624351000dcba987654021300dcba987653421000d1ba98765432c000cd1493705a82b603c9,
    0x846d0e3ab0007cbae8f6158006e02993b4f000392e36bd85a001d80a64ed3c000f40265769b000ba02993b4f0006d014c9da78003a971b5ec2d002ad4071eb620031602993b4f0106901469dad8085430c4ea18604301862750c302192028d3b5b010e06189d430c08e030c4e81a604e04236871d58402e0290fb1b4205508da1c75610830edcba98765432104c443068238f7190230148da1c7161181a40b6e38d08c450471ee3204e002fb34e4069d1896133158080a43ec6d0c3050471ee320660202993b4f050286189d42d0298000dcb89a7654321000dcba789654321000bcda98701432560783,
    0x304ed81a6001b4b8daf616801568c3931b60018a61509dad8083430a84ed6c042a1826576b402190c132bb5a011c0609951bcc0960304caed68066052368741d8402e8c39b721021074876dc11a10c130ae6dc840a40075e6d49b80a412b2662902615cdb908168030a84ed6c140a076e5d4c3b2a190826a582060995dad02c8000dcba967854321000dcba987654021300dcba789654321000bcda93701482560484,
    0x10c981c756000b00bdca98761045230041,
    0x836c0e4ad000bbacf168de0006e0db0392b4004f2ebc5a378003a975e1dc2b009c4186b7256020d20c35b92b010a860991cd420864a30d6e48c04984baf5e690881a0c13239a8450c060991cd42292000dcb89a7654321000dcba789654321000dcba985674321000dbca98735061240304,
    0x83ae4d06c0003bace8f1658005dd67478b2c0037075c9a0d80027971b5ec2d001ac1d706a36000da5c6d7b0b400712ebc5a378003a751b9ec2d002ad41f06a36002e25c6d7b0b402632e36bd85a013883ae0d46c041a41d0636f2021528e38351b01260eb3a3c596100b97d21ec5b0811c1d0676a3040c25c6d7b0b420632e36bd85a103883a0ced4608584b8daf616844865c6d7b0b422601db97530eca864209b900d41d0276b6080ca5c6d7b348407107409dad8283030e8c61a414903ac896df60b401902e38e886014c8171c744312000dcb89a7654321000dcba789654321000dcba985674321000dcba987456321007c4] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x280 : RangeOK 14 data14 185 data15 280 288 :=
  rows [0x836c0e4ad0018d4069f236002621a90fb42c401d2e58bb7c2204a0edcba98765432104e483220e81bb530508861d18c348298000dcb89a7654321000dcba789654321000dbca987350612401c3,
    0x25d747b0ac001f2e58bd63a001b975d1ec2b000f51b6072468009e8db03923400661db97530eca864209d804c055ef449933e028a212013546d81c91a00b1a36c0e48d0098815f6c4a6309d3a82360330197db5205028cea69080e44bae9625880a628db03923410692eba37d840854a36c0e48d04981874630d2026803b72ea61d950c8413d09c00edcba98765432104fc36025c6cb797032412e365bcb81d00005bc89a70d3412600dcba789654321000dbca9873506124005cb89a74d602130504,
    0x1061cda9580033308a6de4c001b18456376a0015a5d78770ac0263509a1cc76100b830ea6cd408118676db4a3d2c19082962a0907409bcd8302100dcba789654321000dcba985674321000dcba987456321000dcba987654021300cd13907654a2b80205,
    0x418726d360001ea03934db0001e6114dbc980016830e6d4ac000bbacf168de0006e0c39369b0004f061cda9580031830e6d4ac0019c18736a56000d4c229b7930006d07418dda8005530814da6c002b418736a56002c65d786f70802626114dbc980834308ac6ed4042a184726d3602480c239b52b01260611c9b4d809a0308e4da6c0690184527636840c20e81b79302062609b18d421032308a4ec6d0858185436f26044c0c23a9b3503241a39ca72e01d0008756edcb390a421184c02e0e81379b0604661509bcd8312006a14e320bd958c715cc48402e71e15ab478d0847352000cdba987654321000dcb89a7654321000dcba987654021300dcba789654321000dcba985674321000dcba98745632100806,
    0x830e4da6c0003c326d1df00003e0c39b52b0002f2fc25b6b8001b830e4da6c0013c18736a56000c60c39b52b00067061cda9580035306c8e4ad001b60eab9f48000e4c1b235284008c60d91a942004783ad0e46c002a98360d26c0015a0c39369b0010f061c9ad5800c5306c8d4a1006351b607246804c4c1b2392b410686114dda980854308a4de6c0462183647256824c0c1b2392b4130060d91c95a09a0308e4d6ac04e018364725682e00c1b2392b41b01061d5b88c1023306c8de4a081818636d0c2040c4c135b2a042064611d5b88c1120a3d40ec860890983656f24044c0c23ab7118234061a91d94c1520308eadc460c90184756e2306600c3523b2983a01061cd9a942007308a4de6c102241d026f3608114c1b235284408c61149bcd820c083a04de6c1060983646a5088308c229379b0418861509bcd821c0308a4de6c1160184526f360a300c1b239368530060d91c9b42a8086a40ed3b1805c1d30766a0c20cc2a1379b063001b95730ac482e07c6798c0984526f360ca0819d4eac77103a2487f358000dcb89a7654321000dcba987654021300dcba78965432100e83,
    0xa30e6d48c000bcb962f58e8006e8c39361b0004f461cda9180035306c8e4ad001b51c68723600154c1b06936000ad461cda9180091a30e6d48c0049d18736a460025437b2ea6151d8c8413d01c1306c8d41a00e102f65d4c6a3b0109a7a092260d91c95a0834308d6e4ac042a1846b7256023103b72ea61d950c8414509c0306c8e4ad064018364725683240c235b92b0198060d91c95a0e80a30e8dc460811985347626844803b72ea61d950c841411121308d6c4a10891076e5d4c3b2a19082862302614d1d89a11a00decba98567432105245600c29a3b1343240611ad89d41c80d1ec732900e8005320f1902ebde448ae601619b7530a8edc4602679841b275599400ca083b72ea61d950c84147340964eab32801a4000e55c4b682f193a1ca69032e365bcb83c0000dcba987654021300cdba967824351000dcba78965432100983,
    0xc13b685a0006cc8171a74401850debca98537061244fc0644c39237298106861d099ad409240edcba98765432105242640c3a1335a81341c3b8e65200d20b2ed765940805b21dc70568420d90ee382b4230216138f0ad5a3c68423942a03b29d58a66874490fe512861d58c3082a8400dcb89a7654321000dcba987456321000dcba987654021300bcd3907614a25800dcba78965432100385,
    0x1847630d200418c23b18690024d2e365dab801310edcba987654321052c1418c392372981069c39aa72e0085430e84cd6a049270ee39948024c033b6ea51e098d4413519200edcba98765432105347401d4b07b66c40172e583dab62023971b2ed5c10189847266b5084825c6cbb5704242611c99ad421a000dcba987456321000dcba987654021300dcba789654321000dcba985674321000dbca987350612400dcb89a765432100406] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x288 : RangeOK 14 data14 185 data15 288 296 :=
  rows [0x42558731e8003e1aac390f0003709561cc7a002786ab0e43c0019d42706b1d801c03b72ea61d950c8414f0071a84e0d63b007852471e83580486e931b8234025374da9c1180131ba8e0d43c00b852471e8358068433b6d241e861948d530521304aeb18608221825758c304190c12fa069822c06095d62d031203048eb16a19501825f50b40d48032e5d609b93680c46f3d0000cdba987456312000dcab987654321000dcb89a7654321000dcba987654021300dcba789654321000dcba98567432100506,
    0x20559f4368003a1aac390f00037481cda716002b40ab3e86d001752071eb4580186e931b823400d3751a1c6980071a40e3d68b0070a057369c5810a03b36ea51c160c4995304290edcba9876543210544118502b9b4e2c09501db97530eca86420aa86141825758c304190c12fa069822886097d430c14603048eb16a19501824758b50d080c123ac5a878006091d62d43c2000dcba967854321000dcab987654321000dcba789654321000dcba985674321000dcba987650321400cdba94705831260506,
    0x648ac3ed00007bacd96f0e0006e1938f42b000630c9c7a1580033975e1db2c0038cbaf168de001c992283b0f42006eb363d85a101286a43de0c0818bacd8f6168414a1a90378f060612f6a3bc58307000dcba987654021300cdba987654321000dcba985674321000dcba987654312000dcba987456321000dcba967854321000dcb89a7654321000dcab89674523010308,
    0xeb365da38000f752c9e1bd000dc3571e8260009e1ab8350f000652e58bc37a0033759b1de2c0026cb962f0de801865d7874af000cb2e58bc37a007186ae0d43c005954371e826003865cb1786f402c2ea593bc361012975ebdc1208184b965ef0a840ca5d7af704820e173a2bd8e410b0759b1de2c1002c3520769e08095d66c778b04088eb363bc582045972c5e1db1030cbda8ef1608191d66c778b042892f6a3bc5830600decba9874563210564c3825ed4778b062c0eb363bc58354000dc9ab87654321000dcba789654321000dcba985674321000dcb89a7654321000dcba967854321000dcba98765402130706,
    0x43269f0560003e5cb1786f400372eba5c378004da83c4e06d0032d41e2703680306a0f1381b4018750789c0da00c5b92c5e17d006c5c962f0be80706e4b1785f403850d469d81a103097b25ec1d08385cae960f3843403b72ea61d950c8415730c00bdc9a73105862e451cc7002ae5e1589380f4706f354000cdba987623451000dcba789654321000dcab896745230100dcba967854321000dcb89a765432100405,
    0x10c189c75a0032304dea18600321826b70c50030b8875cee4020610c9b47d80200d863c4d0ea1042d41e2687308306a03134f984189509a19c6c30c000dcba987654021300dcb89a7654321000dcba967854321000dc9ab87654321000dcba78965432100245,
    0x864d0ea3c0007c3568721e0006e18f1382b4004f0c789c15a0033304dea1860032541e2703680196a0f1381b400e350189c6da0072860c4e3ad00591826f50c300390c137a069802c950789c0da0261304d6e18a0131710ec9bd8041c21a8d3b0342160609bd430c126000dcba987654021300dcb89a7654321000dcba967854321000dcba9856743210004c7a58b69d31200405,
    0x34c398aa04006261bcc5502103030de826a10860186f4135088302e5f873494418243bd26f6021c000dcba789654321000dcba987654312000dcba967854321000dcb89a7654321000dcab89674523010185] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x296 : RangeOK 14 data14 185 data15 296 304 :=
  rows [0xb9e15dc72000dc326d76018009f4c398aa0400630d469d81a0033215d937b0001c98376d0c20018aa135bb00c00c7a61d04d42007130d41a2680039698731540802c61a8d3b034016461a8dc3140162d30e826a1013098376d0c200988c37a09a8420e061bcc550210b030de826a10920186f4135084980c353a0698268061bd04d421a4086a40ed3c1007876e5d4c3b2a19082b240970d481da78220730de826a111203af4e125888906a1b8334d044841b79530e6a024c9ca39121baf4e125888d021a903b4f0540c61bd04d422a4009a4320e816c7db527cad00c37a09a84648061bcc55023a0000dcba987654021300dcba987654312000dcb89a7654321000dcba967854321000dc9ab87654321000dcba98567432100846,
    0xc9141da780027648a0ed3c0017e98731240800c4c13b685a000650c9c781b400330edcba987654321057400e42f661d95083a8f046f003bd30e824a10038986b0d124001cb4c39892040162609db42d000b230de624810818186f41250841c0c37989204216061bd0494210f000eba28967d5c4314bc45c03b72ea61d950c8415f155030de428610d5032450769e0803c3b72ea61d950c8415b201b00dcba9876543120003cba987654d21000dcba987654021300dcb89a7654321000dcba967854321000dcba987456321000dc9ab87654321000dcba789654321000dcba98567432100509,
    0xa4f73bc3800030040,
    0x321ec76050001d922833b4c20190c7a9d814103000dcba987456321000dcba967854321000dcb89a7654321000dcab896745230100cdba987654012300c5,
    0x86d51bc180007643e8d0ac0005b21f06d46000a990fa370282014c9141bc78302800cdba987654321000dc9ab87654321000dcba789654321000dcba985674321000dcb89a7654321000dcba967854321000dcba987456321000dcba987653421000dcba98765431200149,
    0xc87b1c1580007759b1de2c000ab24506f1e040299228378f020510d481bc78303000dc9ab87654321000dcba789654321000dcba985674321000dcba987456321000dcba967854321000dcb89a7654321000cdab89674523010147,
    0x190f43aa30000ec9141da78000b860c3de4a001943061ef25002519032378e821110c187bc94303000cdba982654071300dcb89a7654321000dcba967854321000dcba987456321000dc9ab87654321000dcba58769432100186,
    0x32450769e0002d92283b4f00112c8191da74008a21d7eb09508183245067698422192283b4f0400f2b6e3da582013860c4ed3a101843062769d080caa0313b58c40e10c189da74223000dcb89a7654321000dcba967854321000dcba987456321000dcba987654312000dc9ab87654321000dcba587694321002c6] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x304 : RangeOK 14 data14 185 data15 304 312 :=
  rows [0x255f6fb04800172afb659c2000f957dbec12000dcabedf6090012ea031bb4d000d50d481da78008795b27ec1d004590ebf584a84180875fac25420d12b64fd83a109886a40cde3085410ebf584a84580875fa42d424c150187bc8c306000dc9ab87654321000dcba587694321000dcba987654312000dcba987653421000dcba967854321000dcb89a7654321000cdab89056214370387,
    0xc9141da78000b648a0ed3c0007c35266f180006d90f63b028004ec9141da78002b860c4ed3a0019431ea7605000cea0313b58c00e50c189da74023286a40ced3081c324506769842a087a75c2d424210c7a9d814123021e9d70b50928431ea7605068421830f79286420c8187bd143a0000dcba985674321000dcb89a7654321000dcba967854321000dcba987456321000dc9ab87654321000dcba987654312000cdba98261407530447,
    0x192283b4f00016c8187d51a008a860c3de4a004a431ed67020805590f633828404b0c187bc94221400dcb89a7654321000dcba967854321000dcba987456321000dcba987624351000d05a2816b4397c0185,
    0xc9141da78000b863d0ea4c000bc356871a60006d90f43aa30004f0c187bc940094860c3de4a004b43061ef25002d1903368a0c01a90c187bc940812860c3de4a040b32061e8c50214a1832b78d02130c8191bc74128800cdba582694071300dcba789654321000dcb89a7654321000dcba967854321000dcba987456321000dcba987624351000301a582694d7bc0347,
    0x1487b6c25c001642b6fc13a0089521e9d7b0004510aecf3d8042208579f66c024210d461da982013215bde097110843062769d08848856f7825c44a10c189da742a1000dcba987624351000dcba987654312000dcb89a7654321000dcba967854321000dcba987456321000dc9ab8765432100286,
    0x1487b6c25c00170d481da78000f521edb097000da90f6d84b8012d487a75ec00114a5af23d60008b860caed34004710adbf04e80265487a75ec00134a43cfb360024a860caed34014510aecf3d804260857679ec025110d481da7820270edcba9876543210584810c337aae25099d4c0559204700dc9ab87654321000dcb89a7654321000dcba967854321000dcba987654312000dcba987624351000dcba987653421000074532c1ab986d0407,
    0x321f4686500225487a75ec00114c87d1a194008b640c3ed8a0047435266f1800265487a75ec00134c8187db14028a215e9d7b0084410af4ebd80426190fa37028251086d019db41a80648a0ed3c1005b2450769e0803e1a93378c0403686d41db182027000cba987654321d00dcb89a7654321000dcba967854321000dcba987456321000dcba987653421000dcba987624351000dcba987654312000dc9ab87654321000dcba789654321003c9,
    0x21ab0390f4000f0d581c87a000f86ac0e43d000dc3560721e8009ea1b8f4130008a1db9752cf0a86420b28026d4371e826001943b72ea61d950c841630145304aec18610221825760c308190c133a069842886099d034c216401c4ba98765d3e2056c95103b72ea61d950c84167354000dc9ab87654321000dcba789654321000dcba985674321000dcba987624351000dcba987653421000dcba987654021300dabc987654321000dcb89a7654321000dcba96785432100389] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r14x312 : RangeOK 14 data14 185 data15 312 319 :=
  rows [0x190f6382b0000ec9141d87a000b863d4e0ac000ac3275668188052193ab340c406951881bc6c205400dcba987654021300dabc987654321000dcb89a7654321000dcba967854321000dcba987456321000dc9ab87654321000dcba789654321000dcba985674321000dcba98762435100189,
    0x648a0ec3d0007c3560721e8006d90f6382b0004f0c7a9c1580031860d4e3ac0019431ea7056000cea0f5381b000e3501a9c6d80072863d4e0ac0058c306a71d6002ca193ab340c406151881bc6c2070864eacd031058546206f1b083c192334d68042e0c9141bc782aa000dcba987654312000dcba987654021300dabc987654321000dcb89a7654321000dcba967854321000dcba987456321000dc9ab87654321000dcba789654321000dcba98567432100409,
    0x861cd9b140003430e6cd8a0003b207469d60002d903a34eb0001f0d581c87a001b86ac0e43d000fa187366c50009cc129b463000b66094dbd180aa600dc9ab87654321000dcba789654321000dcba985674321000dcba987624351000dcba987654312000cdba987654321000dabc987654321000dcb89a7654321000dcba967854321000dcba987456321000dcba987653421000dcba9876540213024c,
    0x3207469d60002d903a34eb0001f0d581c87a001b406a3ec8d001732071ee450020d9038f7228010f0c1c7a958009300dcba789654321000dabc987654321000dcb89a7654321000dcba967854321000dcba987456321000dcba987650321400dcba987654312000dcba9876243510003c5a2816b4d97001c9,
    0x1903a34eb0001680d47d91a000e640e3dc8a0011b2074669d0808618f6b38104062c81d19a7420a100dabc987654321000dcb89a7654321000dcba967854321000dcba987456321000dcba987650321400dcba987654312000dc9ab87654321000dcba789654321000dcba98567432100189,
    0x101a8fb2340014c81d19a74200500dabc987654321000dcb89a7654321000dcba967854321000dcba987456321000dcba987650321400dc9ab87654321000dcba789654321000dcba985674321000dcba98762435100089,
    0xedcba98765432105ac000c3b72ea61d950c8416d00070edcba98765432105a4003c3b36ae259d148c056f001b0dbc9a7856243e1059c007c3b36ae259d148c0571155900dcba987654312000dcba987654021300dcba987653421000dcba987456321000dcba967854321000dcb89a7654321000dabc987654321000cdab89674523010188] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x0 : RangeOK 15 data15 21 data16 0 8 :=
  rows [0x804fbe7d3006871830cc620081d8f8a71284041ac7c538942024e80f13c4e7013340798f3e20193203cc79f100cc9c698d13e0088743ef68a900453407a5f3e9841990fbda2a40214d295e7bcd611830ed1ba98765432c00edcba90765432180edcb9a8765432100acd1e35748690b20edcba98762435100e582a9c74d63b010306,
    0x107499c5ec020760e43fa9b010638ea97d4d80835c754bea6c048ae3aa5f536024ca2f87c1d301984152e69fb8280ddb7a2fea41418e3be574b2101971df2ba59088c30779da54844c1db7a2fea42406e3aa575f212110edcb89a761032540decba98674523010e7cba98d65432100edc9ab8765432100344,
    0x382a45b3cc02b1418dbc3e6021ca0c6de1f3011a39728fd4c0280e831b787cc1419418dbc3e60a305769b48a12efdc3002c303283b5b0fc42231c06338df42150217c5e9fa1220b9728fd4c0a00f80c671be8506121ed7c286350082c7af3e52101d0636f0f990832dda552284bbf70c00b59000edcba98674523010ed8ba9c014523670402,
    0x243ad3cd8402b080df3a7d6054890b3e61f410a8791bc76548a00d01baff64c6a0080d73e7da420c0edabc98547632100edcba98674523010ed8bc9a107632540183,
    0xc1de7b49201a4c4895efb60206ca600f2db010ca476d7df000a18c1de7b492058464ef3c0890403e244af7db0203583bcf6924104cc1de7b49211a00ecd2470961a3b580241,
    0x1a072df49600a675c21ef980122a1b5f6c780101e51af7f038081ba072df4960486d06b3fa49028678c903eda8152311967f7a0101ba072df4961482436bed8f01201987ed59320c8090dafb63c06805a0d67f492410cf19a7d5c0240678cd3eae012063e8f95f44b02d26180552500edc31657984b2a00401,
    0x18256f5fb0029842ebb67c802b02175db3e401a4017a93edbcf5842603c091442e8be778051821745f3bc02c44039bfde60243580a6f17c8152042ebb67c822602175db3e4115010baed9f208d01855f6b790c08900e6ff7986805a6481f57044030edc31657984b2a000cd61352b8497ae0382,
    0x21ba7d5f0002c887edf49500563404ebf8ac0349a15627de402c8d3082fba40243688297d5f0223240cb9fd2b5af05600b101510fdbe92a108c48fadf03e0849086e9f57c0c02261fa94d6460220edc31657984b2a00de298ba73106c5402c2] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x8 : RangeOK 15 data15 21 data16 8 16 :=
  rows [0x186f17d5a00298cb783eae0048765bc1e26a044930de2fab4024358126f89f0152080c6ffb68234040637fdb412c0b2397ed6af4051c802c622082e8ffb44423080737fbcc21240edc31657984b2a0024cb6187a5d3e900de739a5c182b4600283,
    0x486fb5a6080471833cf52a40260c19e7a9520134c06f3d4a900b8486fa5e3081431db3a37ea41018ed9d1bf52080d0ed6ba987c5432100ecd31657984b2a00cdeba98674523010edcb89a761032540ced247069a1b38501c5,
    0xc13af37d8014d8072df49c0170304ebcdf600d2187a36d65806c145ea4fb72d3c21880f0461304ebcdf602c263079f5248900cc13af37d8480d8c9c7f01224090ed6ba987c543210031c20894657ebda002cde479658a1b30243,
    0x60379f254805c0c12b72fd8034861e8db59601b0304adcbf600f02897becf580930c3d1b6b2c0560807379bec058460cb3ea4904263067a71cd02233826872fd84230807379bec212460cf3e4a9109863079f5248900d00e6f37d8480ca2537fbce240960cf4e39a140629cd38ef65a7934001e80d087e0db1964403efa3157d862cb094015110cc129bef349088a2537fbce54410ed6ba987c5432100edc207496583b1a0542,
    0x42f7bf5ca0059217bdfae500ac28bdcf67901433c135af0e40b08e5d43ebb0120321d57faeb0960712ebfc0d8500c85ef7eb942883c252bbef622c0f0169dbca2086780b4ede510462da054a71e93b4fc01162820edc207496583b1a0e9a5073d6284b1c0e702cd496b3851a0303,
    0x1e252bbcf60059f1059edbc00ac7d131ef438480f3eda5ea3788d05401354030edcba98674523010e9a41627d83b5c0002cde748569b3a10c316ed5b297840a0104,
    0x843eb1764007242b95dbee0059a0dc1f3260055506e379890070ad225bbcdc041642b95dbee0259a0dc1f326014510ff2e6bc811658e0136fe8094d81342de480558c09a16f2402c810e48757b81681c7a8a27140b4442b95fafc05c0215caedf704ac506e311f882662837188fc4135042b95dbee09d063804dfba0501d06e0f9930282a8371bcc48148442b95dbee0a50215caedf7052890ae576fb82962837188fc4153042b95dbee0ad021cf0ea9708a810e7cd3f0047420d96fd368240f0774de9aa124383ba6f4d50928c1b2dea7d0501d8e0136fe8290cc7a8175f0150221cf0ea970aa010e78754b855418f502ebe02b018134c49e220a6c09a624f110d141b2dfa6d0881e0d96f53e8480ec7009b7f42426c21f0ea97129110e78754b894a0873c3aa5c4a9141b8c47e240a607dcba98e65432100edcba98765431200289abcd16503e740b83,
    0x107de956ca020764c389fe00106c261df3fb0098b569c798a004d0c6941d3f0028664c389fe00206b261877cc010b1d76cb87e00892c1f8335a8082c60f914ac3045268f903b528283347e8171881430c1f2295860a84634a0e9f8094141f7b5a52880558fd03aa60412886d73c1f030820440] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x16 : RangeOK 15 data15 21 data16 16 24 :=
  rows [0x86d73e1d00207a0263dfe1013118734f92500a18c269b93c8114820c53b9f409a030e69f24a0542086c9657b04540c18a7d3a8250420c53b9f41d0043e96b802100a98314f7a508250418a773e8434020c53b9f4252030e926af412a018314fa750c20882a47b7cc628020c53b9f431800440,
    0x84df28394003b60c53de98003c3061de4fc00d831c0277ee0081cc187793f0046860c3bc9f802b0306fcd1e401611853668f201054c187793f0086860c3bc9f805a030f6cd1e4036010bfaf54e02540c187793f01320e25ebd3580a053061de4fc05421830ef27e02a40c3db347901580e43ebd538200b721f5e9ac1101b01da76fe0888b03bc6cc98446181de76c2426400580,
    0x3978ae6cd0006ec18a7d3700074e5f23b4b6005983ef4c65a0103c1f7ae2530084ec18a7d370046507de98cb4024383ef4c65a016158314fa6e010a9ca7c7696c0c8109a6df7ca06c084d36fbe5072041f7b56228401d92f627f802016e5f23b4b6104984d36fbe50861325e877cc0502a0fbdab114300b09a6df7ca184183ef6ac450c4258314fa6e088c20fbd72918480b09a6d57ca241105c0,
    0x142bc5ee78001d64f03b8c90013d0f29bfe1000d58390eff24006cc1c939f66003c21f79a0e500e430271fe5c826218390eff244068c1c877f92213060e43b1c9112130274e6d98910783c4b2e4c4a80c09c77f9229808465dcbf32007d0af167b990322119772fcc840f42bc59ee64249604e3bfc9214330271dfe491219813a73ecc89152562ffbc044c0604e3bfc922c030274e7d9922218138eff249300c09c77f924a84a15e2cf732560394d6f5f89402e8578b3dcca092e43b35dea54480ed3ba987654c2100edc7628ba4539010742,
    0xd2f75bea90045a037df49e00a1901befa4f00705c1382c5e80988604f3ecb9109820379f5e48a601813e73accc06107f8956ca62040edc7628ba4539010edcba98745632100de8162c0a4539b70203,
    0xc81e77d920027e03916c240017a0734e159800d50188ef3a40078c81f967d2008b90e7426b1004cc873a1358802c5903ef278c044e80dc7f936022a72d19fb5a0118b0725e7c9808e101b8eff24050d87f095cca0287406e3fc9b014530725e7c980a6101b8eff24054c80dd39f66042e406e3bfc9025320374e7d9812ab0c3c59790104a80dc7f972082ce09c162f404ac61f80b2f202a16439d09ac41522c91d79be6102b72d19abf5081cc875930fa0456101ba73ecc285480dc77b92200d406e9cdb31012c875930fa0856101b8eff24454880dc77f9224a4e03916cf414a820374e6d98a817c48d79e8054a080dc77f922a840ed3ba987654c2100edcb59876a432100edcba9874563210062c9ab17e503d840944,
    0x721fae5d9001990beaf7d4801675d787e8a0040e83a0dfd2a0c84091cbae0265437d807e5a628db4c31900edbc59874a6321001264cd095ba3e780104,
    0x10fbaef54805610f1a397c0040e80d93c3e6052851de2f7a4052090fd7682b82d0101b2787cc190880d93c3e60d80e04b6f13c11c021e3472f81001ec31a78bcc806480d93c3e644280edbc59874a632100e764598dcab312002c2] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x24 : RangeOK 15 data15 21 data16 24 32 :=
  rows [0x8569ffb3402b042b4ffd9a0849215a7fecd04a42897d73ee02a114738be9d0190907fa96cb41007521f7dcea0809b90fd72e4880c88572bf5f8462042b95fafc2b000edcb28976140a53018cb7d920e46a530282,
    0x83e47b36c02b061ec9db96028620f91ecdb01a831f207de40401e89f47f16c20276127bc5ec1032721eaf5c9100cf0315f9ce080cb818afce704620e43d5eb922809e062bf39c1580301ca767d8b0120ff52d968a00b6127bc5ec50c00edcb28976140a530381,
    0x186f27c3080a90c3793e1840d4061bc9f0c21e000edcba97856234010edacb92478536010ed9cba10785364200c3,
    0xa5ce3e792010b2137ef85c01a8307a46d1e0221997b728fe4120c426fdf0b8091160f48da3c0542109bf7c2e03c014b9c7cf242017c4b03ee7210832137ef85c1128109bf7c2e0a04484dfbe1705420426fd91ea306021e53c8f7184090f1afbe40c28147bca8f1c8290a2e7df45843040edcb9a8765031240441,
    0x30251fe468043ac3aa3d074023821f07d95602a4406e8d3fc02152046735f9811a101ba34ff00945c0837fb180740406e8d3fc06411830c7a5603c01cb947ef24201643f87d0ae2c010b1aec24735869d002c1,
    0xe04d6f8cb00877035a7e4680470c3dab0610054881c71f6d8032492fe785b40205a046735f9810a9038e3edb00e8081c71f6d80f0092fe785b40805c035a79f504071c56cb73e8488325fcf0b683003806b4f3ea280a402537f1d94210c3dab0610c4810094dfc7670800edc9ab8701432560401,
    0xa0b6de1f8008e187b670a400a924bedf95202017416dbc3f0101ce0813b6fa112810fabf5e1891064bedf95206007c10276df430900de3ba978562c4010edc9ab8701432560202,
    0x30184fd3b402386191de2c802a4c03d16ef401a81872640fb01d0085cffad704882a4e7f93c230030cae9db4701832560165408b3ae972cd0182] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x32 : RangeOK 15 data15 21 data16 32 40 :=
  rows [0x527fab1d90025a047b71de808314b45fa6e8100fc1e630548082852d17e9ba041550967782b820e149f87eeb41087c07b503e808c2e03da81f4056068759457a04129023cf5bac218461cc315e8123030e618af4095020479eb7584b02879cb014c491143ce5e0b82805e03d281a4210640279ef35940c0c3f861a90a4414259de0ae60300edcba94765832100501,
    0x1c78095f020047527fab1d90025f079a56c0809338f012be04080f43de6e18a0845e0f34ad810454701ed40fa0291149feac764209461cc315e8123030e618af40950701fa56c08883307e8ddb94480b43de6e18a2805527dab1f92401c0279ef35940c287bdcd700c060c91e7619264010edcba98567432100edcba94765832100442,
    0x392f4d7d88006e84b01f8d4003b0c1a9fc78003672e59afb1001d5083979f6000f1c9787ea6c0435420a5fc78021c72e5abf190115787635240808b1c9787ea6c049508de17c7210c2725e1fa9b092178760c153080e28414b39cc410be1d83054c222872e51bfa91814187e352408c283c38c60a90618187e030b4c4015864f3b0d9200bb92f4d7d89010dc97a6bec480a708de17c7240c2725e9afb120a1b92f0dfd4905479240a2c58842ce4bd57e324242f30dc8a64214332479d86c9101fcf1361580890d420f9c7e44a1430fc6a481254250829677992b028414b3bcca18061f8d490252800edcba96785432100edc9ab8765432100edcb198765432a008c3,
    0x293f4d7d88006e84b01f8d4003b42580fc6a001f846f3b0d90023ba978df5480155d4beac7a400aea4fd35f62005b846f3bd0900335083979f6001b149f86fea402b2a4fc3f536020aa12c07e350107293f0fd4d8086a8414bcfb00439420e5e7d8022c527e1fa9b0121293f0fd4d8090e11bece740048ca4fc3f536024a527e1fa9b01294a58376c10095549f87ea6c068543e058bc60351a12c07e350207d09603f1a810ba841738fc814a9420f9c7e40a64527e9afb10825a93f0dfd48452549fa6bec42816c91e77a1214a2527e9afb1100d5082e71f90856149f87ea6c4425693eddb0422a230fc6a4811550187e352408c281923cef424614461f8d490232a00edcba96785432100edc9ab8765432100edcba98567432100edcb198765432a00740ba98e62d351c09c5,
    0x527f9d1ba000da8bfce175000758238fd324003cc7181e9da0207a1ce37f05010ab0471fa6482028c33863e981428619c31f4c0a60608e3f4c90c051867c53708c1818238fd32468110072df9c850600edcba98567432100edcb3978562a4010c9eb1d8765402a30303,
    0x640b8f39e0207290fbf5d482029902e3bce4101ca4fc3f5361203721b5fa9e093028bfce17508071902e3ce784818c11e7c9922814806f3ec49143040379f6248c181486dfea786810a4f73e3da420309dcbae8765432100edcba98567432100edcb3978562a4010303,
    0x143ca0e7840223712c5f9ae0130c02637c9f0202a0131be4f8101c619e31d4c0a1430cf8a6e105301862778c302e01c6a57f0b820c2619f14dc2306030e6cf18418c040371fe248d02149fc76a6ca300619e31d4c58800c9eb0d78245163a0edcb3978562a4010342,
    0x60319d5a800363018cfade0530401cb76e20480cc0633eb7824c10072ddb8812813018cfade09501847b766a04e00c0633eb7860c1c5ef349623180a107ce3d2200a980c6756a1005cc0633ab508037420e5a7d8401d308ace6d12085b8d796f2e1046700de29b448302e4bd57e324203c0d3187a621409847a6f3610a19c97a6bec48816619a31f4c4a14308f4de6c25421847a6f3612e00c33463a98a30060319f5da52800ecdba98765432100edc9ab8765432100edcba98765402130edcb3978562a4010644] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x40 : RangeOK 15 data15 21 data16 40 48 :=
  rows [0x1061edc99a0017306a1f4ce010b184737a6680948c139bc63404c4c10273d880283301f4c86a01c13187a70c60101cc139b4628082c603cde9940a60304e6f18d0831180f37a650441213582c8e4220a603cde9941124301e6c48a08c1293b0f54d90114c0633e99090c060991fac249400edcba98765402130618547c9eba32d00442,
    0x1653c9efaa0093301f6e4ca004b18470ee320041cc07dba328030cc076319c80883306f18ec4053018672543084054c239bf13420c5c34ca65e01181304f6ec8d090a18378c67204980c1bc63390254061de3ad481340306d8fc4e09c0180a377e505050c1a873fa02b01439c1ee6a2181b29e5d7f4124098378c76209210c1a873fa04b0109ac17e724062306f18ec4241250ff02e1912140c1bc63b1090c060de31d8864040edcba98765402130641,
    0x304c6fe8d05c01867c53688418285741fb0820c2619f14da210e0306d4cef808d0293f0fd4d8480cc33e29b4424c060da99df012a0306d4cef809c029738dfd48c60284b01fb54802a20655d9a84017304c18ed6200dd0962ff3e9016549faafc6484066098dfd1a4226527e9afb122059836a7f4612850c131bfa34944860991dfac50600ecdba98742635100edc9ab8765432100edcb3978562a4010edcba98765402130504,
    0x300d463698024ae258bfd5a0159527e1fa9b0101d0962ef380081cc31062b580426e2ba5fd580215a107cd3520112d0962ff3e80a054b9eafc640506e258bfd5a0351c0378a6d101c0d083e69a90109cc35b207d016286189be30c0b24712c5fead05a818626f8c302e00c3137c618170861ac31588104b30cf8a6d1083038d12fe7684184c35862b1020c461ac315881063715d2cefa08a4b8d12fe7684580c35b3c6102340e258bbd34120330cf8a6d1093038d12fe76849868574b3bdc2502619e31b4c12a030cfa81d6095138ae9677d04d01c574b3be82682e344bf9da136030d6cf18409c0186b678c204e828574b39c0284661ad9e30814a2527e1bfa91884a93f8df548c600c33c636986501439e0fa6a3300527fba9e119c02973cd7d88d208c31062b588026e2ba5fd58401530c418ad6200b08521f6691005dc4b17fab480a260319b4c84052527eabf192101b8962ff569094684b17f9f48502a4fd35f624403a107ce3d22203dc932fbf21120cc33c636989428619f14da24a500edcb198765432a00edc9ab8765432100edcba98765402130ecdba98742635100e84,
    0x836d0fc4e00199866c5378800da841f3cd7400b8e4ba3f356021a0ecd93b78245a6010c5e0736a8d4912b0d4e18a237c5b0690103,
    0x2841f38d740067a064951c20035301fdc4ea001b68192547080194c0633a9b400cda064951c20207d0324a8e1010ac01db76268208e00edbb13410c260319d5fa0a143018ceafd05301847a676b02e02841f38d7420c3a06f149c21181721b5ea9d0901986f0c7d204983438c61e902502611edd89a12a0308f6ec4d09c0401ca676b0880e00e533b584503a064951c260153018ceafd340a180c6757e9a21210e7972dbf689c041969800decba98765432100edcba98765402130edcb3978562a4010643,
    0x601ab54708208f00d5aa38410c2611c9fad80a14304c8fd6e053050bf02ee104604c239337d82540619ed51c21380527e1fba90c01d09603ef288054c33463a9840c2a4fc3f7522803308e4fd6c140a182637ec70a180c1323f5b85108e4bb753e25049c0356a8e12830c236d9cf81488920e7972dbf689c041952600edcb3978562a4010edcba98765402130cdeb3924567a8010483,
    0xe30f4cd8a0023d0e6b9af800154c07931b6800ac6099d1bec0066301ecf6ad021a42370591c81414c07b3dab40a4861df1b8941062301ecf6ad08b0180f67b568468306994dfc0402a603c98db4201672d51bfa9289078d302e99146024afd75d90a9006099dfb0c64800edcba98765402130401] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x48 : RangeOK 15 data15 21 data16 48 56 :=
  rows [0x1439c6fe0a0015c30fa81e6000bbaf8974d60006e87081f8d4003b43840fc6a001f3018c6ae4002dd0e729fb8005670c3ea07980407861f503cc0207a1ce37f05010ae187d40f30085f038c61698044381c630b4c0223c0e3185a60112e01ab547080984c339abe04054d43840fc6a040fc30fa81e60501e0718c2d3028876e7ca1518240781c630b4c122130cf8a6e1093018678c75304a80c33ea07982544619c31f4c2a1430ce18fa61530392fcd6d894181c97eea744a4c0619e31d4c52a00edcba96785432100edcb198765432a00cdeba98765432100ebcda98765432100edc9ab8765432100edcba98567432100edcba98765402130edcb3978562a4010748,
    0x180c675320016e8739cd7c002b3861f503cc0203a1c2073e50103d0e1039f280854c31062b98042f420f9c6a40225a17fce0520140e187d40f300a0cc33a29bc4054d806f14dc20381c30fa81e60501d0bfe702902a04c39862b102096619f14dc21060a1e5073c2083098730c5620418e87973c1c82293b64cbef28120330cf8a6e1093050f2839e1049868795fc3082502619e31d4c12a030cfa81e609511873678c204e00c33c63a9854286189de30c2b80527f9adb12884a93fcd6d894600c33c63a98a500a4ff753a253800ebcda98765432100edc9ab8765432100edcb3978562a4010edcba98765402130cdeb3978245a60107c5,
    0x6187b70c50005cc33db8628042ca4fb3e37c025230c41fa6801313a97cf0de8101cc311abe04082c603099ed4070030186cf4a038861878f5340205700d5ba06810c2e4bf3c3741062527d9f1be092150fe2993804d00c06133da82e0060319f4c81860a1fc532700ca0180c37d260b10192064efc0880b861f15cc24805725f9abd12410a93c8ed7d9240687f14c9c0b2006188315ec69000edcba98567432100edcba98765402130ebcda987654321005c3,
    0x1837c726e000598c3e39370002eebe25d358001ba1c207e35000fe0718c2d3000c7038c61698006781c630b4c0035306f8e4dc001b180c635720016f00d5aa38400e260318d5c8007260834e9dc0110b041a74ee0088cc1be39370046c60de9db1802423068cd1e40121980c6357200949820d3a77004c260de9db180262306f4ed8c01533187a76c60101e87081f8d4081e6098d5b020416304c6ad81020b9826356c08106cc1bd3b630094c60de9db180a60306f8e4dc05381837a76c602a90c1bd3a37016c0610dbde981070306f8dce4093018760c7d304d0180e637b10268261d831f4c136030164eadc120b12f267dd3cb698c004aa293a8de1707251600cdeba98765432100e4cba98765d32100edc9ab8765432100edcba98765402130edcba96785432100edcba98567432100edcb198765432a008a67d5ebc9132400988,
    0x830f6e4cd000bb92fcf0dd000cf00d479aa0026260d09e3b80216308d6fc4e0129182637e8c009898c3d30760080e6098d5b02041630184cf6a0380180c367a501c40c06133da80e4060319f4c80a6030184fa6c06281846b7e2704189c97c7aa6c22c0611adf89c124230641dcf8099050fe2993804d018e043f530402a60309f4d824140edcba98765402130edcba9856743210014c9ab6785d32e00503,
    0xeba535f620017a15c0f23d002ad086af91e0036284b57c1f80253421ab84e601a151a92d073010d5086ae11b8460700fd2a1844250618a3e95040160edc9ab8765432100250ba9876d43e1c0edcba98745632100edcb198765432a00244,
    0x75d29afb1000be01f0fa53000da84fb717c000ab807e94d0200c830cf6a4810848392f0da548424b46a578df02425807e950c221280decba96782405130edcb198765432a00254ab1370dc8e960203,
    0x1d4be77ae8002d43a058bc60017a12cde530000ec3059fe24800d9d4be77ae800ad425fda0ae0215a1de2f75c01a8d0966f2980103cc311abe04082d421a589c6041730cf6a481050a1867b5240828d28778bdd7014a8619e950c20aa4a1de2f75c05a81867b524084052877b1cc94202ca4fa3fd56101b30cf6a481081a5097ef62b8415149f47faac2816435d8e9aa1416752fab1e9100b50f1962e80807a878cb1740481d807e950c22808c03f4a86114061867b52408a05300fda92045031807ed4902281c30cf6a481141a1867a54308a290c33da9204602843bd8e94a3016a1dfe7c25180c293f0fed48c06949f87f6a46814619ed4902601430cf6a481380843059fe249c048c33da9204e028c8167f91274020edcb198765432a00edcba98567432100edcba98762435100dec9ab8765402130edcba96785432100edcba98745632100a86] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x56 : RangeOK 15 data15 21 data16 56 64 :=
  rows [0x300fdb5228003ca4fa3f35c021330cf6d48a010b293e8fcd70180cc33c63698142943be58ea628010edcba96785432100edcba98745632100edcba98762435100edcba98567432100edcb198765432a0090abce78562143d0186,
    0x50ef9b862800570c3db5228002f43a40f86a001da1d02c753001ae187b6a450085cc33d361a8054ca4fe37b5211590ce73b0d8a6154920edcba98745632100de8ab1c735062940edcba96785432100edcba98765402130edcba98762435100edcba98567432100ecdb3978562a401087d654ce3b0a92101c9,
    0x181c9505ec022cc0e46f28a012610f3d782e810670392a0bd8105581c9505ec084ae0f3182a6094870a817ed185213848d7f680292061c8de3142842725cad1f93021187f352409c0128540bdf8ce0894246befc071400edcba96785432100dec3708a614b2590342,
    0x619c9f0d402a4604f8e3dc040d20341ff66820a8c3393e1a81460619c9f0d40aa030eca8146060c186727c350aa00d2a5fd8b874232d42354090e90bad87614325c0ed39ab87654c1200edcba96785432100edcba98745632100eb09ad87624c1530205,
    0x712dafc5e00189867b524084242841f3cc94848861f8d490242840e378a6bc904d2150101,
    0x3acd6f5f90005dc973aa7c4003744e19de2a0033759adebf2002a98620fd3400199cb857e6b000e38046dfc34007230c41fa6801236011b7f0d0094b00faa07d804a942ff9a64a08c8a21e07fc50864510f03fe28462288781ff143110e5c2b93f41c08725cea9f1100d392e754f88902b01a8a3f8c4a1181e63054c288830c418af62122421cdb7e810914c31062bd885486188315ec42c4a1f7cd32521a0c21cb785e91097008c7be9888506188315ec44a4c0231efa6241418620c57b12a80c31062bd895806188315ec4b4030c418af625c018620c57b13280c31062bd89a01e7a09570250c4f1a40d23528c078d20691a94e010fe0345aca909e3481a46a59800e378a6bc904d21509c1,
    0x50ae1be81000e701a87a0c800cd80d43d064006a648e0f39b0103b92e0fcd700c0d83123c8f8060d8046d5d02034430f816ac401c2392e77cd08106685ff34c941191443c0ff8a10c8a2e107fc508c1510f03fe284701c972bbc64260543f846ae01340a21e07fc509c0510f03fe28622288781ff143300e5c2b93f41c0860c4e82f31085306274179886098313a0bcc4604c189d05e6240ac01628af3120c600b14579890c30058ebe084888c189d05e6288860c4e82f3160460f8143d1900c5f10168ff639a6c84094035a1f7cd3252028f8ee3c2d1901558310fbe08846943e40e78a4244f1dc785a32122d0fbe69929094687c81cf1484a861f02d58842a4f1a8dc5302162392e77cd0910460fc05b710884ac189de4704428c01628af322183ea1351fe45acf0800a886307e81a2d644a460c4ef2382444600b14579928c287c81cf1494a061f02d5884aa0a1f72d0c5256030627791c130230058a2bcc99410872de17a5045f3d04ab81286279e8255c094910c3f1a9204a5090872de17a540583f40d16b2a4250fe11ab816100c3f1a9204b101443c0ff8a58c00f40,
    0x1d66b7afc8002ee4b9df234001b2170aef5c0018d083e7192800cc841d792b0006e42e15deb8003921ae5cf7000acb8ae57e9700951c572bf4b804ab804631d4c0344c02318ea601a290d72e7b800d470058beb8c0708e4b9d53e2041ba1075e42c0219e01f354788229886b81ff141191802c515c609062170af5ce04ac187e3524082a9303d8a078c1581425eb8fc00ac42170af5ce05a810d703fe28432086b973dc02292435c0ff8a1180c01628ae308c110d703fe28462086b81ff142701804631d4c138472e51fca90a05d0b8162f18522885c2bd7383290435c0ff8a1980725cea9f11205392e754f88902dc973aa7c4483542e058bc6248a0a9cbed8735461200e378a6bc904d2150edcb198765432a00a678e3bcd0491250984] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x64 : RangeOK 15 data15 21 data16 64 72 :=
  rows [0x18e383f12c002f420f9c64a0035301f6e4ca001b50e70791b80454c1a932384082a219d4c5e60ac0e3f04ab61088298378c67204b00429b3c8f82609420f9c64a4031306a1f4ec20195083e7192900cdcaa57c7708074e4b935be2404bc0321f6a82061392e4d6f89102cc1a9323848833420f9c64a442364b08e9f32215183526470910c4c1a932384887180643ed5048c20e0914c2673a58bd0e78ab2cd05139460e6241890d3b5ca70583,
    0x862b51f1001c4c3122bd8400e580304d5c60115752f1dae9020a90e2d783f0106485c33be94086380307f4dc0650306f18ac40360293fd70ec8212b007da8f88111580307f4dc08c810cf6a3e208c40867b51f1062218204fd3384830c1027e99c248810cf6a3e21444421cb785e9009cc311bc62880c460d4991e240a6306a4c8f1215218352647890c1300609ab8c860a435cb9ee04341306a4c8f124511862378c512308433c9ba8c95406188de3144ac030c46f18a25a008679375192e00c1a9323c4a10d820ed47c450c210cf26ea328c010d703fe294b00433c9ba8ca700219e4dd4659800e378a6bc904d12508c1,
    0x603ed91d40322306a18ec4020ab01fe70c2010a8c1a863b100862219c4d5e60438603fce1840605086713579830a043389abcc1910219c4d5e60d081032cf6ae09a0081967b570944040cb3dab85a0020659ed5c350083f04cb6a2003ba978ef54900560fc132da8804f814c3e470402a2170aefc52018ec25192f3e7b5c80812806ae4b83fd5a404b527f1dea9202ce0530f91c10229f5673ec528f89a001d421530186feca211a60530f91c120ab0062bc8d89070e4b83fd5a484ac018a62f3242c301f8c7621222302987c8e091146030dfd944a300e8abc4d3569701207c1,
    0x18620f5340005f06983c8dc006b459a3e0fc0063e0f3a82c4003510d3af86e001c4c3107a9a000e46188de31c00e2c1a60f23701129837678c200e1211b82fce408546188dc314043130c46e18a021c1837678c2014820f982eb100a4260dd9e3080524c01e3f6a20464707e1d2410430a887b3dc34238060dd9e308128430cf1e6a8096050fe11ab804d00c33c79aa0318061883d4d0201a306e4f18c10191837478a608408c1ba3c530420d803c74d04210a061905c82ea347db06c1,
    0x527eaf1d9000d9837e70c20019885feb43140122a552fe3bc0093217fad0c500689867540fb00b1349f97c6a40855297cb0fac0491306fcea840270293f578ec8206bc3b1a9208105581e63054c0838306fce18404311867540fb02b0210e5bc2f8208b061699dec10c4830b4cef60922187e3524084a120c2d33bd82980a4fd5e3b2180a52a97f1de0c412954bf8ef06300c3f1a9204350181e63054c4038715c2fdab202290d7ae3e810321c570bf6ac8488e2b85fb56440521afcd075220490d7be2e8110a086bdf174088c0435eb8fa044880e5cba9876d432100edcba96785432100802,
    0xe1a4537d0000bb8d697e2f000d5c6b4bf17800aae35a5f8bc006530ce1f6a800333954af8ee001a8869d7c37000e260319d4c8007230ce8a6f1012a18674537880991c9707f6a41094619c3ed50086230f8ce16405c038d697e2f04116d3e27958c2305420e5df86118871ad2fc5e0922187e0c75304a11c4babf1742681425c0f9ea1380846ebf9300c054185a67f30620a841cbbf0c311061f831d4c1a80e1a4537d0200d90d3af86e100c54740b9e908067c348a6fa0403a725c1fda9208590d7e683a9046700c87e298824580643f14c4182725c1fda92205d083e71929108dcb707d6a4885542e05cb86448a725c1fda9240528d5bf169920ab03cc60a98907181e63054c488871ab3dce5244510d7ae6b81246300c9aa3c492618064d51e24980c0326a8f124d0601935478980cb00c9aa3c4d06061fc3194868a00e5cba9876d432100edcb198765432a00c02,
    0x752daf1c9000dc304e27f180871038c63c980458c91e7c1720407752daf1c90205f026140fb010a9c97872be408930c17df8860614725e1caf90328617bd702c8206b8130a07d81055c098503ec08a2648f3e0b90a02f8d9239f285105922cf83644428e4bc395f22409e04c281f612147026140fb091238130a07d85051e3648e7ca340140e3182f61a20324785f1c9021bd5ceb706c8428ea5b5e392481286094f3ec2441207f0c19312a01c97873ea49880c9167c1f250050edcba96785432100701,
    0x1c97a6bf040036e4bd35f82040be04c281f60215392f0e7d481125c97872ea4102ce4bd35f82081ae04c281f6041539728e2548224b8130a07d81144e4bc3f5380a12f0e36ac81050a707a0c51302a41c97873ea42812e4bc39f522409e04c281f612147026140fb091238130a07d85050e4bc39f52340140e3182f61a207ab9d6e0d90851c97873ea49881f69ceda474a1390204a92279858c52314a13c4c92ac14a58043fce8b4053400edcba96785432100641] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x72 : RangeOK 15 data15 21 data16 72 80 :=
  rows [0x301e47a75000d8c063b6bd004688760dbf0204071032afe4d02387895a386a8192103cc60b580d10c0791e9d408321032adef40530081956f7a02a8040cab7bd024c020655bde813401032adef409c021c087b6d8501580f23d3a8410c6031db5e8221430164edfa1142301e47a750a20840cab7bd05501c3566e1ea3005603f8ec4a184470d59b87a8c40440cab7bd06600c1147e9d8480a1032adef42430081956f7a1260040cab7bd0a30020655bde8708006c0,
    0x167d09e2da0017751faed2b000dc1b68727d800d945feb8b6c00aaa26f5da56006cf03ca81d6011a28bfd716d80952cd3639bc4080e63a81df560530643f8e90b03043a8c977d58186145ceb8b6c0c50a2ff5c5b6104531d40eafb092258f79bea2850165b4d7c0a29d3872c21680a0edcba98567432100e12ba9476583cd00402,
    0x752fae1c9000ba93f578e48006fc228f9b70006cc91e7c1720407604c8f3e203043026179f40183182093cfb00c30c1049e7d8081a60824f3ec04193041279f6028c103d8a078c14c041fc982d40aa0604c8f3e2140568d59b87a94115a74d7c0a29d3872c2154050edcba98567432100e12ba9476583cd003c2,
    0x149feb4724003700da9e7d8021c804c6f3ed01164036a79f60206a0131bcfb41450a4e63fb524403013bde954782c60a00dc3a982654b71e0ecdb198745632a00183,
    0x527fad1c9000db92f0fd6c8102e01b53cfb0103442e15cbfa0928806d4f3ec0518187b260c502a81038c637d816410098dfc7a0c4840813e6fd06602071b6fc0880a98c2e3f128406442e15cbfa2230715e2fadb1802a0409fb6f0c0a1c4ad7f6b8620281c631bec33000debc3978562a4010401,
    0x103cc6379804186094c51c2021c40f318de60116700b1d7a100950c1853e3a8146021fc49b460aa0512b7fdae08a0982537c708491043f89368c24c021fc49b461340517e2fdab0a02a0798c6f3050a144adff6b8288242e15ebda1460517e2fdab1802a01f8c6f30c0a144adff6b862026094df1c233000edcba98567432100ecdb198745632a00482,
    0x840f3e6dc0023a93f578e48012d923cf02e4080e811edc79a0608408f6e3cd030620451f36e018638336a0bd0109461ac315e80a3030d618af4055068d59b87a8411740faa07d0248981cc515e8280a804f3ed6c141842049f6b611823c1a8f2048c060a4f95e3d264010edcba98567432100edcba94765832100402,
    0x384beb015c00ab84328fcca0057527c1fae9002db92fd60f48018e814c74bac00ca4395de8ae0159304f18ae6030a7097a386282114c3d062b981549c25e8e18a0c05a1eb532700605d0f5a99380308e87ad4c9c0194461e8ddb020ca4527ecf91a0829293f67c8d0414f08651f99420ac43cf9e8b41061306f4d18b083110f3e7a2d04544c3d062b98242861f57d1a2125430f418ae60952187d0ea7584b80879f3d16826a143d6a64e0180330f418ae60d50187a0c5730aa8087b17e9d0581243d8bf4e82ca00ebcda98765432100edcba96785432100edcba98765402130edcba9856743210073c0a48e619d25b0785] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x80 : RangeOK 15 data15 21 data16 80 88 :=
  rows [0xe2bd5fa580115715eafd2c0482980b6f57a02a80c13463bd81580602dbd5e80b20304d18ef605a0180b6f54204448c07d363a8224460df1db682044712f5edac10229837c76da08310c05b7aa1042444395de8ea28c0603c8ebd418019837c76da0c3034c3ea06d8802ee4bd35f82401b304d18ea6220b6148a3ff29120cc1bd37a2c890c60de9bd1650860edcba98765402130167845bcd9a32e00542,
    0x186c0dd23004a90360fc5b80854609e315ac061440613f8de0494186c258fb02b00c37daad041640807c31fac0b4040613f8de061430469fda7040690360fc5b8205460971e2da1122304bdf1680a2020309f46e051050360fc5b828918522bdee8601304165a893cbe70d203c1,
    0x107cc1e2960017b30f8d6ea002ac187a70b58101cc1baff610164061c31f6940b40306eb8df4080b180dc7a7504c80c06e393e8288860dd51b681c40e1f04ac831022980dc726d08488c06e3d3a84489c3f88e70a2405308a1e4fb1520392f8ee549248287f94c9c0960143fca64e059000edcba98567432100edcba98765402130442,
    0x3187c6a758005d8c3d3b62c080e609cd5b020416752f1dca90482980b77d4202c10c139bf6041680602d1f49c0f00306b8f4ed080b1835c7a7684448c06e3d3a82428609cdfb022a400edcba98765402130b19eac6785432d002c2,
    0x384beb015c00aa4395de8ae0921a1eb5327004911847b75a082c80872bbd15c168061143e9d61214308f1be4609901837dc56a05100c1bee2b50288943d6a64e01902308a1b4e60e207097d602b8805507a03c8f0408a609eddb022214308a1f4eb112218450fa758894107a03c8f0480a4395de8ae2a40752fac1d9200bc21e0f8731101d49f07eba4881784e83ebd24423308a1f4eb280b293d0fe769444922bc82f678f185d421512201dcba98765432e00edcba98567432100edcba98765402130643,
    0xc81f19c760007517c9f2be0006b207c71de0003d813e3acf0186080d91e77c240c604f8ce3b121855cbb422989077ee04eb0070c9e1b67458300cdeba98765432100edbca98765432100edcba98745632100edcba96785432100edcba89674523010eacbd98765432100206,
    0x28becf95f00075813e38ef40838c09f1bc760430604f8de3b021a3027c759e830c101be3acf4198080db1e77c140c406f8de3b0a60432607d9d1a00f48702cd295e3f9a42368c00decba98765432100ebcda98765432100edcba89674523010edcba96785432100edabc89670123450285,
    0x1009edd7a60c30408f6ebd3078020479eb758530249707f9e85007458bde72e2b002d1c0b34a578fe6908d5031467cb79ecaa10811e7bcd657000cdeba98547632100ebcda98765432100adebc89016723450203] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x88 : RangeOK 15 data15 21 data16 88 96 :=
  rows [0x304727d9e01070c1b63f138186060991fadc0f000ecdab89456710320edcba89674523010debca769823451000c3,
    0xa53c3faf40843304c8fd6e046010ae4febf02304c2393f5b0186060991fadc0cc0403b6fe8d0b80294f0febd0a00d01b4ffa2ca818a256ffd3a54480cdeba45678923010cbeda45328976010adebc10769832540243,
    0x634c0fe8a0403b92f4fe8e0204dc727bcc94108a42bcff73808c830c48f16e04911874267b084488c3a33c5902941c1f8648c21520634c0fe8a104298623c0f308244c313a07d84a406189de2d0284430c4e81f614901874678b20c1114875ff26ca890a43aff93654880cdeba54769832100401,
    0x6189def0c06a0834c0fe6a0403c0261fdb7021a1487e72f5c1207007e9d6d80a28e0cf187230a30187367bc2052820131becf8401c6189d0fec246030c4ef78613101862743fb0a180c313bde18520461cd9ef0831020edcba98765431200cdeba58749632100342,
    0x402637d9f00a320d303f9a8100f007e9d6d80828803f4eb6c04162897ce5eb82115487e72f5c120642bf397ae0928803f4eb6c05142897bee4d84114c313a1fd850886189def0c2902806e4cbf31805707e1ba408c110c39b3de10620461cd9ef0834200cbed0287416395a03c1,
    0x249747edf8003724ba3f6fc041a927b1fd5e0219586a0c793010d2c35060bd8089924ba3f6fc0813927bdef150419687d8c193030c342cc60bd8286161a8305ec444443f60c18a3422490f2efbd9a5010fe0305a8d40887ec183146a400edcba96785432100ebcda98567342100edabc98765432100383,
    0x492e8fdbf0006e49747edf8083524f6bfc3a0432925d1fb7e0245492e8fdbf0204e4b55eff841065a1f6c47020c30925d7bae10622687db11c0838808756fc25c1c81a1f6c47021430925d7bfe11005caf93dd708803486dd77e40411324bb7de2e208a834e6f0ac152031a7478560b8018d3a33c28804b61a8305ec4444836f0cd4a302271b3d6c6118132c3f461098c110c91e18774608cf5941c7ba30a210dbef84a9852086df7c254c480c71e19a9462840edcba96785432100edabc987654321006c2,
    0x1947edc90e001b92d1c046835a7fbe08c016d0db23c2b8014e436fbe12a0159436f8ce0a0153431f8726e010698d3e3a830086486df1d4180442846f0e3bc0225761aa7b53815090dbe3a8300c85e167b04c806a2634f8e0ac0409a1b6478570209f43ed88e04106043aaf7f200831634f8ce0a041931a7c7056020ce8f393e19c10a643ab7e12e0951436f8ce0a0513687db11c0830c10dbe3a830188443ab7e12e0d50d0fb62381071010eadf84b8390218ed3e834286506de9b5c01442436c8f0ae1403a1b7c70560a10e8f393e19c528286df19c142a06436f8ce0a152021b7c75060b80343ed88e04a860436fbe12a56400cdeba98765432100edabc98765432100edcba96785432100ebcda98567342100edcba98765431200905] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x96 : RangeOK 15 data15 21 data16 96 104 :=
  rows [0x1903e38ef4001e80db1e77c008e406d8f3be02463207c759e8201d813e378ec286080db1e77c1488640f8ed3b1042b027c769d890c190fa3e830500b2a345f6f860810edcba96785432100edcba98745632100deabc98765431200edcba58769432100284,
    0x190fe382b00016c87f1c158000f95f17da2b000db2409ed058016d0db23c2b8010ec87f1c1580089643f8e0ac0045b21fc70560023dd67e8bb0402b286df19c1402a6634f8ea0c02094a8fbed15810698d3e3a83008652a3efb4560452436f8ea0c0351685fb1240830c087ed75e401aa1a17e850c20e200cdeba98765432100ebcda98765432100edcba58769432100edabc98765432100edcba98765431200edcba98745632100edcba9678543210089654de0cba32170488,
    0xc91e1a77400aa43e60f18a0403a1f3078c502415c870e4394401c61e830fcc2610e0f318274143038f9049f28a411c873bc25456014789def0c4105217b09ef5230820409fb759522085ec27bd4aa1021fc496e657000edabc89356274010341,
    0x14a787def40036a53c3ef7a008b529e1f7bd020d492fbe8e5810c94a787def40914a53c3ef7a0c12b0ef184260a4458778c213090c08641f97ecd06081027cdf668600bdcea98765432100edcba96785432100edcba58769432100edabc89356274010284,
    0x1c7894fe40009a87cc1e3140087834c6f0ae0062a94f8ebde003250f983c628100f06dc9f4180813836e0cf4a041941a6378570211787dc250d41b0106995dec0104540813f6eb082621f3078c5042150204fdbac2118807631dec10c4834c6e0da100741a63706d08068c3d061f98486061e830fcc2830e1f709435142238f1049fa8a48100ec63bd8608924befa3964032925f1db7c221820409fb7595223c6dc25094aa10807631dec55200edcba58769432100681,
    0x21095de7b00d0b94f0feae020cb43ed08e0410c042ba13d6e0861430a8fd6e043268fd923c80258101b4efbe01640a53c3f6f80c12d0fb42381063020369df7c0388101b4efbe01e008076dfd1a1700521c9fb7e158031a64707d1001e11b4fe82c801a807631dac401b215d7fe9b202c90ae84f5b9018442f89b55080c642ba13d6e4065925d7fc1b2209493dafe0e910c88575ffa6c88b1a1e8305664470403b6fe8d2251201dc77eb121808575ffa6ca8908076dfd1a54600ebcda98537462100edabc89356274010ebadc89673254010703,
    0x257c9eeb04009b24baff836005b634c8f0ae0053b1c727856002c886df7c25402b28167be30c02a6925d7fc1b0209492ebfe0d8106a49ed7f07408648166de31a0462927b5fc1d023931c7278560184902cf7c6180d44c6991e15c0827638e4f0ac041941a637857021164975ef3c410a7a1f684702086021d57bf900430a06b1dfc08218a0d31bc2b810c6871e1cdb40864834c6f0ae0432c1a78736d021c20d3c39b6810e54789d0fec094521d5bf09704a8a06b5f8c18289a4975ef3c41825a1f6847020c60843b6dea0063810eadf84b835408756fc25c1c2081ad7e3060e2040d6bf183078031a647785040160d303b5a8201ac6991de141025b1f2094d5082631e2071450413486dd7c27420c28167b03ec1064834c0ed6a0832a059ef8c3044118d32a3f80220a81ad703e6110c803b26cd4088690dbef84a8452502cf7c61825488167be30c1304634c8ef0a0c02e87da11c0861810e3c39b6830c881ad7e306190421d5bf0970ca021c78736d06511035afc60c344881ad7e3061b00634c8f0ae1403b1c7278560a04d8d323c2b8520b47d8de90e2911438f0ed6a150331c7278560a8490e3c3b5a85600870c1dbf42e00921c5df7b1c80492ebfe0d9104a49ed7f0748865a1e8305664470b0f4182d623083ae0977cd1184902cf607d8a8c08167be30c57000adcbe98765432100ebcda98537462101282,
    0x912f5de7b002690aebdf048029e0fd1b7280016442baffd360159215d7be0900d0a94f0fdbe010494a787edf00834e53c3fab80432d0f4182b302383a8e57249012c88575ffa6c0ab161e8305ac0610752acef910309587a0c16b018c24574af9d00c6442baffd360710215d7be900413c897aedf3821154a787edf010a7a1f6847020860215d7be900430a06b1dfc0821888575efa4010c707ec19a940864215d7be90043290cbafdf6821c1ca787f57010e481ad7e3060924215d7bef904a8a06b5f8c18289a4574af9d0146481ad7e3060b20215d7bef90708206b5f8c1838824574af9d01c6081ad7e3060f0040d6bf18307904897aef3d8401644bd779ec201a42baf7d201025215d7be900832c897aef3d84415035ae07cc221842baffd36114940b3df186098210aebff4d8552102cf7c6182e008167be30c172052c1be6970c32206b5f8c186891035afc60c360081ad7e3061b0440d6bf1830d9031fd270460a819d4aa7c7385424a4393f6fc2b0063f8a4ec01582290e4fdbf0b8020fd1b72808424ea559df224612093261e07b54dca80ebcda98537462100f02] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x104 : RangeOK 15 data15 21 data16 104 112 :=
  rows [0x28f11e17980154c1e91db6600b260f48edb3025870b8124f9814c10fa03c5a8100f24bc3f6f80813638e0cf4a04192185778b40231248717edf811a1c2e0493e60930638e0cf4a050970b8124f9829410c2bbc5a015812438bf6fc2091912a5ebd7120521f4078b50a01785c0927cc5241c2e0493e62a4043e80f16a1802a01d8c77b0c1118d32383e8800f4698dfd0e404543ef1a0762802a01d8c77b141114a7df706ca89080c27f1d65488403b18ef62b20201d8c77b15a02497876df0c00ae3fc48b2660410780,
    0x324707d9d0003d02cdbbe04011dc2f6927ea010d43e80f16a0403a059c77b08412900ec7f9a020c480c27f1d6108c40613f8eb088620309fc758522100ec61f984122807631fcc2860403b18fe61882201d8c7f31118100ec63f9890c0807631fcc64400edcba587694321003c1,
    0x200ed3f9b408a48166de31c0462803b4fe6d0238401da6ff303181039ae07cc21190076dd9a8110340b3e81f60a3020735c0f98522102cfbc6182e0081cd703e6300c40b3e81f618302059f78c30cc024579efe88801a8167de30c47000ecdab89056123470381,
    0xc91c1e774000f529f7d1cb000da8bdcfd170007785ed26814010ea33cfe556008d608b4f3ed024c3026c7f1d8423103dae078c28c0c09b1fc761488951c7bea20c0a28bdcfd170c03103dae078c60c1009adfc7644600edcba58769432100edcba96785432100ecdab89056123470343,
    0x20409eb75802aa013dbaf4c182481037edbc0c60804f6ebd3070820431ef7d83881023dbaf4c1e00811e7add614604081bf6de143051e277bc30ac020d31b83e8800f225efbcb6400d40813d6eb2007a0409eb759006c8641f57ac811281027add6408b21907d5eb2046a0409eb759023a44bdf796c820a433efbcb64119804f3de6b220940279ef359124ac37c610988930433efbcb64518804f3de6b230840279ef3591849023cf79ac8d0561bc84d024b0040863defb2700586f8c21315222c35060bd8aa10811e7bcd657000ebcda98765432100edabc893562740107c2,
    0x1923eb4fac001ac91f5a7d6000f529f7d1cb000dc237d69f5801358d323c2b8010ec91f5a7d60089648fad3eb0045b247d69f58023d8e393c2b00124c71c9e1580093957f2ec1a004ccabf970e50026a55fcb87280136c71c9e15800b2529f1cdb700acb1a64785700a994a7df472c0824a53efa396041a925f7d1cb021931c7278560124a8d31e07980934c6991e15c06a2638e4f0ac0609685f8c213030c342fd09a0418c043f6baf200d5040fb6d381071058210c7eb0451254bdf706c228aa53efb836114940fb6d381095210fdaebc806503410863ed8328881f6da7021a240adcbe98765432100ebcda98765432100edcba58769432100edcba9678543210089456de0abc31270885,
    0x294fbf0e58006d8d323c2b8010ec91a1e774008d529f7e1cb020d320747e9d812298d323c2b8100ec8151f67a108cb0fd182460a4431a647785060154a7df872c482524be3d6f82430925f1eb7c1230492f8f5be0a1825470bade8882561e8305ac44300edcba96785432100edcba58769432100abcde982654371003c3,
    0x3246879dd0003d49ee7f0780036a33efa556001d529e7f1cb0049b0479ea7580259822d3cf780834c11e7a9d60492638f4e0ac0403b045a79ef0407103dae074c28c0c09d1fa761488951c7bfa20c0a402737ed98a18192343cee8900b22be5b6f448600edcba58769432100edcba96785432100bcdea894567103203c3] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x112 : RangeOK 15 data15 21 data16 112 120 :=
  rows [0x519d2fb7e0026a037dc0f18030b86f4259140186a25d3ef7a00c940183ed6b00652037dc0f180389038dbc634038480df703c604c2648e0f3ba0403a8ce97dbf021154a5f37ec41124a25d3ef7a08d040eb18df6082620778c6db0423103ac637d828c081de31b6c148840e36fb8d0c222071b7dc686181038dbee343280c91c1e7742007e1bd49f051006a8974fbed8806501bcfb62c40c881de31b6c208cb0f4182e6120c20778c6db0922144ba77edc8183c37a12c8a40c240ef8d6b122302077c6b5891301cb717c64c90c0a3257bdee64100edcba58769432100edcba96785432100802,
    0x14674bedf8018aa25d3ef7a00c9403befd8600c170de84c228060d00efbf618034481cc31b660452403be8df6026121c687b750201d4674bedf8108a8077d1bec10c4403befd860a9020778c5e9861110398ef7e03240a25d3ef7a194043a06ef8d1003a8974fbed8822786f527c14420a80771fadc212440e63fd8b1244201df7ec311481cbd735a449241a3fc1248a59000edcba58769432100581,
    0x2185367438021d83a0fc52c01148614d9d0e008b60e83f14b0047701db12408023d4adc7fa740416c1d07e296028a603b8e4f10153295b8ff4e8112a03d8fb12c08c524f7ab9e2046ae018bf263023830741f8a5812ab8062d8bcc09b1c0317e4c604f021fb5e79002ac295b8ff4e8192a03d8fb12c0cc4c0771c9e206a2436c0fe8a0503a18537f460289a90f63db1c1486c1027e9d6149821fb5e7900a8c187b2764088a90c3d1b07a04960c0771e9c23490836c0fe4a200ab01dc7a70900d180ee3d3848128c0771e9c24210042bc190537e6da80e7c1a93d65482b00edabc987024351607c3,
    0x2487d779ec00a761da3ec5000726081b4fe3004d4079a76e3002aa03cd3b718015901e87bcd800b2b0ed1f6280069407b1f6258038a03cd3b7180950c1fc7690206a02190bf5de043828f95cb7384034857427adc204a42ba13d6e1029b018de2f60846307f1da4085a0183e2d078c2e0042bb3fd6e1d00e0fb623810f00490fbf6ad8804ec87c27794412500de9da7620c2b018df26e106810cabf6fd8a40784997e6c05600a3e572dce3005e0f6182b31848307c5a0f18cc0244bd779ec801b6031bc5ec402ce150269b3202590aecff3d9052583f8ed2048c4042bb3fcf6470043c6a87f02403c92e8ff5b9210e4574bfadc920a42bb3fd6e4941215d9feb725804897aef3d9401583f8ed204a408c1fc7690256000a80,
    0x430a6cd870043a90fcebf58022d487e75fac018701ec7b8960460d06f4b381023410afcebf58136341bd2ce0409d042befbd360558d06f3b84102b0306f9dc2081c8341bcee1040ec086d81fb140a07430a6fd8c051321d7c73638290d0c29bf630160086d81fb140b01436c0fd8a0582a1c037d6e0318087ed75e401a810db47608a0d60436c0adf8078021b6056fc03c80857df7a6c2a30c1be77082170021fb5d7900e800456de7f3a0b29c90423e00a43f7db2e204b840a3fd6c104510acbfef5882610db03f628500e8614dfb18282607dcba98e65432100edabc9870243516041cba89356e70d20edcba987653421007c4,
    0x80e36cb490105a0361fec700a2901b0ff638061461e8d83b004b030f64dc810350301d8c7ea0264101b0ff6381414807cdfb180b02406c3fd8e0584201f366fc05a0146df7d8a4402a80d87fb1c208a603b8d4f1104a4036725f98826100f9bf63048c0807cdfb1824a0403e6cdf81e00187a360ec100d086df7c16482a261ec9b902446030f64dc81231028ecdfb13920148766fc15c928280d87dbf04b000edabc98702435160601,
    0x293d8fecf009288571ff66c0d1042b8ffb360708529d1fb7e0421b8f9669ca821148570276dc10c242b8f7bf20941527b1fd9e0805bace8f795040554a747edf821152bc2ff4561094521e7fd9b084c290f3fecd84a414879ff66c2700a43cffb361680521e7bfd90c80a970cefdb8822bc33452c8c8e0042b8f7bf24940c6fab7de8549231000d8253c0edb1204c149e076d890264a00e70856bd9a2143c0581,
    0x61e99a30c069030f4cd1860350201f47e3681e010234ff1b81054a53a3f6fc0843403e8fc6d043120469fe37021a08571ff6e411a0a53a3f6fc100b95f27ea1b080aa0469fe37042298237bed0c2128c11bc97e61098608defb430948201f47e3684e01487a7def43202c87c1fb142007925cbfe171005987a668c310850c3d3346188c41e19a29646470071f2cd3952402a0469f67b1218190fa37c28c00a9a52b8dcf67431e008b00a91a8e473836fcdd200ac08a42b8ffb3660510e07589ac6b4321d06c1] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x120 : RangeOK 15 data15 21 data16 120 128 :=
  rows [0x58760fb1400929823792fcc0d10c11bc97e606a0e0bd628f1038430469fda7020a88427bf6f010d0420b7f9da08c8f0cd328410470290fbf6cd8402d823792fcc2114c11bc97e61098608de4bf3094410acbf6fd86405487dfb66c4016c11bdf668420af0cd14b2322a040365a77991883c33452c8c8e01e19a65082486042a97610b35fedc805d801c8571ff66cc083c24cbb36060430e07589ac6b4321d0edcba98765431200edcba98765342100583,
    0x403e8fc6d033020469fe3701a2100fa3f1b40d41c17ac51e20708403e8fc6d03905876213408234100fa3f1b414c0807d1f8da0b20521f7ed9b0809b046f7da184249823792fcc2130811a7f8dc1288215f9eb7d0c80a0469f67b12183cd2631a9cc00e642b18da9cf57f2002b009990b4626ad3f5fc803ac08642b8ffb3660510edcba98765431200e07589ac6b4321d0482,
    0x24972ff45c009722b85f6fc048cf0b36cd81024a71a2bc653020aa4972ff45c108687c0df518086292b75cdf10805c8ae3dff10405486df3c254203322b97de4e109471e2cf3950e0438f1679ca87801c717a4fc8402b22b85f6fc209471c5e93f2110a38e2f49f909053c2cc60b184921e1663058c2610f03b6c481131038e2f49f90a0164972ff45c8095256ebfa384062643d8fe0a215110dbe487a9158086df243d48cc1e076d890246a00edcba96785432100681,
    0x103a0ff1b4015524b97fa2e010bf0dc4b6e2009520741fe36812a0c3d2385b00d40437eb8f2008d0925cbfd170481a01ef467b0248903a0ff1b43810807bdf8d01e0030f48e16c131021f407e350a0150fbdb029cc00a06f631d3be4cb94802b00a90dbe784a98147c0edb1204c409e076d890266000debca93547682100441,
    0x1a17d04de20648403de8cf60330201ef7e4301a8342f909a04132101a697fcc0a48403de8cf60530423707e9d060250398ff234341081cc7b9f024a043ef8c0a73003990bc72da6356fc8012c02642b97fb2e61110edcba98765431200debca94537862100302,
    0x43ca1396e002b21b709ce5004cb025c79e7002aa4876f815c04176192c51c20249219fbe0570188b047279e581261812e3cf3809518096de71c064821e509cb7049090f2cf85b82c0649787edf42017619c5f02c2114608e4f3cb1248601f27c308990183123ecf85241807c9f0c2294021bf09ec5342021fb563c01a113005afcb8cd40887ed58f006a400ed0ba987654321c0bdcea94567832100542,
    0x124befc3b6006a215f7b0d90038b21f478560021d4a747edf801172a3c5ef7a0095921e5f7bd005890bdafec8011a25478bdef4202b8076de9024460c03b6f4812238601db7a409154300edbd2048ac1e18e650824c6021fb097c526a04a97def0b94050857ef725ca06042f6bfb205150430a6fc872c02290f4e3ed960922d526b7cbb18c5c01770140edcba58769432100ecdab89056214370edcba96785432100e42ba89356d7c010504,
    0x1c246f93a0002b215fbd0970034c06237d9f001aa0311becf808d180dd1f668070880c46fb3e06306077994208350301ba3ecd01e01c18e650824087e0c7328412045e0479df231060886757afdc8331811e77c8c4300219f7bed52180e831de20aff439548428606870c1fd9450070e24ab98165c0d730e42ba89356d7c010edcba98765342100edcba98765431200ecdab89056214370405] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x128 : RangeOK 15 data15 21 data16 128 136 :=
  rows [0x8754272dc005a42f7b39ea0069217bdfc950104c90f5e82b8083485ef7f254043242f7bf92a0309d0cb824f102346865c127881941cb547f278108724f7bde2a086221d57bcf904a0e07ea11c083180877c26f1c1a812af63de54100d72d51fc9e082190eade04b8418b43f062c9020d100da9e796108c806d4f3cb084c4036a79e5842a1cb547f278248442f73f8ba1250217b9fc5d09a0390f6fe4a8a406487977dec612042f73f9aa3300d12fbc097200690bdece7a900a701b53ce04821842f7bf92a4209c06d4f38126807865b11c09824085ef7f254c22043be1378e69000880,
    0x42baff9360209643f8e0ca010590aebfe4d808660d3c39b2804a52af63f45c0452957b1fa2e028521b7c70650210d0dbc3b22810c442baf79f209414368acfe00803b241d67f00402d8e12b3f802026c87e1d91410a80ebcda98547632100e705a93d6b4821c0adcbe98765432100edcba98765431200344,
    0x8575ff26c0413243d7a0ae020d215d7fc9b010c90aebfe4d80927c2f063498093042baff936065071f2cd459042290aebde7c825058e12b3bc0200f2af63de54100d527b1fc9e0809d1f237ac38411649747edf8212442baff9361098f0b4182d60854492edf78b8824bc32d88e044920e3e59a8b2410c0e705a93d6b4821c0481,
    0x8575ff26c041242baff9360219215d7fc9b0184a1b7c7065021148575ef3e4128242baf79f20d404368acef00803d2741fbb6840368d9d3e394202ba3e41316e1064217b5fc9d0834490f2fdbe842a149ec7f278220642baff9361250217b5fc9d0930293d8fe4f04c088575ff26c2620a43cf79f22d00957b1ef2a2006d8f904c6a901508575ff26c841242baf79f248410ebcda98547632100581,
    0x42baff9360249527b1fc9e0129786e0c591811c201b4ff12c0961e1b8316460650529c1fb7e0421b94e0feaf021888575ef3e4128242baf79f20a41436d0fc8a0803c23687e1d0403549ec7f278202724f63fabc1062217b5fc9d083840369fe258424a01b4ff12c213086da1f9141105215d7fc9b09883ace77d108803549ec7f278402708147f9ac208c529c1fb7e104910bdaee7c88827c32c610984d00a43cf7f922901521e7bfc91680290f3dfe48b8010334fda048910819a7ed024904217b5fc9d283040369fe259422347c8252dca20842baff93653000840,
    0x42baff9360249a3496d8e701254abd8fd17011290dbe3832810868614df91a0862215d7bcf904a090aebde7c829050da2b3f80200ec90759fc0100b0adcbe98765432100e705a98d6b4321c0edcba98765342100edcba96785432100edcba98765431200e507a94b3d8621c0246,
    0x215d7fc9b012490aebfe4d809448575ff26c0c90e3e59a6b20845215d7bcf904a090aebde7c82905920eb3bc0200ea4f63f93c100b957b1ef2a080ad21f3c7eb0411649747edf821152b6e3de541094215d7fc9b084c78598c16b04a424976fbc5c4114e3e59a6b240540edcba96785432100e705a98d6b4321c0402,
    0xb0324e6d1001a90ef4dbf8001c4c1b463ad001c5607e31dac0618b0324e6d1080a985e8c77a04150c1b6ff9202128433fbc0ea121130bf18de6104a185b27ec708642c0fd3b6184414c71c1e9742211b03f18de6110c1837a76c588980c2fc63798452086db1f4164027b03f6de4820153185275c2900ae4871fb7d480c36064da9c24065921c7edf52034a1b6c7d059081ec0fdb79208415087eda156420b306dbfe482113581fb6f241102ac0fdb79208855607e31da84448b03f18ed42234581f8b76a11822c0fdb79208c1460db7fc904622436d8baf02403ca953f0fe1202ec0c9b5384908b2438fdbea4849215d09eb72430a1b6c7d05940150e2dbe834a082c1789c704504530bf18ed428321836dff2414890c2fc63b50a8c060db7fc9056200edcba94765832100edc0a987654321b0b02] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x136 : RangeOK 15 data15 21 data16 136 144 :=
  rows [0x436d8fa0b0013d81fec0a3000aa10fdb42ac0056e53e3cbb8006130b86f14d0031586b0c11a0018d0e2dbe83400ca6170de29a0066729f1e5dc0034d86b0c11a001a8c1b4616d000d686db1f41600a7843f6d0ab0055985c6f8a300a9ac358608d00895607e9ad020468b0d6182340235581fb6a408126087f5ed6400ab1607e9b0c20688b03fd81460345185c6f8a301a890db62ebc0104f08de7c1580845846f3e0ac0432a1b6c7d05840160d3db42ac202a86db1f4161025438b6fa0d0822a1c5b7d06841950db63e82c210b24febb9c2109172951edfc08a8a1b6c5d78060150e183f6e8410e6171be28c2094927f1ed5c10c8185c6f8a308a1887f5ed6404a3124fe3dab82590759e2f1ca140a985c6f8a30c05087f5ed64062212a54fe39c31900cdeba98765432100edc0a987654321b0edcba78965432100edcba9476583210082496be0a3c5d170b05,
    0x406b2fe380017710e2f83c800e582d23bcc80078c09f1c7640438406b28fe30885185fb6a40850c0c2fd361842a4080d651fc62428406b28fe3128441a687b5d1009e0db43d2e8806b069a1ed7448070edc0a987654321b02dcba9876543e100edcba78965432100edcba98567432100edcba98745632100ea16d937b5082c40306,
    0x527e1f09b000dc93f0fead800ae44b1781f4042642bafe13c0248215d7f09e012490aebf84f009608575fc278062242fcbe13a0429912c5fe7d025090aebf84f0184485f9743e442a1e0ac542e661100debca94537861200de2109453786cba0302,
    0xa4fc3e136001b927e1fd5b0015a8bf1784e0051545f8bc270048a42bafe13c02490edcba967854321002e5ba98c6730d1402e1d498c6730b5a0143,
    0x215de90f7006410aef784b80c21cb56e5bc48026e2bb927e441050e21d49876c03b5a0101,
    0xa5ce3e136001b927e1fd5b0015a973c8fd80022d44b1fc27801932258bfcfa00e8912c5d0e7010590cfae87380945c7097ce7408532258bfcfa04a1512ce90f7106428967784b8894144b3bc25c4620e5ab72de24013512cef097218838e16c9fa91085c75724fc89208a259de12e61100edbca94735861200ed2109473586cba0442,
    0x597ab4c73800ad0c69b7830008f22fd8bbe40065917ecfd520034a187ed0c30021f077a51fcc018b22fd8bbe40145c1f9de3750182c8bf67ea9011864709ff57809432384ffabc04c143860fdae1041c8bf17eae08414c12b7c6184600a563ded2e2301304adf18611822958f7b4b88c224709ff57849026095be30c2904403f8d6a12034201fb6c5090c2201b7d0a8ca034807fb430c502a403fda186290518256f8c314888c12b7c618c2086095be30c63000edcba98765342100ed1209876543bca06c2,
    0x811cde75a00680decba96587432100041] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x144 : RangeOK 15 data15 21 data16 144 152 :=
  rows [0xa5cf72de2001b71c25f49d003c48962ff3e803a244b17f9f401e043f3bc0ea0250219fde0750128b8e12fa4e809c0c139be2841288c7e1d0b48200752e7b96f11009a8e1749fb88641470bbce5c4c02a385de72e64010debca93547681200ed2109473586cba0edbca94735861200343,
    0x10eabf84f01205c4b3643d480d043aafc1f242500e51209678d34bca00c1,
    0x2973dcb788006c8757bc25c04a0a3cf927e409440ecdb89a7624051302157a94c8b36de00bedc4931a70852600c3,
    0x2187ed0b40009d90fe38368005686d01fb5c0407f1dc742930210a1b407ed70108cc122bc5b4084de5b6f032c0429430f6da8104129826b7d4082190c135bea041188609adf5020944f1dc7429306109826b7d40830910c3c63358380286d41fb1c20076084df23a104542071feb508320c135b2a047002807f1ad4240c8d042183f622341826b7d4092300c135bea049380609adf5024c60304d6fa8126a01826b7d409708182137c8e8c1106091be2d462800edcba96785432100edcba78965432100edcba98765342100edbca947358612006c4,
    0x927e1fd5b0015a01fc6b50803a0c13e35a8404e12258ffabc042940813f6de023468190c27b011c10204fdb780990609adf50208c4304d6fa8104a21826b7d4083180c135bea041980609adf5020d40840f3ed6a1003a0451feb7082290228ff5b84190c107be4942212b5c2efa9711285ae177d4b88c40c11b7c6a04c40861fb42d04007f2bd785962009a187ed0b41009d0c3f685a0840e6091be2d44226304f6d8a1218848963f6fa91084c135bea049208609adf5024d000edbca94735861200701,
    0x21b407ed70101cc135bea0410c8609adf5020944436a0fd8e1003b0426f91d080aa1038ff5a840d0c109be47460280edbca94735861200edcba78965432100edcba98567432100edcba96785432100edcba98765342100de2109473586cba01c6,
    0x280fdb92300074807f18d420068917defc5200349850a7436001ab00fc693a000f061429d0d800ca403f8c6a10074185627b470055245f7bf14802c281427ed9a0168403f6c8a100d420509fb6680720c13db22840629c20eb9b260321304c8f6a104a21827b645082610c2a33f918202c61429ed9c1114304eaf6c108c220531fe4684620c2a33f9182424a563bed2e130130a14f6ce0988182757b6084e014ac77da5c2c21078de8f402013304fca186100b1827c6350881524789f73d440c2609ed95022610430fca1863001a187e50c31808d0c3f28618c40660959e30c622201dc2498765a3be00881,
    0x304bfa415c008a861f1cd58004752791fecb002d9827c735600188c13e39ab000cc807f1cd58006a304f8e6ac00716097f482b80514c105baa3002c5825fd20ae0805304f1aec804226097f482b82114c13c6bb2010c8609e35d9008e4c12f5e97004a26097f482b8251704bdf964012c8609e31d8c0aa421c7ef05906a098230d7640411cc1186bb2020c4608c35d90106a52791fecb100d201f8c763080a100fdbaa304054439cbf2e0203851ce24973101d1827c73560818900fc6bb2040d0807e31d8c20a8304f6ea8c115118278d7640a180c13c6bb2051c0439cbf2e02960304f18ec6155010e72fcb80b5021ab4fc12ca00f0d5e1a696502a0edcba98765342100cdeba98765432100ed1ba98765432c00edcb89a765432100edcba96785432100edcba78965432100edcba98567432100987] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x152 : RangeOK 15 data15 21 data16 152 160 :=
  rows [0x846d0f3ab0007c92e8ff3d8006e4575ff0b8003b01469fad8085480a34fd6c043818627d0c302380c313e0698168124ba3fcf6100b80a43fc6d081550479ee3204c02cb57bd25c260365abde92e1700a08f3dc640d80405327e9e1a050c313e85a0d4086189f42d06b000bdcea98135462700decba98567402130edcb89a765432100becda98107462530404,
    0x48aebfe1700154c13e39ab410a860951fcda08e0304a8fe6d04b0182647f5303c0249747f9ec201660951fcda10e0304a8fe6d08b0596af7a4b8480cc13db7228242965abde92e1241b2d5ef49709809827b745684c82cb57bd25c2e0165cfbe92a260130864feac1608182647f530b200c2293f9b0d02860991fcd46a040edcba98765402130decb89a5674321004c2,
    0x1827ec0d3000d9c678bf57000aa602c9db580432306a8fe4c041a1837c725602150c132bf5a010c860995fad008e0304ca8df604b0182657eb403280c132bf5a0198060d09df58142230684efac0a4048bfaee7105204c1a13beb0290460d09df58168030684efac0e40183547f260a050c1b23d2b8582060995fad02c80630f8ce4a20039827b6f4510050c132bb5a0802a609831bcc401671952fdec2022b92e8ff4d9402e49747f9eca1072436bfcfa50c10edcba96785432100edcba98765402130edcba78965432100ebcda937014825606c4,
    0xeb3a3e5960017752c9fb1e000dc1a607b568009e01b0fd2b8005d2e36bf85a0068972c5fb1e003554069fb26003a25c6d7f0b402632e36bf85a0168803e6f4ac041a401f37a56021520e90371ac10d0c09d1e7442828803e6f4ac1418182647b508a481813a3ce886014c09d1e74431200cbeda98735461200edcb89a765432100edcba78965432100edcba98567432100debca98735061240445,
    0x51c2ef097010c28e17784b80c6200f93dab010a861f18c3482b000debca98507341260edcb89a765432100bceda98132607540103,
    0x806c3f4ae004c392edca789010d470a7c39c848261f18c34849200e5bc89a70d341260101,
    0xe1c20d3590023b958aefcb0012d4709fbe4000aa609834dd00056a08e3f64c002e28c8677b90031644b17f9f40262a33f9c0e40241912c7e65d0121a8e13f7c800915470bbc25c0630a33f9c0e40641308e4f6ac041a184727b560215244b17f9f41260611c9ed580e10912c7ef5d0890c8962f7be84620c2923f1b82340a3cf9e1241308e0354caf10b80701aa6578874010238fda944094811c7ed4a204c408e3f6a51224182647b570b100c1323dab85c00611c98df43c000cdeba94265837100701,
    0x912c5fe7d0098a8e17784b80c61467f381c8068260991ed5c0342306c8f4ae041a184727d3602150c1b23d2b8126060991ed5c0b40912c7ef5d0890c8966f7ba84681479f3c2482611c06a98de215800c5eb49628da07130cdeb6942a5837100e5cb89a74d602130303] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x160 : RangeOK 15 data15 21 data16 160 168 :=
  rows [0xe53c3ebb6001b634d0f8ae0013b94f0faed800cdc754b3a400162e2593fcba0131912c7fe5d00e438ea9674801244c1b23d2b4106860d91e95a0930306c8f4ad04d048963ff2e82700c1b23d2b41b00614d1f89a1920308d6c4fa0e4038cfaf616874018e903f638400f4876de11c204571d52ce901060985426fb608510c1b23d36843092436ffabc3480804c3f6a5300540261fb5298038c1b235284c09500987ed4a608a804c3f6a5306440261fb5299120c1b2353e8c90100987ed4a64880edcba78965432100debca98735061240742,
    0x1461eda918001752b17ef94000dd0361fa46804e1c67f34148042322ba589ce021371c2df09501a438cfe682901844c235bd2b0118860d91e95a0930306c8f4ad04d048962ff3e82701c70b7c254168060d91e95a0f0071d5cf0920e801846b627d07801c70977e40408b2258bbdee20c130a86fd4c10622958f7a4b8d8024574b3f9c780101e78cf48600a80f3c67a43007183646a5098128c1b2353e8c40d01e78cf48620a71c2df095312438e16f84a99120c1b2353e8cc00e385be12a66080debca98537061240741,
    0x48ae97f3e00154c069379b000ac60dc9f15a0834308e4f6ac042a1826b7c5703800c1b93e2b41c212258fdeba1121304d6f8ae08d048e16f03a84c04c135be2b82e00609adf15c1d00304d6f8ae0f00183726c7d0f00193eacca00e404c9f56650076000edcba98765402130decba98547632100cedba962478351003c3,
    0x38ac52595c002ea562fdf28001ba30f4d86c0013d187b6a46000d5486d2439c006ee2ba5fd380055912c5fe7d0048a94a5f7b88024dc4b177a40012b2258bfcfa01c1912c5fe7d0248983647a56830d0c235bd2b018a860d91e95a0c80306c8f4ad0642183647a5683240c1b23d2b41928611ade9580cc0308d6f4ac066238962ff4e83540c1b23d2b41d00e53c3fab61023715d2ce9008519846b62508442cc29a3f1342240e324bf9da1121308d6c4a108911846b62508448e4574b3bdc2302614d1f89a11a0715d2ce9008d09846b627d04a88c235b13e82940e2ba59df2150971925fced0a9048ae9677b85602486dff5782b40614d1f89a192030a68fc4d0cd01846b627d06a80c235b13e83900611ad89f41ca0715d2cef90e8038c92fe76874824574b3bdc3b00611ad89f41e8052eb7f1941805a975bf8ca0c20d4badfc6506504a563de8f2340952b1ef4791a402958f7a3c8d2054ac7a53dc6d00a5d37e8e23c0052ef7b1942001d187a6c361001d4bbdec6508016a562fdf284013e21b49057200b983647a56900d8c1b235284808660d91a9424046306c8d4a12023b8ae97f4e10156cbbd59e5081072258bfcfa4091912c5fe7d2060983646a0d10509c4b17fa7482a260d91e95a4834308d6f4ac242a1846b7a5612311c4b17fa7492a12258bfcfa49c00edcba98765402130edcba78965432100ecdba96782435101283,
    0x6034ddb180162912c7fd5e00c8980d276c60064b80e5b2b4406826034ddb180342e039ad6c10308982737c5682190c1a93f6381320609cdf15a09a0304e6f8ad05a0182737c5683090c139be2b41a4060d91e95c0e10304e6f8ad0710182737c568390249747f9ec210722baff85c1181304e6f8ad08d048f3e682904c04c139be2b42a4124bb7dee22083912c7fd5e1048c8f3e682908844c1beb7a1080c860d91c9f44424915d7ecf2222248963f6fa91181cac77d2548c8060d91c9f44c20912c7edf52620183257f46950818138f6288c00f24bafdf62600b30a86fe4c302230271ec5118114c1b06b7a0c08d2258fdbea604991e7cd052310198364727d1881b80e5b2b44c4826150dfc9862440edcba98765402130a41,
    0x304f6e8ad00934b8d97eae004c4c1323dab80a0c602d1f95a08340edcb89a765432100edcba98745632100de12a9876543bc00edcba98765402130edcba78965432100edcba98567432100c1eb6947a5832d00b2ec3907a5861d40108,
    0x1827b745680418c13dba2b4024ce2be59db2013130148ecad02831827b7546820d0c13e39ab410a8609edd15a0924304f6e8ad04981827b745686480c11b6bfa03a00608d1fb5c210630468fdae109038af966f488484c11a3f6b84244608d1fb5c21a052791fedb3005a1b0477d69808e5c6cbf570c0626090ddf5a61200edcba98745632100decba98765432100edcba98765402130edcba78965432100edcba98567432100edbca98735061240edcb89a7654321004c7,
    0x425587b1e8003e1aac3d0f0003707561ec9c002786ab0f43c004d190854fc3f36e2a583e01b1471e9c0d60181ba4e3f08d00c4dd371f84600660c8422be535f2d9781b0581304afb18608321825fc0d304700c12bec5a0e3006091f62d472800decba98762345100edcab98765432100edcb89a765432100cedba98741365200edcba78965432100345] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x168 : RangeOK 15 data15 21 data16 168 176 :=
  rows [0x21aac3d0f00037087edc156008bb48d0f3ae0064d0279eb4580342e0f1bc2b801a374da1e6980191a04f3d68b01680811c6fdb4be72a502a0b20246171f2f895cada0684449890547cb726e2bd80e11a06095f630c1064304bf81a608a21825fd0b405600c12bec61831806091f62d434203048fb16a1e0018247d8b51ca00c123ec5a8f0006091f62d478800ecdba94705831260cdeb498731a62500decb89a762405130edcba789654321004c4,
    0x86ab0f43c000da0459fd37000b9022cfe9b800d9081edc756008b840f3e6ab0060da07c71d680326e2b83cd3001a281567f0da014cb40f6e3ad00c4a047b71d580632d03cf9ab40383681e7d0da058121038dfc7b6ae54906c16210236bcef81110264157f0daf3c8b800844498814dfd2f3c6b2601a1182811b5e77c08c840ae8f3bd04c42046d79df02a20c12bec61820c86097f034c1144304bfa1680ac018257d8c3063018e2fe890049026091f62d434203048fb16a1e0018247d8b51ca00c123ec5a8f0006091f62d478800decb89a762435100edcba98765032140edcba78965432100743,
    0xc2fe78596000da0341fdd7000b9903e2cfa801177498de11a00c90321adf97c68e54b01c1304c12fe861829806091f62d472800dec869b7a2435100edcba96785432100edcba78965432100edcba98765032140ced409b7a18352601c5,
    0xa25fd612e004d430f8e6a1003290adbf84f00304c39868920018643ce166b200c5304a6f18e0063701f8d21400360c13dbaa042060609f1cd421070304f8e6a108681827b7450844c0c13dba2842620609d1ed4230c0304f6e8a11980425307f1e1003e4adc7f9748037c0846b502410de03548a1220929825778c310c008565fbec086034c789e11a4303304aef1862182700c122c990c178108d6a04861842b7de12e4700b0dc8675fe14239a0853c00c3bc690a0a0606095de30c53000edc9ab8765432100ecdba98762345100edcab89674523010edcb89a765432100704,
    0x752c9e1b4000eb187ed0c20009c85764dec0005f243d7faae003130d41a2680019b187c6a50800d485764dec00072609a34ad0003b215d937b0001e986a0d1340016cc1bf6861000c5256e3fabc0063921ebfd570038986a0d134001c8c350689a000e6c61fb430800a7921eb7df500589835278c6802c8c350689a00166c61f1a94200b5215d0b739005c9837ed0c20038990321ce9401c7243d6fbea00f130d41a26800793187a6c5080496487aff55c0262c61fb43080227306fda184013148ae933d80098ec87a7f55c064260dfb4308104230d41a26808291837ed0c204188c1be3528420e060dfb430810e2306f8d4a1087810fec9bd8045c0c1bf6861024c443fb26b60155084a6c3ef01007bacd8f7960843612bcf81b0440e60d5be3082304d08139a62118298356f8c20a8198c3d36a04800b08dd47f80400d630f8d4a1200ab187a6d40900958c3e35284806a60db1e94240b4630f4d8a1208298310c7ea10450c1bd362848248c61e9b14241250edc9ab8765432100edcb89a765432100edcba98567432100edcba987654021302417350b69daec80e05,
    0x2187ed0b40009d92283f4f0005e609fb42d00032864f3c0da0019cb962f8df000ed0c3e35a8400c2861f1ad420065972c5f1be00349830a2c69001b74c3c690a000e2861fb42d000a7304fda168005943279e06d002cd0c3e35a8401c2602cba4e800e94061378d500789827ed0b404048c13f685a02064609fb42d010b2759b1ef2c0aa8324507e9e0803dd66c7bcb0409a861edb5024005648a0fd3c2006a187b6d40900950c3e35a84808a861f1ad4240650e3cba987654d2100edcba96785432100edc9ab8765432100edcba78965432100edcba98567432100edcba98765402130edcb89a7654321002a1bd9370548ec606c8,
    0x10d5a1e87c0039d30f62481005890af3f84d8030611bcf0368018642bcfe13600c9215e7f09b006890af3f84d807048579fc26c058261bec4902103030df624810858186fc125084340c37d89204412042bcfe1362091215e7f09b1060986fc125088340c37d8920445206095fab0c40c2304afd58628601826fc2d314700c12bf5618a58061aa84de255403048fd56a2d4018247eab518018c12bf5618c0846091faad46086304afd586306018257eac318308c37d09a84c38042bee772065400edcba98765431200edcba98765402130edcb89a765432100edcba96785432100edc9ab8765432100edcba78965432100746,
    0x42bfd60f20031e21f390d700199826b1540800d8c1358aa04006e42bfd60f2007130d61a2480039186f8c713040c0c37c6b8a020e061be35c5010f021ef09d3708b810f783e9a85541d66c7f8b04036c9141fa78600f0edcba789654321002dcba9876543e100edcba98567432100edcba98765431200edcba98765402130e3cba987654d2100edcba98745632100edcba96785432100edcb89a765432100decab8967452301034a] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x176 : RangeOK 15 data15 21 data16 176 184 :=
  rows [0xa25fb612e000d843f6e0ac0007a897ed84b8007610fdb82b0005aa43fb612e004b521f9d7b00045293ec8f580022d475e4bec0011b087e1d4d8008e215b7f09d004ca90fcebd800269487e75ec00184a4fb23d6000c3521f9d7b000652897ed84b80435487df66c00494a573bde2e028a52b9def170161290fcebd804229487e75ec02184a5363fafc2043436e8f0ac1082a897ed84b900350dba33c28804aa25f3af60408c512f9d7b0204e421fd6703102b183e35068c8208a25fb612e4105512f7db902086307c6a0d19049200f5952888259087f59c0c428c512f7d9b02186296f458549149085767dec0a13042bb3ef6052880edc9ab8765432100edcb89a765432100edcba98762435100edcba98765342100e074532c1ab986d0945,
    0x43ac0f86e0003ba970fdce8006d0eb03e1b8004f487edc118002ba43f0e68c00344b8e977ad801a65c74bbd6c00f1487e1cd1800e843af6e08c0210cb8e977ad810a65c74bbd6c08d0875edc11804a1971d2ef5b0a1098257e0c308190c133e069842886099f430c24603048fc16a321018247e0b519280c123f05a8e8006091f82d474200edcba96785432100edc9ab8765432100edcba78965432100edcba98567432100edabc98765432100edcba98765342100decba94735861200507,
    0x64ac0f83e0007ba970fdce8006d92b03e0f8004f0d581e87a0033a46f3e08c0030cb8e977ad801a65c74bbd6c00e348de7c11800e1a64f0e83c00984b8e977ad804c65c74bbd6c02e0ea3bd692401b0971d2ef5b023098257e0b408410c12bf05a042486099f034c2160304afc186303018257e0c318380c133e8618c8c0ea3a5df3674400decba94765831200edc9ab8765432100edcba78965432100edcba98567432100edabc98765432100edcb6987a5432100edcba98765402130507,
    0x430f8e6a100229825378c600119d4be7876c008eea3a5fd36004d752f9e1db0027a93d8ff4e8016d0c3e39a8400ca6094de318006697b5def21003390af39dc8001b50c3eb9b04028a609039cd40146430fae6c100b29827c735088110c13e39a8440c8609f1cd4220e4304fae6c110a21827d736088591d4be7b46c4a88a4f23bfd63540759b1fe2d2003bacd8ff169003d49ec7fa7480370d581e87a402701dcba98765432e00edc9ab8765432100edcba78965432100edcba98567432100edcba98762435100edcba98765342100edcba98765402130edabc98765432100edcb89a765432100edcba9678543210060a,
    0x192283f0f8001eea5d3e37a001b863e4f0ac0018c31f27856000ce5c797caf400e32e5cbe37a0072864face0320184bafdef09101c2a3103bcd881e0c919c6b4041700edcba78965432100edcba98765402130edcba98567432100edcba98765431200edcba98745632100edcba96785432100edcb89a765432100edabc98765432100ecdab89674523010289,
    0x149ec7f6780006c81d19e74400c0edcba98765342100edcba98745632100edcba96785432100edcb89a765432100edabc98765432100ecdab89674523010086,
    0x10da83f238000ec87f1c158000b640e3fc8a001532074679d100a2183ab3cd08070c81d19e7440a80edabc98765432100edcb89a765432100edcba96785432100edcba98745632100edcba98765342100edcba98765431200ebcda98765432100edc9ab8765432100edcba78965432100edcba9856743210018a,
    0x321fc70560002d90fe382b0001f0d581e87c001b436a0fc8e0013b2071fe45002299038ff228011d0c1c7f894009a640e3fc8a014510adfe84b90220856ff425c813042b7fa12e40d8215df90b7214410aefc85b90a61903a33ce89510861cd9f146a800edabc98765432100edcb89a765432100edcba96785432100edcba98745632100edcba98765342100edcba98762435100edcba98765431200ebcda98765432100edc9ab8765432100edcba789654321003ca] (by decide) (by decide +kernel)

set_option maxHeartbeats 1500000 in
set_option maxRecDepth 8192 in
theorem r15x184 : RangeOK 15 data15 21 data16 184 185 :=
  rows [0x430f6ce8a0001a187b67450001d903e38eb00016c81f1c758000f86ac0f43e000dc35607a1f0007d0c3db3a28004ec81f1c758002f304a6e18c002d9825377c60aa9bbf5b16d28e4861c02955590ebcda98765432100edc9ab8765432100edcba78965432100edcba98567432100edcba98762435100edcba98765431200cdeba98765432100edabc98765432100edcb89a765432100edcba96785432100edcba98745632100edcba98765342100edcba987654021302cd] (by decide) (by decide +kernel)

theorem level2 : Covers 2 1 data2 :=
  extend (n := 1) (by decide) (by decide) (by decide) start
    r1x0

theorem level3 : Covers 3 1 data3 :=
  extend (n := 2) (by decide) (by decide) (by decide) level2
    r2x0

theorem level4 : Covers 4 2 data4 :=
  extend (n := 3) (by decide) (by decide) (by decide) level3
    r3x0

theorem level5 : Covers 5 3 data5 :=
  extend (n := 4) (by decide) (by decide) (by decide) level4
    r4x0

theorem level6 : Covers 6 4 data6 :=
  extend (n := 5) (by decide) (by decide) (by decide) level5
    r5x0

theorem level7 : Covers 7 6 data7 :=
  extend (n := 6) (by decide) (by decide) (by decide) level6
    r6x0

theorem level8 : Covers 8 10 data8 :=
  extend (n := 7) (by decide) (by decide) (by decide) level7
    r7x0

theorem level9 : Covers 9 16 data9 :=
  extend (n := 8) (by decide) (by decide) (by decide) level8
    (joinRows r8x0 r8x8)

theorem level10 : Covers 10 30 data10 :=
  extend (n := 9) (by decide) (by decide) (by decide) level9
    (joinRows r9x0 r9x8)

theorem level11 : Covers 11 53 data11 :=
  extend (n := 10) (by decide) (by decide) (by decide) level10
    (joinRows (joinRows r10x0 r10x8) (joinRows r10x16 r10x24))

theorem level12 : Covers 12 110 data12 :=
  extend (n := 11) (by decide) (by decide) (by decide) level11
    (joinRows (joinRows r11x0 (joinRows r11x8 r11x16)) (joinRows (joinRows r11x24 r11x32) (joinRows r11x40 r11x48)))

theorem level13 : Covers 13 201 data13 :=
  extend (n := 12) (by decide) (by decide) (by decide) level12
    (joinRows (joinRows (joinRows r12x0 (joinRows r12x8 r12x16)) (joinRows (joinRows r12x24 r12x32) (joinRows r12x40 r12x48))) (joinRows (joinRows r12x56 (joinRows r12x64 r12x72)) (joinRows (joinRows r12x80 r12x88) (joinRows r12x96 r12x104))))

theorem level14 : Covers 14 319 data14 :=
  extend (n := 13) (by decide) (by decide) (by decide) level13
    (joinRows (joinRows (joinRows (joinRows r13x0 (joinRows r13x8 r13x16)) (joinRows r13x24 (joinRows r13x32 r13x40))) (joinRows (joinRows r13x48 (joinRows r13x56 r13x64)) (joinRows (joinRows r13x72 r13x80) (joinRows r13x88 r13x96)))) (joinRows (joinRows (joinRows r13x104 (joinRows r13x112 r13x120)) (joinRows r13x128 (joinRows r13x136 r13x144))) (joinRows (joinRows r13x152 (joinRows r13x160 r13x168)) (joinRows (joinRows r13x176 r13x184) (joinRows r13x192 r13x200)))))

theorem level15 : Covers 15 185 data15 :=
  extend (n := 14) (by decide) (by decide) (by decide) level14
    (joinRows (joinRows (joinRows (joinRows (joinRows r14x0 r14x8) (joinRows r14x16 (joinRows r14x24 r14x32))) (joinRows (joinRows r14x40 r14x48) (joinRows r14x56 (joinRows r14x64 r14x72)))) (joinRows (joinRows (joinRows r14x80 r14x88) (joinRows r14x96 (joinRows r14x104 r14x112))) (joinRows (joinRows r14x120 r14x128) (joinRows r14x136 (joinRows r14x144 r14x152))))) (joinRows (joinRows (joinRows (joinRows r14x160 r14x168) (joinRows r14x176 (joinRows r14x184 r14x192))) (joinRows (joinRows r14x200 r14x208) (joinRows r14x216 (joinRows r14x224 r14x232)))) (joinRows (joinRows (joinRows r14x240 r14x248) (joinRows r14x256 (joinRows r14x264 r14x272))) (joinRows (joinRows r14x280 r14x288) (joinRows r14x296 (joinRows r14x304 r14x312))))))

theorem level16 : Covers 16 21 data16 :=
  extend (n := 15) (by decide) (by decide) (by decide) level15
    (joinRows (joinRows (joinRows (joinRows r15x0 (joinRows r15x8 r15x16)) (joinRows r15x24 (joinRows r15x32 r15x40))) (joinRows (joinRows r15x48 (joinRows r15x56 r15x64)) (joinRows r15x72 (joinRows r15x80 r15x88)))) (joinRows (joinRows (joinRows r15x96 (joinRows r15x104 r15x112)) (joinRows r15x120 (joinRows r15x128 r15x136))) (joinRows (joinRows r15x144 (joinRows r15x152 r15x160)) (joinRows r15x168 (joinRows r15x176 r15x184)))))

end Mtf

/-!
The extension checker adapts jonradoff’s generic proof in pull request 165298
of lefttosolve2/open-math-agents, commit 063a05a2a6bfd5af343b7a5bc7135e0815209407.
The witness encoding and table assembly below are specific to the larger instances.

# Kernel-checked extension certificates for `R(K₃, G) ≤ 2n - 1`

`BBHFinite.covers` (in the R2 reduction) turns lists `A k` of maximal triangle-free graphs into the
Ramsey bound: every triangle-free graph on `N` vertices has the target `G` in its complement. It asks,
for every listed parent `p` on `k` vertices and every subset `s` of its vertices, for one of four
witnesses. The checker below visits the subsets by a depth-first search on the bits of `s`. Two
pruning rules close whole subtrees (a vertex outside `s` with no neighbour in `s`; a non-adjacent pair
with no common neighbour); otherwise a certificate number, read by division, supplies an embedding of
`G` into the determined non-edges, or an isomorphism onto a listed child. Only the final checks are
trusted: the decoders need no proof. Loops use `Nat.rec` and the kernel's primitive operations
(`Nat.beq`, `Nat.blt`, shifts), so that `decide +kernel` stays cheap.
-/

namespace E1182Large

open SimpleGraph

/- ### Primitive Boolean operations -/

/-- Bit `n` of `m`. -/
def tb (m n : ℕ) : Bool := Nat.beq ((m >>> n) % 2) 1

theorem tb_eq (m n : ℕ) : tb m n = m.testBit n := by
  unfold tb
  rw [Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  by_cases h : m / 2 ^ n % 2 = 1
  · rw [h]; simp
  · have hb : Nat.beq (m / 2 ^ n % 2) 1 = false := by
      cases hb : Nat.beq (m / 2 ^ n % 2) 1
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h
    rw [hb]; simp [h]

/-- Equality of Booleans. -/
def bEq (a b : Bool) : Bool := cond a b (!b)

theorem bEq_iff (a b : Bool) : bEq a b = true ↔ a = b := by
  cases a <;> cases b <;> decide

/- ### Loops -/

/-- `allBelow p n` is `p 0 && … && p (n - 1)`. -/
noncomputable def allBelow (p : ℕ → Bool) (n : ℕ) : Bool := Nat.rec true (fun m acc => acc && p m) n

theorem allBelow_iff (p : ℕ → Bool) (n : ℕ) : allBelow p n = true ↔ ∀ k < n, p k = true := by
  induction n with
  | zero => exact ⟨fun _ k hk => absurd hk (Nat.not_lt_zero k), fun _ => rfl⟩
  | succ n ih =>
    show (allBelow p n && p n) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ k hk
      by_cases hkn : k < n
      · exact h1 k hkn
      · have hk' : k = n := by omega
        rw [hk']
        exact h2
    · intro h
      exact ⟨fun k hk => h k (by omega), h n (by omega)⟩

/-- `anyBelow p n`: some `k < n` has `p k`. -/
noncomputable def anyBelow (p : ℕ → Bool) (n : ℕ) : Bool := Nat.rec false (fun m acc => acc || p m) n

theorem anyBelow_iff (p : ℕ → Bool) (n : ℕ) : anyBelow p n = true ↔ ∃ k < n, p k = true := by
  induction n with
  | zero => exact ⟨fun h => Bool.noConfusion h, fun ⟨k, hk, _⟩ => absurd hk (Nat.not_lt_zero k)⟩
  | succ n ih =>
    show (anyBelow p n || p n) = true ↔ _
    rw [Bool.or_eq_true, ih]
    constructor
    · rintro (⟨k, hk, h⟩ | h)
      · exact ⟨k, by omega, h⟩
      · exact ⟨n, by omega, h⟩
    · rintro ⟨k, hk, h⟩
      by_cases hkn : k < n
      · exact Or.inl ⟨k, hkn, h⟩
      · have hk' : k = n := by omega
        rw [hk'] at h
        exact Or.inr h

/-- Every element of a list satisfies `p`. -/
noncomputable def allL {α : Type} (p : α → Bool) (l : List α) : Bool :=
  List.rec true (fun a _ acc => p a && acc) l

theorem allL_iff {α : Type} (p : α → Bool) (l : List α) : allL p l = true ↔ ∀ a ∈ l, p a = true := by
  induction l with
  | nil => exact ⟨fun _ a ha => absurd ha (List.not_mem_nil), fun _ => rfl⟩
  | cons x xs ih =>
    show (p x && allL p xs) = true ↔ _
    rw [Bool.and_eq_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ a ha
      rcases List.mem_cons.mp ha with rfl | ha
      · exact h1
      · exact h2 a ha
    · intro h
      exact ⟨h x List.mem_cons_self, fun a ha => h a (List.mem_cons_of_mem _ ha)⟩

/- ### Graph encodings -/

/-- The edge relation of the triangular encoding used by `BBHFinite.covers`. -/
def edgeP (p i j : ℕ) : Prop := i ≠ j ∧ p.testBit (max i j * (max i j - 1) / 2 + min i j) = true

/-- Its Boolean form. -/
def eb (p i j : ℕ) : Bool := !(Nat.beq i j) && tb p (max i j * (max i j - 1) / 2 + min i j)

theorem eb_iff (p i j : ℕ) : eb p i j = true ↔ edgeP p i j := by
  unfold eb edgeP
  rw [tb_eq, Bool.and_eq_true, Bool.not_eq_true']
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨fun e => ?_, h2⟩
    rw [e] at h1
    simp at h1
  · rintro ⟨h1, h2⟩
    refine ⟨?_, h2⟩
    cases hb : Nat.beq i j
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h1

theorem edgeP_comm (p i j : ℕ) : edgeP p i j ↔ edgeP p j i := by
  unfold edgeP
  rw [max_comm, min_comm]
  exact and_congr ne_comm Iff.rfl

/-- Row `v` of a rows matrix for a graph on `k` vertices. -/
def rowv (M k v : ℕ) : ℕ := (M >>> (v * k)) % 2 ^ k

/-- The rows matrix `M` describes the graph `p` on `k` vertices. -/
noncomputable def rowsOK (p k M : ℕ) : Bool :=
  allBelow (fun v => allBelow (fun u => bEq (tb (rowv M k v) u) (eb p v u)) k) k

theorem rowv_testBit {p k M : ℕ} (hM : rowsOK p k M = true) {v : ℕ} (hv : v < k) (u : ℕ) :
    (rowv M k v).testBit u = (decide (u < k) && eb p v u) := by
  by_cases hu : u < k
  · have h := (allBelow_iff _ _).1 ((allBelow_iff _ _).1 hM v hv) u hu
    rw [bEq_iff, tb_eq] at h
    rw [h]
    simp [hu]
  · unfold rowv
    rw [Nat.testBit_mod_two_pow]
    simp [hu]

theorem rowv_adj {p k M : ℕ} (hM : rowsOK p k M = true) {v u : ℕ} (hv : v < k) :
    (rowv M k v).testBit u = true ↔ u < k ∧ edgeP p v u := by
  rw [rowv_testBit hM hv u, Bool.and_eq_true, decide_eq_true_eq, eb_iff]

theorem testBit_false_of_lt {x i u : ℕ} (hx : x < 2 ^ i) (hu : i ≤ u) : x.testBit u = false :=
  Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hu))

/- ### The extended graph -/

/-- The graph `E` of `BBHFinite.covers`: vertex `0` is new and joined to `s`; old vertex `x` is
`x + 1`; old edges inside `s` are removed. -/
def EP (k p s : ℕ) (i j : Fin (k + 1)) : Prop :=
  if i.val = 0 then j.val ≠ 0 ∧ s.testBit (j.val - 1) = true else if j.val = 0 then s.testBit (i.val - 1) = true
  else edgeP p (i.val - 1) (j.val - 1) ∧ ¬(s.testBit (i.val - 1) = true ∧ s.testBit (j.val - 1) = true)

/-- The four-way condition of `BBHFinite.covers` for one parent and one subset. -/
def Good (n : ℕ) (G : SimpleGraph (Fin n)) (A : ℕ → List ℕ) (k p s : ℕ) : Prop :=
  (∃ v : Fin k, ¬ s.testBit v.val = true ∧ ∀ u : Fin k, s.testBit u.val = true → ¬ edgeP p u.val v.val) ∨
  (∃ x y : Fin (k + 1), x ≠ y ∧ ¬ EP k p s x y ∧ ∀ z, ¬ (EP k p s x z ∧ EP k p s y z)) ∨
  (∃ f : Fin n ↪ Fin (k + 1), ∀ x y, G.Adj x y → ¬ EP k p s (f x) (f y)) ∨
  ∃ b ∈ A (k + 1), ∃ f : Fin (k + 1) ≃ Fin (k + 1), ∀ x y, EP k p s x y ↔ edgeP b (f x).val (f y).val

theorem EP_congr {k p s t : ℕ} (hst : ∀ u < k, s.testBit u = t.testBit u) (x y : Fin (k + 1)) :
    EP k p s x y ↔ EP k p t x y := by
  have hx := x.isLt
  have hy := y.isLt
  unfold EP
  by_cases h0 : x.val = 0
  · simp only [h0, if_true]
    by_cases hy0 : y.val = 0
    · simp [hy0]
    · rw [hst (y.val - 1) (by omega)]
  · simp only [h0, if_false]
    by_cases hy0 : y.val = 0
    · simp only [hy0, if_true]
      rw [hst (x.val - 1) (by omega)]
    · simp only [hy0, if_false]
      rw [hst (x.val - 1) (by omega), hst (y.val - 1) (by omega)]

theorem EP_symm {k p s : ℕ} (x y : Fin (k + 1)) : EP k p s x y ↔ EP k p s y x := by
  unfold EP
  by_cases hx : x.val = 0
  · by_cases hy : y.val = 0
    · rw [if_pos hx, if_pos hy]
      exact ⟨fun h => absurd hy h.1, fun h => absurd hx h.1⟩
    · rw [if_pos hx, if_neg hy, if_pos hx]
      exact ⟨fun h => h.2, fun h => ⟨hy, h⟩⟩
  · by_cases hy : y.val = 0
    · rw [if_neg hx, if_pos hy, if_pos hy]
      exact ⟨fun h => ⟨hx, h⟩, fun h => h.2⟩
    · rw [if_neg hx, if_neg hy, if_neg hy, if_neg hx, edgeP_comm]
      exact and_congr Iff.rfl (not_congr and_comm)

/-- Row `x` of `E` as a bitmask over `0..k`. -/
def Erow (M k acc x : ℕ) : ℕ :=
  cond (Nat.beq x 0) (acc <<< 1)
    (((rowv M k (x - 1) ^^^ cond (tb acc (x - 1)) (rowv M k (x - 1) &&& acc) 0) <<< 1) |||
      cond (tb acc (x - 1)) 1 0)

theorem Erow_testBit {p k M : ℕ} (hM : rowsOK p k M = true) (acc : ℕ) (x y : Fin (k + 1)) :
    (Erow M k acc x.val).testBit y.val = true ↔ EP k p acc x y := by
  have hx := x.isLt
  have hy := y.isLt
  unfold Erow EP
  simp only [tb_eq]
  by_cases h0 : x.val = 0
  · have hb : Nat.beq x.val 0 = true := by rw [h0]; rfl
    rw [hb, cond_true, if_pos h0, Nat.testBit_shiftLeft]
    by_cases hy0 : y.val = 0
    · simp [hy0]
    · simp only [Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨_, h⟩; exact ⟨hy0, h⟩
      · rintro ⟨_, h⟩; exact ⟨by omega, h⟩
  · have hb : Nat.beq x.val 0 = false := by
      cases hb : Nat.beq x.val 0
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true hb) h0
    rw [hb, cond_false, if_neg h0]
    by_cases hy0 : y.val = 0
    · rw [if_pos hy0, hy0, Nat.testBit_or, Nat.testBit_shiftLeft]
      cases ha : acc.testBit (x.val - 1) <;> simp
    · rw [if_neg hy0, Nat.testBit_or, Nat.testBit_shiftLeft]
      have hc : (cond (acc.testBit (x.val - 1)) 1 0 : ℕ).testBit y.val = false := by
        cases acc.testBit (x.val - 1)
        · exact Nat.zero_testBit _
        · exact Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow hy0)
      rw [hc, Bool.or_false]
      have he : edgeP p (x.val - 1) (y.val - 1) ↔ (rowv M k (x.val - 1)).testBit (y.val - 1) = true := by
        rw [rowv_adj hM (show x.val - 1 < k by omega)]
        exact ⟨fun h => ⟨by omega, h⟩, fun h => h.2⟩
      rw [he]
      have hy1 : y.val ≥ 1 := by omega
      simp only [hy1, decide_true, Bool.true_and, Nat.testBit_xor]
      cases ha : acc.testBit (x.val - 1) <;> cases hr : (rowv M k (x.val - 1)).testBit (y.val - 1) <;>
        cases hb : acc.testBit (y.val - 1) <;> simp [Nat.testBit_and, ha, hr, hb]

/- ### Pruning rules -/

/-- A decided vertex outside `s` whose neighbours are all decided outside `s`. -/
noncomputable def prune1 (M k i acc : ℕ) : Bool :=
  anyBelow (fun v => !tb acc v && Nat.blt (rowv M k v) (2 ^ i) && Nat.beq (rowv M k v &&& acc) 0) i

theorem prune1_sound {p k M i acc : ℕ} (hM : rowsOK p k M = true) (hik : i ≤ k)
    (h : prune1 M k i acc = true) (s : ℕ) (hs : ∀ u < i, s.testBit u = acc.testBit u) :
    ∃ v : Fin k, ¬ s.testBit v.val = true ∧ ∀ u : Fin k, s.testBit u.val = true → ¬ edgeP p u.val v.val := by
  obtain ⟨v, hv, hc⟩ := (anyBelow_iff _ _).1 h
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.beq_eq, tb_eq] at hc
  obtain ⟨⟨hacc, hlt⟩, hzero⟩ := hc
  refine ⟨⟨v, by omega⟩, ?_, ?_⟩
  · rw [hs v hv, hacc]
    simp
  · intro u hu he
    have hrow : (rowv M k v).testBit u.val = true := (rowv_adj hM (by omega)).2 ⟨u.isLt, (edgeP_comm _ _ _).1 he⟩
    have hui : u.val < i := by
      by_contra hui
      rw [testBit_false_of_lt hlt (by omega)] at hrow
      exact Bool.noConfusion hrow
    have hand : (rowv M k v &&& acc).testBit u.val = false := by rw [hzero]; simp
    rw [Nat.testBit_and, hrow, Bool.true_and] at hand
    rw [hs u.val hui, hand] at hu
    exact Bool.noConfusion hu

/-- A decided pair, `x` in `s` and `y` outside, not adjacent, whose common neighbours are all
decided inside `s`: they have no common neighbour in `E`. -/
noncomputable def prune2 (M k i acc : ℕ) : Bool :=
  anyBelow (fun x => tb acc x && anyBelow (fun y => !tb acc y && !tb (rowv M k x) y &&
    Nat.blt (rowv M k x &&& rowv M k y) (2 ^ i) &&
    Nat.beq ((rowv M k x &&& rowv M k y) &&& acc) (rowv M k x &&& rowv M k y)) i) i

theorem prune2_sound {p k M i acc : ℕ} (hM : rowsOK p k M = true) (hik : i ≤ k)
    (h : prune2 M k i acc = true) (s : ℕ) (hs : ∀ u < i, s.testBit u = acc.testBit u) :
    ∃ x y : Fin (k + 1), x ≠ y ∧ ¬ EP k p s x y ∧ ∀ z, ¬ (EP k p s x z ∧ EP k p s y z) := by
  obtain ⟨x, hx, hc⟩ := (anyBelow_iff _ _).1 h
  rw [Bool.and_eq_true, tb_eq] at hc
  obtain ⟨hxs, hc⟩ := hc
  obtain ⟨y, hy, hc⟩ := (anyBelow_iff _ _).1 hc
  simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.beq_eq, tb_eq] at hc
  obtain ⟨⟨⟨hys, hxy⟩, hlt⟩, hsub⟩ := hc
  have sx : s.testBit x = true := by rw [hs x hx]; exact hxs
  have sy : s.testBit y = false := by rw [hs y hy]; exact hys
  refine ⟨⟨x + 1, by omega⟩, ⟨y + 1, by omega⟩, ?_, ?_, ?_⟩
  · intro he
    have : x = y := by simpa using he
    rw [this] at sx
    rw [sx] at sy
    exact Bool.noConfusion sy
  · unfold EP
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
    rintro ⟨he, _⟩
    have := (rowv_adj hM (by omega)).2 ⟨by omega, he⟩
    rw [hxy] at this
    exact Bool.noConfusion this
  · intro z
    rintro ⟨h1, h2⟩
    unfold EP at h1 h2
    simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel] at h1 h2
    by_cases hz : z.val = 0
    · simp only [hz, if_true] at h2
      rw [sy] at h2
      exact Bool.noConfusion h2
    · simp only [hz, if_false] at h1 h2
      have hzk := z.isLt
      have bx := (rowv_adj hM (by omega)).2 ⟨by omega, h1.1⟩
      have by' := (rowv_adj hM (by omega)).2 ⟨by omega, h2.1⟩
      have hb : (rowv M k x &&& rowv M k y).testBit (z.val - 1) = true := by
        rw [Nat.testBit_and, bx, by']; rfl
      have hzi : z.val - 1 < i := by
        by_contra hzi
        rw [testBit_false_of_lt hlt (by omega)] at hb
        exact Bool.noConfusion hb
      have hacc : acc.testBit (z.val - 1) = true := by
        have := hb
        rw [← hsub, Nat.testBit_and, Bool.and_eq_true] at this
        exact this.2
      exact h1.2 ⟨sx, by rw [hs _ hzi]; exact hacc⟩

/-- Verify one specified obstruction to maximality. The lower five bits give the excluded
vertex; the upper five give the selected vertex, with 31 marking a domination obstruction. -/
def pruneAt (M k i acc w : ℕ) : Bool :=
  let y := w % 32
  let x := w / 32
  Nat.blt y i && !tb acc y &&
    (if x = 31 then Nat.blt (rowv M k y) (2 ^ i) && Nat.beq (rowv M k y &&& acc) 0
     else Nat.blt x i && tb acc x && !tb (rowv M k x) y &&
       Nat.blt (rowv M k x &&& rowv M k y) (2 ^ i) &&
       Nat.beq ((rowv M k x &&& rowv M k y) &&& acc) (rowv M k x &&& rowv M k y))

theorem pruneAt_sound {M k i acc w : ℕ} (h : pruneAt M k i acc w = true) :
    prune1 M k i acc = true ∨ prune2 M k i acc = true := by
  by_cases hx : w / 32 = 31
  · simp only [pruneAt, if_pos hx, Bool.and_eq_true, Nat.blt_eq] at h
    exact Or.inl ((anyBelow_iff _ _).2 ⟨w % 32, h.1.1, by
      simpa only [Bool.and_eq_true, Nat.blt_eq] using And.intro (And.intro h.1.2 h.2.1) h.2.2⟩)
  · simp only [pruneAt, if_neg hx, Bool.and_eq_true, Nat.blt_eq] at h
    apply Or.inr
    apply (anyBelow_iff _ _).2
    refine ⟨w / 32, h.2.1.1.1.1, ?_⟩
    rw [Bool.and_eq_true]
    refine ⟨h.2.1.1.1.2, ?_⟩
    apply (anyBelow_iff _ _).2
    refine ⟨w % 32, h.1.1, ?_⟩
    simp only [Bool.and_eq_true, Nat.blt_eq]
    exact ⟨⟨⟨h.1.2, h.2.1.1.2⟩, h.2.1.2⟩, h.2.2⟩

/- ### Packed fields and decoding (the decoders are untrusted: their output is checked) -/

/-- Field `x` (5 bits) of a packed number. -/
def fld (F x : ℕ) : ℕ := (F >>> (5 * x)) % 32

/-- The fields `x, x + 1, …, x + fuel - 1` are pairwise distinct and avoid `seen`. -/
noncomputable def freshAux (F fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => true)
    (fun _ rec x seen => !tb seen (fld F x) && rec (x + 1) (seen ||| 2 ^ fld F x)) fuel

theorem freshAux_sound (F : ℕ) : ∀ fuel x seen, freshAux F fuel x seen = true →
    (∀ a, x ≤ a → a < x + fuel → seen.testBit (fld F a) = false) ∧
    (∀ a b, x ≤ a → a < b → b < x + fuel → fld F a ≠ fld F b) := by
  intro fuel
  induction fuel with
  | zero => intro x seen _; exact ⟨fun a h1 h2 => by omega, fun a b h1 h2 h3 => by omega⟩
  | succ fuel ih =>
    intro x seen h
    change (!tb seen (fld F x) && freshAux F fuel (x + 1) (seen ||| 2 ^ fld F x)) = true at h
    rw [Bool.and_eq_true, Bool.not_eq_true', tb_eq] at h
    obtain ⟨h0, h1⟩ := h
    obtain ⟨ihs, ihd⟩ := ih (x + 1) _ h1
    have rest : ∀ a, x + 1 ≤ a → a < x + 1 + fuel →
        seen.testBit (fld F a) = false ∧ fld F a ≠ fld F x := by
      intro a ha1 ha2
      have h2 := ihs a ha1 ha2
      rw [Nat.testBit_or, Nat.testBit_two_pow] at h2
      have hs1 : seen.testBit (fld F a) = false := by
        cases hh : seen.testBit (fld F a)
        · rfl
        · rw [hh, Bool.true_or] at h2; exact absurd h2 (by decide)
      have hs2 : fld F a ≠ fld F x := by
        intro e
        rw [e] at h2
        simp at h2
      exact ⟨hs1, hs2⟩
    refine ⟨fun a ha1 ha2 => ?_, fun a b ha hab hb => ?_⟩
    · rcases Nat.eq_or_lt_of_le ha1 with rfl | ha1
      · exact h0
      · exact (rest a (by omega) (by omega)).1
    · rcases Nat.eq_or_lt_of_le ha with rfl | ha
      · exact fun e => (rest b (by omega) (by omega)).2 e.symm
      · exact ihd a b (by omega) hab (by omega)

/- ### Embeddings into determined non-edges -/

/-- Target adjacency read from its mask (set bits are non-edges). -/
def gadj (mG n a b : ℕ) : Bool := !(mG.testBit (min a b * n + max a b))

/-- The pair `X, Y` of `E` is a non-edge for every subset that agrees with `acc` below `i`. -/
def detNon (M k i acc X Y : ℕ) : Bool :=
  cond (Nat.beq X 0) (!Nat.beq Y 0 && Nat.blt (Y - 1) i && !tb acc (Y - 1))
    (cond (Nat.beq Y 0) (Nat.blt (X - 1) i && !tb acc (X - 1))
      (!tb (rowv M k (X - 1)) (Y - 1) ||
        (Nat.blt (X - 1) i && Nat.blt (Y - 1) i && tb acc (X - 1) && tb acc (Y - 1))))

theorem beq_zero_false {x : ℕ} (h : x ≠ 0) : Nat.beq x 0 = false := by
  cases hb : Nat.beq x 0
  · rfl
  · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem detNon_sound {p k M i acc : ℕ} (hM : rowsOK p k M = true) (s : ℕ)
    (hs : ∀ u < i, s.testBit u = acc.testBit u) (X Y : Fin (k + 1))
    (h : detNon M k i acc X.val Y.val = true) : ¬ EP k p s X Y := by
  have hX := X.isLt
  have hY := Y.isLt
  unfold detNon at h
  unfold EP
  by_cases h0 : X.val = 0
  · rw [h0] at h
    simp only [show Nat.beq 0 0 = true from rfl, cond_true, Bool.and_eq_true, Bool.not_eq_true',
      Nat.blt_eq, tb_eq] at h
    rw [if_pos h0]
    rintro ⟨_, hb⟩
    rw [hs _ h.1.2, h.2] at hb
    exact Bool.noConfusion hb
  · rw [beq_zero_false h0, cond_false] at h
    rw [if_neg h0]
    by_cases hy0 : Y.val = 0
    · rw [hy0] at h
      simp only [show Nat.beq 0 0 = true from rfl, cond_true, Bool.and_eq_true, Bool.not_eq_true',
        Nat.blt_eq, tb_eq] at h
      rw [if_pos hy0, hs _ h.1, h.2]
      simp
    · rw [beq_zero_false hy0, cond_false] at h
      simp only [Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_true, Nat.blt_eq, tb_eq] at h
      rw [if_neg hy0]
      rintro ⟨he, hn⟩
      rcases h with h | ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩
      · have := (rowv_adj hM (by omega)).2 ⟨by omega, he⟩
        rw [h] at this
        exact Bool.noConfusion this
      · exact hn ⟨by rw [hs _ h1]; exact h3, by rw [hs _ h2]; exact h4⟩

theorem fin_min_val {n : ℕ} (x y : Fin n) : (min x y).val = min x.val y.val := by
  rcases le_total x y with h | h
  · rw [min_eq_left h, min_eq_left (Fin.le_iff_val_le_val.mp h)]
  · rw [min_eq_right h, min_eq_right (Fin.le_iff_val_le_val.mp h)]

theorem fin_max_val {n : ℕ} (x y : Fin n) : (max x y).val = max x.val y.val := by
  rcases le_total x y with h | h
  · rw [max_eq_right h, max_eq_right (Fin.le_iff_val_le_val.mp h)]
  · rw [max_eq_left h, max_eq_left (Fin.le_iff_val_le_val.mp h)]

/-- The target of the reduction: `i ~ j` unless the bit of the pair is set in the mask. -/
def gr (mG n : ℕ) : SimpleGraph (Fin n) where
  Adj := fun i j => i ≠ j ∧ mG.testBit ((min i j).val * n + (max i j).val) = false
  symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
  loopless := ⟨by simp⟩

/-- The edge list `ge` contains every edge `a < b` of the target. -/
def edgesListed (mG n : ℕ) (ge : List (ℕ × ℕ)) : Prop :=
  ∀ a b, a < b → b < n → gadj mG n a b = true → (a, b) ∈ ge

/-- Membership of a pair, with primitive comparisons. -/
noncomputable def memPair (a b : ℕ) (l : List (ℕ × ℕ)) : Bool :=
  List.rec false (fun q _ acc => (Nat.beq q.1 a && Nat.beq q.2 b) || acc) l

theorem memPair_sound (a b : ℕ) (l : List (ℕ × ℕ)) : memPair a b l = true → (a, b) ∈ l := by
  induction l with
  | nil => intro h; exact Bool.noConfusion h
  | cons q qs ih =>
    intro h
    change ((Nat.beq q.1 a && Nat.beq q.2 b) || memPair a b qs) = true at h
    rw [Bool.or_eq_true, Bool.and_eq_true, Nat.beq_eq, Nat.beq_eq] at h
    rcases h with ⟨h1, h2⟩ | h
    · exact List.mem_cons.mpr (Or.inl (Prod.ext h1.symm h2.symm))
    · exact List.mem_cons_of_mem _ (ih h)

/-- Checked once per target: the edge list is complete. -/
noncomputable def edgesOK (mG n : ℕ) (ge : List (ℕ × ℕ)) : Bool :=
  allBelow (fun b => allBelow (fun a => !gadj mG n a b || memPair a b ge) b) n

theorem edgesOK_sound {mG n : ℕ} {ge : List (ℕ × ℕ)} (h : edgesOK mG n ge = true) : edgesListed mG n ge := by
  intro a b hab hb hg
  have := (allBelow_iff _ _).1 ((allBelow_iff _ _).1 h b hb) a hab
  rw [hg, Bool.not_true, Bool.false_or] at this
  exact memPair_sound a b ge this

/-- The packed map is injective into `0..k` and sends every listed target edge to a determined non-edge. -/
noncomputable def embOK (n k M i acc F : ℕ) (ge : List (ℕ × ℕ)) : Bool :=
  allBelow (fun a => Nat.blt (fld F a) (k + 1)) n && freshAux F n 0 0 &&
  allL (fun q => detNon M k i acc (fld F q.1) (fld F q.2)) ge

theorem embOK_sound {p k M i acc n mG F : ℕ} {ge : List (ℕ × ℕ)} (hge : edgesListed mG n ge)
    (hM : rowsOK p k M = true) (h : embOK n k M i acc F ge = true) (s : ℕ)
    (hs : ∀ u < i, s.testBit u = acc.testBit u) :
    ∃ f : Fin n ↪ Fin (k + 1), ∀ x y, (gr mG n).Adj x y → ¬ EP k p s (f x) (f y) := by
  unfold embOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, allBelow_iff, allL_iff] at h
  obtain ⟨⟨hle, hfresh⟩, hedge⟩ := h
  have dist := (freshAux_sound F n 0 0 hfresh).2
  let f : Fin n → Fin (k + 1) := fun a => ⟨fld F a.val, by have := hle a.val a.isLt; simpa using this⟩
  have inj : Function.Injective f := by
    intro a b hab
    have hv : fld F a.val = fld F b.val := congrArg Fin.val hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact dist a.val b.val (Nat.zero_le _) h (by omega) hv
    · exact dist b.val a.val (Nat.zero_le _) h (by omega) hv.symm
  have edge : ∀ x y : Fin n, x < y → (gr mG n).Adj x y → ¬ EP k p s (f x) (f y) := by
    intro x y hxy hadj
    have hg : gadj mG n x.val y.val = true := by
      unfold gadj
      have := hadj.2
      rw [fin_min_val, fin_max_val] at this
      rw [this]; rfl
    exact detNon_sound hM s hs (f x) (f y) (hedge (x.val, y.val) (hge x.val y.val hxy y.isLt hg))
  refine ⟨⟨f, inj⟩, fun x y hxy => ?_⟩
  rcases lt_or_gt_of_ne hxy.1 with h | h
  · exact edge x y h hxy
  · rw [EP_symm]
    exact edge y x h hxy.symm

/- ### Isomorphisms to listed children -/

/-- The image of the row `r` under the packed map `P`, over positions below `m`. -/
noncomputable def permRow (P r m : ℕ) : ℕ :=
  Nat.rec 0 (fun y acc => acc ||| cond (tb r y) (2 ^ fld P y) 0) m

theorem permRow_testBit (P r t : ℕ) : ∀ m, (permRow P r m).testBit t = true ↔
    ∃ y < m, r.testBit y = true ∧ fld P y = t := by
  intro m
  induction m with
  | zero => exact ⟨fun h => by simp [permRow] at h, fun ⟨y, hy, _⟩ => absurd hy (Nat.not_lt_zero y)⟩
  | succ m ih =>
    change (permRow P r m ||| cond (tb r m) (2 ^ fld P m) 0).testBit t = true ↔ _
    rw [Nat.testBit_or, Bool.or_eq_true, ih, tb_eq]
    constructor
    · rintro (⟨y, hy, h⟩ | h)
      · exact ⟨y, by omega, h⟩
      · cases hr : r.testBit m
        · rw [hr] at h; simp at h
        · rw [hr, cond_true, Nat.testBit_two_pow] at h
          exact ⟨m, by omega, hr, of_decide_eq_true h⟩
    · rintro ⟨y, hy, hr, hf⟩
      by_cases hym : y < m
      · exact Or.inl ⟨y, hym, hr, hf⟩
      · have : y = m := by omega
        subst this
        right
        rw [hr, cond_true, Nat.testBit_two_pow, hf]
        simp

/-- The decoded permutation maps `E` onto the child with rows matrix `MB`. -/
noncomputable def isoOK (M k acc MB c : ℕ) : Bool :=
  allBelow (fun x => Nat.blt (fld c x) (k + 1)) (k + 1) &&
  freshAux c (k + 1) 0 0 &&
  allBelow (fun x => Nat.beq (permRow c (Erow M k acc x) (k + 1))
    (rowv MB (k + 1) (fld c x))) (k + 1)

theorem isoOK_sound {p k M acc b MB c : ℕ} (hM : rowsOK p k M = true) (hB : rowsOK b (k + 1) MB = true)
    (h : isoOK M k acc MB c = true) (s : ℕ) (hs : ∀ u < k, s.testBit u = acc.testBit u) :
    ∃ f : Fin (k + 1) ≃ Fin (k + 1), ∀ x y, EP k p s x y ↔ edgeP b (f x).val (f y).val := by
  unfold isoOK at h
  set P := c
  rw [Bool.and_eq_true, Bool.and_eq_true, allBelow_iff, allBelow_iff] at h
  obtain ⟨⟨hle, hfresh⟩, hrow⟩ := h
  have dist := (freshAux_sound P (k + 1) 0 0 hfresh).2
  let f : Fin (k + 1) → Fin (k + 1) := fun a => ⟨fld P a.val, by have := hle a.val a.isLt; simpa using this⟩
  have inj : Function.Injective f := by
    intro a b hab
    have hv : fld P a.val = fld P b.val := congrArg Fin.val hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact dist a.val b.val (Nat.zero_le _) h (by omega) hv
    · exact dist b.val a.val (Nat.zero_le _) h (by omega) hv.symm
  refine ⟨Equiv.ofBijective f (Finite.injective_iff_bijective.mp inj), fun x y => ?_⟩
  show EP k p s x y ↔ edgeP b (fld P x.val) (fld P y.val)
  have hr := hrow x.val x.isLt
  rw [Nat.beq_eq] at hr
  have hy' : fld P y.val < k + 1 := (f y).isLt
  rw [EP_congr hs x y, ← Erow_testBit hM acc x y, ← eb_iff,
    show eb b (fld P x.val) (fld P y.val) = (rowv MB (k + 1) (fld P x.val)).testBit (fld P y.val) by
      rw [rowv_testBit hB (f x).isLt, decide_eq_true hy', Bool.true_and],
    ← hr, permRow_testBit]
  constructor
  · intro hb
    exact ⟨y.val, y.isLt, hb, rfl⟩
  · rintro ⟨z, hz, hb, hzf⟩
    have : (⟨z, hz⟩ : Fin (k + 1)) = y := inj (Fin.ext hzf)
    rw [← this]
    exact hb

/- ### The search -/

/-- One node of the depth-first search over the bits of `s`: node `(i, acc)` stands for every subset
that agrees with `acc` below `i`. A ternary flag read from the certificate says: `0` a pruning rule
closes the node, `1` an embedding closes it, `2` branch (at a leaf: an isomorphism onto a listed
child). Returns the unread part of the certificate. -/
noncomputable def dfsStep (n k M : ℕ) (ge : List (ℕ × ℕ)) (nxt : List (ℕ × ℕ))
    (rec : ℕ → ℕ → ℕ → Option ℕ) (i acc X : ℕ) : Option ℕ :=
  cond (Nat.beq (X % 3) 0)
    (cond (pruneAt M k i acc ((X / 3) % 1024)) (some (X / 3 / 1024)) none)
    (cond (Nat.beq (X % 3) 1)
      (cond (embOK n k M i acc ((X / 3) % (32 ^ n)) ge)
        (some ((X / 3) / (32 ^ n))) none)
      (cond (Nat.beq i k)
        (cond (Nat.blt ((X / 3) % nxt.length) nxt.length &&
            isoOK M k acc (nxt.getD ((X / 3) % nxt.length) (0, 0)).2
              (((X / 3) / nxt.length) % (32 ^ (k + 1))))
          (some (((X / 3) / nxt.length) / (32 ^ (k + 1)))) none)
        (match rec (i + 1) (acc ||| 2 ^ i) (X / 3) with
          | none => none
          | some Y => rec (i + 1) acc Y)))

/-- The search with `fuel` levels. -/
noncomputable def dfs (n k M : ℕ) (ge : List (ℕ × ℕ)) (nxt : List (ℕ × ℕ)) (fuel : ℕ) :
    ℕ → ℕ → ℕ → Option ℕ :=
  Nat.rec (fun _ _ _ => none) (fun _ rec => dfsStep n k M ge nxt rec) fuel

theorem dfs_sound {n mG k p M : ℕ} {ge : List (ℕ × ℕ)} (hge : edgesListed mG n ge)
    {nxt : List (ℕ × ℕ)} {A : ℕ → List ℕ} (hM : rowsOK p k M = true)
    (hnxt : ∀ q ∈ nxt, rowsOK q.1 (k + 1) q.2 = true) (hA : A (k + 1) = nxt.map Prod.fst) :
    ∀ fuel i acc X Y, dfs n k M ge nxt fuel i acc X = some Y → i ≤ k →
      (∀ u, i ≤ u → acc.testBit u = false) →
      ∀ s, (∀ u < i, s.testBit u = acc.testBit u) → Good n (gr mG n) A k p s := by
  intro fuel
  induction fuel with
  | zero =>
    intro i acc X Y h
    change (none : Option ℕ) = some Y at h
    cases h
  | succ fuel ih =>
    intro i acc X Y h hik hacc s hs
    change dfsStep n k M ge nxt (dfs n k M ge nxt fuel) i acc X = some Y at h
    unfold dfsStep at h
    cases f0 : Nat.beq (X % 3) 0
    · rw [f0, cond_false] at h
      cases f1 : Nat.beq (X % 3) 1
      · rw [f1, cond_false] at h
        cases hl : Nat.beq i k
        · rw [hl, cond_false] at h
          have hik' : i < k := by
            have : i ≠ k := fun e => by rw [e] at hl; simp at hl
            omega
          cases h1 : dfs n k M ge nxt fuel (i + 1) (acc ||| 2 ^ i) (X / 3) with
          | none => rw [h1] at h; simp at h
          | some Z =>
            rw [h1] at h
            by_cases hsi : s.testBit i = true
            · refine ih (i + 1) (acc ||| 2 ^ i) (X / 3) Z h1 hik' ?_ s ?_
              · intro u hu
                rw [Nat.testBit_or, hacc u (by omega), Nat.testBit_two_pow]
                simp
                omega
              · intro u hu
                rw [Nat.testBit_or, Nat.testBit_two_pow]
                by_cases hui : u = i
                · subst hui; simp [hsi]
                · rw [hs u (by omega)]
                  simp
                  omega
            · refine ih (i + 1) acc Z Y h hik' (fun u hu => hacc u (by omega)) s ?_
              intro u hu
              by_cases hui : u = i
              · subst hui
                rw [hacc u le_rfl]
                simpa using hsi
              · exact hs u (by omega)
        · rw [hl, cond_true] at h
          have hik' : i = k := Nat.eq_of_beq_eq_true hl
          subst hik'
          cases hc : (Nat.blt ((X / 3) % nxt.length) nxt.length &&
              isoOK M i acc (nxt.getD ((X / 3) % nxt.length) (0, 0)).2
                (((X / 3) / nxt.length) % (32 ^ (i + 1))))
          · rw [hc, cond_false] at h; simp at h
          · rw [Bool.and_eq_true, Nat.blt_eq] at hc
            obtain ⟨hlt, hiso⟩ := hc
            set q := nxt.getD ((X / 3) % nxt.length) (0, 0) with hq
            have qmem : q ∈ nxt := by
              rw [hq, List.getD_eq_getElem _ _ hlt]
              exact List.getElem_mem hlt
            obtain ⟨f, hf'⟩ := isoOK_sound hM (hnxt q qmem) hiso s hs
            refine Or.inr (Or.inr (Or.inr ⟨q.1, ?_, f, hf'⟩))
            rw [hA]
            exact List.mem_map.mpr ⟨q, qmem, rfl⟩
      · rw [f1, cond_true] at h
        cases he : embOK n k M i acc ((X / 3) % (32 ^ n)) ge
        · rw [he, cond_false] at h; simp at h
        · exact Or.inr (Or.inr (Or.inl (embOK_sound hge hM he s hs)))
    · rw [f0, cond_true] at h
      cases hp : pruneAt M k i acc ((X / 3) % 1024)
      · rw [hp, cond_false] at h; simp at h
      · rcases pruneAt_sound hp with hp | hp
        · exact Or.inl (prune1_sound hM hik hp s hs)
        · exact Or.inr (Or.inl (prune2_sound hM hik hp s hs))


/-- One parent, its children and one certificate for each fixed low-order prefix. -/
noncomputable def checkedParent (n k : ℕ) (ge : List (ℕ × ℕ)) (p : ℕ × ℕ)
    (next : List (ℕ × ℕ)) (d : ℕ) (xs : List ℕ) : Bool :=
  rowsOK p.1 k p.2 && Nat.ble d k &&
    allBelow (fun t => (dfs n k p.2 ge next (k + 1) d t (xs.getD t 0)).isSome) (2 ^ d)

def parentCovered (n k : ℕ) (ge : List (ℕ × ℕ)) (next : List (ℕ × ℕ)) (p : ℕ × ℕ) : Prop :=
  ∃ d xs, checkedParent n k ge p next d xs = true

theorem universal {n mG N : ℕ} (ge : List (ℕ × ℕ)) (L : ℕ → List (ℕ × ℕ))
    (hge : edgesOK mG n ge = true) (h0 : L 0 = [(0, 0)]) (hN : L N = [])
    (checked : ∀ k < N, ∀ q ∈ L k, parentCovered n k ge (L (k + 1)) q) :
    ∀ H : SimpleGraph (Fin N), H.CliqueFree 3 → gr mG n ⊑ Hᶜ := by
  have hr : ∀ k ≤ N, ∀ q ∈ L k, rowsOK q.1 k q.2 = true := by
    intro k hk q hq
    rcases lt_or_eq_of_le hk with hk | rfl
    · obtain ⟨d,xs,h⟩ := checked k hk q hq
      simp only [checkedParent, Bool.and_eq_true] at h
      exact h.1.1
    · rw [hN] at hq; simp at hq
  let A := fun k => (L k).map Prod.fst
  apply BBHFinite.covers (gr mG n) N
  refine ⟨A, ?_, ?_, ?_⟩
  · show 0 ∈ (L 0).map Prod.fst
    rw [h0]; simp
  · show (L N).map Prod.fst = []
    rw [hN]; rfl
  · intro k hk p hp s
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨d,xs,h⟩ := checked k hk q hq
    simp only [checkedParent, Bool.and_eq_true, Nat.ble_eq] at h
    obtain ⟨⟨hrow,hdk⟩,hf⟩ := h
    have ht := (allBelow_iff _ _).1 hf (s.val % 2 ^ d) (Nat.mod_lt _ (Nat.two_pow_pos _))
    obtain ⟨Y,hY⟩ := Option.isSome_iff_exists.mp ht
    exact dfs_sound (A := A) (edgesOK_sound hge) hrow (fun z hz => hr (k+1) hk z hz)
      rfl (k+1) d _ _ Y hY hdk
      (fun u hu => by rw [Nat.testBit_mod_two_pow]; simp [show ¬ u < d by omega]) s.val
      (fun u hu => by rw [Nat.testBit_mod_two_pow]; simp [hu])

end E1182Large

/-! A Boolean subcube represents every neighborhood that includes one bit set
and avoids another. Its complete truth table is built by doubling a bit vector
once per vertex. Every embedding and obstruction therefore needs just one
graph check across all its neighborhoods. -/

namespace Erdos1182Cubes
open E1182Large SimpleGraph

def cube (pos neg : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 =>
    let prior := cube pos neg k
    (if pos.testBit k then 0 else prior % (2 ^ (2 ^ k))) |||
      (if neg.testBit k then 0 else prior <<< (2 ^ k))

def Fits (k pos neg s : ℕ) : Prop :=
  (∀ v < k, pos.testBit v = true → s.testBit v = true) ∧
    (∀ v < k, neg.testBit v = true → s.testBit v = false)

theorem cube_sound (pos neg : ℕ) : ∀ k s, s < 2 ^ k →
    (cube pos neg k).testBit s = true → Fits k pos neg s := by
  intro k
  induction k with
  | zero => intro s _ _; simp [Fits]
  | succ k ih =>
    intro s hs h
    rw [cube, Nat.testBit_or, Bool.or_eq_true] at h
    rcases h with h | h
    · cases hp : pos.testBit k <;> simp [hp, Nat.testBit_mod_two_pow] at h
      obtain ⟨hs0,hold⟩ := h
      obtain ⟨hl,hr⟩ := ih s hs0 hold
      constructor
      · intro v hv hpos
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
        · exact hl _ hv hpos
        · simp_all
      · intro v hv hneg
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
        · exact hr _ hv hneg
        · exact Nat.testBit_lt_two_pow hs0
    · cases hn : neg.testBit k <;> simp [hn, Nat.testBit_shiftLeft] at h
      obtain ⟨hk,hold⟩ := h
      have lt : s - 2 ^ k < 2 ^ k := by rw [pow_succ] at hs; omega
      obtain ⟨hl,hr⟩ := ih _ lt hold
      have eq : s = 2 ^ k + (s - 2 ^ k) := by omega
      constructor
      · intro v hv hpos
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
        · rw [eq, Nat.testBit_two_pow_add_gt hv]; exact hl _ hv hpos
        · exact Nat.testBit_of_two_pow_le_and_two_pow_add_one_gt hk (by simpa using hs)
      · intro v hv hneg
        rcases Nat.lt_succ_iff_lt_or_eq.mp hv with hv | rfl
        · rw [eq, Nat.testBit_two_pow_add_gt hv]; exact hr _ hv hneg
        · simp_all

def detCube (M k pos neg X Y : ℕ) : Bool :=
  if X = 0 then Y != 0 && tb neg (Y-1)
  else if Y = 0 then tb neg (X-1)
  else !tb (rowv M k (X-1)) (Y-1) || (tb pos (X-1) && tb pos (Y-1))

theorem detCube_sound {p k M pos neg s : ℕ} (hM : rowsOK p k M = true)
    (hf : Fits k pos neg s) (X Y : Fin (k+1))
    (h : detCube M k pos neg X.val Y.val = true) : ¬ EP k p s X Y := by
  have hx := X.isLt
  have hy := Y.isLt
  unfold detCube at h
  unfold EP
  by_cases h0 : X.val = 0
  · rw [if_pos h0] at h ⊢
    simp only [Bool.and_eq_true, bne_iff_ne, tb_eq] at h
    rintro ⟨_,hs⟩
    have := hf.2 _ (by omega) h.2
    simp_all
  · rw [if_neg h0] at h ⊢
    by_cases hy0 : Y.val = 0
    · rw [if_pos hy0] at h ⊢
      rw [tb_eq] at h
      rw [hf.2 _ (by omega) h]
      decide
    · rw [if_neg hy0] at h ⊢
      simp only [Bool.or_eq_true, Bool.and_eq_true, Bool.not_eq_true', tb_eq] at h
      rintro ⟨he,hn⟩
      rcases h with he0 | ⟨h1,h2⟩
      · have := (rowv_adj hM (by omega)).2 ⟨by omega, he⟩
        simp_all
      · exact hn ⟨hf.1 _ (by omega) h1, hf.1 _ (by omega) h2⟩

noncomputable def embedOK (n k M pos neg F : ℕ) (ge : List (ℕ × ℕ)) : Bool :=
  allBelow (fun a => Nat.blt (fld F a) (k+1)) n && freshAux F n 0 0 &&
    allL (fun q => detCube M k pos neg (fld F q.1) (fld F q.2)) ge

theorem embedOK_sound {p k M pos neg n mG F : ℕ} {ge : List (ℕ × ℕ)} (hge : edgesListed mG n ge)
    (hM : rowsOK p k M = true) (h : embedOK n k M pos neg F ge = true) (s : ℕ)
    (hs : Fits k pos neg s) :
    ∃ f : Fin n ↪ Fin (k + 1), ∀ x y, (gr mG n).Adj x y → ¬ EP k p s (f x) (f y) := by
  unfold embedOK at h
  rw [Bool.and_eq_true, Bool.and_eq_true, allBelow_iff, allL_iff] at h
  obtain ⟨⟨hle, hfresh⟩, hedge⟩ := h
  have dist := (freshAux_sound F n 0 0 hfresh).2
  let f : Fin n → Fin (k + 1) := fun a => ⟨fld F a.val, by have := hle a.val a.isLt; simpa using this⟩
  have inj : Function.Injective f := by
    intro a b hab
    have hv : fld F a.val = fld F b.val := congrArg Fin.val hab
    by_contra hne
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
    · exact dist a.val b.val (Nat.zero_le _) h (by omega) hv
    · exact dist b.val a.val (Nat.zero_le _) h (by omega) hv.symm
  have edge : ∀ x y : Fin n, x < y → (gr mG n).Adj x y → ¬ EP k p s (f x) (f y) := by
    intro x y hxy hadj
    have hg : gadj mG n x.val y.val = true := by
      unfold gadj
      have := hadj.2
      rw [fin_min_val, fin_max_val] at this
      rw [this]; rfl
    exact detCube_sound hM hs (f x) (f y) (hedge (x.val, y.val) (hge x.val y.val hxy y.isLt hg))
  refine ⟨⟨f, inj⟩, fun x y hxy => ?_⟩
  rcases lt_or_gt_of_ne hxy.1 with h | h
  · exact edge x y h hxy
  · rw [EP_symm]
    exact edge y x h hxy.symm


theorem dominated_sound {p k M s y : ℕ} (hM : rowsOK p k M = true) (hy : y < k)
    (hf : Fits k 0 ((2^y) ||| rowv M k y) s) :
    ∃ v : Fin k, ¬s.testBit v.val = true ∧ ∀ u : Fin k, s.testBit u.val = true → ¬edgeP p u.val v.val := by
  refine ⟨⟨y,hy⟩, ?_, ?_⟩
  · have := hf.2 y hy (by simp [Nat.testBit_or])
    simpa using this
  · intro u hu hadj
    have hr := (rowv_adj hM hy).2 ⟨u.isLt,(edgeP_comm _ _ _).1 hadj⟩
    have hzero := hf.2 _ u.isLt (by simp [Nat.testBit_or, hr])
    rw [hzero] at hu
    exact Bool.noConfusion hu

theorem separated_sound {p k M s x y : ℕ} (hM : rowsOK p k M = true)
    (hx : x < k) (hy : y < k) (hne : tb (rowv M k x) y = false)
    (hf : Fits k ((2^x) ||| (rowv M k x &&& rowv M k y)) (2^y) s) :
    ∃ a b, a ≠ b ∧ ¬EP k p s a b ∧ ∀ z, ¬(EP k p s a z ∧ EP k p s b z) := by
  have hp : prune2 M k k s = true := by
    apply (anyBelow_iff _ _).2
    refine ⟨x,hx,?_⟩
    rw [Bool.and_eq_true]
    refine ⟨?_, (anyBelow_iff _ _).2 ⟨y,hy,?_⟩⟩
    · rw [tb_eq]; exact hf.1 x hx (by simp [Nat.testBit_or])
    · simp only [Bool.and_eq_true, Bool.not_eq_true', Nat.blt_eq, Nat.beq_eq, hne,
        and_true, tb_eq]
      have hr : rowv M k x < 2^k := Nat.mod_lt _ (Nat.two_pow_pos _)
      have hlt : (rowv M k x &&& rowv M k y) < 2^k := lt_of_le_of_lt Nat.and_le_left hr
      refine ⟨⟨hf.2 y hy (by simp), hlt⟩, ?_⟩
      apply Nat.eq_of_testBit_eq
      intro v
      rw [Nat.testBit_and]
      cases hv : (rowv M k x &&& rowv M k y).testBit v with
      | false => simp
      | true =>
        have hvk : v < k := by
          by_contra h; rw [testBit_false_of_lt hlt (by omega)] at hv; contradiction
        simp [hf.1 v hvk (by simp [Nat.testBit_or,hv])]
  exact prune2_sound hM le_rfl hp s (fun _ _ => rfl)


inductive Witness where
  | dominated (y : ℕ)
  | separated (x y : ℕ)
  | embedding (pos neg F : ℕ)
  | child (s j F : ℕ)

noncomputable def support (n k M : ℕ) (ge next : List (ℕ × ℕ)) : Witness → ℕ
  | .dominated y =>
    if y < k then cube 0 (2^y ||| rowv M k y) k else 0
  | .separated x y =>
    if x < k ∧ y < k ∧ tb (rowv M k x) y = false then
      cube (2^x ||| (rowv M k x &&& rowv M k y)) (2^y) k else 0
  | .embedding pos neg F =>
    if embedOK n k M pos neg F ge then cube pos neg k else 0
  | .child s j F =>
    if j < next.length ∧ isoOK M k s (next.getD j (0,0)).2 F = true then 2^s else 0

theorem support_sound {n mG k p M s : ℕ} {ge next : List (ℕ × ℕ)} {A : ℕ → List ℕ}
    (hs : s < 2^k) (hM : rowsOK p k M = true) (hge : edgesListed mG n ge)
    (hn : ∀ q ∈ next, rowsOK q.1 (k+1) q.2 = true) (hA : A (k+1) = next.map Prod.fst)
    (w : Witness) (hw : (support n k M ge next w).testBit s = true) :
    Good n (gr mG n) A k p s := by
  cases w with
  | dominated y =>
    simp only [support] at hw
    split at hw
    next hy => exact Or.inl (dominated_sound hM hy (cube_sound _ _ _ _ hs hw))
    next => simp at hw
  | separated x y =>
    simp only [support] at hw
    split at hw
    next h => exact Or.inr (Or.inl (separated_sound hM h.1 h.2.1 h.2.2 (cube_sound _ _ _ _ hs hw)))
    next => simp at hw
  | embedding pos neg F =>
    simp only [support] at hw
    split at hw
    next h => exact Or.inr (Or.inr (Or.inl (embedOK_sound hge hM h s (cube_sound _ _ _ _ hs hw))))
    next => simp at hw
  | child r j F =>
    simp only [support] at hw
    split at hw
    next h =>
      simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hw
      subst r
      have hm : next.getD j (0,0) ∈ next := by
        rw [List.getD_eq_getElem _ _ h.1]; exact List.getElem_mem _
      obtain ⟨f,he⟩ := isoOK_sound hM (hn _ hm) h.2 s (fun _ _ => rfl)
      refine Or.inr (Or.inr (Or.inr ⟨_, ?_, f, he⟩))
      rw [hA]; exact List.mem_map.mpr ⟨_,hm,rfl⟩
    next => simp at hw

noncomputable def covered (n k M : ℕ) (ge next : List (ℕ × ℕ)) : List Witness → ℕ
  | [] => 0
  | w :: ws => support n k M ge next w ||| covered n k M ge next ws

theorem covered_sound {n mG k p M s : ℕ} {ge next : List (ℕ × ℕ)} {A : ℕ → List ℕ}
    (hs : s < 2^k) (hM : rowsOK p k M = true) (hge : edgesListed mG n ge)
    (hn : ∀ q ∈ next, rowsOK q.1 (k+1) q.2 = true) (hA : A (k+1) = next.map Prod.fst)
    (ws : List Witness) (h : (covered n k M ge next ws).testBit s = true) :
    Good n (gr mG n) A k p s := by
  induction ws with
  | nil => simp [covered] at h
  | cons w ws ih =>
    rw [covered, Nat.testBit_or, Bool.or_eq_true] at h
    exact h.elim (support_sound hs hM hge hn hA w) ih

def certified (n k : ℕ) (ge next : List (ℕ × ℕ)) (p : ℕ × ℕ) : Prop :=
  rowsOK p.1 k p.2 = true ∧ ∃ ws, covered n k p.2 ge next ws = 2^(2^k)-1

theorem universal {n mG N : ℕ} (ge : List (ℕ × ℕ)) (L : ℕ → List (ℕ × ℕ))
    (hge : edgesOK mG n ge = true) (h0 : L 0 = [(0,0)]) (hN : L N = [])
    (hcert : ∀ k < N, ∀ q ∈ L k, certified n k ge (L (k+1)) q) :
    ∀ H : SimpleGraph (Fin N), H.CliqueFree 3 → gr mG n ⊑ Hᶜ := by
  let A := fun k => (L k).map Prod.fst
  apply BBHFinite.covers (gr mG n) N
  refine ⟨A, ?_, ?_, ?_⟩
  · show 0 ∈ (L 0).map Prod.fst
    rw [h0]; simp
  · show (L N).map Prod.fst = []
    rw [hN]; rfl
  · intro k hk p hp s
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hrow, ws, eq⟩ := hcert k hk q hq
    apply covered_sound s.isLt hrow (edgesOK_sound hge) (A := A) (next := L (k+1)) _ rfl ws
    · rw [eq, Nat.testBit_two_pow_sub_one]; exact decide_eq_true s.isLt
    · intro a ha
      rcases lt_or_eq_of_le (show k + 1 ≤ N by omega) with lt | eq
      · exact (hcert _ lt a ha).1
      · rw [eq,hN] at ha; simp at ha

end Erdos1182Cubes

/-! Swapping two interchangeable old vertices transports all four extension witnesses.
Requiring the larger numbered vertex to be selected only after the smaller numbered
one removes symmetric neighborhoods by strong induction on their integer codes. -/

namespace Erdos1182Twins
open E1182Large Erdos1182Cubes SimpleGraph

theorem transport {n k p s t : ℕ} {G : SimpleGraph (Fin n)} {A : ℕ → List ℕ}
    (e : Fin k ≃ Fin k) (hs : ∀ v, t.testBit (e v).val = s.testBit v.val)
    (he : ∀ u v, edgeP p u.val v.val ↔ edgeP p (e u).val (e v).val) :
    Good n G A k p s → Good n G A k p t := by
  let f := (finSuccEquiv k).trans (e.optionCongr.trans (finSuccEquiv k).symm)
  have f0 : f 0 = 0 := (finSuccEquiv k).injective (by simp [f])
  have fs (v : Fin k) : f v.succ = (e v).succ := (finSuccEquiv k).injective (by simp [f])
  have hf (u v : Fin (k+1)) : EP k p s u v ↔ EP k p t (f u) (f v) := by
    revert v
    refine Fin.cases ?_ (fun i => ?_) u
    · intro v
      refine Fin.cases ?_ (fun j => ?_) v
      · simp [EP,f0]
      · simp [EP,f0,fs,hs]
    · intro v
      refine Fin.cases ?_ (fun j => ?_) v
      · simp [EP,f0,fs,hs]
      · simp only [EP,fs,Fin.val_succ,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,hs,← he]
  intro good
  rcases good with ⟨v,hv,hdom⟩ | ⟨a,b,hab,hn,hsep⟩ | ⟨g,hg⟩ | ⟨b,hb,g,hg⟩
  · refine Or.inl ⟨e v, by rwa [hs], ?_⟩
    intro u
    obtain ⟨w,rfl⟩ := e.surjective u
    rw [hs, ← he]
    exact hdom w
  · refine Or.inr (Or.inl ⟨f a,f b,f.injective.ne hab,fun h => hn ((hf a b).2 h),?_⟩)
    intro z
    obtain ⟨w,rfl⟩ := f.surjective z
    exact fun h => hsep w ⟨(hf a w).2 h.1,(hf b w).2 h.2⟩
  · exact Or.inr (Or.inr (Or.inl ⟨g.trans f.toEmbedding,
      fun a b h adj => hg a b h ((hf _ _).2 adj)⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨b,hb,f.symm.trans g,?_⟩))
    intro u v
    obtain ⟨x,rfl⟩ := f.surjective u
    obtain ⟨y,rfl⟩ := f.surjective v
    simpa using (hf x y).symm.trans (hg x y)

def sw (x y a : ℕ) : ℕ := if a = x then y else if a = y then x else a

noncomputable def swapOK (p k x y : ℕ) : Bool :=
  allBelow (fun a => allBelow (fun b => bEq (eb p a b) (eb p (sw x y a) (sw x y b))) k) k

theorem sw_val {k : ℕ} (x y u : Fin k) :
    (Equiv.swap x y u).val = sw x.val y.val u.val := by
  rw [Equiv.swap_apply_def]
  by_cases h : u = x
  · simp [h,sw]
  · by_cases h' : u = y
    · subst u; simp [h,sw,Fin.val_ne_of_ne h]
    · simp [h,h',sw,Fin.val_ne_of_ne h,Fin.val_ne_of_ne h']

theorem swap_sound {k p s x y n : ℕ} {G : SimpleGraph (Fin n)} {A : ℕ → List ℕ}
    (hxy : x < y) (hy : y < k) (ha : swapOK p k x y = true)
    (hfit : Fits k (2^y) (2^x) s)
    (ih : ∀ t < s, Good n G A k p t) : Good n G A k p s := by
  let a : Fin k := ⟨x,by omega⟩
  let b : Fin k := ⟨y,hy⟩
  let e := Equiv.swap a b
  let t := s ^^^ (2^x ||| 2^y)
  have hx : s.testBit x = false := hfit.2 x (by omega) (by simp)
  have hY : s.testBit y = true := hfit.1 y hy (by simp)
  have bits (j : ℕ) : t.testBit j = (s.testBit j ^^ (decide (x=j) || decide (y=j))) := by
    simp [t,Nat.testBit_xor,Nat.testBit_or,Nat.testBit_two_pow]
  have hlt : t < s := by
    refine Nat.lt_of_testBit y ?_ hY ?_
    · simp [bits,hY]
    · intro j hj
      simp [bits,show x ≠ j by omega,show y ≠ j by omega]
  apply transport e _ _ (ih t hlt)
  · intro v
    change s.testBit (Equiv.swap a b v).val = t.testBit v.val
    rw [sw_val,bits]
    change s.testBit (sw x y v.val) = _
    by_cases h : v.val = x
    · simp [h,sw,hx,hY,ne_of_gt hxy]
    · by_cases h' : v.val = y
      · simp [h',sw,hx,hY,ne_of_lt hxy,ne_of_gt hxy]
      · simp [sw,h,h',Ne.symm h,Ne.symm h']
  · intro u v
    change edgeP p u.val v.val ↔ edgeP p (Equiv.swap a b u).val (Equiv.swap a b v).val
    rw [sw_val,sw_val]
    change edgeP p u.val v.val ↔ edgeP p (sw x y u.val) (sw x y v.val)
    rw [← eb_iff,← eb_iff]
    have h := (allBelow_iff _ _).1 ((allBelow_iff _ _).1 ha u.val u.isLt) v.val v.isLt
    rw [bEq_iff] at h
    rw [h]

noncomputable def symmetries (p k : ℕ) : List (ℕ × ℕ) → ℕ
  | [] => 0
  | (x,y) :: rest => (if x < y ∧ y < k ∧ swapOK p k x y = true then cube (2^y) (2^x) k else 0) |||
      symmetries p k rest

theorem symmetries_sound {k p s n : ℕ} {G : SimpleGraph (Fin n)} {A : ℕ → List ℕ}
    (hs : s < 2^k) (ih : ∀ t < s, Good n G A k p t)
    (ls : List (ℕ × ℕ)) (h : (symmetries p k ls).testBit s = true) : Good n G A k p s := by
  induction ls with
  | nil => simp [symmetries] at h
  | cons pair rest hr =>
    obtain ⟨x,y⟩ := pair
    rw [symmetries,Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h | h
    · split at h
      next hc => exact swap_sound hc.1 hc.2.1 hc.2.2 (cube_sound _ _ _ _ hs h) ih
      next => simp at h
    · exact hr h

def certified (n k : ℕ) (ge next : List (ℕ × ℕ)) (q : ℕ × ℕ) : Prop :=
  rowsOK q.1 k q.2 = true ∧ ∃ twins ws,
    symmetries q.1 k twins ||| covered n k q.2 ge next ws = 2^(2^k)-1

theorem universal {n mG N : ℕ} (ge : List (ℕ × ℕ)) (L : ℕ → List (ℕ × ℕ))
    (hge : edgesOK mG n ge = true) (h0 : L 0 = [(0,0)]) (hN : L N = [])
    (hcert : ∀ k < N, ∀ q ∈ L k, certified n k ge (L (k+1)) q) :
    ∀ H : SimpleGraph (Fin N), H.CliqueFree 3 → gr mG n ⊑ Hᶜ := by
  let A := fun k => (L k).map Prod.fst
  apply BBHFinite.covers (gr mG n) N
  refine ⟨A, ?_, ?_, ?_⟩
  · show 0 ∈ (L 0).map Prod.fst
    rw [h0]; simp
  · show (L N).map Prod.fst = []
    rw [hN]; rfl
  · intro k hk p hp s
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hrow,tw,ws,eq⟩ := hcert k hk q hq
    have all (t : ℕ) : t < 2^k → Good n (gr mG n) A k q.1 t := by
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro ht
        have allBits : (symmetries q.1 k tw ||| covered n k q.2 ge (L (k+1)) ws).testBit t = true := by
          rw [eq,Nat.testBit_two_pow_sub_one]; exact decide_eq_true ht
        rw [Nat.testBit_or,Bool.or_eq_true] at allBits
        rcases allBits with h | h
        · exact symmetries_sound ht (fun l hl => ih l hl (by omega)) tw h
        · apply covered_sound ht hrow (edgesOK_sound hge) (A := A) (next := L (k+1)) _ rfl ws h
          intro a ha
          rcases lt_or_eq_of_le (show k+1 ≤ N by omega) with lt | eq
          · exact (hcert _ lt a ha).1
          · rw [eq,hN] at ha; simp at ha
    exact all s.val s.isLt

end Erdos1182Twins

/-! A packed adjacency matrix permits relabeling every row simultaneously.
Moving a column uses shifts and a mask. After all columns are moved, one
comparison per source vertex checks the corresponding row of the target. -/

namespace Erdos1182Columns
open E1182Large

noncomputable def packRows (m : ℕ) (row : ℕ → ℕ) (cnt : ℕ) : ℕ :=
  Nat.rec 0 (fun i acc => acc ||| ((row i % 2^m) <<< (i*m))) cnt

private theorem slot_lt {a b m c : ℕ} (hab : a < b) (hc : c < m) :
    a*m+c < b*m := by
  have h := Nat.mul_le_mul_right m hab
  rw [Nat.succ_mul] at h
  omega

theorem packRows_bit {m c : ℕ} (hc : c < m) (row : ℕ → ℕ) (a : ℕ) :
    ∀ cnt, (packRows m row cnt).testBit (a*m+c) =
      (decide (a < cnt) && (row a).testBit c) := by
  intro cnt
  induction cnt with
  | zero => simp [packRows]
  | succ i ih =>
    change (packRows m row i ||| ((row i % 2^m) <<< (i*m))).testBit _ = _
    rw [Nat.testBit_or,ih,Nat.testBit_shiftLeft,Nat.testBit_mod_two_pow]
    rcases lt_trichotomy a i with lt | rfl | gt
    · simp [lt,Nat.lt_succ_of_lt lt,show ¬i*m ≤ a*m+c by have := slot_lt lt hc; omega]
    · simp [hc]
    · have h := Nat.mul_le_mul_right m gt
      rw [Nat.succ_mul] at h
      simp [show ¬a < i by omega, show ¬a < i+1 by omega, show ¬a*m+c-i*m < m by omega]

noncomputable def firstColumn (m : ℕ) : ℕ := packRows m (fun _ => 1) m

theorem firstColumn_bit {m : ℕ} (hm : 0 < m) (j : ℕ) :
    (firstColumn m).testBit j = true ↔ j/m < m ∧ j%m = 0 := by
  have eq : j/m*m+j%m = j := Nat.div_add_mod' j m
  rw [firstColumn,← eq]
  rw [packRows_bit (Nat.mod_lt _ hm),eq,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_one_eq_true_iff_self_eq_zero]

theorem moveColumn_bit {m A a z u y : ℕ} (hm : 0 < m) (ha : a < m) (hz : z < m) (hu : u < m) :
    ((((A >>> y) &&& firstColumn m) <<< u).testBit (a*m+z) = true) ↔
      u = z ∧ A.testBit (a*m+y) = true := by
  simp only [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,
    Nat.testBit_and,Nat.testBit_shiftRight,firstColumn_bit hm]
  constructor
  · rintro ⟨hlo, hA, _, hmod⟩
    have eq : (a*m+z-u)/m*m+u = a*m+z := by
      have hd := Nat.div_add_mod' (a*m+z-u) m
      omega
    have he := congrArg (fun v => v % m) eq
    simp only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hu,Nat.mod_eq_of_lt hz] at he
    refine ⟨he, ?_⟩
    simpa [he,Nat.add_comm] using hA
  · rintro ⟨rfl,hA⟩
    simpa [hm,ha,Nat.add_comm] using hA

noncomputable def moveColumns (m P A cnt : ℕ) : ℕ :=
  Nat.rec 0 (fun y acc => acc ||| (((A >>> y) &&& firstColumn m) <<< fld P y)) cnt

theorem moveColumns_bit {m P A a z : ℕ} (hm : 0 < m) (ha : a < m) (hz : z < m) :
    ∀ cnt, (∀ y < cnt, fld P y < m) →
      ((moveColumns m P A cnt).testBit (a*m+z) = true ↔
        ∃ y < cnt, A.testBit (a*m+y) = true ∧ fld P y = z) := by
  intro cnt
  induction cnt with
  | zero => simp [moveColumns]
  | succ i ih =>
    intro h
    change (moveColumns m P A i ||| (((A >>> i) &&& firstColumn m) <<< fld P i)).testBit _ = true ↔ _
    rw [Nat.testBit_or,Bool.or_eq_true,ih (fun y hy => h y (by omega)),
      moveColumn_bit hm ha hz (h i (by omega))]
    constructor
    · rintro (⟨y,hy,he,hf⟩ | ⟨hf,he⟩)
      · exact ⟨y,by omega,he,hf⟩
      · exact ⟨i,by omega,he,hf⟩
    · rintro ⟨y,hy,he,hf⟩
      rcases Nat.lt_succ_iff_lt_or_eq.mp hy with lt | rfl
      · exact Or.inl ⟨y,lt,he,hf⟩
      · exact Or.inr ⟨hf,he⟩

noncomputable def fastIso (M k s MB F : ℕ) : Bool :=
  let m := k+1
  let original := packRows m (Erow M k s) m
  let moved := moveColumns m F original m
  allBelow (fun x => Nat.blt (fld F x) m) m && freshAux F m 0 0 &&
    allBelow (fun x => Nat.beq (rowv moved m x) (rowv MB m (fld F x))) m

theorem movedRow {M k s F x : ℕ} (hx : x < k+1) (hF : ∀ y < k+1, fld F y < k+1) :
    permRow F (Erow M k s x) (k+1) =
      rowv (moveColumns (k+1) F (packRows (k+1) (Erow M k s) (k+1)) (k+1)) (k+1) x := by
  apply Nat.eq_of_testBit_eq
  intro z
  apply Bool.eq_iff_iff.mpr
  rw [permRow_testBit,rowv,Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,Nat.testBit_shiftRight]
  constructor
  · rintro ⟨y,hy,hr,rfl⟩
    have hz := hF y hy
    refine ⟨hz,(moveColumns_bit (by omega) hx hz _ hF).2 ⟨y,hy,?_,rfl⟩⟩
    rw [packRows_bit hy,decide_eq_true hx,Bool.true_and]
    exact hr
  · rintro ⟨hz,hm⟩
    obtain ⟨y,hy,hr,hf⟩ := (moveColumns_bit (by omega) hx hz _ hF).1 hm
    rw [packRows_bit hy,decide_eq_true hx,Bool.true_and] at hr
    exact ⟨y,hy,hr,hf⟩

theorem fastIso_eq (M k s MB F : ℕ) : fastIso M k s MB F = isoOK M k s MB F := by
  apply Bool.eq_iff_iff.mpr
  simp only [fastIso,isoOK,Bool.and_eq_true,allBelow_iff,Nat.blt_eq,Nat.beq_eq]
  constructor
  · intro h
    exact ⟨h.1,fun x hx => (movedRow hx h.1.1).trans (h.2 x hx)⟩
  · intro h
    exact ⟨h.1,fun x hx => (movedRow hx h.1.1).symm.trans (h.2 x hx)⟩

end Erdos1182Columns

/-! A balanced index locates a certified child graph. Membership in its level
follows from the tree structure, independent of the numeric split labels.
Columns of a candidate child are relabeled simultaneously with bit masks. -/

namespace Erdos1182Quick
open E1182Large Erdos1182Cubes Erdos1182Columns SimpleGraph

inductive Tree where
  | empty
  | leaf (q : ℕ × ℕ)
  | branch (cut : ℕ) (left right : Tree)

def Tree.entries : Tree → List (ℕ × ℕ)
  | .empty => []
  | .leaf q => [q]
  | .branch _ l r => l.entries ++ r.entries

def Tree.lookup : Tree → ℕ → Option (ℕ × ℕ)
  | .empty, _ => none
  | .leaf q, _ => some q
  | .branch c l r, j => if j < c then l.lookup j else r.lookup (j-c)

theorem Tree.mem_of_lookup (T : Tree) (j : ℕ) {q : ℕ × ℕ} (h : T.lookup j = some q) :
    q ∈ T.entries := by
  induction T generalizing j with
  | empty => simp [lookup] at h
  | leaf a => simpa [lookup,entries] using (Option.some.inj h).symm
  | branch c l r hl hr =>
    rw [lookup] at h
    rw [entries,List.mem_append]
    split at h
    · exact Or.inl (hl _ h)
    · exact Or.inr (hr _ h)

def Tree.All (P : ℕ × ℕ → Prop) : Tree → Prop
  | .empty => True
  | .leaf q => P q
  | .branch _ l r => l.All P ∧ r.All P

theorem Tree.all_mem {P : ℕ × ℕ → Prop} (T : Tree) (h : T.All P) :
    ∀ q ∈ T.entries, P q := by
  induction T with
  | empty => simp [entries]
  | leaf a => simpa [entries,All] using h
  | branch c l r hl hr =>
    intro q hq
    exact (List.mem_append.mp hq).elim (hl h.1 q) (hr h.2 q)

noncomputable def supportFast (n k M : ℕ) (ge : List (ℕ × ℕ)) (T : Tree) : Witness → ℕ
  | .child s j F =>
    match T.lookup j with
    | none => 0
    | some q => if fastIso M k s q.2 F then 2^s else 0
  | w => Erdos1182Cubes.support n k M ge [] w

theorem supportFast_sound {n mG k p M s : ℕ} {ge : List (ℕ × ℕ)} {T : Tree} {A : ℕ → List ℕ}
    (hs : s < 2^k) (hM : rowsOK p k M = true) (hge : edgesListed mG n ge)
    (hn : ∀ q ∈ T.entries, rowsOK q.1 (k+1) q.2 = true) (hA : A (k+1) = T.entries.map Prod.fst)
    (w : Witness) (hw : (supportFast n k M ge T w).testBit s = true) :
    Good n (gr mG n) A k p s := by
  cases w with
  | dominated y => exact support_sound hs hM hge hn hA (.dominated y) hw
  | separated x y => exact support_sound hs hM hge hn hA (.separated x y) hw
  | embedding pos neg F => exact support_sound hs hM hge hn hA (.embedding pos neg F) hw
  | child r j F =>
    simp only [supportFast] at hw
    cases hlook : T.lookup j with
    | none => simp [hlook] at hw
    | some q =>
      rw [hlook] at hw
      change (if fastIso M k r q.2 F = true then 2^r else 0).testBit s = true at hw
      by_cases h : fastIso M k r q.2 F = true
      · rw [if_pos h] at hw
        simp only [Nat.testBit_two_pow, decide_eq_true_eq] at hw
        subst r
        have hm := T.mem_of_lookup _ hlook
        obtain ⟨f,he⟩ := isoOK_sound hM (hn q hm) ((fastIso_eq _ _ _ _ _).symm.trans h)
          s (fun _ _ => rfl)
        refine Or.inr (Or.inr (Or.inr ⟨q.1, ?_, f, he⟩))
        rw [hA]; exact List.mem_map.mpr ⟨_,hm,rfl⟩
      · simp [h] at hw

noncomputable def coveredFast (n k M : ℕ) (ge : List (ℕ × ℕ)) (T : Tree) : List Witness → ℕ
  | [] => 0
  | w :: ws => supportFast n k M ge T w ||| coveredFast n k M ge T ws

theorem coveredFast_sound {n mG k p M s : ℕ} {ge : List (ℕ × ℕ)} {T : Tree} {A : ℕ → List ℕ}
    (hs : s < 2^k) (hM : rowsOK p k M = true) (hge : edgesListed mG n ge)
    (hn : ∀ q ∈ T.entries, rowsOK q.1 (k+1) q.2 = true) (hA : A (k+1) = T.entries.map Prod.fst)
    (ws : List Witness) (h : (coveredFast n k M ge T ws).testBit s = true) :
    Good n (gr mG n) A k p s := by
  induction ws with
  | nil => simp [coveredFast] at h
  | cons w ws ih =>
    rw [coveredFast,Nat.testBit_or,Bool.or_eq_true] at h
    exact h.elim (supportFast_sound hs hM hge hn hA w) ih

def certified (n k : ℕ) (ge : List (ℕ × ℕ)) (T : Tree) (q : ℕ × ℕ) : Prop :=
  rowsOK q.1 k q.2 = true ∧ ∃ twins ws,
    Erdos1182Twins.symmetries q.1 k twins ||| coveredFast n k q.2 ge T ws = 2^(2^k)-1

theorem universal {n mG N : ℕ} (ge : List (ℕ × ℕ)) (L : ℕ → Tree)
    (hge : edgesOK mG n ge = true) (h0 : (L 0).entries = [(0,0)]) (hN : (L N).entries = [])
    (hcert : ∀ k < N, (L k).All (certified n k ge (L (k+1)))) :
    ∀ H : SimpleGraph (Fin N), H.CliqueFree 3 → gr mG n ⊑ Hᶜ := by
  let A := fun k => (L k).entries.map Prod.fst
  apply BBHFinite.covers (gr mG n) N
  refine ⟨A, ?_, ?_, ?_⟩
  · show 0 ∈ (L 0).entries.map Prod.fst
    rw [h0]; simp
  · show (L N).entries.map Prod.fst = []
    rw [hN]; rfl
  · intro k hk p hp s
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    obtain ⟨hrow,tw,ws,eq⟩ := (L k).all_mem (hcert k hk) q hq
    have all (t : ℕ) : t < 2^k → Good n (gr mG n) A k q.1 t := by
      induction t using Nat.strong_induction_on with
      | h t ih =>
        intro ht
        have allBits : (Erdos1182Twins.symmetries q.1 k tw ||| coveredFast n k q.2 ge (L (k+1)) ws).testBit t = true := by
          rw [eq,Nat.testBit_two_pow_sub_one]; exact decide_eq_true ht
        rw [Nat.testBit_or,Bool.or_eq_true] at allBits
        rcases allBits with h | h
        · exact Erdos1182Twins.symmetries_sound ht (fun l hl => ih l hl (by omega)) tw h
        · apply coveredFast_sound ht hrow (edgesOK_sound hge) (A := A) (T := L (k+1)) _ rfl ws h
          intro a ha
          rcases lt_or_eq_of_le (show k+1 ≤ N by omega) with lt | eq
          · exact ((L (k+1)).all_mem (hcert _ lt) a ha).1
          · rw [eq,hN] at ha; simp at ha
    exact all s.val s.isLt

end Erdos1182Quick
namespace Erdos1182TerminalNine
open E1182Large Erdos1182Cubes Erdos1182Quick SimpleGraph
def edges : List (ℕ × ℕ) := [(0, 3), (0, 5), (0, 6), (0, 7), (0, 8), (1, 4), (1, 5), (1, 6), (1, 7), (1, 8), (2, 4), (2, 6), (2, 7), (2, 8), (3, 5), (3, 6), (3, 7), (3, 8), (4, 5), (4, 6), (4, 7), (4, 8), (5, 7), (5, 8), (6, 7), (6, 8), (7, 8)]
abbrev level17 : Tree := .empty
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem edgeCheck : edgesOK 2251801971660822 9 edges = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_0 : Erdos1182Quick.certified 9 16 edges level17 (1318843439238699244352997527627302144,57444615611531029093413262361596598872265922372644761621151776394328923984416) :=
  ⟨by decide +kernel, [], [.separated 2 0,
.separated 0 2,
.separated 4 14,
.separated 7 2,
.separated 8 4,
.separated 0 8,
.separated 9 2,
.separated 12 5,
.separated 10 0,
.separated 1 5,
.separated 6 10,
.separated 11 1,
.separated 13 7,
.separated 3 8,
.separated 0 3,
.separated 12 13,
.separated 13 12,
.separated 14 7,
.separated 12 6,
.dominated 1,
.dominated 3,
.separated 13 1,
.separated 11 2,
.dominated 2,
.separated 0 13,
.separated 9 3,
.dominated 9,
.embedding 0 1247 1102905093191,
.separated 0 6,
.separated 12 2,
.separated 14 6,
.dominated 0,
.separated 8 1,
.separated 12 3,
.separated 5 9,
.embedding 0 11535 1102031827081,
.separated 13 4,
.separated 3 4,
.separated 10 2,
.embedding 0 32991 1101897670789,
.embedding 0 53880 6601873735914,
.embedding 0 43411 1101933258252,
.separated 8 0,
.separated 2 12,
.embedding 0 32516 11007339969987,
.embedding 0 31506 9910975174029,
.embedding 0 2271 1101897412741,
.separated 11 0,
.embedding 0 38508 3303071459851,
.separated 10 3,
.embedding 0 32017 9911007679885,
.separated 13 0,
.embedding 0 5357 3306186776934,
.separated 9 1,
.separated 5 2,
.embedding 0 8667 1104952106280,
.separated 15 1,
.embedding 0 32292 11009447664014,
.embedding 0 10455 1108172283269,
.embedding 359 0 2236776457446,
.embedding 0 32528 9910988739979,
.embedding 0 10934 2207955489900,
.embedding 0 8415 1101899511939,
.separated 15 4,
.embedding 0 11477 1108478465132,
.embedding 0 30504 11009381603694,
.embedding 0 9689 1105257242761,
.separated 15 5,
.embedding 0 10707 1105291844681,
.embedding 0 5868 3305354207370,
.embedding 0 9146 2204734267529,
.embedding 0 4846 3305114083655,
.embedding 0 479 1101898458213,
.embedding 0 9503 1102032868457], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_1 : Erdos1182Quick.certified 9 16 edges level17 (1287690319280806491066596463275649376,56087684264268411285064989894051423644598432111328567994800100413415509467600) :=
  ⟨by decide +kernel, [], [.separated 3 0,
.separated 0 3,
.separated 12 7,
.separated 9 3,
.separated 4 12,
.separated 10 9,
.separated 5 4,
.separated 8 10,
.separated 11 5,
.separated 2 8,
.separated 6 11,
.separated 1 2,
.separated 14 6,
.separated 15 1,
.separated 13 14,
.separated 0 15,
.separated 7 13,
.dominated 0,
.dominated 5,
.dominated 11,
.dominated 2,
.dominated 12,
.dominated 10,
.dominated 14,
.dominated 1,
.embedding 0 36367 1101999386979,
.embedding 0 29846 14308786804072,
.embedding 0 39093 6611566604389,
.embedding 0 27753 13210381392231,
.embedding 0 34695 3308243132770,
.embedding 0 29636 8812504757575,
.dominated 9,
.embedding 0 51825 6604632626666,
.embedding 0 27592 7711954022696,
.embedding 0 45490 5506229344713,
.embedding 273 0 2239125438764,
.embedding 0 39034 5510982251654,
.embedding 44 0 3339710873933,
.embedding 0 38159 2200402670948,
.embedding 0 29168 8801972856013,
.embedding 0 34635 4407754759522,
.embedding 0 22769 6610237228199,
.dominated 4,
.separated 10 12,
.embedding 546 0 2240198132044,
.separated 6 15,
.embedding 0 10188 9906820582628,
.embedding 0 22406 3310624409933,
.separated 14 0,
.embedding 0 54309 3333236962827,
.embedding 0 12105 4410103498028,
.separated 7 9,
.separated 10 11,
.embedding 0 46358 2209126760805,
.embedding 0 35419 4415630321733,
.embedding 0 26872 7702466465992,
.separated 12 10,
.embedding 0 52777 1110656401766,
.embedding 0 38959 1101873549731,
.embedding 0 37287 3316153328678,
.separated 13 1,
.separated 7 15,
.embedding 0 47344 5504478134540,
.separated 9 5,
.separated 4 8,
.separated 2 14,
.separated 5 9,
.separated 8 4,
.separated 11 10,
.separated 2 5,
.embedding 0 15642 2203760141707,
.embedding 0 22772 6606076480679,
.embedding 37888 549 3339717181933,
.separated 6 8,
.embedding 0 24101 1103142300075,
.embedding 0 50703 1102878096738,
.embedding 0 50085 3307169359366,
.embedding 0 41818 4405639719429,
.embedding 0 34079 2203428853089,
.embedding 0 31856 13208348241062,
.separated 1 11,
.separated 0 12,
.embedding 4353 0 3344074916329,
.embedding 0 25576 7707797264868,
.separated 11 1,
.embedding 0 23595 1112835330406,
.embedding 16392 3075 12131651453059,
.embedding 0 42255 2203428862305,
.embedding 0 34351 1102878087522,
.embedding 30960 0 6776796201421,
.embedding 0 33703 3316051642568,
.embedding 0 15630 2211314044044,
.embedding 0 23280 6605031057580,
.embedding 0 14578 5510725568711,
.embedding 34575 0 2236951606788,
.embedding 0 21031 3333274638818,
.embedding 36354 0 2245533251076], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_2 : Erdos1182Quick.certified 9 16 edges level17 (1287691166064733713166726773793331576,56087693484615011204963835170788257359498052637245427735494827368765100396760) :=
  ⟨by decide +kernel, [], [.embedding 8704 0 3344137929065,
.embedding 36 0 3342934196558,
.separated 12 2,
.separated 10 5,
.separated 6 9,
.separated 15 2,
.separated 4 10,
.separated 6 13,
.separated 11 6,
.separated 10 9,
.separated 0 11,
.separated 9 6,
.separated 3 14,
.separated 1 15,
.separated 15 3,
.separated 14 8,
.separated 11 1,
.separated 6 11,
.separated 0 15,
.separated 15 0,
.separated 6 12,
.separated 1 11,
.dominated 3,
.dominated 8,
.separated 11 0,
.embedding 0 61896 4406074884397,
.dominated 14,
.separated 13 2,
.dominated 7,
.separated 7 14,
.separated 14 7,
.separated 12 6,
.embedding 0 7920 5505454350540,
.separated 2 13,
.separated 10 4,
.embedding 0 57735 3299887036898,
.embedding 2177 0 2242345681228,
.dominated 12,
.embedding 2306 0 2243419423052,
.separated 15 1,
.separated 9 5,
.dominated 15,
.embedding 0 36466 5504078585355,
.embedding 0 27941 1111631573443,
.separated 13 6,
.embedding 0 41464 4404765276453,
.separated 8 14,
.separated 2 15,
.embedding 0 31176 4406074881324,
.embedding 0 53910 2202421181866,
.separated 14 3,
.embedding 0 52771 1101872512394,
.separated 10 2,
.separated 5 10,
.separated 1 9,
.embedding 0 35816 7701218734376,
.embedding 0 24198 2211116823011,
.embedding 0 30840 4411373361390,
.embedding 0 44152 6602912841963,
.embedding 0 34614 11012668597317,
.embedding 38913 0 2237018941933,
.embedding 0 7794 5509615093964,
.separated 9 10,
.embedding 27 0 5534271259018,
.embedding 0 59141 1103045832206,
.embedding 0 20118 2211108598083,
.separated 4 1,
.separated 12 3,
.separated 3 5,
.embedding 1280 519 3335355073035,
.embedding 0 23702 2211108598179,
.embedding 0 27687 1111728000486,
.embedding 0 12069 1106066747721,
.separated 0 8,
.separated 9 8,
.embedding 43 0 4439354589577,
.embedding 0 54918 2202523905549,
.embedding 0 49959 1109253396995,
.embedding 0 39514 5505154552234,
.embedding 0 37872 7702261019974,
.embedding 0 28421 1111639798243,
.embedding 0 26403 1111635757262,
.embedding 0 20261 1111631573315,
.embedding 43010 0 2237018941934,
.separated 11 3,
.separated 1 7,
.separated 4 7,
.separated 4 12,
.separated 5 13,
.embedding 0 43496 4405871522248,
.embedding 0 58149 1102944157130,
.embedding 0 34485 11012668596261,
.embedding 0 33530 5506360412388,
.embedding 0 27911 1103150687586,
.embedding 0 14712 4404932912581,
.embedding 12355 0 2236850056717,
.embedding 51716 0 3344137990505], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_3 : Erdos1182Quick.certified 9 16 edges level17 (1318843753660050843090577124499918976,57444619035423275249256351921667521955340086777201262773735779998755483302016) :=
  ⟨by decide +kernel, [], [.separated 1 0,
.separated 0 1,
.separated 2 11,
.separated 0 2,
.separated 9 5,
.separated 3 2,
.separated 8 0,
.separated 7 12,
.separated 12 5,
.separated 10 2,
.separated 11 7,
.separated 13 1,
.separated 4 11,
.separated 6 14,
.separated 2 1,
.separated 9 3,
.separated 14 4,
.separated 5 14,
.dominated 2,
.separated 13 2,
.separated 12 1,
.dominated 0,
.dominated 1,
.separated 11 3,
.separated 10 6,
.dominated 3,
.separated 14 0,
.embedding 0 32895 1101830560902,
.separated 8 3,
.separated 13 6,
.separated 0 3,
.separated 9 1,
.separated 11 2,
.embedding 0 8446 8798411667590,
.separated 10 0,
.separated 8 4,
.separated 1 13,
.embedding 0 4843 2205601406280,
.separated 12 3,
.embedding 0 2525 3304039259432,
.embedding 0 13966 2213087226123,
.embedding 0 1151 1101830270086,
.embedding 0 50517 1103241789673,
.embedding 0 7096 4411138417930,
.separated 8 2,
.embedding 0 14050 2213223541003,
.embedding 0 32528 9908841289131,
.embedding 0 9447 2206641625448,
.separated 10 1,
.embedding 0 11732 3311660377355,
.separated 15 3,
.embedding 0 18275 1110495962182,
.embedding 0 16511 1104953982083,
.separated 9 0,
.separated 0 8,
.embedding 511 0 2236776457446,
.dominated 15,
.embedding 0 18233 1109387619461,
.embedding 0 13542 2206984506571,
.embedding 0 13034 2205944287466,
.embedding 0 10716 3304382140649,
.embedding 0 18261 1109422221413,
.embedding 0 14022 2211116722627,
.embedding 0 13994 2210042949060,
.embedding 0 13895 2211307750634,
.embedding 0 13867 2210201535691,
.embedding 0 18191 1109253274755], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_4 : Erdos1182Quick.certified 9 16 edges level17 (1287691842033177487442260313080241400,56087700844752852652518981784995583120727321603575590996497408991478146416760) :=
  ⟨by decide +kernel, [], [.embedding 65 0 2244526522727,
.separated 12 0,
.separated 4 6,
.separated 13 0,
.separated 10 4,
.separated 9 6,
.separated 5 13,
.separated 15 0,
.separated 11 6,
.separated 10 9,
.separated 9 10,
.separated 2 14,
.separated 14 5,
.separated 2 11,
.separated 5 9,
.separated 11 3,
.separated 1 14,
.separated 3 7,
.separated 7 8,
.separated 14 2,
.separated 12 5,
.separated 10 12,
.separated 15 2,
.dominated 7,
.dominated 3,
.separated 3 15,
.dominated 14,
.separated 8 11,
.dominated 4,
.dominated 10,
.separated 7 10,
.embedding 0 52806 2202490351116,
.dominated 12,
.embedding 0 47528 4408186683660,
.separated 13 5,
.dominated 13,
.separated 8 7,
.separated 15 1,
.embedding 0 27797 3310817358085,
.separated 11 8,
.embedding 0 26352 5504380673294,
.separated 5 14,
.embedding 0 43399 1103043639810,
.embedding 0 31080 4404899429677,
.embedding 0 59512 4406038216908,
.separated 10 7,
.separated 6 11,
.embedding 0 23394 7698940145997,
.embedding 0 14211 1111633606978,
.separated 4 10,
.separated 0 15,
.embedding 0 35719 1101931229513,
.embedding 0 31144 4404901552558,
.embedding 0 23623 2212345908583,
.embedding 0 50160 6602748345672,
.separated 14 1,
.embedding 0 51527 2212448484391,
.separated 1 15,
.embedding 0 26261 3303949024712,
.embedding 390 0 2236882465290,
.embedding 0 41464 4403724040455,
.separated 2 1,
.embedding 1280 519 2236917088779,
.embedding 0 50838 3303981687307,
.embedding 0 42885 1108440791401,
.embedding 0 30840 4404899452334,
.embedding 0 57916 5504116462058,
.embedding 0 38787 1101937358346,
.embedding 0 8069 1111633595724,
.embedding 0 8006 2212251415843,
.separated 14 3,
.separated 13 4,
.separated 6 12,
.separated 4 13,
.embedding 0 44181 3299788468680,
.embedding 0 60423 3300114514284,
.embedding 0 52038 2206651098636,
.embedding 0 45496 4404767307269,
.embedding 0 39811 1109253333516,
.embedding 0 37368 4404729520649,
.embedding 0 34695 1101931228489,
.embedding 0 33532 5506393967812,
.embedding 0 28182 3310851926405,
.embedding 0 29112 4404967613613,
.embedding 0 15623 1102141826467,
.embedding 24611 0 2236816535054], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_5 : Erdos1182Quick.certified 9 16 edges level17 (172421132978818605135872583788412961,7509324905007082963991601937160718133597008422568779969265450624496296875010) :=
  ⟨by decide +kernel, [], [.separated 3 0,
.separated 10 1,
.separated 0 9,
.separated 1 2,
.separated 9 3,
.separated 2 10,
.separated 4 0,
.separated 5 1,
.separated 6 9,
.separated 7 10,
.separated 12 8,
.separated 8 1,
.separated 1 6,
.separated 15 11,
.separated 11 13,
.separated 10 5,
.separated 14 10,
.dominated 11,
.separated 4 11,
.separated 13 8,
.dominated 1,
.separated 3 7,
.separated 2 6,
.dominated 3,
.separated 10 4,
.dominated 6,
.dominated 4,
.separated 8 5,
.separated 14 11,
.embedding 0 10653 1102872721673,
.dominated 0,
.separated 0 6,
.embedding 0 509 1102872617190,
.separated 4 3,
.separated 2 7,
.separated 3 5,
.dominated 2,
.dominated 7,
.separated 7 8,
.separated 1 4,
.separated 9 7,
.separated 5 0,
.embedding 0 17658 2203693064422,
.separated 9 12,
.embedding 0 35181 1102873772265,
.dominated 5,
.embedding 0 33525 1103074173158,
.dominated 8,
.embedding 0 7574 2202686336265,
.embedding 0 19814 2202754493673,
.embedding 0 765 1103912773862,
.embedding 63 0 2236776457446,
.embedding 0 23642 2203693068525,
.embedding 0 43605 1103074177262,
.embedding 0 11161 1104282003721,
.embedding 0 35689 1104350161129,
.embedding 0 21930 2203694114061,
.embedding 0 41893 1103075222798,
.embedding 0 43609 1105425011020,
.embedding 0 23638 2204903050604,
.embedding 0 41897 1106432758058,
.embedding 0 21926 2205910797611,
.embedding 0 41829 1103075222766,
.embedding 0 21866 2203694114029,
.embedding 0 43669 1103074177294,
.embedding 0 23706 2203693068557,
.embedding 0 35245 1102873772297,
.embedding 0 10589 1102872721641,
.embedding 0 8953 1105090394247,
.embedding 0 5366 2204602053735,
.embedding 0 35445 1103074177254,
.embedding 0 33765 1103075222791,
.embedding 0 35061 1102973510022,
.embedding 0 2809 1104047055238,
.embedding 0 10461 1102872721671,
.embedding 0 8637 1102872623366], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_6 : Erdos1182Quick.certified 9 16 edges level17 (1318843468928410422455213092258226432,57444615935022004503401373323125239996305944220560728426404449576060077499456) :=
  ⟨by decide +kernel, [], [.separated 2 0,
.separated 0 2,
.separated 3 13,
.separated 0 3,
.separated 9 5,
.separated 8 3,
.separated 1 9,
.separated 11 0,
.separated 6 14,
.separated 3 1,
.separated 1 6,
.separated 10 1,
.separated 14 7,
.separated 2 14,
.separated 9 2,
.separated 12 4,
.separated 8 14,
.separated 12 0,
.separated 7 11,
.dominated 3,
.separated 14 8,
.separated 5 14,
.dominated 1,
.separated 13 3,
.dominated 0,
.dominated 8,
.separated 8 1,
.separated 10 3,
.separated 4 13,
.separated 13 9,
.dominated 2,
.dominated 10,
.separated 12 1,
.separated 10 2,
.separated 8 4,
.embedding 0 4287 1101932999811,
.separated 10 6,
.separated 9 1,
.separated 14 2,
.separated 13 7,
.separated 11 3,
.dominated 11,
.separated 9 13,
.separated 3 2,
.embedding 0 32528 9909914015115,
.dominated 9,
.separated 1 15,
.embedding 0 32292 11009187625350,
.separated 11 2,
.embedding 0 37683 1102100906185,
.embedding 0 20172 3310627563655,
.embedding 0 39321 1105287627017,
.embedding 0 39589 1106360320266,
.embedding 0 16137 9906477806987,
.separated 2 1,
.embedding 0 703 1101930899589,
.separated 15 2,
.embedding 0 31505 9909900383630,
.embedding 0 30482 9909901432174,
.embedding 0 32959 1101931223173,
.embedding 0 447 1101931947109,
.embedding 455 0 2236776457446,
.dominated 12,
.embedding 0 32024 9909709520261,
.embedding 0 38502 2205838393578,
.embedding 0 52428 3303340917003,
.embedding 0 35005 1102905356550,
.embedding 0 33463 1101931227333,
.embedding 0 33211 1101932274854,
.embedding 0 16138 9906478855532,
.embedding 0 38234 2204765700329,
.embedding 0 33918 2202416983270,
.embedding 0 37671 1101998244041,
.embedding 0 33183 1101932274851,
.embedding 0 5043 1105222606921,
.embedding 0 19117 3300120727754,
.embedding 0 18030 3301193388234], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_7 : Erdos1182Quick.certified 9 16 edges level17 (179561145417945451700646942714425536,7820296566830883847751508007879362016411023401653618075682514910116165210192) :=
  ⟨by decide +kernel, [], [.separated 1 0,
.separated 0 1,
.separated 2 4,
.separated 0 2,
.separated 12 5,
.separated 3 2,
.separated 6 5,
.separated 4 3,
.separated 14 5,
.separated 7 3,
.separated 8 4,
.separated 4 12,
.separated 13 4,
.separated 9 1,
.separated 3 1,
.separated 15 4,
.separated 5 15,
.dominated 4,
.separated 11 4,
.separated 10 5,
.separated 0 11,
.dominated 2,
.separated 2 10,
.separated 9 0,
.dominated 3,
.dominated 0,
.separated 0 8,
.separated 8 1,
.embedding 0 2959 1101931032713,
.separated 4 14,
.separated 7 2,
.dominated 1,
.embedding 0 22370 2205909756203,
.separated 9 4,
.embedding 0 44173 1103207345420,
.embedding 0 34471 1102936812872,
.separated 2 1,
.separated 3 10,
.separated 1 11,
.embedding 0 9643 1104010489128,
.separated 7 5,
.embedding 0 23118 2202688530572,
.separated 6 2,
.embedding 0 14808 4403859235116,
.separated 3 6,
.embedding 0 43937 1114896642248,
.separated 6 3,
.embedding 0 943 1101930997894,
.separated 0 3,
.embedding 0 50900 3314926562471,
.embedding 0 21488 7702160320813,
.separated 8 0,
.embedding 0 44047 1103207336300,
.embedding 0 43661 1103211538572,
.embedding 0 23882 2203829282219,
.separated 0 7,
.embedding 0 13784 4412288576679,
.embedding 0 24134 2202688432619,
.embedding 503 0 2236776457446,
.embedding 0 23394 2213333479623,
.embedding 0 49372 5600980766991,
.embedding 0 41893 1108443937059,
.embedding 0 23630 2202685385964,
.embedding 0 41763 6631707904334,
.embedding 0 44677 1103211407883,
.embedding 0 33703 1106057373000,
.embedding 0 44425 1104352257483,
.embedding 0 36391 1102199501126,
.embedding 0 11563 1102133440806,
.embedding 0 51727 3300114567500,
.embedding 0 33967 1102936805736,
.embedding 0 41897 1108410319172,
.embedding 0 9131 1106090862888], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_8 : Erdos1182Quick.certified 9 16 edges level17 (1287690601564075801183227566786582872,56087687337747171094623708353557233479522699175360240759093792965072970584280) :=
  ⟨by decide +kernel, [], [.embedding 8704 0 12144090785162,
.embedding 258 0 12131614828652,
.embedding 16512 0 12179555658120,
.separated 10 7,
.separated 6 14,
.separated 12 6,
.separated 15 0,
.separated 6 12,
.separated 10 8,
.embedding 16640 0 12145197001097,
.separated 7 10,
.separated 11 5,
.separated 9 10,
.separated 10 9,
.separated 2 15,
.separated 15 1,
.separated 11 3,
.separated 13 6,
.separated 6 13,
.separated 4 11,
.dominated 3,
.dominated 11,
.separated 0 15,
.separated 15 2,
.dominated 8,
.separated 11 4,
.embedding 21 0 2239124455818,
.dominated 12,
.dominated 7,
.separated 5 11,
.embedding 34880 0 13439461703885,
.separated 14 6,
.dominated 2,
.embedding 0 42885 9896950511978,
.separated 1 15,
.dominated 15,
.separated 3 11,
.embedding 0 38790 8798546179434,
.embedding 38 0 2240198197642,
.separated 8 10,
.embedding 0 44301 3299752750604,
.separated 15 6,
.embedding 0 22650 5510692046982,
.embedding 0 14712 4404932977836,
.embedding 11 0 3337561260425,
.separated 6 15,
.embedding 0 34455 2207657760099,
.embedding 0 6092 8806200617091,
.embedding 0 26663 13228883548258,
.separated 10 11,
.embedding 0 51075 10996461092201,
.dominated 1,
.separated 5 14,
.embedding 0 24210 2204769957196,
.separated 12 7,
.embedding 0 6098 8807274357922,
.embedding 0 20261 1111534046540,
.embedding 0 15756 3303207810348,
.embedding 145 0 2239129698636,
.separated 9 0,
.embedding 0 10209 9906819539137,
.embedding 0 52771 1101871427084,
.embedding 0 33703 17593537992802,
.separated 2 0,
.embedding 0 28449 1106333120844,
.separated 4 1,
.separated 0 5,
.embedding 548 0 3339716084044,
.embedding 0 59512 6601873768684,
.embedding 0 41464 4404765276453,
.separated 12 1,
.separated 3 12,
.embedding 0 51751 1101873548778,
.separated 0 1,
.separated 1 2,
.separated 12 3,
.separated 3 13,
.embedding 0 45404 4405677528521,
.embedding 0 24198 2211279513708,
.separated 5 0,
.separated 4 5,
.separated 14 9,
.embedding 0 53490 5505157700008,
.embedding 0 51832 5504240169482,
.embedding 0 34191 3307168338274,
.embedding 24600 0 5641883599308,
.embedding 0 23702 2211011071404,
.embedding 45059 0 2237121577419,
.separated 7 1,
.dominated 4,
.separated 2 13,
.separated 0 14,
.embedding 0 45292 4405678578088,
.embedding 3360 0 6641607459180,
.embedding 0 43303 1102947289545,
.embedding 0 5112 7701217457352,
.embedding 34833 0 2246615502309,
.embedding 0 20118 2211011071308,
.separated 8 0,
.separated 2 1,
.separated 0 2,
.separated 3 2,
.separated 2 3,
.embedding 3616 0 6642646630764,
.embedding 2816 0 13238678261062,
.embedding 0 49912 5504276905284,
.embedding 0 28421 1111802488940,
.embedding 0 28419 1111837058124,
.embedding 0 28195 1111535061484,
.embedding 0 27941 1111534046668,
.embedding 0 18311 12095972523113,
.embedding 34850 0 2246615502310,
.embedding 34852 0 3346093574598,
.embedding 0 12067 1111535061292,
.embedding 53249 0 2245734674858,
.embedding 57346 0 2245734674890], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_9 : Erdos1182Quick.certified 9 16 edges level17 (1287690982812995371122531307069464851,56087691489529177707292520629176800997408297144882829522654313123783320875270) :=
  ⟨by decide +kernel, [], [.embedding 1090 0 7768797359561,
.embedding 148 0 5602929025450,
.embedding 2088 0 6735694147943,
.embedding 4353 0 9934533572071,
.embedding 41472 0 15739280343244,
.embedding 16387 0 2238961958282,
.embedding 34048 0 12407594762477,
.embedding 2624 0 11236815679844,
.embedding 36896 0 14502329794892,
.embedding 648 0 8934913485287,
.embedding 1072 0 6770020330888,
.embedding 34820 0 13299742097741,
.separated 3 9,
.separated 9 15,
.separated 6 10,
.dominated 12,
.embedding 800 0 10104149125576,
.dominated 13,
.separated 2 1,
.separated 15 5,
.dominated 7,
.separated 0 14,
.dominated 14,
.dominated 11,
.dominated 6,
.separated 14 0,
.separated 4 1,
.separated 11 5,
.dominated 10,
.embedding 1664 0 11271141862789,
.embedding 112 0 6770018229642,
.embedding 42 0 4470166002089,
.dominated 3,
.dominated 4,
.separated 15 8,
.separated 12 9,
.separated 13 5,
.dominated 1,
.separated 5 9,
.dominated 2,
.separated 10 6,
.embedding 704 0 11236815675748,
.dominated 8,
.separated 7 4,
.separated 0 15,
.separated 0 9,
.separated 14 12,
.embedding 36865 0 14332714271051,
.embedding 769 0 9934533568999,
.embedding 2068 0 5602930078121,
.embedding 34880 0 13436208005387,
.dominated 15,
.separated 5 15,
.dominated 5,
.dominated 9,
.separated 8 15,
.separated 6 7,
.dominated 0,
.embedding 2180 0 8901561430473,
.embedding 1034 0 4470166007209,
.separated 13 12,
.embedding 74 0 4470164954538,
.separated 9 5,
.embedding 0 50285 7697760533862,
.embedding 56 0 6735694140775,
.separated 6 15,
.embedding 0 47506 2204870557996,
.separated 4 3,
.embedding 0 47654 2202653901133,
.embedding 0 19123 13195285970182,
.embedding 0 46412 3303307395371,
.embedding 0 37661 4403526895017,
.embedding 0 20057 1104221281605,
.separated 15 9,
.embedding 0 32292 12107627576646,
.separated 7 5,
.separated 13 8,
.separated 8 12,
.embedding 0 26081 7705555608769,
.embedding 0 41326 3306128150982,
.separated 12 8,
.embedding 0 51417 1105124143588,
.separated 14 13,
.embedding 0 31890 13208381795397,
.separated 5 0,
.embedding 0 49501 4405740441057,
.embedding 0 35510 2205644492168,
.separated 15 0,
.embedding 0 45846 2202422229418,
.embedding 0 23067 5508811884580,
.separated 4 7,
.separated 4 11,
.embedding 0 34537 1106096169322,
.embedding 0 13926 3305425542466,
.embedding 0 31820 12108836614244,
.separated 3 6,
.separated 11 4,
.embedding 0 43430 2205776622019,
.embedding 0 20193 1106469333224,
.separated 7 6,
.embedding 33920 0 12371056115948,
.separated 3 4,
.embedding 0 54044 4403525860778,
.embedding 0 22045 4409299209253,
.embedding 0 38508 3303042200935,
.separated 9 0,
.embedding 0 33753 17593566242983,
.embedding 0 12774 15395548607688,
.embedding 0 11491 6606041843751,
.separated 10 9,
.embedding 0 20121 1105262518596,
.embedding 0 27090 8806174530629,
.separated 7 11,
.embedding 0 14902 2210243450051,
.separated 11 10,
.embedding 0 41191 6604661982659,
.embedding 0 57801 7705315523041,
.embedding 0 39602 2204604315016,
.embedding 6153 0 4438155051436,
.embedding 0 37686 2202423269801,
.separated 6 2,
.separated 11 7,
.embedding 0 35569 1106130771338,
.embedding 0 34414 3305122564455,
.embedding 0 14156 3303311583465,
.embedding 0 26060 7706629349476,
.separated 4 15,
.embedding 0 40473 10996630831275,
.embedding 0 15250 2204874746121,
.embedding 0 19689 1107442503880,
.separated 14 8,
.embedding 0 11493 6605000608808,
.embedding 0 50393 1104082906597,
.embedding 4099 0 2238964053384,
.embedding 0 49563 5506292255201,
.embedding 21 0 3337401931111,
.embedding 578 0 7768797358537,
.embedding 644 0 8901561428425,
.embedding 0 11815 6608288875618,
.embedding 33794 0 12166978027853,
.separated 13 7,
.separated 4 9,
.separated 11 9,
.embedding 168 0 6735690998122,
.embedding 0 36529 1106132872584,
.embedding 0 36457 1106099319143,
.embedding 0 35762 2204602213770,
.embedding 0 18029 12095806848230,
.embedding 0 32265 12107661162817,
.embedding 0 22938 5507638595656,
.separated 2 8,
.separated 14 10,
.separated 2 12,
.embedding 0 39702 2204503650729,
.embedding 592 0 7869760547304,
.embedding 0 37710 3302906928554,
.embedding 0 34668 3303039051114,
.embedding 0 15142 2202661233990,
.embedding 0 19697 1108483740871,
.embedding 0 14770 2208062445737,
.embedding 0 13676 3306499283081,
.embedding 0 21852 4408093414503,
.embedding 798 0 3377066424645,
.separated 14 6,
.separated 8 7,
.separated 14 7,
.separated 14 11,
.separated 7 15,
.embedding 11 0 2238964044168,
.embedding 52 0 5602930071977,
.embedding 33808 0 12267941249356,
.separated 7 1,
.separated 8 3,
.separated 12 3,
.separated 8 4,
.separated 12 4,
.separated 14 4,
.separated 1 5,
.separated 1 8,
.separated 1 12,
.separated 3 15,
.embedding 259 0 2238961952138,
.embedding 261 0 3337398789482,
.embedding 0 45342 9897890036133,
.embedding 0 53593 4403660076513,
.embedding 4101 0 3337401939303,
.embedding 0 49401 1107204512228,
.embedding 0 38670 3302907981225,
.embedding 0 37782 2204502598058,
.embedding 7206 0 3374076871084,
.embedding 0 43698 2205642406282,
.embedding 0 42604 3305119431018,
.embedding 27873 0 6639323693516,
.embedding 0 35513 1105092678024,
.embedding 30028 0 4509020963277,
.embedding 0 34425 1104018937191,
.embedding 31122 0 5575280148941,
.embedding 0 13086 14295936350501,
.embedding 0 22297 4403798451521,
.embedding 0 15014 2205914964291,
.embedding 0 20025 1110764296325,
.embedding 0 13870 3309754028226,
.embedding 0 14742 2209103678632,
.embedding 0 17881 16494054616231,
.embedding 0 22931 5506597356617,
.embedding 0 13646 3308581750919,
.embedding 0 21837 4406010938473,
.embedding 621 0 4440035179846,
.embedding 691 0 5540588043590,
.embedding 486 0 3373948938536,
.embedding 34824 0 13333094187339,
.embedding 393 0 4438027118888], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_10 : Erdos1182Quick.certified 9 16 edges level17 (1318843907162808599475974688433312256,57444620706937500889318569603902138304567806926287749413898315204622947460736) :=
  ⟨by decide +kernel, [], [.embedding 33024 0 17628931499141,
.separated 0 8,
.separated 1 0,
.separated 9 7,
.separated 2 0,
.separated 3 9,
.separated 5 9,
.separated 10 2,
.embedding 0 32880 17770535452706,
.separated 11 3,
.separated 14 1,
.separated 6 13,
.separated 12 2,
.separated 0 14,
.separated 13 7,
.separated 12 0,
.separated 3 2,
.separated 10 1,
.separated 8 3,
.dominated 3,
.separated 14 5,
.separated 4 14,
.separated 12 9,
.dominated 1,
.separated 9 12,
.separated 7 6,
.dominated 0,
.separated 13 2,
.dominated 2,
.separated 11 0,
.separated 9 3,
.separated 9 1,
.separated 10 11,
.separated 1 2,
.separated 11 5,
.embedding 0 24323 9906378157548,
.separated 0 4,
.embedding 0 16140 9906447364555,
.embedding 0 383 1101897344133,
.separated 8 1,
.separated 13 3,
.separated 12 4,
.embedding 0 32640 11007244607916,
.separated 8 2,
.separated 0 3,
.separated 11 10,
.separated 1 3,
.separated 1 10,
.separated 0 15,
.embedding 0 32005 9907453016492,
.embedding 0 31497 9906380323213,
.embedding 0 39245 1103140143337,
.embedding 0 34702 2202584596745,
.separated 10 4,
.embedding 0 30470 9906445303149,
.embedding 0 28426 9906713727468,
.embedding 0 53527 1102098972841,
.embedding 0 51499 1102066467017,
.embedding 0 33119 1101897671844,
.embedding 0 33135 1101897671814,
.embedding 0 22897 1112578434278], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_11 : Erdos1182Quick.certified 9 16 edges level17 (505225093045159508025507432330429712,22004649124182672702266344722006461404169255544399479249591971814347133959200) :=
  ⟨by decide +kernel, [(12, 13), (14, 15)], [.embedding 4160 0 14502329786604,
.embedding 16388 0 16631564080233,
.embedding 4112 0 14369157483692,
.embedding 16512 0 16531670441225,
.embedding 520 0 4438093012488,
.separated 0 2,
.separated 5 3,
.separated 1 6,
.separated 1 0,
.separated 0 1,
.separated 2 0,
.dominated 2,
.separated 8 12,
.dominated 6,
.separated 5 4,
.dominated 1,
.separated 3 7,
.dominated 0,
.separated 7 4,
.separated 4 7,
.separated 0 6,
.embedding 0 8446 6599354890469,
.separated 7 3,
.separated 1 2,
.embedding 0 65026 13205260208591,
.separated 6 2,
.dominated 10,
.dominated 5,
.separated 2 6,
.dominated 3,
.embedding 0 63240 9907767546381,
.separated 11 9,
.embedding 0 32991 1103879225571,
.separated 14 8,
.embedding 0 9708 3303306272009,
.separated 12 11,
.separated 4 5,
.separated 10 8,
.embedding 0 63236 9907765513679,
.separated 3 4,
.separated 5 7,
.separated 6 1,
.embedding 0 64272 11008319362573,
.embedding 0 52568 16497384105189,
.embedding 0 2295 2204499194081,
.embedding 0 15238 14296111591683,
.embedding 0 51826 5505412503951,
.separated 10 3,
.embedding 0 64800 12107828959695,
.embedding 0 12687 3307428317325,
.embedding 0 52049 16494161831079,
.embedding 16394 0 5534606926058,
.separated 8 3,
.embedding 0 50300 4405938623599,
.embedding 5123 0 3344976616868,
.separated 8 0,
.separated 14 3,
.embedding 0 64258 11008317327823,
.embedding 0 65040 13205262243341,
.embedding 0 13740 3305283988749,
.separated 1 4,
.embedding 0 63233 9906727355917,
.embedding 43 0 2238860994756,
.embedding 2085 0 2238861158599,
.embedding 0 479 1102905091298,
.separated 7 0,
.separated 4 1,
.separated 11 1,
.separated 2 3,
.separated 11 4,
.separated 6 5,
.embedding 0 14950 2212022692294,
.embedding 0 49613 1104112262415,
.separated 10 2,
.separated 9 4,
.separated 0 7,
.separated 3 8,
.separated 5 11,
.embedding 0 50552 4410041411078,
.embedding 724 0 3341656859874,
.embedding 458 0 2242112694499,
.embedding 0 50003 1110499829250,
.embedding 0 14983 2209875243457,
.embedding 0 13500 6606033458285,
.embedding 0 12732 8802842121325,
.embedding 4129 0 6633714627813,
.embedding 0 35539 5499037163754,
.embedding 0 1263 3302903524577,
.embedding 0 735 1101798844643,
.embedding 65280 0 11318696878572], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_12 : Erdos1182Quick.certified 9 16 edges level17 (10102638955368575210987026624217088,439966677082867269117151234042898519037077735570063922406098805113781017600) :=
  ⟨by decide +kernel, [(1, 2), (3, 4), (0, 5)], [.embedding 1025 0 2236810079401,
.embedding 130 0 2236879120676,
.embedding 520 0 4438116901090,
.embedding 2049 0 2236810080425,
.embedding 0 51 2239931678857,
.embedding 66 0 2236845565252,
.embedding 32769 0 2236815163716,
.separated 12 9,
.embedding 8198 0 2236815161668,
.embedding 0 8913 7737389289738,
.separated 8 12,
.embedding 0 29 4437979693127,
.dominated 7,
.embedding 0 263 2236815147332,
.separated 14 15,
.embedding 8202 0 2237078508745,
.dominated 13,
.separated 14 13,
.embedding 0 36406 2202652907882,
.dominated 8,
.separated 12 10,
.dominated 5,
.embedding 16387 0 4437978659943,
.embedding 0 56342 12108052272237,
.separated 12 6,
.embedding 0 29409 7705520717249,
.separated 7 10,
.embedding 0 56528 16504733483176,
.embedding 0 19644 4403787962760,
.dominated 6,
.separated 9 6,
.separated 14 3,
.dominated 10,
.embedding 0 62912 14302793145643,
.separated 11 6,
.dominated 11,
.separated 13 15,
.embedding 0 46854 9906724911618,
.embedding 0 34110 2202618304681,
.embedding 4105 0 7737824449802,
.separated 15 13,
.embedding 0 30936 7705587792356,
.embedding 0 46048 15403072274632,
.embedding 0 8697 1106227174569], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_13 : Erdos1182Quick.certified 9 16 edges level17 (1318843439222374171970348813165594112,57444615611508814392711704651200111955011990804139228563316210814118166288416) :=
  ⟨by decide +kernel, [(9, 10)], [.separated 9 0,
.separated 0 10,
.separated 1 5,
.separated 9 1,
.separated 6 13,
.separated 0 6,
.separated 2 10,
.separated 4 10,
.separated 3 6,
.separated 8 3,
.separated 14 4,
.separated 11 2,
.separated 2 3,
.dominated 3,
.separated 5 2,
.separated 13 7,
.separated 7 3,
.dominated 2,
.separated 0 3,
.separated 12 3,
.separated 8 14,
.dominated 10,
.separated 14 8,
.dominated 1,
.separated 12 1,
.separated 9 4,
.separated 11 6,
.dominated 0,
.separated 8 2,
.separated 0 7,
.embedding 0 34575 1101964624010,
.dominated 8,
.embedding 0 1247 1101897411717,
.separated 1 3,
.embedding 255 0 2236776457446,
.embedding 0 30467 9906712721485,
.separated 13 3,
.separated 8 1,
.separated 2 6,
.separated 9 2,
.embedding 0 32991 1101897667720,
.embedding 0 3956 3311598282086,
.embedding 0 42705 1105357816074,
.separated 15 3,
.dominated 15,
.embedding 0 14824 4411213948103,
.embedding 0 6066 2213160428902,
.embedding 0 12747 4399565315145,
.separated 5 3,
.embedding 0 28421 9906712721516,
.embedding 0 20208 16498452439274,
.embedding 0 479 1101897409669,
.embedding 0 24326 9906713769068,
.embedding 0 10193 1114722542951,
.embedding 0 33495 1101897672872,
.embedding 0 10701 4399530713193,
.embedding 0 6574 4400603373673,
.embedding 0 47336 4404966506764,
.embedding 0 41179 1103982246146,
.embedding 0 41181 1103982246147,
.embedding 0 37054 2203492824323,
.embedding 0 16137 9906477772236,
.embedding 0 16138 9906478853548,
.embedding 0 16140 9906479902093,
.embedding 0 1943 1102000267369], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_14 : Erdos1182Quick.certified 9 16 edges level17 (1287691879123034405995643122550511096,56087701249086233563444635900366461829705389719059407893219429019602415784120) :=
  ⟨by decide +kernel, [], [.embedding 68 0 3340789858638,
.separated 12 2,
.separated 9 6,
.separated 14 6,
.separated 4 12,
.separated 13 2,
.separated 10 9,
.separated 8 3,
.separated 11 10,
.separated 15 3,
.separated 3 14,
.separated 2 15,
.separated 9 4,
.separated 14 2,
.separated 4 11,
.separated 0 11,
.separated 8 10,
.separated 13 4,
.separated 11 1,
.dominated 11,
.separated 6 14,
.separated 3 7,
.dominated 1,
.dominated 5,
.separated 15 1,
.dominated 7,
.dominated 12,
.separated 0 15,
.separated 14 5,
.separated 9 5,
.separated 10 8,
.embedding 0 52803 1101904981516,
.embedding 0 29852 14308955307364,
.separated 3 8,
.separated 10 7,
.separated 11 0,
.separated 2 13,
.embedding 0 30840 4403925299437,
.separated 4 13,
.embedding 0 33784 5502195474665,
.separated 15 0,
.embedding 0 6044 8806196226404,
.embedding 0 51832 6604758465930,
.embedding 0 32259 12096140454286,
.separated 7 3,
.separated 1 11,
.separated 5 14,
.embedding 0 50055 3299879697737,
.separated 7 10,
.separated 12 4,
.separated 1 15,
.embedding 0 51783 1101904973324,
.embedding 0 23687 2202659168673,
.separated 5 9,
.embedding 0 58693 1102977674766,
.embedding 0 63592 4404966572429,
.embedding 0 54822 2202456796685,
.embedding 16640 519 3335355073035,
.embedding 0 20293 1111567600972,
.embedding 0 12099 1111568615724,
.dominated 0,
.embedding 0 58949 1102978723342,
.embedding 0 51545 7700919850508,
.embedding 0 39482 6602518696362,
.embedding 0 42759 1103104524617,
.embedding 0 27719 1112512372066,
.embedding 0 20134 2211044625740,
.embedding 52740 0 3344003775881,
.separated 1 7,
.separated 5 7,
.separated 0 8,
.separated 1 12,
.separated 5 12,
.separated 0 13,
.separated 6 13,
.embedding 0 14584 4403824632045,
.embedding 2435 0 2237015763243,
.embedding 0 45528 4403726071303,
.embedding 0 30086 3310791140430,
.embedding 0 57671 1102983989705,
.embedding 0 42821 1102977707466,
.embedding 0 38535 2202615071048,
.embedding 0 35824 5504310456648,
.embedding 0 34631 1109253266947,
.embedding 0 31064 4403926345101,
.embedding 12307 0 2236782947853,
.embedding 0 14214 3310624356674], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_15 : Erdos1182Quick.certified 9 16 edges level17 (1318843476357854529135797656627578944,57444616015904311951945162143780224029252866237673659539544223219673699727376) :=
  ⟨by decide +kernel, [(8, 9), (9, 10)], [.separated 8 0,
.separated 0 10,
.separated 1 4,
.separated 8 1,
.separated 5 14,
.separated 0 5,
.separated 2 10,
.separated 3 10,
.embedding 34304 0 2236956844388,
.separated 12 2,
.separated 11 6,
.separated 8 3,
.separated 14 7,
.dominated 6,
.separated 1 6,
.dominated 7,
.separated 6 5,
.dominated 10,
.separated 13 1,
.separated 8 2,
.dominated 5,
.separated 4 3,
.separated 3 6,
.dominated 4,
.dominated 1,
.separated 11 4,
.separated 7 12,
.embedding 0 1263 1101863857287,
.separated 2 4,
.separated 11 5,
.dominated 2,
.embedding 0 1871 1101999152483,
.embedding 0 32513 9906756748749,
.separated 2 5,
.embedding 0 14094 9898191950155,
.embedding 0 33007 1101864116359,
.separated 0 6,
.embedding 0 31856 13208348241062,
.separated 3 5,
.embedding 0 1839 1102804523337,
.separated 4 13,
.embedding 0 32514 9906756749773,
.embedding 0 47344 5504478134540,
.embedding 0 32516 9906756750797,
.embedding 0 16631 8797341072482,
.embedding 0 16635 7697829477506,
.embedding 0 16637 6598318898307,
.separated 3 15,
.embedding 0 26375 9897150745931,
.embedding 0 26379 9897150746955,
.embedding 0 22285 9897118241099,
.embedding 0 8446 5499914565763], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_16 : Erdos1182Quick.certified 9 16 edges level17 (46286704808848601332102857979406852,2015996954223463245620180232659836970066002747812461354909505420359463401472) :=
  ⟨by decide +kernel, [(5, 6), (7, 8)], [.separated 7 6,
.separated 5 8,
.separated 12 11,
.separated 10 6,
.separated 5 10,
.separated 9 8,
.separated 7 9,
.separated 1 12,
.separated 10 14,
.separated 4 1,
.separated 13 2,
.separated 3 13,
.separated 2 3,
.separated 12 4,
.separated 9 15,
.separated 10 1,
.dominated 0,
.dominated 8,
.separated 11 13,
.dominated 6,
.separated 2 11,
.separated 9 2,
.separated 15 14,
.dominated 10,
.embedding 0 1005 1108206658886,
.separated 1 11,
.separated 14 15,
.dominated 3,
.embedding 0 7059 2210202420616,
.separated 9 4,
.embedding 0 63572 16505808306339,
.separated 4 11,
.separated 2 9,
.embedding 0 63754 17605387041860,
.separated 11 1,
.separated 15 9,
.dominated 9,
.embedding 0 43916 4409262489891,
.separated 3 11,
.separated 14 10,
.embedding 0 1011 1108271670598,
.separated 12 6,
.separated 13 11,
.embedding 0 27756 3310822505700,
.separated 9 11,
.embedding 0 29156 6605064615203,
.separated 11 2,
.separated 10 11,
.embedding 0 23666 5509812206818,
.separated 10 3,
.separated 11 12,
.embedding 0 36379 2203496857985,
.dominated 11,
.embedding 0 61794 14303835163078,
.embedding 0 8082 2210202430856,
.separated 5 12,
.separated 5 13,
.embedding 0 28236 3310820501895,
.embedding 6145 0 2244562169224,
.embedding 0 11884 3310820239750,
.separated 7 13,
.embedding 0 40722 2210202660233,
.embedding 0 60430 13198949877870,
.embedding 42 0 2240165553413,
.embedding 0 1013 1106293071016,
.embedding 0 1003 1108405889158,
.separated 7 12,
.embedding 0 27764 3304380148972,
.embedding 0 61904 14301720253896,
.embedding 0 55830 13200056093773,
.embedding 0 35723 2203655349516,
.embedding 148 0 3341859232964,
.embedding 0 1523 1106026732904,
.embedding 0 1515 1108472996998,
.embedding 0 1661 1103107529924,
.embedding 49163 0 2244628292101,
.embedding 49173 0 3345248229860], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_17 : Erdos1182Quick.certified 9 16 edges level17 (49937330414795984622392176593609216,2175010925215593465204380591894384138742087170656006779276845397153044035584) :=
  ⟨by decide +kernel, [(0, 1), (1, 2)], [.embedding 2051 0 2237011270917,
.separated 3 2,
.separated 0 3,
.separated 4 2,
.separated 0 4,
.separated 3 11,
.separated 12 3,
.separated 13 9,
.separated 7 8,
.separated 5 12,
.separated 11 7,
.separated 4 11,
.separated 8 13,
.separated 13 7,
.separated 9 12,
.separated 6 9,
.dominated 2,
.embedding 4099 0 2237044826341,
.dominated 11,
.dominated 12,
.separated 12 10,
.embedding 8195 0 2237078479077,
.dominated 13,
.separated 10 11,
.embedding 0 998 3367294478631,
.separated 3 12,
.separated 3 13,
.dominated 4,
.separated 4 12,
.dominated 3,
.separated 5 11,
.separated 9 15,
.embedding 0 1599 1101863915877,
.embedding 0 25806 4405833739374,
.separated 4 13,
.embedding 0 37686 5504338764909,
.embedding 0 1213 3332966132997,
.embedding 0 64704 16505808306536,
.separated 15 14,
.separated 14 15,
.embedding 0 735 1101897405764,
.embedding 0 23694 4410138801634,
.embedding 0 47920 5504480325965,
.embedding 0 35638 5504305211500,
.embedding 0 831 1101830361382,
.embedding 0 64536 13208572669413,
.dominated 15,
.embedding 0 21710 4405934399597,
.embedding 0 19662 4407008140396,
.embedding 0 1247 1101796840711,
.separated 8 11,
.embedding 0 63640 13209612853733,
.embedding 0 29774 4405945547234,
.embedding 0 28878 4405845931490,
.embedding 0 27790 4407018240482,
.embedding 0 26830 4406886117858,
.embedding 6145 0 6637169845356,
.embedding 0 23630 4410106294754,
.embedding 10241 0 8835052280940,
.embedding 12289 0 7735574208621,
.embedding 16415 0 2236776488422], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_18 : Erdos1182Quick.certified 9 16 edges level17 (1308460036537225441735730447442549171,56992315730841724588575210627360317514658404633578097071391839020029690058950) :=
  ⟨by decide +kernel, [(1, 2), (0, 3), (4, 5), (6, 7), (9, 10), (11, 12), (13, 14), (8, 15)], [.embedding 18 0 7774001337868,
.embedding 768 0 4443518510286,
.embedding 8208 0 4437987309929,
.embedding 0 34360 5636077495818,
.embedding 577 0 5536454552905,
.separated 11 9,
.embedding 0 297 4439026270730,
.embedding 0 12294 3381630599655,
.separated 0 15,
.separated 6 12,
.dominated 14,
.embedding 41216 0 4438254524938,
.embedding 0 9225 4444567831013,
.separated 11 6,
.embedding 0 39108 7801816917516,
.embedding 15 0 17902734610533,
.embedding 0 30264 11007076546021,
.separated 9 4,
.embedding 0 390 3376089039372,
.separated 1 8,
.embedding 0 31940 13208213794279,
.embedding 1600 0 6770186883594,
.embedding 0 34296 5504307047943], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_19 : Erdos1182Quick.certified 9 16 edges level17 (258464361427662659673498149751648478,11256864658237012950085871992283007026347866095235702486212771998716894421020) :=
  ⟨by decide +kernel, [(0, 1), (2, 3), (3, 4), (1, 5), (6, 7), (8, 9), (9, 10), (7, 11)], [.embedding 7 0 2236813226249,
.embedding 448 0 2240135147786,
.separated 6 5,
.separated 8 5,
.separated 2 11,
.separated 0 11,
.dominated 5,
.dominated 11,
.separated 6 4,
.separated 8 4,
.dominated 4,
.separated 2 10,
.separated 0 10,
.dominated 10,
.embedding 832 0 2240135274827,
.embedding 0 3043 1101868118281,
.embedding 29 0 3337365041417,
.embedding 0 7842 6665831560586,
.embedding 0 14578 7705576551621,
.embedding 0 50994 9906713803973,
.embedding 0 42780 3303137622378,
.separated 13 12,
.separated 14 12,
.separated 12 13,
.separated 15 13,
.embedding 0 22753 6631504457997,
.embedding 0 22305 6631506554189,
.embedding 0 43228 3303070450056,
.embedding 0 43676 3303305259528], by decide +kernel⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem row16_20 : Erdos1182Quick.certified 9 16 edges level17 (1324036013401543794060754707472711680,57670775055344505029577492857624719642556707624488685658111678000344690884480) :=
  ⟨by decide +kernel, [(0, 1), (1, 2), (2, 3), (3, 4), (4, 5), (5, 6), (7, 8), (8, 9), (9, 10), (10, 11), (11, 12), (12, 13), (13, 14), (6, 15)], [.embedding 143 0 2236776718566,
.embedding 0 32888 5641676000320,
.embedding 0 32640 8806136757676], by decide +kernel⟩


set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
private theorem conclude {n k m : ℕ} {q : ℕ × ℕ} {ge : List (ℕ × ℕ)}
    (hedges : edgesOK m n ge = true) (hc : Erdos1182Quick.certified n k ge .empty q) (s : Fin (2^k)) :
    (∃ v : Fin k, ¬s.val.testBit v.val = true ∧
      ∀ u : Fin k, s.val.testBit u.val = true → ¬edgeP q.1 u.val v.val) ∨
    (∃ x y : Fin (k+1), x ≠ y ∧ ¬EP k q.1 s.val x y ∧
      ∀ z, ¬(EP k q.1 s.val x z ∧ EP k q.1 s.val y z)) ∨
    ∃ f : Fin n ↪ Fin (k+1), ∀ i j, (gr m n).Adj i j → ¬EP k q.1 s.val (f i) (f j) := by
  obtain ⟨hrow,tw,ws,eq⟩ := hc
  have all (t : ℕ) : t < 2^k → Good n (gr m n) (fun _ => []) k q.1 t := by
    induction t using Nat.strong_induction_on with
    | h t ih =>
      intro ht
      have bits : (Erdos1182Twins.symmetries q.1 k tw ||| coveredFast n k q.2 ge .empty ws).testBit t = true := by
        rw [eq,Nat.testBit_two_pow_sub_one]; exact decide_eq_true ht
      rw [Nat.testBit_or,Bool.or_eq_true] at bits
      rcases bits with h | h
      · exact Erdos1182Twins.symmetries_sound ht (fun l hl => ih l hl (by omega)) tw h
      · exact coveredFast_sound ht hrow (edgesOK_sound hedges) (T := .empty)
          (fun _ h => by simp [Tree.entries] at h) rfl ws h
  rcases all s.val s.isLt with h | h | h | ⟨_,h,_⟩
  · exact Or.inl h
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr h)
  · simp at h

end Erdos1182TerminalNine

namespace Erdos1182OrderNine
open SimpleGraph

theorem copy_of_map {n k m : ℕ} {G : SimpleGraph (Fin n)} {P : SimpleGraph (Fin k)}
    (hG : ∀ i j, G.Adj i j → m.testBit ((min i j).val*n+(max i j).val) = false)
    (f : Fin n ↪ Fin k) (hf : ∀ i j, i<j → m.testBit (i.val*n+j.val)=false → ¬P.Adj (f i) (f j)) :
    G ⊑ Pᶜ := by
  let hom : G →g Pᶜ :=
    { toFun := f
      map_rel' := by
        intro i j hij
        refine ⟨f.injective.ne hij.ne, ?_⟩
        rcases lt_or_gt_of_ne hij.ne with h | h
        · exact hf i j h (by simpa [min_eq_left h.le,max_eq_right h.le] using hG i j hij)
        · exact fun he => hf j i h (by simpa [min_eq_left h.le,max_eq_right h.le] using hG j i hij.symm) he.symm }
  exact ⟨hom.toCopy f.injective⟩

theorem via_penultimate {n k : ℕ} (G : SimpleGraph (Fin n)) (L : List ℕ)
    (edge : ℕ → ℕ → ℕ → Prop)
    (classify : ∀ P : SimpleGraph (Fin k), Maximal (fun D : SimpleGraph (Fin k) => D.CliqueFree 3) P →
      ¬G ⊑ Pᶜ → ∃ p ∈ L, ∃ e : Fin k ≃ Fin k, ∀ i j, P.Adj i j ↔ edge p (e i).val (e j).val)
    (finish : ∀ p ∈ L, ∀ s : Fin (2^k),
    let S := fun i : ℕ => s.val.testBit i = true
    let E := fun i j : Fin (k+1) =>
      if i.val=0 then j.val≠0 ∧ S (j.val-1) else if j.val=0 then S (i.val-1)
      else edge p (i.val-1) (j.val-1) ∧ ¬(S (i.val-1) ∧ S (j.val-1))
    (∃ v : Fin k, ¬S v.val ∧ ∀ u : Fin k, S u.val → ¬edge p u.val v.val) ∨
    (∃ x y, x≠y ∧ ¬E x y ∧ ∀ z, ¬(E x z ∧ E y z)) ∨
    ∃ f : Fin n ↪ Fin (k+1), ∀ i j, G.Adj i j → ¬E (f i) (f j)) :
    ∀ H : SimpleGraph (Fin (k+1)), H.CliqueFree 3 → G ⊑ Hᶜ := by
  classical
  intro C hc
  let fam : Set (SimpleGraph (Fin (k+1))) := {D | D.CliqueFree 3}
  obtain ⟨H,hCH,hm⟩ := fam.toFinite.exists_le_maximal (show C ∈ fam from hc)
  by_contra miss
  have avoid : ¬G ⊑ Hᶜ := fun he => miss (he.mono_right (compl_le_compl hCH))
  obtain ⟨P,S,hP,noP,dom,mem,old⟩ := BBHFinite.saturated_parent G H hm avoid
  obtain ⟨p,hp,e,code⟩ := classify P hP noP
  obtain ⟨w,hw,enc⟩ := BBHFinite.mask_of_set (S.map e.toEmbedding)
  have mask (i : Fin k) : w.testBit (e i).val = true ↔ i∈S :=
    (enc (e i)).trans (Finset.mem_map' ..)
  let R (i j : Fin (k+1)) :=
    if i.val=0 then j.val≠0 ∧ w.testBit (j.val-1) = true else
      if j.val=0 then w.testBit (i.val-1) = true else
      edge p (i.val-1) (j.val-1) ∧ ¬(w.testBit (i.val-1) = true ∧ w.testBit (j.val-1) = true)
  let f := (finSuccEquiv k).trans (e.optionCongr.trans (finSuccEquiv k).symm)
  have f0 : f 0=0 := (finSuccEquiv k).injective (by simp [f])
  have fs (i : Fin k) : f i.succ = (e i).succ :=
    (finSuccEquiv k).injective (by simp [f])
  have lift (x y : Fin (k+1)) : H.Adj x y ↔ R (f x) (f y) := by
    revert y
    refine Fin.cases ?_ (fun i => ?_) x
    · intro y
      refine Fin.cases ?_ (fun j => ?_) y
      · simp [f0,R]
      · simpa [f0,fs,R,mask] using (mem j).symm
    · intro y
      refine Fin.cases ?_ (fun j => ?_) y
      · rw [H.adj_comm]
        simpa [f0,fs,R,mask] using (mem i).symm
      · simpa only [fs,R,Fin.val_succ,Nat.add_one_ne_zero,ite_false,Nat.add_sub_cancel,
          mask,←code] using old i j
  have back (x y : Fin (k+1)) : H.Adj (f.symm x) (f.symm y) ↔ R x y := by
    simpa using lift (f.symm x) (f.symm y)
  rcases finish p hp ⟨w,hw⟩ with ⟨v,none,unhit⟩ | ⟨x,y,ne,miss,empty⟩ | ⟨g,hit⟩
  · have nv : e.symm v∉S := fun hv => none (by simpa using (mask _).mpr hv)
    obtain ⟨i,hi,iv⟩ := dom (e.symm v) nv
    exact (unhit (e i) ((mask i).mpr hi) (by simpa using (code _ _).mp iv)).elim
  · change ∀ z, ¬(R x z ∧ R y z) at empty
    obtain ⟨z,xz,yz⟩ := BBHFinite.saturation_witness hm (f.symm.injective.ne ne)
      (fun a => miss ((back x y).mp a))
    exact (empty (f z) ⟨by simpa using (lift _ z).mp xz,by simpa using (lift _ z).mp yz⟩).elim
  · let h := g.trans f.symm.toEmbedding
    let hom : G →g Hᶜ :=
      { toFun := h
        map_rel' := fun {i j} a => ⟨h.injective.ne a.ne,
          fun adj => hit i j a ((back (g i) (g j)).mp adj)⟩ }
    exact (avoid ⟨hom.toCopy h.injective⟩).elim


def Last : Prop :=
  let L : List ℕ := [0xfe0000781b024c3c164d1e41010500,0xf80008d0894d21c21e01221163a960,0xf8001380a48c85c239008124239978,0xfe0004700e415431970d4e20241080,0xf8001c08d08a51582d008148429cf8,0x213504a81a81975021306508004021,0xfe0000d809c33039162d8e4040a100,0x22950c48918a15f07a00804040f0c0,0xf8000c60a48c85e00f00c124239958,0xf8001130864384a6325c0211896113,0xfe0006600cc2a84b0d255f00211200,0x614d8530164164c6d266c728000510,0x1f2193b0780fcd0cc298580c30000,0xfe0000780d8154499d0e8f00810600,0xf8001c80a88d05c20f0082282315f8,0xfe0000f00b412c439e0f0f01020840,0x8ea1c5984d834f0b0060142852a04,0x99e19b909c61d23e2088486182200,0xfc000f807c04e49cb8dc60012499b3,0x31c746e1c8dc7380180c0c000070de,0xff0003f81fc1fc3f8fe7f7ffe00000]
  let G : SimpleGraph (Fin 9) :=
    { Adj := fun i j => i ≠ j ∧ (2251801971660822 : ℕ).testBit ((min i j).val*9+(max i j).val) = false
      symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i, max_comm j i] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  let edge := fun p i j : ℕ => i≠j ∧ p.testBit (max i j*(max i j-1)/2+min i j)=true
  ∀ p ∈ L, ∀ s : Fin (2^16),
    let S := fun i : ℕ => s.val.testBit i = true
    let E := fun i j : Fin 17 =>
      if i.val=0 then j.val≠0 ∧ S (j.val-1) else if j.val=0 then S (i.val-1)
      else edge p (i.val-1) (j.val-1) ∧ ¬(S (i.val-1) ∧ S (j.val-1))
    (∃ v : Fin 16, ¬S v.val ∧ ∀ u : Fin 16, S u.val → ¬edge p u.val v.val) ∨
    (∃ x y, x≠y ∧ ¬E x y ∧ ∀ z, ¬(E x z ∧ E y z)) ∨
    ∃ f : Fin 9 ↪ Fin 17, ∀ i j, G.Adj i j → ¬E (f i) (f j)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem lastStep : Last := by
  intro p hp s
  simp only [List.mem_cons,List.not_mem_nil,or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_0 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_1 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_2 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_3 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_4 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_5 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_6 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_7 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_8 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_9 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_10 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_11 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_12 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_13 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_14 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_15 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_16 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_17 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_18 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_19 s
  · exact Erdos1182TerminalNine.conclude Erdos1182TerminalNine.edgeCheck Erdos1182TerminalNine.row16_20 s

end Erdos1182OrderNine

open SimpleGraph in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R1_H1_R1_H2_R2_H1_R1.H4 := by
  intro m hm C ht
  obtain rfl := List.mem_singleton.mp hm
  let G : SimpleGraph (Fin 9) :=
    { Adj := fun i j => i ≠ j ∧ (2251801971660822 : ℕ).testBit ((min i j).val * 9 + (max i j).val) = false
      symm := ⟨fun _ _ h => ⟨h.1.symm, by simpa [min_comm, max_comm] using h.2⟩⟩
      loopless := ⟨by simp⟩ }
  have all : ∀ H : SimpleGraph (Fin 17), H.CliqueFree 3 → G ⊑ Hᶜ := by
    apply Erdos1182OrderNine.via_penultimate (n := 9) (k := 16) _ [0xfe0000781b024c3c164d1e41010500,0xf80008d0894d21c21e01221163a960,0xf8001380a48c85c239008124239978,0xfe0004700e415431970d4e20241080,0xf8001c08d08a51582d008148429cf8,0x213504a81a81975021306508004021,0xfe0000d809c33039162d8e4040a100,0x22950c48918a15f07a00804040f0c0,0xf8000c60a48c85e00f00c124239958,0xf8001130864384a6325c0211896113,0xfe0006600cc2a84b0d255f00211200,0x614d8530164164c6d266c728000510,0x1f2193b0780fcd0cc298580c30000,0xfe0000780d8154499d0e8f00810600,0xf8001c80a88d05c20f0082282315f8,0xfe0000f00b412c439e0f0f01020840,0x8ea1c5984d834f0b0060142852a04,0x99e19b909c61d23e2088486182200,0xfc000f807c04e49cb8dc60012499b3,0x31c746e1c8dc7380180c0c000070de,0xff0003f81fc1fc3f8fe7f7ffe00000] (fun p i j => i≠j ∧ p.testBit (max i j*(max i j-1)/2+min i j)=true) ?_ Erdos1182OrderNine.lastStep
    intro P hP no
    apply Mtf.finish Mtf.level16 P hP
    rintro ⟨f,hf⟩
    exact no (Erdos1182OrderNine.copy_of_map (m := 2251801971660822) (fun _ _ h => h.2) f hf)
  obtain ⟨f⟩ := all C ht
  refine ⟨⟨f, f.injective⟩, ?_⟩
  intro i j hij hbit
  exact (f.toHom.map_rel' (show G.Adj i j from ⟨hij, hbit⟩)).2
