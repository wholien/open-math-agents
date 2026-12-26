import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib
-- Credit: @wholien
/- Keep five pairs of twins, treating every remaining vertex separately.
Classify the five representatives up to permutation, then bound the number
of remaining vertices in each of a few intersecting families of rows.
A five-cycle and a path survive. Branch on the remaining edges until
a triangle, an independent seven-set, or an embedding is found. -/
namespace Five
open SimpleGraph Finset

def bit (m i j : ℕ) := m.testBit (10 * min i j + max i j)
def idx (c i : ℕ) := (c / 16 ^ i) % 16
def grow (n m r i j : ℕ) :=
  if max i j = n then r.testBit (min i j) else bit m i j
def Realizes (Q : SimpleGraph (Fin 5)) (n : ℕ) (L : List ℕ) :=
  ∃ m ∈ L, ∃ f : ℕ → Fin 5, (∀ i < n, (f i).val < n ∧ ((f i).val < 5 ↔ i < 5)) ∧
    ∀ i < n, ∀ j < n, i ≠ j → f i ≠ f j ∧ (Q.Adj (f i) (f j) ↔ bit m i j = true)

def check (n m r : ℕ) (N : List ℕ) (c : ℕ) : Bool :=
  let e := grow n m r
  let p := idx (c/16)
  if c % 16 = 0 then decide (p 0 ≤ n ∧ p 1 ≤ n ∧ p 2 ≤ n ∧
    p 0 < p 1 ∧ p 1 < p 2 ∧ e (p 0) (p 1) ∧ e (p 0) (p 2) ∧ e (p 1) (p 2))
  else if c % 16 = 1 then decide (n < 5 ∧ ∀ i < (4 : ℕ), p i ≤ n ∧
    ∀ j < (4 : ℕ), i ≠ j → p i ≠ p j ∧ e (p i) (p j) = false)
  else
    let q := idx (c/512)
    let M := N[(c/16)%32]?.getD 0
    decide (M ∈ N ∧ ∀ i < n+1, q i ≤ n ∧ (q i < 5 ↔ i < 5) ∧
      ∀ j < n+1, i ≠ j → q i ≠ q j ∧ e (q i) (q j) = bit M i j)

def Table (n : ℕ) (L N : List ℕ) := ∀ m ∈ L, ∀ r < 2^n, ∃ c, check n m r N c = true

lemma encode (n : ℕ) (u : ℕ → Bool) : ∃ r < 2^n, ∀ i < n, r.testBit i = u i := by
  induction n generalizing u with
  | zero => exact ⟨0, by decide, by simp⟩
  | succ n ih =>
    obtain ⟨r,hr,h⟩ := ih (fun i => u (i+1))
    refine ⟨Nat.bit (u 0) r, ?_, ?_⟩
    · rw [pow_succ]; cases u 0 <;> simp [Nat.bit] <;> omega
    · rintro (_|i) hi
      · cases u 0 <;> simp [Nat.bit,Nat.testBit_zero]
      · exact (Nat.testBit_bit_succ _ _ _).trans (h i (by omega))

open scoped Classical in
set_option maxHeartbeats 3000000 in
lemma step {Q : SimpleGraph (Fin 5)} (ht : Q.CliqueFree 3)
    (ha : ∀ A : Finset (Fin 5), Q.IsIndepSet (A : Set _) → (∑ _i ∈ A, 2 : ℕ) ≤ 6)
    {n : ℕ} (hn : n ≤ 4)
    {L N : List ℕ} (tbl : Table n L N) (old : Realizes Q n L) : Realizes Q (n+1) N := by
  obtain ⟨m,hm,f,hf,hg⟩ := old
  let x : Fin 5 := ⟨n,by omega⟩
  let g (i : ℕ) := if i = n then x else f i
  have gy : ∀ i ≤ n, (g i).val ≤ n ∧ ((g i).val < 5 ↔ i < 5) := by
    intro i hi
    by_cases e : i = n
    · simp [g,e,x]
    · simp only [g,if_neg e]; exact ⟨(hf i (by omega)).1.le,(hf i (by omega)).2⟩
  have inj : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → g i ≠ g j := by
    intro i hi j hj ne
    unfold g
    split <;> split
    · omega
    · exact fun h => (hf j (by omega)).1.ne (congrArg Fin.val h.symm)
    · exact fun h => (hf i (by omega)).1.ne (congrArg Fin.val h)
    · exact (hg i (by omega) j (by omega) ne).1
  obtain ⟨r,hr,row⟩ := encode n (fun i => decide (Q.Adj (f i) x))
  have adj : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → (Q.Adj (g i) (g j) ↔ grow n m r i j = true) := by
    intro i hi j hj ne
    by_cases h : i = n
    · subst i; have hj' : j < n := by omega
      simp [grow,g,max_eq_left hj,min_eq_right hj,row j hj',hj'.ne,adj_comm]
    by_cases k : j = n
    · subst j; simp [grow,g,max_eq_right hi,min_eq_left hi,row i (by omega),h]
    · simp only [grow,if_neg (show max i j ≠ n by omega),g,if_neg h,if_neg k]
      exact (hg i (by omega) j (by omega) ne).2
  obtain ⟨c,hc⟩ := tbl m hm r hr
  let p := idx (c/16)
  unfold check at hc
  dsimp only at hc
  split at hc
  · obtain ⟨a,b,d,ab,bd,u,v,w⟩ := of_decide_eq_true hc
    exact False.elim (Q.isIndepSet_neighborSet_of_triangleFree ht (g (p 0))
      ((adj _ a _ b ab.ne).mpr u) ((adj _ a _ d (ab.trans bd).ne).mpr v)
      (inj _ b _ d bd.ne) ((adj _ b _ d bd.ne).mpr w))
  split at hc
  · obtain ⟨lt,h⟩ := of_decide_eq_true hc
    let z (i : Fin 4) := g (p i.val)
    have zi : Function.Injective z := by
      intro i j e
      by_contra ne
      exact inj _ (h _ i.isLt).1 _ (h _ j.isLt).1 ((h _ i.isLt).2 _ j.isLt (fun a => ne (Fin.ext a))).1 e
    have hi : Q.IsIndepSet (univ.image z : Finset (Fin 5)) := by
      intro a aa b bb ne e
      obtain ⟨i,_,rfl⟩ := mem_image.mp aa
      obtain ⟨j,_,rfl⟩ := mem_image.mp bb
      obtain ⟨neq,no⟩ := (h _ i.isLt).2 _ j.isLt (fun eq => ne (congrArg z (Fin.ext eq)))
      exact Bool.eq_false_iff.mp no ((adj _ (h _ i.isLt).1 _ (h _ j.isLt).1 neq).mp e)
    have hcard := ha _ hi
    rw [sum_image zi.injOn] at hcard
    simp at hcard
  · obtain ⟨mem,h⟩ := of_decide_eq_true hc
    refine ⟨_,mem,fun i => g (idx (c/512) i), ?_, ?_⟩
    · intro i hi; have a := (h i hi).1; exact ⟨Nat.lt_succ_of_le (gy _ a).1,(gy _ a).2.trans (h i hi).2.1⟩
    · intro i hi j hj ne
      obtain ⟨neq,e⟩ := (h i hi).2.2 j hj ne
      exact ⟨inj _ (h i hi).1 _ (h j hj).1 neq,(adj _ (h i hi).1 _ (h j hj).1 neq).trans (by rw [e])⟩


lemma row_ok (n m : ℕ) (N D : List ℕ)
    (h : ∀ r < 2^n, check n m r N (D[r]?.getD 0) = true) :
    ∀ r < 2^n, ∃ c, check n m r N c = true := fun r hr => ⟨_,h r hr⟩

def L0 : List ℕ := [0]
def L1 : List ℕ := [0]
def L2 : List ℕ := [0, 2]
def L3 : List ℕ := [0, 4, 4100]
def L4 : List ℕ := [8, 8200, 8396808, 8196, 8204, 12300]
def L5 : List ℕ := [16392, 16408, 16793608, 16793624, 24600, 16785432, 16801816, 25190424, 16801804]

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row0_0 : ∀ r < 2^0, ∃ c, check 0 0 r L1 c = true :=
  row_ok 0 0 L1 [0x2] (by decide +kernel)

theorem tab0 : Table 0 L0 L1 := by
  intro m h
  simp only [L0,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact row0_0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row1_0 : ∀ r < 2^1, ∃ c, check 1 0 r L2 c = true :=
  row_ok 1 0 L2 [0x202,0x212] (by decide +kernel)

theorem tab1 : Table 1 L1 L2 := by
  intro m h
  simp only [L1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact row1_0

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row2_0 : ∀ r < 2^2, ∃ c, check 2 0 r L3 c = true :=
  row_ok 2 0 L3 [0x2402,0x2412,0x20412,0x40222] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row2_1 : ∀ r < 2^2, ∃ c, check 2 2 r L3 c = true :=
  row_ok 2 2 L3 [0x4212,0x2422,0x20422,0x2100] (by decide +kernel)

theorem tab2 : Table 2 L2 L3 := by
  intro m h
  simp only [L2,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl
  · exact row2_0
  · exact row2_1

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row3_0 : ∀ r < 2^3, ∃ c, check 3 0 r L4 c = true :=
  row_ok 3 0 L4 [0x32101,0x24602,0x204602,0x640212,0x402602,0x620412,0x602412,0x602422] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row3_1 : ∀ r < 2^3, ∃ c, check 3 4 r L4 c = true :=
  row_ok 3 4 L4 [0x26402,0x24612,0x24632,0x24642,0x420612,0x3200,0x602442,0x3200] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row3_2 : ∀ r < 2^3, ∃ c, check 3 4100 r L4 c = true :=
  row_ok 3 4100 L4 [0x460212,0x26442,0x206442,0x24652,0x402622,0x3200,0x3210,0x3200] (by decide +kernel)

theorem tab3 : Table 3 L3 L4 := by
  intro m h
  simp only [L3,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact row3_0
  · exact row3_1
  · exact row3_2

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row4_0 : ∀ r < 2^4, ∃ c, check 4 8 r L5 c = true :=
  row_ok 4 8 L5 [0x42101,0x43211,0x246802,0x246812,0x426802,0x426812,0x8024622,0x8624032,0x42101,0x4300,0x8042612,0x4300,0x8024612,0x4300,0x8024632,0x4300] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row4_1 : ∀ r < 2^4, ∃ c, check 4 8200 r L5 c = true :=
  row_ok 4 8200 L5 [0x42101,0x248612,0x2048612,0x246842,0x6402822,0x6824052,0x6804252,0x8640262,0x42101,0x4300,0x4310,0x4300,0x6402832,0x4300,0x4310,0x4300] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row4_2 : ∀ r < 2^4, ∃ c, check 4 8396808 r L5 c = true :=
  row_ok 4 8396808 L5 [0x42101,0x6824032,0x6804232,0x6840262,0x6802432,0x6820462,0x6802462,0x6802472,0x42101,0x4300,0x4310,0x4300,0x4320,0x4300,0x4310,0x4300] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row4_3 : ∀ r < 2^4, ∃ c, check 4 8196 r L5 c = true :=
  row_ok 4 8196 L5 [0x284602,0x248622,0x2068422,0x246852,0x4208622,0x4200,0x4206852,0x4200,0x6028422,0x642852,0x4310,0x4310,0x4602852,0x4200,0x4310,0x4200] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row4_4 : ∀ r < 2^4, ∃ c, check 4 8204 r L5 c = true :=
  row_ok 4 8204 L5 [0x284612,0x248632,0x248652,0x246862,0x6428052,0x4200,0x246882,0x4200,0x6428032,0x4300,0x4310,0x4300,0x6420862,0x4200,0x4310,0x4200] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row4_5 : ∀ r < 2^4, ∃ c, check 4 12300 r L5 c = true :=
  row_ok 4 12300 L5 [0x284642,0x284662,0x2084662,0x246872,0x4680262,0x4200,0x4210,0x4200,0x6480262,0x4300,0x4310,0x4300,0x4602872,0x4200,0x4210,0x4200] (by decide +kernel)

theorem tab4 : Table 4 L4 L5 := by
  intro m h
  simp only [L4,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl
  · exact row4_0
  · exact row4_1
  · exact row4_2
  · exact row4_3
  · exact row4_4
  · exact row4_5


lemma classify (Q : SimpleGraph (Fin 5)) (ht : Q.CliqueFree 3)
    (ha : ∀ A : Finset (Fin 5), Q.IsIndepSet (A : Set _) → (∑ _i ∈ A, 2 : ℕ) ≤ 6) :
    ∃ m ∈ L5, ∃ f : Fin 5 ↪ Fin 5, ∀ i j, Q.Adj (f i) (f j) ↔ bit m i.val j.val = true := by
  have b0 : Realizes Q 0 L0 := ⟨0,by simp [L0],fun _ => 0,by simp,by simp⟩
  have b1 := step ht ha (by decide : 0 ≤ 4) tab0 b0
  have b2 := step ht ha (by decide : 1 ≤ 4) tab1 b1
  have b3 := step ht ha (by decide : 2 ≤ 4) tab2 b2
  have b4 := step ht ha (by decide : 3 ≤ 4) tab3 b3
  have b5 := step ht ha (by decide : 4 ≤ 4) tab4 b4
  obtain ⟨m,hm,f,_,hf⟩ := b5
  refine ⟨m,hm,⟨fun i => f i.val,?_⟩,?_⟩
  · intro i j e
    exact Fin.ext (by_contra fun h => (hf _ i.isLt _ j.isLt h).1 e)
  · intro i j
    by_cases h : i.val = j.val
    · have diag : ∀ a ∈ L5, ∀ x : Fin 5, bit a x.val x.val = false := by decide +kernel
      obtain rfl := Fin.ext h
      simp [diag m hm]
    · exact (hf _ i.isLt _ j.isLt h).2

abbrev W := Fin 8
abbrev V := Fin 5
abbrev D := Fin 2
def edge (m : ℕ) (i j : V) := bit m i.val j.val
def hits (r : ℕ) (i : V) := r.testBit i.val
def legal (m r : ℕ) := decide (∀ i j : V, hits r i → hits r j → edge m i j = false) &&
  decide (∀ i j k : V, i < j → j < k → edge m i j = false → edge m i k = false →
    edge m j k = false → hits r i ∨ hits r j ∨ hits r k)

structure Layout (P : SimpleGraph (Fin 18)) (m : ℕ) (r : W → ℕ) where
  u : V × D ↪ Fin 18
  v : W ↪ Fin 18
  sep : ∀ i x, u i ≠ v x
  core : ∀ i j, P.Adj (u i) (u j) ↔ edge m i.1 j.1 = true
  row : ∀ x i, P.Adj (v x) (u i) ↔ hits (r x) i.1 = true

variable {P : SimpleGraph (Fin 18)} {m : ℕ} {r : W → ℕ}
def Small (P : SimpleGraph (Fin 18)) := ∀ S : Finset (Fin 18), P.IsIndepSet S → S.card ≤ 6

lemma capacity (l : Layout P m r) (ha : Small P) (A : Finset V) (B : Finset W)
    (aa : ∀ i ∈ A, ∀ j ∈ A, i ≠ j → edge m i j = false)
    (ab : ∀ x ∈ B, ∀ i ∈ A, hits (r x) i = false)
    (bb : ∀ x ∈ B, ∀ y ∈ B, x ≠ y → ¬P.Adj (l.v x) (l.v y)) :
    A.card * 2 + B.card ≤ 6 := by
  let S := (A ×ˢ (univ : Finset D)).map l.u
  let T := B.map l.v
  have ds : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro a h k
    obtain ⟨i,_,rfl⟩ := mem_map.mp h
    obtain ⟨x,_,e⟩ := mem_map.mp k
    exact l.sep i x e.symm
  have cross : ∀ a ∈ S, ∀ b ∈ T, ¬P.Adj a b := by
    intro a h b k e
    obtain ⟨i,hi,rfl⟩ := mem_map.mp h
    obtain ⟨x,hx,rfl⟩ := mem_map.mp k
    exact Bool.eq_false_iff.mp (ab _ hx _ (mem_product.mp hi).1) ((l.row x i).mp e.symm)
  have hi : P.IsIndepSet (↑(S ∪ T) : Set (Fin 18)) := by
    intro a h b k ne e
    rcases mem_union.mp h with h|h <;> rcases mem_union.mp k with k|k
    · obtain ⟨i,hi,rfl⟩ := mem_map.mp h
      obtain ⟨j,hj,rfl⟩ := mem_map.mp k
      by_cases q : i.1 = j.1
      · have z := (l.core i j).mp e
        rw [← q] at z
        exact P.loopless.irrefl _ ((l.core i i).mpr z)
      exact Bool.eq_false_iff.mp (aa _ (mem_product.mp hi).1 _ (mem_product.mp hj).1 q) ((l.core i j).mp e)
    · exact cross _ h _ k e
    · exact cross _ k _ h e.symm
    · obtain ⟨x,hx,rfl⟩ := mem_map.mp h
      obtain ⟨y,hy,rfl⟩ := mem_map.mp k
      exact bb _ hx _ hy (fun a => ne (congrArg l.v a)) e
  have H := ha _ hi
  rw [card_union_of_disjoint ds] at H
  simpa [S,T,D] using H

lemma legal_of (l : Layout P m r) (ha : Small P) (ht : P.CliqueFree 3) (x : W) :
    legal m (r x) = true := by
  unfold legal
  rw [Bool.and_eq_true,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · intro i j a b
    apply Bool.eq_false_iff.mpr
    intro c
    have e := (l.core (i,0) (j,0)).mpr c
    exact P.isIndepSet_neighborSet_of_triangleFree ht (l.v x) ((l.row x _).mpr a) ((l.row x _).mpr b) e.ne e
  · intro i j k ij jk a b c
    by_contra! bad
    have sym (p q : V) (h : edge m p q = false) : edge m q p = false := by
      unfold edge bit at *; rw [min_comm,max_comm]; exact h
    have H := capacity l ha {i,j,k} {x} (by
      intro p hp q hq ne
      simp only [mem_insert,mem_singleton] at hp hq
      rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;> first | contradiction | assumption | apply sym; assumption)
      (by simp [bad]) (by simp)
    simp [ij.ne,jk.ne,(ij.trans jk).ne] at H

abbrev Slot := V × V × V
def covers (s : Slot) (t : ℕ) := hits t s.1 && !hits t s.2.1 && !hits t s.2.2
def price (s : Slot) : ℕ := if s.2.1 = s.2.2 then 4 else 2
def score (s : Slot) (t : ℕ) : ℕ := if covers s t then 1 else 0
lemma bound (l : Layout P m r) (ha : Small P) (ht : P.CliqueFree 3)
    (s : Slot) (hs : edge m s.2.1 s.2.2 = false) : (∑ x, score s (r x)) ≤ price s := by
  rcases s with ⟨i,j,k⟩
  let B := univ.filter fun x => covers (i,j,k) (r x) = true
  have h (x) (hx : x ∈ B) : (hits (r x) i = true ∧ hits (r x) j = false) ∧ hits (r x) k = false := by
    simpa [B,covers] using hx
  have H := capacity l ha {j,k} B (by
    intro p hp q hq ne
    simp only [mem_insert,mem_singleton] at hp hq
    rcases hp with rfl|rfl <;> rcases hq with rfl|rfl <;> first | contradiction | exact hs | unfold edge bit; rw [min_comm,max_comm]; exact hs)
    (by intro x hx a ha'; simp only [mem_insert,mem_singleton] at ha'; rcases ha' with rfl|rfl; exact (h x hx).1.2; exact (h x hx).2)
    (by
      intro x hx y hy ne e
      exact P.isIndepSet_neighborSet_of_triangleFree ht (l.u (i,0)) ((l.row x _).mpr (h x hx).1.1).symm
        ((l.row y _).mpr (h y hy).1.1).symm e.ne e)
  change (∑ x : W, if covers (i,j,k) (r x) then 1 else 0 : ℕ) ≤ _
  rw [← Finset.card_filter]
  change B.card ≤ if j = k then 4 else 2
  by_cases e : j = k <;> simp [e] at H ⊢ <;> omega

def rejects (m : ℕ) (S : Finset Slot) (d : ℕ) := decide
  ((∀ s ∈ S, edge m s.2.1 s.2.2 = false) ∧ (∑ s ∈ S, price s) < 8*d ∧
    ∀ t : Fin 32, legal m t.val = true → d ≤ ∑ s ∈ S, score s t.val)

lemma reject (l : Layout P m r) (ha : Small P) (ht : P.CliqueFree 3) (hr : ∀ x, r x < 32)
    (S : Finset Slot) (d : ℕ) (h : rejects m S d = true) : False := by
  unfold rejects at h
  obtain ⟨a,b,c⟩ := of_decide_eq_true h
  have H := sum_le_sum (s := (univ : Finset W)) fun x _ => c ⟨_,hr x⟩ (legal_of l ha ht x)
  rw [Finset.sum_comm] at H
  have K := H.trans (sum_le_sum fun s hs => bound l ha ht s (a _ hs))
  exact b.not_ge (by simpa [W] using K)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma shortlist (l : Layout P m r) (ha : Small P) (ht : P.CliqueFree 3) (hr : ∀ x, r x < 32)
    (hm : m ∈ L5) : m = 16785432 ∨ m = 16801804 := by
  simp only [L5,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · have tab : ∀ t : Fin 32, legal 16392 t.val = true → hits t.val 2 = true := by decide +kernel
    have h (x) := (l.row x (2,0)).mpr (tab ⟨_,hr x⟩ (legal_of l ha ht x))
    have H := capacity l ha ∅ univ (by simp) (by simp) (by
      intro x _ y _ _ e
      exact P.isIndepSet_neighborSet_of_triangleFree ht _ (h x).symm (h y).symm e.ne e)
    simp [W] at H
  · exact (reject l ha ht hr {(1,4,4),(2,0,1),(2,1,3),(2,3,4),(3,0,0)} 2 (by decide +kernel)).elim
  · exact (reject l ha ht hr {(0,3,4),(1,0,4),(2,0,4)} 1 (by decide +kernel)).elim
  · exact (reject l ha ht hr {(0,3,4),(1,0,2),(1,4,4),(2,0,1),(2,4,4)} 2 (by decide +kernel)).elim
  · exact (reject l ha ht hr {(2,0,0),(2,3,4)} 1 (by decide +kernel)).elim
  · exact Or.inl rfl
  · exact (reject l ha ht hr {(0,3,4),(1,3,4),(2,0,1)} 1 (by decide +kernel)).elim
  · exact (reject l ha ht hr {(0,3,4),(1,3,4),(2,3,4)} 1 (by decide +kernel)).elim
  · exact Or.inr rfl

lemma independent (l : Layout P m r) (ha : Small P) (i j : V) (ij : i ≠ j)
    (a : edge m i j = false) (x y z : W) (xy : x ≠ y) (xz : x ≠ z) (yz : y ≠ z)
    (hx : hits (r x) i = false ∧ hits (r x) j = false)
    (hy : hits (r y) i = false ∧ hits (r y) j = false)
    (hz : hits (r z) i = false ∧ hits (r z) j = false) :
    P.Adj (l.v x) (l.v y) ∨ P.Adj (l.v x) (l.v z) ∨ P.Adj (l.v y) (l.v z) := by
  by_contra! bad
  have a' : edge m j i = false := by unfold edge bit; rw [min_comm,max_comm]; exact a
  have H := capacity l ha {i,j} {x,y,z} (by simp [a,a']) (by simp [hx,hy,hz]) (by
    intro p hp q hq ne
    simp only [mem_insert,mem_singleton] at hp hq
    obtain ⟨u,v,w⟩ := bad
    rcases hp with rfl|rfl|rfl <;> rcases hq with rfl|rfl|rfl <;> first | contradiction | assumption | rw [adj_comm]; assumption)
  simp [ij,xy,xz,yz] at H

def miss (i j : V) (t : ℕ) := !hits t i && !hits t j

set_option maxHeartbeats 0 in
lemma ramsey (l : Layout P m r) (ha : Small P) (ht : P.CliqueFree 3) (i j : V) (ij : i ≠ j)
    (a : edge m i j = false) : (univ.filter fun x => miss i j (r x) = true).card ≤ 5 := by
  by_contra! h
  obtain ⟨S,hS,hs⟩ := exists_subset_card_eq (show 6 ≤ _ from h)
  let f := (Fintype.equivFinOfCardEq (show Fintype.card S = 6 by simpa using hs)).symm
  let g (x : Fin 6) := (f x).val
  have inj : Function.Injective g := fun _ _ e => f.injective (Subtype.ext e)
  have ok (x) : hits (r (g x)) i = false ∧ hits (r (g x)) j = false := by
    simpa [miss,g] using hS (f x).property
  have yes (x y z : Fin 6) (u : x ≠ y) (v : x ≠ z) (w : y ≠ z) := independent l ha i j ij a
    (g x) (g y) (g z) (inj.ne u) (inj.ne v) (inj.ne w) (ok x) (ok y) (ok z)
  have no (x y z : Fin 6) (u : P.Adj (l.v (g x)) (l.v (g y))) (v : P.Adj (l.v (g x)) (l.v (g z)))
      (w : P.Adj (l.v (g y)) (l.v (g z))) : False := P.isIndepSet_neighborSet_of_triangleFree ht _ u v w.ne w
  have a012 := yes 0 1 2 (by decide) (by decide) (by decide)
  have b012 := no 0 1 2
  have a013 := yes 0 1 3 (by decide) (by decide) (by decide)
  have b013 := no 0 1 3
  have a014 := yes 0 1 4 (by decide) (by decide) (by decide)
  have b014 := no 0 1 4
  have a015 := yes 0 1 5 (by decide) (by decide) (by decide)
  have b015 := no 0 1 5
  have a023 := yes 0 2 3 (by decide) (by decide) (by decide)
  have b023 := no 0 2 3
  have a024 := yes 0 2 4 (by decide) (by decide) (by decide)
  have b024 := no 0 2 4
  have a025 := yes 0 2 5 (by decide) (by decide) (by decide)
  have b025 := no 0 2 5
  have a034 := yes 0 3 4 (by decide) (by decide) (by decide)
  have b034 := no 0 3 4
  have a035 := yes 0 3 5 (by decide) (by decide) (by decide)
  have b035 := no 0 3 5
  have a045 := yes 0 4 5 (by decide) (by decide) (by decide)
  have b045 := no 0 4 5
  have a123 := yes 1 2 3 (by decide) (by decide) (by decide)
  have b123 := no 1 2 3
  have a124 := yes 1 2 4 (by decide) (by decide) (by decide)
  have b124 := no 1 2 4
  have a125 := yes 1 2 5 (by decide) (by decide) (by decide)
  have b125 := no 1 2 5
  have a134 := yes 1 3 4 (by decide) (by decide) (by decide)
  have b134 := no 1 3 4
  have a135 := yes 1 3 5 (by decide) (by decide) (by decide)
  have b135 := no 1 3 5
  have a145 := yes 1 4 5 (by decide) (by decide) (by decide)
  have b145 := no 1 4 5
  have a234 := yes 2 3 4 (by decide) (by decide) (by decide)
  have b234 := no 2 3 4
  have a235 := yes 2 3 5 (by decide) (by decide) (by decide)
  have b235 := no 2 3 5
  have a245 := yes 2 4 5 (by decide) (by decide) (by decide)
  have b245 := no 2 4 5
  have a345 := yes 3 4 5 (by decide) (by decide) (by decide)
  have b345 := no 3 4 5
  grind only


abbrev Rule := ℕ × Option V × V × V
def cost (s : Rule) := if s.2.1.isSome then 2 else 5
def valid (m : ℕ) (s : Rule) :=
  let (mask,k,i,j) := s
  decide (i ≠ j ∧ edge m i j = false ∧ ∀ t : Fin 32, legal m t.val = true → mask.testBit t.val = true →
    (match k with | some a => covers (a,i,j) t.val | none => miss i j t.val) = true)
def tally (mask : ℕ) (A : List ℕ) := (A.map fun t => if mask.testBit t then 1 else 0 : List ℕ).sum

lemma limit (l : Layout P m r) (ha : Small P) (ht : P.CliqueFree 3) (hr : ∀ x, r x < 32)
    (s : Rule) (hs : valid m s = true) : tally s.1 (List.ofFn r) ≤ cost s := by
  rcases s with ⟨mask,k,i,j⟩
  simp only [valid,decide_eq_true_eq] at hs
  obtain ⟨ne,a,b⟩ := hs
  unfold tally
  rw [List.map_ofFn,List.sum_ofFn]
  cases k with
  | some k =>
    have H := bound l ha ht (k,i,j) a
    have hp : price (k,i,j) = 2 := if_neg ne
    rw [hp] at H
    apply le_trans _ H
    apply sum_le_sum
    intro x _
    by_cases e : mask.testBit (r x) = true
    · have u : covers (k,i,j) (r x) = true := b ⟨_,hr x⟩ (legal_of l ha ht x) e
      simp [score,u,e]
    · simp [e]
  | none =>
    have H := ramsey l ha ht i j ne a
    rw [card_filter] at H
    apply le_trans _ H
    apply sum_le_sum
    intro x _
    by_cases e : mask.testBit (r x) = true
    · have u : miss i j (r x) = true := b ⟨_,hr x⟩ (legal_of l ha ht x) e
      simp [u,e]
    · simp [e]

def scan (rows : List ℕ) (rules : List Rule) (out : List (List ℕ)) : ℕ → ℕ → List ℕ → Bool
  | 0, _, acc => decide (acc ∈ out)
  | n+1, low, acc => rows.all fun t => t < low ||
      rules.any (fun s => cost s < tally s.1 (t::acc)) || scan rows rules out n t (t::acc)

lemma scan_ok (rows : List ℕ) (rules : List Rule) (out : List (List ℕ)) (n low : ℕ) (acc xs : List ℕ)
    (h : scan rows rules out n low acc = true) (len : xs.length = n)
    (ok : ∀ t ∈ xs, t ∈ rows) (order : (low::xs).Pairwise (· ≤ ·))
    (caps : ∀ s ∈ rules, tally s.1 (xs.reverse ++ acc) ≤ cost s) : xs.reverse ++ acc ∈ out := by
  induction xs generalizing n low acc with
  | nil => subst n; simpa [scan] using h
  | cons x xs ih =>
    subst n
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append] at caps ⊢
    have hx := (List.pairwise_cons.mp order).1 _ List.mem_cons_self
    simp only [List.length_cons,scan,List.all_eq_true] at h
    have a := h x (ok x List.mem_cons_self)
    have hn : ¬ ∃ s ∈ rules, cost s < tally s.1 (x::acc) := by
      rintro ⟨s,hs,e⟩
      specialize caps s hs
      unfold tally at caps e
      rw [List.map_append,List.sum_append] at caps
      omega
    simp only [Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at a
    exact ih _ _ _ (a.resolve_left (not_or.mpr ⟨not_lt.mpr hx,hn⟩)) rfl
      (fun t ht => ok t (List.mem_cons_of_mem _ ht)) (List.pairwise_cons.mp order).2 caps

def complete (m : ℕ) (rows : List ℕ) (rules : List Rule) (out : List (List ℕ)) :=
  decide (∀ t : Fin 32, legal m t.val = true → t.val ∈ rows) && rules.all (valid m) && scan rows rules out 8 0 []

lemma exhaustive (l : Layout P m r) (ha : Small P) (ht : P.CliqueFree 3) (hr : ∀ x, r x < 32)
    (ord : Monotone r) (rows : List ℕ) (rules : List Rule) (out : List (List ℕ))
    (h : complete m rows rules out = true) : (List.ofFn r).reverse ∈ out := by
  simp only [complete,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  obtain ⟨⟨a,b⟩,c⟩ := h
  have H := scan_ok rows rules out 8 0 [] (List.ofFn r) c (by simp) (by
    intro t h
    obtain ⟨x,rfl⟩ := List.mem_ofFn.mp h
    exact a ⟨_,hr x⟩ (legal_of l ha ht x)) (List.pairwise_cons.mpr ⟨fun _ _ => Nat.zero_le _,
      List.pairwise_ofFn.mpr (fun _ _ h => ord h.le)⟩) (by
        intro s hs
        simpa only [List.append_nil,tally,List.map_reverse,List.sum_reverse] using limit l ha ht hr s (b s hs))
  simpa using H


def Target (P : SimpleGraph (Fin 18)) := ∃ e : Fin 10 ↪ Fin 18, ∀ i j, i < j →
  (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false → ¬P.Adj (e i) (e j)
abbrev Pos := (V × D) ⊕ W
def place (l : Layout P m r) : Pos ↪ Fin 18 :=
  ⟨Sum.elim l.u l.v,by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (l.u.injective e)
    · exact (l.sep i j e).elim
    · exact (l.sep j i e.symm).elim
    · exact congrArg Sum.inr (l.v.injective e)⟩

abbrev Pairs := List (W × W)
def absent (r : W → ℕ) (N : Pairs) (x y : W) := decide ((x,y) ∈ N ∨ (y,x) ∈ N ∨
  ∃ k : V, hits (r x) k = true ∧ hits (r y) k = true)
def avoid (m : ℕ) (r : W → ℕ) (N : Pairs) : Pos → Pos → Bool
  | .inl i, .inl j => !edge m i.1 j.1
  | .inl i, .inr j => !hits (r j) i.1
  | .inr i, .inl j => !hits (r i) j.1
  | .inr i, .inr j => absent r N i j
def loc (w : ℕ) (i : Fin 10) : Pos :=
  let t := w / 18^i.val % 18
  if t < 10 then .inl (Fin.ofNat 5 (t/2),Fin.ofNat 2 t) else .inr (Fin.ofNat 8 (t-10))
def witness (m : ℕ) (r : W → ℕ) (N : Pairs) (w : ℕ) := decide ((List.ofFn (loc w)).Nodup ∧
    ∀ i j : Fin 10, i < j → (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false →
      avoid m r N (loc w i) (loc w j) = true)

lemma missing (l : Layout P m r) (ht : P.CliqueFree 3) {N : Pairs}
    (hn : ∀ p ∈ N, ¬P.Adj (l.v p.1) (l.v p.2)) {x y : W} (h : absent r N x y = true) :
    ¬P.Adj (l.v x) (l.v y) := by
  intro e
  unfold absent at h
  rcases of_decide_eq_true h with a|b|⟨k,u,v⟩
  · exact hn _ a e
  · exact hn _ b e.symm
  · exact P.isIndepSet_neighborSet_of_triangleFree ht (l.u (k,0))
        ((l.row _ _).mpr u).symm ((l.row _ _).mpr v).symm e.ne e

lemma embed (l : Layout P m r) (ht : P.CliqueFree 3) {N : Pairs}
    (hn : ∀ p ∈ N, ¬P.Adj (l.v p.1) (l.v p.2)) (w : ℕ) (hw : witness m r N w = true) : Target P := by
  unfold witness at hw
  obtain ⟨nd,H⟩ := of_decide_eq_true hw
  refine ⟨(⟨loc w,List.nodup_ofFn.mp nd⟩ : Fin 10 ↪ Pos).trans (place l),?_⟩
  intro i j lt mask e
  have z := H i j lt mask
  change P.Adj (place l (loc w i)) (place l (loc w j)) at e
  generalize loc w i = p, loc w j = q at z e
  cases p <;> cases q <;> simp only [avoid,Bool.not_eq_true'] at z
  · exact Bool.eq_false_iff.mp z ((l.core _ _).mp e)
  · exact Bool.eq_false_iff.mp z ((l.row _ _).mp e.symm)
  · exact Bool.eq_false_iff.mp z ((l.row _ _).mp e)
  · exact missing l ht hn z e

-- Low two bits: branch, triangle, independent set, embedding.
-- Each branch stores the bit length of its positive subtree after the endpoints.
def verify (m : ℕ) (r : W → ℕ) : ℕ → Pairs → Pairs → ℕ → Bool
  | 0, _, _, _ => false
  | fuel+1, Y, N, c =>
    let x := Fin.ofNat 8 (c >>> 2)
    let y := Fin.ofNat 8 (c >>> 5)
    let z := Fin.ofNat 8 (c >>> 8)
    if c % 4 = 0 then
      let rest := c >>> 24
      verify m r fuel ((x,y)::Y) N rest && verify m r fuel Y ((x,y)::N) (rest >>> ((c >>> 8) % 65536))
    else if c % 4 = 1 then decide ((x,y) ∈ Y ∧ (x,z) ∈ Y ∧ (y,z) ∈ Y)
    else if c % 4 = 2 then
      let i := Fin.ofNat 5 ((c >>> 11) % 8)
      let j := Fin.ofNat 5 ((c >>> 14) % 8)
      decide (i ≠ j ∧ edge m i j = false ∧ x ≠ y ∧ x ≠ z ∧ y ≠ z ∧
        miss i j (r x) ∧ miss i j (r y) ∧ miss i j (r z) ∧
        absent r N x y ∧ absent r N x z ∧ absent r N y z)
    else witness m r N ((c >>> 2) % 2^42)

lemma sound (l : Layout P m r) (ha : Small P) (ht : P.CliqueFree 3) (fuel : ℕ) (Y N : Pairs) (c : ℕ)
    (hy : ∀ p ∈ Y, P.Adj (l.v p.1) (l.v p.2)) (hn : ∀ p ∈ N, ¬P.Adj (l.v p.1) (l.v p.2))
    (h : verify m r fuel Y N c = true) : Target P := by
  induction fuel generalizing Y N c with
  | zero => contradiction
  | succ fuel ih =>
    rw [verify] at h
    dsimp only at h
    split at h
    · obtain ⟨u,v⟩ := Bool.and_eq_true_iff.mp h
      by_cases e : P.Adj (l.v (Fin.ofNat 8 (c >>> 2))) (l.v (Fin.ofNat 8 (c >>> 5)))
      · exact ih _ _ _ (by intro p hp; rcases List.mem_cons.mp hp with rfl|q; exact e; exact hy _ q) hn u
      · exact ih _ _ _ hy (by intro p hp; rcases List.mem_cons.mp hp with rfl|q; exact e; exact hn _ q) v
    split at h
    · obtain ⟨a,b,d⟩ := of_decide_eq_true h
      have e := hy _ d
      have u := hy _ a
      have v := hy _ b
      exact (P.isIndepSet_neighborSet_of_triangleFree ht _ u v e.ne e).elim
    split at h
    · obtain ⟨a,b,d,e,f,g,h',i,j,k,q⟩ := of_decide_eq_true h
      simp only [miss,Bool.and_eq_true,Bool.not_eq_true'] at g h' i
      rcases independent l ha _ _ a b _ _ _ d e f g h' i with x|x|x
      · exact (missing l ht hn j x).elim
      · exact (missing l ht hn k x).elim
      · exact (missing l ht hn q x).elim
    · exact embed l ht hn _ h

def readRows (t : List ℕ) (x : W) : ℕ := t.reverse[x.val]?.getD 0
lemma solve (l : Layout P m r) (ha : Small P) (ht : P.CliqueFree 3) (t : List ℕ) (c : ℕ)
    (eq : (List.ofFn r).reverse = t) (h : verify m (readRows t) 30 [] [] c = true) : Target P := by
  subst t
  have a : readRows (List.ofFn r).reverse = r := by
    funext i
    fin_cases i <;> rfl
  rw [a] at h
  exact sound l ha ht _ _ _ _ (by simp) (by simp) h


def cases0 : List (List ℕ) := [[18, 18, 12, 12, 6, 6, 1, 1]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma coverage0 : complete 16785432 [1, 2, 3, 4, 5, 6, 7, 12, 18] [(4144,some 2,1,4),(262156,some 1,2,3),(170,some 0,3,4),(204,some 1,3,4),(240,some 2,3,4)] cases0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert0_0 : verify 16785432 (readRows [18, 18, 12, 12, 6, 6, 1, 1]) 30 [] [] 0x8d1146d0a18450d826b1135f08304df60decf428005e87a1000bf40072e0009bc46b9135f18304df60decf428005e87a1000bf40072c4009be00c137d83c7bf0a0017e0009fc9a84002f50053b0008aa80094e121a450d866b1135f08304df60decf428005e87a1000bf4f020017e0012bc0017d88d7226be30609bec1e3dfa1000bf4f020017e000e5880137c01826fb078f7e14002fc0013f93508005ea681000bd00171c00270840299a06b1135f08304df60f1ef528005ea781000bf00072e0009bc46b9135f18304df60f1ef528005ea781000bf00072c4009be00c137d837b3f4a0017e8009fc9a04002f40053b0008aa901412001e61801f051236451b46861143609ac44d7c20c137d837b3d0a0017a1e84002fd001cb80026f11ae44d7c60c137d837b3d0a0017a1e84002fd001cb10026f80304df60f1efc28005f80027f26a1000bd4014ec0022aa0025384869143619ac44d7c20c137d837b3d0a0017a1e84002fd3c08005f8004af0005f6235c89af8c1826fb078f7e84002fd3c08005f8003962004df00609bec1e3df85000bf0004fe4d420017a9a04002f4005c70009c2100a6681ac44d7c20c137d83c7bd4a0017a9e04002fc001cb80026f11ae44d7c60c137d83c7bd4a0017a9e04002fc001cb10026f80304df60decfd28005fa0027f2681000bd0014ec0022aa405048007984407c160861143609ac44d7c20c137d837b3d0a0017a1e84002fd001cb80026f11ae44d7c60c137d837b3d0a0017a1e84002fd001cb10026f80304df60f1efc28005f80027f26a1000bd4014ec0022aa0025384869143619ac44d7c20c137d837b3d0a0017a1e84002fd3c08005f8004af0005f6235c89af8c1826fb078f7e84002fd3c08005f8003962004df00609bec1e3df85000bf0004fe4d420017a9a04002f4005c70009c2100a6681ac44d7c20c137d83c7bd4a0017a9e04002fc001cb80026f11ae44d7c60c137d83c7bd4a0017a9e04002fc001cb10026f80304df60decfd28005fa0027f2681000bd0014ec0022aa40504800798640f9a40 = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma resolve0 (l : Layout P 16785432 r) (ha : Small P) (ht : P.CliqueFree 3) (hr : ∀ x, r x < 32)
    (ord : Monotone r) : Target P := by
  have h := exhaustive l ha ht hr ord _ _ _ coverage0
  simp only [cases0,List.mem_cons,List.not_mem_nil,or_false] at h
  exact solve l ha ht _ _ h cert0_0
def cases1 : List (List ℕ) := [[24, 17, 12, 6, 3, 0, 0, 0], [24, 17, 12, 4, 2, 1, 0, 0], [24, 16, 12, 6, 2, 1, 0, 0], [24, 17, 12, 6, 2, 1, 0, 0], [16, 12, 8, 6, 3, 1, 0, 0], [24, 16, 12, 6, 3, 1, 0, 0], [24, 17, 8, 4, 3, 2, 0, 0], [24, 17, 12, 4, 3, 2, 0, 0], [17, 16, 8, 6, 4, 3, 0, 0], [24, 17, 8, 6, 4, 3, 0, 0], [17, 16, 12, 8, 6, 3, 0, 0], [16, 12, 8, 4, 2, 1, 1, 0], [24, 16, 12, 4, 2, 1, 1, 0], [16, 12, 8, 6, 2, 1, 1, 0], [24, 16, 12, 6, 2, 1, 1, 0], [24, 16, 8, 4, 2, 2, 1, 0], [24, 17, 8, 4, 2, 2, 1, 0], [24, 16, 12, 4, 2, 2, 1, 0], [24, 17, 12, 4, 2, 2, 1, 0], [16, 8, 8, 4, 3, 2, 1, 0], [16, 12, 8, 4, 3, 2, 1, 0], [24, 16, 8, 4, 3, 2, 1, 0], [24, 16, 12, 4, 3, 2, 1, 0], [17, 16, 8, 4, 4, 2, 1, 0], [24, 17, 8, 4, 4, 2, 1, 0], [16, 16, 8, 6, 4, 2, 1, 0], [17, 16, 8, 6, 4, 2, 1, 0], [24, 16, 8, 6, 4, 2, 1, 0], [24, 17, 8, 6, 4, 2, 1, 0], [17, 16, 12, 8, 4, 2, 1, 0], [16, 16, 12, 8, 6, 2, 1, 0], [17, 16, 12, 8, 6, 2, 1, 0], [16, 8, 8, 6, 4, 3, 1, 0], [16, 16, 8, 6, 4, 3, 1, 0], [24, 16, 8, 6, 4, 3, 1, 0], [16, 16, 12, 8, 6, 3, 1, 0], [17, 16, 8, 4, 4, 3, 2, 0], [24, 17, 8, 4, 4, 3, 2, 0], [17, 16, 8, 8, 4, 3, 2, 0], [17, 16, 12, 8, 4, 3, 2, 0], [17, 16, 8, 8, 6, 4, 3, 0], [16, 8, 8, 4, 2, 2, 1, 1], [16, 12, 8, 4, 2, 2, 1, 1], [24, 16, 8, 4, 2, 2, 1, 1], [24, 16, 12, 4, 2, 2, 1, 1], [16, 8, 8, 4, 4, 2, 1, 1], [16, 16, 8, 4, 4, 2, 1, 1], [24, 16, 8, 4, 4, 2, 1, 1], [16, 8, 8, 6, 4, 2, 1, 1], [16, 16, 8, 6, 4, 2, 1, 1], [24, 16, 8, 6, 4, 2, 1, 1], [16, 16, 12, 8, 4, 2, 1, 1], [16, 16, 12, 8, 6, 2, 1, 1], [16, 16, 8, 4, 4, 2, 2, 1], [17, 16, 8, 4, 4, 2, 2, 1], [24, 16, 8, 4, 4, 2, 2, 1], [24, 17, 8, 4, 4, 2, 2, 1], [16, 16, 8, 8, 4, 2, 2, 1], [17, 16, 8, 8, 4, 2, 2, 1], [16, 16, 12, 8, 4, 2, 2, 1], [17, 16, 12, 8, 4, 2, 2, 1], [16, 8, 8, 4, 4, 3, 2, 1], [16, 16, 8, 4, 4, 3, 2, 1], [24, 16, 8, 4, 4, 3, 2, 1], [16, 16, 8, 8, 4, 3, 2, 1], [16, 16, 12, 8, 4, 3, 2, 1], [17, 16, 8, 8, 4, 4, 2, 1], [16, 16, 8, 8, 6, 4, 2, 1], [17, 16, 8, 8, 6, 4, 2, 1], [16, 16, 8, 8, 6, 4, 3, 1], [17, 16, 8, 8, 4, 4, 3, 2]]
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma coverage1 : complete 16801804 [0, 1, 2, 3, 4, 6, 8, 12, 16, 17, 24] [(16781568,some 3,0,1),(4176,some 2,0,4),(16973824,some 4,1,2),(131082,some 0,2,3),(76,some 1,3,4),(16847121,none,0,1),(4437,none,0,4),(16974083,none,1,2),(196623,none,2,3),(95,none,3,4)] cases1 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_0 : verify 16801804 (readRows [24, 17, 12, 6, 3, 0, 0, 0]) 30 [] [] 0x10889a644d34268a0016d00068c8452222a1545000ba80034a482114719a0b0d1c6a6b3511ea91c448fc6e8a0017c8006981914002f100203a2a28005d4006664007ac4345000b680141a4016a640193808221471aa0b14d66623d3239091f95d14002fa000d303228005e4004072545000ba400ccc468a0016c80231500282d002d501114002e2006da12b08005d601d6d0021130024ba234c89a68cd04002da000d1808a444546a8200175000694104228e314160a38d4d66a23d5238891f85d04002f8000d313208005e0004074541000ba800ccc800f5886820016d002834002d4c003270904468e3541629acc447a2472323f2ba08005f4001a62641000bc80080e0a82001740019980d04002d800462a00505a005aa12208005c400db40565000bac03ada4042264699147189acc51c6a68a0016d1104002e20015f0002020002a59238d4d66a8211445000b8488200170000af90010110d04002da003318006d910199501a684d3466420016c80068c0454222a3521000ba40034a082214718a0b051c666b3311e991c848fc2e420017c0006991884002f00020392908005d2006662007ac2321000b640141a0016a6001938882234719a0b0cd66223d1239191f8dc84002f9000d323108005e2004070521000ba000ccc06420016c00231480282c802d511084002e1006da02b48005d601d6d402113434d0a38c4d6628e33345000b6484200170800af800101000152d11c666b334110a228005c4421000b800057c40080846420016c80198c0036c88d3468e333599a38c4d04002d82108005c0002be20040420054b447189acc50446882001711084002e10015f00020201908005b0006632221000b4401d940085620 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_1 : verify 16801804 (readRows [24, 17, 12, 4, 2, 1, 0, 0]) 30 [] [] 0x8fca23d940c891444d34268a0016d0006888472223d123f0a388de14002e13a28005a26a1000bd4a82001750013b80018d4001dfc9d04002f8004ed0006c19114451c46472334d1a38d5194002e3000d191a08005b40040620054c200692011c888f4c8fc68e21781000b80e8200168000af880101480153c1d14002f9003d510082181a6851c6a6b3534d1a388d194002e1000d191108005a20040660054c60069204710a08c445828e23239188f4de14002f92908005d2002be2004042221000b4400cca000f58c011e408e23116191c85056223d1781000be00034aca42001740010180884002d0003329003d512108005c200a0c0769000bec02c36869a3471191c8d1c42682001681084002e00015f1002021002a5a238848e428233461000b8c84200170800af80010100884002d00033111908005b200ecb002e390789000b8809fbf00a24e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_2 : verify 16801804 (readRows [24, 16, 12, 6, 2, 1, 0, 0]) 30 [] [] 0x416388fac8a22819134d09a28005b4001a321148a0b0447a282333599b528005e2001a42565000b64a8a001751e04002fc3b08005f60074f0008940009dd2561000ba001876001fc44819141199acccd3468e35445000b880034446820016d001018801530801a4c0452282c311e9a08c4d662d42001780006901584002d82a08005d40051f2006642007ad0565000ba401416402544069a1471a9acd4d3468233445000b840034446420016c801019001531001a4c11c4282314160ab08005d0001a30002ec44119a0b0d594002e9000d192108005c2004040569000ba801416869a341199accd04626820016c1084002e00015f1002021002a5a208c4d6628e23441000b8884200170800af80010100c84002d80033191108005a200eca00222906ad000bcc0911d4093aac = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_3 : verify 16801804 (readRows [24, 17, 12, 6, 2, 1, 0, 0]) 30 [] [] 0x11f95058e4511239088e4447a647e340c8a08cd05826b3505f6566b4fdea5000bd488a001711e04002fc3408005e8761000bec00db68cc2001798024f01584002e8005ce10067182b28005b2545000ba8020bc40234a4025de0e8a0017c805538005a488472223d123f0a064504628e35471191c8c17d959ae717e14002fc3b28005f6665000bccaca00174801718801c308d14002d13508005ea681000bd0017368882001710037f0003d0c9584002d82a08005d4012be00140500154f2741000be002f5408e35359a9a6848e42cc20017800068c0d3464723665000bc4003464442001688010081ab4002f53c48005f8009de600b2444118a0b05584002e8000d18208cd0586aca0017480068c9084002e10020203b48005f6569000ba8013b6802e0200900ac0929e8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_4 : verify 16801804 (readRows [16, 12, 8, 6, 3, 1, 0, 0]) 30 [] [] 0x238d506b2239122889a6848d4247a1745000be80034a0005d6000864482114718a0d04d34646a3585000ba400346488a001689984002f33208005e40063600077b0008c42441000b80016440022be4451134d191a8d0422b0a001709104002e00015e9002019002a50208451c66834334d091a85604002e8000d182208005a00040620054b2006940445000b84011e440208e047a135da91f54d34646a323d1bb28005f2001a52002eb2221000b4400a9f400d2ec00fb4069a14718a208005c0001a2034d1a38cd114002e1000d111908005b2004030789000bf00118e869a3235191e8cd342e82001680c84002d80015fa002029002a591a6848d428e33445000b846420016c800af400100c0884002d00033113908005f200ecf0022290589000ba808f4b0091d88 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_5 : verify 16801804 (readRows [24, 16, 12, 6, 3, 1, 0, 0]) 30 [] [] 0x238d447d6451134d0a08451c6682c3118888f8cd66a23d105f6566b4d9f45000be8f020017e1d84002fb0025783508005d0681000bd00104c8cc200179802a1c802f381a94002f12b28005d6545000ba8020ba4023464025d8088a0017080552c005a48904228e31416088c4447c247e534d191e8c17d959adcf7a94002e93c28005f8685000bd0cca0017980171c801c2c9114002d13b08005f600a864741000be8019ce001c5c4d42001781584002eb2a08005d4012bd00140300154c2441000b8002f5406b3523f29a6848e42cc20017800068c0d3464723665000bc4003464442001688010081ab4002eb3c48005f8009df400b26634d0a38c5104002e0000d101a68d1c6688a001708006888c84002d90020183548005d4689000bd0013bc802e0200900d4092988 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_6 : verify 16801804 (readRows [24, 17, 8, 4, 3, 2, 0, 0]) 30 [] [] 0x1acd48fd6221140889a685044288a0017100068c000ba888e226b3123f09a68d0546d4a0017480068c9914002d13b08005f6741000be800c6e000ef600118c4c8200178002c880040509022269a34151a088d1c6a8ca001718006909104002e2002029002a5900349011c44d66647e334d0a0a85a84002e8000d183208005a00040720054b2006960645000bc4011e440231808221471aa0b14d3468223465000b8400346444200168801016001531801a480d3428e313598b208005e0001a46002ea034d19accd914002f1000d111908005b2004030689000bd001418869a34111a0a8cd342882001680c84002d80015e9002022002a591a68505428e33461000b8c6420016c800af400100c0884002d00033112108005c200ecc00222906a9000ba808f4d4091dc8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_7 : verify 16801804 (readRows [24, 17, 12, 4, 3, 2, 0, 0]) 30 [] [] 0x1acd447b2811134d091c44d66647e3110888b0d1c6a23d105f6566b9a1d45000ba8d420017a9584002eb0025683c08005f0681000bd00104888c200171802a14802f301e14002e13b28005f6745000be8020be4023464025dc0c8a0017880552c005a4888e226b3123f088844458282c534d1a0a8c17d959ac9d7a94002f53c28005f2685000bd08ca00171801714801c2c9114002d12b08005d600a844541000ba8019ca001c584f02001701d84002fb3a08005f4012bf00140300154e2641000bc002f5408e3541629a68504428c20017000068c0d3468223465000b84003464442001688010081e34002fb3548005ea009dd400b24634d09acc5904002f0000d101a68cd666c8a001788006888c84002d90020183c48005f4689000bd0013b8802e0200900f00929c8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_8 : verify 16801804 (readRows [17, 16, 8, 6, 4, 3, 0, 0]) 30 [] [] 0x471a9af9445222191411888ac5594002eb000d200017591a4451c426ba1411988ccd914002f1000d211a28005b2781000bf0ec20017d8018dc001df00023088d04002d00059180080a908645046623333488b228005a2341000b400057c400808400a960691147119ae8d04622331641000bc00034806820016c00101c801530801a480d14002d100479900822808ac5058e2357411988acd614002e9000d211908005b200406a0054d80069304710a08c4d04002d8000d102388d046668a0016c8006889084002e10020202b48005d4008c564711a08ccd14002d9000d112388504626820016c0006881084002e00020212908005d2008c5001ad90669000bcc07e1c8080a68 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_9 : verify 16801804 (readRows [24, 17, 8, 6, 4, 3, 0, 0]) 30 [] [] 0x471a91fac432282313488a388cd646229111e9a0b1c8fc20becacd5f4beca0017d9e04002fc3a08005f4004af06a1000bc000e1acb02001761504002ea005439005e683528005d2685000bd0cca00179804178804690804ba80d14002d100aa6000b4991a4451c426b21114888f4447ae823311d982fb2b35a36f528005e2585000bb0e8a0017d1514002ea002e390038611a28005b2781000bf00150acec20017d80339c0038b49a84002e83408005e8661000bcc0257c002808002a94468200168005eac1058e23d747109ac851c468233345000b640034448420017080101800153011c466b2341189a08005b0421000b800057c4008084442001688019881ac4002f43b48005f400fe760112d84710a08c4d04002d8000d102388d046668a0016c8006889084002e10020203568005e6569000ba8013bac03a12009c1d409ea68 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_10 : verify 16801804 (readRows [17, 16, 12, 8, 6, 3, 0, 0]) 30 [] [] 0x35f2a0b1c442222c140c8a368d0566231123f19ae8446b20becacd64a3f0a0017e1e84002fd001cb43508005ea761000beccc20017980209c1904002d0005439005e703228005e2545000ba888a00171004174804688804bac1194002d900aa6800b4a1206451b4282b1118891f848fd26ba3116182fb2b35b8cf528005ea765000beccca001798012b49194002e10038793228005a27a1000bf40150d0f020017e00339c0038b89904002f02a08005d4441000b880257a002804002a9648c20016c005eb0046b247e946d09ae851b4682b31160a308005c0521000ba00057a40080446420016c80199c001eac11b466ba3415888b0d194002e12908005d2002bd0321000b6000a3e400cc64442001688023081e34002fb3548005d4014a78015eea35d091f85904002f0000d101ae8c8fc6c8a001788006889c84002f90020383468005e6689000b88013bd00439200a598c0a82c8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_11 : verify 16801804 (readRows [16, 12, 8, 4, 2, 1, 1, 0]) 30 [] [] 0x8d64d762451134c891e45d94002f9000d190017501a6848f42ed20017d00068d1046283474711a208005c4421000b840057cc00808082b141ab91a8d504002ea2908005d2002be600405058d000bac00cc8c018d4002022002a0ec451134c891e8cd76a8e114118a328005c6001a42471191a45614002e92c08005d0002bc2441000b8800a380011868eca0017d802c9c9d04002fa006c1900765011e8cd3426bb34710a08c51a4002e3000d222388c8d42b12001751604002e80015e22108005c20051c0008c32769000bec016468e820016800361d1c84002f9007f080105b8114448f2269a335daa3844468223c1785000bf00034c0005d848e23471aa308005c6001a42441000b88008080011ee8eca0017d802d4c8d04002da006db90077d01a68c8f426bb3471088d044782f120017e000698000bb111c468e33461000b8c003488842001708010100023dc9da4002fb005aba1a08005a000db34321000b64020220451134d19aed5d04002fa000d191a08005b400402034d19aecdc84002f9000d1a1908005b2004010761000bec0164e0059e600cadb0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_12 : verify 16801804 (readRows [24, 16, 12, 4, 2, 1, 1, 0]) 30 [] [] 0x8f6447d6451134c8a384504628ca0017180069091c464791785000be4f020017c000af09104002e20028e00046191a68d1c2222c14163a328005c6561000baca8200175000f5400147091c468e35461000b8c00348488200171001010002c8c8d04002da006c1800c2501a6851c428231469000b8c0034888e2323d0bc48005f4781000be00057888420017080147000230d0d3468e211160a0b1d1a4002e32b08005d6521000ba4007aa000a3888e234719a308005c6001a44421000b840080800164686420016c80360c1058e82311160ab08005d0001a304711a208005c4421000b84005780d5a00179801df58458223d1781000be000348023e123d1ba08005f4721000be40057e0d42001781504002ea2908005d20074d078d000bec01818c02b14005d220091cd40945f0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_13 : verify 16801804 (readRows [16, 12, 8, 6, 2, 1, 1, 0]) 30 [] [] 0x41a3a0d648a2269914118a388d1c6a4691585000ba4b0200174000aed0010109104002e2003320003d591a68d1c6a8e1141a0b308005e0001a42441000b8000808800a9646820016d001eac0045680d34282314711a38cc8d42b12001751604002e80015d90020222108005c2006640007ab434d1a38cd1c428341661000bc00034888420017000101080152d0c84002d9003d5808fad04626bb14711a208005c4421000b840057e000808069a3341000b686420016c800aec1f34002fb004efe208c51c46882001711084002e10015e01a68cd04002da1908005b2002bb07b1000bf00112f4028e4004d120073db00766cc = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_14 : verify 16801804 (readRows [24, 16, 12, 6, 2, 1, 1, 0]) 30 [] [] 0x82c711f591444d32269a3341000b680034608e114118a0b05584002e8000d180017612388d1c6a6b31239191f948f2223d16a1000ba00034e4e820017c00101d0015389904002f2003d701a08005b000a0b400b542441000b8801b680aca00174804eec805d880d34269a3321000b640034608e214118a0b05584002e8000d180017622388d1c666b31239191f8c8f4223d16a1000ba00034e8e420017c00101c8015391884002f1003d701908005b000a0b200b544421000b8401b680ad200175004eed0d3468e333599a08c4d04002d82108005c0002be20040420054b441189acc51c46882001711084002e10015f00020201908005b000663200db20025d106ad000bcc080ad40833ac = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_15 : verify 16801804 (readRows [24, 16, 8, 4, 2, 2, 1, 0]) 30 [] [] 0x11f5a3844d22281a14110a228005c4001a30002ea234c8a08c5194002e3000d1911c448fc66b23359ab308005e6001a22641000bc80080e400a9c0234111f49acd5984002f33208005e4002bf8004060685000bd000ccc401b660022b4002c984691140d0a08d51c6646914150aa28005d4001a52415aa0b1d604002ec000d2a2b08005d6004050007ab2445000b840141888c2001718031ac0036c89046a6991471191a450562aca001758006949056a82c5581000bb00034aca8200175001014001ea89194002e10050592308005b000c6c6441000b8801d94003d08081a141109a68d1c6682a11160ac48005d8001a5423e988f0447c2d420017800069e1c84002f80020392908005d200665000a0c6445000b84018d446420016c803b3100404c0d34682314711a0ac44582b1a0017600069588fa623c111f0b508005e0001a78721000be00080e4a42001748019940028311194002e10063631908005b000ecb2221000b4402254081a134d1a38cd184002e3000d111908005b200403034d1a388d104002e2000d191108005a2004020421000b8401648005e4200cd6d4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_16 : verify 16801804 (readRows [24, 17, 8, 4, 2, 2, 1, 0]) 30 [] [] 0x11f8c8fd64711234888f44d22281a14150aa28005d4001a30002ea235919acd4d32282b1565000bac003464cc20016c1d04002fa0028f30033113208005e4008c2000db7000efd26a1000ba0022bc023d123f0b508005e0001a50721000be000802002ecd40315e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_17 : verify 16801804 (readRows [24, 16, 12, 4, 2, 2, 1, 0]) 30 [] [] 0x8f6447d6691140d0a3845044288a001710006909046a82c7415088f45e04002f8000d2a2b08005d00040560054c4461000b8c00f580016a6001934469914708a08c5194002e3000d21208d5058a82b111e8bc08005f0001a56541000ba00080a800a98c88200171001eb0002d4c88e2247e335919acd5984002f3000d113208005e40040720054e0470888b05056aac2001759504002ea0015e8002021208d5184002e32208005c4002bc06a5000ba4013bc402256003d04081a134d1a0884458282b541639ac85aa4002f23508005e0002bc6004054561000baca4200174801df400231111c668c2001719084002e10015e0006c111908005b200fe3034d1a08c4458282b541629acc5ab4002f33508005e0002bc4004056541000ba8a4200174801df400231191c46882001711084002e10015e01908005b000e9b2221000b44021f40045c200a18d40a41f0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_18 : verify 16801804 (readRows [24, 17, 12, 4, 2, 2, 1, 0]) 30 [] [] 0x47e311eca0684d22269a3321000b640034208e11411088b051c666b3323f0b308005e0721000be0a4200174800f598014718c84002d9003be8004622005048238cd046a82c72388a0a8447a2f020017c0006951584002e8002030190800590006656007ac4008f32461000b8c016a80e8a0017d0061e880708c0d32269a3221000b440034208e11411888b051c466b2323f0b208005e0721000be0a4200174800f590014710884002d1003be80046230050482388d046a82c52388a0ac447a2f020017c0006959504002e8002030110800590006654007ac6008f22441000b88016a80eca0017d8061ec8d3468e233591a3845104002e0190800590002be40040440054b2470891c45046a8c2001719104002e20015f000202011080059000662200db3002a920785000b84093af00963e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_19 : verify 16801804 (readRows [16, 8, 8, 4, 3, 2, 1, 0]) 30 [] [] 0x69a311e09a6451c224791785000be4003484005d6069a141109ae85e24002fa000d220017581108005a000549000a3f834c8a3844d7666bb5745000be80034e4ec20017d80101080152c0d342822135d9bb08005f6721000be4005788008060442001680019840036dc0d32247914719a38d5114002e2000d212308005c60040720054b034d09ae851c668c2001719084002e10015fa0020181108005a000661034c8a38cd1c6a88a001710006909184002e30020181a6851c668c2001719084002e10015d81108005a0005190781000bf00187e003558006ab44 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_20 : verify 16801804 (readRows [16, 12, 8, 4, 3, 2, 1, 0]) 30 [] [] 0x1a68c46b2234111e088f4447d6699134d09108005a0001a1023c89aecc8fa6a420017480069d800ba40d7426bb54708bc28005c2221000b200057ec008040e8a0017d00199c9984002f32b08005d600d8300112fc0127507b1000bf4029af002c3c0235111e888fa4d322469123c8bd28005f2001a52002eb034d0a0a84d742f520017d000695000bac0884002d0002a480051fe3d88005f800c9fa00de60581000ba0020880234111f488fadec4002fd000d3c3e08005fc00406011a888fa5f04002fe3c08005f8002be0581000ba000a3800164e00688b006b144 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_21 : verify 16801804 (readRows [24, 16, 8, 4, 3, 2, 1, 0]) 30 [] [] 0x1a68c47d669914708a08851c6a479111e0bc28005f8001a7223889accd984002f3000d301acd44682d0a0017a1984002f00015f33228005e40051e2761000bece820017d002bdc003a71803f881114002e2009221009c581a68504428e33415088b05624002ec000d2a11f4c478223e16a1000bc00034f0e420017c00101c9484002e90033280050632228005c200c6c400db30221000b4002022069914719a38d5114002e2000d212308005c600403034d0a38cd184002e32108005c2002bb0221000b4000a3200164800630d4065944 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_22 : verify 16801804 (readRows [24, 16, 12, 4, 3, 2, 1, 0]) 30 [] [] 0x1a68c47b223eb116088d0447c2699134d09108005a0001a1023889accc8fc6e420017c800699800ba40d6426b354708b428005c2221000b200057cc008040c8a001790019989d84002fb2b08005d600d8300112f00127686a1000bc0029aa023d111f0b508005e0001a50781000be0008080035bd40384f003ad44 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_23 : verify 16801804 (readRows [17, 16, 8, 4, 4, 2, 1, 0]) 30 [] [] 0x11f8d054269112348aa28005d2001a22359088d45aa4002f5000d323108005e0004010007ad4348891e448fa647eb6a5000bd40034a4f420017e80101c00152888fa66b2123f0bd08005f0001a64621000bc00080f4a42001748019840036d408d22479135d19af95914002f2000d113a08005f40040700054d235d188d448fc2e820017c00069a9884002f000203a1108005a200661023c89ae8cd7cac8a001790006889d04002fa0020381ae8c8fa647e1741000be0c4200178000afe9484002e90028fa1108005a2007790541000ba801d3a003a14006a5c4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_24 : verify 16801804 (readRows [24, 17, 8, 4, 4, 2, 1, 0]) 30 [] [] 0x47e323f591c448d2223d13488a0a85514002ea000d111ac8c456282b5341000b680034608d914719a08d5114002e21a08005b4002bc2004030565000b6400ccaca8a001751d04002fa0061d13208005e400e9a00124700138d26a1000ba002bdc023d123f0b508005e0001a50721000be0008020037ed403a7e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_25 : verify 16801804 (readRows [16, 16, 8, 6, 4, 2, 1, 0]) 30 [] [] 0x411a91a44d22282214150aa28005d4001a40002ea246c8a08c44562aca00175800690000bac8d04002d8002a500051e91a445044282c54163ab48005d6001a54581000bb000808000a9448d914118a0b15604002ec2a08005d4002bc0004032341000b6000cc4001b6a082214150a388d1c6668a0016c8006889084002e100202a002a602388d04626820016c1084002e00015e11108005a20051a04110a388d1c6668a0016c8006889084002e10020202388d04626820016c1084002e00015e11108005a20051a0521000ba40187a0032c20068268 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_26 : verify 16801804 (readRows [17, 16, 8, 6, 4, 2, 1, 0]) 30 [] [] 0x11f8d046a469123c888d448fd68e114110a08c4d04002d8000d100017611a4451c466ba3741000be8003484005d408d914719a0a85514002ea1a08005a0002bc2004030345000b6400cc44f020017e1a04002f4006c200093bd009df03528005ea0161f001765211a891f848fa6822141509ac85aa4002f2000d2a0017602388cd746e820017d0006908884002d10020100047bd3528005d200b57000c9ea621000bc001df20479123e991fada94002f5000d293d08005fa00407023e991f85e84002f83108005e0002bfa521000ba400a3200164a006886806b1c4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_27 : verify 16801804 (readRows [24, 16, 8, 6, 4, 2, 1, 0]) 30 [] [] 0x823511f5a364504626911471191e444762eca0017d80069c88e226b23641000bc80034c0233111f391a45a94002e93508005d0681000bd0c82001790013bd8018d81994002f30044b13c08005f8741000be801cde0024284026b4068a001688056f0005c0c8d2228221471991a450542a8a001750006949058eb02001761584002eb0015e80033211a28005b2008c4000a0a2341000b40018d6023d123e991f8da94002f1000d293908005f200407023e988f85a84002f03908005f0002bf2521000ba400a3a0016420062ad4065368 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_28 : verify 16801804 (readRows [24, 17, 8, 6, 4, 2, 1, 0]) 30 [] [] 0x23f1a08d48fd64711234888f451c22822141189a08005b0001a20002ec23488a388cd646c8200179000690800ba811b228e334150aa28005d4341000b4000578400806068a0016c8019889e04002fc3408005e800d840012770013bd26a1000ba002c3c023d123f0b508005e0001a50721000be00080200384d403ad6803d6e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_29 : verify 16801804 (readRows [17, 16, 12, 8, 4, 2, 1, 0]) 30 [] [] 0x8fc622c7411088b05034282b523c89ae848f82f120017e00069d000ba40d2228da3321000b64003420461123e19ac85914002f23108005e0521000ba46420016c8013be0018c41114002e10044913d08005fa761000bec01cde0026ba80294608d20016d005c140061311034222b141629a4451b2268a0016c80068888f866b211198b348005e6001a64621000bc0a420017480147e1084002e1003bc800592a2348005c400d85000ecb4461000b6002258022c1415aa0b151a4002e2000d1a2a08005d4004050416288ac5184002d82a08005d0002bd4441000b8800a38001644006eb8c0714c4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_30 : verify 16801804 (readRows [16, 16, 12, 8, 6, 2, 1, 0]) 30 [] [] 0x82b541639a445034246114110a228005c4001a42461000b8000806000a94482b11160a308005c0001a30541000ba000804081a146d1a08844582234123a1b108005e2001a6035909af948fc6e8a0017c9884002f10015fa0020303448005e4006668445000b84a42001748030f40036111184002e0007f111908005b201243046d1a0ac5504002e81908005b0002bb2221000b4400a340032c2004ae8c04d7a8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_31 : verify 16801804 (readRows [17, 16, 12, 8, 6, 2, 1, 0]) 30 [] [] 0x47e3415aa0b1d03428221116091e44d74247c1789000bf00034e8005d20691146d19908005b2001a10230891f0cd642c8a001791884002f02908005d2321000b64009df000c62088a001708022489e84002fd3b08005f600e6f00135d0014a44461000b8002e06082b11160a308005c0001a30541000ba000804003a18c03caa803f3c4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_32 : verify 16801804 (readRows [16, 8, 8, 6, 4, 3, 1, 0]) 30 [] [] 0x8e23471a9a4451b228231234888ac5594002eb000d2920b1d06b24711685000bc4d0200178000afa0010159604002ec2a08005d40077d000b24000c6b2341000b6001d9408e2141189a08005b0001a20421000b80008020029a6802c384 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_33 : verify 16801804 (readRows [16, 16, 8, 6, 4, 3, 1, 0]) 30 [] [] 0x8e23471a9a4451b228231234888ac5594002eb000d2920b1c8e226b23641000bc80034c0233111f39af95da4002fa3208005e4002bf6004060665000bcc00ccc4aca00174802c959604002ec2a08005d400e9d00124400138b2341000b6002bd408e2141189a08005b0001a20421000b80008020037e6803a784 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_34 : verify 16801804 (readRows [24, 16, 8, 6, 4, 3, 1, 0]) 30 [] [] 0x4711a38d447d6691146c8a08c48f2223b1765000bec0034e447113591b208005e4001a60119888f9c8d22d4a001749a84002e83408005e8641000bc8009dec00c6c0cca001798022589e04002fc3a08005f400e6f00121400135b2341000b6002b7408e2141189a08005b0001a20421000b800080200378d403a16803ca84 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_35 : verify 16801804 (readRows [16, 16, 12, 8, 6, 3, 1, 0]) 30 [] [] 0x11b4682c711f091c44d646474323f1b908005f2001a68002ee40043103488a3684c84002d8000d081ae8cd7ca4611415888f65e84002fd3c08005f8541000ba8007aa08c20016c1104002e2003a60390800590009ae400af72741000be801aa40cca0017980485880613c08f226ba323e191f8d884002f1000d3c00177a0021881a4451b426420016c0006840d6466be52308a0ac446b2d420017a9a04002f42a08005d4003d50461000b6088200171001d301884002c8004d7a0057b13208005e400d520765000bec0242e46b2323a191f8cd222c82001681c84002c80015f9002034002a721a4448c226be5741000be8c82001791104002e2001ea00028d03108005900077e200ecf0027d60465000b8408678c089064 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_36 : verify 16801804 (readRows [17, 16, 8, 4, 4, 3, 2, 0]) 30 [] [] 0x35d19af94d2226b1123f0a064444622331665000bcc003480005d648da3471aa08444682d0a0017a0006909104002e0002022002a591a08005b4007ab000c9f000de62641000bc00208406ba123f0b208005e0001a20721000be000802002c9c802f2e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_37 : verify 16801804 (readRows [24, 17, 8, 4, 4, 3, 2, 0]) 30 [] [] 0x6b2323f5888c503228da34119a108005c2001a34002e903488a3684d642c420017800068d000ba411c468e35414888b1c47b223b123f0b508005e0001a76781000be00080f000a9acb02001761504002ea00462821080059000b23400c6c2441000b8801d940cca0017980534c806710104228e2341199908005b2001a44002e903488a3884d642c4200178000691000ba411b468e35414888b1c47ae23c123f0b508005e0001a78761000be00080ec00a9b0ac2001759504002ea00462819080059000b24400c6b2341000b6801d940d0a0017a00535091b46823341599a444d04002d0210800590002bd60040420054b43488a0a451c6a882001710d04002da0015e800201019080059000663200db400283306a5000ba408a2d408cbc4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_38 : verify 16801804 (readRows [17, 16, 8, 8, 4, 3, 2, 0]) 30 [] [] 0x35d19af94d2226b1123f0a06444662cca0017980068c91b46234111a3a308005c6001a404108a0b0c458eaca001759184002e32208005c4003d520051c0685000b8400efd0cca001799d84002fb006a991a08005b400fb300135f0014a62641000bc002e0406ba123f0b208005e0001a20721000be000802003a1c803cae4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_39 : verify 16801804 (readRows [17, 16, 12, 8, 4, 3, 2, 0]) 30 [] [] 0xd7466be511639a444d62247e1414888ac445828c20017000068c000bb4903228da3341000b680034608211416188cc5994002f32308005b0441000b88007aa400a3808ca00170801dec9e84002fd2a08005d400d5500124700138e2641000bc002bd406ba123f0b208005e0001a20721000be0008020037e8c03a7c803d0e4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_40 : verify 16801804 (readRows [17, 16, 8, 8, 6, 4, 3, 0]) 30 [] [] 0x2368cd7c622c11110a08d4458aa8200175000691800ba811b2281a1221000b4000342082b5416388c84d722235923f5bd08005fa001a686a1000bd4ec20017d9984002f30031b8310800590008960541000b40015e8c0187a8ac200175803a6c1114002e1009ae200c26808a85056a22c5441000b880034ac005d408d9140d09108005a0001a10411aa0b1c46426b9111ac91fa5e04002fc000d353408005e8761000beccc2001798018dc1884002c80044b02208005a000af5600c3c4461000b8c01d360a8a00174804d751046a22c511a2a0685184002d82a08005a0002be80040540054c640d088c84d72282c7561000bac8c200171800afc1884002c80028f00033182208005a0008c440101500291c0645000bc80890c408b944 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_41 : verify 16801804 (readRows [16, 8, 8, 4, 2, 2, 1, 1]) 30 [] [] 0x4791411a9a444d3428e21461000b80003460005d44469123a891f45e94002fd000d3000176920ad5058ab1a001760006959504002ea002028004790006f231a644d3426bb1765000bec003440005d64469123a891f45e94002fd000d3000176920ad506ae691135d0ba28005f4001a22541000b400080cc00a9a8ac200175801eb400326c0046310085dc9046a691134d1a388d194002e1000d1900175011a448ea647d311f5be28005fc001a727a1000bf40080c400a9a082b54162ac68005d8001a56545000ba80080a4016a4402088c699134d19aeccd76ae8a0017d00069c9d84002fb002011002a5811a448ea647d311f5be28005fc001a727a1000bf40080c400a9a082b541ab9a4451c22475135d19aed5d94002fb000d393a08005f4641000bc800a3c0a8200174001df09104002e0004ed02a28005a200c3e600d854565000bac01fca402e66403d0880619e0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_42 : verify 16801804 (readRows [16, 12, 8, 4, 2, 2, 1, 1]) 30 [] [] 0x235934889a6848f226ba1745000be80034e46bb535d9a3885046a8c20017180069011c228347234888fa5056aaca001759514002ea0015fe3c08005f80051d2581000ba0cc2001780022599184002e30057a02228005c200d544010fb2745000be4026be8ec20017d8056fc00658c006aa88d32269a323c89aecdd84002fb000d381aed51c668235445000b880034848e1141a291a45056aac2001759504002ea0015e82c28005d2645000bc4c8200178001d391114002e2004d612308005c000c0c6761000be00219ece8a0017d004cbc805b4880606c08f226bb135daa388d046a8ca0017180069091c2283472348a0ad5584002eb2a08005d4002bd0585000ba4cca001789984002f0003a732328005c6009ac2441000b80018188e8a0016880433d00484c1d94002fb00a3b91aed4d7468e31411aa208005c4001a404708a0d148d2223e9415aab28005d6545000ba80057f8f020017e0014749604002e83208005e0008964441000b88015e808ca001708035518043e89d94002f93b08005b0014776741000be802dae005a96408ed400c83b0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_43 : verify 16801804 (readRows [24, 16, 8, 4, 2, 2, 1, 1]) 30 [] [] 0x8facd22269a123889ac85914002f2000d311acd48d2247d1415a9accd594002d93228005e2002bd6545000ba8ec20017d8018dc001df49a84002e8004ef23308005e600c3e000fe300112a234c89a68c8e226b33661000bcc0034c06b3523f091a448fa682b5561000baca8200175000afc8010141a94002e93b08005f6741000be80112e0cc200178002bd99914002f2006ab10087d100921811c448fc26b31359a91a448fa682b5561000baca8200175000afc8010141a94002e93228005a2761000bec0112c8013b60cca001799d04002fa006ab80074f11acd48d2247d1415a9ac8d994002f12a28005a2002bd4565000bace820017d0018dc001df49a84002e83308005b000af66641000bc801aac003be6406474008add4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_44 : verify 16801804 (readRows [24, 16, 12, 4, 2, 2, 1, 1]) 30 [] [] 0x11ec88facd22269a123889ac85914002f2000d311acd4d66647e34708a08d5058e0c13318fb0bd52001751594002e93c08005f0681000bd000b8ac00e1888c2001718025b01e14002e13b28005f6745000be801bfe401e864c8a001789a84002e80095f23308005e60151e0018c3001a0a234c89a68c8e226b33661000bcc0034c06b3523f0a3845046a82c5060998c7d85ead000bacf0a0017c9a14002f42a28005d2541000ba000dba801048c88a00171002a109e04002e03b08005f6741000be801e2e0cc2001780045d99914002f2009eb100bbd100c61811c448fc28e114718a08d5058e6b35060998c7d85ea9000ba8f0a0017c9a14002f40025723328005e6565000ba488a001689d84002fb2b08005d000b6d600cb4400dfb0465000b8c020b84f02001701d04002fa009eb800a8f11acd4d64647e34708a08d5058a0c13318fb0bd5a001759514002e93c08005f0681000bd000b8a800e18c882001710025b01e14002e13b28005f6745000be801bfe401e844cca001789a84002e83308005b0013d66641000bc802c6c005aa640903400c85d40caef0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_45 : verify 16801804 (readRows [16, 8, 8, 4, 4, 2, 1, 1]) 30 [] [] 0x823511f5a0ad4458eb12001760006950d2228da1234891d448fa2f820017c000698000bb49584002e8002a58003491238451c62469123a891f45f04002f8000d300017692b08005d00054b0006942441000b80011e400231ac02a6f8833511a3b448005e8001a643488a36848e22475123f0bd08005f0001a50002ee2661000bc000a96000d2448e11471891c448ea247e17a1000be00034a0005dc4cc20017800152c001a509104002e0004790008c731a4451b428e114719a0ad4458eb120017600069508d22aca001749584002e80015eb003319003d602228005c200a0b000b5224708a38c51b4682b51163ac48005d8001a542348ab28005d2561000ba00057ac00cc6488a0016880230c0028309104002e000635000ce3e017dbd02376208fad058a22c7569000bac0034a86911471091a448ea247d17c1000be00034c0005da4b0200174001530001a4891b228e31234891d448fa2f820017c000698000bb49604002e8002a600034991a08005b0008f200118d8234891d448fa2f820017c000698000bb488f2247d3238888b1c46ae23d77cd000bec0034cc005db08d91565000b64ac20016c000af5801eb89f04002f0005069005ab811c448ea622c711ab88f5df34002fb000d3300176c23645594002d92b08005b0002bd67c1000be00118a40141c0f8a001788031bc806714007ad100d29f1068a2347669000bcc0034c86911471091c448ea247e17a1000be00034a0005dc4d0200178001530001a4891b228e31238891d448fc2f420017c000694000bb89a04002f0002a600034991a08005b0008f200118e83488a38851b228e33416288b1d5a4002eb000d2a11a45614002e92c08005d0002bd8006642007ab0345000b64014180016a448d914718a388d058a22c7569000bac0034a84691585000ba4b0200174000af60019908d14002d10046200050591a08005b000c6a0019c7c238891d448fc2f420017c000694000bb888f2247e3234888d1c46ae23e77ad000bec0034ac005dd08d91665000b64cc20016c000af9801eb49e84002e8005071005ab811a448ea6234711ab88f9deb4002fb000d2b00177423645994002d93308005b0002be67a1000be00118c40141a0f4a001748031bc8067180d2228d914719a228005c2001a30345000b640080448d914718a208005c0001a32341000b600080400141f8052f880b3df4121268 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_46 : verify 16801804 (readRows [16, 16, 8, 4, 4, 2, 1, 1]) 30 [] [] 0x348888fac8e226b21645000bc80034c48d9146d09a28005b4001a3211a388d5c47cef5a0017d800695800bba1984002f3002a580047b00064fd11e44d742e8a0017d00069c91b228da1345000b6800346423c711f391c44d642c8a001790006989984002f0002033002a7c3b08005f6007ab000b57000efea01d9a211f591c448ea647e37a5000be40034a4005dc08d914719a368d046a88a001710006888d04002da002021002a5808d1c46ae23e77ad000bec0034ac005dd0cca0017980152c80327880463e88f2247e335d19af95914002f2000d113a08005f40040620054f046c8a38cd1b468235445000b880034446820016d00101080152c0478e23e723889ac8cd7cae8a0017d0006889904002f20020303328005e2006666007af8765000bec014164022be40315d4058740 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_47 : verify 16801804 (readRows [24, 16, 8, 4, 4, 2, 1, 1]) 30 [] [] 0x47d6691146c8a3684d14002da000d1911c44d642c8a001790006988468e23e723c891f45a84002e8000d393b08005f00040760054e8661000bcc00f5c0016a6001df448d914719a368d046a88a001710006888d04002da002021002a5811c448fc66b23234891f45046a8e11445000b8488200170000af10d14002da3a08005f40063700077d26a1000ba0013b44c82001790030fc8036180468e23e723c891f4da94002e9000d383b28005f20040760054e8665000bcc00f5c402e66403d04005f0d4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_48 : verify 16801804 (readRows [16, 8, 8, 6, 4, 2, 1, 1]) 30 [] [] 0x823523c89a4451c426ba1745000be8003480005d448d914718a388c8d22475123e8bd28005fa001a60002ed24162ac08005d8541000ba80057a0f0a0017e1d94002fb004ee11a28005a200c3c000d832341000b6001fc40029ae469114711a36451c626ba34162a0b1d5a4002eb000d2a11a45614002e92c08005d0002bd8765000becf020017e00225c9d04002fa0057a00061d91a08005b000e9c200fe2046c8a38cd1c42469123a9a0b1d604002ec2b08005d6002be20040504162ac28005d8545000ba80057a4f020017e1d84002fb0057a01a08005a000d54200e9b0345000b64021f44045ce0073768 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_49 : verify 16801804 (readRows [16, 16, 8, 6, 4, 2, 1, 1]) 30 [] [] 0x411a9a4451c428d91471991c44d642c8a00179000698847ce479135d0ba28005f4001a72761000be00080eccc200179801998002830802d4c0d14002d9006da00077d1236451c628e2323889ac8d904002f2000d3008f9c8f226ba3741000be80034e0eca0017c80101d9994002f30033310050611a28005a200c6c000db32341000b60020240042268 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_50 : verify 16801804 (readRows [24, 16, 8, 6, 4, 2, 1, 1]) 30 [] [] 0x823511f59a4451c428d91471991c44d642c8a00179000698847ce479123e8b508005d0001a72761000be00080eccc200179801998002830802d4c0d14002d9006da00077d1236451c628e2323889ac8d904002f2000d3008f9c8f2247d36a5000ba40034e0eca0017c80101d9994002f30033310050611a28005a200c6c000db32341000b600202400422d4044b68 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_51 : verify 16801804 (readRows [16, 16, 12, 8, 4, 2, 1, 1]) 30 [] [] 0x11639a4448e226b21645000bc80034c423d911f4918448f8282c546c888d5c47ceec20017d80069a9984002f30020182328005b2545000ba400efa888a001711e84002e80057b80061e13408005c000e9e800fe7a11eb88f9d1b228da1345000b68003464cc20016c00101980153e9e34002fb003d7c00ccb000e9d111c448fc66b2335f2ba28005f4001a22641000bc80080e400a9c023d911f4918448f8682c546c891f84d7ca23576a9000bd4cca001799914002d1001eb23a08005f4006370681000bc00112648c20016c1504002e800606a2208005c400e6f200fb40685000b840242d0026bf423d711f3a36451b4682b5230891d05a14002f43308005e0002bc2461000b80a82001740018d5001de88d04002da004ed83328005b200c3e600d87a78d000bec01fcf004a8c4059240097a8c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_52 : verify 16801804 (readRows [16, 16, 12, 8, 6, 2, 1, 1]) 30 [] [] 0x20ad5058e691146d0918448e226b21645000bc80034c4479135d0ba28005f4001a7211ac88fa48fc66be5060998c7d85fa9000bf4004fe8c8a001790013789e14002f93508005d00085780099ea23f19af9447b20c13318ffd3d520017a9e84002e8001cbd3c28005f8005f64745000be8010ae4d0a00178802ada1d84002fb00bb783308005e601c2e0465000b64a8a001749114002e20118e12308005c00257b0026c22238891f8cd6466be5745000be8003444c820017900101c801538047b223e9230891f0d1b2247e135f28304cc63ff4f548005ea7a5000ba4eca0017d9994002f33228005a2006de4741000be80127e0d0200178002e6c9184002d82208005c400f1720105c0685000b840257d00280f48d9146d191844d7ca4791745000be4e820017c000afd1914002f22a28005d2445000b8800e9848c2001700026a8802bcc08c22479123f09af9446b20c13318fb0bf520017e9a94002e93328005e6745000b4400b8d4d020017a00209d1904002f2005430005e793c08005f0461000b60882001710041701194002e10095d93c68005f6020cf8036d62541000ba007e7400d008c0d29a8 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_53 : verify 16801804 (readRows [16, 16, 8, 4, 4, 2, 2, 1]) 30 [] [] 0x1a444458e8d9140d19a08005b4001a30358891f84d7466be511a388d5dac4002f5000d343328005e60040640054f2741000be800f5e0011ec46b2335f29ae44468e23576b1000bd40034d0cca0017980101c9d04002f800333a003d713208005e400a0e0015032018ad84708a088d104002e2000d201ac448fc26ba335f288d1c47d2f0a0017e0006999a14002f4002032002a793a08005f4007af0008f6235919af94d722234711f4bc28005f8001a66685000bd00080e4e820017c00199d001eb89904002f200507000a82100c56b019ad008b1d1b4281a3321000b640034606b2123f09ae8cd7c6234711abb588005ea001a68669000bcc0080c400a9e8e420017c801ebc0023d90d6466be335d088d1c46aed620017a80069a19a4002f300203a3908005f0006672007ae4621000bc40141c002a068235711f588f1c47d281a34119a0acd614002e9000d2100175a238c50446882001711084002e10015e01908005b00051b200a0e800b5767b1000bf001b6f401dfcc234711f488f5d034682334159ac28005d2001a42002eb44718a088d104002e22108005c2002bc0321000b6000a3640141ecf620017e8031be0036d99ac4002f40080b501089001d3ec238850446842001708006900d64247e135d19af8c468e23e9789000bf00034ccd120017a00101880153d1c84002f9003d780047b21ac8cd7c66ba111a388fa5e24002fc000d333448005e8004074721000be000cce400f5c8c4200178802838005411046b223eb11e388f9d044682334161ab28005d2001a32002ec44718a068cd04002da1908005b2002bb0421000b8000a3840141cc016af0f5a0017d8036de803bfa0468e23e711eca088d046682c3565000ba4003464005d888e3140d19a08005b4321000b640057608420017000147080283e1eb4002fd00637b006db43568005e601016a23a891f84d746e820017d1c84002f90015f80020351ac8d904002f23108005e2002be04151aa08005d4521000ba40057a00187b005c14008eeac107e20 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_54 : verify 16801804 (readRows [17, 16, 8, 4, 4, 2, 2, 1]) 30 [] [] 0x8fc2691135c89ac8cd7ca8d9140d19a08005b4001a3011a3a3845a14002e13408005c0002be8665000bcc00a3640118e80141c4c82001790031bc8036c80d6466be335d0a368503466420016c80068c0468e8e21689000b88d0200170000afa19a4002f30028da00463a3208005a000b27200c6e4621000bc401d92003d0c0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_55 : verify 16801804 (readRows [24, 16, 8, 4, 4, 2, 2, 1]) 30 [] [] 0x11f59a4451b2281a3341000b6800346022c711eca0a8d058647d14718a08d447ced5a001799d84002fb0015e21a08005b40051b0781000b80e820017d00225c1504002e80057a10061ea2b28005d200e9f800fe5611a388fa4d6226b23641000bc80034c0cca0017880101e0015399ac4002f4003d6c00cc9900e9d02068d046a8da14718a208005c0001a20321000b6000808800a96422c711eca0a8d058a47d14718a08cc47ced5a001799d84002fb1a08005a0003d42321000b6400c660f02001701c84002f9004d782908005d000c0c400d552569000ba801f6f0021fac234711f49ac8cd64247e14718bc08005c0341000b60e420017c800f5c0014681884002f0003bf13348005e4009df800b2666b1000bd001b0b004106804fa2008e2d4 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_56 : verify 16801804 (readRows [24, 17, 8, 4, 4, 2, 2, 1]) 30 [] [] 0x47e123f59a444d62282a346c8a068cd04002da000d18238450446882001710006900458e23d74718a08d4181320c25f7d94002f93c08005f8003934441000b8800be80ec20016c00215d8026761046a8e3111e383026418722ec48005d8785000be40072f0ec20017d8017cc1104002e00042a22b48005b400ab56685000bd002ed84cca001798070ac9aa4002f22a08005d00220546a5000ba4e820017d0095f8809b0810346823546d0a38c5104002e0000d101908005b00040440054b2116388f651c62823347109ac8505460c099061c8bf120017d1a24002f43348005e66a5000bc400b8a4ad2001751d84002fb2b08005d000a56400b9c4341000b4001bf846420016c80416c1e04002e00095fc00a02b1ac85054682234119a38c4478e0c0990612fbed20017d1a94002f12b28005d6004af6781000bf000e1806420016c0025ac802ad11614002e12908005d000e2d26a9000ba8cd20017980469911c628223441000b8884200170800af00d04002d80028d03588005e8019dd802fe34721000be40709200c22d40c4be0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_57 : verify 16801804 (readRows [16, 16, 8, 8, 4, 2, 2, 1]) 30 [] [] 0x47e1116391d04468e23596ad000bd40034cc005d80691135889ae8cd7ca8223689000b88d0a00170800af900101c9d04002fa003331003d501ae8cd7c66b214111b448005c4685000b840057c8e820016800147880199d1c84002f90046080093b400bb2b11d4446b223eb7a1000bf40034d0005da0691135889ae8cd7ca82a36a9000ba8d4a00174800af900101c9d04002fa003331003d501ae8cd7c66b214151b548005d46a5000ba40057c8e820016800147880199d1c84002f90046080093b500bb2301867808b1c8f8223c711ecbd68005fa001a76002ec034889ae44d6466be54111bc48005c4785000b840057e80080c4c820017900199c801ea80d6466be335d0a088de24002e23c28005c2002bf4641000b4000a3e400ccc8c42001788023040049de1034682334151a0b14468e23596ad000bd40034cc46c13488a3644d04002d8000d10290800590004050681000b8000ccd0014188016aa4ad2001750036d0803bed1054682c3411a88d1c46b2d5a0017a80069988d82691146d09908005b0001a10541000b400080a0d020017000199a00283115a4002da006361006daa2b28005d201013202117003935623e888f6447d6d420017a80069e000bb40d2226b9135919af950546f52001751e94002e90015fa0020313208005e4006672007aa035919af8cd74282a37a9000ba8f4a00174800afd1904002d00028f90033323108005e2008c1001277a40d1a0acd044682c511ab88d65a34002f4000d3311b04d2228d91341000b60003440842001640010101a84002e800333500506a005aa12348005c400db5200efb44111a0b0d056a235711acb468005e8001a6623609a4451b426420016c0006841104002d00020203508005d000666a00a0d4469000b68018da401b6888ca0017080404c8d2226b2335f2ba08005f4001a62641000bc80080406b2335f1b908005f2001a64621000bc40080200141ac057be0087f8c0fe6c0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_58 : verify 16801804 (readRows [17, 16, 8, 8, 4, 2, 2, 1]) 30 [] [] 0x8fc281a33488a3644d04002d8000d101ac8cd7c66ba123e091f648fd2d020017a00069e800bb010446f12001711e14002e10015fc3b48005f6669000bcc013be8c82001680030fc8036191884002f1007f08009c5a1a444d7428da135919af8c8f8247d923f4b408005e8001a7a002ec04111bc48005c4785000b840057f0cd2001799d94002fb004ef90059323108005e200d834321000b6001fce80225206b2335f29ae448f8247d923f4b408005e8001a7a002ec04111bc48005c4785000b840057f0eca0017d9994002f3004ef931080059000c3f400d862641000bc801fc400462640714c0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_59 : verify 16801804 (readRows [16, 16, 12, 8, 4, 2, 2, 1]) 30 [] [] 0x22c73488a364503466820016d00068c1044682c3415a9ac448e8247e135d19af95a24002f2000d393a08005f40040700054e800696235919af94d72247c1789000bf00034e4e820017c00101d0015389904002f2003d702a08005d00115d4469000b68882001700053548058711194002e100c3d900e1102368503466420016c80068c1044682c541599ac848e8247e135d19af8da14002f1000d3a3908005f20040700054e800696435919af8cd74247c1785000bf00034e8e420017c00101c8015391884002f1003d702908005d00115d2465000b648420017000535500587091a4002e200c3da08d6447d223d711f3a0a8d056682c3465000b84003464005da86b2335f1bd28005f2001a646a5000bc4a4200174001474802839802d5e9e34002fb006dbc0077f508d5c47ce23d94151a0acd05868ca0017080068c800bb50d6466be37a5000be40034c8d4a001789484002e80028e900507d3c68005f800c6f600db6a68d000bcc0202d004224007be200b838c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_60 : verify 16801804 (readRows [17, 16, 12, 8, 4, 2, 2, 1]) 30 [] [] 0x47e111639a444d7226b2335f2a364503466820016d00068c1044682c323e0bc48005f8441000b800057a40080888ca0017080198c80283d002d589904002f2006db90077d01ac8cd7c66ba146d0a068cc84002d9000d182088d058a47c1785000bf084200170000af500101091a4002e200331a00507a3208005a000c6f200db64621000bc402022004228c044bc0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_61 : verify 16801804 (readRows [16, 8, 8, 4, 4, 3, 2, 1]) 30 [] [] 0x691111f5a368d04668e214718a0acc458eb0a0017600069488ea247d17c1000be00034c0ac200174001015801eac0023d11084002e0005aa10064da236851c628e23416188b1d594002eb000d2911d448fa2f820017c0006981604002e800202c003d622108005c200a0c000b534321000b6001b664038af88da34119a38851c62833311a3b428005e8001a6223a8a0acd584002eb2908005d2002bd0661000bc000a3cc011860014188842001700031b08036cd11b428e314711a0d0c468ecca0017980069888ea282c3581000bb0a4200174800af41a04002f00028f40046222108005c200b24000c6b4321000b6001d96403d0f4079b20 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_62 : verify 16801804 (readRows [16, 16, 8, 4, 4, 3, 2, 1]) 30 [] [] 0xd22223eb46d0a368cc84002d9000d181ac848ea247e17a1000be00034a0005dc86b2335f19ae84468e235711f3bb48005f6001a56002ee8669000bccf4a0017480199d1c84002f80046390050723108005e200c6e00115b401507a46d0a368cc84002d9000d181ac84d646c42001788006980468e23e735d09ae8dc84002f9000d383b48005f40040760054e8669000bcc00f5c8016a6801dfd404c020 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_63 : verify 16801804 (readRows [24, 16, 8, 4, 4, 3, 2, 1]) 30 [] [] 0xd22223eb46d0a368cc84002d9000d182388d04668e31416188b1d594002eb000d2911f44478e23e96b1000bd00034ecf020017e1c84002f90028f82c08005d00077d800b240321000b6001b06401d9888e214718a0acc458eb0a0017600069488fa223c711f3b568005e6001a78761000bece420017c80147c1584002e8003beb1908005b200c3b000d844421000b8001fc84041668048bd404b420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_64 : verify 16801804 (readRows [16, 16, 8, 8, 4, 3, 2, 1]) 30 [] [] 0xd2226b2123f09ae8cd7c6474111ac88fa5e04002fc000d3500176020b0c8d8247516a5000bd4003480a42001740010149a14002e1003334005ab10064fa3908005f200eff001046435919af8cd74247c111ec88fa5a04002f4000d3d00176020b0c8d8247d17a5000bf4003480a42001740010149e14002e100333c005aba3908005f000db7200efe4621000bc4022bc0047420 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_65 : verify 16801804 (readRows [16, 16, 12, 8, 4, 3, 2, 1]) 30 [] [] 0x1a444458e6b2123f09ae8cd7c6474111ac88fa5e04002fc000d3500176020b0c46aed1a001799a94002f52908005d0003d52685000b8400c6d00164c4018de8e420017c803b3c0040590d6466be335d091f0447b223e9681000bd00034f4005d8082c311ebbc68005f67a5000bf4a4200174000f549e14002e10031bc00593a3908005f000d87200ece4621000bc40225c004688c049120 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_66 : verify 16801804 (readRows [17, 16, 8, 8, 4, 4, 2, 1]) 30 [] [] 0x23f0a068d04462235465000b8c003484235923f591b048f82233511aaa34451b426420016c0006841504002d000202a002a733448005e4007af8008f50681000b80016af40193d046c123e8a34451b426420016c0006841104002d000203d002a603508005d0007aea0164c4019f32111a88b1d046682c3565000ba400346488a00170801015801531046b247eb236091f04466a235746d0ab08005b0641000b400057ac0080c8d1a0017980199e001eb41a04002e000507d005ab411b048fa28da146c89ae44458a233511a2b408005e8001a66641000bc80080a88820017100199c801eac8884002c80050502308005b000c6fa00db406a1000ba00202d403ad8c0497440816c0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_67 : verify 16801804 (readRows [16, 16, 8, 8, 6, 4, 2, 1]) 30 [] [] 0x2068c8fc2474111ac88fa5e04002fc000d3500176020ad4458a8233416188d5447ca8da12360ab08005d0461000b80005760e820016800147d00199a9a24002f20046290050632228005c200c6c400db564159a0b0d046a6b1135f1b908005f2001a10685000bc400808c88a00171001990801eb59514002e900506a00ce3400f5b808f6447d246c123e0bd08005f0001a50681000b800080d000a9f482b51162a08cd058623d511f2a36848d82ac2001741184002e00015d83208005a00051e400667a789000be80118a401418c88a001708031b10036d59056682c3411a9af8d1b226b912360ab08005d0461000b800057e0008060c42001640019989e14002f90046232228005c400b24200c6d6545000ba401d9a803d0f004bac008d144 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_68 : verify 16801804 (readRows [17, 16, 8, 8, 6, 4, 2, 1]) 30 [] [] 0x11f85034647c123ec91fa5a04002f4000d3d001760208cd046a88a001710006909056a22c5416188d5446b2d120017a00069908d8247d146d0a308005b0441000b400057f4008080d420017400199a9e24002fa0059292228005c200d84400ecd64159a0b0cd7226be3621000bc4003420f0a0017c9114002e20028e100332b2a28005d2008c5478d000bec03558c03caf00468440491c0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_69 : verify 16801804 (readRows [16, 16, 8, 8, 6, 4, 3, 1]) 30 [] [] 0x236451b466b1123f088f948e82234511ac88fa5e04002fc000d350017620021a011d4446aa23eb7a1000bf40034a8005da08235116291b0447b20c0070f257bd1a001798009fe1e84002fd2b08005d6005f50461000b80010aa801338c23d92360a0b1c1801e562c67ab4002f33d48005d4003956461000b8c00be80f420017400215e9e24002fc0055a23528005d20176ea685000b8403aed0e8a0017c9d04002d0012efa3228005e4761000bec052ae00553c423d911f491b048f82f420017c0006941a04002e0002034002a7d20ad4458a46c111ac9ae448fa223e506007958da1fad000becf4a001749914002f10025723a28005f4445000b840104f4012de4f020017c002f3a9a04002f42308005c6441000b40020b80ac200174004af10050158d72223e511ac88fac8d8282c706003879545f8d000becd1200171000e519584002eb002fa83408005c000857a0099e86a9000bd4f0a001709914002f13208005a000f464745000be80234e446c1416388d6447d6f420017e80069a1a84002f50020232b08005d6541000b4000efa0f02001701d84002fb0057b82a28005d201fb54035bf8661000bcc07c4c00d58440d8160 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma cert1_70 : verify 16801804 (readRows [17, 16, 8, 8, 4, 4, 3, 2]) 30 [] [] 0x6b9135f1a3445034223354110888d5184002e3000d2020a84456aac200175800694046b247e9416088b1c17ffde668f7e24002fa3d08005fa003946561000bac00bea0f020017000215e00267a8458e82c123ec82fffbccd0cf568005ea7a9000be80072f4f020017e0017d01584002e80042ab3468005c600ab68545000ba402eda888a001708070b11994002d93308005e0022066645000bc8ec20017d8095ec009b088446a22c74118a0b05584002e8000d182208005c00040560054c411ac91fad058222c546c8a0ac4466a0bffef32aa3f5a0017d9914002d1001cb23328005e6565000ba48ca001709e04002fc3408005e000a55600b9b2461000b6001bfa8882001710041701e84002e80095fd00a03423644466a22b51162a0b048fb20bffef32fb3f1a0017d9a24002f4001cbc3d08005fa005f50441000b80010a880133acd52001751914002d13208005e000e2e4665000bcc8ca0017080468c9058222b5561000baca8200175000af41184002e00028d83528005d2019dea02fe46741000be80709400c22c40c4be0 = true := by decide +kernel
set_option maxHeartbeats 0 in
lemma resolve1 (l : Layout P 16801804 r) (ha : Small P) (ht : P.CliqueFree 3) (hr : ∀ x, r x < 32)
    (ord : Monotone r) : Target P := by
  have h := exhaustive l ha ht hr ord _ _ _ coverage1
  simp only [cases1,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e
  · exact solve l ha ht _ _ e cert1_0
  · exact solve l ha ht _ _ e cert1_1
  · exact solve l ha ht _ _ e cert1_2
  · exact solve l ha ht _ _ e cert1_3
  · exact solve l ha ht _ _ e cert1_4
  · exact solve l ha ht _ _ e cert1_5
  · exact solve l ha ht _ _ e cert1_6
  · exact solve l ha ht _ _ e cert1_7
  · exact solve l ha ht _ _ e cert1_8
  · exact solve l ha ht _ _ e cert1_9
  · exact solve l ha ht _ _ e cert1_10
  · exact solve l ha ht _ _ e cert1_11
  · exact solve l ha ht _ _ e cert1_12
  · exact solve l ha ht _ _ e cert1_13
  · exact solve l ha ht _ _ e cert1_14
  · exact solve l ha ht _ _ e cert1_15
  · exact solve l ha ht _ _ e cert1_16
  · exact solve l ha ht _ _ e cert1_17
  · exact solve l ha ht _ _ e cert1_18
  · exact solve l ha ht _ _ e cert1_19
  · exact solve l ha ht _ _ e cert1_20
  · exact solve l ha ht _ _ e cert1_21
  · exact solve l ha ht _ _ e cert1_22
  · exact solve l ha ht _ _ e cert1_23
  · exact solve l ha ht _ _ e cert1_24
  · exact solve l ha ht _ _ e cert1_25
  · exact solve l ha ht _ _ e cert1_26
  · exact solve l ha ht _ _ e cert1_27
  · exact solve l ha ht _ _ e cert1_28
  · exact solve l ha ht _ _ e cert1_29
  · exact solve l ha ht _ _ e cert1_30
  · exact solve l ha ht _ _ e cert1_31
  · exact solve l ha ht _ _ e cert1_32
  · exact solve l ha ht _ _ e cert1_33
  · exact solve l ha ht _ _ e cert1_34
  · exact solve l ha ht _ _ e cert1_35
  · exact solve l ha ht _ _ e cert1_36
  · exact solve l ha ht _ _ e cert1_37
  · exact solve l ha ht _ _ e cert1_38
  · exact solve l ha ht _ _ e cert1_39
  · exact solve l ha ht _ _ e cert1_40
  · exact solve l ha ht _ _ e cert1_41
  · exact solve l ha ht _ _ e cert1_42
  · exact solve l ha ht _ _ e cert1_43
  · exact solve l ha ht _ _ e cert1_44
  · exact solve l ha ht _ _ e cert1_45
  · exact solve l ha ht _ _ e cert1_46
  · exact solve l ha ht _ _ e cert1_47
  · exact solve l ha ht _ _ e cert1_48
  · exact solve l ha ht _ _ e cert1_49
  · exact solve l ha ht _ _ e cert1_50
  · exact solve l ha ht _ _ e cert1_51
  · exact solve l ha ht _ _ e cert1_52
  · exact solve l ha ht _ _ e cert1_53
  · exact solve l ha ht _ _ e cert1_54
  · exact solve l ha ht _ _ e cert1_55
  · exact solve l ha ht _ _ e cert1_56
  · exact solve l ha ht _ _ e cert1_57
  · exact solve l ha ht _ _ e cert1_58
  · exact solve l ha ht _ _ e cert1_59
  · exact solve l ha ht _ _ e cert1_60
  · exact solve l ha ht _ _ e cert1_61
  · exact solve l ha ht _ _ e cert1_62
  · exact solve l ha ht _ _ e cert1_63
  · exact solve l ha ht _ _ e cert1_64
  · exact solve l ha ht _ _ e cert1_65
  · exact solve l ha ht _ _ e cert1_66
  · exact solve l ha ht _ _ e cert1_67
  · exact solve l ha ht _ _ e cert1_68
  · exact solve l ha ht _ _ e cert1_69
  · exact solve l ha ht _ _ e cert1_70

lemma pull {α β : Type} {G : SimpleGraph α} (ht : G.CliqueFree 3) (f : β → α) :
    (G.comap f).CliqueFree 3 := by
  by_contra h
  let e := topEmbeddingOfNotCliqueFree h
  have a (i j : Fin 3) (ne : i ≠ j) : G.Adj (f (e i)) (f (e j)) := e.map_adj_iff.mpr ne
  have b := a 1 2 (by decide)
  exact G.isIndepSet_neighborSet_of_triangleFree ht _ (a 0 1 (by decide)) (a 0 2 (by decide)) b.ne b

end Five
open Five SimpleGraph Finset in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H3 := by
  classical
  intro Q hm _ ha _
  let w (i : Fin 13) : ℕ := if i.val < 5 then 2 else 1
  let b (x : Fin 18) : Fin 13 := ⟨if x.val < 10 then x.val/2 else x.val-5,by split <;> omega⟩
  change ∀ A : Finset (Fin 13), Q.IsIndepSet A → (∑ i ∈ A, w i) ≤ 6 at ha
  let P := Q.comap b
  have ht : P.CliqueFree 3 := pull hm.prop b
  have small : Small P := by
    intro S h
    let A := S.image b
    have ai : Q.IsIndepSet A := by
      intro i a j c _ e
      obtain ⟨x,hx,rfl⟩ := mem_image.mp a
      obtain ⟨y,hy,rfl⟩ := mem_image.mp c
      exact h hx hy (fun eq => e.ne (congrArg b eq)) e
    have hc (i : Fin 13) : (univ.filter fun x => b x = i).card = w i :=
      OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.canonicalCards 13 (by decide) (by decide) i
    calc
      S.card ≤ (univ.filter fun x => b x ∈ A).card := card_le_card fun x hx =>
        mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ hx⟩
      _ = ∑ i ∈ A, w i := by rw [← sum_card_fiberwise_eq_card_filter]; simp only [hc]
      _ ≤ 6 := ha _ ai
  let g : V ↪ Fin 13 := ⟨fun i => ⟨i.val,by omega⟩,fun _ _ e => Fin.ext (congrArg (@Fin.val 13) e)⟩
  have a6 (A : Finset V) (h : (Q.comap g).IsIndepSet A) : (∑ _i ∈ A, 2 : ℕ) ≤ 6 := by
    have ai : Q.IsIndepSet (A.map g : Finset (Fin 13)) := by
      intro i a j c ne e
      obtain ⟨x,hx,rfl⟩ := mem_map.mp a
      obtain ⟨y,hy,rfl⟩ := mem_map.mp c
      exact h hx hy (fun eq => ne (congrArg g eq)) e
    have H := ha _ ai
    rw [sum_map] at H
    have wg (i : V) : w (g i) = 2 := if_pos (show i.val < 5 by omega)
    simpa only [wg] using H
  obtain ⟨m,mem,f,adj⟩ := classify _ (pull hm.prop g) a6
  let u0 (i : V × D) : Fin 18 := ⟨2*(f i.1).val + i.2.val,by omega⟩
  have inj : Function.Injective u0 := by
    intro i j e
    have q := congrArg Fin.val e
    simp only [u0] at q
    exact Prod.ext (f.injective (Fin.ext (by omega))) (Fin.ext (by omega))
  let u : V × D ↪ Fin 18 := ⟨u0,inj⟩
  let v : W ↪ Fin 18 := ⟨fun i => ⟨10+i.val,by omega⟩,by intro i j h; have := congrArg Fin.val h; simp at this; exact Fin.ext this⟩
  have bu (i : V × D) : b (u i) = g (f i.1) := by
    apply Fin.ext
    change (if (u0 i).val < 10 then (u0 i).val/2 else (u0 i).val-5) = (f i.1).val
    simp only [u0]; split <;> omega
  choose r hr row using fun x : W => encode 5 (fun i => decide (Q.Adj (b (v x)) (g (f (Fin.ofNat 5 i)))))
  have layout : Nonempty (Layout P m r) := by
    refine ⟨⟨u,v,?_,?_,?_⟩⟩
    · intro i x e
      have : 2*(f i.1).val + i.2.val = 10+x.val := congrArg Fin.val e
      omega
    · intro i j
      change Q.Adj (b (u i)) (b (u j)) ↔ _
      rw [bu,bu]; exact adj _ _
    · intro x i
      change Q.Adj (b (v x)) (b (u i)) ↔ (r x).testBit i.1.val = true
      rw [bu,row _ _ i.1.isLt,decide_eq_true_eq]
      have hh : Fin.ofNat 5 i.1.val = i.1 := Fin.ext (Nat.mod_eq_of_lt i.1.isLt)
      rw [hh]
  obtain ⟨l⟩ := layout
  let e := Tuple.sort r
  let l' : Layout P m (r ∘ e) := ⟨l.u,e.toEmbedding.trans l.v,fun i x => l.sep i (e x),l.core,fun x => l.row (e x)⟩
  rcases shortlist l small ht hr mem with rfl|rfl
  · exact resolve0 l' small ht (fun x => hr (e x)) (Tuple.monotone_sort r)
  · exact resolve1 l' small ht (fun x => hr (e x)) (Tuple.monotone_sort r)
