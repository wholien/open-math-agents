import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib
-- Credit: @wholien
/- Keep six pairs of twins, treating every remaining vertex separately.
Classify the six representatives up to permutation, then bound the number
of remaining vertices in each of a few intersecting families of rows.
Only a six-cycle survives. -/
namespace Weighted
open SimpleGraph Finset

def bit (m i j : ℕ) := m.testBit (10 * min i j + max i j)
def idx (c i : ℕ) := (c / 16 ^ i) % 16
def grow (n m r i j : ℕ) :=
  if max i j = n then r.testBit (min i j) else bit m i j
def Realizes (Q : SimpleGraph (Fin 6)) (n : ℕ) (L : List ℕ) :=
  ∃ m ∈ L, ∃ f : ℕ → Fin 6, (∀ i < n, (f i).val < n ∧ ((f i).val < 6 ↔ i < 6)) ∧
    ∀ i < n, ∀ j < n, i ≠ j → f i ≠ f j ∧ (Q.Adj (f i) (f j) ↔ bit m i j = true)

def check (n m r : ℕ) (N : List ℕ) (c : ℕ) : Bool :=
  let e := grow n m r
  let p := idx (c/16)
  if c % 16 = 0 then decide (p 0 ≤ n ∧ p 1 ≤ n ∧ p 2 ≤ n ∧
    p 0 < p 1 ∧ p 1 < p 2 ∧ e (p 0) (p 1) ∧ e (p 0) (p 2) ∧ e (p 1) (p 2))
  else if c % 16 = 1 then decide (n < 6 ∧ ∀ i < (4 : ℕ), p i ≤ n ∧
    ∀ j < (4 : ℕ), i ≠ j → p i ≠ p j ∧ e (p i) (p j) = false)
  else
    let q := idx (c/512)
    let M := N[(c/16)%32]?.getD 0
    decide (M ∈ N ∧ ∀ i < n+1, q i ≤ n ∧ (q i < 6 ↔ i < 6) ∧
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
lemma step {Q : SimpleGraph (Fin 6)} (ht : Q.CliqueFree 3)
    (ha : ∀ A : Finset (Fin 6), Q.IsIndepSet (A : Set _) → (∑ _i ∈ A, 2 : ℕ) ≤ 6)
    {n : ℕ} (hn : n ≤ 5)
    {L N : List ℕ} (tbl : Table n L N) (old : Realizes Q n L) : Realizes Q (n+1) N := by
  obtain ⟨m,hm,f,hf,hg⟩ := old
  let x : Fin 6 := ⟨n,by omega⟩
  let g (i : ℕ) := if i = n then x else f i
  have gy : ∀ i ≤ n, (g i).val ≤ n ∧ ((g i).val < 6 ↔ i < 6) := by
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
    have hi : Q.IsIndepSet (univ.image z : Finset (Fin 6)) := by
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
def L6 : List ℕ := [33570824, 33570856, 33603624, 33603608, 33603640, 34359787544, 34393341976, 50380808, 50380840, 50380856, 34410119192, 50372632, 50372664, 50389048, 58777656]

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

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row5_0 : ∀ r < 2^5, ∃ c, check 5 16392 r L6 c = true :=
  row_ok 5 16392 L6 [0x52101,0x53211,0x54201,0x54321,0x2468a02,0x2468a12,0x20486a12,0xa6840222,0x52101,0x5300,0x54201,0x5300,0xa2048612,0x5300,0xa0846222,0x5300,0x52101,0x53211,0x5410,0x5410,0xa0246812,0xa6240822,0x5410,0x5410,0x52101,0x5300,0x5410,0x5300,0xa0246822,0x5300,0x5410,0x5300] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row5_1 : ∀ r < 2^5, ∃ c, check 5 16408 r L6 c = true :=
  row_ok 5 16408 L6 [0x52101,0x53211,0x54321,0x54321,0x426a812,0x2468a22,0x2468a32,0x2468a42,0x52101,0x5300,0x2648a52,0x5300,0xa0246832,0x5300,0xa0246862,0x5300,0x52101,0x5400,0x5410,0x5400,0x86420a22,0x5400,0x5410,0x5400,0x52101,0x5300,0x5410,0x5300,0xa0246842,0x5300,0x5410,0x5300] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row5_2 : ∀ r < 2^5, ∃ c, check 5 16793608 r L6 c = true :=
  row_ok 5 16793608 L6 [0x52101,0x53211,0x204a6812,0x246a832,0x402a6812,0x426a832,0x2408a672,0xa8624082,0x52101,0x5300,0x8a042632,0x5300,0x8a024632,0x5300,0xa8024682,0x5300,0x52101,0x53211,0x5410,0x5410,0x5420,0x5420,0x5410,0x5410,0x52101,0x5300,0x5410,0x5300,0x5420,0x5300,0x5410,0x5300] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row5_3 : ∀ r < 2^5, ∃ c, check 5 16793624 r L6 c = true :=
  row_ok 5 16793624 L6 [0x52101,0x53211,0x86a40222,0x246a842,0x86a20422,0x426a842,0x8a624082,0x8a624092,0x52101,0x5300,0x8a042662,0x5300,0x8a024662,0x5300,0x8a0246a2,0x5300,0x52101,0x5400,0x5410,0x5400,0x5420,0x5400,0x5410,0x5400,0x52101,0x5300,0x5410,0x5300,0x5420,0x5300,0x5410,0x5300] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row5_4 : ∀ r < 2^5, ∃ c, check 5 24600 r L6 c = true :=
  row_ok 5 24600 L6 [0x52101,0x54321,0x54321,0x54321,0x2468a72,0x2468a82,0x20468a82,0x2468a92,0x52101,0x5300,0x5310,0x5300,0x68402a82,0x5300,0x5310,0x5300,0x52101,0x5400,0x5410,0x5400,0x86402a82,0x5400,0x5410,0x5400,0x52101,0x5300,0x5310,0x5300,0x68402a92,0x5300,0x5310,0x5300] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row5_5 : ∀ r < 2^5, ∃ c, check 5 16785432 r L6 c = true :=
  row_ok 5 16785432 L6 [0x52101,0x24a6822,0x204a6832,0x246a882,0x402a8632,0x428a682,0x2468ab2,0x2468ac2,0x52101,0x5300,0x5310,0x5300,0x6402a862,0x5300,0x5310,0x5300,0x52101,0x5400,0x8204a662,0x5400,0x5420,0x5400,0x5420,0x5400,0x52101,0x5300,0x5310,0x5300,0x5420,0x5300,0x5310,0x5300] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row5_6 : ∀ r < 2^5, ∃ c, check 5 16801816 r L6 c = true :=
  row_ok 5 16801816 L6 [0x52101,0x24a6842,0x204a6842,0x246a892,0x86a02482,0x246a8c2,0x2046a8c2,0x2468ad2,0x52101,0x5300,0x5310,0x5300,0x86402aa2,0x5300,0x5310,0x5300,0x52101,0x5400,0x5410,0x5400,0x5420,0x5400,0x5410,0x5400,0x52101,0x5300,0x5310,0x5300,0x5420,0x5300,0x5310,0x5300] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row5_7 : ∀ r < 2^5, ∃ c, check 5 25190424 r L6 c = true :=
  row_ok 5 25190424 L6 [0x52101,0x68a24092,0x68a04292,0x24a68d2,0x68a02492,0x42a68d2,0x240a68d2,0x2468ae2,0x52101,0x5300,0x5310,0x5300,0x5320,0x5300,0x5310,0x5300,0x52101,0x5400,0x5410,0x5400,0x5420,0x5400,0x5410,0x5400,0x52101,0x5300,0x5310,0x5300,0x5320,0x5300,0x5310,0x5300] (by decide +kernel)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
theorem row5_8 : ∀ r < 2^5, ∃ c, check 5 16801804 r L6 c = true :=
  row_ok 5 16801804 L6 [0x24a6852,0x24a6862,0x208a6462,0x246a8a2,0x420a8662,0x5200,0x4208a6a2,0x5200,0x680a2462,0x5300,0x5310,0x5300,0x6420a8a2,0x5200,0x5310,0x5200,0x802a4662,0x864a2a2,0x5410,0x5410,0x5420,0x5200,0x5410,0x5200,0x6802a4a2,0x5300,0x5310,0x5300,0x5420,0x5200,0x5310,0x5200] (by decide +kernel)

theorem tab5 : Table 5 L5 L6 := by
  intro m h
  simp only [L5,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact row5_0
  · exact row5_1
  · exact row5_2
  · exact row5_3
  · exact row5_4
  · exact row5_5
  · exact row5_6
  · exact row5_7
  · exact row5_8


lemma classify (Q : SimpleGraph (Fin 6)) (ht : Q.CliqueFree 3)
    (ha : ∀ A : Finset (Fin 6), Q.IsIndepSet (A : Set _) → (∑ _i ∈ A, 2 : ℕ) ≤ 6) :
    ∃ m ∈ L6, ∃ f : Fin 6 ↪ Fin 6, ∀ i j, Q.Adj (f i) (f j) ↔ bit m i.val j.val = true := by
  have b0 : Realizes Q 0 L0 := ⟨0,by simp [L0],fun _ => 0,by simp,by simp⟩
  have b1 := step ht ha (by decide : 0 ≤ 5) tab0 b0
  have b2 := step ht ha (by decide : 1 ≤ 5) tab1 b1
  have b3 := step ht ha (by decide : 2 ≤ 5) tab2 b2
  have b4 := step ht ha (by decide : 3 ≤ 5) tab3 b3
  have b5 := step ht ha (by decide : 4 ≤ 5) tab4 b4
  have b6 := step ht ha (by decide : 5 ≤ 5) tab5 b5
  obtain ⟨m,hm,f,_,hf⟩ := b6
  refine ⟨m,hm,⟨fun i => f i.val,?_⟩,?_⟩
  · intro i j e
    exact Fin.ext (by_contra fun h => (hf _ i.isLt _ j.isLt h).1 e)
  · intro i j
    by_cases h : i.val = j.val
    · have diag : ∀ a ∈ L6, ∀ x : Fin 6, bit a x.val x.val = false := by decide +kernel
      obtain rfl := Fin.ext h
      simp [diag m hm]
    · exact (hf _ i.isLt _ j.isLt h).2

abbrev V := Fin 6
abbrev D := Fin 2
def edge (m : ℕ) (i j : V) := bit m i.val j.val
def hits (r : ℕ) (i : V) := r.testBit i.val
def legal (m r : ℕ) := decide (∀ i j : V, hits r i → hits r j → edge m i j = false) &&
  decide (∀ i j k : V, i < j → j < k → edge m i j = false → edge m i k = false →
    edge m j k = false → hits r i ∨ hits r j ∨ hits r k)

structure Layout (P : SimpleGraph (Fin 18)) (m : ℕ) (r : V → ℕ) where
  u : V × D ↪ Fin 18
  v : V ↪ Fin 18
  sep : ∀ i x, u i ≠ v x
  core : ∀ i j, P.Adj (u i) (u j) ↔ edge m i.1 j.1 = true
  row : ∀ x i, P.Adj (v x) (u i) ↔ hits (r x) i.1 = true

variable {P : SimpleGraph (Fin 18)} {m : ℕ} {r : V → ℕ}
def Small (P : SimpleGraph (Fin 18)) := ∀ S : Finset (Fin 18), P.IsIndepSet S → S.card ≤ 6

lemma capacity (l : Layout P m r) (ha : Small P) (A B : Finset V)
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

lemma legal_of (l : Layout P m r) (ha : Small P) (ht : P.CliqueFree 3) (x : V) :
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
  change (∑ x : V, if covers (i,j,k) (r x) then 1 else 0 : ℕ) ≤ _
  rw [← Finset.card_filter]
  change B.card ≤ if j = k then 4 else 2
  by_cases e : j = k <;> simp [e] at H ⊢ <;> omega

def rejects (m : ℕ) (S : Finset Slot) (d : ℕ) := decide
  ((∀ s ∈ S, edge m s.2.1 s.2.2 = false) ∧ (∑ s ∈ S, price s) < 6*d ∧
    ∀ t : Fin 64, legal m t.val = true → d ≤ ∑ s ∈ S, score s t.val)

lemma reject (l : Layout P m r) (ha : Small P) (ht : P.CliqueFree 3) (hr : ∀ x, r x < 64)
    (S : Finset Slot) (d : ℕ) (h : rejects m S d = true) : False := by
  unfold rejects at h
  obtain ⟨a,b,c⟩ := of_decide_eq_true h
  have H := sum_le_sum (s := (univ : Finset V)) fun x _ => c ⟨_,hr x⟩ (legal_of l ha ht x)
  rw [Finset.sum_comm] at H
  have K := H.trans (sum_le_sum fun s hs => bound l ha ht s (a _ hs))
  exact b.not_ge (by simpa [V] using K)

set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
lemma only_cycle (l : Layout P m r) (ha : Small P) (ht : P.CliqueFree 3) (hr : ∀ x, r x < 64)
    (hm : m ∈ L6) : m = 50372632 := by
  simp only [L6,List.mem_cons,List.not_mem_nil,or_false] at hm
  rcases hm with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact (reject l ha ht hr ∅ 1 (by decide +kernel)).elim
  · exact (reject l ha ht hr {(3,1,5),(3,4,5)} 1 (by decide +kernel)).elim
  · exact (reject l ha ht hr {(2,5,5)} 1 (by decide +kernel)).elim
  · exact (reject l ha ht hr {(2,0,5),(3,0,5)} 1 (by decide +kernel)).elim
  · exact (reject l ha ht hr {(2,0,1),(3,4,5)} 1 (by decide +kernel)).elim
  · exact (reject l ha ht hr {(2,0,1),(2,0,5),(2,1,3),(2,3,4),(2,4,5)} 2 (by decide +kernel)).elim
  · exact (reject l ha ht hr {(1,4,5),(2,0,5),(2,1,3),(2,4,5),(3,0,5)} 2 (by decide +kernel)).elim
  · exact (reject l ha ht hr ∅ 1 (by decide +kernel)).elim
  · exact (reject l ha ht hr {(3,4,5)} 1 (by decide +kernel)).elim
  · exact (reject l ha ht hr {(3,4,5)} 1 (by decide +kernel)).elim
  · exact (reject l ha ht hr {(1,4,5),(2,4,5)} 1 (by decide +kernel)).elim
  · rfl
  · exact (reject l ha ht hr {(4,3,5),(3,4,5)} 1 (by decide +kernel)).elim
  · exact (reject l ha ht hr {(3,4,5)} 1 (by decide +kernel)).elim
  · exact (reject l ha ht hr ∅ 1 (by decide +kernel)).elim
def pattern (x : V) : ℕ := if x.val < 2 then 12 else if x.val < 4 then 18 else 33
def Target (P : SimpleGraph (Fin 18)) := ∃ e : Fin 10 ↪ Fin 18, ∀ i j, i < j →
  (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false → ¬P.Adj (e i) (e j)

set_option maxHeartbeats 0 in
lemma standardize (l : Layout P 50372632 r) (ha : Small P) (ht : P.CliqueFree 3)
    (hr : ∀ x, r x < 64) : Nonempty (Layout P 50372632 pattern) := by
  have tab : ∀ t : Fin 64, legal 50372632 t.val = true → t.val = 12 ∨ t.val = 18 ∨ t.val = 33 := by decide +kernel
  have h (x) : r x = 12 ∨ r x = 18 ∨ r x = 33 := tab ⟨_,hr x⟩ (legal_of l ha ht x)
  let c (a : ℕ) := (univ.filter fun x => r x = a).card
  have le (a : ℕ) (s : Slot) (hs : edge 50372632 s.2.1 s.2.2 = false)
      (hc : covers s a = true) (hp : price s = 2) : c a ≤ 2 := by
    have H := bound l ha ht s hs
    rw [hp] at H
    unfold c
    rw [card_filter]
    apply le_trans _ H
    apply sum_le_sum
    intro x _
    by_cases e : r x = a <;> simp [score,e,hc]
  have u := le 12 (2,0,1) (by decide) (by decide) (by decide)
  have v := le 18 (1,0,2) (by decide) (by decide) (by decide)
  have w := le 33 (0,1,2) (by decide) (by decide) (by decide)
  have tot : c 12 + c 18 + c 33 = 6 := by
    unfold c
    simp only [card_filter,← sum_add_distrib]
    calc
      _ = ∑ _x : V, (1 : ℕ) := by
        apply sum_congr rfl; intro x _; rcases h x with e|e|e <;> simp [e]
      _ = 6 := by simp [V]
  have eq (a : ℕ) : (univ.filter fun x => pattern x = a).card = c a := by
    by_cases x : a = 12
    · subst a; exact (by decide : (univ.filter fun x => pattern x = 12).card = 2).trans (by omega)
    by_cases y : a = 18
    · subst a; exact (by decide : (univ.filter fun x => pattern x = 18).card = 2).trans (by omega)
    by_cases z : a = 33
    · subst a; exact (by decide : (univ.filter fun x => pattern x = 33).card = 2).trans (by omega)
    have f (i) : r i ≠ a := by specialize h i; omega
    have g (i) : pattern i ≠ a := by unfold pattern; split_ifs <;> omega
    simp [c,f,g]
  let F (a : ℕ) : {x // pattern x = a} ≃ {x // r x = a} := Fintype.equivOfCardEq (by
    rw [Fintype.card_subtype,Fintype.card_subtype]; exact eq a)
  let e := Equiv.ofFiberEquiv F
  refine ⟨⟨l.u,e.toEmbedding.trans l.v,fun i x => l.sep i (e x),l.core,?_⟩⟩
  intro x i
  change P.Adj (l.v (e x)) (l.u i) ↔ _
  rw [l.row,show r (e x) = pattern x from Equiv.ofFiberEquiv_map F x]

abbrev Pos := (V × D) ⊕ V
def place (l : Layout P 50372632 pattern) : Pos ↪ Fin 18 :=
  ⟨Sum.elim l.u l.v,by
    rintro (i|i) (j|j) e
    · exact congrArg Sum.inl (l.u.injective e)
    · exact (l.sep i j e).elim
    · exact (l.sep j i e.symm).elim
    · exact congrArg Sum.inr (l.v.injective e)⟩

def avoid (a b c d : V) : Pos → Pos → Bool
  | .inl i, .inl j => !edge 50372632 i.1 j.1
  | .inl i, .inr j => !hits (pattern j) i.1
  | .inr i, .inl j => !hits (pattern i) j.1
  | .inr i, .inr j => decide ((i=a ∧ j=b) ∨ (i=b ∧ j=a) ∨ (i=c ∧ j=d) ∨ (i=d ∧ j=c) ∨
      ∃ k : V, hits (pattern i) k = true ∧ hits (pattern j) k = true)

def loc (w : ℕ) (i : Fin 10) : Pos :=
  let t := w / 18^i.val % 18
  if t < 12 then .inl (Fin.ofNat 6 (t/2),Fin.ofNat 2 t) else .inr (Fin.ofNat 6 (t-12))
def witness (a b c d : V) (w : ℕ) := decide ((List.ofFn (loc w)).Nodup ∧
    ∀ i j : Fin 10, i < j → (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false →
      avoid a b c d (loc w i) (loc w j) = true)

lemma two (l : Layout P 50372632 pattern) (ht : P.CliqueFree 3) (bad : ¬Target P)
    (a b c d : V) (w : ℕ) (hw : witness a b c d w = true) :
    P.Adj (l.v a) (l.v b) ∨ P.Adj (l.v c) (l.v d) := by
  by_contra! h
  unfold witness at hw
  obtain ⟨nd,H⟩ := of_decide_eq_true hw
  apply bad
  refine ⟨(⟨loc w,List.nodup_ofFn.mp nd⟩ : Fin 10 ↪ Pos).trans (place l),?_⟩
  intro i j lt mask e
  have z := H i j lt mask
  change P.Adj (place l (loc w i)) (place l (loc w j)) at e
  generalize loc w i = p, loc w j = q at z e
  cases p <;> cases q <;> simp only [avoid,Bool.not_eq_true',decide_eq_true_eq] at z
  · exact Bool.eq_false_iff.mp z ((l.core _ _).mp e)
  · exact Bool.eq_false_iff.mp z ((l.row _ _).mp e.symm)
  · exact Bool.eq_false_iff.mp z ((l.row _ _).mp e)
  · rcases z with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨k,u,v⟩
    · exact h.1 e
    · exact h.1 e.symm
    · exact h.2 e
    · exact h.2 e.symm
    · exact P.isIndepSet_neighborSet_of_triangleFree ht (l.u (k,0))
        ((l.row _ _).mpr u).symm ((l.row _ _).mpr v).symm e.ne e

set_option maxHeartbeats 0 in
lemma finish (l : Layout P 50372632 pattern) (ht : P.CliqueFree 3) : Target P := by
  by_contra bad
  have tri (i j k : V) (a : P.Adj (l.v i) (l.v j)) (b : P.Adj (l.v i) (l.v k))
      (c : P.Adj (l.v j) (l.v k)) : False := P.isIndepSet_neighborSet_of_triangleFree ht _ a b c.ne c
  have h1 := two l ht bad 0 2 0 3 206175615932 (by decide +kernel)
  have h2 := two l ht bad 0 2 1 2 207464312326 (by decide +kernel)
  have h3 := two l ht bad 0 2 1 3 206169946976 (by decide +kernel)
  have h4 := two l ht bad 0 3 1 2 206169947282 (by decide +kernel)
  have h5 := two l ht bad 0 3 1 3 208042520134 (by decide +kernel)
  have h6 := two l ht bad 1 2 1 3 206753823740 (by decide +kernel)
  have h7 := two l ht bad 0 4 0 5 624937675950 (by decide +kernel)
  have h8 := two l ht bad 0 4 1 4 627515068738 (by decide +kernel)
  have h9 := two l ht bad 0 4 1 5 624924448794 (by decide +kernel)
  have h10 := two l ht bad 0 5 1 4 624924449100 (by decide +kernel)
  have h11 := two l ht bad 0 5 1 5 628093276546 (by decide +kernel)
  have h12 := two l ht bad 1 4 1 5 625515883758 (by decide +kernel)
  have h13 := two l ht bad 2 4 2 5 1044988432362 (by decide +kernel)
  have h14 := two l ht bad 2 4 3 4 1046277128756 (by decide +kernel)
  have h15 := two l ht bad 2 4 3 5 1044971426106 (by decide +kernel)
  have h16 := two l ht bad 2 5 3 4 1044971426412 (by decide +kernel)
  have h17 := two l ht bad 2 5 3 5 1046855336564 (by decide +kernel)
  have h18 := two l ht bad 3 4 3 5 1045566640170 (by decide +kernel)
  grind only
lemma pull {α β : Type} {G : SimpleGraph α} (ht : G.CliqueFree 3) (f : β → α) :
    (G.comap f).CliqueFree 3 := by
  by_contra h
  let e := topEmbeddingOfNotCliqueFree h
  have a (i j : Fin 3) (ne : i ≠ j) : G.Adj (f (e i)) (f (e j)) := e.map_adj_iff.mpr ne
  have b := a 1 2 (by decide)
  exact G.isIndepSet_neighborSet_of_triangleFree ht _ (a 0 1 (by decide)) (a 0 2 (by decide)) b.ne b

end Weighted
open Weighted SimpleGraph Finset in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H2 := by
  classical
  intro n lo hi w b Q hm _ ha _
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
    have hc (i : Fin n) : (univ.filter fun x => b x = i).card = w i :=
      OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.canonicalCards n lo (by omega) i
    calc
      S.card ≤ (univ.filter fun x => b x ∈ A).card := card_le_card fun x hx =>
        mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ hx⟩
      _ = ∑ i ∈ A, w i := by rw [← sum_card_fiberwise_eq_card_filter]; simp only [hc]
      _ ≤ 6 := ha _ ai
  let g : V ↪ Fin n := ⟨fun i => ⟨i.val,by omega⟩,fun _ _ e => Fin.ext (congrArg (@Fin.val n) e)⟩
  have a6 (A : Finset V) (h : (Q.comap g).IsIndepSet A) : (∑ _i ∈ A, 2 : ℕ) ≤ 6 := by
    have ai : Q.IsIndepSet (A.map g : Finset (Fin n)) := by
      intro i a j c ne e
      obtain ⟨x,hx,rfl⟩ := mem_map.mp a
      obtain ⟨y,hy,rfl⟩ := mem_map.mp c
      exact h hx hy (fun eq => ne (congrArg g eq)) e
    have H := ha _ ai
    rw [sum_map] at H
    have wg (i : V) : w (g i) = 2 := if_pos (show i.val < 18-n by omega)
    simpa only [wg] using H
  obtain ⟨m,mem,f,adj⟩ := classify _ (pull hm.prop g) a6
  let u0 (i : V × D) : Fin 18 := ⟨2*(f i.1).val + i.2.val,by omega⟩
  have inj : Function.Injective u0 := by
    intro i j e
    have q := congrArg Fin.val e
    simp only [u0] at q
    exact Prod.ext (f.injective (Fin.ext (by omega))) (Fin.ext (by omega))
  let u : V × D ↪ Fin 18 := ⟨u0,inj⟩
  let v : V ↪ Fin 18 := ⟨fun i => ⟨12+i.val,by omega⟩,by intro i j h; have := congrArg Fin.val h; simp at this; exact Fin.ext this⟩
  have bu (i : V × D) : b (u i) = g (f i.1) := by
    apply Fin.ext
    change (if (u0 i).val < 2*(18-n) then (u0 i).val/2 else (u0 i).val-(18-n)) = (f i.1).val
    simp only [u0]; split <;> omega
  choose r hr row using fun x : V => encode 6 (fun i => decide (Q.Adj (b (v x)) (g (f (Fin.ofNat 6 i)))))
  have layout : Nonempty (Layout P m r) := by
    refine ⟨⟨u,v,?_,?_,?_⟩⟩
    · intro i x e
      have : 2*(f i.1).val + i.2.val = 12+x.val := congrArg Fin.val e
      omega
    · intro i j
      change Q.Adj (b (u i)) (b (u j)) ↔ _
      rw [bu,bu]; exact adj _ _
    · intro x i
      change Q.Adj (b (v x)) (b (u i)) ↔ (r x).testBit i.1.val = true
      rw [bu,row _ _ i.1.isLt,decide_eq_true_eq]
      have hh : Fin.ofNat 6 i.1.val = i.1 := Fin.ext (Nat.mod_eq_of_lt i.1.isLt)
      rw [hh]
  obtain ⟨l⟩ := layout
  obtain rfl := only_cycle l small ht hr mem
  obtain ⟨l'⟩ := standardize l small ht hr
  exact finish l' ht
