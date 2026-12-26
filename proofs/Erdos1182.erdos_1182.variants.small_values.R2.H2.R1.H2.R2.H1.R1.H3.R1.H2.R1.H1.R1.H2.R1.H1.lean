import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1
import Mathlib
-- Credit: @wholien
/-! Choose twins a,b and write X for the vertices outside the pair and their
common neighbourhood. X contains no independent five-set. Grow X one vertex
at a time up to relabelling, pruning whenever eight vertices together with
a,b give the required map. For each survivor cover the neighbourhood rows
by independent supersets and check sorted prefixes for a final embedding. -/
namespace Twin
open SimpleGraph Finset
abbrev V := Fin 18
abbrev G := SimpleGraph V
def target (P : G) := ∃ e : Fin 10 ↪ V, ∀ i j, i < j →
  (72057645653176374 : ℕ).testBit (i.val*10+j.val) = false → ¬P.Adj (e i) (e j)
def bit (m i j : ℕ) := m.testBit (12*i+j)
def digit (c i : ℕ) := (c >>> (4*i)) % 16
structure Context (P : G) (X : Finset V) (a b : V) : Prop where
  ht : P.CliqueFree 3
  bad : ¬ target P
  ne : a ≠ b
  ab : ¬P.Adj a b
  sep : ∀ x ∈ X, x ≠ a ∧ x ≠ b ∧ ¬P.Adj x a ∧ ¬P.Adj x b
  small : ∀ S : Finset V, P.IsIndepSet (S : Set V) → S.card ≤ 6
structure Copy (P : G) (X : Finset V) (n m : ℕ) (f : ℕ → V) : Prop where
  mem : ∀ i < n, f i ∈ X
  inj : ∀ i < n, ∀ j < n, i ≠ j → f i ≠ f j
  adj : ∀ i < n, ∀ j < n, i ≠ j → (P.Adj (f i) (f j) ↔ bit m i j = true)
def Has (P : G) (X : Finset V) (n : ℕ) (L : List ℕ) := ∃ m ∈ L, ∃ f, Copy P X n m f
variable {P : G} {X : Finset V} {a b : V} {n m : ℕ} {f : ℕ → V}
lemma noFive (ctx : Context P X a b) (v : Fin 5 → V) (hi : Function.Injective v)
    (hm : ∀ i, v i ∈ X) (ha : ∀ i j, i ≠ j → ¬P.Adj (v i) (v j)) : False := by
  let S := univ.image v
  have h : ∀ x ∈ S, x ≠ a ∧ x ≠ b ∧ ¬P.Adj x a ∧ ¬P.Adj x b := by
    intro x hx; obtain ⟨i,_,rfl⟩ := mem_image.mp hx; exact ctx.sep _ (hm i)
  have ind : P.IsIndepSet (insert a (insert b S) : Finset V) := by
    intro x hx y hy ne e
    simp only [mem_coe,mem_insert] at hx hy
    rcases hx with rfl|rfl|hx <;> rcases hy with rfl|rfl|hy
    · exact ne rfl
    · exact ctx.ab e
    · exact (h _ hy).2.2.1 e.symm
    · exact ctx.ab e.symm
    · exact ne rfl
    · exact (h _ hy).2.2.2 e.symm
    · exact (h _ hx).2.2.1 e
    · exact (h _ hx).2.2.2 e
    · obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      obtain ⟨j,_,rfl⟩ := mem_image.mp hy
      exact ha i j (fun eq => ne (congrArg v eq)) e
  have z := ctx.small _ ind
  have na : a ∉ insert b S := by simp [ctx.ne,show a ∉ S from fun u => (h _ u).1 rfl]
  rw [card_insert_of_notMem na,card_insert_of_notMem (fun u => (h b u).2.1 rfl),
    show S.card = 5 by simp [S,card_image_of_injective _ hi]] at z
  omega

def grow (n m r i j : ℕ) := if max i j = n then r.testBit (min i j) else bit m i j
def walk (n m : ℕ) (L : List ℕ) : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,_,_,_ => false
  | fuel+1,y,z,c =>
    let k := digit (c >>> 2) 0
    let p := digit (c >>> 2)
    if c%4 = 0 then
      let rest := c >>> 22
      decide (k < n ∧ bit m k k = false) && walk n m L fuel (y ||| 2^k) (z ||| (m >>> (12*k))) rest &&
        walk n m L fuel y (z ||| 2^k) (rest >>> ((c >>> 6)%65536))
    else if c%4 = 1 then decide (∀ i < (4:ℕ), p i < n ∧ z.testBit (p i) ∧
      ∀ j < (4:ℕ), i ≠ j → p i ≠ p j ∧ bit m (p i) (p j) = false)
    else if c%4 = 2 then
      let q := digit (c >>> 10)
      let M := L[(c >>> 2)%256]?.getD 0
      decide (M ∈ L ∧ (∀ i < n, y.testBit i ∨ z.testBit i) ∧ ∀ i < n+1, q i ≤ n ∧
        ∀ j < n+1, i ≠ j → q i ≠ q j ∧ grow n m y (q i) (q j) = bit M i j)
    else decide (∀ i : Fin 8, p i.val ≤ n ∧ ∀ j : Fin 8, i < j → p i.val ≠ p j.val ∧
      ((72057645653176374:ℕ).testBit (i.val*10+j.val) = false →
       if max (p i.val) (p j.val) = n then z.testBit (min (p i.val) (p j.val)) = true
       else bit m (p i.val) (p j.val) = false))

set_option maxHeartbeats 900000 in
lemma mapped (ctx : Context P X a b) (u : Fin 8 → V) (hu : Function.Injective u)
    (hm : ∀ i, u i ∈ X) (he : ∀ i j : Fin 8, i < j →
      (72057645653176374:ℕ).testBit (i.val*10+j.val) = false → ¬ P.Adj (u i) (u j)) : False := by
  let v (i : Fin 10) := if h : i.val < 8 then u ⟨i.val,h⟩ else if i.val = 8 then a else b
  have h (i j : Fin 10) (lt : i < j) : v i ≠ v j ∧
      ((72057645653176374:ℕ).testBit (i.val*10+j.val) = false → ¬P.Adj (v i) (v j)) := by
    unfold v; split <;> split
    · exact ⟨fun e => lt.ne (Fin.ext (congrArg (@Fin.val 8) (hu e))),he ⟨i.val,by omega⟩ ⟨j.val,by omega⟩ (by omega)⟩
    · split
      · exact ⟨(ctx.sep _ (hm _)).1,fun _ => (ctx.sep _ (hm _)).2.2.1⟩
      · exact ⟨(ctx.sep _ (hm _)).2.1,fun _ => (ctx.sep _ (hm _)).2.2.2⟩
    · split <;> try omega
      split <;> try omega
      exact ⟨ctx.ne,fun _ => ctx.ab⟩
    · omega
  exact ctx.bad ⟨⟨v,fun i j e => le_antisymm (le_of_not_gt fun t => (h j i t).1 e.symm)
    (le_of_not_gt fun t => (h i j t).1 e)⟩,fun i j lt => (h i j lt).2⟩

def Table (n : ℕ) (A L : List ℕ) := ∀ m ∈ A, ∃ c, walk n m L 13 0 0 c = true
set_option maxHeartbeats 3500000 in
lemma step (ctx : Context P X a b) {A L : List ℕ} (tbl : Table n A L)
    (size : n < X.card) (old : Has P X n A) : Has P X (n+1) L := by
  obtain ⟨m,mm,f,hf⟩ := old
  obtain ⟨x,hx,hnew⟩ := exists_mem_notMem_of_card_lt_card
    (show ((range n).image f).card < X.card from lt_of_le_of_lt (card_image_le.trans (card_range n).le) size)
  let g (i : ℕ) := if i = n then x else f i
  have gn : g n = x := by simp [g]
  have go (i) (h : i < n) : g i = f i := if_neg h.ne
  have gm : ∀ i ≤ n, g i ∈ X := by
    intro i hi; rcases hi.eq_or_lt with rfl|h; rwa [gn]; rw [go i h]; exact hf.mem _ h
  have gi : ∀ i ≤ n, ∀ j ≤ n, i ≠ j → g i ≠ g j := by
    intro i hi j hj ne; unfold g; split <;> split
    · omega
    · exact fun e => hnew (mem_image.mpr ⟨j,mem_range.mpr (by omega),e.symm⟩)
    · exact fun e => hnew (mem_image.mpr ⟨i,mem_range.mpr (by omega),e⟩)
    · exact hf.inj _ (by omega) _ (by omega) ne
  have ga (i j) (hi : i < n) (hj : j < n) (ne : i ≠ j) : P.Adj (g i) (g j) ↔ bit m i j = true := by
    rw [go _ hi,go _ hj]; exact hf.adj _ hi _ hj ne
  obtain ⟨c,h⟩ := tbl m mm
  suffices H : ∀ fuel y z c, walk n m L fuel y z c = true →
      (∀ i < n, y.testBit i = true → P.Adj (g i) x) →
      (∀ i < n, z.testBit i = true → ¬P.Adj (g i) x) → Has P X (n+1) L by
    exact H _ _ _ _ h (by simp) (by simp)
  intro fuel
  induction fuel with
  | zero => intro y z c h; contradiction
  | succ fuel ih =>
    intro y z c hw hy hz
    rw [walk] at hw; dsimp only at hw
    let p := digit (c >>> 2)
    split at hw
    · simp only [Bool.and_eq_true,decide_eq_true_eq] at hw
      obtain ⟨⟨⟨hk,diag⟩,yes⟩,no⟩ := hw
      let k := p 0
      by_cases e : P.Adj (g k) x
      · apply ih _ _ _ yes
        · intro i hi b; simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at b
          rcases b with b|b; exact hy _ hi b; rw [← b]; exact e
        · intro i hi b u; simp only [Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at b
          rcases b with b|b; exact hz _ hi b u
          have ne : k ≠ i := by
            intro eq; change bit m k i = true at b
            rw [← eq] at b; exact Bool.eq_false_iff.mp diag b
          exact P.isIndepSet_neighborSet_of_triangleFree ctx.ht x e.symm u.symm
            (gi _ hk.le _ hi.le ne) ((ga _ _ hk hi ne).mpr b)
      · apply ih _ _ _ no hy
        intro i hi b; simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at b
        rcases b with b|b; exact hz _ hi b; rw [← b]; exact e
    split at hw
    · have w := of_decide_eq_true hw
      let q (i : Fin 5) := if i.val = 4 then n else p i.val
      have bnd (i : Fin 5) : q i ≤ n := by
        unfold q; split; exact le_rfl; exact (w _ (show i.val < 4 by omega)).1.le
      have neq (i j : Fin 5) (ne : i ≠ j) : q i ≠ q j := by
        unfold q; split <;> split
        · omega
        · exact (w _ (show j.val < 4 by omega)).1.ne.symm
        · exact (w _ (show i.val < 4 by omega)).1.ne
        · exact ((w _ (show i.val < 4 by omega)).2.2 _ (show j.val < 4 by omega) (by omega)).1
      apply False.elim; apply noFive ctx (fun i => g (q i))
      · intro i j eq; by_contra ne; exact gi _ (bnd i) _ (bnd j) (neq i j ne) eq
      · exact fun i => gm _ (bnd i)
      · intro i j ne u; unfold q at u; split at u <;> split at u
        · omega
        · rw [gn] at u; have t := w _ (show j.val < 4 by omega); exact hz _ t.1 t.2.1 u.symm
        · rw [gn] at u; have t := w _ (show i.val < 4 by omega); exact hz _ t.1 t.2.1 u
        · have t := w _ (show i.val < 4 by omega); have s := w _ (show j.val < 4 by omega)
          obtain ⟨d,r⟩ := t.2.2 _ (show j.val < 4 by omega) (by omega)
          exact Bool.eq_false_iff.mp r ((ga _ _ t.1 s.1 d).mp u)
    split at hw
    · obtain ⟨mem,full,w⟩ := of_decide_eq_true hw
      have row (i) (hi : i < n) : P.Adj (g i) x ↔ y.testBit i = true :=
        ⟨fun u => (full _ hi).resolve_right (fun b => hz _ hi b u),hy _ hi⟩
      have adj (i j) (hi : i ≤ n) (hj : j ≤ n) (ne : i ≠ j) :
          P.Adj (g i) (g j) ↔ grow n m y i j = true := by
        unfold grow
        rcases hi.eq_or_lt with rfl|h
        · rw [gn,max_eq_left hj,min_eq_right hj,if_pos rfl,adj_comm,row _ (by omega)]
        rcases hj.eq_or_lt with rfl|t
        · rw [gn,max_eq_right hi,min_eq_left hi,if_pos rfl,row _ h]
        rw [if_neg (by omega)]; exact ga _ _ h t ne
      refine ⟨_,mem,fun i => g (digit (c >>> 10) i),fun i hi => gm _ (w _ hi).1,?_,?_⟩
      · intro i hi j hj ne; exact gi _ (w _ hi).1 _ (w _ hj).1 ((w _ hi).2 _ hj ne).1
      · intro i hi j hj ne; obtain ⟨d,e⟩ := (w _ hi).2 _ hj ne
        exact (adj _ _ (w _ hi).1 (w _ hj).1 d).trans (by rw [e])
    · have w := of_decide_eq_true hw
      have neq (i j : Fin 8) (lt : i < j) := gi _ (w i).1 _ (w j).1 ((w i).2 j lt).1
      apply False.elim; apply mapped ctx (fun i => g (p i.val))
      · exact fun i j e => le_antisymm (le_of_not_gt fun t => neq j i t e.symm) (le_of_not_gt fun t => neq i j t e)
      · exact fun i => gm _ (w i).1
      · intro i j lt hole u
        have r := ((w i).2 j lt).2 hole
        have hi : p i.val ≤ n := (w i).1
        have hj : p j.val ≤ n := (w j).1
        have d : p i.val ≠ p j.val := ((w i).2 j lt).1
        change if max (p i.val) (p j.val) = n then z.testBit (min (p i.val) (p j.val)) = true else bit m (p i.val) (p j.val) = false at r
        by_cases e : p i.val = n
        · rw [e,max_eq_left hj,min_eq_right hj,if_pos rfl] at r; rw [e,gn] at u; exact hz _ (by omega) r u.symm
        by_cases t : p j.val = n
        · rw [t,max_eq_right hi,min_eq_left hi,if_pos rfl] at r; rw [t,gn] at u; exact hz _ (by omega) r u
        rw [if_neg (by omega)] at r; exact Bool.eq_false_iff.mp r ((ga _ _ (by omega) (by omega) d).mp u)

def cover (n m : ℕ) (R : List ℕ) : ℕ → ℕ → Bool
  | 0,z => R.any fun t => decide (∀ i < n, z.testBit i ∨ t.testBit i)
  | k+1,z => if z.testBit k then cover n m R k z else
    cover n m R k (z ||| 2^k) && decide (bit m k k = false) && cover n m R k (z ||| (m >>> (12*k)))

def pos (w i : ℕ) := (w / 18^i)%18
def safe (n m : ℕ) (A : List ℕ) (i j : ℕ) : Bool :=
  if i < n then
    if j < n then !bit m i j else if j < n+2 then true else !(A[j-(n+2)]?.getD 0).testBit i
  else if j < n then
    if i < n+2 then true else !(A[i-(n+2)]?.getD 0).testBit j
  else decide (i < n+2 ↔ j < n+2)
inductive Trace where
  | l (w : ℕ)
  | b (sub : List Trace)
open Trace
def scan (n m : ℕ) (R : List ℕ) : ℕ → ℕ → List ℕ → Trace → Bool
  | 0,_,_,_ => false
  | fuel+1,low,A,.b sub =>
    let opts := R.filter fun t => decide (low ≤ t)
    decide (1 ≤ fuel ∧ opts.length = sub.length) && (opts.zip sub).all fun e => scan n m R fuel e.1 (e.1::A) e.2
  | _+1,_,A,.l w => decide (∀ i : Fin 10, pos w i.val < n+2+A.length ∧
      ∀ j : Fin 10, i < j → pos w i.val ≠ pos w j.val ∧
        ((72057645653176374:ℕ).testBit (i.val*10+j.val) = false → safe n m A (pos w i.val) (pos w j.val)))
def Finish (n m : ℕ) := ∃ R t, cover n m R n 0 = true ∧ scan n m R (17-n) 0 [] t = true
lemma covering (ctx : Context P X a b) (h : Copy P X n m f) (x : V) {R : List ℕ}
    (hc : cover n m R n 0 = true) : ∃ t ∈ R, ∀ i < n, P.Adj x (f i) → t.testBit i = true := by
  suffices H : ∀ k ≤ n, ∀ z, cover n m R k z = true → (∀ i < n, z.testBit i = true → ¬P.Adj x (f i)) →
      ∃ t ∈ R, ∀ i < n, P.Adj x (f i) → t.testBit i = true from H _ le_rfl _ hc (by simp)
  intro k; induction k with
  | zero =>
    intro _ z hz bad
    rw [cover,List.any_eq_true] at hz
    obtain ⟨t,ht,w⟩ := hz
    exact ⟨t,ht,fun i hi e => (of_decide_eq_true w i hi).resolve_left (fun b => bad _ hi b e)⟩
  | succ k ih =>
    intro hk z hz bad
    rw [cover] at hz; split at hz
    · exact ih (by omega) _ hz bad
    simp only [Bool.and_eq_true,decide_eq_true_eq] at hz
    by_cases e : P.Adj x (f k)
    · apply ih (by omega) _ hz.2
      intro i hi u v
      simp only [Nat.testBit_or,Nat.testBit_shiftRight,Bool.or_eq_true] at u
      rcases u with u|u; exact bad _ hi u v
      change bit m k i = true at u
      have ne : k ≠ i := by rintro rfl; exact Bool.eq_false_iff.mp hz.1.2 u
      exact P.isIndepSet_neighborSet_of_triangleFree ctx.ht x e v (h.inj _ hk _ hi ne) ((h.adj _ hk _ hi ne).mpr u)
    · apply ih (by omega) _ hz.1.1
      intro i hi u
      simp only [Nat.testBit_or,Nat.testBit_two_pow,Bool.or_eq_true,decide_eq_true_eq] at u
      rcases u with u|rfl; exact bad _ hi u; exact e

structure Rows (P : G) (X : Finset V) (a b : V) (f v : ℕ → V) (n : ℕ) (A : List ℕ) : Prop where
  out : ∀ i < A.length, v i ∉ X ∧ v i ≠ a ∧ v i ≠ b ∧ P.Adj a (v i)
  dist : ∀ i < A.length, ∀ j < A.length, i ≠ j → v i ≠ v j
  cap : ∀ i < A.length, ∀ j < n, P.Adj (v i) (f j) → (A[i]?.getD 0).testBit j = true

def atPos (a b : V) (n : ℕ) (f v : ℕ → V) (i : ℕ) :=
  if i < n then f i else if i = n then a else if i = n+1 then b else v (i-(n+2))
set_option maxHeartbeats 1500000 in
lemma useMap (ctx : Context P X a b) (h : Copy P X n m f) {v : ℕ → V} {A : List ℕ}
    (r : Rows P X a b f v n A) (w : ℕ) (hw : ∀ i : Fin 10, pos w i.val < n+2+A.length ∧
      ∀ j : Fin 10, i < j → pos w i.val ≠ pos w j.val ∧
        ((72057645653176374:ℕ).testBit (i.val*10+j.val) = false → safe n m A (pos w i.val) (pos w j.val) = true)) : False := by
  let u := atPos a b n f v
  have part (i j : ℕ) (hi : i < n) (hj : j < n+2+A.length) (ne : i ≠ j) :
      u i ≠ u j ∧ (safe n m A i j = true → ¬P.Adj (u i) (u j)) := by
    simp only [u,atPos,safe,if_pos hi]
    by_cases lt : j < n
    · rw [if_pos lt,if_pos lt]; exact ⟨h.inj _ hi _ lt ne,fun s e => by simpa [(h.adj _ hi _ lt ne).mp e] using s⟩
    rw [if_neg lt,if_neg lt]
    by_cases eq : j = n
    · rw [if_pos eq]; exact ⟨(ctx.sep _ (h.mem i hi)).1,fun _ => (ctx.sep _ (h.mem i hi)).2.2.1⟩
    rw [if_neg eq]
    by_cases t : j = n+1
    · rw [if_pos t]; exact ⟨(ctx.sep _ (h.mem i hi)).2.1,fun _ => (ctx.sep _ (h.mem i hi)).2.2.2⟩
    rw [if_neg t,if_neg (by omega : ¬j < n+2)]
    have k : j-(n+2) < A.length := by omega
    exact ⟨fun e => (r.out _ k).1 (e ▸ h.mem _ hi),fun s e => by simpa [r.cap _ k _ hi e.symm] using s⟩
  have both (i j : ℕ) (hi : i < n+2+A.length) (hj : j < n+2+A.length) (ne : i ≠ j) :
      u i ≠ u j ∧ (safe n m A i j = true → ¬P.Adj (u i) (u j)) := by
    by_cases il : i < n; exact part i j il hj ne
    by_cases jl : j < n
    · have p := part j i jl hi ne.symm
      exact ⟨p.1.symm,fun s e => p.2 (by simpa [safe,il,jl] using s) e.symm⟩
    simp only [u,atPos,safe,if_neg il,if_neg jl,decide_eq_true_eq]
    have io (l : n+2 ≤ i) := r.out (i-(n+2)) (by omega)
    have jo (l : n+2 ≤ j) := r.out (j-(n+2)) (by omega)
    split_ifs <;> try (exfalso; omega)
    all_goals first
      | exact ⟨ctx.ne,fun _ => ctx.ab⟩
      | exact ⟨ctx.ne.symm,fun _ e => ctx.ab e.symm⟩
      | exact ⟨(jo (by omega)).2.1.symm,by omega⟩
      | exact ⟨(jo (by omega)).2.2.1.symm,by omega⟩
      | exact ⟨(io (by omega)).2.1,by omega⟩
      | exact ⟨(io (by omega)).2.2.1,by omega⟩
      | have d := r.dist (i-(n+2)) (by omega) (j-(n+2)) (by omega) (by omega)
        exact ⟨d,fun _ => P.isIndepSet_neighborSet_of_triangleFree ctx.ht a (io (by omega)).2.2.2 (jo (by omega)).2.2.2 d⟩
  have pair (i j : Fin 10) (lt : i < j) := both _ _ (hw i).1 (hw j).1 ((hw i).2 j lt).1
  exact ctx.bad ⟨⟨fun i => u (pos w i.val),fun i j e => le_antisymm
    (le_of_not_gt fun t => (pair j i t).1 e.symm) (le_of_not_gt fun t => (pair i j t).1 e)⟩,
    fun i j lt hole => (pair i j lt).2 (((hw i).2 j lt).2 hole)⟩

lemma zipped {R : List ℕ} {T : List Trace} (h : R.length = T.length) {x : ℕ} (hx : x ∈ R) :
    ∃ t, (x,t) ∈ R.zip T := by
  induction R generalizing T with
  | nil => simp at hx
  | cons r R ih =>
    cases T with
    | nil => simp at h
    | cons t T =>
      simp only [List.length_cons,Nat.succ.injEq] at h
      rcases List.mem_cons.mp hx with rfl|u
      · exact ⟨t,by simp⟩
      obtain ⟨v,hv⟩ := ih h u
      exact ⟨v,by simp [hv]⟩

set_option maxHeartbeats 1000000 in
lemma finish (ctx : Context P X a b) (h : Copy P X n m f) (cert : Finish n m)
    (hn : n ≤ 11) (Y : Finset V) (sy : Y.card = 16-n) (hy : ∀ x ∈ Y, x ∉ X ∧ x ≠ a ∧ x ≠ b ∧ P.Adj a x) : False := by
  classical
  obtain ⟨R,tr,hc,hs⟩ := cert
  choose row hr cap using fun x => covering ctx h x hc
  suffices H : ∀ fuel low A t, scan n m R fuel low A t = true → ∀ (B : Finset V), B ⊆ Y →
      16-n ≤ B.card + A.length → (∀ x ∈ B, low ≤ row x) → ∀ v, Rows P X a b f v n A →
      (∀ i < A.length, v i ∉ B) → fuel = B.card+1 → False by
    exact H _ _ _ _ hs Y (Subset.refl _) (by simp [sy]) (by simp) (fun _ => a) ⟨by simp,by simp,by simp⟩ (by simp) (by omega)
  intro fuel; induction fuel with
  | zero => intro low A t ht; contradiction
  | succ fuel ih =>
    intro low A t ht B sub len lo v layout apart enough
    cases t with
    | l w => rw [scan] at ht; exact useMap ctx h layout w (of_decide_eq_true ht)
    | b kids =>
      rw [scan] at ht
      simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ht
      by_cases empty : B = ∅
      · subst B; simp at enough; have := ht.1.1; omega
      obtain ⟨x,hx,mini⟩ := B.exists_min_image row (nonempty_iff_ne_empty.mpr empty)
      obtain ⟨next,mem⟩ := zipped ht.1.2 (List.mem_filter.mpr ⟨hr x,decide_eq_true (lo _ hx)⟩)
      have card := card_erase_add_one hx
      let u : ℕ → V := fun i => Nat.casesOn i x v
      refine ih (row x) (row x::A) next (ht.2 _ mem) (B.erase x) ((erase_subset _ _).trans sub)
        (by simp;omega) (fun j hj => mini _ (mem_of_mem_erase hj)) u ⟨?_,?_,?_⟩ ?_ (by omega)
      · rintro (_|i) hi
        · exact hy x (sub hx)
        · exact layout.out i (by simpa using hi)
      · rintro (_|i) hi (_|j) hj ne
        · exact (ne rfl).elim
        · exact fun e => apart j (by simpa using hj) (by change x = v j at e; rwa [← e])
        · exact fun e => apart i (by simpa using hi) (by change v i = x at e; rwa [e])
        · exact layout.dist _ (by simpa using hi) _ (by simpa using hj) (by omega)
      · rintro (_|i) hi j hj e
        · exact cap x _ hj e
        · exact layout.cap i (by simpa using hi) _ hj e
      · rintro (_|i) hi
        · exact notMem_erase _ _
        · exact fun e => apart i (by simpa using hi) (mem_of_mem_erase e)
lemma emptyRows {L : List ℕ} : Table n [] L := by simp [Table]
lemma consRow {L A : List ℕ} {c : ℕ} (ok : walk n m L 13 0 0 c = true)
    (tail : Table n A L) : Table n (m::A) L := by
  intro i hi
  rcases List.mem_cons.mp hi with rfl|w
  · exact ⟨_,ok⟩
  · exact tail i w
def L0 : List ℕ := [0x0]
def L1 : List ℕ := [0x0]
def L2 : List ℕ := [0x0,0x1002]
def L3 : List ℕ := [0x0,0x2004000,0x3004004]
def L4 : List ℕ := [0x0,0x4008000000,0x6008008000,0x7008008008,0x4008001002,0x6009008004,0x6009009006]
def L5 : List ℕ := [0x8010000000000,0xc010010000000,0xe010010010000,0xf010010010010,0x8010002004000,0xc012010008000,0x3004008010010,0xb014008010010,0xc01201200c000,0x7006018018010,0x7007018018018,0x6005018010008,0xc012011009006]
def L6 : List ℕ := [0x10020004008000000,0x18024020010000000,0x6008010020020000,0x16028010020020000,0x7008010020020020,0x17028010020020020,0x18024024018000000,0xe00c030030020000,0x6009010020020010,0xb00c030010020020,0xf00c030030020020,0x16029010020020010,0xe00e030030030000,0xe00d030030020010,0xf00e030030030020,0xf00f030030030030,0xc00a030020010000,0x10020004008001002,0x18024020010001002,0x19024022010008020,0x1a025024018020010,0x1802402201200c000,0x700c012030028020,0xa005024018020010,0x18024024018001002,0xe006021030030008,0xe00d030030021012,0xe00e031030030008,0xc00a030021011006,0x16029014028021012,0xe00e03103103000c,0xe00e03103103100e]
def L7 : List ℕ := [0x20040008010002004000,0x30048040020002004000,0x32048044020010040000,0x3010020004008040040,0x23044008010020040040,0x33048044020010040040,0x3404a048030040020000,0xb018024060010040040,0x2b054028050020040040,0x30048044024018000000,0xe018024060050040000,0xf018024060050040040,0x1400a048030040020000,0x30048048030002004000,0x1c00c042060060010000,0x28044003040020010010,0x1900a044060010020040,0x19018060060002004040,0x1d00c042060060010040,0x26058021020040040010,0x1d01c062060060010040,0x1c01a060060042024000,0x1a015060044028040020,0xf01c022060060050040,0xd01c022060060010040,0x1c01c060060060001002,0x1e01c060060060041002,0x1e01e061060060060010,0x1e01d060060060041022,0x1c01c062060060010000,0x3304c04c030030040040,0x1801406004202200c000,0x2c052028050042024000,0x700c00a030060050040,0x27058024022050048040,0x32049044024018040020,0x3104c04a030020010040,0x1c01c062062060018000,0x1a019064064018040020,0x1b01a064064018060040,0x3018024024018040040,0xe006009050060060010,0xf006009050060060050,0x2304c00c030030040040,0x1c01a060060041021006,0x17013068014048060060,0xe01c023060060050010,0x1b01b064064018060060,0xf016029050060060050,0x1c01c06206206201c000,0xf00e00e070070070040,0xf00e00d070070060050,0x1d01d06206206201c060,0xf00f00f070070070070,0x30048044020010001002,0x38044042041020010008,0x12009044024018040020,0x25058022024048010040,0x30048044024018001002,0xe018024060050041002,0x16019060024048041022,0x26058023024048050010,0x1400a048030041021006,0x3404a048030041021006,0x1c01a061060042024010,0xe01502a051060050028,0x1c01c062060060011002,0x1c01c06106206200c010,0x1c01a061061042024018,0x1c01c062062061019006,0xe00d00b070060050030]
def L8 : List ℕ := [0x3200d088084060050080040,0xf0320480440a00900c0080,0x7208d088084060050080040,0x380340c00c0084048001002,0x1e02c0420810c00c00a0010,0x3c03a0c10c00c0082044020,0x360390c00c0044088081042,0x6a095094068090060080040,0x1703204c0c80300a00c0080,0x3030048044024018080080,0xe0280440030c00a0090010,0xf0280440030c00a0090090,0x4308c018024060050080080,0x2a015094068090060080040,0x360160890c80300c00c0020,0x380340c00c0082041009006,0x270230d00280140880c00c0,0x5408a0070880500a0060020,0x2700b0980240600900c00c0,0x330270c808c0300500c00c0,0x1b0270580a40a00500c00c0,0x63098094060044028080080,0x3301608c0c80300600c0080,0x330320c80c40240180c0080,0x330330c80c40240180c00c0,0x1c0380430c00c0082024020,0x3402a0c0088050081041006,0x270290d00220440880900c0,0xe0380430440c00900a0020,0x1c0380460c00c00a0021002,0x360350c80c80300c0081042,0x1e0260580a10a00c00c0010,0xf0260580210a00c00c0090,0x4e0b10460480900a00a0040,0x7208d08c08c070070080040,0xf01c01c0620e00e0090080,0x6309c09c062060060090080,0x4e0b104c04a0b00a0090040,0xf03104c04a0b00a00900c0,0xf02e05102c0d00d00c00a0,0x380380c40c40c203200c000,0x1d01c01a0e00e00c2024080,0x1b0190160e00c40280a00c0,0x2d02d0c200e0d00d00300c0,0x3200d08c08c070070080040,0x1e01a01c0e00e00a10c0004,0x1b01a01c0e00e00210c0084,0x380380c40c40c4038001002,0x1e01c01c0e00e00e0081002,0x3a03a0c40c40c40380c1002,0x3a0390c40c40c4038081042,0x1e01e01d0e00e00e00c1022,0x380380c40c00c0022005002,0x6030048048030081081006,0x580a4041082082041018024,0x6308c08c003060060090090,0x3c03c0c30c30c00c0030030,0x1b0270580a40a40580c00c0,0x7108c08a086060050030080,0x24012088048030081041006,0x64098082041044088021012,0x6309408c042021060090088,0x580a4042081082041028014,0x460b00430480140880a0020,0x460b004c04a0310a0090008,0x6409808a045060090021012,0x390190860c40c20300280c0,0x6108c08a007060050030090,0x1b0320490c40a40180c00a0,0x1c02a0450830c00a0050030,0x6509a09a064064098060080,0x390390c60c40c20300280c0,0x6509a09a065064098060090,0x380380c20c40c4018021002,0x340320c80c8030081041006,0x64092098061024088041012,0x390380c20c40c4018021082,0x6209108c04c030030081042,0x62094094068013060088008,0x3c03c0c20c20c10c103000c,0x1b0230580a40a40180c00c0,0x2c01c0830430c00c0030030,0x560a90460890500a00a0050,0x6509a08a045064098060090,0x7208d08c08c070070081042,0x4508a01a025064098060090,0x3200d08c08c070070081042,0x1e01c01a0e00e00c10a1006,0x380380c40c40c203200d002,0xf00e01c0230e00e00d0090,0x3c03c0c20c20c10c103100e,0x1e01e01e0e10e00e00e0010,0x3a03a0c50c40c40380c1022,0x1e01e01e0e10e10e00e0018,0x1c01a0160e00c10a106100e,0x4e0b104c04a0b00a1091046,0x3a03a0c50c50c40380c1032,0x1e01e01e0e10e10e10e001c,0x1e01e01e0e10e10e10e101e,0x320310c80c4024018080040,0xe0310480440a0090081042,0x4e0b10480440a0090081042,0x6a095094068090060081042,0x380340c20c0084048021002,0x340260c808a0310c0050008,0x340320c80c8031082044008,0x540a104c08a0300a0011042,0x62098094061044028081012,0x701a0190640640980c00a0,0x4908601a0250a4058060090,0x7008c08a085060050021012,0xe00d0160290d00e00a0050,0x1c02a0540a20c10a105100e]
def L9 : List ℕ := [0x5c05a1810191a01a0102084060,0x1e02d03c0c21411c01c0120090,0xf02a015094068190160180140,0x8b1340160890c81300c0140120,0x1d01903404a1c01a0142024180,0x4d0361320c90c81301800c0120,0x6907118418208c11205202c180,0xf06a095094068190160180140,0x33070083188184024018140140,0xe21191181180e00e0003104084,0x1d0380380c41c01c0122005102,0xd01302c0520a81501400a0180,0x620191181180e00e0003104084,0x3c00d01c1031421c01c00300a0,0x3c02c01c1821411c01c0021012,0x1e05c0a20581a01a0181141006,0x1e02d01c0921601c01c0121082,0x3c0360391c01c0142181089046,0x3304b09410c1480b0060180180,0x5906518209812412209204c180,0x1e01d02c0521a01c01c0121082,0x1d04909401a1601a0142024180,0xc312c12c0c100e0d00d0110120,0x8d1520ac04308c1501500a0120,0xc511a11a00d0c40e01300c0120,0x3304d0b214c14c0b00b0140180,0x4e04e19101d0621a01a0190060,0x9c16109809416014212200d082,0xf06108c08a007160150130190,0xac15208d1130a81501420a4060,0x6c06c192192065183190068018,0x7407418a189188070182045022,0x8a11403404a0c81300c1121006,0xca13411408a0c81300c1121006,0xca1341340ca0c81300c1121006,0xc51381380c20c40c4118021102,0x7207118c18c18c070070101082,0x7207218c18c18c07107018100a,0x3c03c03c1c21c21c21c1039006,0x9410a0190191600e0102084060,0x3c0580a4141182182141018024,0x3604e0b01481480b0181181006,0xf03c03c0c30c31c01c0130130,0x1d06309809416014212208c180,0x3c0580a4142181182141028014,0x6606619118904c032190188060,0xf01c02a0450831c01a0150130,0xc61381380c40c20c112111100e,0xe0340320c80c8130181141006,0x8e15108c01c0a2160160111082,0x6c06c19119106218218201c060,0x8e13103c0c20c214114113008c,0xf02c01c0830431c01c0130130,0x3c03c03a1c11c01c0182045022,0xc31341380c20c1046089128114,0x330330391c41c40460381881c0,0x1e01e01d01d1e01e01e0181062,0x1c01a02c0521a01c01410a1006,0x8e16108c098026160150111082]
def L10 : List ℕ := [0x1a0260580a41502a028114130100e,0x16429810320320a1051242180e00d0,0x19426822a1161902601812410c100e,0x19226426819119026008510a20504a,0x1522a111c22c1422810c20c1228114,0x1e02d0560a91522a13403802a0150,0xf00f03093063083040a2051049086,0x66095162291291168016308288160,0xcc03c2322321c11c13023010c8034,0x1b0270590a61582a42a4158340380,0x13120e07208d28c28c170170181242,0x1e07807818618638138126126101e,0x3a0360390353c03c02841483010c2,0x12a2150330332c41c82141282c01c0,0x1e01e02d02d0d23213c03c03200d0]
def L11 : List ℕ := [0x3c05a0ac1522a45426817015412a101e]
def L12 : List ℕ := []
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r0_0 : walk 0 0x0 L1 13 0 0 0x2 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem t0 : Table 0 L0 L1 :=
  consRow r0_0 (emptyRows)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r1_0 : walk 1 0x0 L2 13 0 0 0x40021001800480 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem t1 : Table 1 L1 L2 :=
  consRow r1_0 (emptyRows)
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r2_0 : walk 2 0x0 L3 13 0 0 0x84002210018005842010188400a00161001080 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r2_1 : walk 2 0x1002 L3 13 0 0 0x408061200280058402102800580 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem t2 : Table 2 L2 L3 :=
  consRow r2_0 (consRow r2_1 (emptyRows))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r3_0 : walk 3 0x0 L4 13 0 0 0xc840023210018006883120018c8400a001a20012843021018c8040a001a20c4080a321003800688004a1002a80 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r3_1 : walk 3 0x2004000 L4 13 0 0 0x84c00623100280068821300488c4016001a200128013200284c8016001a0001284 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r3_2 : walk 3 0x3004004 L4 13 0 0 0x840c0a12300580068402310584c801a001a1001280231003800688 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem t3 : Table 3 L3 L4 :=
  consRow r3_0 (consRow r3_1 (consRow r3_2 (emptyRows)))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r4_0 : walk 4 0x0 L5 13 0 0 0xc841432100080078c423100090c84006001e3001488413200090c48006001e31084c006432100280078c00522002e84403210090c08406001e31080c406432010280078c005221040c806431020280078c421030290c8400e001e300148800ba1006280 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r4_1 : walk 4 0x4008000000 L5 13 0 0 0xc904002342100180078c32410048d084016001e300148432401048d080416001e310c8401a432100780078c00521002e802431001890c4016001e1090c0416423100780078400520002e88 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r4_2 : walk 4 0x6008008000 L5 13 0 0 0xc85000623410058007881342005890c4022001e200148434021068d08402e001e20d04802e432100980078800521002e8034210028d00841e001e000148c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r4_3 : walk 4 0x7008008008 L5 13 0 0 0xc84100a324100780078831420078d084026001e200148430421078d080426001e20d040826432100a80078800521002e80342100380078c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r4_4 : walk 4 0x4008001002 L5 13 0 0 0xc841012310420680078c13240068c50802e001e300148421043068850c02e001e100148803241068c10842e001e30810c42e001e2002180 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r4_5 : walk 4 0x6009008004 L5 13 0 0 0xc841016320410780078c032410b8c108426001e3001480123400b84d08032001e000148423140078850c026001e1001488 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r4_6 : walk 4 0x6009009006 L5 13 0 0 0xc841022213040980078812304098850c02a001e2001484302140980078c03214098c10842a001e3001480 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem t4 : Table 4 L4 L5 :=
  consRow r4_0 (consRow r4_1 (consRow r4_2 (consRow r4_3 (consRow r4_4 (consRow r4_5 (consRow r4_6 (emptyRows)))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r5_0 : walk 5 0x8010000000000 L6 13 0 0 0xc84143521000914c840060022400168843512000914c4800600224150c8400a54321003800890005a200328443502100914c0840600224150c8040a54320103800890005a2150c4080a5431020380089054321004950c840160022400168800ca1006a8042104d5084006002220d504800653421003800888005a10d5008406534201038008885341020394d0840160022200168400ca000668c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r5_1 : walk 5 0xc010010000000 L6 13 0 0 0xc8413452100180088c245310018d508401a0022300168845132002914c84042002231148c40425432100780088c005a200328445032102914c80442002231148c04425432010780088c005a21144c80225432100980088c54231009950c8402a0022300168800ca1006a8032105144c800e002211140c840e4513200b800884005a0002e90 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r5_2 : walk 5 0xe010010010000 L6 13 0 0 0xc8414352100380088c42531003914c8401e0022300168841532003914c4801e0022311484c01e5432100c80088c005a200328445032104914c084260022311480c4264532100d80088c005a211440c8264531200d80088c4521300d950c8403a0022300168800ca1006a8032105140c841600220001290 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r5_3 : walk 5 0xf010010010010 L6 13 0 0 0xc8414352100580088c42531005914c8402a0022300168841532005914c4802a0022311484c02a4532100e80088c005a200328440532105914c0842a0022311480c42a4532010e80088c005a211440c82a4531020e80088c4521030e950c8403e0022300168800ca1006a803210400490 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r5_4 : walk 5 0x8010002004000 L6 13 0 0 0x10c85400242153002800890243510029094c40420022400168843215011914c0844a00224094410c4a54231013800890005a2003280321540028c9504042002220d500844a53241013800888005a000328c143520029054c804200224054810c4a54132013800890005a00c550804253142013800880005a3004e84 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r5_5 : walk 5 0xc012010008000 L6 13 0 0 0x10c85400643152003800890143520109054c801e002240016844321501290d44084e002241504c085e54130214800890005a1003280234510108914c40560022114c90045e54321016800884005a0003288342510038c950401e002220d148044e53240114800888005a000328c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r5_6 : walk 5 0x3004008010010 L6 13 0 0 0x10c84140a3415200880088c1450321290c54085e002230016840451321290c14485e0022305500c8625431021980088c005a100328024153008908540c5e00221108144c5e54210319800884005a00032884325100490d484026002231094c402600222002490 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r5_7 : walk 5 0xb014008010010 L6 13 0 0 0x10c84140e3415200b80088c4135201390c540852002230016844035211390c14485200223114c408665431021b80088c005a1003280423510099094c405a002211094c045a4510321a800884005a0003288432510059094c402a00222001690 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r5_8 : walk 5 0xc01201200c000 L6 13 0 0 0x10c85401a3241500780088c234150078c950403200223001688432150188c95040660022308d5040663254101b80088c005a2003280413250079054c806600220001690143250079054c8032002240514c80664153201b800890005a0003284 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r5_9 : walk 5 0x7006018018010 L6 13 0 0 0x10c84141e421305148008884123051488514c06e00222001684430215198904d4076002220508d40762154301e800888005a10032803421500d8d085406a0022000168c4321500a90d48403a00223001690 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r5_10 : walk 5 0x7007018018018 L6 13 0 0 0x10c8414324321051b8008884312051b8850d407a002220016844302151b8810d447a002220410d487a2154301f800888005a10032804321050e8008903421050e90d48403e0022400168c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r5_11 : walk 5 0x6005018010008 L6 13 0 0 0x10c841442432051098008903421500990d4840360022400168c312405178c514805a0022300168440231517900d4845a0022404914c0720022100248024310513884d500660022108114c4662514301d800884005a0003288 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r5_12 : walk 5 0xc012011009006 L6 13 0 0 0x10c84145641032516800890142305169054c806a0022400168423140516885410c6a00221001688320415168c950406a0022200168c0432151690148c46a002240c145086a00223002480 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem t5 : Table 5 L5 L6 :=
  consRow r5_0 (consRow r5_1 (consRow r5_2 (consRow r5_3 (consRow r5_4 (consRow r5_5 (consRow r5_6 (consRow r5_7 (consRow r5_8 (consRow r5_9 (consRow r5_10 (consRow r5_11 (consRow r5_12 (emptyRows)))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_0 : walk 6 0x10020004008000000 L7 13 0 0 0x1084154326100095904c8006002650d885500066534210028009940062300368454326010095900c8406002650d88150406653420102800994006231950c8400e653241004800994635421004994d0840160026500188c00da1007280521051944c800664352100280098c0062111940c840664352010280098c643251004990d4840160026300188400da0005e904310498c55000665243100280099400621098c15040665243010280099462543100499490c40160026500188400da014c4164253100280098464253010299094c40160026100188000c64009588 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_1 : walk 6 0x18024020010000000 L7 13 0 0 0x10c41543261001951884c00a00265194904c03265241300680099400622003684543260101951880c40a00265194900c432652403106800994006221518c8403e65431021380099464523100799508c40220026500188800da100728052104d5908402600262190d44803265432100a80098800621190d40843265432010a8009886543210079950c8402e0026200188400da0006d8c52105158c4800a64351200680098c006211158c0840a64350210680098c6452103139914c840220026300188400da0005e90 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_2 : walk 6 0x6008010020020000 L7 13 0 0 0xc841256143001950984c03200264001888156243001950588c03200264099450c03665421300e800990006220036845436021039194c0843e002640958410cda654231010800990006220558810cda654132010800990652143011995084c04a0026400188800da1007280421054c98500320026214c589003265321400e800988006210d9500843e653241010800988653142010994c85004a0026200188400da0006d8c32105590c084125640213138009900062010841563021413800980004e3003b94 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_3 : walk 6 0x16028010020020000 L7 13 0 0 0xc841524631002950984c01a00264001888514632002950588c01a00264159084c03a65421301d800990006220036845460321049518c8404e0026415908c04424562103248009900062215904c0842456120324800990654213018995084c0520026400188800da1007280421054d908402a0026214d904802a5621430158009880062114d900841e652340116800988651340216995084c05e0026200188400da0006d8c42105518c0841656340210880098c00620002294 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_4 : walk 6 0x7008010020020020 L7 13 0 0 0xc84152436100495908c401e0026400188851436200495904c801e00264158850c0465642130188009900062200368450436210495900c841e00264158810c44656420311880099000622158410c8465641032188009906521043199948410c6a0026400188800da10072804210558c90401e00262158c50801e56321401880098800621158c10841e563204118800988563104218994840d06a0026200188400da0006d8c32105084100123000e94 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_5 : walk 6 0x17028010020020020 L7 13 0 0 0xc84152463100595188c40220026400188851463200595184c802200264159084c04a5642130148009900062200368450463210595180c842200264159080c44a56420311480099000622159040c84a56410321480099056210431a9950840c6e0026400188800da1007280421054d908402e0026214d904802e5632140178009880062114d900842e5632041178009885631042179588410c720026200188400da0006d8c4210400494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_6 : walk 6 0x18024024018000000 L7 13 0 0 0x1484154326100d90d948403a002640d1948403a43652101d8009900062300368454326010d90d948043a002640d1948043a43652011d800990006231950c840a264352102b80099063452102b990d48407a0026400188c00da1007280431054990c403a0026114990c043a65243102b80098400620003194431049590c403a52643101d8009940062109590c043a52643011d80099462543102b99490c407a0026500188400da0005e88 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_7 : walk 6 0xe00c030030020000 L7 13 0 0 0xc84153241600680098c5234160068c959040760026300188854132600e8d4918408200263094d18408232654102580098c0062200368454326011194d90804e60026314990c04e656324102680098c0062215184c80a653642103d80098c52643103d994c90409e0026300188800da10072803210514c984056002611518c8046254632102e8009840062000319032105518c8044a54632011480099000620002294 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_8 : walk 6 0x6009010020020010 L7 13 0 0 0xc84134560210f80098c25461300f9508d840e20026300188815462300f9504d880e200263109944c0a265432102980098c0062200368404563210f94d90084a2002631508184ce264523012980098c006221504188ce264513022980098c6540213299950c840aa0026300188800da1007280321054d180841e0026314118c841e56430212b80098c006200031943210509584c01e00262105588c01e46521302b800988006210c84100125003b90 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_9 : walk 6 0xb00c030010020020 L7 13 0 0 0xc84153461021380098c54236100794c99040ae0026300188854136201094d18480e60026315188c408663542103d80098c0062200368454036211094d18084e60026315188c048663542013d80098c006221590c408a665310424280098c56103242c994d0840b60026300188800da10072803210550c58085a00261150c18485a56410322e80098400620003190321054918c402e00262001394 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_10 : walk 6 0xf00c030030020020 L7 13 0 0 0xc84153426100880098c52436100894c990407a0026300188854132601294d188408a0026314918c408a56324102780098c0062200368454032611294d188048a0026314918c048a56324012780098c0062215184c80aa56342102d80098c56243102d994c9040be0026300188800da100728032105518c8405e002611518c8045e546132030800984006200031903210400494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_11 : walk 6 0x16029010020020010 L7 13 0 0 0xc84154302161380098c4521306139508d8408e002630018884512306139504d8808e00263115884c0ae65421302e80098c006220036845403216139518c084ae002631508184c8e64530212e80098c006221504188c8e64530122e80098c65421032e9950c840c20026300188800da10072803210550d8084220026315018c842256430211e80098c006200031943210514984c02200262114588c02246521301e80098800621003190 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_12 : walk 6 0xe00e030030030000 L7 13 0 0 0xc84154321601d80098c54231601d8c951840960026300188854132601d8c5518809600263085518c09632654103180098c00622003684543216019950c85810a002631508c5810a32654104380098c006221504c9810a31654204380098c2165430439950c840ca0026300188800da10072803210550c85806a002600013943210514c85806a54632101b80099400620002290 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_13 : walk 6 0xe00d030030020010 L7 13 0 0 0xc84135421062480098c254310624950c98409a0026300188845132601894d18480f600263149184c0f632465104380098c0062200368454032611890d58084f600263109580c4f632564014380098c00622150c8418b254632104680098c5462310469950c840ce0026300188800da100728032105500c9845e0026000139432105144c9805e00261001390 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_14 : walk 6 0xf00e030030030020 L7 13 0 0 0xc84154321601480098c542316014950c98409e00263001888541326014950c58809e00263150858c09e56432103280098c0062200368454321061a950d8084b600263150980c4b654632103380098c00622150580c8b654631203380098c546213033994c8500d20026300188800da10072803210514c858072002600013903210400494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_15 : walk 6 0xf00f030030030030 L7 13 0 0 0xc84154321061b80098c54231061b950c9840be0026300188854132061b950c5880be00263150858c0be54321603480098c0062200368454032161b950c1884be00263150818c4be54320613480098c00622150418c8be54310623480098c5421063349950c840d60026300188800da100728032104004943210400490 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_16 : walk 6 0xc00a030020010000 L7 13 0 0 0xc8413542160369518c04842002651158c084426543210248009940062400368042351600c90958c402a002641908d404e26423501238009900062000368851342600c94518c802a002651944d008e26513402238009940062008d590407e654321021800980006220054843542160028c9194403a002620c5590803a362541020800988006210d518840de63452103980098863541203998d508408a0026200188400da000728c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_17 : walk 6 0x10020004008001002 L7 13 0 0 0x150c841802532106403800994354106203994d0840da0026500188c154326003994500c8da0026518c48150da65314203780099400623003684432106503990d4840da00263190540c8da64315203780098c0062100369025410630399490c40da002651884c150da6521430378009940062119094c40da64215303780098400624005488054326103994104c8da0026518c08550da65304213780099400623190144c8da64305213780098c006241880c550da652043137800994642053137800990009e2008180 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_18 : walk 6 0x18024020010001002 L7 13 0 0 0x150c8418065410263048009944256310369499040c460026500188854132600f9451880c4200265145188c0e2561240339800994006220036845346210368d590840ea0026210558c80e265432103b8009880062100368c54032610f9411884c4200265141188c4e25602413398009940062210158c84e265432013b8009880062300548045103620490d94408460026310558c084246135023980098c0062110158c484246035123980098c00620005490 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_19 : walk 6 0x19024022010008020 L7 13 0 0 0x150c84180a453062113800990354061213950d8840920026400188c504362137914c1848e6002640d501884e64365021268009900062300368052341601094d188048e00263149900c4ee56304214080098c00620003688514326010950d84088e002641458c108ee56403124080099000620148590c08656024313c80098000622005484543216005948d90404a0026214518c804a56214302280098800621003694 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_20 : walk 6 0x1a025024018020010 L7 13 0 0 0x150c84181a54230610880099442536102494918c045200265001888540236139950098c48a00265091418c4f6526403127800994006220036804513260398950d8410200262150c8418fe562413041800988006200036845342601248d505880f6002610d149805024635021418009840062000368c45321600890d5884052002631144d8808a43651202780098c00621003690 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_21 : walk 6 0x1802402201200c000 L7 13 0 0 0x150c85802652143600a80099425341600a94990c40560026500188854321603a94850d80ee00265094d0580ee5264310408009940062200368034251600a8c98550056002620d094580ee3261540408009880062000368c43152600a90d94840560026310c54980ee43652104080098c0062000369015432600a9458d08056002650550c980ee51634204080099400620105894c05641625304080098000624005484 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_22 : walk 6 0x700c012030028020 L7 13 0 0 0x150c84182a54213061680099051234062390558c80ba0026400188454321063b91484d80f200264144188d0fe45162304180099000621003680521430623885590c102002611481850cfe216543044800984006200036885312406168c959040ba002620d449180f23526140418009880062000368c54321600b950d88405e0026414d184805e00263002794 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_23 : walk 6 0xa005024018020010 L7 13 0 0 0x150c84183243521600780099034521061090d58840620026400188c412530638904d588086002640c509940a636415203d800990006230036845034216388c118944ee00263084d5180fa63150243f80098c006210036805243061079518c8405a00264140918c4860026000279425430161094918c0462002650814d904a626504313d8009940062008558d00ee62041353f80098000621005488 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_24 : walk 6 0x18024024018001002 L7 13 0 0 0x150c84183643521061180099034521061190d94840660026400188c15432602890c59480a6002640d059480a64365210428009900062300368405432612890c19484a6002640d019484a643652014280099000623003680524310611948590c0a600261148190c4a60026000279425431061194990c406600265094590c0a652643104280099400621094190c4a652643014280099400620005488 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_25 : walk 6 0xe006021030030008 L7 13 0 0 0x150c84183a35421602b80098c253140639894c5180f600263001888153240639854c9180f600263085590c10a65321404380098c0062200368454032162994850d80fe0026214490d80fe56213044480098800621003680453210618914c8580ba00263114858c0b200260002790543210612951884c06a00264141098c4aa54603212d80099000620003694 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_26 : walk 6 0xe00d030030021012 L7 13 0 0 0x150c84185654321064080098c542310640950c8419120026300188845132062e850d418906002630509418d0632654104580098c0062200368454032162e814d058906002630149058d0632645014580098c0062200368054032161795018c84c2002600018944513206179518c840720026511458c80c200261002790 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_27 : walk 6 0xe00e031030030008 L7 13 0 0 0x150c841876543210614800994453210614950d88406e00265001890543210642950c1884b600265114c1884b654630212f8009940062400368023541602688d518051200260001888135426026950c85810e0026204d51809122154630458009880062000368435421601e8c9505809e002620c5509809e3216540328009880062100368c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_28 : walk 6 0xc00a030021011006 L7 13 0 0 0x150c84187e5401326218009944502316219518c840b20026500189023145062190994c40f20026400188813254062194590c80f2002650858150cb2002620027843210546218c995004b2002620c591408b23216540468009880062100368c05432162194188c50b20026510184c94b2540632146800994006240c189504f200263004580 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_29 : walk 6 0x16029014028021012 L7 13 0 0 0x150c84188254302162280099454301263d94d00588b60026500188c54032163d9410c984b6002650c1518851a5306421338009940062300368045210363d881158c5060026000188845123063d8c5518810600263085158c11a002620027844521306229094418cb60026210548d80b642165303380098800621003690 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_30 : walk 6 0xe00e03103103000c L7 13 0 0 0x150c841896543201627800994453201627950c8184be002650018903205416439410c984ce002651014c984ce54632013480099400624003680541320643950c841916002600018843254106278c495180ce0026100188c2354106278c950580be00263084d5180ce32654103480098c00621003688 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r6_31 : walk 6 0xe00e03103103100e L7 13 0 0 0x150c8418c632154063280098c2315406328c950058d2002630018881325406328c550098d200263085500d8d232165403580098c00622003684540321632800994450321632950c8418d200265001890054321632940c8518d200265100c8558d254063213580099400624003680 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem t6 : Table 6 L6 L7 :=
  consRow r6_0 (consRow r6_1 (consRow r6_2 (consRow r6_3 (consRow r6_4 (consRow r6_5 (consRow r6_6 (consRow r6_7 (consRow r6_8 (consRow r6_9 (consRow r6_10 (consRow r6_11 (consRow r6_12 (consRow r6_13 (consRow r6_14 (consRow r6_15 (consRow r6_16 (consRow r6_17 (consRow r6_18 (consRow r6_19 (consRow r6_20 (consRow r6_21 (consRow r6_22 (consRow r6_23 (consRow r6_24 (consRow r6_25 (consRow r6_26 (consRow r6_27 (consRow r6_28 (consRow r6_29 (consRow r6_30 (consRow r6_31 (emptyRows))))))))))))))))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_0 : walk 7 0x20040008010002004000 L8 13 0 0 0x14c4126574310c91d58c43002260995d0c4324756310c00898005a405950dc8316543720c0089816534720c594d1c830022600169000ca2006a806310491d94c4324765310c0089015643720c558d1c830022400168800ca0003c9454104995cd04323756410c0089816543720c5950dc830022600168800ca01904123765410c5590dc83002220016800082500628c532049950dc4326543710c0089826534710c994d1c430022600169000ca018c8125643710c958d1c4300224001680008251508126543710c9950dc4300226001680642049590dc430022000129400e2300a084 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_1 : walk 7 0x30048040020002004000 L8 13 0 0 0x1504125674310c8d5d9043002260995cd04323746510c00898005a30518d5c8313546720c0089813546720c4d519c830022600168c00ca2006a80631041909d4c70022318c4106427531c0088c004a20959d0c4305624371c0088c14635720c15850dcb0022300168800ca000629054204918d5c4323546710c0089823546710c8d519c430022600168c00ca018c8104625731c0088c24635710c15890dc70022300168000ba400708463104919d4c4324735610c0089014635720c518d5c830022400168800ca018c8124635710c918d5c430022400168000821006294 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_2 : walk 7 0x32048044020010040000 L8 13 0 0 0x18c8123576140c85cd59030022508d459d0310735264c00894005a4094dc590321735640c0089431724650c8d45c11b0022500169000ca1006a8052104109cd94703724561c00890005a108dc5950323516740c0089005624371c15890dc70022400168400ca000588c4310414dc990702735461c00894005a10c9c5914332416750c0089404635271c118d49c70022500168400ca01504103546712c0088476325401009d950c84006002a1001a8000ca3009088541048d5d850323716540c0088c32716450dd8c950040a002a300188800d20003e98 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_3 : walk 7 0x3010020004008040040 L8 13 0 0 0x1084175432610cd5d8508300225095185cc325461730c00894005a300328435761420cd5d8508300225095185cc325461730c00894005a30d5d8508335761420c0089425461730c95185cc30022500168c00ca1006a8052104d1d8548324561730c0088c005a10d1d8548324561730c0088c34761520c91585cc30022300168400ca000589043104d5185c8335461720c00894005a10d5185c8335461720c0089435461720cd5185c830022500168400ca014c4134561720c0088434561720cd1585c830022100168000ba4008c884210548410012410c415310400490003a2002298 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_4 : walk 7 0x23044008010020040040 L8 13 0 0 0xc84175243610d05c958c3002250c5895d0331625740c00894005a400328445671230d059d48c3002250c5895d0331625740c00894005a41159c48c341725630c0089431625740cc5895d030022500169000ca1006a804210505895cc341625730c00894005a1105895cc341625730c0089441625730d05895cc30022500168400ca000588c5310410dc958702734561c00890005a1050dc958312734560c0089067105243039d950408c12002a4001a8400da01504102743561c0088412743560dd94c409012002a100188000c2300928853105504100123000e98 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_5 : walk 7 0x33048044020010040040 L8 13 0 0 0xc84175324610c85cd5903002250c5c9194323517046c00894005a400328425371640c85cd5903002250c5c9194323517046c00894005a4094dc590321735640c0089431724650c8d45c11b0022500169000ca1006a80521040dc9158703724561c00890005a104dc9158313724560c00890673410520499d0414c816002a4001a8400da0005c8c4310409cd518702735461c00894005a1049cd518312735460c00894672510430499d44108c16002a5001a8400da0150416732541001800a84673254010199c40d5081a002a1001a8000d230096885410400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_6 : walk 7 0x3404a048030040020000 L8 13 0 0 0x1508173526401c0d4991c700226011854dcb10746253c00898005a300d4991c703526471c00898763514020d9d8d450081e002a6001a8c00da1006e806310411854dcb00223005519c8f01546723c0088c005a1011854dcb04615372c0088c65743210119d58d084022002a3001a8400da0006a88631040d4991c702635714c00888005a100d4991c7754623010d800a8803526471dd950c48022002a200188400da0005c90631040d0995c720735164c0089004615372dd5188c041e002a400188800d20003e94 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_7 : walk 7 0xb018024060010040040 L8 13 0 0 0x10c4173524610c091d4d87002250151c8d877562413011800a940062200348423671540c491d4d83002250551c8d837562403111800a940062208d9c5503675103421d800a94671032540f9d950c8404a002a5001a8800e21007280521058c91d44032002a20819cd507736542103f800a88006210859cd503736542013f800a8876310542349d8d5084042002a2001a8400e2000708c52105904dd40802643715020d800a8c006a11900dd44802643705120d800a8c67410352199d90d44083a002a3001a8400ea000649043104c84100124000e98 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_8 : walk 7 0x2b054028050020040040 L8 13 0 0 0x1084173425610d944dd0080a002a509cc185536537140207800a940062300368473425601d940dd0480a002a509cc581536537041207800a940062309c4d81536574310221800a94675341020e95d8c410892002a5001a8c00e21007480531058d51c84056002a301c91458f6753421016800a8c0062105c91418f6753420116800a8c675423101299cd508404e002a3001a8400e20007088531041d09458f6475213008800a880062105d09418f6475203108800a88674531021f99d14c84052002a2001a8400e200060905310400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_9 : walk 7 0x30048044024018000000 L8 13 0 0 0x1484105674321c0d5d8907002260195cd08705317642c00898005a300328415674320c4d5d8903002260595cd08315307642c00898005a31d950c84026763254100c800a98736452100c9d8d5084056002a6001a8c00ea100728052104159d0c8706417532c0088c005a10559d0c8316407532c0088c745362100c9d0c9944056002a3001a8400da0005c9062104119d48c706417532c00890005a10519d48c316407532c00890754263100c9d518c84056002a4001a8400da0005c9443104191c94c701746532c00898005a10591c94c310746532c00898726543100c9d8914c4056002a6001a8400da010c4101735642c0088410735642dd48d904056002a100188000c25009288 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_10 : walk 7 0xe018024060050040000 L8 13 0 0 0x10c4103574621c091d58c70022500d9c950701745632c00894005a200328414573260c41d14d8b002250551c8d8310745362c00894005a21951cc8402a657432101c800a94627453103f9d9490c405a002a5001a8800ea100728052104059cd50b002220099cd14705317426c00888005a10515cc9836732541063800a88637542103f9d8c950405e002a2001a8400e20006c8c521040d5d188701754623c0088c005a105501cd8b15407362c0088c647523101c9d90d48405a002a3001a8400da0005c90321045501cd8b14507263c00894005a00c84115407362c00880004a4003898 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_11 : walk 7 0xf018024060050040040 L8 13 0 0 0x10c4104573261d951c84c006002a50151c8d876752431008800a940062200368414573260d951c80c406002a50551c8d836752430108800a94006221951cc8402e6754310220800a9467245310109d8950c404e002a5001a8800ea1007680521058c9d504056002a20115cc9876732541017800a88006210515cc9836732540117800a8867354210109d8c9504062002a2001a8400e2000708c52105915cc480066743521008800a8c006a11915cc084066743520108800a8c67452103209d8d148404e002a3001a8400ea00064903210400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_12 : walk 7 0x1400a048030040020000 L8 13 0 0 0x18c4116473250c8d41d187002250499d0d4323507461c00894005a40519c8d4304615372c0089410764352c5901c94f0022500169000ca2006a8054204099d14c700224009d4d90701764532c00890005a208d5c518306253471c0089006453271c14d905cb0022400168800ca0006684321048d41d18723507461c00894005a01508103526471c00880004a100389854204591cc94314607352c0089820753461c94c1c5930022600168400ca0009d4d90702753641c0088406453271c1914c9c70022100168000ca200748c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_13 : walk 7 0x30048048030002004000 L8 13 0 0 0x18c4125674310c919d4c43002250959d0c4326507413c00894005a4015850dcb04615372c0089405614372c5941d08f0022500169000ca2006a806320415890dc704625371c0089405624371c9941d04f0022500169000ca0003c84541048d5d904303516472c00888005a01508103526471c00880004a100389854104995cd04320756413c0089805614372c41519c8f0022600168800ca01508105624371c81519c4f002260016800082100628c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_14 : walk 7 0x1c00c042060060010000 L8 13 0 0 0x1944115376240c4d41d90b002240495cd90302614573c00890005a304d5c990303614572c0089010753642c54c1c91b0022400168c00ca2006a8043204095cd9070022300d5c990701753462c0088c005a2014d189c705246371c0088c05346271c1194c5cb0022300168800ca0006684321044d41d90b13507642c00890005a010c816573241019800a8000521003a944320454dd890313507642c0089405346271d9d450c8086002a500188400d20003e98 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_15 : walk 7 0x28044003040020010010 L8 13 0 0 0x14c4173625410c85cd9143002260c9d0558302736541c00898005a200328415673240c495d8d03002260595c8d0312736540c00898005a2085cd914321736450c0089832741560cd049c1970022600168800ca1006a80621050d9d484026002a208dd05943765432100a800a88006210559cc903765432010a800a8823741650dd950c8402e002a200188400da0006e8c62104850d9d4303725641c0088c005a104d9d490313725640c0088c21436750c904dc15b0022300168400ca0005894531058841476532100c800a88005231884100125002890 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_16 : walk 7 0x1900a044060010020040 L8 13 0 0 0xc84174215630c5d018d4b0022400168c73624510c05c9158f00224081d4d90701724563c00890005a300328423571640c41c9194f002240855cd90310724653c00890005a308d5c590325307146c0089020753641c94c1c51b0022400168c00ca1006a804310409d4d18700223009d4d18702753461c0088c005a1189d500c42a6730425167800a8c760241351a9d8d508406e002a3001a8400ea0006e883210441891d4f10624753c00890005a010c41675204311c800a8000522003a944310405491d8f05127364c00888005a1002098 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_17 : walk 7 0x19018060060002004040 L8 13 0 0 0x10c4123674510c0089024673510c819d144f0022400168c4310441951c8f00224041951c8f10654723c00890005a3002e8824673510c8d9d1443002240919cd44320754613c00890005a3041951c8f10654723c0089010654723c41951c8f0022400168c00ca2006a804320481951c4f00224081951c4f20654713c00890005a3081951c4f20654713c0089020654713c81951c4f0022400168c00ca000668443105590dc0840e657430211d800a88006a010c81657430121d800a8000521003e94431050c8100121000e98 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_18 : walk 7 0x1d00c042060060010040 L8 13 0 0 0xc84112573640c54c1c91b0022400168c13572640c54c1c91b00224041d4d90b15307246c00890005a300328813572640c54c1c91b002240495cd90315307246c00890005a304d5c990315307246c0089010753642c54c1c91b0022400168c00ca2006a804320405d4d18b00223005d4d18b01753462c0088c005a2185d500c82e673514201b800a8c672514301b99cc941047a002a3001a8800ea0006e843210595d0c80412657403211f800a90006a010c816571032420800a8000521003e944320400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_19 : walk 7 0x26058021020040040010 L8 13 0 0 0x1484171435620cdc8591430022405cd1498313704562c00890005a300328872435610cdc4991430022409cd1458323704561c00890005a3009cd590702635741c00890765213401d9d950c8407e002a4001a8c00da2006e8443215941d0c8432002a3041cd518b756430211c800a8c00622081cd5187756430121c800a8c76521043199d950c84082002a3001a8800e21007080521050c856573402115800a8c00520001e983210409cd5907002220099d4d0702735641c00888005a110c8510735462c0088820735461dd590084c86002a200188400c20006494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_20 : walk 7 0x1d01c062060060010040 L8 13 0 0 0xc84171426035d90d49c041e002a400188c71436025d9094dc041e002a405cc189176432750122800a900062300368873514602d915c0c8486002a405cc981176457320125800a900062305c8d81176457230125800a90675324012d91d8c94051a002a4001a8c00e220074804320594d1c4805e002a319491c4c05e6573241029800a8c006a219505c0c842657341022a800a8c657241032a9d914c8049e002a3001a8800ea000748443205590c9c04165647103213800a84006a00024944320400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_21 : walk 7 0x1c01a060060042024000 L8 13 0 0 0x10c4103574621c0089004573621c099d054f0022400168c431040d9d144b002240119cd44b4376521028800a900062300308865432170039950c85c19e002a4194d085c19e6543721069800a90006a315890c5c0766542731068800a9065327410689d950c840a6002a4001a8c00ea2007a80432040d5d1887002240115cd8874375612028800a900062319450c9c0765641732068800a9056317420689d590c480a6002a4001a8c00ea000708443205945d0c8012651724301f800a84006a000249843105589d0c40126574321005800a98006a010c41562714301f800a8000522003e94 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_22 : walk 7 0x1a015060044028040020 L8 13 0 0 0x1084172316540c00890421041cc5914b0022400128c03674251c0d9d09470022418d45d08046376451204e800a90006a300368412574360c495d0d830022414d9c8104727543602168800a90006a31950c841c6a476510326e800a9036751402439d950c804aa002a4001a8c00ea100768043104415d0d8b002241895cc500727642513068800a90006a114981d0c446275460314e800a9025760413439d5908c40aa002a4001a8400ea0007288431059409cd04066257043108800a88006a000249842105584dc900065367142008800a8c006a11084100126002e94 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_23 : walk 7 0xf01c022060060050040 L8 13 0 0 0xc84104573162d950dc48022002a400188c04573162d9509c4c022002a40115cc58b6754321023800a900062300368865403217049951c4c8082002a4194dd04086e6457320126800a90006a31949d040c6e6457230126800a90675324012e99d14c8049e002a4001a8c00ea2007a8043205944dd0805a002a319449d0c05a6753214029800a8c006a21945d00c84a675314202a800a8c675214302a9d854c900ae002a3001a8800ea00074844320558c851c01a5617403214800a84006a00024943210400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_24 : walk 7 0xd01c022060060010040 L8 13 0 0 0xc84112673540d90d49c0436002a400188c13672540d9094dc0436002a40419cd50b643275012c800a900062300368813672540d950c81c466002a40499cd5036357420140800a900062304d9c95036257430140800a9032576041499d94c9004b6002a4001a8c00e22007480432054d9c5080fe002a31499c50c0fe5732641069800a8c006a2158c9005c3e367502146e800a8c267503146e9d94c9004ba002a3001a8800ea0007484321050c8100121000e98432055810c9c4125671043212800a84006a0002494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_25 : walk 7 0x1c01c060060060001002 L8 13 0 0 0x10c8113674502c0089014673502c499d140f0022400168c14673502c4d9d140b002240519cd40b437652102f800a900062300348843205950c9c40d2002a4194d09c40d24376521049800a90006a319490dc40d24276531049800a9032765410499d950c840c2002a4001a8c00ea200748443215950c9c04d2002a4194d09c04d24376520149800a90006a319490dc04d24276530149800a9032765401499d950c804c2002a4001a8c00ea2007480432050c8500120000e98432050c8500120000e94 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_26 : walk 7 0x1e01c060060060041002 L8 13 0 0 0x10c8103574612c0089004573612c095d184f0022400168c04573612c0d5d184b002240115cd84b6754321030800a9000623003488432059451cc803a002a41944dd0803a657431202d800a90006a319449d0c03a657421302d800a90657321402d9d90c9440c6002a4001a8c00ea200748443215951c04c842002a4194dc050842657430212e800a90006a31949c050c42657420312e800a90657320412e99d0c9440ca002a4001a8c00ea2007480432050c8500120000e944321400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_27 : walk 7 0x1e01e061060060060010 L8 13 0 0 0xc84170426135d194c85c092002a400188c70436125d1948c5c092002a401cc589174653271046800a900062300368870436215d1944c9c092002a401cc985174653172046800a900062301c8d85174652173046800a9065321740319d950c8416e002a4001a8c00e220074844321594d1c08462002a319491c0c462654732012b800a8c006a219451c0c862654731022b800a8c654721032b995cc8500ce002a3001a8800ea100748043214004984321400494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_28 : walk 7 0x1e01d060060060041022 L8 13 0 0 0x10c816543210705800a9065342107059950dc8407a002a4001a8c652431070599509cc407a002a4194c9d0407a6543271032800a90006a3003a88432059505c0c84e002a4194c5c1084e5617432027800a90006a319485c10c4e5617423027800a9056173240279d950c840ce002a4001a8c00ea2007484432155901c4c84e002a4158c1c5084e6507432127800a90006a315881c50c4e6507423127800a9065073241279d590c804ce002a4001a8c00ea200748043214004984320400494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_29 : walk 7 0x1c01c062060060010000 L8 13 0 0 0x10c8173614502c0d4519cb0022600d8515cb10736245c00898005a51950c85c0d2657413200e800a98567413200e9d950c84092002a6001a9400ea10072806510405099cd7002210098515cf465372104e800a840062000308c65104050d9c973265741028800a8c0062100d8515cb743265012c800a8c465273104e9d950c8408e002a3001a8400e20006088651040d8515cb02614573c0088c03614572dd0c994048a002a300188800d20003e90 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_30 : walk 7 0x3304c04c030030040040 L8 13 0 0 0xc84173506412d5905cc8086002a511945cc80866547321024800a94006a400388473516402d5901cc8486002a511941cc84866547320124800a94006a41951cc840de5647132052800a944657132052951d8c840e2002a5001a9000ea1007880541041cc945930022105cc941936735421050800a840062000308c541041c8d45936327541023800a8c0062105c8d41936327540123800a8c672543105099cd50840e6002a3001a8400e200060885410400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_31 : walk 7 0x1801406004202200c000 L8 13 0 0 0x10c8175436201c150d89c700226019094dc701346275c00898005a50032806510419094dc700225019094dc706425371c00894005a0002e8c65104150d89c7002260150d89c705436271c00898005a01944104613572c00880004a30046886510418c951c702564173c0088c03654172dd0c99440ea002a300188800d20003e9043204150d89c705436271c0089806425371dd9450c80ea002a600189400d20018c951c706325471c00880005a4005a84 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_32 : walk 7 0x2c052028050042024000 L8 13 0 0 0x14c8174526301c11498dc70022600d8551cb01536274c00898005a4011498dc704526371c00898654173204099d054c8096002a6001a9000da1006e806410411498dc700221011498dc704526371c00884005a0002e8c641040d8551cb0022400d8551cb03615472c00890005a0190415632741040800a80005230048886410410c995c702645173c0088c03615472d5cc9904096002a300188800d20003e94 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_33 : walk 7 0x700c00a030060050040 L8 13 0 0 0xc84172543601d9481c4d06a002a519041c8d46a7546321043800a94006a400388003572461d0995cc4072002a4099441cd0f2726410356a800a90006a000388803572461d4591cc8072002a5059081cd4f2716520346a800a94006a000d5c9187217605434a800a800062200568463215407008c99d504066002a20c59d1480663721654040800a88006a10d88551c1922763051441800a8817630425419d8c855010a002a2001a8400ea0007a8c321058d5085c006002a3001498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_34 : walk 7 0x27058024022050048040 L8 13 0 0 0x148416521430702800a9473506124d5884dd0086002a500188874506213d58491cc086002a518855d0c0ea5621743025800a94006a200388472435601d58850dc196002a51895cd004f66527041366800a94006a21855d0c08f66517032466800a9467521430429d94850c11e002a5001a8800ea1007880521059054dc805a002a11914dc0486e6741530244800a84006a0003490521058d51c0846e6743521026800a90006a018c951c405a6732540144800a80006a200448c5210400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_35 : walk 7 0x32049044024018040020 L8 13 0 0 0x10c4173516240c0089074605231c1d058d4b0022400168c04273651c05c9194f002240109cd94701724653c00890005a300328413274560c4c9d158300224041c9158f10724563c00890005a3194c5009cfa647501326a800a90537610426a9d950c84112002a4001a8c00ea10072804310448c1d19700223048c1d19712307465c0088c005a0002e98431049580dd04726257034116800a98006a0099451cc0722657431045800a80006a1004488431040905cd5b0022400905cd5b02417356c00890005a110c415267143016800a8400522004894 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_36 : walk 7 0x3104c04a030020010040 L8 13 0 0 0xc84112576043c495d810f0022600168c73406521c49c1950f00226049c1950f12706543c00898005a300328873506412c85c1914f00226085c1914f21706453c00898005a301c8d4593654732103a800a9873546210409d950c84096002a6001a8c00e220070846321550d9c0858e002a315901c8c4fe5736420168800a8c006a211941c4c8fe4736510268800a8c65473210439d950c8409a002a3001a8800ea10074803210485019d4f0022118c855476013216800a8400520002c946321449419d0f4576023116800a8000622002290 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_37 : walk 7 0x1c01c062062060018000 L8 13 0 0 0x10c8172614503c094519cf002260098515cf01426375c00898005a510c5949c126651437202d800a98561437202d9d950c4811a002a6001a9400ea100728065105950c85c0a2002a119490c5c1266543217058800a84006a000348865104098515cf432657102d800a880062000229065104098515cf02614573c00890342657102d9d0d948411a002a4001a8800da000408c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_38 : walk 7 0x1a019064064018040020 L8 13 0 0 0x10c4170524613c05891d4f002250990d5c41a65264371029800a94006a200368471624503c41491d8f002260950d9c05a66254370129800a98006a21950c841d2a765432106c800a88006a100568001674253c05c9194f00221041c9158f4376510242800a840062000349001674253c059d094f00224005c9194f01724653c00890005a1041c9158f10724563c00890347651024290dd944091e002a4001a8400da0006e8c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_39 : walk 7 0x1b01a064064018060040 L8 13 0 0 0x10c416435120707800a906345120707990d5c84092002a4001a8c72406315d184d5c8096002a40d8515c80966437512046800a90006a300388471524603d90d4481d9a002a418d14481d9a4365710247800a90006a319450c9c1324673150253800a90367415025391d8c540922002a4001a8c00ea1007880431059490c5c0a6002a119490dc40ba6527431059800a84006a000348843105590c85c07a6572431027800a88006a00024944310400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_40 : walk 7 0x3018024024018040040 L8 13 0 0 0x1484104573261c0d5d0987002240115cc9874375216034800a900062300348414573260c4d5d0983002240515cc9834375206134800a90006230550c9d80d64715203636800a9037152046369d0d94840de002a4001a8c00ea1007480521040049843104091d4d87002210491d4d835714302636800a840062010c4100126003a9443104151c8d875274316034800a94006210551c8d835274306134800a9427143056369d4990c40de002a5001a8400e2010c4100126006a88 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_41 : walk 7 0xe006009050060060010 L8 13 0 0 0xc84172504631c0088c01673542c059cd50b0022300168802673541c099cd507002230859d4d00d27632154049800a8c006a200368473652401cd89d0414da002a3099cc5410f2632751404b800a8c006a2059cc9410f2631752404b800a8c672153044a9d8c8550132002a3001a8800ea10078803210558c85d0076002a315885cc103e735621044d800a8c006a00034943210589054dc046002a2185094dc046621745304e800a88006a10c84100125003e90321058115cc842e6570432110800a94006a0002498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_42 : walk 7 0xf006009050060060050 L8 13 0 0 0xc84175206134c0088c74316025d88d51c40f6002a300188874326015d84d51c80f6002a318851d4c0de673215404c800a8c006a200388475236104d8c15d084de002a3188151c4cf6672304514c800a8c006a2184151c8cf6671304524c800a8c670215434c9d884c1513e002a3001a8800ea10078803210594d1c0844a002a319411cc844a6573042150800a8c006a0003494321059095c4c04a002a219055c8c04a6472153050800a88006a10c84100125003e903210400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_43 : walk 7 0x2304c00c030030040040 L8 13 0 0 0x1504104375261c091cd5870022300d1c9587732564104e800a8c0062200348414375260c491cd5830022304d1c9583732564014e800a8c006221584c811cda536710244d800a8c526710344d9d94c904142002a3001a8800ea1007480541040049832105158c9c4066002a11158c9c04664576321051800a84006a00c84100126003e903210410dd4987546713200e800a9000621050dd4983546703210e800a90576410323795d184c814a002a4001a8400e20006094 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_44 : walk 7 0x1c01a060060041021006 L8 13 0 0 0x10c8570236145c0089070246135d950dc8412a002a400188c562431071991948dc4106002a40d9491c41065243761056800a90006a3003a88651432071991584dc8106002a40d5851c81066143752056800a90006a3194850dc1462651473055800a9026513740559d950c8415e002a4001a8c00ea2007a84432151940c85d0e002a40d941085d0e065437216c800a90006a3003480432159441d0c882002a110c8500120001e98432155881d0c482002a2001494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_45 : walk 7 0x17013068014048060060 L8 13 0 0 0x108416453210721800a90652431070e918945cc14a002a4001a8873406215d90541c8d9a002a4194851cc10a4652170353800a90006a200388473416205d90145c8d9a002a4194811cc50a4652071353800a90006a2195041cc9326410752354800a9065710423579d904148d72002a4001a8800ea10078804210594d05c80aa002a1194d01c84aa6573104259800a84006a000348c421059508dc404e002a20014944210400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_46 : walk 7 0xe01c023060060050010 L8 13 0 0 0xc84102673541c0088c03672541d8c951c413a002a300188803672541c099cd5070022300d9c95073276514058800a8c00622003484654321071d94d90481daa002a3149904c1daa467325106c800a8c006a210558c81d36675413206f800a8c675412306f9d950c84166002a3001a8800ea1007a80321055851cc807e002a1159005cc84a5617403250800a84006a00034943210595004c9c825674013213800a94006a0002498321050d9485c022002a310994c5c0224326751023800a8c006a20c84100126003e90 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_47 : walk 7 0x1b01b064064018060060 L8 13 0 0 0x10c414653102724800a90365410272490d95c840e2002a4001a8c72406315d9504dc811e002a4194c51c811e4653170248800a90006a300388472416305d9500dc851e002a4194c11c851e4653071248800a90006a3194410dc93e654107325c800a90653107425c9d950c40976002a4001a8c00ea10078804310594490dc0ae002a1194090dc4ae651043725a800a84006a000348843104004984310400494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_48 : walk 7 0xf016029050060060050 L8 13 0 0 0xc841654302171f800a8c645213071f99508dc4112002a3001a88645123071f99504dc8112002a3191485cc1426754213059800a8c006a2003a84654032171f9950c1c8542002a3195081c4d126745302159800a8c006a2195041c8d126745301259800a8c67542103599d884c1516a002a3001a8800ea1007a803210558d1c08452002a315811cc84525637402139800a8c006a0003494321051895c4c052002a211855c8c0524627513039800a88006a10034903210400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_49 : walk 7 0x1c01c06206206201c000 L8 13 0 0 0x19441654321702f90c9945c0c2002a40d09945c0c24365127031800a90006a3090d945c0c24265137031800a90326514703190c9d94416e002a4001a8c00ea2007a80432059450c9c0c2002a0001498432055850c9c0c26543217031800a98006a0002494432045950c9c0c26143257031800a9851432670319945d0c816e002a6001a9400ea0004484 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_50 : walk 7 0xf00e00e070070070040 L8 13 0 0 0xc8416321540722800a8c623154072298c9505c11a002a3001a88613254072298c5509c11a002a3188550dc11a321675405b800a8c006a2003a84654321073098c85501d52002a3188c5501d52326541705c800a8c006a2184c9501d52316542705c800a8c216543705c8c85d950176002a3001a8800ea1007a803210558c851c0ca002a00014943210518c855c0ca5463217033800a94006a00024903210400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_51 : walk 7 0xf00e00d070070060050 L8 13 0 0 0xc8416354210725800a8c62543107258c995041d1e002a3001a88645321072d8d904941d4e002a309904d41d4e326751405c800a8c006a2003a84654320172d8d940905d4e002a309940d05d4e326740515c800a8c006a21950c841d5e361257405f800a8c261357405f8c9d9450182002a3001a8800ea1007a80321055810c85c9e002a0001494321051854c81c9e002a10014903210400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_52 : walk 7 0x1d01d06206206201c060 L8 13 0 0 0x10c814653210746800a9036542107469194c841d22002a4001a8c265431074691948c41d22002a40d949041d22432657105d800a90006a3003a8865432107319950c841d72002a4194d0841d724365127060800a90006a319490c41d724265137060800a90326514706090c9d944186002a4001a8c00ea2007a80432059450c81cce002a000148443204004984320400494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_53 : walk 7 0xf00f00f070070070070 L8 13 0 0 0xc841654321075b800a8c654231075b9950c841d76002a3001a88654132075b9950c481d76002a3195084c1d763216547061800a8c006a2003a84654032175b9950c085d76002a3195080c5d763206547161800a8c006a2195040c9d763106547261800a8c21065473618c85d95018a002a3001a8800ea1007a80321040049832104004943210400490 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_54 : walk 7 0x30048044020010001002 L8 13 0 0 0x18c8123576140c0089874615230c8dc595030022600168c75614320cc9c59143002260595cd00b13746502c00898005a3003288632049c4d590300226094c5d90325317640c00898005a30d085d94334217650c0089803546712c0d519c4b0022600168c00ca2006684632148d5d85030022608dc5950323716540c00898005a30c9c5914332716450c0089813546702c4d519c0b0022600168c00ca200668063204d085d9430022218c8134217650c00888004a118c8532416750c00888004a00042946320494c5d90325317640c00884005a318c8523516740c0088c004a0003890 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_55 : walk 7 0x38044042041020010008 L8 13 0 0 0x1884171436520c494d9d0300224009519cc74367521063800a900062300348872536410c850d9d4300225009519cc75367412063800a9400623009d194c702546731c0088c005a200508412576340c850d9d43002250494d9d035467302163800a9400624049cd950312536740c00890005a2085cd914321436750c008946721543064800a88009a1007c8012576340c49cd950300222085cd914302746531c00888005a10495d8d0312736540c0088821736450d9c8550c196002a200188400d20006c98 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_56 : walk 7 0x12009044024018040020 L8 13 0 0 0x10c4173516240c0089074605231c1d058d4b0022400168c74253610c05c9194f002240119cc94701724653c00890005a300328413574260c4d5d098300224041c9158f10724563c00890005a30c49915c0ee472016353c800a90372105463c9d0d94840f6002a4001a8c00ea10072804310441491d8f00223041491d8f10524763c0088c005a0002e984310405891d4f00224005891d4f01624753c00890005a110c4100126003894431048595d0c02a275164303f800a94006a108159cd042a276053413f800a98271340653e800a8400aa0005488 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_57 : walk 7 0x25058022024048010040 L8 13 0 0 0x1484170635412c050d5d8b002260d5905c80fe6357412017800a98006a300368412675340c418d5d0b002240d949c1059e3657420168800a90006a3159008c5cf2356702146a800a8c006a100568010675342c418d5d0b00224041cd590b10635742c00890005a0005cd518b2675031441800a800062100508812675340c419d4d0b00222005cd518b01735462c00888005a10499d4d0310735642c00888567210343d9d4980c519a002a2001a8400da0006e94 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_58 : walk 7 0x30048044024018001002 L8 13 0 0 0x1d5850c8372315460c0089874615230d8dd508400e002a600188c165432700998c8551c02a002a60d90549c02a6375421067800a98006a3003a8473516240d0dc994400e002a3114c589c02a4372651067800a8c006a1003890065432710998c8151c42a002a60d90149c42a6375420167800a98006a3114c189c42a4372650167800a8c006a4005a8072416350d51d8c8400e002a4150858dc02a5476321067800a90006a1150818dc42a5476320167800a90006a000589475614320d89d14c400e002a6099450dc02a6274531067800a98006a1149cd90400e5273641067800a84006a5099410dc42a6274530167800a985273640167800a9400aa0008888 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_59 : walk 7 0xe018024060050041002 L8 13 0 0 0x1d4c5908372603451c0089475316420d499d0c4076002a5001888165432700c95848d1c072002a50984d51c0fe2576143068800a94006a2003a8474216530cc99d50419e002a20d84915c0fe3276154069800a88006a100388c654032170a994c905c06a002a5098dd0540fa275634106a800a94006a20d89d4500fa632754106b800a88006a3005a8073602541d0d9d484076002a31184c95c0723476152068800a8c006a11908d45c06a374625106a800a8c006a000589074503261d9505cc8012002a519500c9c42e657042131b800a94006a019145c8c012647053121b800a80006a4005898 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_60 : walk 7 0x16019060024048041022 L8 13 0 0 0x1cc85950373216540c00890653041271c914d89c41aa002a4001a8c561243071c918541cc9aa002a40d8549d0116536147206d800a90006a3003a84562140371c91894dc05aa002a418855cc110e521764306c800a90006a1003a88650342171c914185c8daa002a414c19c8510e630754216c800a90006a309418dd0516625047316d800a90006a2005a80653021470198d411c8482002a31814d1c48826530721426800a8c006a0003a985621304701949851cc082002a2145891c0c825621730426800a88006a1195d0c8401a002a6004a94 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_61 : walk 7 0x26058023024048050010 L8 13 0 0 0x1484102675341c00894425613070d949185cc03a002a5001a8802675341c099d4d0700225098551cc102521764302d800a94006a200368471635402d590804dcf6002a5159084c1d065246710342800a94006a218550c9c12e516740234c800a94547216035595d08580d4e002a5001a8800ea1007880521058d4509c1a2002a11590c481dba643715206f800a84006a000348c52105914c1c846e634570122a800a8c006a0002498521051894dc4022002a2001490 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_62 : walk 7 0x1400a048030041021006 L8 13 0 0 0x1cd09944374602351c0089475126340d15cd84803e002a500189074315620d49c40d906a002a5109d8c1443e745236106e800a94006a400388873426510d05cd58086a002a4085c1950c3e724160356e800a90006a200388473502461d95d0c8406a002a5185c8114c6a002a100289876215430cd9d148403e002a60c5d501883e736145206e800a98006a10c9d194046a713250466e800a84006a200588c76453201d81c904d43e002a6141c4c9183e706521436e800a98006a5101d88c546a754031626e800a94006a40c1d450986a763042516e800a98006a3007880 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_63 : walk 7 0x3404a048030041021006 L8 13 0 0 0x1cd09944370135264c00898653102473f98d4409d042002a6001a8c73426510d854c091c6e002a614d851c81ba631750422e800a98006a300388474315620d94c9d005aa002a319485c10d36316275406f800a8c006a1003888564201373f99148dc41ba002a215905cc09aa425176306f800a88006a1003a9065043217119814c51c84a002a614d811c850e630751242a800a98006a319140dc490e002a4004a8070246153d518805cc42002a41499004dc6e542760312e800a90006a2141908dc44a540762132a800a90006a0005894 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_64 : walk 7 0x1c01a061060042024010 L8 13 0 0 0x1cd41188771504263c0089872604153d951cc84016002a600189465432107679950049cc6e002a61590085cc6e657403211e800a98006a5003a8073504621d4990dc407e002a5191484dc1aa5624703144800a94006a000388834652170638c9951c41a2002a20d95085c1ae547236016d800a88006a0003a8c73604512d8550dc807e002a6151848dc1aa6514703244800a98006a00c5591c81a2647135026d800a80006a3005884465321701590d9485c05e002a310958c5c05a4327651029800a8c006a210594c9c05a4317562029800a8c006a1005a90 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_65 : walk 7 0xe01502a051060050028 L8 13 0 0 0x1c501588f6453021708800a984653021716918d409c44e002a6001a90463501276899410dc489a002a61018d485caa6450731227800a98006a4003a8071405623d188d405d12002a401098d5c5be4026753159800a90006a0003888354610276884c9519c1be002a2059410c9db62416573070800a88006a0003a8453641207089950c41c852002a61584d1c089a002a1002a9435641207168d51849c04e002a50c551881caa5361740227800a94006a10d491841d123125764059800a84006a2005a8c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_66 : walk 7 0x1c01c062060060011002 L8 13 0 0 0x10c816543210734995041cc842002a6159041cc8426547103218800a98006a5003a8002674513cd95049c13a002a10d1949c412a002a000288c03674512d950c9c4126002a3099504dc13a3265741058800a8c006a109194dc412a7432650156800a8c006a000588803674512c099d144f0022300d9d144b4327651030800a8c0062211940c9c4de437652014c800a8c427653014c9d0c9940552002a3001a8800ea0007490 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_67 : walk 7 0x1c01c06106206200c010 L8 13 0 0 0x1944101376245c0089801376245c04dd891700226001694416532072c9854c91c0b6002a61458c91c0b66573214031800a98006a5003a8465432107499950c841d32002a61590c841d32653274104f800a98006a510594c81d5a6153274057800a985163274057995cc850172002a6001a9400ea1007a80651050c8595c08e002a100149065104c919405cba002a000148c651048d19405cba327465012b800a8c006a0002488 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_68 : walk 7 0x1c01a061061042024018 L8 13 0 0 0x1c981054f71504263c0089872604153d950c1c847a002a6001894654302176998150c5c8ba002a614190c9c4ba6574302132800a98006a5003a80543620174e94990c1c542002a508150d9c5b25062437159800a94006a0003a88643510274e98550c1c942002a604190d5c9b26051437259800a98006a0003a84436521071790c9945c0aa002a210c5589c0aa002a1002a90346521071790d9485c062002a40d09945c0aa435276102b800a90006a20d05589c0aa436175202b800a90006a1005a8c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_69 : walk 7 0x1c01c062062061019006 L8 13 0 0 0x1950c841ca26514320729800a985614320729994850c1cae002a6001a946543210758994410c9d66002a6158410c9d66654372105a800a98006a5003a80432651072990c81945d66002a0001a90342651072990c49941cae002a40d081945d66436571205a800a90006a0003a8c24316507238904d95c09e002a408c5195c09e4327651033800a90006a3003a881652430723858950dc09e002a6054990dc09e6517432033800a98006a5085194dc0e6002a2004a84 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r7_70 : walk 7 0xe00d00b070060050030 L8 13 0 0 0xc841436521074090994c41c9a002a4001a88536412074094590c81c9a002a509504d81d56002a2002a84635402174089900d45d56002a205940d09d56213675405e800a88006a118150c85c9a002a6004a80365421073a8c919441d0a002a20c559081d0a3217654057800a88006a10c195085d0a3207564157800a8831074652578dc8595017e002a2001a8400ea0007a8c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem t7 : Table 7 L7 L8 :=
  consRow r7_0 (consRow r7_1 (consRow r7_2 (consRow r7_3 (consRow r7_4 (consRow r7_5 (consRow r7_6 (consRow r7_7 (consRow r7_8 (consRow r7_9 (consRow r7_10 (consRow r7_11 (consRow r7_12 (consRow r7_13 (consRow r7_14 (consRow r7_15 (consRow r7_16 (consRow r7_17 (consRow r7_18 (consRow r7_19 (consRow r7_20 (consRow r7_21 (consRow r7_22 (consRow r7_23 (consRow r7_24 (consRow r7_25 (consRow r7_26 (consRow r7_27 (consRow r7_28 (consRow r7_29 (consRow r7_30 (consRow r7_31 (consRow r7_32 (consRow r7_33 (consRow r7_34 (consRow r7_35 (consRow r7_36 (consRow r7_37 (consRow r7_38 (consRow r7_39 (consRow r7_40 (consRow r7_41 (consRow r7_42 (consRow r7_43 (consRow r7_44 (consRow r7_45 (consRow r7_46 (consRow r7_47 (consRow r7_48 (consRow r7_49 (consRow r7_50 (consRow r7_51 (consRow r7_52 (consRow r7_53 (consRow r7_54 (consRow r7_55 (consRow r7_56 (consRow r7_57 (consRow r7_58 (consRow r7_59 (consRow r7_60 (consRow r7_61 (consRow r7_62 (consRow r7_63 (consRow r7_64 (consRow r7_65 (consRow r7_66 (consRow r7_67 (consRow r7_68 (consRow r7_69 (consRow r7_70 (emptyRows)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_0 : walk 8 0x3200d088084060050080040 L9 13 0 0 0x1cc8165414492158c30022504d61188331784260c00894005a410d60588321835740c0089431824750c8d46011f0022500169000ca1006680521060995d04352418630c00890005a11950523517840c0089041853620c4994d2030022400168400ba000548c431060d91d44343518620c00894005a11950532417850c0089451842630c4d9096030022500168400ba01504150682471c008846541514c6009b0022100128000aa3008488654140049c73204c84100127000e98 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_1 : walk 8 0xf0320480440a00900c0080 L9 13 0 0 0x18c8143581720c860d59030022508d45a10310835264c00894005a410d605c8321835640c0089431824650c8d46011b0022500169000ca1006a805210609159c4303824561c00890005a110614dc8323516840c0089041853720c15890e070022400168400ca000588c431060d519c4302835461c00894005a1146109cc332416850c0089451842730c118d4a070022500168400ca01504150782461c0088445318027d14c6009f0022100168000ba3008c88541050d605c8341853720c0088c51842730d14c6009f0022300168800ca0003c98321040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_2 : walk 8 0x7208d088084060050080040 L9 13 0 0 0x1cc8165414492158c30022504d61188313548602c00894005a410d60588321835740c0089431824750c8d46011f0022500169000ca1006680521060995d04352418630c00890005a11950523517840c0089041853620c4994d2030022400168400ba000548c431060d91d44343518620c00894005a11950532417850c0089451842630c4d9096030022500168400ba01504103547812c008846541514c6009b0022100128000aa3008488654140049c7320400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_3 : walk 8 0x380340c00c0084048001002 L9 13 0 0 0x1508138546120c0089438456120ce145908300225001690542061905c8c30022521945c8c315824703c00894005a4002e8c54204e1518483002250e115848335804621c00894005a41508143805261c0089453804261c15c9204f0022500169000ba3006284543061d058c830022521d458c8315834602c00894005a4150c142805371c0089452804371c158d204b0022500169000ba100628854214d6051883002250d605188335814620c00894005a41508543815260c0089453814260c55c9200f0022500169000ba3150c542815370c0089452814370c558d200b0022500169000ba20096805430550c500120000e9c54205508500120000e98 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_4 : walk 8 0x1e02c0420810c00c00a0010 L9 13 0 0 0xc84158347210d21498c070022516109cc4303615842c00894005a400328c58437210d214d8807002251610dc84303685712c00894005a4160d1c84343815602c0089453804712c0d85610b0022500169000ca3006a88532061891d44302783651c00890005a3218d1d44303782651c0089003852741d410e085f0022400168c00ca2005884432144e10994343615802c00894005a304e10994343615802c0089413842650d0d85600b0022500168c00ca2150c921843560c0088c31842560de058c901402002e300198800c61008f805320550c900120000e98432140049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_5 : walk 8 0x3c03a0c10c00c0082044020 L9 13 0 0 0x10c4128456310ca14d90430022500169028546310ca1518c43002250a1158c4324805613c00894005a400328c431060d815c8703784612c00894005a4211815c8704783612c0089404813752c41520c9f0022500169000ca3005888432040da11c8703684721c00894005a4011a0dc8704683721c0089404823651c81520c5b0022500169000ca300588454314e009518700224120094d8776584321000800b9000663150c530814572c0089040813572da1c950c4006002e400198c00c62150c930824561c0089040823561de18550c8006002e400198c00c61009f80543240049c5431400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_6 : walk 8 0x360390c00c0044088081042 L9 13 0 0 0x1508138547120c0089438457120ce145d08300225001690542050e0149c70022514e0109c715824603c00894005a4002e8c54204e151c483002250e115c48335804721c00894005a41508143805271c0089453804271dda0c5508006002e500199000c63006584543050a054d830022514a050d8305834712c00894005a4150c103548217c0089403548217c0d52085f0022500169000ba100628854214960518c3002250960518c325814630c00894005a41508512548306c0089412548306c49520c1b0022500169000ba3150c542815360c0089452814360d9e08150c406002e500199000c62009980542140049c5430400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_7 : walk 8 0x6a095094068090060080040 L9 13 0 0 0x194c574206098dd44300224006150d8b01854362c00890005a20498d160312634580c00890768425013039e1909440c16002e4001c8800e20006c8442104419520cb002221d08110654382c00888004a121145d80b10654832c0088867853410203a1d950c8401e002e2001c8400e2000688c74204498d160310845273c0088c12634580da1d4d004816002e300198400d60003f947420400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_8 : walk 8 0x1703204c0c80300a00c0080 L9 13 0 0 0x1504131782650c54e109c3002260a0d901c720846153c00898005a30c5e0994313582470c00898786352401029e18d490041e002e6001c8c00e220070806320415a109c7002230c1e0994706583472c0088c005a2011894e0704625381c0088c78651243004a1c490d9401a002e3001c8800e20006c8432106058d5c830022218c8130782651c00888004a10c5e0994331782650c0088874586132003921d44980c62002e2001c8400e2000689063206098d1c0710835264c0089004625381d5e105880c16002e400198400d60003f94421040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_9 : walk 8 0x3030048044024018080080 L9 13 0 0 0x1484186432710e14d09c4300226215891c4341853720c00898005a300328445871320d161c4c830022605960d08341783520c00898005a31161c4c8345871320c0089841853720d0614dc830022600168c00ca1006a80521061948dc4321765830c0088c005a1055a10c8321765830c0088c31864720c85d960c30022300168400ca0005890521040049c62106190c9c4331864720c00890005a11161c4c8331784620c0089045871320cc6191c830022400168400ca0188410012700629443106118d5c4341753820c00898005a1105d4e08341753820c0089841753820d05d4e0830022600168400ca010c4131764820c0088431764820cc5d920830022100168000ba510c4100127009688 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_10 : walk 8 0xe0280440030c00a0090010 L9 13 0 0 0x14c4183625410e148dd04300226218d1d48306872541c00898005a200328453841720d4e105c830022618a105cc312836540c00898005a214e105c8353841720c0089862841730d411ce1870022600168800ca1006a806210605195c830022214e105c8306872541c00888005a114e105c8361782450c0088853841720d821c91470022200168400ca000668c6210618c9d04305873641c0088c005a118a105cc313825640c0088c62841730d811ca1470022300168400ca000589453105884103752841c00888004a318841001250026903210455a0c90312586340c0089813685240c0089400920002e9c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_11 : walk 8 0xf0280440030c00a0090090 L9 13 0 0 0x14c4183625410d4e105c830022620d915c8302836541c00898005a200328453841720d4e105c830022618a105cc312836540c00898005a214e105c8353841720c0089862841730cd04a01970022600168800ca1006a806210605195c830022214e105c8360782451c00888005a114e105c8361782450c0088853841720d504e009f0022200168400ca000668c621058a105cc303825641c0088c005a118a105cc313825640c0088c62841730c904e015b0022300168400ca000589453105884178432651008800b88005631884100125002990321040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_12 : walk 8 0x4308c018024060050080080 L9 13 0 0 0x10c4183524710e108d9c4300225218d15c4341736820c00894005a200328441786320d05e18c8300225105cda08341736820c00894005a21060d9c8341836720c0089441736820d05cda0830022500168800ca1006a806410618951c4303842671c00888005a1145c9a0c313842670c0088851726830e19cc9504022002e200198400d60005b8c641040049c5210614c99c4351726830c0088c005a104d61188351726830c0088c51826730d45c9a0c30022300168400ca01484100127006290321060d491c4341836720c00894005a1105e18c8341786320c0089441836720d060d9c830022500168400ca00c84151826730c0088451786230d46099cc30022100168000ba4008c98 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_13 : walk 8 0x2a015094068090060080040 L9 13 0 0 0x1d081653149ce1058300225085e0d18321783460c00894005a308de0518323781460c008946857342100ba159d0c8040e002e5001c8c00e21006c805310451a095c30022300de0918705783461c0088c005a1194c514682570c0088c7846253010ba1d950c8400a002e3001c8400d2000688865314c84100126000e9c65316098dd44330682571c0088832681570e11d948c400e002e200198000d61003f90 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_14 : walk 8 0x360160890c80300c00c0020 L9 13 0 0 0x1d8c154214d8a1c543002240c5a09d4331682750c00890005a20c9a05d4332681750c008907865421300da11d5884c05e002e4001c8800e21006c804210411a09d4700222011a09d4704682751c00888005a11508576384250104800b88763841502049e18d0854042002e2001c8400de0006b8c54214c84100125000e98542140049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_15 : walk 8 0x380340c00c0082041009006 L9 13 0 0 0x150c138546210c0089438456210ce14990430022500169054214a151cc07002250a115cc076354870210c800b940066400318c54304e1518843002250e11588437254861300c800b940066421d45908314785602c0089415784602e1d8c950403a002e500199000d63006c88543061d098c430022521d498c4303785624c00894005a4150c17162854030b800b947162845030ba1d849500c36002e5001c9000de2006b84542150c6149830022514c61098312685734c00894005a4150856073854120b800b946073845120ba19c0d504836002e5001c9000de3006b8054305508500120000e9c5421550c100121000e98 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_16 : walk 8 0x270230d00280140880c00c0 L9 13 0 0 0x10841531060590dc830022500128885423610cc1a15c8700225101e098c740782631c00894005a200328435681720cc5a15c8300225105e098c341782630c00894005a20d5a05c8375108632409800b947685210430e961c8418d08e002e5001c8800ee100738053104d5a05c8376841523004800b88006610d5a05c8376840523104800b8835681720e1d584090c3e002e200198400e20006190421061149c05b75368142003800b940066121149c41b75368042103800b9448127056dd60d841085e002e500198400e2000618c53105084100123000e98521040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_17 : walk 8 0x5408a0070880500a0060020 L9 13 0 0 0x1908142581630d096058c30022705d20c94310847263c0089c005a31096058c342581630c0089c7538164020b9e14c580900e002e7001c8c00e21007080731060591d483002231016098c707683451c0088c005a11056098c341582670c0088c76852143027a159c48d0012002e3001c8400e20006c887310609cd944330582761c00888005a1098e105436548273010b800b8832581760e15d8850c012002e200198400e20005e9073104c9605d0320836174c0089031582740da1509c04c0e002e400198800d60003f9832105084100123000e94 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_18 : walk 8 0x2700b0980240600900c00c0 L9 13 0 0 0x10c4183524610d0da05c8300225101a0dd4757621803403800b940066200358443681720d0da05c8300225105a0dd4357620813403800b940066210da05c8343681720c008947685210430d961c9840d05a002e5001c8800e210073805210605d158c300222101a0dc8740683751c00888005a1105a0dc8341683750c008887863105420a9e0d8409503e002e2001c8400e20006c8c521048da055c376438150202800b8c0066108da055c376438051202800b8c23681570e1d94c410842002e300198400e2000619043104c84100124000e98521040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_19 : walk 8 0x330270c808c0300500c00c0 L9 13 0 0 0xc84185324710cc1a09d070022520d49c05b46751820305800b940066400358431682740cc5a09d030022520d49c41b46750821305800b94006640a055c10f65748103217800b9438127056d1961c40c866002e500199000e210073805410605cd1883002250c1a09d0730682741c00894005a10c5a09d0331682740c008947628105430fa19d44090cd6002e5001c8400e20006c885410420c945d376152483006800b8800661060c941d376052483106800b887683510421499e040950c46002e2001c8400ee000648c541040049c5210400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_20 : walk 8 0x1b0270580a40a00500c00c0 L9 13 0 0 0x10c4182435610cc9a051c3002250209505cf76528140307800b940066200358423781560cc9a051c3002250609501cf76528041307800b940066208de0558332681470c0089467842105310a195d0408c6a002e5001c8800e21007380521059cc9520404a002e2020d1458b76154328013800b8800661060d1418b76054328113800b8876853104210a19c40c95046002e2001c8400ee000758c521048de0558367438150207800b8c0066108de0558367438051207800b8c23781560e1d19440c86a002e300198400e20006190431040049c5210400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_21 : walk 8 0x63098094060044028080080 L9 13 0 0 0x1084186425710e0c915c4300226208d19c4331845720c00898005a500328416485320cc5e1508300226059214c8331785420c00898005a50c6115c8331845720c0089831845720cc6115c830022600169400ca1006a804210619095c4321746830c00894005a1051a0d48321746830c0089421746830c85d1a0c30022500168400ca000588c621040da1094704823671c0088c005a104da1094314823670c0088c748653210089e0d5908404a002e3001c8400e20005e9043106150d9c4331745820c00898005a10c5d1608331745820c0089831745820cc5d160830022600168400ca014c4104832571c0088414832570de09950c404a002e100198000c64008f88651040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_22 : walk 8 0x3301608c0c80300600c0080 L9 13 0 0 0xc84184325710c10e1588700225009a114c720784361c00894005a400328431682750e098d1c07002250c5a09d4320834761c00894005a40c2189d4720834761c0089430862751c820d1d870022500169000ca1006a805410605cd588300224011a08d4730862751c00890005a10c5a09d4331682750c0089030862751cc2189d470022400168400ca0006688541040960d90703862571c00888005a104214d18b10853462c00888783641520159e04d509804e002e2001c8400e20005e8c3210610c95c0720734861c00894005a01084115308264c00880004a3003898541040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_23 : walk 8 0x330320c80c40240180c0080 L9 13 0 0 0x10c4152104c5e118830022500129005684321cc1e1188700225015a10c8730784621c00894005a400328431784620cc5e11883002250c5e1188331784620c00894005a40c2191c8730864721c0089430864721cc2191c870022500169000ca1006a805210481d960c720765831c00890005a1215891c0720765831c0089020765831c81d960c70022400168400ca000588c43104c1d9208730764821c00894005a12118d5c0730764821c0089430764821cc1d920870022500168400ca00058885210448e151c312308465c0088c005a010c4113208564c00880004a2003898541040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_24 : walk 8 0x330330c80c40240180c00c0 L9 13 0 0 0x10c4152104c5e118830022500129030784621cc1e11887002250c1e1188730784621c00894005a400328431784620cc5e11883002250c5e1188331784620c00894005a40a055c11b57641082323800b94476510832239521d840c892002e5001c9000ee1007380521060915c05b47631580218800b900066120915c41b47630581218800b9028157046dda10414c8d6002e400198400e2000618c431060d51c05b57621480318800b940066120d51c41b57620481318800b9438147056dda144108cd6002e500198400e20006188541040049c5410400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_25 : walk 8 0x1c0380430c00c0082024020 L9 13 0 0 0x1d841543244da11c8300224051a0dc8310864723c00890005a305d218d4313784650c0089014783650c59020c9f0022400168c00ca2006680432040da11c8700224011a0dc8704823651c00890005a3150c930824561c0089040823561c09d9060f0022400168c00ba00062844310550c917486350c00888004a0150c900121002698543240049c761050c4100127000e94 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_26 : walk 8 0x3402a0c0088050081041006 L9 13 0 0 0x14c8583427610c00894532161849cd030022500129084356120e10c59c830022521580dd0715834702c00894005a400328887536210e0d09d8430022521d4d884332785061c00894005a41209584c345802631c0089454802361cc096051f0022500169000ca2006a84542161c8590c30022521951c48341685072c00894005a2095a0d00725843601c0089452843061d009604db0022500168800ca100668c532161d18c8070022514c8515734802c00894004a41508525643801c00894004a30042805421610d5884325683401c0088c005a11508500120002a9c532160d15c48315784302c00890005a2002098 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_27 : walk 8 0x270290d00220440880900c0 L9 13 0 0 0x1484181463720c008945210601d098c70022500128c85623410cc2115c870022500e1149c703845271c00894005a300328435481720cc5215c830022504209590f10825643c00894005a30d5205c8330845721c0089424508136c914204db0022500168c00ca1006a80531060518dc830022500a114d8702845361c00894005a10c5e1518331785460c0089434508127cd142049f0022500168400ca0006688521044da149c310625843c0088c005a014c4174860523115800b8000562003b9053104d5205c8304128563c00888005a1002098521040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_28 : walk 8 0xe0380430440c00900a0020 L9 13 0 0 0x10c4182436510e108dd4430022600de0990703782451c00898005a200328443851720d0e145c830022604a0d914312836450c00898005a210e145c8343851720c0089840873561cc21095c70022600168800ca1006a806210605519cc30022210e145c8304873651c00888005a110e145c8341783560c0088843851720d021cd5870022200168400ca000668c6210618c9d44304873651c0088c005a10854da10313824650c0088c21536840e159cc508056002e300198400d60005b903210485618d0321586340c00898005a00c84121536840c00880004a400389c621050c4103742851c0088c004a2001c94 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_29 : walk 8 0x1c0380460c00c00a0021002 L9 13 0 0 0x10c8183615720c0089084615720e09419cc70022400168c543060d855c8300224211855c8312864703c00890005a3002e8843204a10d8543002240a0d1854324803651c00890005a3150c132804561c0089042803561c09d9204f0022400168c00ba200628443214d46109c30022411460c9c312764803c00890005a321d158c0713784652c0089014783652c49d9200f0022400168c00ca2006680543050c8562758104308800b8800560001f98432050c8500120000e9c432061cc189470022421d01894712784603c00890005a310c8512764803c0089012764803c49d9200f0022400168c00ba010c8500127006c94 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_30 : walk 8 0x360350c80c80300c0081042 L9 13 0 0 0x1508182634710c0089482635710c6149900f0022500169083517420c50e1580b00225054e1180b12835604c00894005a400328854206098d1c43002252098d5c4321835064c00894005a420d41d09b03528417c0089403528417c0d4a105f0022500169000ca20066845421609cd180700225209cd580720835174c00894005a404d4a101b13528406c0089413528406c4d4a101b0022500169000ca200668054205d88d5042002002e21508176382541014800b88005611508567382540114800b8800560004b8c542140049c5420400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_31 : walk 8 0x1e0260580a10a00c00c0010 L9 13 0 0 0x1484185417320ce085914300224060d1498301783652c00890005a300328885427310ce0499143002240a0d1458302783651c00890005a300a0d590702635841c0089003862741c188e051f0022400168c00ca2006a8443215d58d2008422002e30c21891c776583240115800b8c006620820d518776583140215800b8c30862471de194c850052002e300198800e21007280521050c8567485302112800b8c00560001f98321040a0d590700222009a15cc702835641c00888005a110c8530862471c0088820835461cc21891c70022200168400ba0006294432140049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_32 : walk 8 0xf0260580210a00c00c0090 L9 13 0 0 0x1484181435620ce085914300224205915cc313804562c00890005a300328882435610ce049914300224209915cc323804561c00890005a310e189c0702635841c0089043862701e1d94c850052002e400198c00d62006d844321609915cc700223055208dc341783652c0088c005a2095204dc342783651c0088c46238107d188e041f0022300168800ca1006680521050c8567058342112800b8c00560001f98321050e189c070022210e189c0743862701c00888005a110c8510835462c0088820835461d188e041f0022200168400ba0006294321040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_33 : walk 8 0x4e0b10460480900a00a0040 L9 13 0 0 0xc84175404c941a107002240012887540409611cc7002241d50132506841c00890004a2002a846321505609cc303752481c00890005a2109605cc320834651c0089040852731c0dd492070022400168800ca10058807540609d1940701743582c0088802743581d148204df0022200168400ca0003c8c63215084142508731c00880004a3001c94632140049c7540400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_34 : walk 8 0x7208d08c08c070070080040 L9 13 0 0 0x19505732060195d04b0022300614d18b01853462c0088c005a21d950ca0402676382540117800b8c76283540117a1d8c9500466002e3001c8800fa0007284732060d05d80b67584321017800b8400660002394732060d45d80b10835274c0089467485321017a19d50c84066002e5001c8400e200042907320400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_35 : walk 8 0xf01c01c0620e00e0090080 L9 13 0 0 0x10c8183614502c6194c1cb0022606158c1cb10836245c00898005a51d950c86002a67514328010800b98576143280109961c4c9006a002e6001c9400fa100768065104192149c70022100985160f37241658031800b840066000318c6510419214dc704683572c0088c005a100d85160b73284651016800b8c273416580318ca1c59500ca002e3001c8400ee0006188651060594dc0b02614583c0088c03614582dd20c9940466002e300198800d60003f90321040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_36 : walk 8 0x6309c09c062060060090080 L9 13 0 0 0x19441743260d85d40b0022400985160f02614583c00890005a300d85160b03614582c00890765483201169e1194c84066002e4001c8c00e22006c80432060981d4530022320d81d45308346275c0088c005a21d0c976584312018800b8c76584213018995e04c9006a002e3001c8800de0006b8474324004987432400494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_37 : walk 8 0x4e0b104c04a0b00a0090040 L9 13 0 0 0x18c857540405d4d20b00224005d4d20b01753482c00890005a0002e887540409d0d60700225009d0d60702743581c00894005a01d5017654321801b800b80005620049847540609d1940701753482c0088802743581cdda09504076002e200198400d60003f8c7540400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_38 : walk 8 0xf03104c04a0b00a00900c0 L9 13 0 0 0xc84182546701c4961810f0022600168c83406521c4a01950f0022605960c1cb12806543c00898005a300328826483071c8601914f0022609920c1c721806453c00898005a30208d45936723584102b800b983721854601b8e19c9504076002e6001c8c00ee20073846321609519c0700223205159c0f3720685413a800b8c00662209519c0f3710684523a800b8c7654832101c8e1c841518be002e3001c8800ee1007280321049920c1c70022118c8557308614213800b8400560002d94632145960c1cb47308625113800b8000662002390321040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_39 : walk 8 0xf02e05102c0d00d00c00a0 L9 13 0 0 0xc84181645702d5d8c9006016002e500198c15483072d5d88d006016002e505520c1cb75632841019800b940066300388883405612e10c1c85b00225020c985533657248101d800b94006630208d85532657348101d800b943267814501f8ca195d0407a002e5001c8c00ee20076845321605915c0b00223205915c0f3267504812d800b8c006621d950c84203e36712058436800b8c26713058436a1d8c95004de002e3001c8800fa1007580321051d854ca0006002e114c8564732158011800b8400560003090321040049c5321400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_40 : walk 8 0x380380c40c40c203200c000 L9 13 0 0 0x150c187516402c1945d20b0022701d45920b10857436c0089c005a620dc9581303625784c0089c03725684c094dd21b0022700169800ca1006a80762041d05960b03725684c00884005a0002094762041d45920b10875624c0089403725684c0dc95a130022500168400ca0003c90761061d45900b07416582c0089407516482c421d58930022500169000ca0003c8c541041d45920b06517482c0089c07516482c4215d0db0022700169800ca01504107516482c00880004a3005488 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_41 : walk 8 0x1d01c01a0e00e00c2024080 L9 13 0 0 0x10c4103584621c0089004583621c09a1054f0022400168c431040da1144b00224011a0d44b10784653c00890005a3002e8884613702c42191d4f00224042191d4f10864753c00890005a3205591c0f10864753c0089010864753c42191d4f0022400168c00ca2006a80432040d6118870022401160d88701864573c00890005a3209951c0f4732165803a800b903742165803a90de085940b6002e4001c8c00ee0006f84432059c950e0040267512438014800b8400720002698431061184dc0b57628431001800b980066010c4110764853c00880004a2003b94432040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_42 : walk 8 0x1b0190160e00c40280a00c0 L9 13 0 0 0x1084181763520c008904210481e119470022400128c84623710c81e1194700224081e1194720784651c00890005a300328413684250c4da10943002240dd41184a00e37450861217800b90007230a051c0db47610835221800b907368041521ba1d0c185487e002e4001c8c00ee10079804310605d8d483002241d9490c6001247123856031800b9000721205d9148f4703268513a800b907258614031c921c04c994da002e4001c8400ee00075884310409610dc767431852006800b88006610023984210608d1c41b57306481207800b8c006601084100126002d94431040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_43 : walk 8 0x2d02d0c200e0d00d00300c0 L9 13 0 0 0xc84110783642c41e0d90b0022500168c10783642c41e0d90b00225041e0d90b10783642c00894005a300328881537206d5d810c8605a002e5060c9c15b7635082411f800b94006630608dc15b7625083411f800b94376208541228ca1d9410496002e5001c8c00ee200798053204dd849502062002e309d84d50206232765841032800b8c00722210d5c81b3760258412f800b8c2760358412f9da0c85140de002e3001c8800ee000788432106054dc81b7654832011a800b9400660002390532040049c5320400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_44 : walk 8 0x3200d08c08c070070080040 L9 13 0 0 0x1cc81654144da091c30022504da095c310835274c00894005a41d950ca040325648732100d800b944658732100da151d8c8045a002e5001c9000fa100728032105950500120000e9c6541415e109873728654010d800b800066100238c6541415e10d8701853462c0088c2738654010da0c99d50405a002e3001c8000e21004288 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_45 : walk 8 0x1e01a01c0e00e00a10c0004 L9 13 0 0 0x1d9414321605d4d80b00224205d5180b01754683c00890005a31d58850c203a47513628021800b903751462802190de1854807e002e4001c8c00fa1007280431050c8500120000e984321411a0dc875716432800f800b8000661002394432140049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_46 : walk 8 0x1b01a01c0e00e00210c0084 L9 13 0 0 0x10c4123684701c0089024683701c85a11c0f0022400168c43105d0994e0040e002e41cc99520040e74362850116800b900072300378824683701c8da11c0700224091a0dc0774358612023800b900066321501cc5b4713685201b800b903714685201b90e1d854807e002e4001c8c00ee2007684432160594dc0b00224205951c0b21784653c00890005a31d58050e083647831605221800b9037841605221921cc581488a002e4001c8c00fa1007280431050c8500120000e984321491a0dc0775681430210800b8000661002394431040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_47 : walk 8 0x380380c40c40c4038001002 L9 13 0 0 0x1d88176214004805430550c500120000e9c5430550c500120000e985430550c500120000e88 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_48 : walk 8 0x1e01c01c0e00e00e0081002 L9 13 0 0 0x1d94143215d0c99406026002e41cd09940602674386520123800b90007231c90d940602674286530123800b90732865401239e10c9944092002e4001c8c00fa2007b80432050c8500120000e98432050c8500120000e94432140049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_49 : walk 8 0x3a03a0c40c40c40380c1002 L9 13 0 0 0x1d881543155d850c8208e002e511d854c8208e57643218022800b94007240dd85508208e57634218022800b94476352180229d950e084096002e5001c9000fa3007b805430550c500120000e88543140049c5431400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_50 : walk 8 0x3a0390c40c40c4038081042 L9 13 0 0 0x150c118546302c0089418456302c614d900b0022500169018546302c61518c0b00225061158c0b76543821024800b940066400358c5430595c490e005e002e5191c494e005e5476238101f800b940072418dc4952005e5376248101f800b944376258101fa1d50d884096002e5001c9000fa3007b8454315d58090e045e002e51d18094e045e5467238011f800b94007241cd80952045e5367248011f800b944367258011fa1950dc80496002e5001c9000fa3007b805430550c500120000e88543140049c5430400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_51 : walk 8 0x1e01e01d0e00e00e00c1022 L9 13 0 0 0x10c8108437216c0089008347216c2109cc5b0022400168c08437216c210dc85b00224020d1c85b76432581025800b900066300358843204551d8ca0066002e4054dd90a00664376158201e800b90007230549d90e00664276158301e800b903276158401e90ca1d94409a002e4001c8c00fa2007b8443215d950c8420d6002e41d94d08420d676543081237800b90007231d9490c420d676542081337800b90765320814379da150c840e2002e4001c8c00fa2007b80432140049c43214004984320400494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_52 : walk 8 0x380380c40c00c0022005002 L9 13 0 0 0x150c5762061cc194870022208de1184382764501327800b8800660003190762061d01948715784603c00890005a2091e0d8438543761020c800b9082763501427a1d950c8402a002e4001c8800ee000618c43205d881001241d88100123001884762049d218c4323784610c0089024783610e150dd840826002e400198c00d60003f94 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_53 : walk 8 0x6030048048030081081006 L9 13 0 0 0x1d8c1632140049c75405508500127000e9875405508500127000e8c632155085001261508500123001880 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_54 : walk 8 0x580a4041082082041018024 L9 13 0 0 0x190c175214e1499043002250012907521521498c43002251d48565437820127800b9400564002d8c64304e095904374526831027800b9400664120958c4373526841027800b9462437850127a1d950c840a2002e5001c9000ee3006488643040049c64304004847521550c900127150c9001210018807521550c900121000e98 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_55 : walk 8 0x6308c08c003060060090090 L9 13 0 0 0x1d0c932104004906510409a0d50700221049a0d50373816502428800b84006601944100124003b8c651040da095077328651400a800b8c0066104da095037328650410a800b8c728165034289e0d948410a6002e3001c8400ee01944100124006e88651040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_56 : walk 8 0x3c03c0c30c30c00c0030030 L9 13 0 0 0x150c97610609c1585300221209c5581354763108232800b840066000318c761060dc1585376541328032800b8c0066120dc5581376540328132800b8c54762108332a1d950c840aa002e3001c8400ee000648876104004947610400490 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_57 : walk 8 0x1b0270580a40a40580c00c0 L9 13 0 0 0x1484185407312c210d458b00224020d1458b4376152801a800b900066300358485417302c610d418b00224060d1418b4376052811a800b90006631d950c8420a647610528333800b9037610528433990e1d4840aa002e4001c8c00fa100798043104214905cf002210614901cf56710438233800b840066000319443104209505cf5267143801a800b94006610609501cf5267043811a800b94267104385339d4a190c40aa002e5001c8400ee0006488431040049c5210400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_58 : walk 8 0x7108c08a086060050030080 L9 13 0 0 0x1cc85654048d41e1070022420995d00702653481c00890005a0002e8c65404c901e1470022520d91d40703642581c00894005a01950101563482c00880004a3004688654040994d20702653481c0088c03642581de0c995040ae002e300198800d6008d61c10703542681c00880005a6005b84654040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_59 : walk 8 0x24012088048030081041006 L9 13 0 0 0x1d8c1542158d61c8430022420d49904363527810c00890005a1002e9c54215cd2184830022520d45d08373416820c00894005a21508500127003898542161915c48373416820c00898005a221d51884363527810c0089c56128430c0088800921004a8c54215d920c48373486120c00898005a519d60c84363587210c0089c37216840c00894009241508500123005480 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_60 : walk 8 0x64098082041044088021012 L9 13 0 0 0x194817431609c58d030022409451a0c318376402c00890005a3002e9474314d4521c8306785312c00894005a4148d1a04335148720c00890005a1003c887431559208c430022709451a0c325146830c0089c005a31d0c525146830c0088c004a51d0c5001220050807431609d14c4352346810c00888005a1002098 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_61 : walk 8 0x6309408c042021060090088 L9 13 0 0 0x1d0c965104e1099c070022520985d40f12508643c00894005a0002e906510520c95c430022610941e04f42507813c00898005a1194410012400388c651050d61c18b42507813c0088c005a10d1a1c54b32617804c008907281560432c800b84009e0004d88651040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_62 : walk 8 0x580a4042081082041028014 L9 13 0 0 0x150c938426510c0089458427310ce10994430022500169058427310d194e08070022516109cc4327358401c00894005a400328c58247310ce09194430022515d0a0c4336248510c00894005a416091cc4346538201c0089457428310e1d950c840b2002e500199000d63006d8854324e1099443002250e091944338246510c00894005a2002e9c543255d0a0c4336248510c0089c005a215d0a0c4357428310c00888005a4003c8454325194e080746538201c0089c005a51194e080746538201c00894005a3150c900121004680543256109cc430022416109cc4358427310c00890005a3150c957428310c00890004a1150c927358401c0088c543240048400720006898 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_63 : walk 8 0x460b00430480140880a0020 L9 13 0 0 0x10841631060550dc830022600128886423510cc1619c8700226019e090c740872531c00898005a200328436581720cc5619c8300226105e094c341782530c00898005a20d9605c8340872531c0089840872531d021c94c70022600168800ca1006a8063104d9605c8330576841c00888005a10d9605c8330576841c0088836581720cc15da1070022200168400ca0005890421041920dc8740572831c00898005a1209d1940740572831c0089840572831d015ca0c70022600168400ca000588c62104996050c312384650c00890005a01084120546871c00880004a300389c621058c4100122000e94 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_64 : walk 8 0x460b004c04a0310a0090008 L9 13 0 0 0x18c857540419e094c700224005d5920b01756482c00890005a0002e887540419e090c700225009d1960702746581c00894005a01d50125416738020800b80005620049847540609d0d40701756482c0088802746581da085d50c06e002e200198400d60003f9875405884100127000e8c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_65 : walk 8 0x6409808a045060090021012 L9 13 0 0 0x19481743160559c09300223015e18d0b65283741039800b8c006610031887431494e1850300227051a1c94f14687253c0089c005a31d0c574382650139800b8c005620049807431609cd504305786342c00888005a11d0c500120002a9874314004946520461cd900b00225001290 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_66 : walk 8 0x390190860c40c20300280c0 L9 13 0 0 0x1d885543045921c14b0022320551cc1b7368204513a800b8c006600031885430498e1c147002242094dd01b7468103523a800b9000660150c17821654301c800b8000562004c84543044921c0db00225001298543040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_67 : walk 8 0x6108c08a007060050030090 L9 13 0 0 0xc84128375140c49a1c14f0022700168c81736420c61cd890300227060dd890312807653c0089c005a300328882735410ca1cd4503002270a0dd450321807563c0089c005a300da0950703682541c0089c26513874020a1d94c85006e002e7001c8c00e22007084732160995d007002230c5209d8332708654139800b8c006620c9205d4331708564239800b8c72184065330a1d950c84072002e3001c8800ee10072803210609cd5043002211cc8532481750c00884004a0002a987321605cd908331482760c00880005a20020943210449a1c14f12687053c0089c005a3002090 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_68 : walk 8 0x1b0320490c40a40180c00a0 L9 13 0 0 0x10c4183516240c0089081724650c21058d4b0022400168c84253710e01499c4f00224010a0d94701824653c00890005a300328413284560c4ca115830022404209158f10824563c00890005a31d94c500a0b27486510323a800b907385601423aa1d0d94408b6002e4001c8c00fa10076804310601c915870022320905cc1712308465c0088c005a0002e9843105d948d02045667405832113800b98007201d5890c600567265843102e800b80007210048884310605c8d9430022420901cc5b02418356c00890005a110c4157316842013800b8400562004994431040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_69 : walk 8 0x1c02a0450830c00a0050030 L9 13 0 0 0xc84113852740c8e1059430022704e149d0335018274c0089c005a600328087356410e050dd4830022604e149d0313852740c00898005a000328882536410e094d90430022708e10594323841650c0089c005a021cd5904332841560c00880005a2004e8481427630c4e149d030022208e10594302863741c00888005a104e149d0313852740c0088823841650e1d950c840ba002e200198400d60006d8c321040da09d0726108374c0089c005a120509d8c302863741c00884005a3003c94321060d815c8717208365c00898005a2209459cc301873652c00888005a30c84107318256c0088c004a5005490 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_70 : walk 8 0x6509a09a064064098060080 L9 13 0 0 0x19481743160589d40f0022400589160f01624583c00890005a31d9450ca008e6547321801f800b906537421801f90d95e08407a002e4001c8c00fa10072804310601d18c57002211d0c565274318035800b8400560002d8874314004987431400494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_71 : walk 8 0x390390c60c40c20300280c0 L9 13 0 0 0x150c1762160551cc1b002222094dd01b5764302182f800b88006610031807621601c9584f002211d8857645810322d800b8400560002d907621601c558937635820412d800b800066200238c7621400494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_72 : walk 8 0x6509a09a065064098060090 L9 13 0 0 0x1d0c56520601cd9057002221d950c84208a65274801337800b8800720003484652060589d41374365810237800b840066000238c652040049c6520400490 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_73 : walk 8 0x380380c20c40c4018021002 L9 13 0 0 0x150c17621609158c070022720915cc0712487356c0089c005a6149d90c060327268543010e800b9c6278543010ea1d950c8408e002e7001c9800fa2007280762045d218c0b002221d8855432768010a800b8800560002d9476215d88100121000e9076215d88100121000e8c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_74 : walk 8 0x340320c80c8030081041006 L9 13 0 0 0x15085763060d45d0830022601d61904f07586413c00898005a3002e88763060d4990430022701961d08f06587423c0089c005a31d8c187654321030800b8c0056200498454214004807630449e14d93002200012947630449e14d9312785364c00894005a0002090 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_75 : walk 8 0x64092098061024088041012 L9 13 0 0 0x1d0c56520460dd500b002260c1d9148602e60534872104800b980072000348c6520609d18c4300225085519cc202e52617840304800b94007221948100123003e8465204992144c373405861204800b8c0066000239c6520415e18c4b41726853004800b8400662002390 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_76 : walk 8 0x390380c20c40c4018021082 L9 13 0 0 0x1d885543045921cc0b002251c98150c603675628430131800b9400720003488543051c4d582080e002e40dc51582080e74316852018800b9000723150c100122004184543060915cc077682435010f800b8800660002398543040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_77 : walk 8 0x6209108c04c030030081042 L9 13 0 0 0x1cc8187624130ca185cd430022600168c87634120ce185c943002261d8c9504209e6325847100a800b980072300388873204a059cd4361358742004800b98006630e059c94361258743004800b9874832561030a1915cc840c6002e6001c8c00ee200648463214a1c18d07002230e1c189077324856010a800b8c0066200319c632149c60d90370348652104800b9c006630dc60990370248653104800b9c65832470130a1d518c804c6002e7001c8c00ee2006480732058c8500120000e9463215cc8100121000e90 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_78 : walk 8 0x62094094068013060088008 L9 13 0 0 0x1944116285430c58a150c300227049a114c312684530c0089c005a401185d60b04617582c0089c4723865010d9e10c994045e002e7001c9000e220070807420419e148c700224019e150c707684532c00890005a20c5951c2089e47186532028800b90124657830309209c594c0c6002e4001c8800fa00072847420454a190c365137480204800b84006600023987420458a150c310846275c0089856137480204a194dd048062002e6001c8400e2000429442105944100122000e8c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_79 : walk 8 0x3c03c0c20c20c10c103000c L9 13 0 0 0x1d84154324dd88552005a002e309d8c552005a76328541032800b8c00722003784543255d900ca045a002e511d940ca045a76548320132800b9400724150c900121004180543240049c5432400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_80 : walk 8 0x1b0230580a40a40180c00c0 L9 13 0 0 0x1484120685731c81a15cc700224081a15d0774368512018800b900066300358421685730c85a15cc300224085a15d0374368502118800b90006631d5850c0a0a274865103231800b9073865104231a1d0d44188ca002e4001c8c00fa1007980521040049843104209505cf002210609501cf72586431034800b840066010c4100126003b884310481a15cc757218436010800b8800661085a15cc357208436110800b8857186043229961c410d88ce002e2001c8400ee0006494431040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_81 : walk 8 0x2c01c0830430c00c0030030 L9 13 0 0 0x150c97610409e0d90700221049e0d90335410876230800b840066000318c761040de0990717632854030800b8c0066104de0990307632854130800b8c25410876330a1d950c840d2002e3001c8400ee000648876104c84100126000e9476104c84100127000e90 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_82 : walk 8 0x560a90460890500a00a0050 L9 13 0 0 0x19085753040560dd0b002230c5609d0367482305131800b8c00660003188753040960dd07002231d4c176583214031800b8c005620c9605d0367481305231800b8c7658021433199e084c150ce002e3001c8800ee0006e8475304c84100125000e907530400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_83 : walk 8 0x6509a08a045064098060090 L9 13 0 0 0x19481743160589d413002231d950c84208663725084136800b8c007210034807431551d88e00416002e41d0c500120001f947431601cd905772634185036800b80006610023887431400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_84 : walk 8 0x7208d08c08c070070081042 L9 13 0 0 0x1950573204d9c4950205e002e3099c4d50205e32765481035800b8c00722003784732055d810c8605e002e0001594732051d814c8605e54673280135800b94007200026907320400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_85 : walk 8 0x4508a01a025064098060090 L9 13 0 0 0x19481743160589d413002231d950c8420823074126581c800b8c007210034807431414e185cb002241d0c500120001c987431418e1450b002270012947431601cd90572165037481c800b8000661002388 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_86 : walk 8 0x3200d08c08c070070081042 L9 13 0 0 0x1cc816541458e149d300225058e149d316385274c00894005a4002e80654146150d80b002261950500120001c9c654141d60d18b0022100128c654141d60d18b07583462c0088c005a1002088 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_87 : walk 8 0x1e01c01a0e00e00c10a1006 L9 13 0 0 0x1d94143215d194c84206e002e41cd95084206e7436582102f800b9000723003780432141521cc9b0022110c8500120001c98432141921cc5700222001294432140049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_88 : walk 8 0x380380c40c40c203200d002 L9 13 0 0 0x150c183725604c0d895e130022700dc95a1302537486c0089c005a609d8d504202a2736548100f800b9c2637548100f9d8a150c40d6002e7001c9800fa2007680762041d61904b002220d509d84202a32576481029800b880072000348c762040dc95a133524768100f800b8c00660002394762040dc95a1303725684c008943425768100f950e1d8840d6002e5001c8c00e2000429054305d881001251d88100124001884 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_89 : walk 8 0xf00e01c0230e00e00d0090 L9 13 0 0 0xc84102683541c0088c03682541dcc919460062002e300198803682541c09a0d5070022300da0950732178654035800b8c0066200358481653702dcd9508420ea002e31c9950c420ea7326851042f800b8c007221c5950c820c671368542036800b8c712685430368c861d0158de002e3001c8800fa1007f803210601d8d14b002211d5904c8204217532846033800b840072000349432105d9504c8205265732184011800b9400720002698321051cc9854201e002e311c8d854201e3274185601a800b8c007220c84100126004190321040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_90 : walk 8 0x3c03c0c20c20c10c103100e L9 13 0 0 0x150c980347256c0089480357246dd9504c820ca002e500199081527436dd94c410a0b6002e51d90c414a0b654376021837800b9400724003b8c81537426dd948410e0b6002e51d908414e0b654276031837800b94007241d8c815060ca32576140837800b9432476150837950ca1d840e2002e5001c9000fa3007f8854325d8c4150a06a002e31d884150e06a1763254802a800b8c0072200378454325d9404c9206a002e51d9004c9606a0765432812a800b9400724003780543240049c5432400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_91 : walk 8 0x1e01e01e0e10e00e00e0010 L9 13 0 0 0x10c8576504d1d94860092002e000158c7650491d94c6009232765418025800b8c007200026887650451d94ca009231765428025800b8c217654380258c85d961009a002e3001c8800fa00048847650400490 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_92 : walk 8 0x3a03a0c50c40c40380c1022 L9 13 0 0 0x150c576205d950c84207e002e000159076205d94d084207e43576018237800b900072000268c76204495d90c2066002e20015847620400494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_93 : walk 8 0x1e01e01e0e10e10e00e0018 L9 13 0 0 0x10c85765050dd94842096002e0001588765050dd9448209621437658038800b88007200026847650400490765040048c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_94 : walk 8 0x1c01a0160e00c10a106100e L9 13 0 0 0x10c85765054dd908420ae002e500158c7650589d50c420ae002e61d94100123001f8876505c5950c820ae002e700158476504004904321500c9d9460ae002e4001580 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_95 : walk 8 0x4e0b104c04a0b00a1091046 L9 13 0 0 0x18c85754059cc09506076002e000158c75405d9094c42076002e41d50100123001f8875405d9450c82076002e50015847540400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_96 : walk 8 0x3a03a0c50c50c40380c1032 L9 13 0 0 0x150c57620551d8c08607a002e000158c76205d95084c207a002e200158476204004947620400490 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_97 : walk 8 0x1e01e01e0e10e10e10e001c L9 13 0 0 0x10c8576505d950c84209a002e00015847650400490765040048c7650400488 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_98 : walk 8 0x1e01e01e0e10e10e10e101e L9 13 0 0 0x1d941432140049c432140049843214004944321400480 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_99 : walk 8 0x320310c80c4024018080040 L9 13 0 0 0x1504185624710c15e10c8700226215891c4304283751c00898005a32118d5c4305382741c00898005a2004e8415684320c55a10c8300227085d960c314283650c0089c005a30c5d9208315382640c0089c005a20c6191c8321765830c0088c31764820c0088800921007880431060c991c4331764820c00888005a10c5e1188331764820c0088831864720cc5d920830022200168400ca000589452104c5e1188300225208d95c4331864720c00894005a1055a10c8331784620c0089431864720cc6191c830022500168400ca01484121765830c0088421765830c85d960c30022100168000ba3009a90 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_100 : walk 8 0xe0310480440a0090081042 L9 13 0 0 0x18c8575406118dc8430022521589cc4303548712c00894005a4002e84754055085e0c3002241d50125318640c00890004a1002a8c7540514c5e083002251d50134218650c00894004a11d50100123003488632155085e0c354217830c00890005a3114c5e08345317820c0089413546802c0088c00922004a80632140049c7540514e1c48300227001298 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_101 : walk 8 0x4e0b10480440a0090081042 L9 13 0 0 0x18c8575406118dc8430022521589cc4303548712c00894005a4002e84754055085e0c3002241d50125318640c00890004a1002a8c7540514c5e083002251d50134218650c00894004a11d50100123003488632155085e0c354217830c00890005a3114c5e08345317820c0089413546802c0088c00922004a80632140049c7540400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_102 : walk 8 0x6a095094068090060081042 L9 13 0 0 0x194c5742060195c4d3002220494e18136753842013a800b880066000318c74206098dd443002240094de05302537814c00890005a21d0817642853103a800b8800563004984742060dc9900712538604c0088c005a00020947420400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_103 : walk 8 0x380340c20c0084048021002 L9 13 0 0 0x1508135184620cd461188300227094611cc341038562c0089c005a610e05498341038562c00898005a3004e8035184620e1941c8c7002230118d604b04725813c0088c005a10d461188320875164c0088c005a0004e90543061d418c8704635812c00884005a410a054dc340835162c0089c30865174c0089000920004a8887416320cd20558830022421905c8c304825713c00890005a30d205588334815620c0089043815260c821d45930022400168c00ca021d058c8304835612c0089042815370cc21945d30022400168000ca200a294 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_104 : walk 8 0x340260c808a0310c0050008 L9 13 0 0 0x1484182734610c008945210409e158c70022500129085314720c05a150cb00225015e1184b01875632c00894005a400328824385160c90e14583002252059d4c0b10875362c00894005a40421d4d8b10875362c0089410875362c421d4d8b0022500169000ca2006a805420609cd184300225015a09d0701875632c00894005a2211d94c0b5147863202c800b94251476830399608519cc0ea002e5001c8800ee0006f845420490e1458376134580215800b840066000239c5210615c50c0b20315874c0089c005a01484110375862c00880004a40038985420415a09d0705682741c00884005a200208c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_105 : walk 8 0x340320c80c8031082044008 L9 13 0 0 0x1504124385610c0089425384610ca141904f002250016905410600d91c8700225200d95c8701875634c00894005a4002e8825384610c90e1584300225094e1184310875364c00894005a421d45900f10875364c0089410875364c421d4d930022500169000ca2006a805420411a15c8700225015a11c8701875634c00894005a421949d00f20865374c0089420865374c82194dd30022500169000ca00066845420494e1184320365874c00884005a000209c5410454e11c8376835421000800b9c006601504110375864c00880004a2003b9854105508100121000e8c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_106 : walk 8 0x540a104c08a0300a0011042 L9 13 0 0 0x18c8582714530c0089887615230e09c514c30022600168c84365120e0d01d4870022604e1d940b13876502c00898005a300328887635210ce189c5030022608e0191c723806471c00898005a30e099c50332806741c0089858743261039a195d08c40ea002e6001c8c00e2200708463216041591cb0022320d4191cb20138674c0088c005a1002e9c632161491d80775308641215800b9c0066304d5da00b13576802c0088c005a2003f80632160d89d04320138674c0089c005a118c8500120002a94632161481cd070022604e1d940b13876502c00898005a218c8513576802c00888004a018c8500125005090 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_107 : walk 8 0x62098094061044028081012 L9 13 0 0 0x219095c4383245710c0089882346710e004dd14b0022600169486425710e0c915c4300226208d19c4365418732000800b980066500358486425710d58dd0420822002e5219095c4353617840215800b940066100388c86725401e0c9d500700226208dd900765708432100800b9800665219c9500753604871215800b940066300548085436710d949d0420c22002e62150d9c4362517840315800b9800661215cd900762504871315800b980066000578886415320e150588c3002231d0194ca042270436852115800b8c00720219054c8370425863115800b800066200579c87132540e08c5950300227215c188c774538610200800b9c00663219c14c8774628510300800b9c0066211c594ca002241736852015800b8c41725863015800b8800b61008790 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_108 : walk 8 0x701a0190640640980c00a0 L9 13 0 0 0x10c4181653720c0089081654720c05a1094f0022400168c04683271c0da109c700224011a0c9c701824653c00890005a300328414583270c4d6109c30022405160c9c310824563c00890005a31d950c8420c24710386521c800b903710486521ca10d94841cbe002e4001c8c00fa10076804310405a1094f00224005a1094f01684253c00890005a3002e9c431045160c9c3002200012984310411a0c9c7002210012944310601591c8f25618437014800b9400661205951c8f26508437114800b9821065874334800b8400aa0005388 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_109 : walk 8 0x4908601a0250a4058060090 L9 13 0 0 0x2145d908382415370c0089883716240e1cc5410b0022600169085176420e01055ccb0022620581d4cb64357821001800b980066400358c85367402e01c9944f002240c59095c205634162857014800b900072300388481637402e05491c0f002260c1189d4605636042875114800b9800723214d9d00b3016487522e800b8c0066100578082415370dd158c86004a002e42010d584b74823651013800b900066100389c83716240d59d0c82044a002e62058dd00b65832740113800b980066021881054f0022700469485176420e0541188f00227201c5908f57264831001800b9c006650855cd90205627153864014800b9c00721081d4d18605625073846114800b942107586432e800b8400b60008a88 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_110 : walk 8 0x7008c08a085060050021012 L9 13 0 0 0x1cc8183642510c0089c87412630e090558c30022700168c83647510e0d4118870022705da0d00b7325486100e800b9c00663003588732060d90944300227050d9d60802e7134685200d800b9c0072320d91d44303687542c0089c758236140209e148d850086002e7001c8c00e2200728473214c921c5430022720995d00712687453c0089c005a301499d20c42e7025684310d800b9c748326051209e10c9814486002e7001c8c00fa200728073205cc8500120000e98732145da0d00b56024783102800b8000662002394732041da0d44b46135782002800b8400663002390 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_111 : walk 8 0xe00d0160290d00e00a0050 L9 13 0 0 0xc84182643710c09e0d5070022611849cd4200a46382571006800b980072400388413682450c4da091430022715c0d890600a57283460106800b9c007251d950c8420e6002e100498081762540e019c9147002250c09591c601235026847110800b9400720009e0d5073512078641c800b800066100578c83415620c05e0d50b00223084d1d5820123251876400f800b8c0072104da091432340867510f800b8c2403168751ca0c9d95040da002e3001c8400ee0205d8d50324137856010800b8400664009888 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r8_112 : walk 8 0x1c02a0540a20c10a105100e L9 13 0 0 0x2148dd04384136520c0089c86327140dd5098c4201a002e700199485237410c5d0c189604e002e70551881ce01a57184623011800b9c00725003b8487465201d4d9c900604e002e50c5811d4a01a13586407211800b9400721003b8c84136520cc9c1590601a002e3084115d8e04e32180675411800b8c00721003b8885237410dd8d5084204e002e70994c1c5204e002e2002a9886327140d9145cc8201a002e60915c418e01a46285713011800b980072210dd8540a04e23487506111800b8800723005d9087465201dc0c8519601a002e7180c495d201a06783215411800b9c007261408590de04e75082346111800b9c0072510049d4da04e64081357211800b9800724007f80 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem t8 : Table 8 L8 L9 :=
  consRow r8_0 (consRow r8_1 (consRow r8_2 (consRow r8_3 (consRow r8_4 (consRow r8_5 (consRow r8_6 (consRow r8_7 (consRow r8_8 (consRow r8_9 (consRow r8_10 (consRow r8_11 (consRow r8_12 (consRow r8_13 (consRow r8_14 (consRow r8_15 (consRow r8_16 (consRow r8_17 (consRow r8_18 (consRow r8_19 (consRow r8_20 (consRow r8_21 (consRow r8_22 (consRow r8_23 (consRow r8_24 (consRow r8_25 (consRow r8_26 (consRow r8_27 (consRow r8_28 (consRow r8_29 (consRow r8_30 (consRow r8_31 (consRow r8_32 (consRow r8_33 (consRow r8_34 (consRow r8_35 (consRow r8_36 (consRow r8_37 (consRow r8_38 (consRow r8_39 (consRow r8_40 (consRow r8_41 (consRow r8_42 (consRow r8_43 (consRow r8_44 (consRow r8_45 (consRow r8_46 (consRow r8_47 (consRow r8_48 (consRow r8_49 (consRow r8_50 (consRow r8_51 (consRow r8_52 (consRow r8_53 (consRow r8_54 (consRow r8_55 (consRow r8_56 (consRow r8_57 (consRow r8_58 (consRow r8_59 (consRow r8_60 (consRow r8_61 (consRow r8_62 (consRow r8_63 (consRow r8_64 (consRow r8_65 (consRow r8_66 (consRow r8_67 (consRow r8_68 (consRow r8_69 (consRow r8_70 (consRow r8_71 (consRow r8_72 (consRow r8_73 (consRow r8_74 (consRow r8_75 (consRow r8_76 (consRow r8_77 (consRow r8_78 (consRow r8_79 (consRow r8_80 (consRow r8_81 (consRow r8_82 (consRow r8_83 (consRow r8_84 (consRow r8_85 (consRow r8_86 (consRow r8_87 (consRow r8_88 (consRow r8_89 (consRow r8_90 (consRow r8_91 (consRow r8_92 (consRow r8_93 (consRow r8_94 (consRow r8_95 (consRow r8_96 (consRow r8_97 (consRow r8_98 (consRow r8_99 (consRow r8_100 (consRow r8_101 (consRow r8_102 (consRow r8_103 (consRow r8_104 (consRow r8_105 (consRow r8_106 (consRow r8_107 (consRow r8_108 (consRow r8_109 (consRow r8_110 (consRow r8_111 (consRow r8_112 (emptyRows)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_0 : walk 9 0x5c05a1810191a01a0102084060 L10 13 0 0 0x10c4198657210ca58dd0430022600169098657210ca591cc430022626195c84391258760c00898005a400328c431065d96048331269450c00898005a425d96048341269350c0089897658120c06611d4f0022600169000ca3005888432066195c84332169450c00898005a426195c84342169350c0089898657210c06611d4f0022600169000ca3005884643149258d4430022409258d44324963510c00890005a3190c514563920c0089014563920c5158e4830022400168c00ba2190c924563910c0089024563910c9158e4430022400168c00ba1009680431050c8100121000e9464324004a0643140049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_1 : walk 9 0x1e02d03c0c21411c01c0120090 L10 13 0 0 0xc84159348210c49e4d903002251650a0c4301893672c00894005a400328c59438210c4de49903002251650e084313694702c00894005a4164d2084343915702c0089453904812c0624d9cb0022500169000ca3006a8853204a4514dc302893651c00890005a30e45149c303892651c0089003952841c0658e1cb0022400168c00ca20058844321449e4d90312793640c00894005a304de4990313792640c0089413942750c4258de0b0022500168c00ca2150c921943570c0088c31942570da1e4c945003200323001a8800ca100908043214004a0532040049c5432400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_2 : walk 9 0xf02a015094068190160180140 L10 13 0 0 0x1d08165315d1a4a043002251d1a4a04374692810c00894005a31c9a520c372694830c008943824701956018e6145c10980a00325001e8c00ea1006e8053105d1a4a04300223255e0d18365793801c0088c005a1194c574692810c0088c283561094701a60c841d9501a00323001e8400da0006a8865314c84100126000e9c65316498dd44365793801c0088872694830ca6101854dc0a00322001a8000da100409032104004a0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_3 : walk 9 0x8b1340160890c81300c0140120 L10 13 0 0 0x1d8c1542159d64e0430022419d64e04367593810c00890005a22150963897520c0089078124035690191e248c41941200324001e8800da1006a8032105508500120000e98421059d64e043002222150954692801c00888004a11508567593810c0088885424e25c1450980a0032200168400ba0150850012600688c854240049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_4 : walk 9 0x1d01903404a1c01a0142024180 L10 13 0 0 0x150818761491e4d4430022621d8524793510c00898004a318de4608330946251c008983825940716018e5a01509c41200326001e8c00ea1006a80876165a1cd44376598201c0088c005a121d8563791820d224c1c49940e00323001a8400920004a908761400488432050c4100122000e9c876150c4100127000e9443204004a0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_5 : walk 9 0x4d0361320c90c81301800c0120 L10 13 0 0 0x21505632064a159043002231d8c102764931c0088c004a208654d20321953480c0088c6587340129029e5a0d485001600323001e8800ea0006a84763044a14e50312853940c0088812853490e255d1880c41600322001a8400da000409063204004a07630400494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_6 : walk 9 0x6907118418208c11205202c180 L10 13 0 0 0x14c81641064860d1c30022600129453204d9e5484306234951c00898005a500209036795210d16258483002260d9e54843678509342103800c98006a50d9e54843678409523102800c9836795210d21a5d44c801e00326001a9400ea40076806410651e14843002261904149508621c00898004a511625848345896120c008985873096142028dd661890401e00326001e9400ea0006a8c6410459e520c316794830c0089450963412c9ce16590401600325001a8c00da0004088532049624dd0325893740c0089860954321c611da54c801600326001a9000da000408465304004a0654040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_7 : walk 9 0xf06a095094068190160180140 L10 13 0 0 0x194c574206498dd4430022414224d90750893671c00890005a20498d164312634590c008902678051394049e124984d401600324001e8800ea0006e844210645d16083002221d08150893641c00888004a114624d90351893640c008883768140295049da60c950403600322001e8400ea0006a8c7420506249d8341892760c0088c12634590da164dc09041600323001a8400da000409432104004a07420400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_8 : walk 9 0x33070083188184024018140140 L10 13 0 0 0x1484197432610e54d098430022724915d84341953620c0089c005a300328445961320d16584c830022705d64d08341693520c0089c005a3116584c8345961320c0089c41953620d0654d8830022700168c00ca1006a80521065d48d84327681930c0088c005a1055e50c8327681930c0088c37981620c9da064c30022300168400ca0005890721065d0c984337981620c00890005a1116584c8337981620c0089045961320cde6058830022400168400ca0005894431064d51d84395864320c0089c005a10dda0648337681920c0089c37681920cdda064830022700168400ca010c4137681920c0088437681920cdda064830022100168000ba5008c88721050c4100122000e9854104004a0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_9 : walk 9 0xe21191181180e00e0003104084 L10 13 0 0 0x1d9457652400484843250c4100122000e98843250c4100122000e94843040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_10 : walk 9 0x1d0380380c41c01c0122005102 L10 13 0 0 0x150c58761400490876140048c43205d881001241d88100123001884762061d8500120000e9443204004a0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_11 : walk 9 0xd01302c0520a81501400a0180 L10 13 0 0 0x1d4c9641054e249c4300224255a0d1c386594701c00890005a12190553892710c008902134568790009248d405da00600324001e8400da0006a8832105904100122000e9c64106190500120000e94864164a11584386594701c0088864791820ce45180a15c0600322001a8000da100408c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_12 : walk 9 0x620191181180e00e0003104084 L10 13 0 0 0x210c1843240048043105d94500120000ea076515d94900121000e9076515d94900121000e8c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_13 : walk 9 0x3c00d01c1031421c01c00300a0 L10 13 0 0 0x21d8543206519ca143002232519ce14378496501c0088c005a2150c9385974260101800c8c2859743601018ca259d00541a00323001e8800ea0006e84321050c8100121000e9c4320550c900120000e9854324004a0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_14 : walk 9 0x3c02c01c1821411c01c0021012 L10 13 0 0 0x21d818761400480532050c8500120000e9c432154c8100121000e9854324004a0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_15 : walk 9 0x1e05c0a20581a01a0181141006 L10 13 0 0 0x21d414321560a5c583478635291002800c98006a4160a5c583378645291002800c9858297160e19d0e404941e00326001a9000ea3006480643050c8500120000e9443214004a0643240049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_16 : walk 9 0x1e02d01c0921601c01c0121082 L10 13 0 0 0x10c8186506519ca0430022500128c86506519ce043002252194114693702c00894004a3002a884321549a4e043375829416004800c94006a314da4a043275839416004800c94328769405106a14ca5d05802200325001e8c00fa20068808650558e6084352693810c0088c53692810dd24ca054181e00323001a8800da00040908650400484432150c8100121000e9843214004a0532040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_17 : walk 9 0x3c0360391c01c0142181089046 L10 13 0 0 0x150c139547210c0089439457210ce549d04300225001690542166085d1830022526085d583738546012907800c94006a400328c54304e551c843002250e515c843628547103907800c94006a425585208314895602c0089415894602d8dc95260402a00325001a9000da3006e88543052448d5830022516448d18332795064c00894005a4150c1162857309405800c94162847309505858a165d0c02600325001e9000ea2006e8454215240c95c7002251640c91c723695174c00894005a415085073856219405800c9407384621950581ce16590842600325001e9000ea3006e8054324004a0542140049c5430400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_18 : walk 9 0x3304b09410c1480b0060180180 L10 13 0 0 0xc84192543710e4950dc430022624d099c4341925730c00898005a500328461895320d45e5908300226186254c8321894730c00898005a5146519c8351946720c0089861935820d06495cc30022600169400ca1006a8032106588d604361935820c00894005a1186254c8361895320c0089461935820d864d60830022500168400ca00058904210654919c4351946720c00898005a1145e5908351796420c0089851946720d46519c830022600168400ca000588c631065914dc4361835920c00890005a11860d648361835920c0089061835920d860d64830022400168400ca01504151746920c0088451746920d45d1a4830022100168000ba3008c8854104004a0631040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_19 : walk 9 0x5906518209812412209204c180 L10 13 0 0 0x18c8193172840c00898632064c5ca10300226001294643065204d5c300226190c104269531c00898004a5002a8864593210c8e2595c3002260c9e5920332796480c00898005a5195248c4330946712c0089860945312cc2519c4b0022600169400ca2006a806520655c492030022625a15048305369421c00898005a219164c84395418702c0089856192840d4245a10b0022600168800ca000668c632064c5ca103002261948105369421c00898004a308e2595c323896570c0089865409312c8255a04f0022600168c00ca0006290632048e2595c332796480c00894005a018c8123896570c00880004a400388464304004a0652040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_20 : walk 9 0x1e01d02c0521a01c01c0121082 L10 13 0 0 0x14c8194762810d49e4e0430022400168c53792810d4de4a043002242605951c314963702c00890005a30032885320651d8a04324903561c00890005a3251d8e04334902561c0089043902651d4260dd8b0022400168c00ca2005884432154de4a04300224149e4e04352793810c00890005a314de4a04353792810c0089096584701d4260dd8b0022400168c00ca2006680532050c8553792810c00890004a0001c984320651d8a04300223251d8e04314963702c0088c005a210c8594862701c0088c94863701d0258c60b0022300168800ba000629443214004a0432040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_21 : walk 9 0x1d04909401a1601a0142024180 L10 13 0 0 0x18c4194872510c925cd4430022400168c63106551d848316983750c00890005a300208824973510c925cd443002240925cd44324973510c00890005a304dd1a48316983750c0089013746920c5a60dd430022400168c00ca2006a80432064e189443002242521c944361983570c00890005a318d64608363591820c0089061983570d8660d5c30022400168c00ca0006684631050c8193862510c00890004a1001c9c43106521c94430022310c8194872510c0088c004a10925cd44324973510c0088c31946270d065cca030022300168400ca0006298431044de5908313746920c00888005a010c4113796420c00880004a600389443204004a0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_22 : walk 9 0xc312c12c0c100e0d00d0110120 L10 13 0 0 0x1d901532151d65a0430022311d65a04347596810c0088c005a2214c9763825401906800c8c762835401906a25d8c805502200323001e8800ea1006e80321054c8500120000e90853240049c8532400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_23 : walk 9 0x8d1520ac04308c1501500a0120 L10 13 0 0 0x21905732050165a0870022310165a0c740596871c0088c005a21d4c9768324051903800c8c768234051903a5e0c9944101e00323001e8800ea0006e8475324c84100125000e9073204004a07532400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_24 : walk 9 0xc511a11a00d0c40e01300c0120 L10 13 0 0 0x1d881843144d60a503002242150513582940c00890004a30c660914313582490c00890763814920506a251d8d40841e00324001e8c00ea1006a8085414c660914354798601c0088c005a12150531982450e49d8e014503600323001a8400920004a88843140049c8431400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_25 : walk 9 0x3304d0b214c14c0b00b0140180 L10 13 0 0 0x1d5056320641d5904b0022300654d1cb01953472c0088c005a2218c9876543901207800c8c876542901307a259cd508042600323001e8800ea0006e84632040049c86324004948632400490 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_26 : walk 9 0x4e04e19101d0621a01a0190060 L10 13 0 0 0x18c8587406421c95070022424a119c0754873609210d800c90006a000328c87406421cd5070022421d0101893752c00890004a324e119c0754872609310d800c90563287049108a1e5518c8403a00324001e8c00fa0006e88874040e109e4702843791c0088c03842791d9464e1c8102600323001a8800da000408487404004984320400494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_27 : walk 9 0x9c16109809416014212200d082 L10 13 0 0 0x1d0c986504a5d18c43002252194542193760c00894004a0002a8c86504e5d14843002262194543192750c00898004a02194500123003488865140049043206194100124000e84865040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_28 : walk 9 0xf06108c08a007160150130190 L10 13 0 0 0x219513210649cd5043002211cc8532491750c00884004a0002a987321645cd908331492760c00880005a200209432105a52055c312697053c0089c005a300209032104004a0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_29 : walk 9 0xac15208d1130a81501420a4060 L10 13 0 0 0x1d4c98410518a60147002212190504728391c00884004a0002a8c84106415e0c87002242190503817492c00890004a02190500123003488864140049c73204004988410400494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_30 : walk 9 0x6c06c192192065183190068018 L10 13 0 0 0x194c987106421d90570022121d0524318765090a800c84005a0002e88874140049887414004946520400490871040048c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_31 : walk 9 0x7407418a189188070182045022 L10 13 0 0 0x19509873061cc500120000e908731412259c4b236875091407800c80006a300248887314004988730400494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_32 : walk 9 0x8a11403404a0c81300c1121006 L10 13 0 0 0x1d8c1854064d09d4430022800129876316150937296150c008a0004a6001c80854240049c763162509944348195260c00880005a70020947631400490854240048c76306150100123000e8885405d8c100124000e84 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_33 : walk 9 0xca13411408a0c81300c1121006 L10 13 0 0 0x1d8c5854064d09e0430022521509876543219002800c94005a0002e9885426150100122000e8c85405d8c100124000e84854240049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_34 : walk 9 0xca1341340ca0c81300c1121006 L10 13 0 0 0x2150976305d8c500120000e9076306150100123000e8876314004a07631400494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_35 : walk 9 0xc51381380c20c40c4118021102 L10 13 0 0 0x1d88176214004808431550c100121000e88854340049c8543400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_36 : walk 9 0x7207118c18c18c070070101082 L10 13 0 0 0x195016541400480873240049887324004948732400490 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_37 : walk 9 0x7207218c18c18c07107018100a L10 13 0 0 0x21cc965405950500120000e8865414004a0654140049c654040048c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_38 : walk 9 0x3c03c03c1c21c21c21c1039006 L10 13 0 0 0x150c987614004948761400490876140048c87604004885430400484 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_39 : walk 9 0x9410a0190191600e0102084060 L10 13 0 0 0x10c41432040048486515d949001281d9490012100188086515d94900121000e9076526194500122000e8c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_40 : walk 9 0x3c0580a4141182182141018024 L10 13 0 0 0x2184164304004847521550c900127150c9001210018807521550c900121000e9854324004a0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_41 : walk 9 0x3604e0b01481480b0181181006 L10 13 0 0 0x218c17540400498754040048c63215508500126150850012300188054214004a0632140049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_42 : walk 9 0xf03c03c0c30c31c01c0130130 L10 13 0 0 0x150c97610649c1585300221249c5581310763854920e800c84006a000328c761064dc1585332541876900e800c8c006a124dc5581332540876910e800c8c10762854930e84c9da615002e00323001e8400fa000688832104004a076104004947610400490 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_43 : walk 9 0x1d06309809416014212208c180 L10 13 0 0 0x1d0c965106590a1c07002252194596428701c00894004a0002a8c65106550e1c07002262194595438701c00898004a0219450012300348886514004907432558e6008706325491c00880005a400208443204004a0651040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_44 : walk 9 0x3c0580a4142181182141028014 L10 13 0 0 0x21841543266119cc4336249510c0089c005a215d0a4c4357429310c00888005a4003c845432586520c8361948320c0089c005a505d26188317498620c00894005a3150c9001210046808710550c957429310c00890004a1150c916248930c0088c543240048400720003e9854324004a0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_45 : walk 9 0x6606619118904c032190188060 L10 13 0 0 0x1948587406521d4c0791846705c0088c005a0002088873064e1d900b92836705c00890005a021cc121658743900c800c80005a2003c8487404004988730400494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_46 : walk 9 0xf01c02a0450831c01a0150130 L10 13 0 0 0xc84113952740c8e5059430022704e549d0392843561c0089c005a600328097356410e450dd4830022604e549d0313952740c00898005a000328892536410e494d90430022708e50594323941650c0089c005a025cd5904332941560c00880005a2004e8491427630e4515e0c30022224951a0c302963741c00888005a104e549d0313952740c0088823941650cc8426195d03200322001a8400da0006e8c321064a18dd0393842650c0089c005a124509d8c302963741c00884005a3003c94321064e145d0393851740c00898005a2249459cc301973652c00888005a30c84192861740c0088c004a500549032104004a0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_47 : walk 9 0xc61381380c40c20c112111100e L10 13 0 0 0x1d885854065cc59483002242150105798614c00890004a3002a88854065cc99043002252150104798625c00894004a321501001220034847621400480854340049c8543400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_48 : walk 9 0xe0340320c80c8130181141006 L10 13 0 0 0x15085763059e4e084367938210c008a0005a0002094763059e4e084367938210c008a067938210d9e4e08430022800169400ca0003c90542140048c76306150100126215010012300188887606150100127000e84 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_49 : walk 9 0x8e15108c01c0a2160160111082 L10 13 0 0 0x1cc858650509a4e043874361592004800c90006a000248c865050da4a043874261593004800c9095867401dd0ca2405943600324001a8c00ea0004488432061901001232190100122001884864040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_50 : walk 9 0x6c06c19119106218218201c060 L10 13 0 0 0x194c9871042091ce47348765192008800c90006a000248c8710420d1ca47248765193008800c9040983712cc995261c403a00324001a8c00ea0004488653240048487404004988740400494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_51 : walk 9 0x8e13103c0c20c214114113008c L10 13 0 0 0x1cc858540524ca144300225164ca104383547620190d800c94006a400328c85405248e1443002251648e104382547630190d800c94006a42150175328641090d800c9474328651090d950ca1e58403a00325001e9000ea300728873214004a073214004808540550c900120000e84854040049c5432400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_52 : walk 9 0xf02c01c0830431c01c0130130 L10 13 0 0 0x150c9761059e605503002211c525a08367981540c00884005a0002e8c761059e60550367981540c0088c005a11c525a0c367981540c0088c67981540d9e6055030022300168400ca000588876104c84100126000e9476104c84100127000e9032104004a0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_53 : walk 9 0x3c03c03a1c11c01c0182045022 L10 13 0 0 0x150c587604e4095187264875019307800c88006a00024908760524094d8702864793c00890263875019407996490e1c042a00324001e8800ea000448c432061d810012421d81001230018848760400494 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_54 : walk 9 0xc31341380c20c1046089128114 L10 13 0 0 0x1d84185424e615d083002242150d126478935005800c90005a2002e84854245d2588c30022521509037568924105800c94005a32150900121003880854240049c8543400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_55 : walk 9 0x330330391c41c40460381881c0 L10 13 0 0 0x1504154304004848762646195c930022221d89120658743909800c88005a121d890012300388087624004948762400490 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_56 : walk 9 0x1e01e01d01d1e01e01e0181062 L10 13 0 0 0x10c8143214004808765400490876540048c8765400488 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_57 : walk 9 0x1c01a02c0521a01c01410a1006 L10 13 0 0 0x10c858750560e5c84358397210c00898005a000209087605e0a5944367498120c00894005a021d4178296510c00880004a400388c87506550e04830022721d8189506731c0089c004a521d810012321d4100124003e888750658d1c84324793501c00898005a8002084 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r9_58 : walk 9 0x8e16108c098026160150111082 L10 13 0 0 0x1cc8586505906615c392857601c00890005a000208c8640519e60c4346798310c00894005a02190164198570c00880004a30038888640655ca0c43002262190109683542c00898004a521901001222190100123003e84865040049c = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem t9 : Table 9 L9 L10 :=
  consRow r9_0 (consRow r9_1 (consRow r9_2 (consRow r9_3 (consRow r9_4 (consRow r9_5 (consRow r9_6 (consRow r9_7 (consRow r9_8 (consRow r9_9 (consRow r9_10 (consRow r9_11 (consRow r9_12 (consRow r9_13 (consRow r9_14 (consRow r9_15 (consRow r9_16 (consRow r9_17 (consRow r9_18 (consRow r9_19 (consRow r9_20 (consRow r9_21 (consRow r9_22 (consRow r9_23 (consRow r9_24 (consRow r9_25 (consRow r9_26 (consRow r9_27 (consRow r9_28 (consRow r9_29 (consRow r9_30 (consRow r9_31 (consRow r9_32 (consRow r9_33 (consRow r9_34 (consRow r9_35 (consRow r9_36 (consRow r9_37 (consRow r9_38 (consRow r9_39 (consRow r9_40 (consRow r9_41 (consRow r9_42 (consRow r9_43 (consRow r9_44 (consRow r9_45 (consRow r9_46 (consRow r9_47 (consRow r9_48 (consRow r9_49 (consRow r9_50 (consRow r9_51 (consRow r9_52 (consRow r9_53 (consRow r9_54 (consRow r9_55 (consRow r9_56 (consRow r9_57 (consRow r9_58 (emptyRows)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r10_0 : walk 10 0x1a0260580a41502a028114130100e L11 13 0 0 0x21901432165d4100123000ea0752165d4100121000e989750400490432154c8500124000e80 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r10_1 : walk 10 0x16429810320320a1051242180e00d0 L11 13 0 0 0x20841931040048885205d90d00122000e847654650c500125000e8097434004a0 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r10_2 : walk 10 0x19426822a1161902601812410c100e L11 13 0 0 0x21d01965040049096504004a0432154c8500124000e80953140049c8421400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r10_3 : walk 10 0x19226426819119026008510a20504a L11 13 0 0 0x259497420610c500120000e946531610c500125000e8887414004a48740400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r10_4 : walk 10 0x1522a111c22c1422810c20c1228114 L11 13 0 0 0x1d84195304004848421550c900121000e80843240049c9532400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r10_5 : walk 10 0x1e02d0560a91522a13403802a0150 L11 13 0 0 0x21905975048d91684323645a10c0088c738a5940cd49c65a29000200363001b8800de000418453204004a075304004989750400490 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r10_6 : walk 10 0xf00f03093063083040a2051049086 L11 13 0 0 0x1d95164306608500120000e949821660c100121000e90983040049c9821400498 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r10_7 : walk 10 0x66095162291291168016308288160 L11 13 0 0 0x25d0186535948500123000e8065214004a4865140049c8653400490 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r10_8 : walk 10 0xcc03c2322321c11c13023010c8034 L11 13 0 0 0x2550554325d8c100122000e8454324004a487604004948760400490 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r10_9 : walk 10 0x1b0270590a61582a42a4158340380 L11 13 0 0 0x25d4952104004a4643040049c86434004948643400488 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r10_10 : walk 10 0x13120e07208d28c28c170170181242 L11 13 0 0 0x25cc973204004a4654140049c865440048c8654400488 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r10_11 : walk 10 0x1e07807818618638138126126101e L11 13 0 0 0x2594143214004a4872140049887214004944321400480 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r10_12 : walk 10 0x3a0360390353c03c02841483010c2 L11 13 0 0 0x1508154304004885421550c500122000e8098764004949876400490 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r10_13 : walk 10 0x12a2150330332c41c82141282c01c0 L11 13 0 0 0x15041942061d8d00122000e84876365d8900123000e8097624004948763400490 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r10_14 : walk 10 0x1e01e02d02d0d23213c03c03200d0 L11 13 0 0 0x10c855320661d900120000e845320400490987640048c9876400488 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem t10 : Table 10 L10 L11 :=
  consRow r10_0 (consRow r10_1 (consRow r10_2 (consRow r10_3 (consRow r10_4 (consRow r10_5 (consRow r10_6 (consRow r10_7 (consRow r10_8 (consRow r10_9 (consRow r10_10 (consRow r10_11 (consRow r10_12 (consRow r10_13 (consRow r10_14 (emptyRows)))))))))))))))
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem r11_0 : walk 11 0x3c05a0ac1522a45426817015412a101e L12 13 0 0 0x25d4164314004a4864140049ca8604004944321400480 = true := by decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 10000 in
theorem t11 : Table 11 L11 L12 :=
  consRow r11_0 (emptyRows)
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma finish10_0 : Finish 10 0x1a0260580a41502a028114130100e := by
  refine ⟨[30, 46, 90, 166, 337, 344, 673, 676, 833, 897], b [b [l 1590911453470,l 1590911453470,l 1789884748121,l 1590913342714,b [l 409938591838,l 1790015133821,b [l 410070872622,l 608638842118,l 409938592162,l 409942370650],b [l 1591077746478,l 409938592162,l 409942370650],l 409938591838,l 409940481082],l 1789981121597,b [l 607685557181,l 827472758654,l 410002848166,l 607685557181],b [l 1591043734254,b [l 409938591838,l 409940481082],l 608974043604],b [l 409938591838,l 409940481082],b [l 409767174786]],b [l 1590911453470,l 1592846061307,l 1590913342714,b [l 409938591838,l 1014812193441,b [l 410070872622,l 1591077740638,l 409938592162,l 409942370650],l 1591043728414,l 409938591838,l 409940481082],b [l 1790015139660,b [l 607685557181,l 1591077740638,l 410002848166,l 409771152334],l 1591043728414,l 411227078227,b [l 409767174786]],b [l 607685557181,l 1591043728414,l 410002848166,l 607685557181],l 1591009716190,b [l 409938591838,l 409940481082],b [l 409767174786]],b [l 1789813163892,b [l 1590875665410,l 1018549145835,l 1789815461824,l 830597590160,l 1590877858366,b [l 409938591838,l 409940481082],b [l 409767174786]],l 1018549140003,l 1445203085725,b [l 607685557181,l 827472758654,l 410002848166,l 607685557181],b [l 827472758654,b [l 409938591838,l 409940481082],l 608974043604],b [l 409938591838,l 409940481082],b [l 409767174786]],b [l 1590875665410,b [l 409938591838,l 1014812193441,l 830597595992,l 1236435950161,l 409938591838,l 409940481082],b [l 1014812193441,l 830597595992,l 1236435950161,l 411227078227,b [l 409767174786]],l 830597590160,l 1236435949837,b [l 409938591838,l 409940481082],b [l 409767174786]],b [l 409938591838,l 1014812193441,b [l 410070872622,l 608638842118,l 409938592162,l 409942370650],b [l 827472758654,l 409938592162,l 409942370650],l 409938591838,l 409940481082],b [l 1014812193441,b [l 607685557181,l 827472758654,l 410002848166,l 409771152334],b [l 827472758654,l 411227084059,l 608974043604],l 411227078227,b [l 409767174786]],b [l 607685557181,l 827472758654,l 410002848166,l 607685557181],b [l 827472758654,b [l 409938591838,l 409940481082],l 608974043604],b [l 409938591838,l 409940481082],b [l 409767174786]], ?_, ?_⟩ <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma finish10_1 : Finish 10 0x16429810320320a1051242180e00d0 := by
  refine ⟨[216, 228, 240, 263, 293, 356, 523, 538, 664], b [b [l 1609106216484,b [l 1587981899226,l 1587981899226,b [l 831110606238,l 1798114444192,l 1796681022314,l 1436729638307,l 1588157090722,l 1587913886444],l 1798114339198,l 1796681016481,b [l 1017803704080,l 1588157090722,l 1587913886444],l 1588156985728,l 1587913880611],b [l 397826786874,b [l 831110606238,l 831146393652,l 1796681022314,l 1609112398510,l 401674668706,l 397758774092],b [l 1798114447108,l 611633701774,l 1609112398510,l 401674668706,l 397758774092],l 1796681016481,l 1609110403966,l 401674563712,l 397758768259],b [l 831110606238,l 831146393652,l 831146393652,l 1436729638307,l 1019161890810,l 1609277634829],b [l 831146393652,l 1798116123790,b [l 1017803704080,l 1017873398419,l 1017873398419],l 1019161890810,l 1609277634829],b [l 1796681016481,b [l 1017803704080,l 1017873398419,l 1017873398419],l 1019161890810,l 1609277634829],b [l 1017803704080,l 1017873398419,l 1017873398419],l 1019161884978,l 1609277634505],b [l 1819063674930,b [l 606593922744,l 1819067862394,l 611632022140,l 606525904129,b [l 1017803704080,l 1017873398419,l 1587913886444],b [l 1588156988356,l 401676243346],l 1587913880611],b [l 831110606238,l 831146393652,l 831146393652,l 1436729638307,b [l 1017873398419,l 1588158665380],b [l 1587913886443]],l 832434880177,l 1819269000522,b [l 1017803704080,l 1017873398419,l 1017873398419],b [l 1017873398419,l 1588158665362],b [l 1587913880611]],b [b [b [l 199881721594,l 2920817104238,l 606431829574,l 200527953850,l 2920815115527,l 397630786438,l 199881721594],b [l 831110606238,l 831146393652,l 606525909962,l 1436729638307,l 1609341902510,l 397758774092],l 1819333262695,l 606525904129,b [l 1017803704080,l 1017873398419,l 397758774092],l 1609341896677,l 397758768259],b [l 831110606238,l 831146393652,l 831146393652,l 1436729638307,b [l 1017873398419,l 401676243364],l 1609341896665],b [l 831146393652,l 611633701774,b [l 1017803704080,l 1017873398419,l 1017873398419],b [l 1017873398419,l 401676243364],l 1609341896665],l 1819333256850,b [l 1017803704080,l 1017873398419,l 1017873398419],b [l 1017873398419,l 401676243346],l 1609341890833],b [l 831110606238,l 831146393652,l 831146393652,l 1436729638307,b [l 1017873398419,l 1017873398419],b [l 1017873398419]],b [l 831146393652,l 831146393652,b [l 1017803704080,l 1017873398419,l 1017873398419],b [l 1017873398419,l 1017873398419],b [l 1017873398419]],b [l 831146393652,b [l 1017803704080,l 1017873398419,l 1017873398419],b [l 1017873398419,l 1017873398419],b [l 1017873398419]],b [l 1017803704080,l 1017873398419,l 1017873398419],b [l 1017873398419,l 1017873398419],b [l 1017873398419]], ?_, ?_⟩ <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma finish10_2 : Finish 10 0x19426822a1161902601812410c100e := by
  refine ⟨[30, 46, 193, 278, 401, 404, 554, 609, 616], b [b [b [b [l 995801775418,l 1193550840262,l 2920817315815,l 995801775418,l 1245589542982,l 995801775418,l 2582843733257,l 2929720459544,l 2587490091674],b [l 1195859996740,l 3130121403943,l 1193550735304,l 1844434184756,l 1193550735304,l 1393576624648,l 1664177983750,l 1393576624648],b [l 409938486881,l 1245683623352,l 410036749601,l 609620270013,l 1664441600342,l 409938486881,l 410648864606],l 1245683617519,l 1844434178923,l 1245683617519,l 1664441594509,b [l 409938486881,l 816453008013],l 1664441594509],b [b [l 1391261903560,l 2920808189058,l 1195861676680,l 1851549645826,l 1195861676680,l 1391261903560,l 1635667043035,l 1391261903560],b [l 409938486881,l 1844138440684,l 410036749601,l 609620270013,l 1635335507980,l 409938486881,l 410648864606],l 1851781029295,b [l 607685662210,l 1025832363914,l 1664441600342,b [l 409938486881,l 410313564622],l 1635667043022],l 1844434178910,l 1664441594509,b [l 409938486881,l 816453008013],l 1635667037190],b [l 409938486881,l 1844136551116,l 410036749601,l 609620270013,b [l 820870094118,l 409938487205,l 410682876830],l 409938486881,l 410648864606],b [l 1245683617519,l 1030793540622,l 1245683617519,b [l 1632542205565,l 820802069665,l 1632542205565],b [l 409938486881,l 816453008013],b [l 816453008013]],b [l 607685662210,l 1025832363914,b [l 1632542205565,l 820802069665,l 1632542205565],b [l 409938486881,l 410313564622],b [l 816453008013]],l 1844434173078,b [l 1632542205565,l 820802069665,l 1632542205565],b [l 409938486881,l 816453008013],b [l 816453008013]],b [b [b [l 798020692858,l 2920815327426,l 2583455842498,l 2929684557447,l 2587497627586,l 798020692858,l 1432894860550,l 798020692858],b [l 409938486881,l 1851781035128,l 410036749601,l 609620270013,l 1433022848150,l 409938486881,l 410648864606],l 1851781029295,b [l 607685662210,l 1025832363914,l 1433022848150,l 1635667048868,l 1433022848150],l 1851781029295,l 1433022842317,l 1635667043035,l 1433022842317],b [l 409938486881,b [l 1030861565076,l 410070761825,l 609654282237,l 1635337397566,l 409938487205,l 410682876830],l 410036749601,l 609620270013,l 1635335507980,l 409938486881,l 410648864606],b [l 1842533571565,l 1030793540622,l 1842533571565,b [l 1433022848149,l 820802069665,l 1433022848149],b [l 409938486881,l 816453008013],l 1635667043022],b [l 607685662210,l 1025832363914,b [l 1433022848149,l 820802069665,l 1433022848149],b [l 409938486881,l 410313564622],l 1635667043022],b [l 1025832363914,b [l 1433022848149,l 820802069665,l 1433022848149],b [l 409938486881,l 816453008013],l 1635667043022],b [l 1433022842317,l 820802069665,l 1433022842317],b [l 409938486881,l 816453008013],l 1635667037190],b [l 409938486881,b [l 1030861565076,l 410070761825,l 609654282237,b [l 820904106342,l 409938487529,l 410716889054],l 409938487205,l 410682876830],l 410036749601,l 609620270013,b [l 820870094118,l 409938487205,l 410682876830],l 409938486881,l 410648864606],b [l 1842533571565,l 1030793540622,l 1842533571565,b [l 1632542205565,l 820802069665,l 1632542205565],b [l 409938486881,l 816453008013],b [l 816453008013]],b [l 607685662210,l 1025832363914,b [l 1632542205565,l 820802069665,l 1632542205565],b [l 409938486881,l 410313564622],b [l 816453008013]],b [l 1025832363914,b [l 1632542205565,l 820802069665,l 1632542205565],b [l 409938486881,l 816453008013],b [l 816453008013]],b [l 1632542205565,l 820802069665,l 1632542205565],b [l 409938486881,l 816453008013],b [l 816453008013]], ?_, ?_⟩ <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma finish10_3 : Finish 10 0x19226426819119026008510a20504a := by
  refine ⟨[106, 149, 282, 401, 402, 549, 612, 616], b [b [l 1432888884174,b [l 1247420226396,b [l 1390269051120,l 1810358740504,l 1807701192877,b [l 1600158497071,l 1391056358590,l 1390167031946],l 1391056253596,l 1390167026113],l 1247456015425,l 1247456015425,b [l 1600158491239,l 1600158491239,l 1600469306506],l 1432958580452,l 1432958580452],b [l 1390235038896,l 1810358740486,l 1807701187045,b [l 1438021793604,l 1391056253614,l 1390167026114],l 1391056148620,l 1390167020281],b [l 1247456015425,l 1810360525078,b [l 1224323515218,l 1432958580776,l 1432958580776],l 1432958580452,l 1432958580452],b [l 1807701187045,b [l 1438021793604,l 1432958580776,l 1432958580776],l 1432958580452,l 1432958580452],b [l 1437987781380,l 1432958580452,l 1432958580452],l 1432958580128,l 1432958580128],b [l 1247420226396,b [l 1251260986530,l 1247456015749,l 1247456015749,b [l 1600158497071,l 1600158497071,l 1600469306524],b [l 1600158497071,l 1391057828254],b [l 1390167020281]],l 1247456015425,l 1247456015425,b [l 1600158491239,l 1600158491239,l 1600469306506],b [l 1600158491239,l 1600469306506],b [l 1432958580128]],b [l 1841783840490,l 1251192962072,l 1841921351586,b [l 1631826382656,l 1631929985535,l 1437919756921],b [l 1432958580128,l 1391057828254],b [l 1390167020281]],b [l 1247456015425,l 1247456015425,b [l 1224323515218,l 1631929985535,l 1437919756921],b [l 1432958580128,l 1432958580128],b [l 1432958580128]],b [l 1247456015425,b [l 1631826382656,l 1631929985535,l 1437919756921],b [l 1432958580128,l 1432958580128],b [l 1432958580128]],b [l 1631826382656,l 1631929985535,l 1437919756921],b [l 1432958580128,l 1432958580128],b [l 1432958580128]], ?_, ?_⟩ <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma finish10_4 : Finish 10 0x1522a111c22c1422810c20c1228114 := by
  refine ⟨[60, 195, 278, 284, 338, 553, 556, 673], b [b [b [b [l 202296589498,b [l 619930062854,l 1191035930554,l 202298479408,l 1789946811896,l 1201443671098,l 202298479408,l 1601995157078],l 1191033935686,l 202296589498,l 1789946806063,l 1201441676230,l 202296589498,l 1601995151245],b [l 619930062854,l 1789946811896,b [l 202296589840,l 1394224746796,l 1201443566122,l 202296589840,l 1601995162911],l 1789946811896,l 1601995157078,b [l 202296589840,l 1206239184748],l 1601995157078],l 1789946806063,b [l 202296589498,l 1394222856904,l 1201441676230,l 202296589498,l 1601995157078],l 1789946806063,l 1601995151245,b [l 202296589498,l 1206237294856],l 1601995151245],b [l 619930062854,b [l 1788558688540,l 1789980824118,l 1788558688540,b [l 1600573126186,l 1602029175132,l 1600573126186],b [l 1191031941502,l 1601995162909],l 620062337798],b [l 2711430915193,l 1789946811895,b [l 1205485456150,l 1201441571596,l 1600573126186],b [l 202296589822,l 1209627153000],l 620062337798],l 620640440613,b [l 1600573126168,l 1602029169300,l 1600573126168],b [l 2712041146188,l 1601995157077],l 620028325574],b [l 1788558688522,l 1789980818286,l 1788558688522,b [l 1600573126168,l 1602029169300,l 1600573126168],b [l 1191031941178,l 1601995157077],b [l 1600573126168]],b [b [l 202296589498,l 996510064495,l 1201441676230,l 202296589498,b [l 1210316848740]],l 1789946806063,b [l 1205485456132,l 1201441571272,l 1600573126168],b [l 202296589498,l 1209627152982],b [l 1600573126168]],b [l 1788558688522,b [l 1600573126168,l 1602029169300,l 1600573126168],b [b [l 202296589822,l 808558409677],l 1601995157077],b [l 1600573126168]],b [l 1600573126150,l 1602029163468,l 1600573126150],b [b [l 202296589498,l 808558409677],l 1601995151245],b [l 1600573126150]],b [l 619930062854,b [l 1030861670088,l 1840459559050,l 620674452837,b [l 820904316330,l 1631658515608,l 620096350022],b [b [l 1191031940872,l 808558409677],l 620096350022],l 620062337798],b [b [l 2711404041355,l 996510064495,b [l 1205485456132,l 1201441571272,l 620130362246],b [l 202296589498,l 1209544228750],l 620096350022],l 620674452837,b [l 820904316330,l 1631658515608,l 620096350022],b [b [l 202296589498,l 808558409677],l 620096350022],l 620062337798],l 620640440613,b [l 820870304106,l 1631658515590,l 620062337798],b [b [l 2712014272350,l 808558409677],l 620062337798],l 620028325574],b [l 1840457366004,b [l 996578083110,l 996510064495,b [l 1631656322562,l 1454696591176,l 1631929460712],b [l 1191031940872,l 1631993717040],b [l 817677447971]],l 1840696596583,b [l 1631656322562,b [l 808626428292,l 808558409677],l 1631929460712],b [b [l 1191031940872,l 808558409677],l 1631993717040],b [l 817677447971]],b [b [b [l 202296589498,l 996510064495,l 1201441676230,l 202296589498,l 2920811233361],l 996510064495,b [l 1205485456132,l 1201441571272,l 1631929460712],b [l 202296589498,l 1209544228750],b [l 817677447971]],l 1840760852911,b [l 1631656322562,b [l 808626428292,l 808558409677],l 1631929460712],b [b [l 202296589498,l 808558409677],l 1631993717040],b [l 817677447971]],b [l 1026444583840,b [l 1631656322562,b [l 808626428292,l 808558409677],l 1631929460712],b [b [l 2712011968714,l 808558409677],l 1631993717040],b [l 817677447971]],b [l 1631656322562,b [l 808626428292,l 808558409677],l 1631929460712],b [b [b [l 202296589498,l 808558409677],l 808558409677],l 1631993717040],b [l 817677447971]], ?_, ?_⟩ <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma finish10_5 : Finish 10 0x1e02d0560a91522a13403802a0150 := by
  refine ⟨[15, 30, 45, 86, 169, 338, 673, 832, 896], b [b [b [b [l 2716302013978,l 2925715276174,l 2925715276174,l 1449551943391,l 1239560577373,l 1449551943391,l 1239560577373,l 2929755172630,l 2929787196125],b [l 1449152598664,b [l 1239197029804,l 1449551949224,l 1239560583205,l 996509434617,l 808557774002,l 1449154698490,l 1239197134762],l 1449551943391,l 1239560583206,l 996509428785,l 1239560583206,l 1449152703622,b [l 596494283574]],b [l 1239195139912,l 1449551949224,l 1239560577373,l 1449551949224,l 808557774002,b [l 596665701595,l 596667590839],l 1239195244870],l 1449551943391,l 1239560577373,l 1449551943391,l 1239560577373,b [l 596665701595,l 596667590839],b [l 596494283574]],b [b [l 1443946838536,l 2682635680080,l 997734294607,l 2686703851140,l 996509428785,b [l 409938486840,l 996509440454,l 409938486840],l 996509434621,l 2926310290314],b [l 2472614075179,l 1449551949224,l 1239560583205,l 996509434617,l 808557774002,b [l 596665701595,l 596667590839],b [l 596494283574]],l 1449551943391,b [l 806045057535,l 996509434617,l 806045057535,b [l 596665701595,l 596667590839],l 410614858122],l 996509428785,b [l 409938486840,l 409940376084,l 409938486840],b [l 596665701595,l 596667590839],b [l 596494283574]],b [b [l 1235145795400,l 2675715908569,l 809782639789,b [l 596665701595,l 808557779834,l 596665701595,l 596667590839],l 808557774002,l 2925699860383,l 808557779839],b [l 993996712352,l 1239560583206,l 993996712352,l 808557779834,l 598566302989,b [l 596494283574]],l 1239560577373,b [l 596665701595,l 808557779834,l 596665701595,l 596667590839],l 808557774002,b [l 596665701595,l 596667590839],b [l 596494283574]],b [l 993996712352,b [l 806045057535,l 993996712676,l 806045057535,l 598566308821,l 410614858122],l 993996712352,b [l 409938486840,l 598566308821,l 409938486840],l 598566302989,b [l 596494283574]],b [l 806045057535,b [l 596665701595,l 806045057859,l 596665701595,l 596667590839],l 806045057535,b [l 596665701595,l 596667590839],l 410614858122],b [l 596665701595,b [l 409938486840,l 596665701919,l 596669480407],l 596665701595,l 596667590839],b [l 409938486840,l 409940376084,l 409938486840],b [l 596665701595,l 596667590839],b [l 596494283574]],b [b [b [l 996413995450,l 2682635680080,l 996413995450,l 2686694404920,l 996509428785,l 2929745757516,l 996509434621,l 2926319213274],b [l 2472614075179,l 997734300440,l 2885643306882,l 996509434617,l 808557774002,l 996509440454,b [l 596494283574]],l 997734294607,b [l 806045057535,l 996509434617,l 806045057535,l 996509440454,l 410614858122],l 996509428785,b [l 409938486840,l 996509440454,l 409938486840],l 996509434621,b [l 596494283574]],b [b [l 2472614075179,l 2675619812431,l 809782639789,l 996509440449,l 808557774002,b [l 596665701595,l 596667590839],l 808557779839],b [l 993996712352,b [l 806045057535,l 993996712676,l 806045057535,l 598566308821,l 996215798782],l 993996712352,l 808557779834,l 598566302989,l 996213804238],b [l 806045057535,l 996509440449,l 806045057535,l 808226352298,l 410614858122],l 996509434617,l 808557774002,b [l 596665701595,l 596667590839],b [l 596494283574]],b [l 993996712352,b [l 806045057535,l 993996712676,l 806045057535,l 598566308821,l 996213909214],l 993996712352,b [l 409938486840,l 598566308821,l 996213909214],l 598566302989,l 996211914670],b [l 806045057535,l 996509434617,l 806045057535,b [l 596665701595,l 596667590839],l 410614858122],l 996509428785,b [l 409938486840,l 409940376084,l 409938486840],b [l 596665701595,l 596667590839],b [l 596494283574]],b [b [b [l 808428433402,l 2675710240837,l 808428433402,l 2929781553991,l 808557774002,l 2925705214159,l 808557779839],b [l 993996712352,l 809782645622,l 993996712352,l 808557779834,l 598566302989,l 808557785672],l 809782639789,b [l 596665701595,l 808557779834,l 596665701595,l 596667590839],l 808557774002,b [l 596665701595,l 596667590839],l 808557779839],b [l 993996712352,b [l 806045057535,l 993996712676,l 806045057535,l 598566308821,l 410614858122],l 993996712352,l 808557779834,l 598566302989,b [l 596494283574]],b [l 806045057535,b [l 596665701595,l 806045057859,l 596665701595,l 596667590839],l 806045057535,l 808226352298,l 410614858122],b [l 596665701595,l 808557779834,l 596665701595,l 596667590839],l 808557774002,b [l 596665701595,l 596667590839],b [l 596494283574]],b [l 993996712352,b [l 806045057535,l 993996712676,l 806045057535,l 598566308821,l 410614858122],l 993996712352,b [l 409938486840,l 598566308821,l 409938486840],l 598566302989,b [l 596494283574]],b [l 806045057535,b [l 596665701595,l 806045057859,l 596665701595,l 596667590839],l 806045057535,b [l 596665701595,l 596667590839],l 410614858122],b [l 596665701595,b [l 409938486840,l 596665701919,l 596669480407],l 596665701595,l 596667590839],b [l 409938486840,l 409940376084,l 409938486840],b [l 596665701595,l 596667590839],b [l 596494283574]], ?_, ?_⟩ <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma finish10_6 : Finish 10 0xf00f03093063083040a2051049086 := by
  refine ⟨[89, 113, 166, 178, 240, 774, 777, 780], b [b [b [b [l 411063620410,l 411065614918,l 2921429843645,l 1609860462022,l 412968304954,l 2921425761248,l 411063620410,l 1004306825926],l 1609954536559,b [b [l 2711404354990,l 1620362277085,l 1609954548225,l 795701579107,l 1004468726643,l 1234663237111],l 1875045186338,l 1609954542392,l 1234663231269,l 1004468720810,l 1444654608926],l 1875045180505,l 1609954536559,b [l 1039809610758,l 1004468720810,l 1039913214606],l 1004468714977,l 1444654603093],b [l 1609954536559,l 1874747657998,l 1614482341498,l 1609954536559,b [l 1039809610758,l 1401187091594,l 1039913214606],l 1401187085761,b [l 1402688435842]],b [b [l 2711404354990,l 1620362277085,l 1620362277085,l 795701579107,l 1444654608914,l 1234663237111],l 1875323870974,l 1875045180493,l 1234663231269,l 1444654603082,b [l 1039913214606]],b [l 1874980918333,l 1614484126090,b [l 1192419949891,l 1039913214606,l 1192730764546],l 1444654603082,b [l 1039913214606]],l 1875045174661,b [l 1039809610758,l 1039913214606,l 1039913214606],l 1444654597250,b [l 1039913214606]],b [l 1874741685816,b [l 1875725314194,l 1625471963668,l 1625471963668,l 1234663231269,b [l 1401187091593,l 1402688222992],b [l 1039913214606]],l 1874980918333,l 1874980918333,b [l 1039809610758,l 1039913214606,l 1039913214606],b [l 1401187085761,l 1402688222974],b [l 1039913214606]],b [b [b [l 597756717946,l 597758712454,l 600307634746,l 597756717946,l 2920811546996,l 795505782790],l 1620362277085,l 1620362277085,l 795701579107,b [l 1039913214606,l 1039913214606],l 1234663237111],b [l 1620362277085,l 1620362277085,l 1192419949891,b [l 1039913214606,l 1039913214606],b [l 1192730977090]],l 1875657289734,l 1234663231269,b [l 1039913214606,l 1039913214606],b [l 1039913214606]],b [l 1874980918333,l 1874980918333,b [l 1192419949891,l 1039913214606,l 1192730764546],b [l 1039913214606,l 1039913214606],b [l 1039913214606]],b [l 1874980918333,b [l 1039809610758,l 1039913214606,l 1039913214606],b [l 1039913214606,l 1039913214606],b [l 1039913214606]],b [l 1039809610758,l 1039913214606,l 1039913214606],b [l 1039913214606,l 1039913214606],b [l 1039913214606]], ?_, ?_⟩ <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma finish10_7 : Finish 10 0x66095162291291168016308288160 := by
  refine ⟨[23, 102, 149, 354, 360, 649, 657, 776], b [b [b [b [l 1028827644922,l 2617128247487,l 1028827644922,l 2620618206829,l 2929788797983,l 1247392190854,l 1028827644922,l 2922648313687],l 1864637125105,l 1247520172603,l 1864637125105,b [l 795025201951,l 1250580543782,l 1247520178436,l 795027091195],l 1250580537949,l 1247520172603,b [l 794921598426]],b [l 1391327722964,b [l 1246231470404,l 1391327723288,l 798150039255,l 1246233359648,l 1246231470404,l 1250217091126],l 1391327722964,l 798150033423,b [l 1246161774450,l 1246231470404,l 1246163967496],l 1250580537939,b [l 794921598426]],b [l 1246231470404,b [l 795025201951,l 795025201951,l 1246235249216,l 1246231470728,l 795027091195],b [l 795025201951,l 1246235249216,l 1246231470728,l 795027091195],l 1246233359648,l 1246231470404,l 1250215201558],b [l 795025201951,l 795025201951,b [l 1246161774450,l 1246231470404,l 795028980763],l 1250580537939,l 795027091195],b [l 795025201951,b [l 816584448990,l 1246231470404,l 795028980763],l 1250580537939,l 795027091195],b [l 1246161774450,l 1246231470404,l 1246163967478],l 1250580532107,b [l 794921598426]],b [l 1391327722964,b [l 1246231470404,l 1391327723288,l 798150039255,l 1246233359648,l 1246231470404,b [l 794921598426]],l 1391327722964,l 798150033423,b [l 1246161774450,l 1246231470404,b [l 794921598426]],b [l 1246231470404,l 1246329733124],b [l 794921598426]],b [l 1246231470404,b [l 795025201951,l 795025201951,l 1246235249216,l 1246231470728,l 795027091195],b [l 795025201951,l 1246235249216,l 1246231470728,l 795027091195],l 1246233359648,l 1246231470404,b [l 794921598426]],b [l 795025201951,l 795025201951,b [l 1246161774450,l 1246231470404,l 795028980763],b [l 1246231470404,l 795028980763],l 795027091195],b [l 795025201951,b [l 816584448990,l 1246231470404,l 795028980763],b [l 1246231470404,l 795028980763],l 795027091195],b [l 1246161774450,l 1246231470404,b [l 794921598426]],b [l 1246231470404,l 1246329733124],b [l 794921598426]], ?_, ?_⟩ <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma finish10_8 : Finish 10 0xcc03c2322321c11c13023010c8034 := by
  refine ⟨[54, 60, 201, 204, 449, 562, 771], b [b [l 1454758746168,b [l 1195549383558,b [l 1036578452430,l 1873455093064,l 1036851589611,l 1194559764328,l 1454764928266],b [l 1587818546056,l 1036915845939,l 1194559764328,l 1454764928266],b [l 1036851589611,l 1194559764328,l 1037561967489],l 1194559763986,l 1454762933722],b [l 1036578452430,b [l 810462773460,l 807604581106,l 1454997977072,l 1036582639966],l 1036851589611,l 1454997976748,b [l 1037595985554]],b [b [l 1587818546056,l 810394754845,l 1454997977072,b [l 1457034626928]],l 1036915845939,l 1454997976748,b [l 1457000614704]],b [l 1036851589611,l 1454997976748,l 1037561967489],l 1454997976424,b [l 1456966602480]],b [b [b [l 203589054010,l 1598228281414,l 203589054010,l 2920816890726,l 1194739273594,l 2920813648129],b [l 1603428476932,l 1598228176456,l 1036851589611,l 1195481370776,b [l 1037595985554]],b [l 203589054010,l 1804622082682,l 1195481370776,b [b [l 2712620822712]]],b [l 1036851589611,l 1195481370776,l 1037561967489],l 1195481364943,b [b [l 2712624800134]]],b [l 1036578452430,b [l 810462773460,l 807604581106,l 1455062244416,l 1036582639966],l 1036851589611,l 1455062238584,b [l 1037595985554]],b [b [l 203589054010,l 810394754845,l 1596469068366,b [b [l 2712620822712]]],l 1036915845939,l 1455062238584,b [b [l 2712620822712]]],b [l 1036851589611,l 1455062238584,l 1037561967489],l 1455062232752,b [b [l 2712624800134]]],b [l 1036578452430,b [l 810462773460,l 807604581106,b [l 1454997976424,l 1036584634510],l 1036582639966],l 1036851589611,b [l 1454997976424,l 1456932584414],b [l 1037595985554]],b [b [b [l 203589054010,l 807850225594,l 2921427104872,l 2921421873564],l 810394754845,b [l 1454997976424,l 1456932584414],b [b [l 2712620822712]]],l 1036915845939,b [l 1454997976424,l 1456932584414],b [b [l 2712620822712]]],b [l 1036851589611,b [l 1454997976424,l 1037595979713],l 1037561967489],b [l 1454997976424,l 1456932584414],b [b [b [l 619762626874]]]], ?_, ?_⟩ <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma finish10_9 : Finish 10 0x1b0270590a61582a42a4158340380 := by
  refine ⟨[27, 39, 89, 166, 344, 676, 832, 896], b [b [b [b [l 1018453916602,l 2682635680082,l 1018453916602,l 2686698184056,l 1018549139949,l 2929749536652,l 1018549145785,l 2926319423226],b [l 2472614075181,l 1019774221556,l 2885643306884,l 1018549145781,l 830597485166,l 1018549151618,b [l 826723027848]],l 1019774215723,b [l 826860538621,l 1018549145781,l 826860538621,l 1018549151618,l 826862427865],l 1018549139949,b [l 826860538621,l 1018549151618,l 826862427865],l 1018549145785,b [l 826723027848]],b [b [l 2472614075181,l 2675619812433,l 831822560905,l 1018549151613,l 830597485166,b [l 1014708589590,l 1014710782546],l 830597491003],b [l 1014812193438,b [l 826860538621,l 1014812193762,l 826860538621,l 1014815972250,l 1018187695486],l 1014812193438,l 830597490998,l 1014814082682,l 1018185700942],b [l 826860538621,l 1018549151613,l 826860538621,l 830198249002,l 826862427865],l 1018549145781,l 830597485166,b [l 1014708589590,l 1014710782528],b [l 826723027848]],b [l 1014812193438,b [l 826860538621,l 1014812193762,l 826860538621,l 1014815972250,l 1018185805918],l 1014812193438,b [l 826860538621,l 1014815972250,l 1018185805918],l 1014814082682,l 1018183811374],b [l 826860538621,l 1018549145781,l 826860538621,b [l 1014708589590,l 597588543460],l 826862427865],l 1018549139949,b [l 826860538621,l 826958801341,l 826862427865],b [l 1014708589590,l 1014710782510],b [l 826723027848]],b [b [b [l 830468354554,l 2675714019973,l 830468354554,l 2929785333127,l 830597485166,l 2925705424111,l 830597491003],b [l 1014812193438,l 831822566738,l 1014812193438,l 830597490998,l 1014814082682,l 830597496836],l 831822560905,b [l 1014812193438,l 830597490998,l 1014814082682,l 1014910456158],l 830597485166,b [l 1014708589590,l 826727005378],l 830597491003],b [l 1014812193438,b [l 826860538621,l 1014812193762,l 826860538621,l 1014815972250,l 826862427865],l 1014812193438,l 830597490998,l 1014814082682,b [l 1014944474226]],b [l 826860538621,b [l 1014812193438,l 826860538945,l 1014814082682,l 1014910456158],l 826860538621,l 830198249002,l 826862427865],b [l 1014812193438,l 830597490998,l 1014814082682,l 1014910456158],l 830597485166,b [l 1014708589590,l 826727005378],b [l 826723027848]],b [l 1014812193438,b [l 826860538621,l 1014812193762,l 826860538621,l 1014815972250,l 826862427865],l 1014812193438,b [l 826860538621,l 1014815972250,l 826862427865],l 1014814082682,b [l 1014944474226]],b [l 826860538621,b [l 1014812193438,l 826860538945,l 1014814082682,l 1014910456158],l 826860538621,b [l 1014708589590,l 597588543460],l 826862427865],b [l 1014812193438,b [l 826860538621,l 1014815972250,l 1014944468382],l 1014814082682,l 1014910456158],b [l 826860538621,l 826958801341,l 826862427865],b [l 1014708589590,b [l 596117638741]],b [l 826723027848]], ?_, ?_⟩ <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma finish10_10 : Finish 10 0x13120e07208d28c28c170170181242 := by
  refine ⟨[114, 141, 305, 368, 385, 526, 578, 652], b [b [l 621731353350,b [l 1039843623288,l 621767143026,l 621767143026,b [l 2399604622922,l 1039913319889,l 621733756348,l 1036916271769],l 1039913319565,b [l 2388546986998,l 1039913319889],l 1039913319565],l 621767142702,l 621767142702,b [l 623123653584,b [l 1039913319565,l 621733756366,l 1039913319565],l 621733651372,l 1039977575893],b [l 1039913319565,b [l 2385066499742,l 1036304261653],l 1039913319565],b [l 2388546986980,l 1041201806022],b [l 1039913319565]],b [l 1039843623288,b [l 621767142702,l 621767142702,b [l 2395474356892,l 1039913320213,l 622891956862,l 1036916277601],l 1039913319889,b [l 621899423490,l 1039913320213],l 1039913319889],b [l 621767142702,l 623089635517,l 1039913319889,l 621865405422,l 1039913319889],b [l 2399604622922,l 1039913319889,l 1039847810878,l 1036916271769],l 1039913319565,b [l 1041269830482,l 1039913319889],l 1039913319565],b [l 621767142702,l 621767142702,b [l 2399499133060,b [l 1039913319565,l 622893951406,l 1039913319565],l 622891956862,l 1039977575893],b [l 1039913319565,b [l 2388516847850,l 1036304261653],l 1039913319565],b [l 621899423490,l 1041201806022],b [l 1039913319565]],b [l 621767142702,l 623089635517,b [l 1039913319565,l 621899417646,l 1039913319565],l 621865405422,b [l 1039913319565]],b [b [l 2399604622922,l 1039977581737,b [b [l 2388546986980,l 1036304261653],l 1036916277602],l 1036916271769],b [l 1039913319565,l 1041002231662,l 1039913319565],b [b [l 2388546986980,l 1036304261653],l 1039977581725],l 1039977575893],b [l 1039913319565,b [l 2388516847850,l 1036304261653],l 1039913319565],b [b [l 2388546986980,l 1036304261653],l 1041201806022],b [l 1039913319565]], ?_, ?_⟩ <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma finish10_11 : Finish 10 0x1e07807818618638138126126101e := by
  refine ⟨[30, 120, 390, 609, 897], b [b [b [b [l 995801775418,l 1393744796218,l 995801775418,l 2920815625505,l 2920811648083],b [l 1393744796218,l 1794257609101,l 1672382538595,b [b [l 2713227053603]]],b [l 995801775418,b [b [l 2712006613645,l 834357157097],l 1254236373399],l 1253624048373],b [b [l 2712014568489,b [l 409737143674]],b [b [l 409737143674]]],b [b [l 2713235008447]]],b [b [l 1393744796218,l 1794839689985,l 1672486293420,b [b [l 2712006660129]]],b [l 1794903841321,b [l 1673744745690,b [l 416860793953]],b [l 1254377803554]],b [l 1673098513434,b [l 416826781729]],b [b [l 2713227053603]]],b [b [l 995801775418,b [b [l 2712006613645,l 834357157097],l 834296773879],l 1253731571316],b [b [l 2712006613645,l 834357157097],b [l 834330681127]],b [l 1254343791330]],b [b [l 2712014568489,b [l 409737143674]],b [b [l 409737143674]]],b [b [l 2713235008447]]],b [b [b [l 1393744796218,l 2925102296809,l 412322072698,l 2925089215632],b [b [l 2711398431417,b [l 412322073382,l 416120481237],b [l 829788110074]],b [l 412322073040,l 416120376243],b [b [l 829788110074]]],b [l 412322072698,l 416120271249],b [b [l 2712006660129]]],b [b [l 2714464604649,b [b [l 412322073346,l 416282586163],l 834296773879],b [l 829788110074]],b [b [l 412322073022,l 416248573939],b [l 416860793953]],b [b [l 829788110074]]],b [b [l 412322072698,l 416214561715],b [l 416826781729]],b [b [l 2713227053603]]],b [b [b [l 995801775418,l 2923868764008,l 829788110074],b [b [l 2712006613645,l 834357157097],l 834296773879],b [l 829788110074]],b [b [l 2712006613645,l 834357157097],b [l 834330681127]],b [b [l 829788110074]]],b [b [b [l 409737143674,l 409737143674],b [l 409737143674]],b [b [l 409737143674]]],b [b [b [l 409737143674]]]], ?_, ?_⟩ <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma finish10_12 : Finish 10 0x3a0360390353c03c02841483010c2 := by
  refine ⟨[53, 54, 57, 58, 74, 134, 194, 265, 328, 517, 644, 769, 960], b [b [b [b [l 1459864559674,l 1459864559674,l 1459864559674,l 1459864559674,l 1668021365062,l 1657613624518,l 2924263682107,l 1459866554182,l 2924229460580,l 1459862775082,l 2650187516749,l 2649575086802,l 2929716768860],b [l 1459864559674,l 1459864559674,l 1459864559674,l 1668021365062,l 1657613624518,l 2675714623962,l 1459866554182,l 3137872120731,l 1459862775082,l 2848580818693,l 2847971029339,b [l 1036239369537]],b [l 1459864559674,l 1459864559674,l 1668021365062,l 1657613624518,l 3137902353531,l 1459866554182,l 2664690890118,l 1459862775082,l 2848583144361,l 2847968388746,b [l 1036239369537]],b [l 1459864559674,l 1668021365062,l 1657613624518,b [l 1035951116466,l 1459868549050,l 1036239369537,l 1459862880400,l 1036239474512,l 3046070411775,l 1036239369537],l 1459866554182,b [l 1036239369537,l 1459862880400,l 3046652398683,l 1036853478795,l 1036239369537],l 1459862775082,l 2848292997507,l 2847711010599,b [l 1036239369537]],b [l 1035951116466,l 1877328917416,l 1035951116466,l 1866342969064,l 1036239369537,l 1668017690920,l 3133764357895,l 3133766142487,l 1036239369537],b [l 1035983239122,l 1035983239122,l 1855935228520,b [l 1036239369537,l 1657610055694,l 1036337643930,l 1036853478795,l 796594065112],l 1657609950376,l 1036239474512,l 2852628269677,l 1036303625865],b [l 1035951116466,b [l 1036563336480,l 818564071618,l 1459862985340,l 1036239474836,l 1036563336480,l 818564071618],l 1036239369537,l 3133637264365,l 1036239474512,l 3133637264365,l 1036239369537],b [l 1036563336480,l 1036851589551,l 1459862880040,l 2852594048150,l 1036563336480,l 1036851589551],b [l 1036239369537,l 3133603042838,l 3133603042838,l 1036853478795,l 1036239369537],b [l 2393637381958,l 2414452863064,l 2393637381958,l 1036915845879],b [l 2414452863064,l 1036853583770,l 1036303625865],b [l 2393637381958,l 1036851589551],b [l 1036239369537]],b [b [l 1459864559674,l 1459864559674,l 1459864559674,l 1668021365062,l 1657613624518,l 2672845656498,l 1459866554182,l 2929785543583,l 1459862775082,l 2671002997819,l 3049713050426,b [l 1036239369537]],b [l 1459864559674,l 1459864559674,l 1668021365062,l 1657613624518,b [l 1035951116466,l 1459868549050,l 1036239369537,l 1459862880400,l 1036239474512,l 3244667339294,l 1036239369537],l 1459866554182,b [l 1036239369537,l 1459862880400,l 3245249326525,l 1036853478795,l 1036239369537],l 1459862775082,l 3046856023609,l 3046274036378,b [l 1036239369537]],b [l 1459864559674,l 1668021365062,l 1657613624518,l 2871211218216,l 1459866554182,b [l 1036239369537,l 1459862880400,l 3067705517551,l 1036853478795,l 1036239369537],l 1459862775082,l 2869312214635,b [l 1036563336480,l 1036851589551],b [l 1036239369537]],b [l 1035951116466,l 1877328917416,l 1035951116466,l 1866342969064,l 1036239369537,l 1668017690920,l 2874822192007,b [l 1036563336480,l 818564071618],l 1036239369537],b [l 2421342438052,l 1035983239122,l 1855935228520,b [l 1036239369537,l 1657610055694,l 2784835585930,l 1036853478795,l 796594065112],l 1657609950376,l 2421342438052,l 3050325270134,l 1036303625865],b [l 1035951116466,b [l 1036563336480,l 818564071618,l 1459862985340,l 1036239474836,l 1036563336480,l 818564071618],l 1036239369537,l 2874686238366,l 1036239474512,b [l 2421394295728,l 818564071618],l 1036239369537],b [l 1036563336480,l 1036851589551,l 1459862880040,l 3050529341857,l 1036563336480,l 1036851589551],b [l 1036239369537,b [l 2399407282480,l 2597526594166,l 807612136138,l 807612136138],b [l 2421380019496,l 807612136138,l 796592175562],l 1036853478795,l 1036239369537],b [l 2421380019154,l 2421380019154,l 1036595459136,l 1036915845879],b [l 2421380019154,l 1036853583770,l 1036303625865],b [l 1036563336480,l 1036851589551],b [l 1036239369537]],b [b [l 1459864559674,l 1459864559674,l 1668021365062,l 1657613624518,l 2929781659508,l 1459866554182,l 2661825696212,l 1459862775082,l 3049743283549,l 2659982827328,b [l 1036239369537]],b [l 1459864559674,l 1668021365062,l 1657613624518,b [l 1035951116466,l 1459868549050,l 1036239369537,l 1459862880400,l 1036239474512,l 3056681777876,l 1036239369537],l 1459866554182,l 2860195042572,l 1459862775082,b [l 1036239474512,l 1036853583770,l 1036303625865],l 2858288474960,b [l 1036239369537]],b [l 1035951116466,l 1877328917416,l 1035951116466,l 1866342969064,l 1036239369537,l 1668017690920,b [l 1036239474512,l 1036853583770,l 796592175562],l 2863798452332,l 1036239369537],b [l 1035983239122,l 1035983239122,l 1855935228520,b [l 1036239369537,l 1657610055694,l 1036337643930,l 1036853478795,l 796594065112],l 1657609950376,l 1036239474512,l 3050525562434,l 1036303625865],b [l 1035951116466,b [l 2399370436714,l 818564071618,l 1459862985340,l 1036239474836,l 2399370436714,l 818564071618],l 1036239369537,b [l 2399406233224,l 829584032194,l 2399406233224,l 829584032194],l 1036239474512,b [l 2399406233224,l 818564071618],l 1036239369537],b [l 2399370436372,l 1036851589551,l 1459862880040,l 3050355503257,l 2399370436372,l 1036851589551],b [l 1036239369537,l 2863662504522,b [l 2399422399024,l 807612136138,l 796592175562],l 1036853478795,l 1036239369537],b [l 2399406232882,l 1036851694526,l 2399406232882,l 1036915845879],b [l 1036239474512,l 1036853583770,l 1036303625865],b [l 2399406232882,l 1036851589551],b [l 1036239369537]],b [b [l 1459864559674,l 1668021365062,l 1657613624518,l 2682987826866,l 1459866554182,l 2682413398158,l 1459862775082,b [l 1036239474512,l 1036853583770,l 1036303625865],b [l 1036563336480,l 1036851589551],b [l 1036239369537]],b [l 1035951116466,l 1877328917416,l 1035951116466,l 1866342969064,l 1036239369537,l 1668017690920,b [l 1036239474512,l 1036853583770,l 796592175562],b [l 1036563336480,l 818564071618],l 1036239369537],b [l 1035983239122,l 1035983239122,l 1855935228520,b [l 1036239369537,l 1657610055694,l 1036337643930,l 1036853478795,l 796594065112],l 1657609950376,l 1036239474512,b [l 1036563336480,l 829584032194],l 1036303625865],b [l 1035951116466,b [l 1036563336480,l 818564071618,l 1459862985340,l 1036239474836,l 1036563336480,l 818564071618],l 1036239369537,b [l 2421381068752,l 829584032194,l 2619566514688,l 829584032194],l 1036239474512,b [l 1036563336480,l 818564071618],l 1036239369537],b [l 1036563336480,l 1036851589551,l 1459862880040,b [l 1036239474512,l 807612136138,l 807612136138],l 1036563336480,l 1036851589551],b [l 1036239369537,b [l 2399407282480,l 2597526594166,l 807612136138,l 807612136138],b [l 1036371650322,l 807612136138,l 796592175562],l 1036853478795,l 1036239369537],b [l 1036595459136,l 1036851694526,l 1036595459136,l 1036915845879],b [l 1036239474512,l 1036853583770,l 1036303625865],b [l 1036563336480,l 1036851589551],b [l 1036239369537]],b [l 1035951116466,b [l 1035983239122,l 796592175562,b [l 1036563336480,l 818564071636,l 3247512528873,l 1036239474836,l 1036563336480,l 796594065148],l 1036239369861,b [l 2421380019172,l 829584032194,l 2619584360608,l 796594065148],l 1036239474512,b [l 1036563336480,l 796594065148],l 796592175562],l 1035951116466,b [l 1036563336480,l 818564071618,b [l 2399406232900,l 2597544440086,l 807612136138,l 807612136138],b [l 1036239474512,l 807612136138,l 796592175580],l 1036563336480,l 818564071618],l 1036239369537,b [l 1036595459136,l 1036851694526,l 1036595459136,l 1036239369861],b [l 1036239474512,l 1036853583770,l 796592175562],b [l 1036563336480,l 818564071618],l 1036239369537],b [l 1035983239122,l 1035983239122,b [l 1036563336480,l 1036851589551,l 3049153238505,l 1036239474836,l 1036563336480,l 1036303631697],b [l 1036239369537,b [l 2399407282480,l 2597526594166,l 807612136138,l 796595954698],l 1036337643930,l 1036853478795,l 796594065112],b [l 2421380019154,l 829584032194,l 2619582471040,l 829584032194],l 1036239474512,b [l 1036563336480,l 829584032194],l 1036303625865],b [l 1035951116466,b [l 1036563336480,l 818564071618,b [l 2399406232900,l 2597544440086,l 807612136138,l 807612136138],l 1036239474836,l 1036563336480,l 818564071618],l 1036239369537,b [l 2421380963776,l 829584032194,l 2619566409712,l 829584032194],l 1036239474512,b [l 1036563336480,l 818564071618],l 1036239369537],b [l 1036563336480,l 1036851589551,b [l 2399406232882,l 2597542550518,l 807612136138,l 807612136138],b [l 1036239474512,l 807612136138,l 807612136138],l 1036563336480,l 1036851589551],b [l 1036239369537,b [l 2399407177504,l 2597526489190,l 807612136138,l 807612136138],b [l 1036371650322,l 807612136138,l 796592175562],l 1036853478795,l 1036239369537],b [l 1036595459136,l 1036851694526,l 1036595459136,l 1036915845879],b [l 1036239474512,l 1036853583770,l 1036303625865],b [l 1036563336480,l 1036851589551],b [l 1036239369537]],b [b [b [l 1459864559674,l 1459864559674,l 1459864559674,l 1668021365062,l 1657613624518,l 2672839331376,l 1459866554182,l 2925521808450,l 1459862775082,l 2671002997819,l 2924263685455,l 2929784676702],b [l 1459864559674,l 1459864559674,l 1668021365062,l 1657613624518,l 2870905457797,l 1459866554182,b [l 1036239369537,l 1459862880400,l 3067535904199,l 1036853478795,l 1036239369537],l 1459862775082,l 2869176503023,b [l 1036563336480,l 1036851589551],b [l 1036239369537]],b [l 1459864559674,l 1668021365062,l 1657613624518,l 2871232633320,l 1459866554182,l 2686660897254,l 1459862775082,l 2869398834735,l 3137923121274,b [l 1036239369537]],b [l 1035951116466,l 1877328917416,l 1035951116466,l 1866342969064,l 1036239369537,l 1668017690920,l 2874701877108,b [l 1036563336480,l 818564071618],l 1036239369537],b [l 2382617631370,l 2382617631370,l 1855935228520,l 3134897280258,l 1657609950376,l 2413840852948,l 3133639157263,l 1036303625865],b [l 2382617631370,l 3135021024924,l 1036239369537,l 2874602055607,l 1036239474512,l 3134795569207,l 1036239369537],b [l 1036563336480,l 1036851589551,l 1459862880040,l 3133654822015,l 1036563336480,l 1036851589551],b [l 1036239369537,b [l 1036983870336,l 1036983870336,l 807612136138,l 807612136138],l 3134895390708,l 1036853478795,l 1036239369537],b [l 1036595459136,l 1036851694526,l 1036595459136,l 1036915845879],b [l 2413840852948,l 1036853583770,l 1036303625865],b [l 1036563336480,l 1036851589551],b [l 1036239369537]],b [b [l 1459864559674,l 1459864559674,l 1668021365062,l 1657613624518,b [l 1035951116466,l 1459868549050,l 1036239369537,l 1459862880400,l 1036239474512,l 2858152780844,l 1036239369537],l 1459866554182,l 2661529892642,l 1459862775082,b [l 1036239474512,l 1036853583770,l 1036303625865],l 2659793379668,b [l 1036239369537]],b [l 1459864559674,l 1668021365062,l 1657613624518,l 2683225656798,l 1459866554182,l 2682651233598,l 1459862775082,b [l 1036239474512,l 1036853583770,l 1036303625865],b [l 1036563336480,l 1036851589551],b [l 1036239369537]],b [l 1035951116466,l 1877328917416,l 1035951116466,l 1866342969064,l 1036239369537,l 1668017690920,b [l 1036239474512,l 1036853583770,l 796592175562],b [l 1036563336480,l 818564071618],l 1036239369537],b [l 1035983239122,l 1035983239122,l 1855935228520,b [l 1036239369537,l 1657610055694,l 2784835690906,l 1036853478795,l 796594065112],l 1657609950376,l 1036239474512,b [l 1036563336480,l 829584032194],l 1036303625865],b [l 1035951116466,b [l 2410362892786,l 818564071618,l 1459862985340,l 1036239474836,l 2608548338722,l 818564071618],l 1036239369537,b [l 1036595459136,l 829584032194,l 1036595459136,l 829584032194],l 1036239474512,b [l 1036563336480,l 818564071618],l 1036239369537],b [l 1036563336480,l 1036851589551,l 1459862880040,b [l 1036239474512,l 807612136138,l 807612136138],l 1036563336480,l 1036851589551],b [l 1036239369537,b [l 1036983870336,l 1036983870336,l 807612136138,l 807612136138],b [l 1036371650322,l 807612136138,l 796592175562],l 1036853478795,l 1036239369537],b [l 1036595459136,l 1036851694526,l 1036595459136,l 1036915845879],b [l 1036239474512,l 1036853583770,l 1036303625865],b [l 1036563336480,l 1036851589551],b [l 1036239369537]],b [b [l 1459864559674,l 1668021365062,l 1657613624518,l 2683247071902,l 1459866554182,l 2682641386586,l 1459862775082,l 3071713290685,l 2929802421420,b [l 1036239369537]],b [l 2388354464884,l 1877328917416,l 2388354464884,l 1866342969064,l 1036239369537,l 1668017690920,l 3072325510393,b [l 1036563336480,l 818564071618],l 1036239369537],b [l 2388390261394,l 2388390261394,l 1855935228520,l 2885632407006,l 1657609950376,l 1036239474512,b [l 1036563336480,l 829584032194],l 1036303625865],b [l 2388390261394,l 2885849705052,l 1036239369537,l 3072574931418,l 1036239474512,b [l 1036563336480,l 818564071618],l 1036239369537],b [l 1036563336480,l 1036851589551,l 1459862880040,b [l 1036239474512,l 807612136138,l 807612136138],l 1036563336480,l 1036851589551],b [l 1036239369537,b [l 1036983870336,l 1036983870336,l 807612136138,l 807612136138],b [l 2388402438484,l 807612136138,l 796592175562],l 1036853478795,l 1036239369537],b [l 1036595459136,l 1036851694526,l 1036595459136,l 1036915845879],b [l 1036239474512,l 1036853583770,l 1036303625865],b [l 1036563336480,l 1036851589551],b [l 1036239369537]],b [l 1035951116466,b [l 2388390261394,l 796592175562,b [l 1036563336480,l 2984275458944,l 3270808914210,l 2784917992090,l 1036563336480,l 796594065148],l 2785303942712,l 3071837397978,l 2586522799930,b [l 1036563336480,l 796594065148],l 796592175562],l 1035951116466,b [l 1036563336480,l 818564071618,b [l 1036595459136,l 1036851694526,l 807612136138,l 807612136138],b [l 1036239474512,l 807612136138,l 796592175580],l 1036563336480,l 818564071618],l 1036239369537,b [l 1036595459136,l 1036851694526,l 1036595459136,l 1036239369861],b [l 1036239474512,l 1036853583770,l 796592175562],b [l 1036563336480,l 818564071618],l 1036239369537],b [l 1035983239122,l 1035983239122,b [l 1036563336480,l 1036851589551,b [l 2422767757886,l 829584032212,l 807612136138,l 807612136138],l 1036239474836,l 1036563336480,l 1036303631697],b [l 1036239369537,b [l 2422767757886,l 2983228993498,l 807612136138,l 796595954698],l 2784835585930,l 1036853478795,l 796594065112],b [l 2422155532022,l 829584032194,l 2620514717414,l 829584032194],l 1036239474512,b [l 1036563336480,l 829584032194],l 1036303625865],b [l 1035951116466,b [l 1036563336480,l 818564071618,b [l 1036595459136,l 829584032212,l 807612136138,l 807612136138],l 1036239474836,l 1036563336480,l 818564071618],l 1036239369537,b [l 1036595459136,l 829584032194,l 1036595459136,l 829584032194],l 1036239474512,b [l 1036563336480,l 818564071618],l 1036239369537],b [l 1036563336480,l 1036851589551,b [l 1036595459136,l 1036851694526,l 807612136138,l 807612136138],b [l 1036239474512,l 807612136138,l 807612136138],l 1036563336480,l 1036851589551],b [l 1036239369537,b [l 1036983870336,l 1036983870336,l 807612136138,l 807612136138],b [l 1036371650322,l 807612136138,l 796592175562],l 1036853478795,l 1036239369537],b [l 1036595459136,l 1036851694526,l 1036595459136,l 1036915845879],b [l 1036239474512,l 1036853583770,l 1036303625865],b [l 1036563336480,l 1036851589551],b [l 1036239369537]],b [b [b [l 1459864559674,l 1459864559674,l 1668021365062,l 1657613624518,l 2924909803554,l 1459866554182,l 2661819586548,l 1459862775082,l 2924229463316,l 2659982827328,l 2929680867086],b [l 1459864559674,l 1668021365062,l 1657613624518,l 2686698682746,l 1459866554182,l 2860212888492,l 1459862775082,l 3137889109340,l 2858378874517,b [l 1036239369537]],b [l 1035951116466,l 1877328917416,l 1035951116466,l 1866342969064,l 1036239369537,l 1668017690920,b [l 1036239474512,l 1036853583770,l 796592175562],l 2863682131668,l 1036239369537],b [l 1035983239122,l 1035983239122,l 1855935228520,l 3134374787179,l 1657609950376,l 1036239474512,l 3133650937940,l 1036303625865],b [l 1035951116466,l 3134283385812,l 1036239369537,b [l 1036595459136,l 829584032194,l 1036595459136,l 829584032194],l 1036239474512,l 3134283385812,l 1036239369537],b [l 2393025266884,l 2403433007482,l 1459862880040,l 3133604935124,l 2393025266884,l 1036851589551],b [l 2403433007482,l 2863581885728,l 3134183139872,l 1036853478795,l 1036239369537],b [l 1036595459136,l 1036851694526,l 1036595459136,l 1036915845879],b [l 1036239474512,l 1036853583770,l 1036303625865],b [l 2393025266884,l 1036851589551],b [l 1036239369537]],b [b [l 1459864559674,l 1668021365062,l 1657613624518,l 2683253501676,l 1459866554182,l 2682635067618,l 1459862775082,l 2929802520530,l 3060697109210,b [l 1036239369537]],b [l 2410324472020,l 1877328917416,l 1035951116466,l 1866342969064,l 2410324472020,l 1668017690920,b [l 1036239474512,l 1036853583770,l 796592175562],l 3061309328918,l 1036239369537],b [l 1035983239122,l 1035983239122,l 1855935228520,l 2885840257506,l 1657609950376,l 1036239474512,b [l 1036563336480,l 829584032194],l 1036303625865],b [l 1035951116466,l 2885670297150,l 1036239369537,b [l 1036595459136,l 829584032194,l 1036595459136,l 829584032194],l 1036239474512,b [l 2410374335170,l 818564071618],l 1036239369537],b [l 2410362053122,l 2410362053122,l 1459862880040,b [l 1036239474512,l 807612136138,l 807612136138],l 1036563336480,l 1036851589551],b [l 2410362053122,l 3061554971132,b [l 1036371650322,l 807612136138,l 796592175562],l 1036853478795,l 1036239369537],b [l 1036595459136,l 1036851694526,l 1036595459136,l 1036915845879],b [l 1036239474512,l 1036853583770,l 1036303625865],b [l 1036563336480,l 1036851589551],b [l 1036239369537]],b [l 1035951116466,b [l 1035983239122,l 796592175562,b [l 2410362053464,l 818564071636,l 3259176732974,l 1036239474836,l 2608598517250,l 796594065148],l 1036239369861,b [l 1036595459136,l 829584032194,l 1036595459136,l 796594065148],l 1036239474512,b [l 1036563336480,l 796594065148],l 796592175562],l 1035951116466,b [l 2410362053122,l 818564071618,l 3060817436774,b [l 1036239474512,l 807612136138,l 796592175580],l 2608562615458,l 818564071618],l 1036239369537,b [l 1036595459136,l 1036851694526,l 1036595459136,l 1036239369861],b [l 1036239474512,l 1036853583770,l 796592175562],b [l 1036563336480,l 818564071618],l 1036239369537],b [l 1035983239122,l 1035983239122,b [l 1036563336480,l 1036851589551,b [l 2400115616737,l 2598474802129,l 807612136138,l 807612136138],l 1036239474836,l 1036563336480,l 1036303631697],b [l 1036239369537,b [l 1036983870336,l 829584032212,l 807612136138,l 796595954698],l 1036337643930,l 1036853478795,l 796594065112],b [l 1036595459136,l 829584032194,l 1036595459136,l 829584032194],l 1036239474512,b [l 1036563336480,l 829584032194],l 1036303625865],b [l 1035951116466,b [l 2410362892786,l 818564071618,b [l 2400115616737,l 2598474802129,l 807612136138,l 807612136138],l 1036239474836,l 2608548338722,l 818564071618],l 1036239369537,b [l 1036595459136,l 829584032194,l 1036595459136,l 829584032194],l 1036239474512,b [l 1036563336480,l 818564071618],l 1036239369537],b [l 1036563336480,l 1036851589551,b [l 2400115610905,l 2598474796297,l 807612136138,l 807612136138],b [l 1036239474512,l 807612136138,l 807612136138],l 1036563336480,l 1036851589551],b [l 1036239369537,b [l 1036983870336,l 1036983870336,l 807612136138,l 807612136138],b [l 1036371650322,l 807612136138,l 796592175562],l 1036853478795,l 1036239369537],b [l 1036595459136,l 1036851694526,l 1036595459136,l 1036915845879],b [l 1036239474512,l 1036853583770,l 1036303625865],b [l 1036563336480,l 1036851589551],b [l 1036239369537]],b [b [b [l 1459864559674,l 1668021365062,l 1657613624518,l 2683247071902,l 1459866554182,l 2682635067618,l 1459862775082,l 2925521811186,l 2924909806902,l 2929748774928],b [l 2382005516296,l 1877328917416,l 2382005516296,l 1866342969064,l 2402820997366,l 1668017690920,l 3134897282994,l 3134285278710,l 1036239369537],b [l 1035983239122,l 1035983239122,l 1855935228520,l 2885687825136,l 1657609950376,l 1036239474512,b [l 1036563336480,l 829584032194],l 1036303625865],b [l 2382005516296,l 2885655917598,l 1036239369537,l 3134805668430,l 1036239474512,l 3135441690654,l 1036239369537],b [l 1036563336480,l 1036851589551,l 1459862880040,b [l 1036239474512,l 807612136138,l 807612136138],l 1036563336480,l 1036851589551],b [l 2402820997366,l 3134231239722,l 3135475487742,l 1036853478795,l 1036239369537],b [l 1036595459136,l 1036851694526,l 1036595459136,l 1036915845879],b [l 1036239474512,l 1036853583770,l 1036303625865],b [l 1036563336480,l 1036851589551],b [l 1036239369537]],b [l 1035951116466,b [l 2389163674779,l 796592175562,l 3083435665164,l 2784848182708,b [l 1036595459136,l 2786494376403,l 1036595459136,l 796594065148],l 2587522860171,b [l 1036563336480,l 796594065148],l 796592175562],l 1035951116466,b [l 2411169583671,l 818564071618,b [l 1036595459136,l 1036851694526,l 807612136138,l 807612136138],b [l 1036239474512,l 807612136138,l 796592175580],l 2609528769063,l 818564071618],l 1036239369537,b [l 1036595459136,l 1036851694526,l 1036595459136,l 1036239369861],b [l 1036239474512,l 1036853583770,l 796592175562],b [l 1036563336480,l 818564071618],l 1036239369537],b [l 1035983239122,l 1035983239122,b [l 1036563336480,l 1036851589551,b [l 1036595459136,l 829584032212,l 807612136138,l 807612136138],l 1036239474836,l 1036563336480,l 1036303631697],b [l 1036239369537,b [l 1036983870336,l 829584032212,l 807612136138,l 796595954698],l 1036337643930,l 1036853478795,l 796594065112],b [l 1036595459136,l 829584032194,l 1036595459136,l 829584032194],l 1036239474512,b [l 1036563336480,l 829584032194],l 1036303625865],b [l 1035951116466,b [l 1036563336480,l 818564071618,b [l 1036595459136,l 829584032212,l 807612136138,l 807612136138],l 1036239474836,l 1036563336480,l 818564071618],l 1036239369537,b [l 1036595459136,l 829584032194,l 1036595459136,l 829584032194],l 1036239474512,b [l 1036563336480,l 818564071618],l 1036239369537],b [l 1036563336480,l 1036851589551,b [l 1036595459136,l 1036851694526,l 807612136138,l 807612136138],b [l 1036239474512,l 807612136138,l 807612136138],l 1036563336480,l 1036851589551],b [l 1036239369537,b [l 1036983870336,l 1036983870336,l 807612136138,l 807612136138],b [l 1036371650322,l 807612136138,l 796592175562],l 1036853478795,l 1036239369537],b [l 1036595459136,l 1036851694526,l 1036595459136,l 1036915845879],b [l 1036239474512,l 1036853583770,l 1036303625865],b [l 1036563336480,l 1036851589551],b [l 1036239369537]],b [l 1035951116466,b [l 1035983239122,l 796592175562,b [l 1036563336480,l 818564071636,b [l 1036595459136,l 829584032212,l 807612136138,l 796595954734],l 1036239474836,l 1036563336480,l 796594065148],l 1036239369861,b [l 1036595459136,l 829584032194,l 1036595459136,l 796594065148],l 1036239474512,b [l 1036563336480,l 796594065148],l 796592175562],l 1035951116466,b [l 1036563336480,l 818564071618,b [l 1036595459136,l 1036851694526,l 807612136138,l 807612136138],b [l 1036239474512,l 807612136138,l 796592175580],l 1036563336480,l 818564071618],l 1036239369537,b [l 1036595459136,l 1036851694526,l 1036595459136,l 1036239369861],b [l 1036239474512,l 1036853583770,l 796592175562],b [l 1036563336480,l 818564071618],l 1036239369537],b [l 1035983239122,l 1035983239122,b [l 1036563336480,l 1036851589551,b [l 1036595459136,l 829584032212,l 807612136138,l 807612136138],l 1036239474836,l 1036563336480,l 1036303631697],b [l 1036239369537,b [l 1036983870336,l 829584032212,l 807612136138,l 796595954698],l 1036337643930,l 1036853478795,l 796594065112],b [l 1036595459136,l 829584032194,l 1036595459136,l 829584032194],l 1036239474512,b [l 1036563336480,l 829584032194],l 1036303625865],b [l 1035951116466,b [l 1036563336480,l 818564071618,b [l 1036595459136,l 829584032212,l 807612136138,l 807612136138],l 1036239474836,l 1036563336480,l 818564071618],l 1036239369537,b [l 1036595459136,l 829584032194,l 1036595459136,l 829584032194],l 1036239474512,b [l 1036563336480,l 818564071618],l 1036239369537],b [l 1036563336480,l 1036851589551,b [l 1036595459136,l 1036851694526,l 807612136138,l 807612136138],b [l 1036239474512,l 807612136138,l 807612136138],l 1036563336480,l 1036851589551],b [l 1036239369537,b [l 1036983870336,l 1036983870336,l 807612136138,l 807612136138],b [l 1036371650322,l 807612136138,l 796592175562],l 1036853478795,l 1036239369537],b [l 1036595459136,l 1036851694526,l 1036595459136,l 1036915845879],b [l 1036239474512,l 1036853583770,l 1036303625865],b [l 1036563336480,l 1036851589551],b [l 1036239369537]], ?_, ?_⟩ <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma finish10_13 : Finish 10 0x12a2150330332c41c82141282c01c0 := by
  refine ⟨[23, 43, 51, 298, 456, 533, 708], b [b [b [b [l 1227799155322,l 1456771441798,l 1227799155322,l 2924488560015,b [l 201000143154,l 1227801045232,l 201171560852],l 1227799155322,l 1030181326393],b [l 1459658806084,l 1456771336840,l 1460240583688,b [l 201000143154,l 1456773226750,l 201171560852],l 1456771336840,l 1030181332226],b [l 1227799155322,l 1460240583688,b [l 201000143154,l 1227801045232,l 201171560852],l 1227799155322,l 1030181332226],b [l 1460240583688,l 795088828359,b [l 1029817778860,l 1005080194340],l 1030181332226],b [l 201000143154,b [l 1029817778860,l 201171561176],l 201171560852],b [l 1029815888968,l 1005080194340],l 1030181326393],b [b [l 1456191239176,l 1456191239176,l 1456191239176,l 821414190523,l 1459660486024,b [l 201171560852]],b [l 1456191239176,l 1456191239176,b [l 201000143154,l 1456771337200,l 201171560852],l 1456769447290,b [l 201171560852]],b [l 1456191239176,l 795088828359,b [l 1456769447632,l 1005080194340],b [l 201171560852]],b [l 201000143154,b [l 1456769447632,l 201171561176],l 201171560852],b [l 1456769447290,l 1005080194340],b [l 201171560852]],b [b [l 1227799155322,l 1456191239176,l 2924477829255,l 1227799155322,b [l 201171560852]],b [l 1456191239176,l 795088828359,l 1463655019160,b [l 201171560852]],b [l 201000143154,b [l 1227799155664,l 201171561176],l 201171560852],b [l 1227799155322,l 1005080194340],b [l 201171560852]],b [b [l 1456191239176,l 402656108539,b [l 1462555496217,l 1005080194340],b [l 201171560852]],l 795088828359,b [b [l 1025766544474,l 611423244409],l 1005080194340],b [l 201171560852]],b [l 201000143154,b [l 2713259603274,l 201171561176],l 201171560852],b [b [l 1025766544456,l 611423244409],l 1005080194340],b [l 201171560852]],b [b [b [l 1216813206970,l 1216813206970,l 1216813206970,l 821414190523,l 2924490344588,b [l 201171560852]],b [l 1216813206970,l 1216813206970,l 821414196356,l 1459662375880,b [l 201171560852]],b [l 821014845832,l 795088828359,b [l 1459664265772,l 1005080194340],b [l 201171560852]],l 821414190523,b [l 1459662375880,l 1005080194340],b [l 201171560852]],b [b [l 1216813206970,l 1216813206970,b [l 201000143154,l 1456771336894,l 201171560852],l 1456769446984,l 2924479619678],b [l 1216813206970,l 795088828359,l 1463664465380,b [l 201171560852]],b [l 201000143154,b [l 1456769447326,l 201171561176],l 201171560852],b [l 1456769446984,l 1005080194340],b [l 201171560852]],b [b [l 815809085704,l 402656108539,b [l 1463775953654,l 1005080194340],l 2922024639930],l 795088828359,b [b [l 1456769447002,l 611423244409],l 1005080194340],b [l 201171560852]],b [l 201000143154,b [b [l 1456769447002,l 201171561500],l 201171561176],l 201171560852],b [b [l 1456769446984,l 611423244409],l 1005080194340],b [l 201171560852]],b [b [b [l 1216813206970,l 1216813206970,l 2924490321399,l 1227799155322,l 2924488542638],b [l 1216813206970,l 795088828359,l 1463655019160,b [l 201171560852]],b [l 201000143154,b [l 1227799155664,l 201171561176],l 201171560852],b [l 1227799155322,l 1005080194340],b [l 201171560852]],b [b [l 1216813206970,l 402656108539,l 1464231436851,b [l 201171560852]],l 795088828359,b [l 1464301251380,l 1005080194340],b [l 201171560852]],b [l 201000143154,b [b [l 1227799155646,l 201171561500],l 201171561176],l 201171560852],b [b [l 1227799155322,l 611423244409],l 1005080194340],b [l 201171560852]],b [b [b [l 399499464250,l 399499464250,l 2922038059356,l 2922031778298],l 402656108539,b [b [l 2713237021783,l 611423244409],l 1005080194340],b [l 201171560852]],l 795088828359,b [b [l 2713237021783,l 611423244409],l 1005080194340],b [l 201171560852]],b [l 201000143154,b [b [l 2713232729436,l 201171561500],l 201171561176],l 201171560852],b [b [b [l 609456923002,l 609456923002],l 611423244409],l 1005080194340],b [l 201171560852]], ?_, ?_⟩ <;> decide +kernel
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma finish10_14 : Finish 10 0x1e01e02d02d0d23213c03c03200d0 := by
  refine ⟨[15, 30, 45, 210, 801, 960], b [b [b [b [l 1459864559674,l 1459864559674,l 1459864559674,l 2925711426065,l 2924490974458,b [l 617480762729]],b [l 1647511889032,l 1459864559674,l 1647511889032,b [l 1238584809772,l 618157134130],b [l 617480762729]],b [l 1238582919880,b [l 1647513778924,l 1238584809790,l 617545019057],l 1238582919880,b [l 617480762729]],b [l 1647511889032,b [l 1238584809772,l 617545024889],l 617545019057],b [l 1238582919880,l 618157134130],b [l 617480762729]],b [b [l 1642306128904,l 1459864559674,l 1642306128904,b [l 1463775953588,l 618157134130],l 2925698065098],b [l 1459864559674,l 1882417285932,l 1463078698658,b [l 617480762729]],b [l 1642306128904,b [b [l 1235111783212,l 410614863961],l 617545024889],l 617545019057],b [b [l 1235111783194,l 410614863961],l 618157134130],b [l 617480762729]],b [b [l 1235111783176,b [l 1882534443828,l 1235113673086,l 617545019057],l 1235111783176,l 2924475420644],b [b [l 1642306128922,b [l 1235111783860,l 400207129268],l 400207123435],b [l 1235111783518,l 617545024889],l 617545019057],b [l 1235111783176,l 618157134130],b [l 617480762729]],b [b [l 1642306128904,b [b [l 1235111783212,l 400207135101],l 400207129268],l 400207123435],b [b [l 1235111783194,l 410614863961],l 617545024889],l 617545019057],b [b [l 1235111783176,l 410614863961],l 618157134130],b [l 617480762729]],b [b [b [l 997026215482,l 1459864559674,l 997026215482,l 2925711385380,l 2925706988058],b [l 1459864559674,l 1882407839712,l 1463018415859,b [l 617480762729]],b [l 997026215482,b [b [l 2712004613916,l 1001404715888],l 1000792390862],l 1000180065836],b [b [l 2712012568760,l 410614863961],l 618157134130],b [l 617480762729]],b [b [l 1459864559674,l 1882997478864,l 1463107043132,b [l 617480762729]],b [l 1883054071932,b [l 1464365495402,l 617545024889],l 617545019057],b [l 1463719263146,l 618157134130],b [l 617480762729]],b [b [l 997026215482,b [b [l 2712004613916,l 400207135101],l 400207129268],l 400207123435],b [b [l 2712004613916,l 410614863961],l 617545024889],l 617545019057],b [b [l 2712012568760,l 410614863961],l 618157134130],b [l 617480762729]],b [b [b [l 808394421178,l 2924490927925,l 808394421178,l 2924480774420],b [b [l 2711404338140,b [l 808394421862,l 400207129268],l 400207123435],b [l 808394421520,l 812837061254],l 617545019057],b [l 808394421178,l 812836956260],b [l 617480762729]],b [b [l 2711404338140,b [b [l 808394421826,l 400207135101],l 400207129268],l 400207123435],b [b [l 808394421502,l 410614863961],l 617545024889],l 617545019057],b [b [l 808394421178,l 410614863961],l 618157134130],b [l 617480762729]],b [b [b [l 398751195322,l 2920805668988,l 398751195322],b [b [l 2712004613916,l 400207135101],l 400207129268],l 400207123435],b [b [l 2712004613916,l 410614863961],l 617545024889],l 617545019057],b [b [b [l 409737143674,l 409737143674],l 410614863961],l 618157134130],b [l 617480762729]], ?_, ?_⟩ <;> decide +kernel
lemma done10 : ∀ m ∈ L10, Finish 10 m := by
  intro m h
  simp only [L10,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact finish10_0
  · exact finish10_1
  · exact finish10_2
  · exact finish10_3
  · exact finish10_4
  · exact finish10_5
  · exact finish10_6
  · exact finish10_7
  · exact finish10_8
  · exact finish10_9
  · exact finish10_10
  · exact finish10_11
  · exact finish10_12
  · exact finish10_13
  · exact finish10_14
set_option maxHeartbeats 0 in
set_option maxRecDepth 20000 in
lemma finish11_0 : Finish 11 0x3c05a0ac1522a45426817015412a101e := by
  refine ⟨[30, 60, 90, 172, 338, 673, 676, 1345, 1346, 1665, 1793], b [b [l 1789918976813,l 1789918976813,l 1789918976813,l 1791853584650,l 1789920866057,b [l 806693185514,l 1989022657164,l 806791448234,l 1790051251757,l 806693185514,l 806695074758],l 1988988644940,b [l 619965970759,l 1790051251757,l 806757441842,l 619965970759],l 1790017239533,b [l 806693185514,l 806695074758],b [l 806521767493]],b [l 1789918976813,l 1789918976813,l 1988892271464,l 1789920866057,l 1206536912704,l 1988988644940,b [l 619965970759,l 619965970759,l 806757441842,l 619965970759],b [l 1790051257597,l 619967860003,l 619965970759],b [l 806693185514,l 806695074758],b [l 806521767493]],b [l 1789918976813,l 1791853584650,l 1789920866057,b [l 806693185514,l 806693185514,l 806791448234,l 1790051251757,l 806693185514,l 806695074758],b [l 1989022663003,l 1018585263753,l 1790051251757,l 806693185514,l 806695074758],l 1018585257921,l 1790017239533,b [l 806693185514,l 806695074758],b [l 806521767493]],b [l 1988820687235,b [l 1789883188753,l 808593792740,l 1988822985167,l 620642342041,l 1789885381709,l 808593792740,l 620642342041],l 808593786908,l 1204024196271,b [l 619965970759,l 619965970759,l 806757441842,l 806525745041],b [l 619965970759,l 808593792740,l 619965970759],l 808593786908,b [l 806521767493]],b [l 1789883188753,b [l 806693185514,l 806693185514,l 806791448234,l 620344722035,l 806693185514,l 806695074758],b [l 806693185514,l 620642347873,l 1016072541778,l 806693185514,l 806695074758],l 620642342041,l 1016072541454,b [l 806693185514,l 806695074758],l 620642342041],b [l 806693185514,l 806693185514,l 806791448234,b [l 619965970759,l 806693185838,l 806696964326],l 806693185514,l 806695074758],b [l 806693185514,b [l 806825466301,l 619965970759,l 608644516655,l 608644516655],b [l 619965970759,l 806693185838,l 806696964326],l 806693185514,l 806695074758],b [l 619965970759,l 619965970759,l 806757441842,l 619965970759],b [l 619965970759,l 619967860003,l 619965970759],b [l 806693185514,l 806695074758],b [l 806521767493]], ?_, ?_⟩ <;> decide +kernel
lemma done11 : ∀ m ∈ L11, Finish 11 m := by
  intro m h
  simp only [L11,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl
  · exact finish11_0
end Twin
open Twin SimpleGraph Finset in
open scoped Classical in
set_option maxHeartbeats 1300000 in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro n _ hn Q _ _ f _ _ P hmax bad small _ deg _ _
  obtain ⟨a,_,b,_,ne,eq⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (show (univ : Finset (Fin n)).card < (univ : Finset V).card by simp;omega)
    (f := f) (by intro i _; simp)
  have ab : ¬P.Adj a b := by change ¬Q.Adj (f a) (f b); simp [eq]
  let Y := P.neighborFinset a
  let X := univ \ insert a (insert b Y)
  have out (x : V) : x ∈ X ↔ x ≠ a ∧ x ≠ b ∧ ¬P.Adj a x := by simp [X,Y,not_or]
  have ctx : Context P X a b := by
    refine ⟨hmax.1,bad,ne,ab,?_,small⟩
    intro x hx
    obtain ⟨xa,xb,u⟩ := (out x).mp hx
    refine ⟨xa,xb,fun e => u e.symm,fun e => u ?_⟩
    change Q.Adj (f a) (f x); rw [eq]; exact e.symm
  have sy : Y.card = P.degree a := card_neighborFinset_eq_degree _ _
  have bound := deg a
  have sx : X.card = 16 - Y.card := by
    have na : a ∉ insert b Y := by simp [ne,Y]
    have nb : b ∉ Y := by simpa [Y] using ab
    unfold X
    rw [card_sdiff_of_subset (subset_univ _),card_insert_of_notMem na,card_insert_of_notMem nb,card_univ]
    simp
  have hy : ∀ x ∈ Y, x ∉ X ∧ x ≠ a ∧ x ≠ b ∧ P.Adj a x := by
    intro x hx
    have e := (P.mem_neighborFinset a x).mp hx
    exact ⟨fun h => ((out x).mp h).2.2 e,e.ne.symm,fun t => ab (t ▸ e),e⟩
  have h0 : Has P X 0 L0 := ⟨0,by simp [L0],fun _ => a,by constructor <;> simp⟩
  have h1 := step ctx t0 (by omega) h0
  have h2 := step ctx t1 (by omega) h1
  have h3 := step ctx t2 (by omega) h2
  have h4 := step ctx t3 (by omega) h3
  have h5 := step ctx t4 (by omega) h4
  have h6 := step ctx t5 (by omega) h5
  have h7 := step ctx t6 (by omega) h6
  have h8 := step ctx t7 (by omega) h7
  have h9 := step ctx t8 (by omega) h8
  have h10 := step ctx t9 (by omega) h9
  by_cases e : X.card = 10
  · obtain ⟨m,mem,g,h⟩ := h10
    exact finish ctx h (done10 _ mem) (by decide) Y (by omega) hy
  have h11 := step ctx t10 (by omega) h10
  by_cases d : X.card = 11
  · obtain ⟨m,mem,g,h⟩ := h11
    exact finish ctx h (done11 _ mem) (by decide) Y (by omega) hy
  obtain ⟨m,mem,_⟩ := step ctx t11 (by omega) h11
  simp [L12] at mem
