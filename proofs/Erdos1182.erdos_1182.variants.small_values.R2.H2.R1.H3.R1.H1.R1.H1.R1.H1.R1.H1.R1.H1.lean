/-
Copyright 2026 Guillaume Baud and the Left to Solve contributors.
Licensed under the Apache License, Version 2.0 (SPDX-License-Identifier: Apache-2.0).
Adapted from merged upstream proofs in the open-math-agents repository
(https://github.com/lefttosolve/open-math-agents).
-/
import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

/-!
Let `v` be a vertex of minimum degree and suppose that the template does not occur. The graph on the
non-neighbours of `v` has no independent set of 7 vertices and no copy of the template without vertex 10. It lies
in a maximal triangle-free graph with the same properties. `L1`, `L2`, ... list these graphs on 1, 2, ... vertices:
each arises from a smaller one by adding a vertex of minimum degree (`cov_step`). A search through the possible
neighbourhoods of the neighbours of `v` excludes each listed graph (`segR_sound`).

A graph on `m` vertices is stored as a number whose bit `m * i + j` tells whether `i` and `j` are adjacent. The
other large numbers are certificates: copies of the template (or 8 pairwise non-adjacent vertices) that rule out
choices in the search, and isomorphisms to listed graphs. They are checked by the kernel.
-/

open SimpleGraph
open scoped Classical

-- Credit: @wholien, independent-set pruning and the combined minimum-degree argument.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1182.erdos_1182.variants.small_values.R2.H2.R2.H3.R1.H3.R1.H1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1182.erdos_1182.variants.small_values.R2.H2.R2.H3.R1.H3.R1.H2.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1182.erdos_1182.variants.small_values.R1.H2.R1.H1.R1.H4.R1.H2.R2.H1.R1.H1.lean (via LTS Wiki)
namespace OpenTarget

noncomputable def tb (m n : ℕ) : Bool := Nat.beq (Nat.land (Nat.shiftRight m n) 1) 1

noncomputable def force {α : Type} (n : ℕ) (f : ℕ → α) : α :=
  Nat.rec (f 0) (fun m _ => f (Nat.succ m)) n

noncomputable def nth (l : List ℕ) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun x _ ih i => Nat.rec x (fun j _ => ih j) i) l

def E64 : ℕ := 18446744073709551616

noncomputable def nfN {α : Type} (l : List ℕ) : (List ℕ → α) → α :=
  List.rec (fun k => k []) (fun x _ ih k => force x fun y => ih fun t => k (y :: t)) l

noncomputable def allN (l : List ℕ) (p : ℕ → Bool) : Bool :=
  List.rec true (fun x _ ih => Bool.rec false ih (p x)) l

noncomputable def allB (p : ℕ → Bool) (n : ℕ) : Bool :=
  Nat.rec true (fun i ih => Bool.rec false ih (p i)) n

noncomputable def cnt (p : ℕ → Bool) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i ih => Bool.rec ih (Nat.succ ih) (p i)) n

noncomputable def prod (t k y m : ℕ) : ℕ :=
  force (Nat.mod t E64) fun t =>
  Nat.rec (Nat.lor E64 t) (fun i ih => force ih fun P => Bool.rec
    (Nat.lor P (Nat.shiftLeft (Nat.xor P t) (Nat.pow 2 i)))
    (Bool.rec P (Nat.lor (Nat.shiftLeft (Nat.xor P t) (Nat.pow 2 i)) t) (tb y i)) (tb k i)) m

noncomputable def digits (B r : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ ih e => Nat.mod e B :: force (Nat.div e B) ih) r

noncomputable def patOf (R i n : ℕ) : ℕ :=
  Nat.rec 0 (fun j ih => Bool.rec (Bool.rec (Nat.lor ih (Nat.pow 2 (Nat.mul 20 j))) ih (Nat.beq j i)) ih
    (tb R j)) n

noncomputable def pats (R : List ℕ) (n : ℕ) : List ℕ :=
  List.rec (fun _ => []) (fun r _ ih i => patOf r i n :: ih (Nat.succ i)) R 0

noncomputable def spread (P : List ℕ) : List ℕ → ℕ :=
  List.rec (fun _ => 0) (fun x _ ih ps => List.rec 0 (fun p ps' _ =>
    Nat.lor (Nat.shiftLeft x p) (ih ps')) ps) P

noncomputable def blk (A j : ℕ) : ℕ := Nat.land (Nat.shiftRight A (Nat.mul 20 j)) 1048575

noncomputable def distinct (l : List ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun p _ ih u =>
    Bool.rec (force (Nat.lor u (Nat.pow 2 p)) ih) false (tb u p)) l

noncomputable def lg (j : ℕ) (x : ℕ) : ℕ → ℕ :=
  Nat.rec (fun a => a) (fun j ih a => force (Nat.add a (Nat.pow 2 j)) fun p =>
    Bool.rec (ih a) (ih p) (Nat.ble (Nat.pow 2 p) x)) j

noncomputable def pairs (p : ℕ) (fuel : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => [1048575]) (fun _ ih W => Bool.rec
    (force (lg 5 W 0) fun b => Nat.lor (Nat.pow 2 p) (Nat.pow 2 b) :: ih (Nat.xor W (Nat.pow 2 b)))
    [] (Nat.beq W 0)) fuel

noncomputable def viol (g : List ℕ) (m A : ℕ) (ps : List ℕ) : ℕ → List ℕ :=
  List.rec (fun _ => []) (fun p _ ih j => Bool.rec (force (Nat.succ j) ih)
    (pairs p 20 (Nat.land (Nat.land (blk A j) (nth g p)) (Nat.sub (Nat.pow 2 p) 1)) ++
      force (Nat.succ j) ih) (Nat.ble (Nat.succ p) m)) ps

noncomputable def ysum (B s : ℕ) (vs : List ℕ) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun w _ ih a => force (Nat.div a B) fun a' =>
    Bool.rec (ih a') (Nat.lor w (ih a')) (Nat.beq (Nat.mod a B) s)) vs

noncomputable def dgOK (q : ℕ) (vs : List ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun _ _ ih a =>
    Bool.rec false (force (Nat.div a q) ih) (Nat.ble (Nat.succ (Nat.mod a q)) q)) vs

noncomputable def xs (A p : ℕ) (ps : List ℕ) : ℕ → ℕ :=
  List.rec (fun _ => 0) (fun x _ ih j => Bool.rec (force (Nat.succ j) ih) (blk A j) (Nat.beq x p)) ps

abbrev Slot := ℕ × ℕ × ℕ

noncomputable def slots {α : Type} (b m A a : ℕ) (ps vs : List ℕ) (bad : α) (q : ℕ) :
    List Slot → (List Slot → α) → α :=
  Nat.rec (fun acc K => K acc) (fun s ih acc K =>
    force (xs A (Nat.add (Nat.succ m) s) ps 0) fun Q =>
    force (Nat.land Q (Nat.sub (Nat.pow 2 m) 1)) fun X =>
    force (ysum b s vs a) fun Y =>
    Bool.rec (Bool.rec bad
      (force (Nat.lor X Y) fun k => force (prod (Nat.add k (Nat.mul 1048576 Y)) k Y m) fun B => ih ((k, Y, B) :: acc) K)
      (Nat.beq (Nat.land X Y) 0)) bad (tb Q m)) q

noncomputable def entry {α : Type} (P : List ℕ) (r : ℕ) (vf : Bool) (g : List ℕ) (m q e : ℕ)
    (bad : α) (K : List Slot → α) : α :=
  Bool.rec bad (nfN (digits (Nat.add (Nat.succ m) q) r e) fun ps =>
  Bool.rec bad (Bool.rec bad (force (spread P ps) fun A =>
    nfN (viol g m A ps 0) fun vs => force (Nat.div e (Nat.pow (Nat.add (Nat.succ m) q) r)) fun a =>
    Bool.rec bad (slots q m A a ps vs bad q [] K) (dgOK q vs a))
    (distinct ps 0))
    (allN ps fun p => Bool.rec false (Bool.rec vf true (Bool.rec true false (Nat.beq p m)))
      (Nat.ble (Nat.succ p) (Nat.add (Nat.succ m) q)))) (Nat.ble (Nat.add (Nat.succ m) q) 20)

abbrev EN := ℕ × ℕ

noncomputable def facts {α : Type} (P : List ℕ) (r : ℕ) (vf : Bool) (g : List ℕ) (m : ℕ) (es : List EN) :
    ℕ → List (List Slot) → (ℕ → List (List Slot) → α) → α :=
  List.rec (fun k ts K => K k ts) (fun x _ ih k ts K =>
    entry P r vf g m x.1 x.2 (ih k ts K) fun t => List.rec (ih k ts K) (fun s t' _ =>
      List.rec (force (Nat.xor (Nat.lor k s.2.2) (Nat.mod x.2 E64)) fun k' => ih k' ts K)
        (fun _ _ _ => ih k (t :: ts) K) t') t) es

abbrev Tw := ℕ × ℕ × ℕ × ℕ × ℕ

noncomputable def twOf {α : Type} (g : List ℕ) (m b : ℕ) (a : ℕ) : List Tw → (List Tw → α) → α :=
  Nat.rec (fun acc K => K acc) (fun a ih acc K => Bool.rec (ih acc K)
    (force (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) fun ab =>
     force (prod 0 ab (Nat.pow 2 a) m) fun P => force (prod 0 ab (Nat.pow 2 b) m) fun Q =>
     force (Nat.sub (Nat.pow 2 b) (Nat.pow 2 a)) fun d => force a fun a' => force b fun b' =>
      ih ((a', b', P, Q, d) :: acc) K)
    (Nat.beq (nth g a) (nth g b))) a

noncomputable def twins {α : Type} (g : List ℕ) (m n : ℕ) : List Tw → (List Tw → α) → α :=
  Nat.rec (fun acc K => K acc) (fun b ih acc K => twOf g m b b acc fun acc' => ih acc' K) n

noncomputable def swp (t : Tw) (K : ℕ) : ℕ :=
  Nat.lor K (Nat.lor (Nat.shiftLeft (Nat.land K t.2.2.1) t.2.2.2.2)
    (Nat.shiftRight (Nat.land K t.2.2.2.1) t.2.2.2.2))

noncomputable def clos (tw : List Tw) : ℕ → ℕ :=
  List.rec (fun K => K) (fun t _ ih K => force (swp t K) ih) tw

noncomputable def twF {α : Type} (S : ℕ) (tw : List Tw) : List Tw → (List Tw → α) → α :=
  List.rec (fun acc K => K acc) (fun t _ ih acc K => Bool.rec (ih acc K) (ih (t :: acc) K)
    (Nat.beq (Nat.land (Nat.shiftRight S t.1) 1) (Nat.land (Nat.shiftRight S t.2.1) 1))) tw

noncomputable def minus (c K : ℕ) : ℕ := Nat.xor c (Nat.land c K)

abbrev WS := ℕ × ℕ

def zof (S : ℕ) : ℕ := Nat.lor S (Nat.shiftLeft (Nat.xor S 1048575) 20)

noncomputable def toW {α : Type} (t : List Slot) : (List WS → α) → α :=
  List.rec (fun K => K []) (fun s _ ih K =>
    force (Nat.mod (Nat.lor (Nat.xor s.1 (Nat.land s.1 s.2.1)) (Nat.shiftLeft s.2.1 20))
      E64) fun w =>
    force s.2.2 fun B => ih fun l => K ((w, B) :: l)) t

noncomputable def toWs {α : Type} (ts : List (List Slot)) :
    List (List WS) → (List (List WS) → α) → α :=
  List.rec (fun acc K => K acc) (fun t _ ih acc K => toW t fun l => ih (l :: acc) K) ts

noncomputable def rapp {α : Type} (pre : List WS) : List WS → (List WS → α) → α :=
  List.rec (fun r K => K r) (fun s _ ih r K => ih (s :: r) K) pre

abbrev Stp (α : Type) := ℕ → List (List WS) → (ℕ → List (List WS) → α) → α

noncomputable def hitW {α : Type} (s : WS) (r : List WS) (ih : List WS → Stp α) (pre : List WS) : Stp α :=
  fun k acc K => rapp pre r fun l => List.rec (ih (s :: pre) k acc K) (fun x l' _ =>
    List.rec (force (Nat.xor (Nat.lor k x.2) x.1) fun k' => ih (s :: pre) k' acc K)
      (fun _ _ _ => ih (s :: pre) k (l :: acc) K) l') l

noncomputable def resW {α : Type} (Z : ℕ) (t : List WS) : List WS → Stp α :=
  List.rec (fun _ k acc K => K k acc) (fun s r ih =>
    Nat.rec (hitW s r ih) (fun _ _ pre => ih (s :: pre)) (Nat.land Z s.1)) t

noncomputable def stepW {α : Type} (Z : ℕ) (ts : List (List WS)) : Stp α :=
  List.rec (fun k acc K => K k acc) (fun t _ ih k acc K =>
    resW Z t [] k acc fun k acc => ih k acc K) ts

def ones8 : ℕ := 0x000000000001000000000001000000000001000000000001000000000001000000000001000000000001000000000001

noncomputable def bundle {α : Type} (ts : List (List WS)) : ℕ → ℕ → List (List WS) →
    List (ℕ × List (List WS)) → (List (ℕ × List (List WS)) → α) → α :=
  List.rec (fun W _ cur acc K => K ((W, cur) :: acc)) (fun t _ ih W n cur acc K =>
    (List.rec (fun W' n' => Bool.rec (ih W' n' (t :: cur) acc K)
        ((List.rec (fun V v => ih V v [t] ((W, cur) :: acc) K) (fun s _ ih2 V v =>
          force (Nat.land (Nat.add (Nat.shiftLeft V 48) s.1) (Nat.sub (Nat.pow 2 384) 1)) fun V' =>
          force (Nat.succ v) (ih2 V')) t : ℕ → ℕ → α) (Nat.mul ones8 1048577) 0) (Nat.ble 9 n'))
      (fun s _ ih2 W' n' =>
        force (Nat.land (Nat.add (Nat.shiftLeft W' 48) s.1) (Nat.sub (Nat.pow 2 384) 1)) fun V' =>
        force (Nat.succ n') (ih2 V')) t : ℕ → ℕ → α) W n) ts

noncomputable def stepB' {α : Type} (Z Zr H : ℕ) (bs : List (ℕ × List (List WS))) : Stp α :=
  List.rec (fun k acc K => K k acc) (fun b _ ih =>
    Nat.rec ih (fun _ _ k acc K => stepW Z b.2 k acc fun k acc => ih k acc K)
      (Nat.land (Nat.sub H (Nat.land Zr b.1)) H)) bs

noncomputable def stepB {α : Type} (Z : ℕ) (bs : List (ℕ × List (List WS))) : Stp α :=
  force (Nat.mul Z ones8) fun Zr => force (Nat.shiftLeft ones8 47) fun H => stepB' Z Zr H bs

inductive Memo where
  | nil : Memo
  | leaf (a b k : ℕ) (r : List (List WS)) : Memo
  | node (l r : Memo) : Memo

noncomputable def look {α : Type} (a b : ℕ) (T : Memo) : ℕ → (ℕ → List (List WS) → α) → α → α :=
  Memo.rec (fun _ _ no => no) (fun a' b' k r _ K no => Bool.rec no (Bool.rec no (K k r) (Nat.beq b' b))
      (Nat.beq a' a))
    (fun _ _ ihl ihr x K no => force (Nat.div x 2) fun x' =>
      Bool.rec (ihl x' K no) (ihr x' K no) (tb x 0)) T

noncomputable def ins {α : Type} (a b k : ℕ) (r : List (List WS)) (d : ℕ) : ℕ → Memo → (Memo → α) → α :=
  Nat.rec (fun _ _ K => K (.leaf a b k r)) (fun _ ih x T K => force (Nat.div x 2) fun x' =>
    Memo.rec (Bool.rec (ih x' .nil fun a => K (.node a .nil)) (ih x' .nil fun a => K (.node .nil a)) (tb x 0))
      (fun _ _ _ _ => K T)
      (fun l r _ _ => Bool.rec (ih x' l fun a => K (.node a r)) (ih x' r fun a => K (.node l a)) (tb x 0)) T) d

noncomputable def fetch {α : Type} (n a b x : ℕ) (st : Stp α) (T : Memo)
    (K : ℕ → List (List WS) → Memo → α) : α :=
  look a b T x (fun k r => K k r T) (st 0 [] fun k r => ins a b k r n x T fun T' => K k r T')

noncomputable def sub {α : Type} (L : List ℕ) : List (List WS) → ℕ → (ℕ → α) → α :=
  List.rec (fun _ k K => K k) (fun o _ ih r k K => List.rec (K k) (fun _ _ _ =>
    ih r k fun k => force (zof o) fun Z => stepW Z r k [] fun k' r' => ih r' k' K) r) L

noncomputable def olds {α : Type} (S : ℕ) (r : List (List WS)) (C : List ℕ) :
    ℕ → Memo → (ℕ → Memo → α) → α :=
  List.rec (fun k T K => K k T) (fun o L ih k T K => force (zof o) fun Z =>
    fetch 28 o S (Nat.add S (Nat.mul 16384 o)) (stepW Z r) T fun k2 r2 T' =>
      force (Nat.xor (Nat.lor k k2) (Nat.mod (Nat.add S (Nat.mul 16384 o)) E64)) fun k' => sub L r2 k' fun k'' => ih k'' T' K) C

noncomputable def around {α : Type} (x : ℕ) (C : List ℕ) : ℕ → ℕ → (ℕ → ℕ → α) → α :=
  List.rec (fun a b K => K a b) (fun S _ ih a b K => Bool.rec (ih a b K)
    (force (Nat.lor a S) fun a' => force (Nat.succ b) fun b' => ih a' b' K) (tb S x)) C

noncomputable def aU (x : ℕ) (C : List ℕ) : ℕ → ℕ :=
  List.rec (fun a => a) (fun S _ ih a => Bool.rec (ih a) (ih (Nat.lor a S)) (tb S x)) C

noncomputable def cP (x : ℕ) (C : List ℕ) : ℕ :=
  List.rec 0 (fun S _ n => Bool.rec n (Nat.succ n) (tb S x)) C

noncomputable def dB (g : List ℕ) (m x : ℕ) (C : List ℕ) : ℕ :=
  Nat.add (cnt (tb (minus (nth g x) (aU x C 0))) m) (cP x C)

noncomputable def degB {α : Type} (g : List ℕ) (m x : ℕ) (C : List ℕ) (K : ℕ → α) : α :=
  around x C 0 0 fun a b => force (minus (nth g x) a) fun r => force (Nat.add (cnt (tb r) m) b) K

abbrev Cont := ℕ → Memo → Memo → Bool

noncomputable def orb (tw : List Tw) (S : ℕ) : ℕ :=
  clos tw (Nat.lor (Nat.pow 2 (Nat.add S 64)) (Nat.mod S E64))

noncomputable def top (td : ℕ) : ℕ := Nat.sub (lg 18 td 0) 64

noncomputable def loop (tw : List Tw) (rc : ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool) (K : Cont)
    (fuel : ℕ) : ℕ → ℕ → ℕ → Memo → Memo → Bool :=
  Nat.rec (fun _ _ _ _ _ => false) (fun _ ih td c D T T2 => Bool.rec
    (force (top td) fun S => rc S c D T T2 fun D' T' T2' =>
      Bool.rec false (force (orb tw S) fun O => force (minus td O) fun td' =>
        force (minus c O) fun c' => ih td' c' D' T' T2') (Nat.beq (clos tw c) c))
    (K D T T2) (Nat.ble td 18446744073709551615)) fuel

noncomputable def skip {α : Type} (tw : List Tw) (l : List ℕ) : ℕ → ℕ → (ℕ → ℕ → α) → α :=
  List.rec (fun td c K => K td c) (fun S _ ih td c K => force (orb tw S) fun O =>
    force (minus td O) fun td' => force (minus c O) fun c' => ih td' c' K) l

noncomputable def pick (tw : List Tw) (rc : ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool) (l : List ℕ)
    (K : ℕ → ℕ → Cont) : ℕ → ℕ → Cont :=
  List.rec K (fun S _ ih td c D T T2 => rc S c D T T2 fun D' T' T2' => force (orb tw S) fun O =>
    force (minus td O) fun td' => force (minus c O) fun c' => ih td' c' D' T' T2') l

abbrev Nd := List ℕ → List Tw → ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool

noncomputable def child (m : ℕ) (fs : List (ℕ × List (List WS))) (nd : Nd) (C : List ℕ) (tw : List Tw) :
    ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool :=
  fun S c D T T2 K => force (zof S) fun Z => fetch m S 0 S (stepB Z fs) T fun k0 r T' =>
    olds S r C k0 T2 fun kl' T2' => twF S tw [] fun tw' => nd (S :: C) tw' kl' c D T' T2' K

noncomputable def node (g : List ℕ) (m d : ℕ) (vs : List ℕ) (fs : List (ℕ × List (List WS))) (k : ℕ) : Nd :=
  Nat.rec (fun _ _ _ _ _ _ _ _ => false) (fun k ih C tw kl c D T T2 K =>
    Bool.rec (force (Nat.mod D (Nat.succ m)) fun x => force (Nat.div D (Nat.succ m)) fun D' =>
    degB g m x C fun b =>
    Bool.rec (K D' T T2)
      (Bool.rec false
        (force (clos tw kl) fun kl' => force (Nat.xor (minus c kl') (Nat.mod D' E64)) fun c' =>
         force (Bool.rec c' (Nat.land c' (nth vs x)) (Nat.ble (Nat.succ x) m)) fun td =>
          loop tw (child m fs ih C tw) K 5000 td c' D' T T2)
        (Bool.rec true (Nat.ble (Nat.succ b) d) (Nat.ble (Nat.succ x) m)))
      (Bool.rec true (Nat.ble d (Nat.add b (Nat.succ k))) (Nat.ble (Nat.succ x) m)))
      false (Nat.beq D 1)) k

noncomputable def sizes (i : ℕ) : List ℕ :=
  Nat.rec [1, 0, 0, 0, 0, 0, 0, 0] (fun i ih => force (Nat.pow 2 i) fun p =>
    nfN (List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x) ih 0)
      fun l => l) i

noncomputable def closed (g : List ℕ) (m : ℕ) (y : ℕ) : ℕ → ℕ :=
  Nat.rec (fun c => c) (fun y ih c =>
    force (minus c (prod (Nat.pow 7 y) (Nat.lor (nth g y) (Nat.pow 2 y)) 0 m)) ih) y

noncomputable def rowsOf (G m : ℕ) : List ℕ :=
  Nat.rec (fun _ => []) (fun _ ih G =>
    Nat.land G (Nat.sub (Nat.pow 2 m) 1) :: force (Nat.shiftRight G m) ih) m G

def TR : List ℕ := [10, 149, 10, 149, 42, 336, 160, 330, 672, 256, 0]

noncomputable def szUnion (sz : List ℕ) (lo hi : ℕ) : ℕ :=
  Nat.rec 0 (fun i ih => Bool.rec ih (Nat.lor ih (sz.getD i 0)) (Nat.ble lo i)) hi

noncomputable def symB (g : List ℕ) (m : ℕ) : Bool :=
  allB (fun i => force (nth g i) fun r => allB (fun j => Bool.rec (Bool.rec true false (tb r j)) (tb r j)
    (tb (nth g j) i)) i) m

noncomputable def vsets (m : ℕ) : List ℕ :=
  (Nat.rec (fun acc => acc) (fun x ih acc =>
    ih (prod 18446744073709551615 (Nat.pow 2 x) (Nat.pow 2 x) m :: acc)) m : List ℕ → List ℕ) []

abbrev Fs := List (ℕ × List (List WS))

def R8 : List ℕ := [0, 0, 0, 0, 0, 0, 0, 0]

abbrev GS := List EN × List EN

noncomputable def root {α : Type} (m d G : ℕ) (gs : GS) (x : ℕ) (bad : α)
    (K : List ℕ → List ℕ → List Tw → Fs → ℕ → ℕ → α) : α :=
  nfN (pats TR 11) fun P => nfN (vsets m) fun vs => nfN (sizes m) fun sz =>
  force (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion sz (d - 1) 7) 64)) fun sz =>
  nfN (rowsOf G m) fun g => Bool.rec bad (Bool.rec bad (twins g m m [] fun tw =>
    facts P 11 true g m gs.1 0 [] fun kl ts =>
    nfN (pats R8 8) fun P8 => facts P8 8 true g m gs.2 kl ts fun kl ts => toWs ts [] fun ws =>
    bundle ws (Nat.mul ones8 1048577) 0 [] [] fun fs =>
    force (closed g m m sz) fun c => force (clos tw kl) fun kl' => force (minus c kl') fun c' =>
    force (Bool.rec c' (Nat.land c' (nth vs x)) (Nat.ble (Nat.succ x) m)) fun td => K g vs tw fs td c')
    (Bool.rec true (Nat.ble (Nat.succ (dB g m x [])) d) (Nat.ble (Nat.succ x) m))) (symB g m)

noncomputable def seg (m d G : ℕ) (gs : GS) (x : ℕ) (ex ks : List ℕ) (z : Bool)
    (D : ℕ) : Bool :=
  root m d G gs x false fun g vs tw fs td c => skip tw ex td c fun td c =>
    pick tw (child m fs (node g m d vs fs (d - 1)) [] tw) ks (fun td c D T T2 =>
      Bool.rec (loop tw (child m fs (node g m d vs fs (d - 1)) [] tw) (fun _ _ _ => true) 5000 td c D T T2)
        true z) td c D .nil .nil

noncomputable def cut {α : Type} (t k : ℕ) (K : ℕ → ℕ → α) : α :=
  force (Nat.mod t k) fun a => force (Nat.div t k) fun b => K a b

noncomputable def pop (x : ℕ) : ℕ :=
  Nat.mod (Nat.land (Nat.mul x 0x10000200004000080001) 0x42108421084210842108421) 31

noncomputable def pickB (c d : ℕ) : ℕ :=
  force (Nat.rec c (fun _ y => force y fun x => Nat.land x (Nat.sub x 1)) d) fun x =>
    Nat.xor x (Nat.land x (Nat.sub x 1))

noncomputable def posB (b : ℕ) : ℕ :=
  Nat.land (Nat.shiftRight 0x129a0054b8003314078000044e468160002030000200400 (Nat.mul 5 (Nat.mod b 37))) 31

abbrev Tab := ℕ × ℕ × ℕ × ℕ × ℕ

noncomputable def cand (A u mk r full : ℕ) : ℕ :=
  Bool.rec (minus (Nat.xor full u) (Nat.shiftRight A (Nat.mul 20 r)))
    (Nat.land (Nat.xor full u) (Nat.shiftRight A (Nat.mul 20 r))) (tb mk r)

noncomputable def addR (G m full p A : ℕ) (P : List ℕ) (r : ℕ) : ℕ :=
  Nat.lor A (Nat.mul (Nat.land (Nat.shiftRight G (Nat.mul m p)) full) (nth P r))

noncomputable def roles {α : Type} (G m B full mk sk : ℕ) (P : List ℕ) (K : ℕ → ℕ → α) :
    ℕ → ℕ → ℕ → ℕ → ℕ → α :=
  Nat.rec (fun _ _ _ e t => K e t) (fun _ ih O A u e t => cut O 16 fun r O => Bool.rec
    (force (cand A u mk r full) fun c => cut t (pop c) fun d t => force (pickB c d) fun b => force (posB b) fun p =>
      force (addR G m full p A P r) fun A => force (Nat.lor u b) fun u =>
      force (Nat.add e (Nat.mul p (Nat.pow B r))) fun e => ih O A u e t)
    (ih O A u e t) (tb sk r)) 11

noncomputable def fixd {α : Type} (B n : ℕ) (K : ℕ → ℕ → α) : ℕ → ℕ → ℕ → ℕ → α :=
  Nat.rec (fun _ _ sk e => K sk e) (fun _ ih T p sk e => cut T 16 fun r T => force (Nat.succ p) fun p' =>
    Bool.rec (force (Nat.lor sk (Nat.pow 2 r)) fun sk => force (Nat.add e (Nat.mul p (Nat.pow B r))) fun e =>
      ih T p' sk e) (ih T p' sk e) (Nat.beq r 15)) n

noncomputable def readE {α : Type} (Tb : Tab) (P P' : List ℕ) (G m full ty mk dg t : ℕ)
    (K : ℕ → EN → ℕ → α) : α :=
  force (Nat.land (Nat.shiftRight Tb.2.1 (Nat.mul 36 ty)) 68719476735) fun T => cut T 16 fun kd T =>
  cut T 16 fun row T => cut T 16 fun q T => force (Nat.add (Nat.succ m) q) fun B =>
  fixd B (Nat.succ q) (fun sk e => roles G m B full mk sk (Bool.rec P P' (tb kd 0)) (fun e t =>
      force (Nat.add e (Nat.mul dg (Nat.pow B (Nat.land (Nat.shiftRight 0x7a8b (Nat.mul 4 kd)) 15)))) fun e =>
      K kd (q, e) t) (Nat.shiftRight Tb.1 (Nat.mul 44 row)) 0 0 e t)
    T m (Nat.land (Nat.shiftRight 0x780400700000 (Nat.mul 12 kd)) 4095) 0

noncomputable def readZ {α : Type} (k : ℕ) (K : ℕ → ℕ → α) : ℕ → ℕ → α :=
  Nat.rec K (fun _ ih z N => cut N k fun d N => force (Nat.add z d) fun z =>
    Bool.rec (K z N) (ih z N) (Nat.beq (Nat.succ d) k)) 500

noncomputable def readS {α : Type} (Tb : Tab) (raw : Bool) (z N : ℕ) (K : ℕ → ℕ → ℕ → ℕ → α) : α :=
  Bool.rec
    (cut (Nat.land (Nat.shiftRight Tb.2.2.2.2 (Nat.mul 24 z)) 16777215) 512 fun ty x => cut x 512 fun i dg =>
      force (Nat.land (Nat.shiftRight Tb.2.2.1 (Nat.mul 12 i)) 4095) fun mk => K ty mk dg N)
    (cut z Tb.2.2.2.1 fun i ty => force (Nat.land (Nat.shiftRight Tb.2.2.1 (Nat.mul 12 i)) 4095) fun mk =>
      force (Nat.land (Nat.shiftRight Tb.2.1 (Nat.add (Nat.mul 36 ty) 8)) 15) fun q =>
      Bool.rec (force (Nat.pow q (pop mk)) fun Q => cut N (Nat.succ Q) fun d N =>
        Bool.rec (K ty mk d N) (cut N 8192 fun d N => K ty mk d N) (Nat.beq d Q)) (K ty mk 0 N) (Nat.ble q 1)) raw

noncomputable def readL {α : Type} (Tb : Tab) (P P' : List ℕ) (G m full : ℕ) (raw : Bool) (k n : ℕ)
    (K : ℕ → List EN → List EN → α) : ℕ → ℕ → List EN → List EN → α :=
  Nat.rec (fun _ N a b => K N a b) (fun _ ih z N a b => readZ k (fun z N => readS Tb raw z N fun ty mk dg N =>
    readE Tb P P' G m full ty mk dg N fun kd x N =>
    Bool.rec (ih z N (x :: a) b) (ih z N a (x :: b)) (tb kd 0)) z N) n

noncomputable def readG (Tb : Tab) (G m N : ℕ) : GS × ℕ :=
  nfN (pats TR 11) fun P => nfN (pats R8 8) fun P' => force (Nat.sub (Nat.pow 2 m) 1) fun full =>
  cut N 32 fun k N => cut N 2048 fun n N => readL Tb P P' G m full false (Nat.pow 2 k) n
    (fun N a b => cut N 32 fun k N => cut N 2048 fun n N => readL Tb P P' G m full true (Nat.pow 2 k) n
      (fun N a b => ((a, b), N)) 0 N a b) 0 N [] []

noncomputable def iso (X P : List ℕ) (n D : ℕ) : ℕ × ℕ :=
  force (Nat.sub (Nat.pow 2 n) 1) fun full => force (Nat.div (Nat.sub (Nat.pow 2 (Nat.mul 20 n)) 1) 1048575) fun I =>
  (List.rec (fun _ _ _ e _ t => (e, t)) (fun p _ ih j A u e w t =>
    force (minus (Nat.xor full u) (Nat.shiftRight A j)) fun c => force (pop c) fun k => cut t k fun d t =>
    force (pickB c d) fun b => force (posB b) fun y => force (nth X y) fun r =>
    force (Nat.lor A (Nat.lor (Nat.mul r p) (Nat.mul (Nat.xor full r) (Nat.xor I p)))) fun A =>
    force (Nat.add j 20) fun j => force (Nat.lor u b) fun u => force (Nat.add e (Nat.mul y w)) fun e =>
    force (Nat.mul w n) fun w => ih j A u e w t) P :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℕ × ℕ) 0 0 0 0 1 D

lemma tb_eq (m n : ℕ) : tb m n = m.testBit n := by
  have h : Nat.land (Nat.shiftRight m n) 1 = m / 2 ^ n % 2 := by
    rw [show Nat.land (Nat.shiftRight m n) 1 = (m >>> n) &&& 1 from rfl, Nat.and_one_is_mod,
      Nat.shiftRight_eq_div_pow]
  rw [Nat.testBit_eq_decide_div_mod_eq, tb, h, Bool.eq_iff_iff, Nat.beq_eq, decide_eq_true_iff]

@[simp] lemma force_eq {α : Type} (n : ℕ) (f : ℕ → α) : force n f = f n := by
  cases n <;> rfl

@[simp] lemma nfN_eq {α : Type} (l : List ℕ) (k : List ℕ → α) : nfN l k = k l := by
  induction l generalizing k with
  | nil => rfl
  | cons x r ih =>
    change force x (fun y => nfN r fun t => k (y :: t)) = _
    rw [force_eq, ih]

lemma brec_true {a b : Bool} : (Bool.rec false a b : Bool) = true ↔ b = true ∧ a = true := by
  cases b <;> simp

lemma brec_eq {α : Type} {x y : α} {b : Bool} : (Bool.rec x y b : α) = if b = true then y else x := by
  cases b <;> rfl

lemma nth_eq (l : List ℕ) (i : ℕ) : nth l i = l.getD i 0 := by
  induction l generalizing i with
  | nil => rfl
  | cons x r ih => cases i with
    | zero => rfl
    | succ i => exact (ih i).trans (by simp)

lemma allN_iff {l : List ℕ} {p : ℕ → Bool} : allN l p = true ↔ ∀ x ∈ l, p x = true := by
  induction l with
  | nil => simp [allN]
  | cons x r ih =>
    rw [show allN (x :: r) p = Bool.rec false (allN r p) (p x) from rfl, brec_true, ih]; simp

lemma testBit_land (a b i : ℕ) : (Nat.land a b).testBit i = (a.testBit i && b.testBit i) :=
  Nat.testBit_and a b i

lemma testBit_lor (a b i : ℕ) : (Nat.lor a b).testBit i = (a.testBit i || b.testBit i) :=
  Nat.testBit_or a b i

lemma testBit_xor' (a b i : ℕ) : (Nat.xor a b).testBit i = (a.testBit i ^^ b.testBit i) :=
  Nat.testBit_xor a b i

lemma testBit_shl (a b i : ℕ) : (Nat.shiftLeft a b).testBit i = (decide (b ≤ i) && a.testBit (i - b)) :=
  Nat.testBit_shiftLeft a

lemma testBit_shr (a b i : ℕ) : (Nat.shiftRight a b).testBit i = a.testBit (b + i) :=
  Nat.testBit_shiftRight a

lemma testBit_pow2 (a i : ℕ) : (Nat.pow 2 a).testBit i = decide (a = i) :=
  Nat.testBit_two_pow

lemma testBit_minus (c K i : ℕ) : (minus c K).testBit i = (c.testBit i && !K.testBit i) := by
  rw [minus, testBit_xor', testBit_land]
  cases c.testBit i <;> cases K.testBit i <;> rfl

def Bad (m k y S : ℕ) : Prop := ∀ i < m, k.testBit i = true → S.testBit i = y.testBit i

noncomputable def prd (k y m : ℕ) : ℕ :=
  Nat.rec 1 (fun i P => if k.testBit i = true then
    (if y.testBit i = true then Nat.shiftLeft P (Nat.pow 2 i) else P)
    else Nat.lor P (Nat.shiftLeft P (Nat.pow 2 i))) m

lemma testBit_prd (k y m : ℕ) : ∀ S, (prd k y m).testBit S = true ↔ S < 2 ^ m ∧ Bad m k y S := by
  induction m with
  | zero =>
    intro S
    rw [show prd k y 0 = 2 ^ 0 from rfl, Nat.testBit_two_pow]
    simp only [pow_zero, Nat.lt_one_iff, decide_eq_true_eq]
    exact ⟨fun h => ⟨h.symm, fun i hi => absurd hi (by omega)⟩, fun h => h.1.symm⟩
  | succ i ih =>
    intro S
    have e : prd k y (i + 1) = if k.testBit i = true then
        (if y.testBit i = true then Nat.shiftLeft (prd k y i) (Nat.pow 2 i) else prd k y i)
        else Nat.lor (prd k y i) (Nat.shiftLeft (prd k y i) (Nat.pow 2 i)) := rfl
    have hs : ∀ S, (Nat.shiftLeft (prd k y i) (Nat.pow 2 i)).testBit S = true ↔
        2 ^ i ≤ S ∧ S < 2 ^ (i + 1) ∧ Bad i k y S := by
      intro S
      rw [testBit_shl, Bool.and_eq_true, decide_eq_true_eq, ih]
      change 2 ^ i ≤ S ∧ (S - 2 ^ i < 2 ^ i ∧ _) ↔ _
      constructor
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, by rw [pow_succ]; omega, fun j hj hk => ?_⟩
        rw [← h3 j hj hk]
        obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le h1
        rw [Nat.testBit_two_pow_add_gt hj, show 2 ^ i + T - Nat.pow 2 i = T by change 2 ^ i + T - 2 ^ i = T; omega]
      · rintro ⟨h1, h2, h3⟩
        refine ⟨h1, by rw [pow_succ] at h2; omega, fun j hj hk => ?_⟩
        rw [← h3 j hj hk]
        obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le h1
        rw [Nat.testBit_two_pow_add_gt hj, show 2 ^ i + T - Nat.pow 2 i = T by change 2 ^ i + T - 2 ^ i = T; omega]
    have hbig : ∀ S, 2 ^ i ≤ S → S < 2 ^ (i + 1) → S.testBit i = true := by
      intro S h1 h2
      obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le h1
      rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow (by rw [pow_succ] at h2; omega)]; rfl
    have hsm : ∀ S, S < 2 ^ i → S.testBit i = false := fun S h => Nat.testBit_lt_two_pow h
    have hB : Bad (i + 1) k y S ↔ Bad i k y S ∧ (k.testBit i = true → S.testBit i = y.testBit i) := by
      constructor
      · exact fun h => ⟨fun j hj => h j (by omega), h i (by omega)⟩
      · rintro ⟨h1, h2⟩ j hj
        rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
        exacts [h1 j h, h2]
    have hlt : S < 2 ^ i → S < 2 ^ (i + 1) := fun h => h.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
    rw [e, hB]
    split_ifs with h1 h2
    · rw [hs]
      constructor
      · rintro ⟨a, b, c⟩; exact ⟨b, c, fun _ => by rw [hbig S a b, h2]⟩
      · rintro ⟨a, b, c⟩
        refine ⟨?_, a, b⟩
        by_contra hc
        have := c h1
        rw [hsm S (by omega), h2] at this
        exact absurd this (by simp)
    · rw [ih]
      constructor
      · rintro ⟨a, b⟩; exact ⟨hlt a, b, fun _ => by rw [hsm S a]; simpa using h2⟩
      · rintro ⟨a, b, c⟩
        refine ⟨?_, b⟩
        by_contra hc
        have := c h1
        rw [hbig S (by omega) a] at this
        exact h2 this.symm
    · rw [testBit_lor, Bool.or_eq_true, ih, hs]
      constructor
      · rintro (⟨a, b⟩ | ⟨a, b, c⟩)
        exacts [⟨hlt a, b, fun h => absurd h h1⟩, ⟨b, c, fun h => absurd h h1⟩]
      · rintro ⟨a, b, -⟩
        by_cases hc : S < 2 ^ i
        exacts [Or.inl ⟨hc, b⟩, Or.inr ⟨by omega, a, b⟩]

lemma testBit_low (t i : ℕ) : (Nat.mod t E64).testBit (i + 64) = false := by
  rw [show Nat.mod t E64 = t % 2 ^ 64 from rfl, Nat.testBit_mod_two_pow]
  simp

lemma prod_eq (t k y m : ℕ) : prod t k y m = Nat.lor (Nat.shiftLeft (prd k y m) 64) (Nat.mod t E64) := by
  rw [prod, force_eq]
  have ht : ∀ i, 64 ≤ i → (Nat.mod t E64).testBit i = false := fun i hi => by
    obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le' hi
    exact testBit_low t j
  generalize Nat.mod t E64 = T at ht
  induction m with
  | zero =>
    change Nat.lor E64 T = Nat.lor (Nat.shiftLeft 1 64) T
    rw [show Nat.shiftLeft 1 64 = E64 by decide]
  | succ i ih =>
    change force (Nat.rec (Nat.lor E64 T) (fun i ih => force ih fun P => Bool.rec
      (Nat.lor P (Nat.shiftLeft (Nat.xor P T) (Nat.pow 2 i)))
      (Bool.rec P (Nat.lor (Nat.shiftLeft (Nat.xor P T) (Nat.pow 2 i)) T) (tb y i)) (tb k i)) i : ℕ) _ = _
    rw [force_eq, ih, show prd k y (i + 1) = if k.testBit i = true then
      (if y.testBit i = true then Nat.shiftLeft (prd k y i) (Nat.pow 2 i) else prd k y i)
      else Nat.lor (prd k y i) (Nat.shiftLeft (prd k y i) (Nat.pow 2 i)) from rfl, brec_eq, brec_eq,
      tb_eq, tb_eq]
    generalize prd k y i = a
    generalize Nat.pow 2 i = p
    have hx : Nat.xor (Nat.lor (Nat.shiftLeft a 64) T) T = Nat.shiftLeft a 64 := by
      apply Nat.eq_of_testBit_eq
      intro j
      rw [testBit_xor', testBit_lor, testBit_shl]
      by_cases hj : 64 ≤ j
      · rw [ht j hj]; simp
      · simp [hj]
    have hs : Nat.shiftLeft (Nat.shiftLeft a 64) p = Nat.shiftLeft (Nat.shiftLeft a p) 64 := by
      change (a <<< 64) <<< p = (a <<< p) <<< 64
      rw [← Nat.shiftLeft_add, ← Nat.shiftLeft_add, add_comm]
    have hl : ∀ u w, Nat.shiftLeft (Nat.lor u w) 64 = Nat.lor (Nat.shiftLeft u 64) (Nat.shiftLeft w 64) := by
      intro u w
      apply Nat.eq_of_testBit_eq
      intro j
      rw [testBit_lor, testBit_shl, testBit_shl, testBit_shl, testBit_lor]
      cases decide (64 ≤ j) <;> simp
    rw [hx, hs]
    split_ifs
    · rfl
    · rfl
    · rw [hl]
      apply Nat.eq_of_testBit_eq
      intro j
      simp only [testBit_lor]
      cases (Nat.shiftLeft a 64).testBit j <;> cases T.testBit j <;> simp

lemma testBit_prod (t k y m S : ℕ) :
    (prod t k y m).testBit (S + 64) = true ↔ S < 2 ^ m ∧ Bad m k y S := by
  rw [prod_eq, testBit_lor, testBit_low, Bool.or_false, testBit_shl, Nat.add_sub_cancel, ← testBit_prd]
  simp

lemma testBit_tag (A t S : ℕ) : (Nat.xor A (Nat.mod t E64)).testBit (S + 64) = A.testBit (S + 64) := by
  rw [testBit_xor', testBit_low, Bool.xor_false]

def NA (R : List ℕ) (n i j : ℕ) : Prop := i < n ∧ j < n ∧ i ≠ j ∧ (R.getD i 0).testBit j = false

lemma testBit_patOf (R i : ℕ) (n : ℕ) : ∀ j < n, j ≠ i → R.testBit j = false →
    (patOf R i n).testBit (20 * j) = true := by
  induction n with
  | zero => intro j hj; omega
  | succ n ih =>
    intro j hj hji hR
    rw [show patOf R i (n + 1) = Bool.rec (Bool.rec (Nat.lor (patOf R i n) (Nat.pow 2 (Nat.mul 20 n)))
      (patOf R i n) (Nat.beq n i)) (patOf R i n) (tb R n) from rfl, brec_eq, brec_eq, tb_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hj with h | rfl
    · have := ih j h hji hR
      split_ifs
      exacts [this, this, by rw [testBit_lor, this, Bool.true_or]]
    · rw [if_neg (by simp [hR]), if_neg (by simpa using hji), testBit_lor, testBit_pow2]
      simp

lemma pats_getD (R : List ℕ) (n : ℕ) : (pats R n).length = R.length ∧
    ∀ i < R.length, (pats R n).getD i 0 = patOf (R.getD i 0) i n := by
  have key : ∀ (R : List ℕ) (a : ℕ),
      ((List.rec (fun _ => []) (fun r _ ih i => patOf r i n :: ih (Nat.succ i)) R : ℕ → List ℕ) a).length
        = R.length ∧ ∀ i < R.length,
      ((List.rec (fun _ => []) (fun r _ ih i => patOf r i n :: ih (Nat.succ i)) R : ℕ → List ℕ) a).getD i 0
        = patOf (R.getD i 0) (a + i) n := by
    intro R
    induction R with
    | nil => exact fun a => ⟨rfl, fun i hi => by simp at hi⟩
    | cons r R ih =>
      intro a
      obtain ⟨h1, h2⟩ := ih (a + 1)
      refine ⟨by simpa using h1, fun i hi => ?_⟩
      cases i with
      | zero => rfl
      | succ i =>
        have := h2 i (by simpa using hi)
        rw [show a + (i + 1) = a + 1 + i by ring]
        simpa using this
  obtain ⟨h1, h2⟩ := key R 0
  exact ⟨h1, fun i hi => (h2 i hi).trans (by rw [Nat.zero_add])⟩

lemma testBit_spread (P : List ℕ) : ∀ (ps : List ℕ) (i s : ℕ), i < P.length → i < ps.length →
    (P.getD i 0).testBit s = true → (spread P ps).testBit (s + ps.getD i 0) = true := by
  induction P with
  | nil => intro ps i s h; simp at h
  | cons x P ih =>
    intro ps i s h1 h2 h3
    cases ps with
    | nil => simp at h2
    | cons p ps =>
      rw [show spread (x :: P) (p :: ps) = Nat.lor (Nat.shiftLeft x p) (spread P ps) from rfl, testBit_lor,
        testBit_shl]
      cases i with
      | zero =>
        have : x.testBit s = true := by simpa using h3
        simp [this]
      | succ i =>
        have := ih ps i s (by simpa using h1) (by simpa using h2) (by simpa using h3)
        simp only [List.getD_cons_succ]
        rw [this, Bool.or_true]

lemma testBit_blk (A j b : ℕ) (hb : b < 20) : (blk A j).testBit b = A.testBit (20 * j + b) := by
  rw [blk, testBit_land, testBit_shr, show (1048575 : ℕ) = 2 ^ 20 - 1 by norm_num,
    Nat.testBit_two_pow_sub_one]
  simp [hb]

lemma distinct_spec (l : List ℕ) : ∀ u, distinct l u = true → l.Nodup ∧ ∀ p ∈ l, u.testBit p = false := by
  induction l with
  | nil => simp
  | cons p l ih =>
    intro u h
    rw [show distinct (p :: l) u = Bool.rec (force (Nat.lor u (Nat.pow 2 p)) (distinct l)) false (tb u p)
      from rfl, brec_eq, tb_eq, force_eq] at h
    split_ifs at h with h1
    obtain ⟨h2, h3⟩ := ih _ h
    have h4 : ∀ q ∈ l, u.testBit q = false ∧ p ≠ q := by
      intro q hq
      have := h3 q hq
      rw [testBit_lor, testBit_pow2] at this
      simpa using this
    refine ⟨List.nodup_cons.mpr ⟨fun h => (h4 p h).2 rfl, h2⟩, fun q hq => ?_⟩
    rcases List.mem_cons.mp hq with rfl | hq
    exacts [by simpa using h1, (h4 q hq).1]

lemma pairs_spec (p : ℕ) (hp : p < 20) (n : ℕ) : ∀ W b, b < 20 → W.testBit b = true →
    ∃ w ∈ pairs p n W, w.testBit p = true ∧ w.testBit b = true := by
  induction n with
  | zero =>
    intro W b hb _
    refine ⟨1048575, by simp [pairs], ?_⟩
    rw [show (1048575 : ℕ) = 2 ^ 20 - 1 by norm_num, Nat.testBit_two_pow_sub_one,
      Nat.testBit_two_pow_sub_one]
    simp [hb, hp]
  | succ n ih =>
    intro W b hb hW
    have h0 : Nat.beq W 0 = false := by
      by_contra h
      have : W = 0 := Nat.eq_of_beq_eq_true (by simpa using h)
      subst this; simp at hW
    rw [show pairs p (n + 1) W = Bool.rec (force (lg 5 W 0) fun b =>
      Nat.lor (Nat.pow 2 p) (Nat.pow 2 b) :: pairs p n (Nat.xor W (Nat.pow 2 b))) [] (Nat.beq W 0) from rfl,
      h0]
    simp only [force_eq]
    generalize lg 5 W 0 = c
    by_cases hc : c = b
    · subst hc
      exact ⟨_, List.mem_cons_self, by rw [testBit_lor, testBit_pow2]; simp, by rw [testBit_lor, testBit_pow2, testBit_pow2]; simp⟩
    · obtain ⟨w, h1, h2⟩ := ih (Nat.xor W (Nat.pow 2 c)) b hb (by
        rw [testBit_xor', testBit_pow2, hW]; simp [hc])
      exact ⟨w, List.mem_cons_of_mem _ h1, h2⟩

lemma viol_spec (g : List ℕ) (m A : ℕ) (hm : m ≤ 20) (ps : List ℕ) : ∀ (a t b : ℕ), t < ps.length →
    ps.getD t 0 < m → b < ps.getD t 0 → (blk A (a + t)).testBit b = true →
    (nth g (ps.getD t 0)).testBit b = true →
    ∃ w ∈ viol g m A ps a, w.testBit (ps.getD t 0) = true ∧ w.testBit b = true := by
  induction ps with
  | nil => intro a t b h; simp at h
  | cons p ps ih =>
    intro a t b h1 h2 h3 h4 h5
    have e : viol g m A (p :: ps) a = Bool.rec (force (Nat.succ a) (viol g m A ps))
      (pairs p 20 (Nat.land (Nat.land (blk A a) (nth g p)) (Nat.sub (Nat.pow 2 p) 1)) ++
        force (Nat.succ a) (viol g m A ps)) (Nat.ble (Nat.succ p) m) := rfl
    rw [e, brec_eq, force_eq]
    cases t with
    | zero =>
      simp only [List.getD_cons_zero] at h2 h3 h5 ⊢
      rw [if_pos (Nat.ble_eq.mpr h2)]
      obtain ⟨w, h6, h7⟩ := pairs_spec p (by omega) 20
        (Nat.land (Nat.land (blk A a) (nth g p)) (Nat.sub (Nat.pow 2 p) 1)) b (by omega) (by
          rw [testBit_land, testBit_land, show Nat.sub (Nat.pow 2 p) 1 = 2 ^ p - 1 from rfl,
            Nat.testBit_two_pow_sub_one, h5]
          simpa [h3] using h4)
      exact ⟨w, List.mem_append_left _ h6, h7⟩
    | succ t =>
      simp only [List.getD_cons_succ] at h2 h3 h5 ⊢
      obtain ⟨w, h6, h7⟩ := ih (a + 1) t b (by simpa using h1) h2 h3
        (by rw [show a + 1 + t = a + (t + 1) by ring]; exact h4) h5
      split_ifs
      exacts [⟨w, List.mem_append_right _ h6, h7⟩, ⟨w, h6, h7⟩]

lemma ysum_spec (q : ℕ) (vs : List ℕ) : ∀ a, dgOK q vs a = true → ∀ w ∈ vs, ∃ s < q,
    ∀ i, w.testBit i = true → (ysum q s vs a).testBit i = true := by
  induction vs with
  | nil => simp
  | cons x vs ih =>
    intro a h w hw
    rw [show dgOK q (x :: vs) a = Bool.rec false (force (Nat.div a q) (dgOK q vs))
      (Nat.ble (Nat.succ (Nat.mod a q)) q) from rfl, brec_true, force_eq, Nat.ble_eq] at h
    have e : ∀ s, ysum q s (x :: vs) a = if Nat.beq (Nat.mod a q) s = true then
        Nat.lor x (ysum q s vs (Nat.div a q)) else ysum q s vs (Nat.div a q) := by
      intro s
      rw [show ysum q s (x :: vs) a = force (Nat.div a q) fun a' =>
        Bool.rec (ysum q s vs a') (Nat.lor x (ysum q s vs a')) (Nat.beq (Nat.mod a q) s) from rfl, force_eq,
        brec_eq]
    rcases List.mem_cons.mp hw with rfl | hw
    · refine ⟨_, h.1, fun i hi => ?_⟩
      rw [e, if_pos (Nat.beq_refl _), testBit_lor, hi, Bool.true_or]
    · obtain ⟨s, h1, h2⟩ := ih _ h.2 w hw
      refine ⟨s, h1, fun i hi => ?_⟩
      rw [e]
      split_ifs
      exacts [by rw [testBit_lor, h2 i hi, Bool.or_true], h2 i hi]

lemma xs_spec (A p : ℕ) (ps : List ℕ) : ∀ (a t : ℕ), ps.Nodup → t < ps.length → ps.getD t 0 = p →
    xs A p ps a = blk A (a + t) := by
  induction ps with
  | nil => intro a t _ h; simp at h
  | cons x ps ih =>
    intro a t hn h1 h2
    rw [show xs A p (x :: ps) a = Bool.rec (force (Nat.succ a) (xs A p ps)) (blk A a) (Nat.beq x p) from rfl,
      brec_eq, force_eq]
    cases t with
    | zero => rw [if_pos (by simpa using h2)]; rfl
    | succ t =>
      have h3 : t < ps.length := by simpa using h1
      have h4 : ps.getD t 0 = p := by simpa using h2
      have h5 : x ≠ p := by
        rintro rfl
        refine (List.nodup_cons.mp hn).1 ?_
        rw [← h4, List.getD_eq_getElem _ _ h3]
        exact List.getElem_mem h3
      rw [if_neg (by simpa using h5), ih (a + 1) t (List.nodup_cons.mp hn).2 h3 h4]
      congr 1; ring

structure SOK (b m A : ℕ) (ps vs : List ℕ) (a s : ℕ) (x : Slot) : Prop where
  v : (xs A (m + 1 + s) ps 0).testBit m = false
  x1 : ∀ i < m, (xs A (m + 1 + s) ps 0).testBit i = true → x.1.testBit i = true ∧ x.2.1.testBit i = false
  y1 : ∀ i, (ysum b s vs a).testBit i = true → x.1.testBit i = true ∧ x.2.1.testBit i = true
  wf : ∃ t, x.2.2 = prod t x.1 x.2.1 m

lemma slots_spec {b m A a : ℕ} {ps vs : List ℕ} {bad : Bool} {K : List Slot → Bool} (q : ℕ) :
    ∀ acc, slots b m A a ps vs bad q acc K = true → bad = true ∨
      ∃ t, t.length = q ∧ K (t ++ acc) = true ∧ ∀ s < q, SOK b m A ps vs a s (t.getD s (0, 0, 0)) := by
  induction q with
  | zero => exact fun acc h => Or.inr ⟨[], rfl, h, fun s hs => by omega⟩
  | succ q ih =>
    intro acc h
    have e : slots b m A a ps vs bad (q + 1) acc K = force (xs A (Nat.add (Nat.succ m) q) ps 0) fun Q =>
      force (Nat.land Q (Nat.sub (Nat.pow 2 m) 1)) fun X => force (ysum b q vs a) fun Y =>
      Bool.rec (Bool.rec bad (force (Nat.lor X Y) fun k => force (prod (Nat.add k (Nat.mul 1048576 Y)) k Y m) fun B =>
        slots b m A a ps vs bad q ((k, Y, B) :: acc) K) (Nat.beq (Nat.land X Y) 0)) bad (tb Q m) := rfl
    rw [e] at h
    simp only [force_eq, brec_eq, tb_eq] at h
    split_ifs at h with h1 h2
    · exact Or.inl h
    · rcases ih _ h with h3 | ⟨t, h3, h4, h5⟩
      · exact Or.inl h3
      · refine Or.inr ⟨t ++ [_], by simp [h3], by simpa using h4, fun s hs => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp hs with hs' | rfl
        · rw [List.getD_append _ _ _ _ (by omega)]
          exact h5 s hs'
        · rw [List.getD_append_right _ _ _ _ (by omega), h3, Nat.sub_self]
          simp only [List.getD_cons_zero]
          have h6 := Nat.eq_of_beq_eq_true h2
          have h7 : ∀ i, i < m → (xs A (Nat.add (Nat.succ m) s) ps 0).testBit i = true →
              (ysum b s vs a).testBit i = false := by
            intro i hi hx
            have := congrArg (fun z => Nat.testBit z i) h6
            simp only [testBit_land] at this
            rw [show Nat.sub (Nat.pow 2 m) 1 = 2 ^ m - 1 from rfl, Nat.testBit_two_pow_sub_one, hx] at this
            simpa [hi] using this
          refine ⟨by simpa using h1, fun i hi hx => ⟨?_, h7 i hi hx⟩, fun i hy => ⟨?_, hy⟩, ⟨_, rfl⟩⟩
          · change (_ % 2 ^ m ||| ysum b s vs a).testBit i = true
            rw [Nat.testBit_or, Nat.testBit_mod_two_pow]
            simp only [hi, decide_true, Bool.true_and, Bool.or_eq_true]
            exact Or.inl hx
          · change (_ % 2 ^ m ||| ysum b s vs a).testBit i = true
            rw [Nat.testBit_or, hy, Bool.or_true]
    · exact Or.inl h

lemma digits_length (B r : ℕ) : ∀ e, (digits B r e).length = r := by
  induction r with
  | zero => exact fun _ => rfl
  | succ r ih =>
    intro e
    rw [show digits B (r + 1) e = Nat.mod e B :: force (Nat.div e B) (digits B r) from rfl, force_eq,
      List.length_cons, ih]

structure EOK (R : List ℕ) (n : ℕ) (vf : Bool) (g : List ℕ) (m q : ℕ) (ps : List ℕ) (t : List Slot) :
    Prop where
  len : ps.length = n
  nodup : ps.Nodup
  bound : ∀ p ∈ ps, p < m + 1 + q
  vuse : m ∈ ps → vf = true
  tlen : t.length = q
  hh : ∀ i j, NA R n i j → ps.getD j 0 < m → ps.getD i 0 < ps.getD j 0 →
    (nth g (ps.getD j 0)).testBit (ps.getD i 0) = true →
    ∃ s < q, ∀ p, p = ps.getD i 0 ∨ p = ps.getD j 0 →
      (t.getD s (0, 0, 0)).1.testBit p = true ∧ (t.getD s (0, 0, 0)).2.1.testBit p = true
  hs : ∀ i j s, NA R n i j → ps.getD i 0 < m → s < q → ps.getD j 0 = m + 1 + s →
    (t.getD s (0, 0, 0)).1.testBit (ps.getD i 0) = true ∧
      (t.getD s (0, 0, 0)).2.1.testBit (ps.getD i 0) = false
  hv : ∀ i j s, NA R n i j → ps.getD i 0 = m → s < q → ps.getD j 0 ≠ m + 1 + s
  wf : ∀ x ∈ t, ∃ s, x.2.2 = prod s x.1 x.2.1 m

lemma entry_spec {R : List ℕ} {n : ℕ} (hR : R.length = n) {vf : Bool} {g : List ℕ} {m q e : ℕ}
    (hm : m < 20) {bad : Bool} {K : List Slot → Bool}
    (h : entry (pats R n) n vf g m q e bad K = true) :
    bad = true ∨ ∃ ps t, EOK R n vf g m q ps t ∧ K t = true := by
  rw [entry] at h
  simp only [nfN_eq, force_eq, brec_eq] at h
  split_ifs at h with h0 h1 h2 h3
  rotate_left
  all_goals try exact Or.inl h
  rcases slots_spec q [] h with h4 | ⟨t, h4, h5, h6⟩
  · exact Or.inl h4
  right
  generalize hps : digits (Nat.add (Nat.succ m) q) n e = ps at *
  have hlen : ps.length = n := by rw [← hps, digits_length]
  obtain ⟨hnd, -⟩ := distinct_spec ps 0 h2
  rw [allN_iff] at h1
  have hbd : ∀ p ∈ ps, p < m + 1 + q ∧ (p = m → vf = true) := by
    intro p hp
    have := h1 p hp
    by_cases a : Nat.ble (Nat.succ p) (Nat.add (Nat.succ m) q) = true
    · have a' : p + 1 ≤ m + 1 + q := Nat.ble_eq.mp a
      refine ⟨by omega, fun hpm => ?_⟩
      rw [if_pos a, if_neg (by simp [hpm])] at this
      exact this
    · rw [if_neg a] at this
      exact absurd this (by simp)
  have hmem : ∀ i < n, ps.getD i 0 ∈ ps := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have h20 : ∀ p ∈ ps, p < 20 := fun p hp => by
    have := (hbd p hp).1
    have h0' : m + 1 + q ≤ 20 := Nat.ble_eq.mp h0
    omega
  have hblk : ∀ i j, NA R n i j → (blk (spread (pats R n) ps) j).testBit (ps.getD i 0) = true := by
    rintro i j ⟨hi, hj, hij, hb⟩
    obtain ⟨p1, p2⟩ := pats_getD R n
    rw [testBit_blk _ _ _ (h20 _ (hmem i hi))]
    exact testBit_spread _ ps i (20 * j) (by omega) (by omega)
      (by rw [p2 i (by omega)]; exact testBit_patOf _ i n j hj hij.symm hb)
  refine ⟨ps, t, ⟨hlen, hnd, fun p hp => (hbd p hp).1, fun hp => (hbd m hp).2 rfl, h4, ?_, ?_, ?_, ?_⟩,
    by simpa using h5⟩
  · intro i j hij hj hlt hg
    obtain ⟨w, w1, w2, w3⟩ := viol_spec g m (spread (pats R n) ps) (by omega) ps 0 j (ps.getD i 0)
      (by have := hij.2.1; omega) hj hlt (by rw [Nat.zero_add]; exact hblk i j hij) hg
    obtain ⟨s, s1, s2⟩ := ysum_spec q _ _ h3 w w1
    refine ⟨s, s1, ?_⟩
    rintro p (rfl | rfl)
    exacts [(h6 s s1).y1 _ (s2 _ w3), (h6 s s1).y1 _ (s2 _ w2)]
  · intro i j s hij hi hs hj
    refine (h6 s hs).x1 _ hi ?_
    rw [xs_spec _ _ ps 0 j hnd (by have := hij.2.1; omega) hj, Nat.zero_add]
    exact hblk i j hij
  · intro i j s hij hi hs hj
    have := (h6 s hs).v
    rw [xs_spec _ _ ps 0 j hnd (by have := hij.2.1; omega) hj, Nat.zero_add, ← hi, hblk i j hij] at this
    exact absurd this (by simp)
  · intro x hx
    obtain ⟨s, hs, rfl⟩ := List.getElem_of_mem hx
    have := (h6 s (by omega)).wf
    rwa [List.getD_eq_getElem _ _ hs] at this

noncomputable def mk (p : ℕ → Prop) (n : ℕ) : ℕ :=
  Nat.rec 0 (fun i ih => if p i then ih ||| 2 ^ i else ih) n

lemma testBit_mk (p : ℕ → Prop) (n i : ℕ) : (mk p n).testBit i = true ↔ i < n ∧ p i := by
  induction n with
  | zero => simp [mk]
  | succ n ih =>
    rw [show mk p (n + 1) = if p n then mk p n ||| 2 ^ n else mk p n from rfl]
    split_ifs with h
    · rw [Nat.testBit_or, Bool.or_eq_true, ih, Nat.testBit_two_pow, decide_eq_true_eq]
      constructor
      · rintro (⟨a, b⟩ | rfl)
        exacts [⟨by omega, b⟩, ⟨by omega, h⟩]
      · rintro ⟨a, b⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp a with h | rfl
        exacts [Or.inl ⟨h, b⟩, Or.inr rfl]
    · rw [ih]
      constructor
      · rintro ⟨a, b⟩; exact ⟨by omega, b⟩
      · rintro ⟨a, b⟩
        rcases Nat.lt_succ_iff_lt_or_eq.mp a with h' | rfl
        exacts [⟨h', b⟩, absurd b h]

noncomputable def cone (G : SimpleGraph (Fin 21)) (m : ℕ) (f : ℕ → Fin 21) (u : Fin 21) : ℕ :=
  mk (fun i => G.Adj u (f i)) m

lemma testBit_cone {G : SimpleGraph (Fin 21)} {m : ℕ} {f : ℕ → Fin 21} {u : Fin 21} {i : ℕ} :
    (cone G m f u).testBit i = true ↔ i < m ∧ G.Adj u (f i) := testBit_mk _ _ _

lemma cone_lt (G : SimpleGraph (Fin 21)) (m : ℕ) (f : ℕ → Fin 21) (u : Fin 21) :
    cone G m f u < 2 ^ m := by
  apply Nat.lt_pow_two_of_testBit
  intro i hi
  rw [← Bool.not_eq_true, testBit_cone]
  omega

structure Base (G : SimpleGraph (Fin 21)) (m : ℕ) (g : List ℕ) (f : ℕ → Fin 21) : Prop where
  inj : ∀ i < m, ∀ j < m, f i = f j → i = j
  nadj : ∀ i < m, ∀ j < m, i ≠ j → (nth g i).testBit j = false → ¬ G.Adj (f i) (f j)

def Tri (G : SimpleGraph (Fin 21)) : Prop := ∀ x y z, G.Adj x y → G.Adj x z → ¬ G.Adj y z

lemma place {G : SimpleGraph (Fin 21)} (tri : Tri G) {R : List ℕ} {n : ℕ} {vf : Bool} {g : List ℕ}
    {m q : ℕ} {ps : List ℕ} {t : List Slot} (hsym : ∀ i j, NA R n i j → NA R n j i)
    (E : EOK R n vf g m q ps t) {f : ℕ → Fin 21} (hf : Base G m g f) {v : Fin 21}
    (us : List (Fin 21)) (hl : us.length = q) (hnd : us.Nodup)
    (hv : vf = true → (∀ i < m, f i ≠ v ∧ ¬ G.Adj v (f i)) ∧ ∀ u ∈ us, u ≠ v)
    (huf : ∀ u ∈ us, ∀ i < m, u ≠ f i) (hind : ∀ u ∈ us, ∀ w ∈ us, ¬ G.Adj u w)
    (hb : ∀ s < q, Bad m (t.getD s (0, 0, 0)).1 (t.getD s (0, 0, 0)).2.1 (cone G m f (us.getD s v))) :
    ∃ h : ℕ → Fin 21, (∀ i < n, ∀ j < n, h i = h j → i = j) ∧ (∀ i j, NA R n i j → ¬ G.Adj (h i) (h j)) ∧
      ∀ i < n, (∃ p < m, h i = f p) ∨ h i ∈ us ∨ vf = true := by
  let pos : ℕ → Fin 21 := fun p => if p < m then f p else if p = m then v else us.getD (p - m - 1) v
  have p1 : ∀ p < m, pos p = f p := fun p hp => by simp [pos, hp]
  have p2 : pos m = v := by simp [pos]
  have p3 : ∀ s, pos (m + 1 + s) = us.getD s v := fun s => by
    have h1 : ¬ m + 1 + s < m := by omega
    have h2 : m + 1 + s ≠ m := by omega
    have h3 : m + 1 + s - m - 1 = s := by omega
    simp only [pos, h1, h2, h3, if_false]
  have hus : ∀ s < q, us.getD s v ∈ us := fun s hs => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hmem : ∀ i < n, ps.getD i 0 ∈ ps := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by have := E.len; omega)]; exact List.getElem_mem _
  have hne : ∀ i < n, ∀ j < n, i ≠ j → ps.getD i 0 ≠ ps.getD j 0 := by
    intro i hi j hj hij h
    have hlen := E.len
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at h
    exact hij ((List.Nodup.getElem_inj_iff E.nodup).mp h)
  have kind : ∀ p ∈ ps, p < m ∨ (p = m ∧ vf = true) ∨ ∃ s < q, p = m + 1 + s := by
    intro p hp
    have := E.bound p hp
    rcases lt_trichotomy p m with h | h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl ⟨h, E.vuse (h ▸ hp)⟩)
    · exact Or.inr (Or.inr ⟨p - (m + 1), by omega, by omega⟩)
  have inj' : ∀ p ∈ ps, ∀ p' ∈ ps, p < p' → pos p ≠ pos p' := by
    intro p hp p' hp' hlt
    rcases kind p' hp' with h' | ⟨rfl, hvf⟩ | ⟨s', hs', rfl⟩
    · rw [p1 p (by omega), p1 p' h']
      exact fun h => hlt.ne (hf.inj p (by omega) p' h' h)
    · rw [p1 p hlt, p2]
      exact ((hv hvf).1 p hlt).1
    · rcases kind p hp with h | ⟨rfl, hvf⟩ | ⟨s, hs, rfl⟩
      · rw [p1 p h, p3]
        exact (huf _ (hus s' hs') p h).symm
      · rw [p2, p3]
        exact ((hv hvf).2 _ (hus s' hs')).symm
      · rw [p3, p3, List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
        exact fun h => by have := (List.Nodup.getElem_inj_iff hnd).mp h; omega
  have adj' : ∀ i j, NA R n i j → ps.getD i 0 < ps.getD j 0 →
      ¬ G.Adj (pos (ps.getD i 0)) (pos (ps.getD j 0)) := by
    intro i j hij hlt
    have hi := hmem i hij.1
    have hj := hmem j hij.2.1
    rcases kind _ hj with h' | ⟨h', hvf⟩ | ⟨s', hs', h'⟩
    · rw [p1 _ (hlt.trans h'), p1 _ h']
      cases hg : (nth g (ps.getD j 0)).testBit (ps.getD i 0)
      · exact fun h => hf.nadj _ h' _ (hlt.trans h') hlt.ne' hg h.symm
      · obtain ⟨s, hs, h1⟩ := E.hh i j hij h' hlt hg
        have c : ∀ p, p = ps.getD i 0 ∨ p = ps.getD j 0 → p < m → G.Adj (us.getD s v) (f p) := by
          intro p hp hpm
          obtain ⟨h2, h3⟩ := h1 p hp
          have := hb s hs p hpm h2
          rw [h3, testBit_cone] at this
          exact this.2
        exact tri _ _ _ (c _ (Or.inl rfl) (hlt.trans h')) (c _ (Or.inr rfl) h')
    · rw [p1 _ (by omega), h', p2]
      exact fun h => ((hv hvf).1 _ (by omega)).2 h.symm
    · rw [h', p3]
      rcases kind _ hi with h | ⟨h, hvf⟩ | ⟨s, hs, h⟩
      · rw [p1 _ h]
        obtain ⟨h2, h3⟩ := E.hs i j s' hij h hs' h'
        have := hb s' hs' _ h h2
        rw [h3] at this
        exact fun ha => by
          rw [← Bool.not_eq_true, testBit_cone] at this
          exact this ⟨h, ha.symm⟩
      · exact absurd h' (E.hv i j s' hij h hs')
      · rw [h, p3]
        exact hind _ (hus s hs) _ (hus s' hs')
  refine ⟨fun i => pos (ps.getD i 0), fun i hi j hj h => ?_, fun i j hij => ?_, fun i hi => ?_⟩
  · by_contra hij
    rcases lt_or_gt_of_ne (hne i hi j hj hij) with h1 | h1
    exacts [inj' _ (hmem i hi) _ (hmem j hj) h1 h, inj' _ (hmem j hj) _ (hmem i hi) h1 h.symm]
  · rcases lt_or_gt_of_ne (hne i hij.1 j hij.2.1 hij.2.2.1) with h1 | h1
    exacts [adj' i j hij h1, fun h => adj' j i (hsym i j hij) h1 h.symm]
  · rcases kind _ (hmem i hi) with h | ⟨-, h⟩ | ⟨s, hs, h⟩
    · exact Or.inl ⟨_, h, p1 _ h⟩
    · exact Or.inr (Or.inr h)
    · refine Or.inr (Or.inl ?_)
      change pos (ps.getD i 0) ∈ us
      rw [h, p3]; exact hus s hs

def Fact (m : ℕ) (κ : Fin 21 → ℕ) : Finset (Fin 21) → List Slot → Prop
  | _, [] => False
  | R, s :: r => ∀ u ∈ R, Bad m s.1 s.2.1 (κ u) → Fact m κ (R.erase u) r

lemma Fact.perm {m : ℕ} {κ : Fin 21 → ℕ} {t t' : List Slot} (p : t.Perm t') :
    ∀ {R : Finset (Fin 21)}, Fact m κ R t → Fact m κ R t' := by
  induction p with
  | nil => exact fun h => h
  | cons s _ ih => exact fun h u hu hb => ih (h u hu hb)
  | swap a b l =>
    intro R h u hu hb w hw hb'
    have := h w (Finset.mem_of_mem_erase hw) hb' u
      (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hw).symm, hu⟩) hb
    rwa [Finset.erase_right_comm]
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)

lemma fact_of {m : ℕ} {κ : Fin 21 → ℕ} (t : List Slot) : ∀ (R : Finset (Fin 21)),
    (∀ us : List (Fin 21), us.Nodup → (∀ u ∈ us, u ∈ R) →
      List.Forall₂ (fun u s => Bad m s.1 s.2.1 (κ u)) us t → False) → Fact m κ R t := by
  induction t with
  | nil => exact fun R h => h [] (by simp) (by simp) List.Forall₂.nil
  | cons s r ih =>
    intro R h u hu hb
    refine ih _ fun us h1 h2 h3 => h (u :: us)
      (List.nodup_cons.mpr ⟨fun hc => by simpa using h2 u hc, h1⟩) ?_ (List.Forall₂.cons hb h3)
    intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    exacts [hu, Finset.mem_of_mem_erase (h2 w hw)]

lemma forall₂_getD {m : ℕ} {κ : Fin 21 → ℕ} {v : Fin 21} {us : List (Fin 21)} {t : List Slot}
    (h : List.Forall₂ (fun u s => Bad m s.1 s.2.1 (κ u)) us t) :
    ∀ s < t.length, Bad m (t.getD s (0, 0, 0)).1 (t.getD s (0, 0, 0)).2.1 (κ (us.getD s v)) := by
  induction h with
  | nil => intro s hs; simp at hs
  | cons h1 _ ih =>
    intro s hs
    cases s with
    | zero => simpa using h1
    | succ s => simpa using ih s (by simpa using hs)

def SwR (a b S S' : ℕ) : Prop := ∀ i, S'.testBit i = S.testBit (Equiv.swap a b i)

lemma SwR.symm {a b S S' : ℕ} (h : SwR a b S S') : SwR a b S' S := fun i => by
  rw [h, Equiv.swap_apply_self]

lemma testBit_add_pow {x a : ℕ} (h : x.testBit a = false) (j : ℕ) :
    (x + 2 ^ a).testBit j = (x.testBit j || decide (a = j)) := by
  have hr : x % 2 ^ (a + 1) < 2 ^ a := by
    apply Nat.lt_pow_two_of_testBit
    intro i hi
    rw [Nat.testBit_mod_two_pow]
    rcases Nat.lt_or_ge i (a + 1) with h1 | h1
    · have : i = a := by omega
      subst this; simp [h]
    · simp [Nat.not_lt.mpr h1]
  have hx := (Nat.div_add_mod x (2 ^ (a + 1))).symm
  generalize x % 2 ^ (a + 1) = r at hr hx
  generalize x / 2 ^ (a + 1) = q at hx
  subst hx
  have hr' : r < 2 ^ (a + 1) := hr.trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
  have hr2 : r + 2 ^ a < 2 ^ (a + 1) := by rw [pow_succ]; omega
  rw [add_assoc, Nat.testBit_two_pow_mul_add _ hr2, Nat.testBit_two_pow_mul_add _ hr',
    ← Nat.or_two_pow_eq_add_of_lt hr, Nat.testBit_or, Nat.testBit_two_pow]
  split_ifs with h1
  · rfl
  · have : a ≠ j := by omega
    simp [this]

lemma swR_add {a b S : ℕ} (hab : a < b) (ha : S.testBit a = true) (hb : S.testBit b = false) :
    SwR a b S (S + (2 ^ b - 2 ^ a)) := by
  have hp : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  have hS : 2 ^ a ≤ S := Nat.ge_two_pow_of_testBit ha
  obtain ⟨R, rfl⟩ : ∃ R, S = R + 2 ^ a := ⟨S - 2 ^ a, by omega⟩
  have hRa : R.testBit a = false := by
    have := Nat.testBit_two_pow_add_eq R a
    rw [add_comm, ha] at this
    simpa using this.symm
  have hbits := testBit_add_pow hRa
  have hRb : R.testBit b = false := by
    have := hbits b
    rw [hb] at this
    simpa using (Bool.or_eq_false_iff.mp this.symm).1
  intro i
  rw [show R + 2 ^ a + (2 ^ b - 2 ^ a) = R + 2 ^ b by omega, testBit_add_pow hRb, hbits]
  by_cases h1 : i = a
  · subst h1; rw [Equiv.swap_apply_left, hRa, hRb]; simp [hab.ne, hab.ne']
  · by_cases h2 : i = b
    · subst h2; rw [Equiv.swap_apply_right, hRa, hRb]; simp
    · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; simp [Ne.symm h1, Ne.symm h2]

structure TwW (g : List ℕ) (m : ℕ) (t : Tw) : Prop where
  ab : t.1 < t.2.1
  bm : t.2.1 < m
  row : nth g t.1 = nth g t.2.1
  P : t.2.2.1 = prod 0 (Nat.lor (Nat.pow 2 t.1) (Nat.pow 2 t.2.1)) (Nat.pow 2 t.1) m
  Q : t.2.2.2.1 = prod 0 (Nat.lor (Nat.pow 2 t.1) (Nat.pow 2 t.2.1)) (Nat.pow 2 t.2.1) m
  d : t.2.2.2.2 = 2 ^ t.2.1 - 2 ^ t.1

lemma testBit_P {a b m S : ℕ} (hab : a < b) (hb : b < m) :
    ((prod 0 (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) (Nat.pow 2 a) m).testBit (S + 64) = true ↔
      S < 2 ^ m ∧ S.testBit a = true ∧ S.testBit b = false) ∧
    ((prod 0 (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) (Nat.pow 2 b) m).testBit (S + 64) = true ↔
      S < 2 ^ m ∧ S.testBit a = false ∧ S.testBit b = true) := by
  have key : ∀ y, Bad m (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) y S ↔
      S.testBit a = y.testBit a ∧ S.testBit b = y.testBit b := by
    intro y
    constructor
    · intro h
      exact ⟨h a (hab.trans hb) (by rw [testBit_lor, testBit_pow2]; simp),
        h b hb (by rw [testBit_lor, testBit_pow2, testBit_pow2]; simp)⟩
    · rintro ⟨h1, h2⟩ i _ hi
      rw [testBit_lor, testBit_pow2, testBit_pow2] at hi
      simp only [Bool.or_eq_true, decide_eq_true_eq] at hi
      rcases hi with rfl | rfl
      exacts [h1, h2]
  constructor
  · rw [testBit_prod, key, testBit_pow2, testBit_pow2]; simp [hab.ne]
  · rw [testBit_prod, key, testBit_pow2, testBit_pow2]; simp [hab.ne']

lemma prod_low {k y m i : ℕ} (hi : i < 64) : (prod 0 k y m).testBit i = false := by
  rw [prod_eq, testBit_lor, testBit_shl, show Nat.mod 0 E64 = 0 from rfl]
  simp [Nat.not_le.mpr hi]

lemma swp_iff {g : List ℕ} {m : ℕ} {t : Tw} (h : TwW g m t) {K S' : ℕ} (hS' : S' < 2 ^ m) :
    ((swp t K).testBit (S' + 64) = true → K.testBit (S' + 64) = true ∨
      ∃ S < 2 ^ m, SwR t.1 t.2.1 S S' ∧ K.testBit (S + 64) = true) ∧
    (∀ S < 2 ^ m, SwR t.1 t.2.1 S S' → K.testBit (S + 64) = true →
      (swp t K).testBit (S' + 64) = true) := by
  obtain ⟨a, b, P, Q, d⟩ := t
  obtain ⟨hab, hbm, -, eP, eQ, eD⟩ := h
  dsimp only at hab hbm eP eQ eD ⊢
  have hp : 2 ^ a < 2 ^ b := Nat.pow_lt_pow_right (by norm_num) hab
  have hPl : ∀ i < 64, P.testBit i = false := fun i hi => by rw [eP]; exact prod_low hi
  have hP : ∀ S, P.testBit (S + 64) = true ↔ S < 2 ^ m ∧ S.testBit a = true ∧ S.testBit b = false :=
    fun S => by rw [eP]; exact (testBit_P hab hbm).1
  have hQ : ∀ S, Q.testBit (S + 64) = true ↔ S < 2 ^ m ∧ S.testBit a = false ∧ S.testBit b = true :=
    fun S => by rw [eQ]; exact (testBit_P hab hbm).2
  have e : (swp (a, b, P, Q, d) K).testBit (S' + 64) = true ↔
      K.testBit (S' + 64) = true ∨ (2 ^ b - 2 ^ a ≤ S' ∧ K.testBit (S' - (2 ^ b - 2 ^ a) + 64) = true ∧
        (S' - (2 ^ b - 2 ^ a)).testBit a = true ∧ (S' - (2 ^ b - 2 ^ a)).testBit b = false) ∨
      (K.testBit (2 ^ b - 2 ^ a + S' + 64) = true ∧ 2 ^ b - 2 ^ a + S' < 2 ^ m ∧
        (2 ^ b - 2 ^ a + S').testBit a = false ∧ (2 ^ b - 2 ^ a + S').testBit b = true) := by
    simp only [swp]
    rw [testBit_lor, testBit_lor, testBit_shl, testBit_shr, testBit_land, testBit_land, Bool.or_eq_true,
      Bool.or_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, decide_eq_true_eq, eD,
      ← add_assoc, hQ]
    by_cases hd : 2 ^ b - 2 ^ a ≤ S'
    · rw [show S' + 64 - (2 ^ b - 2 ^ a) = S' - (2 ^ b - 2 ^ a) + 64 by omega, hP]
      have h4 : S' - (2 ^ b - 2 ^ a) < 2 ^ m := by omega
      have h5 : 2 ^ b - 2 ^ a ≤ S' + 64 := by omega
      tauto
    · have h6 : ¬ (2 ^ b - 2 ^ a ≤ S' + 64 ∧ K.testBit (S' + 64 - (2 ^ b - 2 ^ a)) = true ∧
          P.testBit (S' + 64 - (2 ^ b - 2 ^ a)) = true) := by
        rintro ⟨h7, -, h8⟩
        rw [hPl _ (by omega)] at h8
        exact absurd h8 (by simp)
      tauto
  constructor
  · intro h
    rcases e.mp h with h | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩
    · exact Or.inl h
    · refine Or.inr ⟨S' - (2 ^ b - 2 ^ a), by omega, ?_, h2⟩
      have := swR_add hab h3 h4
      rwa [Nat.sub_add_cancel h1] at this
    · refine Or.inr ⟨2 ^ b - 2 ^ a + S', h2, ?_, h1⟩
      have hge : 2 ^ b ≤ 2 ^ b - 2 ^ a + S' := Nat.ge_two_pow_of_testBit h4
      have hSa : S'.testBit a = true ∧ S'.testBit b = false := by
        obtain ⟨R, hR⟩ : ∃ R, 2 ^ b - 2 ^ a + S' = R + 2 ^ b := ⟨2 ^ b - 2 ^ a + S' - 2 ^ b, by omega⟩
        have hRb : R.testBit b = false := by
          have := Nat.testBit_two_pow_add_eq R b
          rw [add_comm, ← hR, h4] at this
          simpa using this.symm
        have hbits := testBit_add_pow hRb
        rw [← hR] at hbits
        have hRa : R.testBit a = false := by
          have := hbits a
          rw [h3] at this
          simpa using (Bool.or_eq_false_iff.mp this.symm).1
        have hS : S' = R + 2 ^ a := by omega
        rw [hS, testBit_add_pow hRa, testBit_add_pow hRa, hRa, hRb]
        simp [hab.ne]
      have := (swR_add hab hSa.1 hSa.2).symm
      rwa [add_comm S'] at this
  · intro S hS hsw hK
    rw [e]
    have hSa : S'.testBit a = S.testBit b := by rw [hsw, Equiv.swap_apply_left]
    have hSb : S'.testBit b = S.testBit a := by rw [hsw, Equiv.swap_apply_right]
    have uniq : ∀ T, SwR a b S T → T = S' := fun T hT => Nat.eq_of_testBit_eq fun i => by rw [hT, hsw]
    cases h1 : S.testBit a <;> cases h2 : S.testBit b
    · left
      have : S = S' := Nat.eq_of_testBit_eq fun i => by
        rw [hsw]
        by_cases h3 : i = a
        · subst h3; rw [Equiv.swap_apply_left, h1, h2]
        · by_cases h4 : i = b
          · subst h4; rw [Equiv.swap_apply_right, h1, h2]
          · rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
      rwa [← this]
    · right; right
      have h3 : S = S' + (2 ^ b - 2 ^ a) :=
        Nat.eq_of_testBit_eq fun i => by
          rw [swR_add hab (hSa.trans h2) (hSb.trans h1), hsw, Equiv.swap_apply_self]
      rw [show 2 ^ b - 2 ^ a + S' = S by omega]
      exact ⟨hK, hS, h1, h2⟩
    · right; left
      have h3 := uniq _ (swR_add hab h1 h2)
      have h4 : S' - (2 ^ b - 2 ^ a) = S := by omega
      rw [h4]
      exact ⟨by omega, hK, h1, h2⟩
    · left
      have : S = S' := Nat.eq_of_testBit_eq fun i => by
        rw [hsw]
        by_cases h3 : i = a
        · subst h3; rw [Equiv.swap_apply_left, h1, h2]
        · by_cases h4 : i = b
          · subst h4; rw [Equiv.swap_apply_right, h1, h2]
          · rw [Equiv.swap_apply_of_ne_of_ne h3 h4]
      rwa [← this]

lemma clos_cons (t : Tw) (tw : List Tw) (K : ℕ) : clos (t :: tw) K = clos tw (swp t K) := by
  rw [show clos (t :: tw) K = force (swp t K) (clos tw) from rfl, force_eq]

lemma clos_sound {g : List ℕ} {m : ℕ} {B : ℕ → Prop} (tw : List Tw) (hW : ∀ t ∈ tw, TwW g m t)
    (hB : ∀ t ∈ tw, ∀ S S', S < 2 ^ m → S' < 2 ^ m → SwR t.1 t.2.1 S S' → B S → B S') :
    ∀ K, (∀ S < 2 ^ m, K.testBit (S + 64) = true → B S) →
      ∀ S < 2 ^ m, (clos tw K).testBit (S + 64) = true → B S := by
  induction tw with
  | nil => exact fun K h => h
  | cons t tw ih =>
    intro K h S hS hc
    rw [clos_cons] at hc
    refine ih (fun t ht => hW t (List.mem_cons_of_mem _ ht)) (fun t ht => hB t (List.mem_cons_of_mem _ ht))
      _ (fun T hT hK => ?_) S hS hc
    rcases (swp_iff (hW t List.mem_cons_self) hT).1 hK with h1 | ⟨U, hU, h1, h2⟩
    exacts [h T hT h1, hB t List.mem_cons_self U T hU hT h1 (h U hU h2)]

lemma clos_mono {tw : List Tw} : ∀ {K S : ℕ}, K.testBit S = true → (clos tw K).testBit S = true := by
  induction tw with
  | nil => exact fun h => h
  | cons t tw ih =>
    intro K S h
    rw [clos_cons]
    exact ih (by rw [swp, testBit_lor, h, Bool.true_or])

lemma clos_complete {g : List ℕ} {m : ℕ} (tw : List Tw) (hW : ∀ t ∈ tw, TwW g m t) : ∀ (K S S' : ℕ),
    S < 2 ^ m → S' < 2 ^ m → (∃ t ∈ tw, SwR t.1 t.2.1 S S') → K.testBit (S + 64) = true →
    (clos tw K).testBit (S' + 64) = true := by
  induction tw with
  | nil => rintro K S S' _ _ ⟨t, h, -⟩; simp at h
  | cons t tw ih =>
    rintro K S S' hS hS' ⟨t', ht', hs⟩ hK
    rw [clos_cons]
    rcases List.mem_cons.mp ht' with rfl | ht'
    · exact clos_mono ((swp_iff (hW _ List.mem_cons_self) hS').2 S hS hs hK)
    · exact ih (fun t ht => hW t (List.mem_cons_of_mem _ ht)) _ S S' hS hS' ⟨t', ht', hs⟩
        (by rw [swp, testBit_lor, hK, Bool.true_or])

lemma twins_sound {g : List ℕ} {m : ℕ} {K : List Tw → Bool} (n : ℕ) (hn : n ≤ m) : ∀ acc,
    (∀ t ∈ acc, TwW g m t) → twins g m n acc K = true → ∃ tw, K tw = true ∧ ∀ t ∈ tw, TwW g m t := by
  have key : ∀ (b : ℕ), b < m → ∀ (a : ℕ), a ≤ b → ∀ (acc : List Tw) (K : List Tw → Bool),
      (∀ t ∈ acc, TwW g m t) → twOf g m b a acc K = true → ∃ tw, K tw = true ∧ ∀ t ∈ tw, TwW g m t := by
    intro b hb a
    induction a with
    | zero => exact fun _ acc K h h1 => ⟨acc, h1, h⟩
    | succ a ih =>
      intro ha acc K h h1
      have e : twOf g m b (a + 1) acc K = Bool.rec (twOf g m b a acc K)
        (force (Nat.lor (Nat.pow 2 a) (Nat.pow 2 b)) fun ab =>
         force (prod 0 ab (Nat.pow 2 a) m) fun P => force (prod 0 ab (Nat.pow 2 b) m) fun Q =>
         force (Nat.sub (Nat.pow 2 b) (Nat.pow 2 a)) fun d => force a fun a' => force b fun b' =>
          twOf g m b a ((a', b', P, Q, d) :: acc) K)
        (Nat.beq (nth g a) (nth g b)) := rfl
      rw [e, brec_eq] at h1
      simp only [force_eq] at h1
      split_ifs at h1 with h2
      · refine ih (by omega) _ K (fun t ht => ?_) h1
        rcases List.mem_cons.mp ht with rfl | ht
        exacts [⟨by show a < b; omega, hb, Nat.eq_of_beq_eq_true h2, rfl, rfl, rfl⟩, h t ht]
      · exact ih (by omega) _ K h h1
  induction n generalizing K with
  | zero => exact fun acc h h1 => ⟨acc, h1, h⟩
  | succ n ih =>
    intro acc h h1
    obtain ⟨tw, h2, h3⟩ := key n (by omega) n le_rfl acc (fun acc' => twins g m n acc' K) h h1
    exact ih (by omega) tw h3 h2

def Mem (B S : ℕ) : Prop := B.testBit (S + 64) = true

def FactW (κ : Fin 21 → ℕ) : Finset (Fin 21) → List WS → Prop
  | _, [] => False
  | R, s :: r => ∀ u ∈ R, Mem s.2 (κ u) → FactW κ (R.erase u) r

lemma FactW.perm {κ : Fin 21 → ℕ} {t t' : List WS} (p : t.Perm t') :
    ∀ {R : Finset (Fin 21)}, FactW κ R t → FactW κ R t' := by
  induction p with
  | nil => exact fun h => h
  | cons s _ ih => exact fun h u hu hb => ih (h u hu hb)
  | swap a b l =>
    intro R h u hu hb w hw hb'
    have := h w (Finset.mem_of_mem_erase hw) hb' u
      (Finset.mem_erase.mpr ⟨(Finset.ne_of_mem_erase hw).symm, hu⟩) hb
    rwa [Finset.erase_right_comm]
  | trans _ _ ih1 ih2 => exact fun h => ih2 (ih1 h)

def WF (m : ℕ) (t : List WS) : Prop :=
  ∀ s ∈ t, (∀ S < 2 ^ m, Nat.land (zof S) s.1 = 0 → Mem s.2 S) ∧ ∀ i, s.1.testBit (i + 64) = false

noncomputable def cv (s : Slot) : WS :=
  (Nat.mod (Nat.lor (Nat.xor s.1 (Nat.land s.1 s.2.1)) (Nat.shiftLeft s.2.1 20)) E64, s.2.2)

lemma toW_eq {α : Type} (t : List Slot) : ∀ K : List WS → α, toW t K = K (t.map cv) := by
  induction t with
  | nil => exact fun K => rfl
  | cons s t ih =>
    intro K
    change force _ (fun w => force s.2.2 fun B => toW t fun l => K ((w, B) :: l)) = _
    rw [force_eq, force_eq, ih]; rfl

lemma toWs_eq {α : Type} (ts : List (List Slot)) : ∀ acc (K : List (List WS) → α),
    toWs ts acc K = K ((ts.map fun t => t.map cv).reverse ++ acc) := by
  induction ts with
  | nil => exact fun acc K => rfl
  | cons t ts ih =>
    intro acc K
    change toW t (fun l => toWs ts (l :: acc) K) = _
    rw [toW_eq, ih]; simp

lemma cv_fact {m : ℕ} {κ : Fin 21 → ℕ} {t : List Slot} : ∀ {R : Finset (Fin 21)},
    (∀ x ∈ t, ∃ s, x.2.2 = prod s x.1 x.2.1 m) → Fact m κ R t → FactW κ R (t.map cv) := by
  induction t with
  | nil => exact fun _ h => h
  | cons s r ih =>
    intro R hw h u hu hb
    refine ih (fun x hx => hw x (List.mem_cons_of_mem _ hx)) (h u hu ?_)
    obtain ⟨tg, e⟩ := hw s List.mem_cons_self
    change s.2.2.testBit (κ u + 64) = true at hb
    rw [e, testBit_prod] at hb
    exact hb.2

lemma testBit_zof (S i : ℕ) (hi : i < 20) :
    (zof S).testBit i = S.testBit i ∧ ((zof S).testBit (20 + i) = false → S.testBit i = true) := by
  rw [zof, testBit_lor, testBit_lor, testBit_shl, testBit_shl, testBit_xor', testBit_xor',
    show (1048575 : ℕ) = 2 ^ 20 - 1 by norm_num, Nat.testBit_two_pow_sub_one,
    Nat.testBit_two_pow_sub_one]
  have h1 : ¬ 20 ≤ i := by omega
  have h2 : 20 + i - 20 = i := by omega
  simp only [h1, h2, hi, decide_false, Bool.false_and, Bool.or_false, true_and, decide_true]
  cases S.testBit i <;> simp

lemma cv_wf {m : ℕ} (hm : m ≤ 20) {t : List Slot} (hw : ∀ x ∈ t, ∃ s, x.2.2 = prod s x.1 x.2.1 m) :
    WF m (t.map cv) := by
  intro x hx
  obtain ⟨s, hs, rfl⟩ := List.mem_map.mp hx
  obtain ⟨tg, e⟩ := hw s hs
  refine ⟨fun S hS h => ?_, fun i => testBit_low _ _⟩
  change s.2.2.testBit (S + 64) = true
  rw [e, testBit_prod]
  refine ⟨hS, fun i hi hk => ?_⟩
  have hw : ∀ j < 64, (cv s).1.testBit j = (Nat.lor (Nat.xor s.1 (Nat.land s.1 s.2.1))
      (Nat.shiftLeft s.2.1 20)).testBit j := by
    intro j hj
    rw [cv, show ∀ a, Nat.mod a E64 = a % 2 ^ 64 from fun _ => rfl, Nat.testBit_mod_two_pow]
    simp [hj]
  have hz : ∀ j, (zof S).testBit j = true → (cv s).1.testBit j = true → False := by
    intro j h1 h2
    have h3 : (Nat.land (zof S) (cv s).1).testBit j = true := by rw [testBit_land, h1, h2]; rfl
    rw [h, Nat.zero_testBit] at h3
    exact absurd h3 (by simp)
  obtain ⟨z1, z2⟩ := testBit_zof S i (by omega)
  cases hy : s.2.1.testBit i
  · by_contra hc
    refine hz i (by rw [z1]; simpa using hc) ?_
    rw [hw i (by omega), testBit_lor, testBit_xor', testBit_land, hk, hy]; rfl
  · refine z2 ?_
    by_contra hc
    refine hz (20 + i) (by simpa using hc) ?_
    rw [hw _ (by omega), testBit_lor, testBit_shl, show 20 + i - 20 = i by omega, hy]
    simp

structure Ctx (G : SimpleGraph (Fin 21)) (v : Fin 21) (d : ℕ) : Prop where
  tri : Tri G
  mtf : ∀ x y, x ≠ y → ¬ G.Adj x y → ∃ z, G.Adj x z ∧ G.Adj y z
  max : ∀ x, G.degree x ≤ 7
  min : ∀ x, d ≤ G.degree x
  noemb : ¬ ∃ h : ℕ → Fin 21, (∀ i < 11, ∀ j < 11, h i = h j → i = j) ∧
    ∀ i j, NA TR 11 i j → ¬ G.Adj (h i) (h j)
  noind : ¬ ∃ h : ℕ → Fin 21, (∀ i < 8, ∀ j < 8, h i = h j → i = j) ∧
    ∀ i j, NA R8 8 i j → ¬ G.Adj (h i) (h j)

structure Cfg (G : SimpleGraph (Fin 21)) (v : Fin 21) (m : ℕ) (g : List ℕ) (f : ℕ → Fin 21) : Prop
    extends Base G m g f where
  ne : ∀ i < m, f i ≠ v
  nv : ∀ i < m, ¬ G.Adj v (f i)
  surj : ∀ x, x ≠ v → ¬ G.Adj v x → ∃ i < m, f i = x

structure Sel (G : SimpleGraph (Fin 21)) (v : Fin 21) (m : ℕ) (g : List ℕ) (f : ℕ → Fin 21)
    (us : List (Fin 21)) (C : List ℕ) : Prop where
  cfg : Cfg G v m g f
  nodup : us.Nodup
  adj : ∀ u ∈ us, G.Adj v u
  cones : us.map (cone G m f) = C

section
variable {G : SimpleGraph (Fin 21)} {v : Fin 21} {m : ℕ} {g : List ℕ}

noncomputable def rest (G : SimpleGraph (Fin 21)) (v : Fin 21) (us : List (Fin 21)) : Finset (Fin 21) :=
  G.neighborFinset v \ us.toFinset

lemma mem_rest {us : List (Fin 21)} {u : Fin 21} : u ∈ rest G v us ↔ G.Adj v u ∧ u ∉ us := by
  simp [rest]

lemma rest_cons {us : List (Fin 21)} {u : Fin 21} : rest G v (u :: us) = (rest G v us).erase u := by
  ext w; simp only [mem_rest, Finset.mem_erase, List.mem_cons]; tauto

variable (G v m g) in
def VT (C : List ℕ) (t : List WS) : Prop :=
  ∀ f us, Sel G v m g f us C → FactW (cone G m f) (rest G v us) t

variable (G v m g) in
def KO (C : List ℕ) (K : ℕ) : Prop :=
  ∀ f us, Sel G v m g f us C → ∀ u ∈ rest G v us, ¬ Mem K (cone G m f u)

variable (G v m g) in
def FO (C : List ℕ) (ts : List (List WS)) : Prop := ∀ t ∈ ts, VT G v m g C t ∧ WF m t

lemma mem_lor {A B S : ℕ} : Mem (Nat.lor A B) S ↔ Mem A S ∨ Mem B S := by
  rw [Mem, testBit_lor, Bool.or_eq_true]; rfl

lemma mem_minus {A B S : ℕ} : Mem (minus A B) S ↔ Mem A S ∧ ¬ Mem B S := by
  rw [Mem, testBit_minus, Bool.and_eq_true, Mem, Mem]; simp

lemma mem_land {A B S : ℕ} : Mem (Nat.land A B) S ↔ Mem A S ∧ Mem B S := by
  rw [Mem, testBit_land, Bool.and_eq_true]; rfl

lemma mem_tag {A t S : ℕ} : Mem (Nat.xor A (Nat.mod t E64)) S ↔ Mem A S := by
  rw [Mem, testBit_tag]; rfl

lemma KO.lor {C : List ℕ} {K K' : ℕ} (h : KO G v m g C K) (h' : KO G v m g C K') :
    KO G v m g C (Nat.lor K K') := fun f us hs u hu hm =>
  (mem_lor.mp hm).elim (h f us hs u hu) (h' f us hs u hu)

def Below (G : SimpleGraph (Fin 21)) (v : Fin 21) (m : ℕ) (g : List ℕ) (U C : List ℕ) : Prop :=
  ∀ f us, Sel G v m g f us C → ∃ us', Sel G v m g f us' U ∧ rest G v us ⊆ rest G v us'

lemma KO.below {U C : List ℕ} {K : ℕ} (h : KO G v m g U K) (hb : Below G v m g U C) : KO G v m g C K := by
  intro f us hs u hu
  obtain ⟨us', h1, h2⟩ := hb f us hs
  exact h f us' h1 u (h2 hu)

lemma sel_perm {f : ℕ → Fin 21} {us : List (Fin 21)} {C C' : List ℕ} (h : Sel G v m g f us C)
    (p : C.Perm C') : ∃ us', Sel G v m g f us' C' ∧ rest G v us' = rest G v us := by
  have key : ∀ {C C' : List ℕ}, C.Perm C' → ∀ us : List (Fin 21), us.map (cone G m f) = C →
      ∃ us' : List (Fin 21), us'.Perm us ∧ us'.map (cone G m f) = C' := by
    intro C C' p
    induction p with
    | nil => exact fun us h => ⟨us, List.Perm.refl _, h⟩
    | cons S _ ih =>
      intro us h
      cases us with
      | nil => simp at h
      | cons u us =>
        simp only [List.map_cons, List.cons.injEq] at h
        obtain ⟨us', h1, h2⟩ := ih us h.2
        exact ⟨u :: us', h1.cons u, by rw [List.map_cons, h.1, h2]⟩
    | swap a b l =>
      intro us h
      match us, h with
      | u :: w :: us, h =>
        simp only [List.map_cons, List.cons.injEq] at h
        exact ⟨w :: u :: us, List.Perm.swap _ _ _, by simp [h.1, h.2.1, h.2.2]⟩
    | trans _ _ ih1 ih2 =>
      intro us h
      obtain ⟨us1, h1, h2⟩ := ih1 us h
      obtain ⟨us2, h3, h4⟩ := ih2 us1 h2
      exact ⟨us2, h3.trans h1, h4⟩
  obtain ⟨us', h1, h2⟩ := key p us h.cones
  refine ⟨us', ⟨h.cfg, h1.nodup_iff.mpr h.nodup, fun u hu => h.adj u (h1.mem_iff.mp hu), h2⟩, ?_⟩
  ext w; simp only [mem_rest, h1.mem_iff]

lemma below_of_subperm {U C : List ℕ} (h : U.Subperm C) : Below G v m g U C := by
  have hV : C.Perm (C.diff U ++ U) :=
    ((List.subperm_append_diff_self_of_count_le fun x _ => h.count_le x).symm).trans List.perm_append_comm
  generalize C.diff U = V at hV
  intro f us hs
  obtain ⟨ws, h1, h2⟩ := sel_perm hs hV
  rw [← h2]
  clear hs h2 hV h
  induction V generalizing ws with
  | nil => exact ⟨ws, h1, subset_rfl⟩
  | cons S V ih =>
    obtain ⟨a, b, c, e⟩ := h1
    cases ws with
    | nil => simp at e
    | cons u ws =>
      simp only [List.cons_append, List.map_cons, List.cons.injEq] at e
      obtain ⟨us', h3, h4⟩ := ih ws ⟨a, (List.nodup_cons.mp b).2, fun w hw => c w (List.mem_cons_of_mem _ hw), e.2⟩
      refine ⟨us', h3, fun w hw => h4 ?_⟩
      rw [rest_cons] at hw
      exact Finset.mem_of_mem_erase hw

lemma sel_cons {C : List ℕ} {S : ℕ} {f : ℕ → Fin 21} {us : List (Fin 21)}
    (h : Sel G v m g f us (S :: C)) : ∃ us' u, Sel G v m g f us' C ∧ u ∈ rest G v us' ∧
      cone G m f u = S ∧ rest G v us = (rest G v us').erase u := by
  obtain ⟨h1, h2, h3, h4⟩ := h
  cases us with
  | nil => simp at h4
  | cons u us =>
    simp only [List.map_cons, List.cons.injEq] at h4
    rw [List.nodup_cons] at h2
    exact ⟨us, u, ⟨h1, h2.2, fun w hw => h3 w (List.mem_cons_of_mem _ hw), h4.2⟩,
      mem_rest.mpr ⟨h3 u List.mem_cons_self, h2.1⟩, h4.1, rest_cons⟩

lemma VT.res {C : List ℕ} {S : ℕ} {s : WS} {pre r : List WS} (h : VT G v m g C (pre ++ s :: r))
    (hw : WF m (pre ++ s :: r)) (hS : Nat.land (zof S) s.1 = 0) : VT G v m g (S :: C) (pre ++ r) := by
  intro f us hs
  obtain ⟨us', u, h1, h2, h3, h4⟩ := sel_cons hs
  rw [h4]
  refine (h f us' h1).perm List.perm_middle u h2 ?_
  exact (hw s (by simp)).1 _ (cone_lt G m f u) (by rw [h3]; exact hS)

lemma rapp_eq {α : Type} (pre : List WS) : ∀ r (K : List WS → α), rapp pre r K = K (pre.reverse ++ r) := by
  induction pre with
  | nil => exact fun r K => rfl
  | cons s pre ih =>
    intro r K
    change rapp pre (s :: r) K = _
    rw [ih]; simp

def StepOK (G : SimpleGraph (Fin 21)) (v : Fin 21) (m : ℕ) (g : List ℕ) (C : List ℕ) (F : Stp Bool) : Prop :=
  ∀ k acc K, F k acc K = true → ∃ k' acc', K k' acc' = true ∧
    (∀ Ct, Below G v m g C Ct → KO G v m g Ct k → KO G v m g Ct k') ∧ (FO G v m g C acc → FO G v m g C acc')

lemma resW_ok {C : List ℕ} {S : ℕ} (t : List WS) : ∀ pre, VT G v m g C (pre.reverse ++ t) →
    WF m (pre.reverse ++ t) → StepOK G v m g (S :: C) (resW (zof S) t pre) := by
  induction t with
  | nil => exact fun pre _ _ k acc K h => ⟨k, acc, h, fun _ _ h => h, id⟩
  | cons s r ih =>
    intro pre hv hw k acc K h
    have e : pre.reverse ++ s :: r = (s :: pre).reverse ++ r := by simp
    have ih := ih (s :: pre) (e ▸ hv) (e ▸ hw)
    rw [show resW (zof S) (s :: r) pre k acc K = (Nat.rec (hitW s r (resW (zof S) r))
      (fun _ _ pre => resW (zof S) r (s :: pre)) (Nat.land (zof S) s.1) : List WS → Stp Bool) pre k acc K
      from rfl] at h
    cases hz : Nat.land (zof S) s.1 with
    | succ n => rw [hz] at h; exact ih k acc K h
    | zero =>
      rw [hz] at h
      change hitW s r (resW (zof S) r) pre k acc K = true at h
      rw [hitW, rapp_eq] at h
      have hv' := hv.res hw hz
      have hw' : WF m (pre.reverse ++ r) := fun x hx => hw x (by
        simp only [List.mem_append, List.mem_cons] at hx ⊢; tauto)
      generalize pre.reverse ++ r = l at hv' hw' h
      match l, hv', hw', h with
      | [], _, _, h => exact ih k acc K h
      | [x], hv', hw', h =>
        change force _ (fun k' => resW (zof S) r (s :: pre) k' acc K) = true at h
        rw [force_eq] at h
        obtain ⟨k', acc', h1, h2, h3⟩ := ih _ acc K h
        refine ⟨k', acc', h1, fun Ct hb hk => h2 Ct hb fun f us hs u hu hm => ?_, h3⟩
        have hx : Mem (Nat.lor k x.2) (cone G m f u) := by
          rw [Mem, testBit_xor', (hw' x (by simp)).2, Bool.xor_false] at hm
          exact hm
        have hv'' : KO G v m g (S :: C) x.2 := fun f us hs u hu => hv' f us hs u hu
        exact (mem_lor.mp hx).elim (hk f us hs u hu) (hv''.below hb f us hs u hu)
      | x :: y :: l, hv', hw', h =>
        obtain ⟨k', acc', h1, h2, h3⟩ := ih k ((x :: y :: l) :: acc) K h
        refine ⟨k', acc', h1, h2, fun ha => h3 fun t ht => ?_⟩
        rcases List.mem_cons.mp ht with rfl | ht
        exacts [⟨hv', hw'⟩, ha t ht]

lemma stepW_ok {C : List ℕ} {S : ℕ} (ts : List (List WS)) (h : FO G v m g C ts) :
    StepOK G v m g (S :: C) (stepW (zof S) ts) := by
  induction ts with
  | nil => exact fun k acc K h => ⟨k, acc, h, fun _ _ h => h, id⟩
  | cons t ts ih =>
    intro k acc K hK
    obtain ⟨h1, h2⟩ := h t List.mem_cons_self
    obtain ⟨k1, a1, h3, h4, h5⟩ := resW_ok (S := S) t [] h1 h2 k acc _ hK
    obtain ⟨k2, a2, h6, h7, h8⟩ := ih (fun t ht => h t (List.mem_cons_of_mem _ ht)) k1 a1 K h3
    exact ⟨k2, a2, h6, fun Ct hb h => h7 Ct hb (h4 Ct hb h), h8 ∘ h5⟩

lemma stepB'_cons {α : Type} (Z Zr H : ℕ) (b : ℕ × List (List WS)) (bs : Fs) :
    (stepB' Z Zr H (b :: bs) : Stp α) = Nat.rec (stepB' Z Zr H bs)
      (fun _ _ k acc K => stepW Z b.2 k acc fun k acc => stepB' Z Zr H bs k acc K)
      (Nat.land (Nat.sub H (Nat.land Zr b.1)) H) := rfl

lemma stepB'_ok {C : List ℕ} {S : ℕ} (Zr H : ℕ) (bs : Fs) (h : ∀ b ∈ bs, FO G v m g C b.2) :
    StepOK G v m g (S :: C) (stepB' (zof S) Zr H bs) := by
  induction bs with
  | nil => exact fun k acc K h => ⟨k, acc, h, fun _ _ h => h, id⟩
  | cons b bs ih =>
    intro k acc K hK
    have ih := ih fun b hb => h b (List.mem_cons_of_mem _ hb)
    rw [stepB'_cons] at hK
    generalize Nat.land (Nat.sub H (Nat.land Zr b.1)) H = M at hK
    cases M with
    | zero => exact ih k acc K hK
    | succ n =>
      obtain ⟨k1, a1, h3, h4, h5⟩ := stepW_ok (S := S) b.2 (h b List.mem_cons_self) k acc _ hK
      obtain ⟨k2, a2, h6, h7, h8⟩ := ih k1 a1 K h3
      exact ⟨k2, a2, h6, fun Ct hb h => h7 Ct hb (h4 Ct hb h), h8 ∘ h5⟩

lemma stepB_ok {C : List ℕ} {S : ℕ} (bs : Fs) (h : ∀ b ∈ bs, FO G v m g C b.2) :
    StepOK G v m g (S :: C) (stepB (zof S) bs) := by
  have e : ∀ (A B : ℕ), (force A fun Zr => force B fun H => stepB' (zof S) Zr H bs : Stp Bool) =
      stepB' (zof S) A B bs := fun A B => by rw [force_eq, force_eq]
  unfold stepB
  rw [e]
  exact stepB'_ok _ _ bs h

lemma bundle_ok {C : List ℕ} {K : Fs → Bool} (ts : List (List WS)) (h : FO G v m g C ts) :
    ∀ W n cur acc, FO G v m g C cur → (∀ b ∈ acc, FO G v m g C b.2) → bundle ts W n cur acc K = true →
      ∃ bs, K bs = true ∧ ∀ b ∈ bs, FO G v m g C b.2 := by
  induction ts with
  | nil =>
    intro W n cur acc hc ha hK
    refine ⟨(W, cur) :: acc, hK, fun b hb => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    exacts [hc, ha b hb]
  | cons t ts ih =>
    have ih := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    have ht : FO G v m g C [t] := fun x hx => by
      rw [List.mem_singleton] at hx; subst hx; exact h _ List.mem_cons_self
    intro W n cur acc hc ha hK
    have fold : ∀ (F : ℕ → ℕ → Bool) (l : List WS) (V n : ℕ),
        (List.rec F (fun s _ ih2 V v =>
          force (Nat.land (Nat.add (Nat.shiftLeft V 48) s.1) (Nat.sub (Nat.pow 2 384) 1)) fun V' =>
          force (Nat.succ v) (ih2 V')) l : ℕ → ℕ → Bool) V n = true → ∃ V' n', F V' n' = true := by
      intro F l
      induction l with
      | nil => exact fun V n h => ⟨V, n, h⟩
      | cons s l ihl =>
        intro V n h
        change force _ (fun V' => force _ _) = true at h
        rw [force_eq, force_eq] at h
        exact ihl _ _ h
    obtain ⟨V, n', h1⟩ := fold _ t W n hK
    rw [brec_eq] at h1
    split_ifs at h1
    · obtain ⟨V', n'', h2⟩ := fold _ t _ _ h1
      refine ih V' n'' [t] ((W, cur) :: acc) ht (fun b hb => ?_) h2
      rcases List.mem_cons.mp hb with rfl | hb
      exacts [hc, ha b hb]
    · refine ih V n' (t :: cur) acc (fun x hx => ?_) ha h1
      rcases List.mem_cons.mp hx with rfl | hx
      exacts [h _ List.mem_cons_self, hc x hx]

variable (G v m g) in
def MOK (U : ℕ → ℕ → List ℕ) : Memo → Prop
  | .nil => True
  | .leaf a b k r => KO G v m g (U a b) k ∧ FO G v m g (U a b) r
  | .node l r => MOK U l ∧ MOK U r

lemma look_sound {U : ℕ → ℕ → List ℕ} {a b : ℕ} {K : ℕ → List (List WS) → Bool} {no : Bool} (T : Memo) :
    ∀ x, MOK G v m g U T → look a b T x K no = true →
      no = true ∨ ∃ k r, (KO G v m g (U a b) k ∧ FO G v m g (U a b) r) ∧ K k r = true := by
  induction T with
  | nil => exact fun _ _ h => Or.inl h
  | leaf a' b' k r =>
    intro x hT h
    rw [show look a b (.leaf a' b' k r) x K no = Bool.rec no (Bool.rec no (K k r) (Nat.beq b' b))
      (Nat.beq a' a) from rfl, brec_eq, brec_eq] at h
    split_ifs at h with h1 h2
    · obtain rfl := Nat.eq_of_beq_eq_true h1
      obtain rfl := Nat.eq_of_beq_eq_true h2
      exact Or.inr ⟨k, r, hT, h⟩
    all_goals exact Or.inl h
  | node l r ihl ihr =>
    intro x hT h
    rw [show look a b (.node l r) x K no = force (Nat.div x 2) fun x' =>
      Bool.rec (look a b l x' K no) (look a b r x' K no) (tb x 0) from rfl, force_eq, brec_eq] at h
    split_ifs at h
    exacts [ihr _ hT.2 h, ihl _ hT.1 h]

lemma ins_sound {U : ℕ → ℕ → List ℕ} {a b k : ℕ} {r : List (List WS)}
    (hL : KO G v m g (U a b) k ∧ FO G v m g (U a b) r) (d : ℕ) : ∀ x T (K : Memo → Bool),
    MOK G v m g U T → ins a b k r d x T K = true → ∃ T', MOK G v m g U T' ∧ K T' = true := by
  induction d with
  | zero => exact fun x T K _ h => ⟨.leaf a b k r, hL, h⟩
  | succ d ih =>
    intro x T K hT h
    have e : ins a b k r (d + 1) x T K = force (Nat.div x 2) fun x' => Memo.rec
      (Bool.rec (ins a b k r d x' .nil fun a => K (.node a .nil))
        (ins a b k r d x' .nil fun a => K (.node .nil a)) (tb x 0))
      (fun _ _ _ _ => K T)
      (fun l q _ _ => Bool.rec (ins a b k r d x' l fun a => K (.node a q))
        (ins a b k r d x' q fun a => K (.node l a)) (tb x 0)) T := rfl
    rw [e, force_eq] at h
    cases T with
    | nil =>
      simp only [brec_eq] at h
      split_ifs at h
      · obtain ⟨a, h1, h2⟩ := ih _ .nil _ trivial h
        refine ⟨.node .nil a, ?_, h2⟩
        exact ⟨trivial, h1⟩
      · obtain ⟨a, h1, h2⟩ := ih _ .nil _ trivial h
        refine ⟨.node a .nil, ?_, h2⟩
        exact ⟨h1, trivial⟩
    | leaf a' b' k' r' => exact ⟨.leaf a' b' k' r', hT, h⟩
    | node l q =>
      simp only [brec_eq] at h
      split_ifs at h
      · obtain ⟨a, h1, h2⟩ := ih _ q _ hT.2 h
        refine ⟨.node l a, ?_, h2⟩
        exact ⟨hT.1, h1⟩
      · obtain ⟨a, h1, h2⟩ := ih _ l _ hT.1 h
        refine ⟨.node a q, ?_, h2⟩
        exact ⟨h1, hT.2⟩

lemma KO.zero {C : List ℕ} : KO G v m g C 0 := fun f us _ u _ h => by simp [Mem] at h

lemma fetch_sound {U : ℕ → ℕ → List ℕ} {n a b x : ℕ} {st : Stp Bool} (hs : StepOK G v m g (U a b) st)
    {T : Memo} (hT : MOK G v m g U T) {K : ℕ → List (List WS) → Memo → Bool}
    (h : fetch n a b x st T K = true) : ∃ k r T', (KO G v m g (U a b) k ∧ FO G v m g (U a b) r) ∧
      MOK G v m g U T' ∧ K k r T' = true := by
  rcases look_sound T x hT h with h | ⟨k, r, h1, h2⟩
  · obtain ⟨k, r, h1, h2, h3⟩ := hs 0 [] _ h
    have hL := And.intro (h2 _ (fun f us hs => ⟨us, hs, subset_rfl⟩) KO.zero) (h3 (by intro t ht; simp at ht))
    obtain ⟨T', h4, h5⟩ := ins_sound hL n x T _ hT h1
    exact ⟨k, r, T', hL, h4, h5⟩
  · exact ⟨k, r, T, h1, hT, h2⟩

lemma sub_sound {Ct : List ℕ} (L : List ℕ) : ∀ (U : List ℕ) r k (K : ℕ → Bool), FO G v m g U r →
    (L ++ U).Subperm Ct → KO G v m g Ct k → sub L r k K = true →
      ∃ k', K k' = true ∧ KO G v m g Ct k' := by
  induction L with
  | nil => exact fun U r k K _ _ hk h => ⟨k, h, hk⟩
  | cons o L ih =>
    intro U r k K hr hU hk h
    cases r with
    | nil => exact ⟨k, h, hk⟩
    | cons t ts =>
      have hU' : (L ++ o :: U).Subperm Ct := List.perm_middle.subperm.trans hU
      have hoU : (o :: U).Subperm Ct := ((List.sublist_append_right L (o :: U)).subperm).trans hU'
      obtain ⟨k1, h1, h2⟩ := ih U (t :: ts) k
        (fun k => force (zof o) fun Z => stepW Z (t :: ts) k [] fun k' r' => sub L r' k' K) hr
        (((List.sublist_cons_self o (L ++ U)).subperm).trans hU) hk h
      rw [force_eq] at h1
      obtain ⟨k2, r2, h3, h4, h5⟩ := stepW_ok (S := o) (t :: ts) hr k1 [] _ h1
      exact ih (o :: U) r2 k2 K (h5 (by intro t ht; simp at ht)) hU' (h4 Ct (below_of_subperm hoU) h2) h3

def two (a b : ℕ) : List ℕ := [a, b]

lemma olds_sound {S : ℕ} {r : List (List WS)} (hr : FO G v m g [S] r) {Ct : List ℕ} (C : List ℕ) :
    ∀ k T (K : ℕ → Memo → Bool), (C ++ [S]).Subperm Ct → KO G v m g Ct k → MOK G v m g two T →
      olds S r C k T K = true → ∃ k' T', K k' T' = true ∧ KO G v m g Ct k' ∧ MOK G v m g two T' := by
  induction C with
  | nil => exact fun k T K _ hk hT h => ⟨k, T, h, hk, hT⟩
  | cons o L ih =>
    intro k T K hC hk hT h
    rw [show olds S r (o :: L) k T K = force (zof o) fun Z =>
      fetch 28 o S (Nat.add S (Nat.mul 16384 o)) (stepW Z r) T fun k2 r2 T' =>
        force (Nat.xor (Nat.lor k k2) (Nat.mod (Nat.add S (Nat.mul 16384 o)) E64)) fun k' =>
          sub L r2 k' fun k'' => olds S r L k'' T' K from rfl, force_eq] at h
    obtain ⟨k2, r2, T', ⟨h1, h2⟩, h3, h4⟩ := fetch_sound (U := two) (a := o) (b := S) (stepW_ok r hr) hT h
    rw [force_eq] at h4
    have hC' : (L ++ [o, S]).Subperm Ct := List.perm_middle.subperm.trans hC
    have hoS : [o, S].Subperm Ct := ((List.sublist_append_right L [o, S]).subperm).trans hC'
    obtain ⟨k3, h5, h6⟩ := sub_sound L [o, S] r2 _ _ h2 hC' (fun f us hs u hu hm =>
      (hk.lor (h1.below (below_of_subperm hoS))) f us hs u hu (mem_tag.mp hm)) h4
    exact ih k3 T' K (((List.sublist_cons_self o (L ++ [S])).subperm).trans hC) h6 h3 h5

variable (g m) in
def TWC (C : List ℕ) (tw : List Tw) : Prop :=
  ∀ t ∈ tw, TwW g m t ∧ ∀ S ∈ C, S.testBit t.1 = S.testBit t.2.1

lemma land_shr_one (S a : ℕ) : Nat.land (Nat.shiftRight S a) 1 = (S.testBit a).toNat := by
  rw [show Nat.land (Nat.shiftRight S a) 1 = (S >>> a) &&& 1 from rfl, Nat.and_one_is_mod,
    Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (S / 2 ^ a) with h | h <;> simp [h]

lemma twF_sound {S : ℕ} {C : List ℕ} {K : List Tw → Bool} (tw : List Tw) (h : TWC m g C tw) :
    ∀ acc, TWC m g (S :: C) acc → twF S tw acc K = true → ∃ tw', K tw' = true ∧ TWC m g (S :: C) tw' := by
  induction tw with
  | nil => exact fun acc ha hK => ⟨acc, hK, ha⟩
  | cons t tw ih =>
    intro acc ha hK
    have ih := ih fun t ht => h t (List.mem_cons_of_mem _ ht)
    rw [show twF S (t :: tw) acc K = Bool.rec (twF S tw acc K) (twF S tw (t :: acc) K)
      (Nat.beq (Nat.land (Nat.shiftRight S t.1) 1) (Nat.land (Nat.shiftRight S t.2.1) 1)) from rfl,
      brec_eq] at hK
    split_ifs at hK with hb
    · refine ih _ (fun t' ht' => ?_) hK
      rcases List.mem_cons.mp ht' with rfl | ht'
      · refine ⟨(h _ List.mem_cons_self).1, fun S' hS' => ?_⟩
        rcases List.mem_cons.mp hS' with rfl | hS'
        · have := Nat.eq_of_beq_eq_true hb
          rw [land_shr_one, land_shr_one] at this
          revert this
          cases S'.testBit t'.1 <;> cases S'.testBit t'.2.1 <;> simp
        · exact (h _ List.mem_cons_self).2 S' hS'
      · exact ha t' ht'
    · exact ih _ ha hK

lemma Sel.swap {f : ℕ → Fin 21} {us : List (Fin 21)} {C : List ℕ} (hs : Sel G v m g f us C)
    (hsym : ∀ i < m, ∀ j < m, (nth g i).testBit j = (nth g j).testBit i) {a b : ℕ} (hab : a < b) (hb : b < m)
    (hr : nth g a = nth g b) (hC : ∀ S ∈ C, S.testBit a = S.testBit b) :
    Sel G v m g (f ∘ Equiv.swap a b) us C ∧
      ∀ u, SwR a b (cone G m f u) (cone G m (f ∘ Equiv.swap a b) u) := by
  have hm : ∀ i < m, Equiv.swap a b i < m := by
    intro i hi
    by_cases h1 : i = a
    · subst h1; rw [Equiv.swap_apply_left]; exact hb
    · by_cases h2 : i = b
      · subst h2; rw [Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi
  have hsw : ∀ u, SwR a b (cone G m f u) (cone G m (f ∘ Equiv.swap a b) u) := by
    intro u i
    rw [Bool.eq_iff_iff, testBit_cone, testBit_cone]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hm i h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by have := hm _ h1; rwa [Equiv.swap_apply_self] at this, h2⟩
  have hrow : ∀ i < m, nth g (Equiv.swap a b i) = nth g i := by
    intro i _
    by_cases h1 : i = a
    · subst h1; rw [Equiv.swap_apply_left, hr]
    · by_cases h2 : i = b
      · subst h2; rw [Equiv.swap_apply_right, hr]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine ⟨⟨⟨⟨?_, ?_⟩, ?_, ?_, ?_⟩, hs.nodup, hs.adj, ?_⟩, hsw⟩
  · intro i hi j hj h
    exact (Equiv.swap a b).injective (hs.cfg.inj _ (hm i hi) _ (hm j hj) h)
  · intro i hi j hj hij h
    refine hs.cfg.nadj _ (hm i hi) _ (hm j hj) (fun h => hij ((Equiv.swap a b).injective h)) ?_
    rw [hrow i hi, hsym _ hi _ (hm j hj), hrow j hj, hsym _ hj _ hi]
    exact h
  · exact fun i hi => hs.cfg.ne _ (hm i hi)
  · exact fun i hi => hs.cfg.nv _ (hm i hi)
  · intro x h1 h2
    obtain ⟨i, hi, rfl⟩ := hs.cfg.surj x h1 h2
    exact ⟨Equiv.swap a b i, hm i hi, by simp⟩
  · rw [← hs.cones]
    refine List.map_congr_left fun u hu => Nat.eq_of_testBit_eq fun i => ?_
    rw [hsw u i]
    have hu' : cone G m f u ∈ C := by rw [← hs.cones]; exact List.mem_map_of_mem hu
    by_cases h1 : i = a
    · subst h1; rw [Equiv.swap_apply_left, hC _ hu']
    · by_cases h2 : i = b
      · subst h2; rw [Equiv.swap_apply_right, hC _ hu']
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]

def Sym (m : ℕ) (g : List ℕ) : Prop := ∀ i < m, ∀ j < m, (nth g i).testBit j = (nth g j).testBit i

lemma KO.clos (hsym : Sym m g) {C : List ℕ} {tw : List Tw} (ht : TWC m g C tw) {K : ℕ}
    (h : KO G v m g C K) : KO G v m g C (clos tw K) := by
  intro f us hs u hu hc
  refine clos_sound (B := fun S => ∀ f us, Sel G v m g f us C → ∀ u ∈ rest G v us, cone G m f u ≠ S)
    tw (fun t h => (ht t h).1) ?_ K ?_ _ (cone_lt G m f u) hc f us hs u hu rfl
  · intro t h1 S S' _ _ hsw hB f us hs u hu he
    obtain ⟨h2, h3⟩ := hs.swap hsym (ht t h1).1.ab (ht t h1).1.bm (ht t h1).1.row (ht t h1).2
    refine hB _ us h2 u hu (Nat.eq_of_testBit_eq fun i => ?_)
    rw [h3 u i, he, hsw, Equiv.swap_apply_self]
  · exact fun S _ hS f us hs u hu he => h f us hs u hu (he ▸ hS)

lemma mem_orb {tw : List Tw} {C : List ℕ} (ht : TWC m g C tw) {S : ℕ} {B : ℕ → Prop}
    (hB : ∀ t ∈ tw, ∀ S S', S < 2 ^ m → S' < 2 ^ m → SwR t.1 t.2.1 S S' → B S → B S') (h : B S) :
    ∀ S' < 2 ^ m, Mem (orb tw S) S' → B S' := by
  refine clos_sound tw (fun t h => (ht t h).1) hB _ fun S' _ hS' => ?_
  rw [testBit_lor, testBit_low, Bool.or_false, testBit_pow2, decide_eq_true_eq] at hS'
  obtain rfl : S = S' := by have : S + 64 = S' + 64 := hS'; omega
  exact h

lemma testBit_aU (x : ℕ) (C : List ℕ) : ∀ a i, (aU x C a).testBit i = true →
    a.testBit i = true ∨ ∃ S ∈ C, S.testBit x = true ∧ S.testBit i = true := by
  induction C with
  | nil => exact fun a i h => Or.inl h
  | cons S C ih =>
    intro a i h
    rw [show aU x (S :: C) a = Bool.rec (aU x C a) (aU x C (Nat.lor a S)) (tb S x) from rfl, brec_eq,
      tb_eq] at h
    split_ifs at h with h1
    · rcases ih _ i h with h2 | ⟨T, h2, h3⟩
      · rw [testBit_lor, Bool.or_eq_true] at h2
        rcases h2 with h2 | h2
        exacts [Or.inl h2, Or.inr ⟨S, List.mem_cons_self, h1, h2⟩]
      · exact Or.inr ⟨T, List.mem_cons_of_mem _ h2, h3⟩
    · rcases ih _ i h with h2 | ⟨T, h2, h3⟩
      exacts [Or.inl h2, Or.inr ⟨T, List.mem_cons_of_mem _ h2, h3⟩]

lemma cnt_eq (p : ℕ → Bool) (n : ℕ) : cnt p n = ((Finset.range n).filter fun i => p i = true).card := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [show cnt p (n + 1) = Bool.rec (cnt p n) (Nat.succ (cnt p n)) (p n) from rfl, brec_eq,
      Finset.range_add_one, Finset.filter_insert]
    split_ifs <;> simp [ih]

lemma cP_cons (x S : ℕ) (C : List ℕ) :
    cP x (S :: C) = Bool.rec (cP x C) (Nat.succ (cP x C)) (tb S x) := rfl

lemma degB_eq {α : Type} (x : ℕ) (C : List ℕ) (K : ℕ → α) : degB g m x C K = K (dB g m x C) := by
  have key : ∀ (C : List ℕ) a b (K : ℕ → ℕ → α), around x C a b K = K (aU x C a) (b + cP x C) := by
    intro C
    induction C with
    | nil => exact fun a b K => rfl
    | cons S C ih =>
      intro a b K
      rw [show around x (S :: C) a b K = Bool.rec (around x C a b K) (force (Nat.lor a S) fun a' =>
        force (Nat.succ b) fun b' => around x C a' b' K) (tb S x) from rfl,
        show aU x (S :: C) a = Bool.rec (aU x C a) (aU x C (Nat.lor a S)) (tb S x) from rfl, cP_cons,
        force_eq, force_eq, ih, ih]
      cases tb S x
      · rfl
      · change K _ (Nat.succ b + cP x C) = K _ (b + Nat.succ (cP x C))
        rw [Nat.succ_add_eq_add_succ]
  rw [degB, key, force_eq, force_eq, Nat.zero_add]; rfl

lemma dB_eq (x : ℕ) (C : List ℕ) : dB g m x C =
    cnt (tb (minus (nth g x) (aU x C 0))) m + C.countP fun S => S.testBit x := by
  have : ∀ C : List ℕ, cP x C = C.countP fun S => S.testBit x := by
    intro C
    induction C with
    | nil => rfl
    | cons S C ih =>
      rw [List.countP_cons, ← ih, ← tb_eq, cP_cons]
      cases tb S x <;> rfl
  rw [← this]; rfl

lemma deg_le (tri : Tri G) {f : ℕ → Fin 21} {us : List (Fin 21)} {C : List ℕ} (hs : Sel G v m g f us C)
    {x : ℕ} (hx : x < m) : G.degree (f x) ≤
      dB g m x C + ((rest G v us).filter fun u => (cone G m f u).testBit x = true).card := by
  let A : Finset (Fin 21) := ((Finset.range m).filter fun i =>
    tb (minus (nth g x) (aU x C 0)) i = true).image f
  let B : Finset (Fin 21) := us.toFinset.filter fun u => (cone G m f u).testBit x = true
  let D : Finset (Fin 21) := (rest G v us).filter fun u => (cone G m f u).testBit x = true
  have hsub : G.neighborFinset (f x) ⊆ A ∪ B ∪ D := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    by_cases hv : G.Adj v y
    · have hc : (cone G m f y).testBit x = true := testBit_cone.mpr ⟨hx, hy.symm⟩
      by_cases hu : y ∈ us
      · exact Finset.mem_union_left _ (Finset.mem_union_right _ (by simp [B, hu, hc]))
      · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨mem_rest.mpr ⟨hv, hu⟩, hc⟩)
    · have hne : y ≠ v := by rintro rfl; exact hs.cfg.nv x hx hy.symm
      obtain ⟨j, hj, rfl⟩ := hs.cfg.surj y hne hv
      refine Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, ?_, rfl⟩))
      rw [Finset.mem_filter, Finset.mem_range, tb_eq, testBit_minus]
      have hxj : x ≠ j := by rintro rfl; exact G.irrefl hy
      refine ⟨hj, ?_⟩
      have h1 : (nth g x).testBit j = true := by
        by_contra h
        exact hs.cfg.nadj x hx j hj hxj (by simpa using h) hy
      have h2 : (aU x C 0).testBit j = false := by
        by_contra h
        rcases testBit_aU x C 0 j (by simpa using h) with h | ⟨S, h3, h4, h5⟩
        · simp at h
        · rw [← hs.cones, List.mem_map] at h3
          obtain ⟨u, -, rfl⟩ := h3
          exact tri u _ _ (testBit_cone.mp h4).2 (testBit_cone.mp h5).2 hy
      rw [h1, h2]; rfl
  have h1 : A.card ≤ cnt (tb (minus (nth g x) (aU x C 0))) m := by
    rw [cnt_eq]; exact Finset.card_image_le
  have h2 : B.card = C.countP fun S => S.testBit x := by
    rw [← hs.cones, List.countP_map, List.countP_eq_length_filter,
      ← List.toFinset_card_of_nodup (hs.nodup.filter _), List.toFinset_filter]
    rfl
  have h3 := Finset.card_le_card hsub
  have h4 := Finset.card_union_le (A ∪ B) D
  have h5 := Finset.card_union_le A B
  rw [SimpleGraph.card_neighborFinset_eq_degree] at h3
  rw [dB_eq]
  change _ ≤ _ + D.card
  omega

variable (G v m g) in
def Cl (k : ℕ) (C : List ℕ) (c : ℕ) : Prop := ∀ f us, Sel G v m g f us C → (rest G v us).card = k →
  (∀ u ∈ rest G v us, Mem c (cone G m f u)) → False

def one (a _ : ℕ) : List ℕ := [a]

variable (G v m g) in
def Nice (T T2 : Memo) : Prop := MOK G v m g one T ∧ MOK G v m g two T2

variable (G v m g) in
def NdOK (k : ℕ) (nd : Nd) : Prop := ∀ C tw kl c D T T2 (K : Cont), nd C tw kl c D T T2 K = true →
  TWC m g C tw → KO G v m g C kl → Nice G v m g T T2 →
  Cl G v m g k C c ∧ ∃ D' T' T2', Nice G v m g T' T2' ∧ K D' T' T2' = true

variable (G v m g) in
def ChOK (k : ℕ) (C : List ℕ) (rc : ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool) : Prop :=
  ∀ S c D T T2 (K : Cont), Nice G v m g T T2 → rc S c D T T2 K = true →
    Cl G v m g k (S :: C) c ∧ ∃ D' T' T2', Nice G v m g T' T2' ∧ K D' T' T2' = true

lemma child_sound {k : ℕ} {nd : Nd} (hnd : NdOK G v m g k nd) {fs : Fs} (hf : ∀ b ∈ fs, FO G v m g [] b.2)
    {C : List ℕ} {tw : List Tw} (htw : TWC m g C tw) : ChOK G v m g k C (child m fs nd C tw) := by
  intro S c D T T2 K hT h
  rw [child, force_eq] at h
  obtain ⟨k0, r, T', ⟨h1, h2⟩, h3, h4⟩ := fetch_sound (U := one) (a := S) (b := 0) (stepB_ok fs hf) hT.1 h
  have hp : (C ++ [S]).Subperm (S :: C) := (List.perm_append_comm (l₁ := C) (l₂ := [S])).subperm
  have hS : [S].Subperm (S :: C) := ((List.sublist_append_right C [S]).subperm).trans hp
  obtain ⟨kl', T2', h5, h6, h7⟩ := olds_sound (S := S) h2 C k0 T2 _ hp
    (h1.below (below_of_subperm hS)) hT.2 h4
  obtain ⟨tw', h8, h9⟩ := twF_sound tw htw [] (by intro t ht; simp at ht) h5
  exact hnd _ _ _ _ _ _ _ _ h8 h9 h6 ⟨h3, h7⟩

lemma Cl.imp {k : ℕ} {C : List ℕ} {S c : ℕ} (h : Cl G v m g k (S :: C) c) {f : ℕ → Fin 21}
    {us : List (Fin 21)} (hs : Sel G v m g f us C) (hc : (rest G v us).card = k + 1)
    (hcc : ∀ u ∈ rest G v us, Mem c (cone G m f u)) : ∀ u ∈ rest G v us, cone G m f u ≠ S := by
  intro u hu he
  refine h f (u :: us) ⟨hs.cfg, List.nodup_cons.mpr ⟨(mem_rest.mp hu).2, hs.nodup⟩, ?_, ?_⟩ ?_ ?_
  · intro w hw
    rcases List.mem_cons.mp hw with rfl | hw
    exacts [(mem_rest.mp hu).1, hs.adj w hw]
  · rw [List.map_cons, hs.cones, he]
  · rw [rest_cons, Finset.card_erase_of_mem hu, hc]; rfl
  · intro w hw
    rw [rest_cons] at hw
    exact hcc w (Finset.mem_of_mem_erase hw)

lemma empty_td {td S : ℕ} (h : Nat.ble td 18446744073709551615 = true) : ¬ Mem td S := by
  intro hm
  have h1 : 2 ^ (S + 64) ≤ td := Nat.ge_two_pow_of_testBit hm
  have h2 : 2 ^ 64 ≤ 2 ^ (S + 64) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h3 : td ≤ 18446744073709551615 := Nat.ble_eq.mp h
  norm_num at h2
  omega

lemma loop_sound (hsym : Sym m g) {k : ℕ} {C : List ℕ} {tw : List Tw} (ht : TWC m g C tw)
    {rc : ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool} {K : Cont} (hrc : ChOK G v m g k C rc) (n : ℕ) :
    ∀ td c D T T2, Nice G v m g T T2 → loop tw rc K n td c D T T2 = true →
      (∀ f us, Sel G v m g f us C → (rest G v us).card = k + 1 →
        (∀ u ∈ rest G v us, Mem c (cone G m f u)) → ∀ u ∈ rest G v us, ¬ Mem td (cone G m f u)) ∧
      ∃ D' T' T2', Nice G v m g T' T2' ∧ K D' T' T2' = true := by
  induction n with
  | zero => intro td c D T T2 _ h; exact absurd h Bool.false_ne_true
  | succ n ih =>
    intro td c D T T2 hT h
    rw [show loop tw rc K (n + 1) td c D T T2 = Bool.rec
      (force (top td) fun S => rc S c D T T2 fun D' T' T2' =>
        Bool.rec false (force (orb tw S) fun O => force (minus td O) fun td' =>
          force (minus c O) fun c' => loop tw rc K n td' c' D' T' T2') (Nat.beq (clos tw c) c))
      (K D T T2) (Nat.ble td 18446744073709551615) from rfl, brec_eq] at h
    split_ifs at h with h0
    · exact ⟨fun _ _ _ _ _ _ _ => empty_td h0, D, T, T2, hT, h⟩
    rw [force_eq] at h
    generalize top td = S at h
    obtain ⟨h1, D1, T1, T21, hT1, h2⟩ := hrc S c D T T2 _ hT h
    rw [brec_true] at h2
    simp only [force_eq] at h2
    obtain ⟨hinv, h2⟩ := h2
    have hinv := Nat.eq_of_beq_eq_true hinv
    obtain ⟨h3, h4⟩ := ih _ _ _ _ _ hT1 h2
    refine ⟨?_, h4⟩
    have hO : ∀ f us, Sel G v m g f us C → (rest G v us).card = k + 1 →
        (∀ u ∈ rest G v us, Mem c (cone G m f u)) →
        ∀ u ∈ rest G v us, ¬ Mem (orb tw S) (cone G m f u) := by
      intro f us hs hc hcc u hu hO
      refine mem_orb (B := fun S => ∀ f us, Sel G v m g f us C → (rest G v us).card = k + 1 →
        (∀ u ∈ rest G v us, Mem c (cone G m f u)) → ∀ u ∈ rest G v us, cone G m f u ≠ S)
        ht ?_ (fun f us hs hc hcc => h1.imp hs hc hcc) _ (cone_lt G m f u) hO f us hs hc hcc u hu rfl
      intro t h1 S S' _ _ hsw hB f us hs hc hcc u hu he
      obtain ⟨h2, h3⟩ := hs.swap hsym (ht t h1).1.ab (ht t h1).1.bm (ht t h1).1.row (ht t h1).2
      refine hB _ us h2 hc (fun w hw => ?_) u hu (Nat.eq_of_testBit_eq fun i => ?_)
      · rw [← hinv]
        exact clos_complete tw (fun t h => (ht t h).1) c _ _ (cone_lt G m f w) (cone_lt _ _ _ _)
          ⟨t, h1, h3 w⟩ (hcc w hw)
      · rw [h3 u i, he, hsw, Equiv.swap_apply_self]
    intro f us hs hc hcc u hu hm
    exact h3 f us hs hc (fun w hw => mem_minus.mpr ⟨hcc w hw, hO f us hs hc hcc w hw⟩) u hu
      (mem_minus.mpr ⟨hm, hO f us hs hc hcc u hu⟩)

lemma node_sound (tri : Tri G) (hsym : Sym m g) {d : ℕ} (hd : ∀ x, d ≤ G.degree x) {vs : List ℕ}
    (hvs : ∀ x < m, ∀ S < 2 ^ m, S.testBit x = true → Mem (nth vs x) S) {fs : Fs}
    (hf : ∀ b ∈ fs, FO G v m g [] b.2) (k : ℕ) : NdOK G v m g k (node g m d vs fs k) := by
  induction k with
  | zero => intro C tw kl c D T T2 K h; exact absurd h Bool.false_ne_true
  | succ k ih =>
    intro C tw kl c D T T2 K h htw hkl hT
    rw [show node g m d vs fs (k + 1) C tw kl c D T T2 K =
      Bool.rec (force (Nat.mod D (Nat.succ m)) fun x => force (Nat.div D (Nat.succ m)) fun D' =>
      degB g m x C fun b =>
      Bool.rec (K D' T T2)
        (Bool.rec false
          (force (clos tw kl) fun kl' => force (Nat.xor (minus c kl') (Nat.mod D' E64)) fun c' =>
           force (Bool.rec c' (Nat.land c' (nth vs x)) (Nat.ble (Nat.succ x) m)) fun td =>
            loop tw (child m fs (node g m d vs fs k) C tw) K 5000 td c' D' T T2)
          (Bool.rec true (Nat.ble (Nat.succ b) d) (Nat.ble (Nat.succ x) m)))
        (Bool.rec true (Nat.ble d (Nat.add b (Nat.succ k))) (Nat.ble (Nat.succ x) m)))
        false (Nat.beq D 1) from rfl, brec_eq] at h
    split_ifs at h
    rw [force_eq, force_eq, degB_eq] at h
    generalize Nat.mod D (Nat.succ m) = x at h
    generalize Nat.div D (Nat.succ m) = D' at h
    simp only [brec_eq, force_eq] at h
    have hloop := fun td h => loop_sound (G := G) (v := v) (K := K) hsym htw (child_sound ih hf htw) 5000 td
      (Nat.xor (minus c (clos tw kl)) (Nat.mod D' E64)) D' T T2 hT h
    have hcc' : ∀ f us, Sel G v m g f us C → (∀ u ∈ rest G v us, Mem c (cone G m f u)) →
        ∀ w ∈ rest G v us, Mem (Nat.xor (minus c (clos tw kl)) (Nat.mod D' E64)) (cone G m f w) :=
      fun f us hs hcc w hw => mem_tag.mpr (mem_minus.mpr ⟨hcc w hw, (hkl.clos hsym htw) f us hs w hw⟩)
    by_cases hxb : Nat.ble (Nat.succ x) m = true
    swap
    · simp only [if_neg hxb, if_true] at h
      obtain ⟨h4, h5⟩ := hloop _ h
      refine ⟨fun f us hs hc hcc => ?_, h5⟩
      obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (rest G v us).card by omega)
      exact h4 f us hs hc (hcc' f us hs hcc) u hu (hcc' f us hs hcc u hu)
    simp only [if_pos hxb] at h
    have hx : x < m := Nat.ble_eq.mp hxb
    by_cases h2 : Nat.ble d (Nat.add (dB g m x C) (Nat.succ k)) = true
    swap
    · -- the degree of vertex `x` is too small
      rw [if_neg h2] at h
      refine ⟨fun f us hs hc _ => ?_, D', T, T2, hT, h⟩
      have h4 := (hd (f x)).trans (deg_le tri hs hx)
      have h5 := Finset.card_filter_le (rest G v us) fun u => (cone G m f u).testBit x = true
      have h6 : ¬ d ≤ dB g m x C + (k + 1) := fun h => h2 (Nat.ble_eq.mpr h)
      omega
    rw [if_pos h2] at h
    by_cases h3 : Nat.ble (Nat.succ (dB g m x C)) d = true
    swap
    · rw [if_neg h3] at h
      exact absurd h Bool.false_ne_true
    rw [if_pos h3] at h
    obtain ⟨h4, h5⟩ := hloop _ h
    refine ⟨fun f us hs hc hcc => ?_, h5⟩
    have hlt : dB g m x C + 1 ≤ d := Nat.ble_eq.mp h3
    have h6 := (hd (f x)).trans (deg_le tri hs hx)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < ((rest G v us).filter fun u =>
      (cone G m f u).testBit x = true).card by omega)
    rw [Finset.mem_filter] at hu
    exact h4 f us hs hc (hcc' f us hs hcc) u hu.1
      (mem_land.mpr ⟨hcc' f us hs hcc u hu.1, hvs x hx _ (cone_lt G m f u) hu.2⟩)

end

lemma allB_iff {p : ℕ → Bool} {n : ℕ} : allB p n = true ↔ ∀ i < n, p i = true := by
  induction n with
  | zero => simp [allB]
  | succ n ih =>
    rw [show allB p (n + 1) = Bool.rec false (allB p n) (p n) from rfl, brec_true, ih]
    constructor
    · rintro ⟨h1, h2⟩ i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | rfl
      exacts [h2 i h, h1]
    · exact fun h => ⟨h n (by omega), fun i hi => h i (by omega)⟩

lemma symB_sound {g : List ℕ} {m : ℕ} (h : symB g m = true) : Sym m g := by
  have key : ∀ i < m, ∀ j < i, (nth g i).testBit j = (nth g j).testBit i := by
    intro i hi j hj
    have h1 := allB_iff.mp h i hi
    rw [force_eq] at h1
    have h2 := allB_iff.mp h1 j hj
    rw [tb_eq, tb_eq] at h2
    revert h2
    cases (nth g i).testBit j <;> cases (nth g j).testBit i <;> simp
  intro i hi j hj
  rcases lt_trichotomy i j with h1 | rfl | h1
  exacts [(key j hj i h1).symm, rfl, key i hi j h1]

lemma nth_rows (m : ℕ) (n : ℕ) : ∀ (G i : ℕ), i < n →
    nth ((Nat.rec (fun _ => []) (fun _ ih G =>
      Nat.land G (Nat.sub (Nat.pow 2 m) 1) :: force (Nat.shiftRight G m) ih) n : ℕ → List ℕ) G) i =
    Nat.land (Nat.shiftRight G (m * i)) (Nat.sub (Nat.pow 2 m) 1) := by
  induction n with
  | zero => intro G i hi; omega
  | succ n ih =>
    intro G i hi
    have e : ∀ F : ℕ → List ℕ, (Nat.land G (Nat.sub (Nat.pow 2 m) 1) :: force (Nat.shiftRight G m) F) =
        Nat.land G (Nat.sub (Nat.pow 2 m) 1) :: F (Nat.shiftRight G m) := fun F => by rw [force_eq]
    refine (congrArg (fun l => nth l i) (e _)).trans ?_
    cases i with
    | zero => rfl
    | succ i =>
      refine (ih (Nat.shiftRight G m) i (by omega)).trans ?_
      congr 1
      change (G >>> m) >>> (m * i) = G >>> (m * (i + 1))
      rw [← Nat.shiftRight_add]
      congr 1; ring

lemma testBit_rows {G m i j : ℕ} (hi : i < m) (hj : j < m) :
    (nth (rowsOf G m) i).testBit j = G.testBit (m * i + j) := by
  rw [rowsOf, nth_rows m m G i hi, testBit_land, testBit_shr,
    show Nat.sub (Nat.pow 2 m) 1 = 2 ^ m - 1 from rfl, Nat.testBit_two_pow_sub_one]
  simp [hj]

lemma na_symm : ∀ i j, NA TR 11 i j → NA TR 11 j i := by
  have key : ∀ i < 11, ∀ j < 11, (TR.getD i 0).testBit j = (TR.getD j 0).testBit i := by decide
  rintro i j ⟨h1, h2, h3, h4⟩
  exact ⟨h2, h1, h3.symm, by rw [← key i h1 j h2]; exact h4⟩

lemma na8 : ∀ i j, NA R8 8 i j → NA R8 8 j i := by
  have key : ∀ i < 8, R8.getD i 0 = 0 := by decide
  rintro i j ⟨h1, h2, h3, h4⟩
  exact ⟨h2, h1, h3.symm, by rw [key j h2, Nat.zero_testBit]⟩

section
variable {G : SimpleGraph (Fin 21)} {v : Fin 21} {m : ℕ} {g : List ℕ} {d : ℕ}

def No (G : SimpleGraph (Fin 21)) (R : List ℕ) (r : ℕ) : Prop := R.length = r ∧
  (∀ i j, NA R r i j → NA R r j i) ∧ ¬ ∃ h : ℕ → Fin 21, (∀ i < r, ∀ j < r, h i = h j → i = j) ∧
    ∀ i j, NA R r i j → ¬ G.Adj (h i) (h j)

lemma eok_fact (hG : Ctx G v d) {R : List ℕ} {r : ℕ} (hR : No G R r) {q : ℕ} {ps : List ℕ} {t : List Slot} (E : EOK R r true g m q ps t) :
    VT G v m g [] (t.map cv) := by
  intro f us hs
  refine cv_fact E.wf (fact_of t _ fun ws h1 h2 h3 => hR.2.2 ?_)
  have hadj : ∀ w ∈ ws, G.Adj v w := fun w hw => (mem_rest.mp (h2 w hw)).1
  obtain ⟨h, p1, p2, -⟩ := place hG.tri hR.2.1 E hs.cfg.toBase (v := v) ws (h3.length_eq.trans E.tlen) h1
    (fun _ => ⟨fun i hi => ⟨hs.cfg.ne i hi, hs.cfg.nv i hi⟩, fun u hu h => G.irrefl (h ▸ hadj u hu)⟩)
    (fun u hu i hi h => hs.cfg.nv i hi (h ▸ hadj u hu))
    (fun u hu w hw => hG.tri v u w (hadj u hu) (hadj w hw)) (fun s hs => forall₂_getD h3 s (by rw [E.tlen]; exact hs))
  exact ⟨h, p1, p2⟩

variable (G v m g) in
def Inv (k : ℕ) (ts : List (List Slot)) : Prop := KO G v m g [] k ∧ FO G v m g [] (ts.map fun t => t.map cv)

lemma facts_sound (hG : Ctx G v d) {R : List ℕ} {r : ℕ} (hR : No G R r) (hm : m < 20) (es : List EN) :
    ∀ k ts (K : ℕ → List (List Slot) → Bool), Inv G v m g k ts →
      facts (pats R r) r true g m es k ts K = true → ∃ k' ts', K k' ts' = true ∧ Inv G v m g k' ts' := by
  induction es with
  | nil => exact fun k ts K h h1 => ⟨k, ts, h1, h⟩
  | cons x es ih =>
    intro k ts K hI h
    rcases entry_spec (R := R) (n := r) hR.1 hm h with h | ⟨ps, t, E, h⟩
    · exact ih _ _ _ hI h
    have hF := eok_fact hG hR E
    have hw : WF m (t.map cv) := cv_wf hm.le E.wf
    match t, hF, hw, h with
    | [], _, _, h => exact ih _ _ _ hI h
    | [s], hF, hw, h =>
      change force _ (fun k' => facts (pats R r) r true g m es k' ts K) = true at h
      rw [force_eq] at h
      refine ih _ _ _ ⟨fun f us hs u hu hx => ?_, hI.2⟩ h
      exact (mem_lor.mp (mem_tag.mp hx)).elim (hI.1 f us hs u hu) (hF f us hs u hu)
    | s :: s' :: r', hF, hw, h =>
      refine ih _ _ _ ⟨hI.1, fun t ht => ?_⟩ h
      rw [List.map_cons] at ht
      rcases List.mem_cons.mp ht with rfl | ht
      exacts [⟨hF, hw⟩, hI.2 t ht]

lemma sizes_spec (i : ℕ) : (sizes i).length = 8 ∧ ∀ j < 8, ∀ S < 2 ^ i, cnt (tb S) i = j →
    (nth (sizes i) j).testBit S = true := by
  have aux : ∀ (p : ℕ) (l : List ℕ) (prev : ℕ),
      ((List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x) l :
        ℕ → List ℕ) prev).length = l.length ∧ ∀ j < l.length,
      nth ((List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x) l :
        ℕ → List ℕ) prev) j = Nat.lor (nth l j) (Nat.shiftLeft (nth (prev :: l) j) p) := by
    intro p l
    induction l with
    | nil => exact fun prev => ⟨rfl, fun j hj => by simp at hj⟩
    | cons x l ih =>
      intro prev
      obtain ⟨h1, h2⟩ := ih x
      refine ⟨by simpa using h1, fun j hj => ?_⟩
      cases j with
      | zero => rfl
      | succ j => exact h2 j (by simpa using hj)
  induction i with
  | zero =>
    refine ⟨rfl, fun j hj S hS h => ?_⟩
    obtain rfl : S = 0 := by simpa using hS
    obtain rfl : 0 = j := h
    rfl
  | succ i ih =>
    have e : sizes (i + 1) = (List.rec (fun _ => []) (fun x _ ih prev =>
        Nat.lor x (Nat.shiftLeft prev (Nat.pow 2 i)) :: ih x) (sizes i) : ℕ → List ℕ) 0 := by
      rw [show sizes (i + 1) = force (Nat.pow 2 i) fun p =>
        nfN ((List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x)
          (sizes i) : ℕ → List ℕ) 0) fun l => l from rfl, force_eq, nfN_eq]
    obtain ⟨h1, h2⟩ := aux (Nat.pow 2 i) (sizes i) 0
    rw [e]
    refine ⟨h1.trans ih.1, fun j hj S hS h => ?_⟩
    rw [h2 j (by rw [ih.1]; exact hj), testBit_lor, testBit_shl, Bool.or_eq_true, Bool.and_eq_true,
      decide_eq_true_eq]
    rw [show cnt (tb S) (i + 1) = Bool.rec (cnt (tb S) i) (Nat.succ (cnt (tb S) i)) (tb S i) from rfl,
      brec_eq, tb_eq] at h
    by_cases hlt : S < 2 ^ i
    · rw [if_neg (by rw [Nat.testBit_lt_two_pow hlt]; simp)] at h
      exact Or.inl (ih.2 j hj S hlt h)
    · obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le (Nat.not_lt.mp hlt)
      have hT : T < 2 ^ i := by rw [pow_succ] at hS; omega
      rw [if_pos (by rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hT]; rfl)] at h
      have hc : cnt (tb (2 ^ i + T)) i = cnt (tb T) i := by
        rw [cnt_eq, cnt_eq]
        congr 1
        refine Finset.filter_congr fun x hx => ?_
        rw [tb_eq, tb_eq, Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hx)]
      rw [hc] at h
      obtain rfl : cnt (tb T) i + 1 = j := h
      refine Or.inr ⟨Nat.le_add_right _ _, ?_⟩
      rw [show 2 ^ i + T - Nat.pow 2 i = T by change 2 ^ i + T - 2 ^ i = T; omega]
      exact ih.2 _ (by omega) T hT rfl

lemma szUnion_spec (sz : List ℕ) (lo : ℕ) (hi : ℕ) : ∀ j, lo ≤ j → j < hi → ∀ S,
    (nth sz j).testBit S = true → (szUnion sz lo hi).testBit S = true := by
  induction hi with
  | zero => intro j _ hj; omega
  | succ hi ih =>
    intro j h1 h2 S h
    rw [show szUnion sz lo (hi + 1) = Bool.rec (szUnion sz lo hi) (Nat.lor (szUnion sz lo hi) (sz.getD hi 0))
      (Nat.ble lo hi) from rfl, brec_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.mp h2 with h3 | rfl
    · have := ih j h1 h3 S h
      split_ifs
      exacts [by rw [testBit_lor, this, Bool.true_or], this]
    · rw [if_pos (Nat.ble_eq.mpr h1), testBit_lor, ← nth_eq, h, Bool.or_true]

lemma closed_spec {S : ℕ} (n : ℕ) : ∀ c, Mem c S →
    (∀ y < n, ¬ Bad m (Nat.lor (nth g y) (Nat.pow 2 y)) 0 S) → Mem (closed g m n c) S := by
  induction n with
  | zero => exact fun c h _ => h
  | succ n ih =>
    intro c h h1
    rw [show closed g m (n + 1) c = force (minus c (prod (Nat.pow 7 n) (Nat.lor (nth g n) (Nat.pow 2 n)) 0 m))
      (closed g m n) from rfl, force_eq]
    refine ih _ ?_ fun y hy => h1 y (by omega)
    refine mem_minus.mpr ⟨h, fun hc => h1 n (by omega) ?_⟩
    rw [Mem, testBit_prod] at hc
    exact hc.2

lemma cone_card (hG : Ctx G v d) {f : ℕ → Fin 21} (hf : Cfg G v m g f) {u : Fin 21} (hu : G.Adj v u) :
    cnt (tb (cone G m f u)) m + 1 = G.degree u := by
  have e : G.neighborFinset u = insert v (((Finset.range m).filter fun i =>
      tb (cone G m f u) i = true).image f) := by
    ext w
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hw
      by_cases hv : w = v
      · exact Or.inl hv
      · obtain ⟨i, hi, rfl⟩ := hf.surj w hv (hG.tri u w v hw hu.symm |> fun h h' => h h'.symm)
        refine Or.inr ⟨i, ?_, rfl⟩
        rw [Finset.mem_filter, Finset.mem_range, tb_eq, testBit_cone]
        exact ⟨hi, hi, hw⟩
    · rintro (rfl | ⟨i, hi, rfl⟩)
      · exact hu.symm
      · rw [Finset.mem_filter, tb_eq, testBit_cone] at hi
        exact hi.2.2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, e, Finset.card_insert_of_notMem, cnt_eq,
    Finset.card_image_of_injOn]
  · intro i hi j hj h
    simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
    exact hf.inj i hi.1 j hj.1 h
  · intro h
    obtain ⟨i, hi, h⟩ := Finset.mem_image.mp h
    exact hf.ne i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1) h

lemma cone_start (hG : Ctx G v d) {f : ℕ → Fin 21} (hf : Cfg G v m g f) {u : Fin 21} (hu : G.Adj v u) :
    Mem (closed g m m (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion (sizes m) (d - 1) 7) 64)))
      (cone G m f u) := by
  have hc := cone_card hG hf hu
  have h1 := hG.max u
  have h2 := hG.min u
  have h0 := szUnion_spec (sizes m) (d - 1) 7 (cnt (tb (cone G m f u)) m) (by omega) (by omega) _
    ((sizes_spec m).2 (cnt (tb (cone G m f u)) m) (by omega) _ (cone_lt _ _ _ _) rfl)
  refine closed_spec m _ (mem_lor.mpr (Or.inr ?_)) fun y hy hb => ?_
  · rw [Mem, testBit_shl, Nat.add_sub_cancel, h0]; simp
  have h3 : ¬ G.Adj u (f y) := by
    intro h
    have := hb y hy (by rw [testBit_lor, testBit_pow2]; simp)
    rw [testBit_cone.mpr ⟨hy, h⟩, Nat.zero_testBit] at this
    exact absurd this (by simp)
  obtain ⟨z, h4, h5⟩ := hG.mtf u (f y) (fun h => hf.nv y hy (h ▸ hu)) h3
  obtain ⟨k, hk, rfl⟩ := hf.surj z (fun h => hf.nv y hy (h ▸ h5.symm)) (fun h => hG.tri v u z hu h h4)
  have h6 : (nth g y).testBit k = true := by
    by_contra h
    exact hf.nadj y hy k hk (fun h' => G.irrefl (h' ▸ h5)) (by simpa using h) h5
  have := hb k hk (by rw [testBit_lor, h6, Bool.true_or])
  rw [testBit_cone.mpr ⟨hk, h4⟩, Nat.zero_testBit] at this
  exact absurd this (by simp)

lemma vs_spec (m : ℕ) (n : ℕ) : ∀ acc : List ℕ, ∀ x,
    nth ((Nat.rec (fun acc => acc) (fun x ih acc =>
      ih (prod 18446744073709551615 (Nat.pow 2 x) (Nat.pow 2 x) m :: acc)) n : List ℕ → List ℕ) acc) x =
      if x < n then prod 18446744073709551615 (Nat.pow 2 x) (Nat.pow 2 x) m else nth acc (x - n) := by
  induction n with
  | zero => intro acc x; rfl
  | succ n ih =>
    intro acc x
    refine (ih _ x).trans ?_
    rcases lt_trichotomy x n with h | rfl | h
    · rw [if_pos h, if_pos (by omega)]
    · rw [if_neg (by omega), if_pos (by omega), Nat.sub_self]; rfl
    · rw [if_neg (by omega), if_neg (by omega), show x - n = (x - (n + 1)) + 1 by omega]; rfl

lemma vsets_spec {x S : ℕ} (hx : x < m) (hS : S < 2 ^ m) (h : S.testBit x = true) :
    Mem (nth (vsets m) x) S := by
  rw [vsets, vs_spec, if_pos hx, Mem, testBit_prod]
  refine ⟨hS, fun i _ hi => ?_⟩
  rw [hi]
  rw [testBit_pow2, decide_eq_true_eq] at hi
  exact hi ▸ h

lemma root_sound (hG : Ctx G v d) (hdeg : G.degree v = d) (hd : 0 < d) (hm : m < 20) {G0 x : ℕ}
    {gs : GS} {K : List ℕ → List ℕ → List Tw → Fs → ℕ → ℕ → Bool}
    (h : root m d G0 gs x false K = true) : ∃ vs tw fs td c, K (rowsOf G0 m) vs tw fs td c = true ∧
      Sym m (rowsOf G0 m) ∧ TWC m (rowsOf G0 m) [] tw ∧ (∀ b ∈ fs, FO G v m (rowsOf G0 m) [] b.2) ∧
      (∀ x < m, ∀ S < 2 ^ m, S.testBit x = true → Mem (nth vs x) S) ∧
      ∀ f, Cfg G v m (rowsOf G0 m) f → (∀ u, G.Adj v u → Mem c (cone G m f u)) ∧
        ∃ u, G.Adj v u ∧ Mem td (cone G m f u) := by
  rw [root, nfN_eq, nfN_eq, nfN_eq, force_eq, nfN_eq, brec_true, brec_true] at h
  obtain ⟨hsym, hx, h⟩ := h
  obtain ⟨tw, h1, h2⟩ := twins_sound m le_rfl [] (by simp) h
  obtain ⟨kl0, ts0, h3, h4⟩ := facts_sound hG ⟨rfl, na_symm, hG.noemb⟩ hm gs.1 0 [] _
    (⟨KO.zero, by intro t ht; simp at ht⟩ : Inv G v m (rowsOf G0 m) 0 []) h1
  rw [nfN_eq] at h3
  obtain ⟨kl, ts, h3, h4, h5⟩ := facts_sound hG ⟨rfl, na8, hG.noind⟩ hm gs.2 kl0 ts0 _ h4 h3
  rw [toWs_eq] at h3
  obtain ⟨fs, h6, h7⟩ := bundle_ok (G := G) (v := v) (g := rowsOf G0 m) (C := [])
    ((ts.map fun t => t.map cv).reverse ++ []) (fun t ht => h5 t (by simpa using ht)) _ _ [] []
    (by intro t ht; simp at ht) (by simp) h3
  simp only [force_eq] at h6
  have htw : TWC m (rowsOf G0 m) [] tw := fun t ht => ⟨h2 t ht, by simp⟩
  refine ⟨_, tw, fs, _, _, h6, symB_sound hsym, htw, h7, fun x hx S hS h => vsets_spec hx hS h, ?_⟩
  intro f hf
  have hs : Sel G v m (rowsOf G0 m) f [] [] := ⟨hf, by simp, by simp, rfl⟩
  have hc : ∀ u, G.Adj v u → Mem (minus (closed (rowsOf G0 m) m m (Nat.lor 18446744073709551615
      (Nat.shiftLeft (szUnion (sizes m) (d - 1) 7) 64))) (clos tw kl)) (cone G m f u) := fun u hu =>
    mem_minus.mpr ⟨cone_start hG hf hu,
      h4.clos (symB_sound hsym) htw f [] hs u (mem_rest.mpr ⟨hu, by simp⟩)⟩
  refine ⟨hc, ?_⟩
  rw [brec_eq] at hx ⊢
  by_cases hxb : Nat.ble (Nat.succ x) m = true
  · rw [if_pos hxb] at hx ⊢
    have hxm : x < m := Nat.ble_eq.mp hxb
    have hxd : dB (rowsOf G0 m) m x [] + 1 ≤ d := Nat.ble_eq.mp hx
    have h6 := (hG.min (f x)).trans (deg_le hG.tri hs hxm)
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < ((rest G v []).filter fun u =>
      (cone G m f u).testBit x = true).card by omega)
    rw [Finset.mem_filter] at hu
    have hu1 := (mem_rest.mp hu.1).1
    exact ⟨u, hu1, mem_land.mpr ⟨hc u hu1, vsets_spec hxm (cone_lt G m f u) hu.2⟩⟩
  · rw [if_neg hxb]
    obtain ⟨u, hu⟩ := Finset.card_pos.mp (show 0 < (G.neighborFinset v).card by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hdeg]; exact hd)
    have hu1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hu
    exact ⟨u, hu1, hc u hu1⟩

def Ex (g : List ℕ) (m S S' : ℕ) : Prop :=
  ∃ a b, a < b ∧ b < m ∧ nth g a = nth g b ∧ SwR a b S S'

variable (G v m g) in
def Av (f : ℕ → Fin 21) (l : List ℕ) : Prop :=
  ∀ u, G.Adj v u → ∀ S ∈ l, ¬ Relation.ReflTransGen (Ex g m) S (cone G m f u)

lemma orb_ex {tw : List Tw} (ht : TWC m g [] tw) {S S' : ℕ} (hS' : S' < 2 ^ m) (h : Mem (orb tw S) S') :
    Relation.ReflTransGen (Ex g m) S S' :=
  mem_orb (B := fun S' => Relation.ReflTransGen (Ex g m) S S') ht
    (fun t h1 _ _ _ _ hsw hB => hB.tail ⟨t.1, t.2.1, (ht t h1).1.ab, (ht t h1).1.bm, (ht t h1).1.row, hsw⟩)
    Relation.ReflTransGen.refl S' hS' h

lemma skip_sound {tw : List Tw} (ht : TWC m g [] tw) {K : ℕ → ℕ → Bool} (l : List ℕ) : ∀ td c,
    skip tw l td c K = true → ∃ td' c', K td' c' = true ∧ ∀ f, Av G v m g f l → ∀ u, G.Adj v u →
      (Mem c (cone G m f u) → Mem c' (cone G m f u)) ∧ (Mem td (cone G m f u) → Mem td' (cone G m f u)) := by
  induction l with
  | nil => exact fun td c h => ⟨td, c, h, fun _ _ _ _ => ⟨id, id⟩⟩
  | cons S l ih =>
    intro td c h
    rw [show skip tw (S :: l) td c K = force (orb tw S) fun O => force (minus td O) fun td' =>
      force (minus c O) fun c' => skip tw l td' c' K from rfl, force_eq, force_eq, force_eq] at h
    obtain ⟨td', c', h1, h2⟩ := ih _ _ h
    refine ⟨td', c', h1, fun f hf u hu => ?_⟩
    obtain ⟨h3, h4⟩ := h2 f (fun u hu S hS => hf u hu S (List.mem_cons_of_mem _ hS)) u hu
    have h5 : ¬ Mem (orb tw S) (cone G m f u) := fun h =>
      hf u hu S List.mem_cons_self (orb_ex ht (cone_lt _ _ _ _) h)
    exact ⟨fun h => h3 (mem_minus.mpr ⟨h, h5⟩), fun h => h4 (mem_minus.mpr ⟨h, h5⟩)⟩

lemma avoid_orbit (hsym : Sym m g) {ex : List ℕ} {S : ℕ}
    (h : ∀ f, Cfg G v m g f → Av G v m g f ex → ∀ u, G.Adj v u → cone G m f u ≠ S) :
    ∀ f, Cfg G v m g f → Av G v m g f ex → ∀ u, G.Adj v u →
      ¬ Relation.ReflTransGen (Ex g m) S (cone G m f u) := by
  have key : ∀ S', Relation.ReflTransGen (Ex g m) S S' →
      ∀ f, Cfg G v m g f → Av G v m g f ex → ∀ u, G.Adj v u → cone G m f u ≠ S' := by
    intro S' hr
    induction hr with
    | refl => exact h
    | tail _ hstep ih =>
      intro f hf hav u hu he
      obtain ⟨a, b, hab, hb, hr, hsw⟩ := hstep
      obtain ⟨h2, h3⟩ := (⟨hf, by simp, by simp, rfl⟩ : Sel G v m g f [] []).swap hsym hab hb hr (by simp)
      refine ih _ h2.cfg (fun w hw T hT hc => hav w hw T hT (hc.tail ⟨a, b, hab, hb, hr, (h3 w).symm⟩)) u hu
        (Nat.eq_of_testBit_eq fun i => ?_)
      rw [h3 u i, he, hsw, Equiv.swap_apply_self]
  exact fun f hf hav u hu hc => key _ hc f hf hav u hu rfl

lemma pick_sound (hsym : Sym m g) {tw : List Tw} (ht : TWC m g [] tw) {k : ℕ} (hdeg : G.degree v = k + 1)
    {rc : ℕ → ℕ → ℕ → Memo → Memo → Cont → Bool} (hrc : ChOK G v m g k [] rc) {K : ℕ → ℕ → Cont}
    (l : List ℕ) : ∀ ex td c D T T2, Nice G v m g T T2 → pick tw rc l K td c D T T2 = true →
      (∀ f, Cfg G v m g f → Av G v m g f ex → (∀ u, G.Adj v u → Mem c (cone G m f u)) ∧
        ∃ u, G.Adj v u ∧ Mem td (cone G m f u)) →
      (∀ f, Cfg G v m g f → Av G v m g f ex → Av G v m g f l) ∧
      ∃ td' c' D' T' T2', K td' c' D' T' T2' = true ∧ Nice G v m g T' T2' ∧
        ∀ f, Cfg G v m g f → Av G v m g f ex → (∀ u, G.Adj v u → Mem c' (cone G m f u)) ∧
          ∃ u, G.Adj v u ∧ Mem td' (cone G m f u) := by
  induction l with
  | nil => exact fun ex td c D T T2 hT h h1 => ⟨fun _ _ _ _ _ _ hS => by simp at hS, td, c, D, T, T2, h, hT, h1⟩
  | cons S l ih =>
    intro ex td c D T T2 hT h h1
    obtain ⟨h2, D1, T1, T21, hT1, h3⟩ := hrc S c D T T2 _ hT h
    rw [force_eq, force_eq, force_eq] at h3
    have hS := avoid_orbit (G := G) (v := v) hsym (ex := ex) (S := S) fun f hf hav u hu => by
      have hs : Sel G v m g f [] [] := ⟨hf, by simp, by simp, rfl⟩
      refine h2.imp hs ?_ (fun u hu => (h1 f hf hav).1 u (mem_rest.mp hu).1) u (mem_rest.mpr ⟨hu, by simp⟩)
      rw [← hdeg, ← SimpleGraph.card_neighborFinset_eq_degree, rest]; simp
    have hext : ∀ f, Cfg G v m g f → Av G v m g f ex → ∀ u, G.Adj v u → ¬ Mem (orb tw S) (cone G m f u) :=
      fun f hf hav u hu h => hS f hf hav u hu (orb_ex ht (cone_lt _ _ _ _) h)
    obtain ⟨h4, td', c', D', T', T2', h5, h6, h7⟩ := ih ex _ _ _ _ _ hT1 h3 (fun f hf hav => by
      obtain ⟨h8, u, h9, h10⟩ := h1 f hf hav
      exact ⟨fun u hu => mem_minus.mpr ⟨h8 u hu, hext f hf hav u hu⟩, u, h9,
        mem_minus.mpr ⟨h10, hext f hf hav u h9⟩⟩)
    refine ⟨fun f hf hav u hu T hT => ?_, td', c', D', T', T2', h5, h6, h7⟩
    rcases List.mem_cons.mp hT with rfl | hT
    exacts [hS f hf hav u hu, h4 f hf hav u hu T hT]

end

theorem seg_sound {m d G0 x D : ℕ} {gs : GS} {ex ks : List ℕ} {z : Bool} (hm : m < 20)
    (hd : 0 < d) (h : seg m d G0 gs x ex ks z D = true) (G : SimpleGraph (Fin 21)) (v : Fin 21)
    (hG : Ctx G v d) (hdeg : G.degree v = d) (f : ℕ → Fin 21) (hf : Cfg G v m (rowsOf G0 m) f)
    (hex : Av G v m (rowsOf G0 m) f ex) : Av G v m (rowsOf G0 m) f ks ∧ z = true := by
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, by omega⟩
  obtain ⟨vs, tw, fs, td, c, h1, hsym, htw, hfs, hvs, h2⟩ := root_sound hG hdeg hd hm h
  obtain ⟨td1, c1, h3, h4⟩ := skip_sound (G := G) (v := v) htw ex td c h1
  have hch : ChOK G v m (rowsOf G0 m) k [] (child m fs (node (rowsOf G0 m) m (k + 1) vs fs (k + 1 - 1)) [] tw) :=
    child_sound (node_sound hG.tri hsym hG.min hvs hfs k) hfs htw
  obtain ⟨h5, td2, c2, D', T', T2', h6, h7, h8⟩ := pick_sound hsym htw hdeg hch ks ex td1 c1 D .nil .nil
    ⟨trivial, trivial⟩ h3 (fun f hf hav => by
      obtain ⟨h5, u, h6, h7⟩ := h2 f hf
      exact ⟨fun u hu => (h4 f hav u hu).1 (h5 u hu), u, h6, (h4 f hav u h6).2 h7⟩)
  refine ⟨h5 f hf hex, ?_⟩
  cases z with
  | true => rfl
  | false =>
    exfalso
    obtain ⟨h9, -⟩ := loop_sound hsym htw hch 5000 td2 c2 D' T' T2' h7 h6
    obtain ⟨h10, u, h11, h12⟩ := h8 f hf hex
    have hs : Sel G v m (rowsOf G0 m) f [] [] := ⟨hf, by simp, by simp, rfl⟩
    refine h9 f [] hs ?_ (fun u hu => h10 u (mem_rest.mp hu).1) u (mem_rest.mpr ⟨h11, by simp⟩) h12
    rw [← hdeg, ← SimpleGraph.card_neighborFinset_eq_degree, rest]; simp

theorem seg_done {m d G0 x D : ℕ} {gs : GS} (hm : m < 20) (hd : 0 < d)
    (h : seg m d G0 gs x [] [] false D = true) (G : SimpleGraph (Fin 21)) (v : Fin 21)
    (hG : Ctx G v d) (hdeg : G.degree v = d) (f : ℕ → Fin 21) : ¬ Cfg G v m (rowsOf G0 m) f := fun hf =>
  absurd (seg_sound hm hd h G v hG hdeg f hf (fun _ _ _ hS => by simp at hS)).2 (by simp)

noncomputable def exr (g : List ℕ) (n S i : ℕ) : ℕ :=
  Bool.rec (Bool.rec (nth g i) (Nat.lor (minus (nth g i) S) (Nat.pow 2 n)) (tb S i)) S (Nat.beq i n)

noncomputable def exl (g : List ℕ) (n S k : ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ ih i => exr g n S i :: ih (Nat.succ i)) k

noncomputable def nb2 (X : List ℕ) (r k : ℕ) : ℕ :=
  Nat.rec 0 (fun b ih => Bool.rec ih (Nat.lor ih (nth X b)) (tb r b)) k

noncomputable def okS (g : List ℕ) (n S : ℕ) : Bool :=
  force (Nat.sub (Nat.pow 2 n) 1) fun full => allB (fun a => Bool.rec true (force (nth g a) fun q => Bool.rec
    (force (minus q S) fun r => Bool.rec false (Nat.ble (cnt (tb S) n) (Nat.succ (cnt (tb r) n)))
      (Nat.beq (Nat.land (Nat.lor (nb2 g r n) (Nat.lor r S)) full) full))
    true (Nat.beq (Nat.land q S) 0)) (tb S a)) n

noncomputable def allI (f : ℕ → ℕ → Bool) (l : List ℕ) : ℕ → Bool :=
  List.rec (fun _ => true) (fun p _ ih j => Bool.rec false (force (Nat.succ j) ih) (f j p)) l

noncomputable def fits (g : List ℕ) (n S : ℕ) (X : List ℕ) (M D : ℕ) (K : ℕ → Bool) : Bool :=
  Bool.rec (nfN (rowsOf M (Nat.succ n)) fun R => nfN (pats R (Nat.succ n)) fun P => Prod.rec (fun e D' =>
    nfN (digits (Nat.succ n) (Nat.succ n) e) fun ps => Bool.rec false (Bool.rec false (Bool.rec false (K D')
      (force (spread P ps) fun A => allI (fun j p => Nat.beq (Nat.land (blk A j) (exr g n S p)) 0) ps 0))
      (distinct ps 0)) (allN ps fun p => Nat.ble p n)) (iso X P (Nat.succ n) D)) false (Nat.beq M 0)

noncomputable def tok (g : List ℕ) (n : ℕ) (L : List ℕ) (S D : ℕ) (K : ℕ → Bool) : Bool :=
  Bool.rec (K D) (nfN (exl g n S (Nat.succ n) 0) fun X =>
    cut D 400 fun i D => force (nth L i) fun M => fits g n S X M D K) (okS g n S)

noncomputable def loopE (g : List ℕ) (n : ℕ) (L : List ℕ) (tw : List Tw) (fuel : ℕ) : ℕ → ℕ → Bool :=
  Nat.rec (fun _ _ => false) (fun _ ih c D => Bool.rec
    (force (top c) fun S => tok g n L S D fun D' =>
      force (Nat.xor (minus c (orb tw S)) (Nat.mod (Nat.mul S 0x9e3779b97f4a7c15) E64)) fun c' => ih c' D')
    true (Nat.ble c 18446744073709551615)) fuel

noncomputable def degs (sz g : List ℕ) (n : ℕ) (k : ℕ) : ℕ → ℕ :=
  Nat.rec (fun c => c) (fun i ih c => force (cnt (tb (nth g i)) n) fun r =>
    force (Nat.shiftLeft (szUnion sz (Nat.succ r) 7) 64) fun G1 =>
    force (Nat.shiftLeft (szUnion sz (Nat.succ (Nat.succ r)) 7) 64) fun G2 =>
    force (minus c (Nat.land G1 (prod 0 (Nat.pow 2 i) 0 n))) fun c1 =>
    force (minus c1 (Nat.land G2 (prod 0 (Nat.pow 2 i) (Nat.pow 2 i) n))) ih) k

def R7 : List ℕ := [0, 0, 0, 0, 0, 0, 0]

noncomputable def ext (Tb : Tab) (n : ℕ) (L sz : List ℕ) (P10 P7 : List ℕ) (full M N : ℕ) : Bool :=
  Prod.rec (fun gs D => nfN (rowsOf M n) fun g => Bool.rec false (twins g n n [] fun tw =>
    facts P10 10 false g n gs.1 0 [] fun k1 _ => facts P7 7 false g n gs.2 k1 [] fun k2 _ =>
    force (degs sz g n n (closed g n n full)) fun c => force (minus c (clos tw k2)) fun c =>
    force D fun D => loopE g n L tw 5000 c D) (symB g n)) (readG Tb M n N)

noncomputable def run (p : ℕ → ℕ → Bool) (c : ℕ) : List ℕ → List ℕ → Bool :=
  Nat.rec (fun _ _ => true) (fun _ ih L D => List.rec false (fun G L' _ => List.rec false (fun N D' _ =>
    Bool.rec false (ih L' D') (force G fun G => p G N)) D) L) c

noncomputable def dropL (a : ℕ) (L : List ℕ) : List ℕ := Nat.rec L (fun _ l => List.rec [] (fun _ r _ => r) l) a

noncomputable def exts (Tb : Tab) (n : ℕ) (L L0 D : List ℕ) (a c : ℕ) : Bool :=
  nfN (sizes n) fun sz => nfN (pats (TR.take 10) 10) fun P10 => nfN (pats R7 7) fun P7 =>
  force (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion sz 0 7) 64)) fun full => nfN L fun L =>
  run (ext Tb n L sz P10 P7 full) c (dropL a L0) (dropL a D)

noncomputable def ups (n r c : ℕ) (l : List ℕ) : ℕ → List ℕ :=
  Nat.rec (fun _ => []) (fun _ ih N => cut N r fun i N => cut N (Nat.pow 2 n) fun S N =>
    nfN (rowsOf (nth l i) n) (fun g => Nat.rec 0 (fun i ih =>
      Nat.lor ih (Nat.shiftLeft (exr g n S i) (Nat.mul i (Nat.succ n)))) (Nat.succ n)) :: ih N) c

section
variable {G : SimpleGraph (Fin 21)} {W : Finset (Fin 21)} {x : Fin 21} {n : ℕ} {g : List ℕ}

structure Env (G : SimpleGraph (Fin 21)) (W : Finset (Fin 21)) : Prop where
  tri : Tri G
  dom : ∀ a b, G.Adj a b → a ∈ W ∧ b ∈ W
  sat : ∀ a ∈ W, ∀ b ∈ W, a ≠ b → ¬ G.Adj a b → ∃ z, G.Adj a z ∧ G.Adj b z
  n10 : ¬ ∃ h : ℕ → Fin 21, (∀ i < 10, ∀ j < 10, h i = h j → i = j) ∧
    (∀ i j, NA TR 10 i j → ¬ G.Adj (h i) (h j)) ∧ ∀ i < 10, h i ∈ W
  n7 : ∀ J ⊆ W, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card ≤ 6

structure Pt (G : SimpleGraph (Fin 21)) (W : Finset (Fin 21)) (x : Fin 21) (n : ℕ) (g : List ℕ)
    (f : ℕ → Fin 21) : Prop extends Base G n g f where
  mem : ∀ i < n, f i ∈ W ∧ f i ≠ x
  xW : x ∈ W
  surj : ∀ y ∈ W, y ≠ x → ∃ i < n, f i = y
  min : ∀ y ∈ W, G.degree x ≤ G.degree y

def Goal (G : SimpleGraph (Fin 21)) (W : Finset (Fin 21)) (n : ℕ) (L : List ℕ) : Prop :=
  ∃ M ∈ L, ∃ h, Base G n (rowsOf M n) h ∧ ∀ i < n, h i ∈ W

def Bs (G : SimpleGraph (Fin 21)) (W : Finset (Fin 21)) (x : Fin 21) (n : ℕ) (g : List ℕ) (Z : Prop)
    (S : ℕ) : Prop := ∀ f, Pt G W x n g f → cone G n f x = S → Z

lemma Bs.swap {Z : Prop} (hsym : Sym n g) {t : Tw} (ht : TwW g n t) {S S' : ℕ} (hs : SwR t.1 t.2.1 S S')
    (h : Bs G W x n g Z S) : Bs G W x n g Z S' := by
  intro f hf he
  have hm : ∀ i < n, Equiv.swap t.1 t.2.1 i < n := by
    intro i hi
    have := ht.ab; have := ht.bm
    by_cases h1 : i = t.1
    · subst h1; rw [Equiv.swap_apply_left]; omega
    · by_cases h2 : i = t.2.1
      · subst h2; rw [Equiv.swap_apply_right]; omega
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]; exact hi
  have hrow : ∀ i, nth g (Equiv.swap t.1 t.2.1 i) = nth g i := by
    intro i
    by_cases h1 : i = t.1
    · subst h1; rw [Equiv.swap_apply_left, ht.row]
    · by_cases h2 : i = t.2.1
      · subst h2; rw [Equiv.swap_apply_right, ht.row]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  refine h (f ∘ Equiv.swap t.1 t.2.1) ⟨⟨?_, ?_⟩, fun i hi => hf.mem _ (hm i hi), hf.xW, ?_, hf.min⟩ ?_
  · exact fun i hi j hj h => (Equiv.swap _ _).injective (hf.inj _ (hm i hi) _ (hm j hj) h)
  · intro i hi j hj hij h
    refine hf.nadj _ (hm i hi) _ (hm j hj) (fun h => hij ((Equiv.swap _ _).injective h)) ?_
    rw [hrow i, hsym _ hi _ (hm j hj), hrow j, hsym _ hj _ hi]
    exact h
  · intro y h1 h2
    obtain ⟨i, hi, rfl⟩ := hf.surj y h1 h2
    exact ⟨Equiv.swap t.1 t.2.1 i, hm i hi, by simp⟩
  · refine Nat.eq_of_testBit_eq fun i => ?_
    have h1 : S.testBit i = S'.testBit (Equiv.swap t.1 t.2.1 i) := by rw [hs, Equiv.swap_apply_self]
    rw [h1, ← he, Bool.eq_iff_iff, testBit_cone, testBit_cone]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨hm i h1, h2⟩
    · rintro ⟨h1, h2⟩
      exact ⟨by have := hm _ h1; rwa [Equiv.swap_apply_self] at this, h2⟩

lemma clos_bs {Z : Prop} (hsym : Sym n g) {tw : List Tw} (ht : ∀ t ∈ tw, TwW g n t) {K : ℕ}
    (h : ∀ S < 2 ^ n, Mem K S → Bs G W x n g Z S) : ∀ S < 2 ^ n, Mem (clos tw K) S → Bs G W x n g Z S :=
  clos_sound tw ht (fun t h1 _ _ _ _ hs hB => hB.swap hsym (ht t h1) hs) K h

lemma facts1_sound (hE : Env G W) {Z : Prop} {R : List ℕ} {r : ℕ} (hR : R.length = r)
    (hs : ∀ i j, NA R r i j → NA R r j i)
    (hno : ¬ ∃ h : ℕ → Fin 21, (∀ i < r, ∀ j < r, h i = h j → i = j) ∧
      (∀ i j, NA R r i j → ¬ G.Adj (h i) (h j)) ∧ ∀ i < r, h i ∈ W)
    (hn : n < 20) (es : List EN) : ∀ k ts (K : ℕ → List (List Slot) → Bool),
      (∀ S < 2 ^ n, Mem k S → Bs G W x n g Z S) → facts (pats R r) r false g n es k ts K = true →
        ∃ k' ts', K k' ts' = true ∧ ∀ S < 2 ^ n, Mem k' S → Bs G W x n g Z S := by
  induction es with
  | nil => exact fun k ts K h h1 => ⟨k, ts, h1, h⟩
  | cons y es ih =>
    intro k ts K hI h
    rcases entry_spec (R := R) (n := r) hR hn h with h | ⟨ps, t, E, h⟩
    · exact ih _ _ _ hI h
    generalize y.1 = q at E
    match t, E, h with
    | [], _, h => exact ih _ _ _ hI h
    | [s], E, h =>
      change force _ (fun k' => facts (pats R r) r false g n es k' ts K) = true at h
      rw [force_eq] at h
      refine ih _ _ _ (fun S hS hm => ?_) h
      rcases mem_lor.mp (mem_tag.mp hm) with hm | hm
      · exact hI S hS hm
      intro f hf he
      obtain ⟨tg, e⟩ := E.wf s List.mem_cons_self
      rw [e, Mem, testBit_prod] at hm
      have hq : q = 1 := E.tlen.symm
      subst hq
      refine absurd ?_ hno
      obtain ⟨h, p1, p2, p3⟩ := place hE.tri hs E hf.toBase (v := x) [x] rfl (by simp) (by simp)
        (fun u hu i hi h => by
          rw [List.mem_singleton] at hu; subst hu; exact (hf.mem i hi).2 h.symm)
        (fun u hu w hw h => by
          rw [List.mem_singleton] at hu hw; subst hu hw; exact G.irrefl h)
        (fun s' hs' => by
          obtain rfl : s' = 0 := by omega
          simpa [he] using hm.2)
      refine ⟨h, p1, p2, fun i hi => ?_⟩
      rcases p3 i hi with ⟨p, hp, e⟩ | hm | hm
      · rw [e]; exact (hf.mem p hp).1
      · rw [List.mem_singleton] at hm; rw [hm]; exact hf.xW
      · simp at hm
    | s :: s' :: r', _, h => exact ih _ _ _ hI h

noncomputable def fx (f : ℕ → Fin 21) (x : Fin 21) (n i : ℕ) : Fin 21 := if i < n then f i else x

lemma exr_eq (g : List ℕ) (n S i : ℕ) : exr g n S i = if i = n then S else
    if S.testBit i = true then Nat.lor (minus (nth g i) S) (Nat.pow 2 n) else nth g i := by
  rw [exr, brec_eq, brec_eq, tb_eq]
  by_cases h : i = n
  · rw [if_pos h, if_pos (by rw [h]; exact Nat.beq_refl n)]
  · rw [if_neg h, if_neg (fun hc => h (Nat.eq_of_beq_eq_true hc))]

lemma Pt.adj (hE : Env G W) {f : ℕ → Fin 21} (hf : Pt G W x n g f) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : G.Adj (fx f x n i) (fx f x n j)) : (exr g n (cone G n f x) i).testBit j = true := by
  have hij : i ≠ j := by rintro rfl; exact G.irrefl h
  rw [exr_eq]
  rcases Nat.lt_or_eq_of_le hi with hi' | rfl
  · rw [if_neg hi'.ne]
    simp only [fx, if_pos hi'] at h
    rcases Nat.lt_or_eq_of_le hj with hj' | rfl
    · simp only [if_pos hj'] at h
      have hb : (nth g i).testBit j = true := by
        by_contra hb; exact hf.nadj i hi' j hj' hij (by simpa using hb) h
      split_ifs with hS
      · have : (cone G n f x).testBit j = false := by
          rw [← Bool.not_eq_true, testBit_cone]
          exact fun hc => hE.tri x _ _ (testBit_cone.mp hS).2 hc.2 h
        rw [testBit_lor, testBit_minus, hb, this]; rfl
      · exact hb
    · simp only [lt_irrefl, if_false] at h
      rw [if_pos (testBit_cone.mpr ⟨hi', h.symm⟩), testBit_lor, testBit_pow2]; simp
  · rw [if_pos rfl]
    have hj' : j < i := lt_of_le_of_ne hj hij.symm
    simp only [fx, lt_irrefl, if_false, if_pos hj'] at h
    exact testBit_cone.mpr ⟨hj', h⟩

lemma Pt.all {f : ℕ → Fin 21} (hf : Pt G W x n g f) {y : Fin 21} (hy : y ∈ W) :
    ∃ i ≤ n, fx f x n i = y := by
  by_cases h : y = x
  · exact ⟨n, le_rfl, by simp [fx, h]⟩
  · obtain ⟨i, hi, rfl⟩ := hf.surj y hy h
    exact ⟨i, hi.le, by simp [fx, hi]⟩

lemma Pt.fxW {f : ℕ → Fin 21} (hf : Pt G W x n g f) {i : ℕ} : fx f x n i ∈ W := by
  rw [fx]; split_ifs with h
  exacts [(hf.mem i h).1, hf.xW]

lemma Pt.fxi {f : ℕ → Fin 21} (hf : Pt G W x n g f) {i j : ℕ} (hi : i ≤ n) (hj : j ≤ n)
    (h : fx f x n i = fx f x n j) : i = j := by
  simp only [fx] at h
  split_ifs at h with h1 h2 h2
  exacts [hf.inj i h1 j h2 h, absurd h (hf.mem i h1).2, absurd h.symm (hf.mem j h2).2, by omega]

lemma Pt.deg (hE : Env G W) {f : ℕ → Fin 21} (hf : Pt G W x n g f) {i : ℕ} (hi : i ≤ n) :
    G.degree (fx f x n i) ≤ cnt (tb (exr g n (cone G n f x) i)) (n + 1) := by
  have h : G.neighborFinset (fx f x n i) ⊆ ((Finset.range (n + 1)).filter fun j =>
      tb (exr g n (cone G n f x) i) j = true).image (fx f x n) := by
    intro y hy
    rw [SimpleGraph.mem_neighborFinset] at hy
    obtain ⟨j, hj, rfl⟩ := hf.all (hE.dom _ _ hy).2
    refine Finset.mem_image.mpr ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩, rfl⟩
    rw [tb_eq]; exact hf.adj hE hi hj hy
  rw [← SimpleGraph.card_neighborFinset_eq_degree, cnt_eq]
  exact (Finset.card_le_card h).trans Finset.card_image_le

lemma Pt.degx (hE : Env G W) {f : ℕ → Fin 21} (hf : Pt G W x n g f) :
    cnt (tb (cone G n f x)) n = G.degree x := by
  have h : G.neighborFinset x = ((Finset.range n).filter fun j =>
      tb (cone G n f x) j = true).image f := by
    ext y
    rw [SimpleGraph.mem_neighborFinset, Finset.mem_image]
    constructor
    · intro hy
      obtain ⟨j, hj, rfl⟩ := hf.surj y (hE.dom _ _ hy).2 (fun h => G.irrefl (h ▸ hy))
      exact ⟨j, by rw [Finset.mem_filter, Finset.mem_range, tb_eq, testBit_cone]; exact ⟨hj, hj, hy⟩, rfl⟩
    · rintro ⟨j, hj, rfl⟩
      rw [Finset.mem_filter, tb_eq, testBit_cone] at hj
      exact hj.2.2
  rw [← SimpleGraph.card_neighborFinset_eq_degree, h, cnt_eq, Finset.card_image_of_injOn]
  intro i hi j hj h
  simp only [Finset.coe_filter, Finset.mem_range, Set.mem_ofPred_eq] at hi hj
  exact hf.inj i hi.1 j hj.1 h

lemma allI_iff (F : ℕ → ℕ → Bool) (l : List ℕ) : ∀ a, allI F l a = true →
    ∀ j < l.length, F (a + j) (l.getD j 0) = true := by
  induction l with
  | nil => intro a _ j hj; simp at hj
  | cons p l ih =>
    intro a h j hj
    rw [show allI F (p :: l) a = Bool.rec false (force (Nat.succ a) (allI F l)) (F a p) from rfl, brec_true,
      force_eq] at h
    cases j with
    | zero => exact h.1
    | succ j =>
      have := ih _ h.2 j (by simpa using hj)
      rw [show a + (j + 1) = Nat.succ a + j by omega]
      simpa using this

lemma rows_length (M n : ℕ) : (rowsOf M n).length = n := by
  have : ∀ k M, ((Nat.rec (fun _ => []) (fun _ ih G =>
      Nat.land G (Nat.sub (Nat.pow 2 n) 1) :: force (Nat.shiftRight G n) ih) k : ℕ → List ℕ) M).length = k := by
    intro k
    induction k with
    | zero => exact fun _ => rfl
    | succ k ih =>
      intro M
      change (_ :: force (Nat.shiftRight M n) _).length = _
      rw [force_eq, List.length_cons, ih]
  exact this n M

lemma testBit_nb2 (X : List ℕ) (r i : ℕ) (k : ℕ) : ∀ b < k, r.testBit b = true → (nth X b).testBit i = true →
    (nb2 X r k).testBit i = true := by
  induction k with
  | zero => intro b hb; omega
  | succ k ih =>
    intro b hb h1 h2
    rw [show nb2 X r (k + 1) = Bool.rec (nb2 X r k) (Nat.lor (nb2 X r k) (nth X k)) (tb r k) from rfl, brec_eq,
      tb_eq]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hb with h | rfl
    · split_ifs
      · rw [testBit_lor, ih b h h1 h2]; rfl
      · exact ih b h h1 h2
    · rw [if_pos h1, testBit_lor, h2, Bool.or_true]

lemma okS_sound (hE : Env G W) {f : ℕ → Fin 21} (hf : Pt G W x n g f) : okS g n (cone G n f x) = true := by
  rw [okS, force_eq, allB_iff]
  intro a ha
  rw [brec_eq]
  split_ifs with haS
  swap; · rfl
  rw [force_eq, brec_eq]
  split_ifs
  · rfl
  rw [tb_eq] at haS
  have hex : exr g n (cone G n f x) a = Nat.lor (minus (nth g a) (cone G n f x)) (Nat.pow 2 n) := by
    rw [exr_eq, if_neg ha.ne, if_pos haS]
  have hr : ∀ k < n, (exr g n (cone G n f x) a).testBit k = true →
      (minus (nth g a) (cone G n f x)).testBit k = true := by
    intro k hk h
    rw [hex, testBit_lor, testBit_pow2, decide_eq_false hk.ne', Bool.or_false] at h
    exact h
  rw [force_eq, brec_true]
  refine ⟨(Nat.beq_eq).mpr (Nat.eq_of_testBit_eq fun b => ?_), Nat.ble_eq.mpr ?_⟩
  · rw [testBit_land, show Nat.sub (Nat.pow 2 n) 1 = 2 ^ n - 1 from rfl, Nat.testBit_two_pow_sub_one]
    by_cases hb : b < n
    · rw [decide_eq_true hb, Bool.and_true, testBit_lor, testBit_lor]
      by_cases hbS : (cone G n f x).testBit b = true
      · rw [hbS]; simp
      by_cases h : G.Adj (fx f x n a) (fx f x n b)
      · rw [hr b hb (hf.adj hE ha.le hb.le h)]; simp
      obtain ⟨z, h3, h4⟩ := hE.sat _ (hf.fxW (i := a)) _ (hf.fxW (i := b))
        (fun h => hbS (hf.fxi ha.le hb.le h ▸ haS)) h
      obtain ⟨k, hk, rfl⟩ := hf.all (hE.dom _ _ h3).2
      have h5 := hf.adj hE hb.le hk h4
      rw [exr_eq, if_neg hb.ne, if_neg hbS] at h5
      have h6 := hf.adj hE hk hb.le h4.symm
      rcases Nat.lt_or_eq_of_le hk with hk | rfl
      · have h7 := hr k hk (hf.adj hE ha.le hk.le h3)
        have h8 : ¬ (cone G n f x).testBit k = true := fun h => by simp [testBit_minus, h] at h7
        rw [exr_eq, if_neg hk.ne, if_neg h8] at h6
        rw [testBit_nb2 g _ b n k hk h7 h6]
        rfl
      · rw [exr_eq, if_pos rfl] at h6
        exact absurd h6 hbS
    · rw [decide_eq_false hb, Bool.and_false]
  · have h1 := (hf.min _ hf.fxW).trans (hf.deg hE ha.le)
    rw [← hf.degx hE] at h1
    refine h1.trans ?_
    rw [show cnt (tb (exr g n (cone G n f x) a)) (n + 1) = Bool.rec (cnt (tb (exr g n (cone G n f x) a)) n)
      (Nat.succ (cnt (tb (exr g n (cone G n f x) a)) n)) (tb (exr g n (cone G n f x) a) n) from rfl]
    have h2 : cnt (tb (exr g n (cone G n f x) a)) n ≤ cnt (tb (minus (nth g a) (cone G n f x))) n := by
      rw [cnt_eq, cnt_eq]
      refine Finset.card_le_card fun k hk => ?_
      rw [Finset.mem_filter, Finset.mem_range, tb_eq] at hk ⊢
      exact ⟨hk.1, hr k hk.1 hk.2⟩
    rw [brec_eq]
    split_ifs
    exacts [Nat.succ_le_succ h2, h2.trans (Nat.le_succ _)]

lemma fits_sound (hE : Env G W) {f : ℕ → Fin 21} (hf : Pt G W x n g f) {X : List ℕ} {M D : ℕ}
    {K : ℕ → Bool} {L : List ℕ} (hn : n < 19)
    (hM : M ≠ 0 → M ∈ L) (h : fits g n (cone G n f x) X M D K = true) : Goal G W (n + 1) L := by
  rw [fits, nfN_eq, nfN_eq, brec_eq] at h
  generalize iso X (pats (rowsOf M (Nat.succ n)) (Nat.succ n)) (Nat.succ n) D = z at h
  obtain ⟨e, D'⟩ := z
  split_ifs at h with h0
  have hM := hM fun h => h0 (by rw [h]; rfl)
  dsimp only at h
  rw [nfN_eq, brec_true, brec_true, brec_true, force_eq] at h
  obtain ⟨h1, h2, h3, -⟩ := h
  generalize hps : digits (Nat.succ n) (Nat.succ n) e = ps at h1 h2 h3
  have hlen : ps.length = n + 1 := by rw [← hps, digits_length]
  rw [allN_iff] at h1
  have hnd := (distinct_spec ps 0 h2).1
  have hmem : ∀ i < n + 1, ps.getD i 0 ∈ ps := fun i hi => by
    rw [List.getD_eq_getElem _ _ (by omega)]; exact List.getElem_mem _
  have hle : ∀ i < n + 1, ps.getD i 0 ≤ n := fun i hi => Nat.ble_eq.mp (h1 _ (hmem i hi))
  have h3 := allI_iff _ ps 0 h3
  refine ⟨M, hM, fun i => fx f x n (ps.getD i 0), ⟨?_, ?_⟩, fun i _ => hf.fxW⟩
  · intro i hi j hj h
    have := hf.fxi (hle i hi) (hle j hj) h
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)] at this
    exact (List.Nodup.getElem_inj_iff hnd).mp this
  · intro i hi j hj hij hb ha
    have h4 := hf.adj hE (hle j hj) (hle i hi) ha.symm
    have h5 := Nat.eq_of_beq_eq_true (h3 j (by omega))
    have hR := rows_length M (n + 1)
    obtain ⟨p1, p2⟩ := pats_getD (rowsOf M (n + 1)) (n + 1)
    have h6 : (blk (spread (pats (rowsOf M (n + 1)) (n + 1)) ps) (0 + j)).testBit (ps.getD i 0) = true := by
      rw [testBit_blk _ _ _ (by have := hle i hi; omega), Nat.zero_add]
      refine testBit_spread _ ps i (20 * j) (by omega) (by omega) ?_
      rw [p2 i (by omega)]
      exact testBit_patOf _ i (n + 1) j hj hij.symm (by rw [← nth_eq]; exact hb)
    have h7 := congrArg (fun z => Nat.testBit z (ps.getD i 0)) h5
    simp only [testBit_land] at h7
    rw [h6, h4] at h7
    simp at h7

lemma fits_next {g : List ℕ} {n S : ℕ} {X : List ℕ} {M D : ℕ} {K : ℕ → Bool} (h : fits g n S X M D K = true) :
    ∃ D', K D' = true := by
  rw [fits, nfN_eq, nfN_eq, brec_eq] at h
  generalize iso X (pats (rowsOf M (Nat.succ n)) (Nat.succ n)) (Nat.succ n) D = z at h
  obtain ⟨e, D'⟩ := z
  split_ifs at h
  dsimp only at h
  rw [nfN_eq, brec_true, brec_true, brec_true] at h
  exact ⟨D', h.2.2.2⟩

lemma tok_sound (hE : Env G W) {L : List ℕ} {S D : ℕ} {K : ℕ → Bool} (hn : n < 19)
    (h : tok g n L S D K = true) : Bs G W x n g (Goal G W (n + 1) L) S ∧ ∃ D', K D' = true := by
  rw [tok, brec_eq, nfN_eq] at h
  split_ifs at h with h0
  · rw [cut, force_eq, force_eq, force_eq] at h
    refine ⟨fun f hf he => ?_, fits_next h⟩
    subst he
    refine fits_sound hE hf hn (fun h0 => ?_) h
    rw [nth_eq] at h0 ⊢
    by_cases hl : Nat.mod D 400 < L.length
    · rw [List.getD_eq_getElem _ _ hl]; exact List.getElem_mem _
    · exact absurd (List.getD_eq_default _ _ (Nat.not_lt.mp hl)) h0
  · refine ⟨fun f hf he => absurd ?_ h0, D, h⟩
    subst he
    exact okS_sound hE hf

lemma loopE_sound (hE : Env G W) (hsym : Sym n g) {L : List ℕ} {tw : List Tw} (ht : ∀ t ∈ tw, TwW g n t)
    (hn : n < 19) (k : ℕ) : ∀ c D, loopE g n L tw k c D = true →
      ∀ S < 2 ^ n, Mem c S → Bs G W x n g (Goal G W (n + 1) L) S := by
  induction k with
  | zero => intro c D h; exact absurd h Bool.false_ne_true
  | succ k ih =>
    intro c D h S hS hm
    rw [show loopE g n L tw (k + 1) c D = Bool.rec
      (force (top c) fun S => tok g n L S D fun D' => force (Nat.xor (minus c (orb tw S))
        (Nat.mod (Nat.mul S 0x9e3779b97f4a7c15) E64)) fun c' => loopE g n L tw k c' D') true (Nat.ble c 18446744073709551615) from rfl, brec_eq] at h
    split_ifs at h with h0
    · exfalso
      have h1 : 2 ^ (S + 64) ≤ c := Nat.ge_two_pow_of_testBit hm
      have h2 : 2 ^ 64 ≤ 2 ^ (S + 64) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have h3 : c ≤ 18446744073709551615 := Nat.ble_eq.mp h0
      norm_num at h2
      omega
    rw [force_eq] at h
    generalize top c = S0 at h
    obtain ⟨h1, D', h2⟩ := tok_sound (x := x) hE hn h
    rw [force_eq] at h2
    by_cases ho : Mem (orb tw S0) S
    · refine clos_bs hsym ht (fun S' _ hS' => ?_) S hS ho
      rw [mem_lor, Mem, Mem, testBit_low, testBit_pow2, decide_eq_true_eq] at hS'
      rcases hS' with hS' | hS'
      · obtain rfl : S0 = S' := by have : S0 + 64 = S' + 64 := hS'; omega
        exact h1
      · simp at hS'
    · exact ih _ _ h2 S hS (mem_tag.mpr (mem_minus.mpr ⟨hm, ho⟩))

lemma sizes_conv (i : ℕ) : ∀ j S, (nth (sizes i) j).testBit S = true → S < 2 ^ i ∧ cnt (tb S) i = j := by
  have aux : ∀ (p : ℕ) (l : List ℕ) (prev : ℕ), ∀ j,
      nth ((List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x) l :
        ℕ → List ℕ) prev) j = if j < l.length then Nat.lor (nth l j) (Nat.shiftLeft (nth (prev :: l) j) p)
          else 0 := by
    intro p l
    induction l with
    | nil => exact fun prev j => rfl
    | cons x l ih =>
      intro prev j
      cases j with
      | zero => rfl
      | succ j =>
        refine (ih x j).trans ?_
        simp only [List.length_cons, Nat.add_lt_add_iff_right]
        rfl
  induction i with
  | zero =>
    intro j S h
    match j, h with
    | 0, h =>
      rw [show nth (sizes 0) 0 = 2 ^ 0 from rfl, Nat.testBit_two_pow, decide_eq_true_eq] at h
      exact ⟨by rw [← h]; norm_num, rfl⟩
    | 1, h | 2, h | 3, h | 4, h | 5, h | 6, h | 7, h => exact absurd h (by rw [show nth (sizes 0) _ = 0 from rfl]; simp)
    | j + 8, h => exact absurd h (by rw [show nth (sizes 0) (j + 8) = 0 from rfl]; simp)
  | succ i ih =>
    intro j S h
    have e : sizes (i + 1) = (List.rec (fun _ => []) (fun x _ ih prev =>
        Nat.lor x (Nat.shiftLeft prev (Nat.pow 2 i)) :: ih x) (sizes i) : ℕ → List ℕ) 0 := by
      rw [show sizes (i + 1) = force (Nat.pow 2 i) fun p =>
        nfN ((List.rec (fun _ => []) (fun x _ ih prev => Nat.lor x (Nat.shiftLeft prev p) :: ih x)
          (sizes i) : ℕ → List ℕ) 0) fun l => l from rfl, force_eq, nfN_eq]
    rw [e, aux] at h
    split_ifs at h
    swap
    · simp at h
    rw [testBit_lor, testBit_shl, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
    rw [show cnt (tb S) (i + 1) = Bool.rec (cnt (tb S) i) (Nat.succ (cnt (tb S) i)) (tb S i) from rfl,
      brec_eq, tb_eq, pow_succ]
    rcases h with h | ⟨h1, h⟩
    · obtain ⟨h1, h2⟩ := ih j S h
      rw [if_neg (by rw [Nat.testBit_lt_two_pow h1]; simp)]
      exact ⟨by omega, h2⟩
    · cases j with
      | zero => exact absurd h (by simp [nth])
      | succ j =>
        obtain ⟨h2, h3⟩ := ih j _ h
        obtain ⟨T, rfl⟩ := Nat.exists_eq_add_of_le (show 2 ^ i ≤ S from h1)
        rw [show 2 ^ i + T - Nat.pow 2 i = T by change 2 ^ i + T - 2 ^ i = T; omega] at h2 h3
        rw [if_pos (by rw [Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow h2]; rfl)]
        have hc : cnt (tb (2 ^ i + T)) i = cnt (tb T) i := by
          rw [cnt_eq, cnt_eq]
          congr 1
          refine Finset.filter_congr fun x hx => ?_
          rw [tb_eq, tb_eq, Nat.testBit_two_pow_add_gt (Finset.mem_range.mp hx)]
        exact ⟨by omega, by rw [hc, h3]⟩

lemma szUnion_conv {i lo S : ℕ} (hi : ℕ) (h : (szUnion (sizes i) lo hi).testBit S = true) :
    lo ≤ cnt (tb S) i := by
  induction hi with
  | zero => exact absurd h (by simp [szUnion])
  | succ hi ih =>
    rw [show szUnion (sizes i) lo (hi + 1) = Bool.rec (szUnion (sizes i) lo hi)
      (Nat.lor (szUnion (sizes i) lo hi) ((sizes i).getD hi 0)) (Nat.ble lo hi) from rfl, brec_eq] at h
    split_ifs at h with hl
    · rw [testBit_lor, Bool.or_eq_true, ← nth_eq] at h
      rcases h with h | h
      · exact ih h
      · rw [(sizes_conv i hi S h).2]; exact Nat.ble_eq.mp hl
    · exact ih h

lemma mem_shl {A S : ℕ} : Mem (Nat.shiftLeft A 64) S ↔ A.testBit S = true := by
  rw [Mem, testBit_shl, Nat.add_sub_cancel]; simp

lemma Pt.start (hE : Env G W) {f : ℕ → Fin 21} (hf : Pt G W x n g f) :
    Mem (degs (sizes n) g n n (closed g n n
      (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion (sizes n) 0 7) 64)))) (cone G n f x) := by
  have hc := hf.degx hE
  have h6 : G.degree x ≤ 6 := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]
    refine hE.n7 _ (fun y hy => (hE.dom _ _ ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)).2) ?_
    intro a ha b hb
    rw [SimpleGraph.mem_neighborFinset] at ha hb
    exact hE.tri x a b ha hb
  have h0 : Mem (closed g n n (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion (sizes n) 0 7) 64)))
      (cone G n f x) := by
    refine closed_spec n _ (mem_lor.mpr (Or.inr (mem_shl.mpr ?_))) fun y hy hb => ?_
    · exact szUnion_spec (sizes n) 0 7 (cnt (tb (cone G n f x)) n) (by omega) (by omega) _
        ((sizes_spec n).2 (cnt (tb (cone G n f x)) n) (by omega) _ (cone_lt _ _ _ _) rfl)
    have h3 : ¬ G.Adj x (f y) := by
      intro h
      have := hb y hy (by rw [testBit_lor, testBit_pow2]; simp)
      rw [testBit_cone.mpr ⟨hy, h⟩, Nat.zero_testBit] at this
      exact absurd this (by simp)
    obtain ⟨z, h4, h5⟩ := hE.sat x hf.xW (f y) (hf.mem y hy).1 (hf.mem y hy).2.symm h3
    obtain ⟨k, hk, rfl⟩ := hf.surj z (hE.dom _ _ h4).2 (fun h => G.irrefl (h ▸ h4))
    have h6 : (nth g y).testBit k = true := by
      by_contra h
      exact hf.nadj y hy k hk (fun h' => G.irrefl (h' ▸ h5)) (by simpa using h) h5
    have := hb k hk (by rw [testBit_lor, h6, Bool.true_or])
    rw [testBit_cone.mpr ⟨hk, h4⟩, Nat.zero_testBit] at this
    exact absurd this (by simp)
  have key : ∀ k ≤ n, ∀ c, Mem c (cone G n f x) → Mem (degs (sizes n) g n k c) (cone G n f x) := by
    intro k
    induction k with
    | zero => exact fun _ c h => h
    | succ i ih =>
      intro hi c h
      have hin : i < n := by omega
      rw [show degs (sizes n) g n (i + 1) c = force (cnt (tb (nth g i)) n) fun r =>
        force (Nat.shiftLeft (szUnion (sizes n) (Nat.succ r) 7) 64) fun G1 =>
        force (Nat.shiftLeft (szUnion (sizes n) (Nat.succ (Nat.succ r)) 7) 64) fun G2 =>
        force (minus c (Nat.land G1 (prod 0 (Nat.pow 2 i) 0 n))) fun c1 =>
        force (minus c1 (Nat.land G2 (prod 0 (Nat.pow 2 i) (Nat.pow 2 i) n))) (degs (sizes n) g n i)
        from rfl]
      simp only [force_eq]
      have hd : G.degree x ≤ cnt (tb (nth g i)) n + if G.Adj x (f i) then 1 else 0 := by
        refine (hf.min _ (hf.mem i hin).1).trans ?_
        have hsub : G.neighborFinset (f i) ⊆ (((Finset.range n).filter fun j =>
            tb (nth g i) j = true).image f) ∪ (if G.Adj x (f i) then {x} else ∅) := by
          intro y hy
          rw [SimpleGraph.mem_neighborFinset] at hy
          by_cases hyx : y = x
          · subst hyx
            rw [if_pos hy.symm]; simp
          · obtain ⟨j, hj, rfl⟩ := hf.surj y (hE.dom _ _ hy).2 hyx
            refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨j, ?_, rfl⟩)
            rw [Finset.mem_filter, Finset.mem_range, tb_eq]
            refine ⟨hj, ?_⟩
            by_contra hb
            exact hf.nadj i hin j hj (by rintro rfl; exact G.irrefl hy) (by simpa using hb) hy
        rw [← SimpleGraph.card_neighborFinset_eq_degree, cnt_eq]
        refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
        refine Nat.add_le_add Finset.card_image_le ?_
        split_ifs <;> simp
      rw [← hc] at hd
      refine ih (by omega) _ (mem_minus.mpr ⟨mem_minus.mpr ⟨h, fun h1 => ?_⟩, fun h1 => ?_⟩)
      · obtain ⟨h2, h3⟩ := mem_land.mp h1
        have h4 := szUnion_conv 7 (mem_shl.mp h2)
        rw [Mem, testBit_prod] at h3
        have h5 := h3.2 i hin (by rw [testBit_pow2]; simp)
        rw [Nat.zero_testBit, ← Bool.not_eq_true, testBit_cone] at h5
        rw [if_neg (fun h => h5 ⟨hin, h⟩)] at hd
        have : cnt (tb (nth g i)) n + 1 ≤ cnt (tb (cone G n f x)) n := h4
        omega
      · obtain ⟨h2, h3⟩ := mem_land.mp h1
        have h4 : cnt (tb (nth g i)) n + 1 + 1 ≤ cnt (tb (cone G n f x)) n := szUnion_conv 7 (mem_shl.mp h2)
        split_ifs at hd <;> omega
  exact key n le_rfl _ h0

lemma na10 : ∀ i j, NA TR 10 i j → NA TR 10 j i := by
  have key : ∀ i < 10, ∀ j < 10, (TR.getD i 0).testBit j = (TR.getD j 0).testBit i := by decide
  rintro i j ⟨h1, h2, h3, h4⟩
  exact ⟨h2, h1, h3.symm, by rw [← key i h1 j h2]; exact h4⟩

lemma na7 (i j : ℕ) (hi : i < 7) (hj : j < 7) (hij : i ≠ j) : NA R7 7 i j := by
  refine ⟨hi, hj, hij, ?_⟩
  have : ∀ i < 7, R7.getD i 0 = 0 := by decide
  rw [this i hi, Nat.zero_testBit]

lemma Env.no7 (hE : Env G W) : ¬ ∃ h : ℕ → Fin 21, (∀ i < 7, ∀ j < 7, h i = h j → i = j) ∧
    (∀ i j, NA R7 7 i j → ¬ G.Adj (h i) (h j)) ∧ ∀ i < 7, h i ∈ W := by
  rintro ⟨h, h1, h2, h3⟩
  have := hE.n7 ((Finset.range 7).image h) (by
      intro y hy
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hy
      exact h3 i (Finset.mem_range.mp hi)) (by
      intro a ha b hb
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hb
      by_cases hij : i = j
      · subst hij; exact G.irrefl
      · exact h2 i j (na7 i j (Finset.mem_range.mp hi) (Finset.mem_range.mp hj) hij))
  rw [Finset.card_image_of_injOn] at this
  · simp at this
  · intro i hi j hj h
    exact h1 i (by simpa using hi) j (by simpa using hj) h

lemma ext_sound (hE : Env G W) (hn : n < 19) {L : List ℕ}
    {Tb : Tab} {M N : ℕ} (h : ext Tb n L (sizes n) (pats (TR.take 10) 10) (pats R7 7) (Nat.lor 18446744073709551615
      (Nat.shiftLeft (szUnion (sizes n) 0 7) 64)) M N = true) {f : ℕ → Fin 21}
    (hf : Pt G W x n (rowsOf M n) f) : Goal G W (n + 1) L := by
  rw [ext] at h
  generalize readG Tb M n N = z at h
  obtain ⟨gs, D⟩ := z
  dsimp only at h
  rw [nfN_eq, brec_true] at h
  obtain ⟨hsym, h⟩ := h
  have hsym := symB_sound hsym
  obtain ⟨tw, h1, h2⟩ := twins_sound n le_rfl [] (by simp) h
  have hE10 := hE.n10
  obtain ⟨k1, ts, h3, h4⟩ := facts1_sound (x := x) (g := rowsOf M n) (Z := Goal G W (n + 1) L) hE
    (R := TR.take 10) (r := 10) rfl (by
      intro i j h
      have ht : ∀ i < 10, (TR.take 10).getD i 0 = TR.getD i 0 := by decide
      have := na10 i j ⟨h.1, h.2.1, h.2.2.1, by rw [← ht i h.1]; exact h.2.2.2⟩
      exact ⟨this.1, this.2.1, this.2.2.1, by rw [ht j h.2.1]; exact this.2.2.2⟩) (by
      rintro ⟨h, p1, p2, p3⟩
      refine hE10 ⟨h, p1, fun i j hij => p2 i j ⟨hij.1, hij.2.1, hij.2.2.1, ?_⟩, p3⟩
      have : ∀ i < 10, (TR.take 10).getD i 0 = TR.getD i 0 := by decide
      rw [this i hij.1]; exact hij.2.2.2) (by omega) gs.1 0 [] _ (fun S _ h => by simp [Mem] at h) h1
  obtain ⟨k2, ts2, h5, h6⟩ := facts1_sound (x := x) (g := rowsOf M n) (Z := Goal G W (n + 1) L) hE
    (R := R7) (r := 7) rfl (fun i j h => na7 j i h.2.1 h.1 h.2.2.1.symm) hE.no7 (by omega) gs.2 k1 [] _ h4 h3
  rw [force_eq, force_eq, force_eq] at h5
  by_cases hk : Mem (clos tw k2) (cone G n f x)
  · exact clos_bs hsym h2 h6 _ (cone_lt _ _ _ _) hk f hf rfl
  · exact loopE_sound hE hsym h2 hn 5000 _ _ h5 _ (cone_lt _ _ _ _)
      (mem_minus.mpr ⟨hf.start hE, hk⟩) f hf rfl

end

lemma run_sound {p : ℕ → ℕ → Bool} (c : ℕ) : ∀ L D, run p c L D = true →
    ∀ j < c, ∃ N, p (L.getD j 0) N = true := by
  induction c with
  | zero => intro L D _ j hj; omega
  | succ c ih =>
    intro L D h j hj
    match L, D, h with
    | [], _, h => exact absurd h Bool.false_ne_true
    | _ :: _, [], h => exact absurd h Bool.false_ne_true
    | G :: L, N :: D, h =>
      have h2 := brec_true.mp (show (Bool.rec false (run p c L D) (force G fun G => p G N) : Bool) = true from h)
      cases j with
      | zero => exact ⟨N, by simpa using h2.1⟩
      | succ j => simpa using ih L D h2.2 j (by omega)

lemma dropL_getD (a : ℕ) (L : List ℕ) (j : ℕ) : (dropL a L).getD j 0 = L.getD (a + j) 0 := by
  have h : dropL a L = L.drop a := by
    induction a with
    | zero => rfl
    | succ a ih =>
      rw [show dropL (a + 1) L = List.rec [] (fun _ r _ => r) (dropL a L) from rfl, ih, ← List.tail_drop]
      cases L.drop a <;> rfl
  rw [h, List.getD_eq_getElem?_getD, List.getElem?_drop, ← List.getD_eq_getElem?_getD]

def Rng (p : ℕ → Prop) (L : List ℕ) (a b : ℕ) : Prop := ∀ i, a ≤ i → i < b → p (L.getD i 0)

theorem Rng.trans {p : ℕ → Prop} {L : List ℕ} {a b c : ℕ} (h : Rng p L a b) (h' : Rng p L b c) : Rng p L a c :=
  fun i h1 h2 => by
  by_cases hb : i < b
  exacts [h i h1 hb, h' i (by omega) h2]

theorem Rng.mem {p : ℕ → Prop} {L : List ℕ} {c : ℕ} (h : Rng p L 0 c) (hl : L.length = c) : ∀ M ∈ L, p M := by
  intro M hM
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hM
  rw [← List.getD_eq_getElem _ 0 hi]
  exact h i (Nat.zero_le _) (hl ▸ hi)

lemma rng_run {p : ℕ → ℕ → Bool} {q : ℕ → Prop} (hq : ∀ M N, p M N = true → q M) {a c : ℕ} {L D : List ℕ}
    (h : run p c (dropL a L) (dropL a D) = true) : Rng q L a (a + c) := by
  intro i h1 h2
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le h1
  obtain ⟨N, h3⟩ := run_sound c _ _ h j (by omega)
  rw [dropL_getD] at h3
  exact hq _ N h3

def Done (Tb : Tab) (n : ℕ) (L : List ℕ) (M : ℕ) : Prop := ∃ N, ext Tb n L (sizes n) (pats (TR.take 10) 10)
  (pats R7 7) (Nat.lor 18446744073709551615 (Nat.shiftLeft (szUnion (sizes n) 0 7) 64)) M N = true

theorem exts_done {Tb : Tab} {n a c : ℕ} {L L0 D : List ℕ} (h : exts Tb n L L0 D a c = true) :
    Rng (Done Tb n L) L0 a (a + c) := by
  rw [exts, nfN_eq, nfN_eq, nfN_eq, force_eq, nfN_eq] at h
  exact rng_run (fun M N h => ⟨N, h⟩) h

def Cov (n : ℕ) (L : List ℕ) : Prop := ∀ (G : SimpleGraph (Fin 21)) (W : Finset (Fin 21)), W.card = n → Tri G →
  (¬ ∃ h : ℕ → Fin 21, (∀ i < 10, ∀ j < 10, h i = h j → i = j) ∧
    (∀ i j, NA TR 10 i j → ¬ G.Adj (h i) (h j)) ∧ ∀ i < 10, h i ∈ W) →
  (∀ J ⊆ W, (∀ a ∈ J, ∀ b ∈ J, ¬ G.Adj a b) → J.card ≤ 6) → Goal G W n L

lemma cov_one : Cov 1 [0] := by
  intro G W hW _ _ _
  obtain ⟨y, rfl⟩ := Finset.card_eq_one.mp hW
  refine ⟨0, by simp, fun _ => y, ⟨fun i hi j hj _ => by omega, fun i hi j hj hij => absurd hij (by omega)⟩,
    fun i _ => by simp⟩

theorem cov_step {Tb : Tab} {n c : ℕ} {L0 L : List ℕ} (hn : n < 19) (hl : L0.length = c) (h : Rng (Done Tb n L) L0 0 c)
    (hc : Cov n L0) :
    Cov (n + 1) L := by
  intro G0 W hW htri h10 h7
  let P : SimpleGraph (Fin 21) → Prop := fun K => Tri K ∧ (∀ a b, K.Adj a b → a ∈ W ∧ b ∈ W) ∧
    ∀ a ∈ W, ∀ b ∈ W, G0.Adj a b → K.Adj a b
  let K0 : SimpleGraph (Fin 21) := SimpleGraph.mk (fun a b => G0.Adj a b ∧ a ∈ W ∧ b ∈ W)
    ⟨fun a b h => ⟨h.1.symm, h.2.2, h.2.1⟩⟩ ⟨fun a h => G0.irrefl h.1⟩
  have hK0 : P K0 := ⟨fun x y z h1 h2 h3 => htri x y z h1.1 h2.1 h3.1, fun a b h => h.2,
    fun a ha b hb h => ⟨h, ha, hb⟩⟩
  obtain ⟨K, hK, hmax⟩ := Finite.exists_le_maximal (p := P) hK0
  obtain ⟨⟨k1, k2, k3⟩, hmax⟩ := hmax
  have hE : Env K W := by
    refine ⟨k1, k2, fun a ha b hb hab hn => ?_, ?_, ?_⟩
    · by_contra hno
      push Not at hno
      have hP : P (K ⊔ SimpleGraph.edge a b) := by
        refine ⟨?_, ?_, fun x hx y hy h => Or.inl (k3 x hx y hy h)⟩
        · intro x y z h1 h2 h3
          simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at h1 h2 h3
          have hno' : ∀ z, K.Adj a z → K.Adj b z → False := hno
          have s := fun x y => K.adj_comm x y
          rcases h1 with h1 | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, h1'⟩ <;>
          rcases h2 with h2 | ⟨⟨h2a, h2b⟩ | ⟨h2a, h2b⟩, h2'⟩ <;>
          rcases h3 with h3 | ⟨⟨h3a, h3b⟩ | ⟨h3a, h3b⟩, h3'⟩ <;> subst_vars <;>
          first
            | exact k1 _ _ _ h1 h2 h3
            | exact (K.irrefl h1).elim
            | exact (K.irrefl h2).elim
            | exact (K.irrefl h3).elim
            | exact absurd rfl ‹_›
            | exact hno' _ (by assumption) (by assumption)
            | exact hno' _ ((s _ _).mp (by assumption)) (by assumption)
            | exact hno' _ (by assumption) ((s _ _).mp (by assumption))
            | exact hno' _ ((s _ _).mp (by assumption)) ((s _ _).mp (by assumption))
        · intro x y h
          simp only [SimpleGraph.sup_adj, SimpleGraph.edge_adj] at h
          rcases h with h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩
          exacts [k2 x y h, ⟨ha, hb⟩, ⟨hb, ha⟩]
      have := hmax hP le_sup_left (show (K ⊔ SimpleGraph.edge a b).Adj a b by
        simp [SimpleGraph.sup_adj, SimpleGraph.edge_adj, hab])
      exact hn this
    · rintro ⟨h, p1, p2, p3⟩
      exact h10 ⟨h, p1, fun i j hij ha => p2 i j hij (k3 _ (p3 i hij.1) _ (p3 j hij.2.1) ha), p3⟩
    · exact fun J hJ hi => h7 J hJ fun a ha b hb h => hi a ha b hb (k3 a (hJ ha) b (hJ hb) h)
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image W (fun v => K.degree v)
    (Finset.card_pos.mp (by omega))
  obtain ⟨M, hM, f, hf, hfW⟩ := hc K (W.erase x) (by rw [Finset.card_erase_of_mem hx]; omega) k1
    (fun ⟨h, p1, p2, p3⟩ => hE.n10 ⟨h, p1, p2, fun i hi => Finset.mem_of_mem_erase (p3 i hi)⟩)
    (fun J hJ => hE.n7 J (hJ.trans (Finset.erase_subset _ _)))
  obtain ⟨N, hext⟩ := h.mem hl M hM
  have hPt : Pt K W x n (rowsOf M n) f := by
    refine ⟨hf, fun i hi => ⟨Finset.mem_of_mem_erase (hfW i hi), Finset.ne_of_mem_erase (hfW i hi)⟩, hx, ?_, hmin⟩
    intro z hz hzx
    have : (Finset.range n).image f = W.erase x := by
      refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
      · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
        exact hfW i (Finset.mem_range.mp hi)
      · rw [Finset.card_image_of_injOn, Finset.card_range, Finset.card_erase_of_mem hx]
        · omega
        · intro i hi j hj h
          exact hf.inj i (by simpa using hi) j (by simpa using hj) h
    obtain ⟨i, hi, e⟩ := Finset.mem_image.mp (this ▸ Finset.mem_erase.mpr ⟨hzx, hz⟩ : z ∈ (Finset.range n).image f)
    exact ⟨i, Finset.mem_range.mp hi, e⟩
  obtain ⟨M', hM', h', hb, hw⟩ := ext_sound hE hn hext hPt
  exact ⟨M', hM', h', ⟨hb.inj, fun i hi j hj hij hbit ha =>
    hb.nadj i hi j hj hij hbit (k3 _ (hw i hi) _ (hw j hj) ha)⟩, hw⟩

noncomputable def segR (Tb : Tab) (m d : ℕ) (L D : List ℕ) (a c : ℕ) : Bool :=
  run (fun G N => Prod.rec (fun gs N => cut N (Nat.succ m) fun x D => seg m d G gs x [] [] false D) (readG Tb G m N)) c
    (dropL a L) (dropL a D)

def NoCfg (m d G0 : ℕ) : Prop := ∀ (G : SimpleGraph (Fin 21)) (v : Fin 21), Ctx G v d → G.degree v = d →
  ∀ f, ¬ Cfg G v m (rowsOf G0 m) f

theorem segR_sound {Tb : Tab} {m d a c : ℕ} {L D : List ℕ} (hm : m < 20) (hd : 0 < d)
    (h : segR Tb m d L D a c = true) : Rng (NoCfg m d) L a (a + c) := by
  refine rng_run (fun G N h => ?_) h
  generalize readG Tb G m N = z at h
  obtain ⟨gs, N⟩ := z
  dsimp only at h
  rw [cut, force_eq, force_eq] at h
  exact fun K v hK hdeg f => seg_done hm hd h K v hK hdeg f

theorem chain_step {m d G0 x D : ℕ} {gs : GS} {ex ks : List ℕ} (hm : m < 20) (hd : 0 < d)
    (h : seg m d G0 gs x ex ks true D = true)
    (hr : ∀ (G : SimpleGraph (Fin 21)) (v : Fin 21), Ctx G v d → G.degree v = d →
      ∀ f, Cfg G v m (rowsOf G0 m) f → ¬ Av G v m (rowsOf G0 m) f (ex ++ ks)) :
    ∀ (G : SimpleGraph (Fin 21)) (v : Fin 21), Ctx G v d → G.degree v = d →
      ∀ f, Cfg G v m (rowsOf G0 m) f → ¬ Av G v m (rowsOf G0 m) f ex := by
  intro G v hG hdeg f hf hex
  refine hr G v hG hdeg f hf fun u hu S hS => ?_
  rcases List.mem_append.mp hS with hS | hS
  exacts [hex u hu S hS, (seg_sound hm hd h G v hG hdeg f hf hex).1 u hu S hS]

theorem chain_last {m d G0 x D : ℕ} {gs : GS} {ex : List ℕ} (hm : m < 20) (hd : 0 < d)
    (h : seg m d G0 gs x ex [] false D = true) (G : SimpleGraph (Fin 21)) (v : Fin 21) (hG : Ctx G v d)
    (hdeg : G.degree v = d) (f : ℕ → Fin 21) (hf : Cfg G v m (rowsOf G0 m) f) :
    ¬ Av G v m (rowsOf G0 m) f ex := fun hex =>
  absurd (seg_sound hm hd h G v hG hdeg f hf hex).2 (by simp)

theorem chain_done {m d G0 : ℕ} (h : ∀ (G : SimpleGraph (Fin 21)) (v : Fin 21), Ctx G v d → G.degree v = d →
      ∀ f, Cfg G v m (rowsOf G0 m) f → ¬ Av G v m (rowsOf G0 m) f []) : NoCfg m d G0 :=
  fun G v hG hdeg f hf => h G v hG hdeg f hf fun _ _ _ hS => by simp at hS

theorem rng_one {p : ℕ → Prop} {a N : ℕ} {L : List ℕ} (hN : L.getD a 0 = N) (h : p N) : Rng p L a (a + 1) :=
  fun i h1 h2 => by rw [show i = a by omega, hN]; exact h

def tl : List (ℕ × ℕ) := [(0, 1), (0, 3), (1, 2), (1, 4), (1, 7), (2, 3), (3, 4), (3, 7), (4, 5), (5, 6),
  (5, 8), (6, 7), (7, 8), (8, 9)]

lemma tl_mem : ∀ i < 11, ∀ j < 11, i < j → (TR.getD i 0).testBit j = true → (i, j) ∈ tl := by
  have key : ∀ i < 11, ∀ j < 11, (!(Nat.blt i j) || !((TR.getD i 0).testBit j) ||
      tl.any fun p => Nat.beq p.1 i && Nat.beq p.2 j) = true := by decide
  intro i hi j hj h1 h2
  have h := key i hi j hj
  rw [h2, show Nat.blt i j = true from Nat.blt_eq.mpr h1] at h
  simp only [Bool.not_true, Bool.or_self, Bool.false_or, List.any_eq_true, Bool.and_eq_true, Nat.beq_eq] at h
  obtain ⟨⟨a, b⟩, h3, rfl, rfl⟩ := h
  exact h3

def Occ (C : SimpleGraph (Fin 21)) : Prop :=
  ∃ f : Fin 11 ↪ Fin 21, ∀ i j, i < j → C.Adj (f i) (f j) → (i.val, j.val) ∈ tl

lemma occ_of {C : SimpleGraph (Fin 21)} (h : ∃ h : ℕ → Fin 21, (∀ i < 11, ∀ j < 11, h i = h j → i = j) ∧
    ∀ i j, NA TR 11 i j → ¬ C.Adj (h i) (h j)) : Occ C := by
  obtain ⟨h, h1, h2⟩ := h
  refine ⟨⟨fun i => h i.val, fun i j hij => Fin.ext (h1 i i.isLt j j.isLt hij)⟩, fun i j hij ha => ?_⟩
  have hij' : i.val < j.val := hij
  by_contra hc
  refine h2 i j ⟨i.isLt, j.isLt, hij'.ne, ?_⟩ ha
  by_contra hb
  exact hc (tl_mem i i.isLt j j.isLt hij' (by simpa using hb))

lemma tri_of {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3) : Tri C := fun x y z h1 h2 h3 =>
  hC {x, y, z} (is3Clique_triple_iff.mpr ⟨h1, h2, h3⟩)

lemma ctx_of {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3)
    (hm : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) (h7 : ∀ v, C.degree v ≤ 7)
    (ha : ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 7)
    (ho : ¬ Occ C) {v : Fin 21} (hv : ∀ w, C.degree v ≤ C.degree w) : Ctx C v (C.degree v) := by
  refine ⟨tri_of hC, hm, h7, hv, fun h => ho (occ_of h), ?_⟩
  rintro ⟨h, h1, h2⟩
  have h3 := ha ((Finset.range 8).image h) (by
    intro a ha b hb hab
    simp only [Finset.coe_image, Finset.coe_range, Set.mem_image, Set.mem_Iio] at ha hb
    obtain ⟨i, hi, rfl⟩ := ha
    obtain ⟨j, hj, rfl⟩ := hb
    have key : ∀ i < 8, R8.getD i 0 = 0 := by decide
    exact h2 i j ⟨hi, hj, fun h => hab (by rw [h]), by rw [key i hi, Nat.zero_testBit]⟩)
  rw [Finset.card_image_of_injOn] at h3
  · simp at h3
  · intro i hi j hj h
    exact h1 i (by simpa using hi) j (by simpa using hj) h

def Fit (C : SimpleGraph (Fin 21)) (v : Fin 21) (m N : ℕ) (f : ℕ → Fin 21) : Prop :=
  (∀ i < m, ∀ j < m, f i = f j → i = j) ∧ (∀ x, (x ≠ v ∧ ¬ C.Adj v x) ↔ ∃ i < m, f i = x) ∧
    ∀ i < m, ∀ j < m, C.Adj (f i) (f j) → N.testBit (m * i + j) = true

lemma cfg_of {C : SimpleGraph (Fin 21)} {v : Fin 21} {m N : ℕ} {f : ℕ → Fin 21} (h : Fit C v m N f) :
    Cfg C v m (rowsOf N m) f := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨⟨h1, fun i hi j hj _ hb ha => ?_⟩, fun i hi => ((h2 _).mpr ⟨i, hi, rfl⟩).1,
    fun i hi => ((h2 _).mpr ⟨i, hi, rfl⟩).2, fun x hx hv => (h2 x).mp ⟨hx, hv⟩⟩
  rw [testBit_rows hi hj, h3 i hi j hj ha] at hb
  simp at hb

lemma occ_of_noCfg {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3)
    (hm : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w) (h7 : ∀ v, C.degree v ≤ 7)
    (ha : ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 7)
    {v : Fin 21} (hv : ∀ w, C.degree v ≤ C.degree w) {m d N : ℕ} (hd : C.degree v = d) (hN : NoCfg m d N)
    {f : ℕ → Fin 21} (hf : Fit C v m N f) : Occ C := by
  by_contra ho
  subst hd
  exact hN C v (ctx_of hC hm h7 ha ho hv) rfl f (cfg_of hf)

lemma parity {C : SimpleGraph (Fin 21)} (h7 : ∀ v, C.degree v ≤ 7) {v : Fin 21}
    (hv : ∀ w, C.degree v ≤ C.degree w) : C.degree v ≤ 6 := by
  by_contra hn
  have h1 := C.sum_degrees_eq_twice_card_edges
  rw [Finset.sum_congr rfl fun w _ => (show C.degree w = 7 by have := h7 w; have := hv w; omega)] at h1
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h1
  omega

noncomputable def nonN (C : SimpleGraph (Fin 21)) (v : Fin 21) : Finset (Fin 21) :=
  Finset.univ.filter fun x => x ≠ v ∧ ¬ C.Adj v x

lemma nonN_card (C : SimpleGraph (Fin 21)) (v : Fin 21) : C.degree v + (nonN C v).card = 20 := by
  have h1 : (nonN C v) = (insert v (C.neighborFinset v))ᶜ := by
    ext x; simp [nonN]
  rw [h1, Finset.card_compl, Finset.card_insert_of_notMem (by simp), C.card_neighborFinset_eq_degree]
  have : C.degree v < 21 := by simpa using C.degree_lt_card_verts v
  simp only [Fintype.card_fin]
  omega

lemma goal_of {C : SimpleGraph (Fin 21)} (hC : C.CliqueFree 3)
    (ha : ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set (Fin 21)) → J.card ≤ 7) (ho : ¬ Occ C) {v : Fin 21}
    {n : ℕ} {L : List ℕ} (hL : Cov n L) {W : Finset (Fin 21)} (hW : W ⊆ nonN C v) (hc : W.card = n) :
    Goal C W n L := by
  have hv : ∀ x ∈ W, x ≠ v ∧ ¬ C.Adj v x := fun x hx => (Finset.mem_filter.mp (hW hx)).2
  refine hL C W hc (tri_of hC) ?_ ?_
  · rintro ⟨h, h1, h2, h3⟩
    refine ho (occ_of ⟨fun i => if i < 10 then h i else v, ?_, ?_⟩)
    · intro i hi j hj hij
      dsimp only at hij
      split_ifs at hij with a b b
      exacts [h1 i a j b hij, absurd hij (hv _ (h3 i a)).1, absurd hij.symm (hv _ (h3 j b)).1, by omega]
    · rintro i j ⟨hi, hj, hij, hb⟩
      dsimp only
      split_ifs with a b b
      · exact h2 i j ⟨a, b, hij, hb⟩
      · exact fun h => (hv _ (h3 i a)).2 h.symm
      · exact (hv _ (h3 j b)).2
      · exact C.irrefl
  · intro J hJ hi
    have hvJ : v ∉ J := fun h => (hv v (hJ h)).1 rfl
    have := ha (insert v J) (by
      intro x hx y hy hxy
      simp only [Finset.coe_insert, Set.mem_insert_iff, Finset.mem_coe] at hx hy
      rcases hx with rfl | hx <;> rcases hy with rfl | hy
      · exact absurd rfl hxy
      · exact (hv y (hJ hy)).2
      · exact fun h => (hv x (hJ hx)).2 h.symm
      · exact hi x hx y hy)
    rw [Finset.card_insert_of_notMem hvJ] at this
    omega

lemma fit_of {C : SimpleGraph (Fin 21)} {v : Fin 21} {n : ℕ} {L : List ℕ} (hc : (nonN C v).card = n)
    (h : Goal C (nonN C v) n L) : ∃ M ∈ L, ∃ f, Fit C v n M f := by
  obtain ⟨M, hM, f, hf, hW⟩ := h
  have hi : (Finset.range n).image f = nonN C v := by
    refine Finset.eq_of_subset_of_card_le (fun w hw => ?_) ?_
    · obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hw
      exact hW i (Finset.mem_range.mp hi)
    · rw [Finset.card_image_of_injOn, Finset.card_range, hc]
      intro i hi j hj h
      exact hf.inj i (by simpa using hi) j (by simpa using hj) h
  refine ⟨M, hM, f, hf.inj, fun x => ?_, fun i hi j hj ha => ?_⟩
  · have : x ∈ nonN C v ↔ x ∈ (Finset.range n).image f := by rw [hi]
    simpa [nonN] using this
  · by_contra hb
    refine hf.nadj i hi j hj (by rintro rfl; exact C.irrefl ha) ?_ ha
    rw [testBit_rows hi hj]; simpa using hb

def Tb : Tab := (0x1753904a6821753904a6821753904a6821753904a6821753904a68217539064a82175390a846215704a896321735906824a157094a63821753904a68275390461a821753904a6821753904a68217539064a825173906a482, 0xf717000941f3b000a40f3b000420f3b000090f2b0000a0f2b000094f2b000a74f3b000095f2b007420141000ff7838000a65f3b000f70131000975f3b00a850f4b00a431f4b000ff4535000ff9838000081f2b00a851f4b000980f3b00ff3104000f420141000009818000f81737000210f3d100fff636000a94f3b000f51434000f74131000008717000f20131000940f3b000006717000920f3b000641f3b0000f1727000831f3b000f75838000ff5636000061727000ff58380008617370000017170000f87270000f9828000f75636000f97838000f84535000ff8939000f865350086317470000f01210000065150000ff424000f64535000720131000740131000fff939000f401310000ff5250000ff121000f95838000831737000f310300000f5424000081727000fffa3a000ff10300000867270000ff8280000f41210000201210004201310000701210000f65250000f142400000f4140009758380000401210000314240000041110005314340000f7121000074121000000111000010f2d1008645350000f85250000f582800000f81800000f5150000ff0200000ff62600000f1110000085150000758280000058180000f45250000071110000014140000845250000054140000514240000f78280000865250000f56260000045150000756260000f76260000ff02d100064525000097828000005616000095828000007818000009f1c2000f1020000006f1c20000f616000007616000031020000000f1c20000f0100000ff929000000f1f30000ff1f300007f1c2000f8929000004f1c20000f01d1000ffa2a00000101000000ff1c200008919000005f1c200008f1c20000f919000001f1c20000fa1a0,
  0x22828220126245013043005a1722aa59117003130230007016111b60a0b041110922a2b034271028a4225904e032151113a24841a6603904215183030916a005211230800b50210b1d112811a4401f002b0321c01212212904902604180110032c00625803011482122111a014a1181224286105405412413411911035501510c01e00aa0300810e01605101d042006001a3400516400a15082d00210a82226002420f01b00920e208a50014210a0182101202504a01081901500480a21805016020124100d00880014080414802a010211124040a20814105040204a2800c211022002820a09002a1400822021010424000400a002210001000800a200020080002000, 173, 0x8060f002a0000860000043008040b0c061e08301d0c5208000e1f04260f040e3304063f0c28080416320c120f040c4e0c140f001210000a100c0608041629000e3000140300820600380004121d003e020c020b080a1e000814004a020442080416230006370c222904042604162b04082304500f000424080a08001810041e2e000a140c1408044008040a1e005a1404220f000058001604002406000831040e2100042c001c1404140b040c080c2e400c04330c301d04301d0426080402330000560c2e16040c3704181e002a2d0420080852080c0c0b003400000053041c0804101e0c540b0c0221004a0000005200043e04500804043204220804280804040f000e01001406041021003200002a02002402080e4d00680204120f000a3004103f040e1e000e2a040e32044408004400000041081208000e10041823000e07003614000a0904181604081e004600040429040a0f00161b04061e0c06230010140c120b0058140c1208001610040e16040221001a18045c0f003c00000c0c000a06004c1408140800420000004c04101604060f001a0004063c040c4100480200162d041408040c0f04020f000e14001410040e0b0000490002300c140b00063a0c0a08000427000231000614000c140408080c060b04140f003a000c0a0b000046002202041208001010003009002607040c1600003c00400004062300003a00340c0c040b041821041a1d001e14001209040416002e00001814040c2100003704102904021d040e2300004304081600004204040804022904180b04060800060304201d00003b00160600120d04020800021000003d001618002c00002800000c06000e02002400000c2d040c1f000039000e1a001a0900120a04160b00020a000028000a0c000810000036001e0000160200003500020c000034040616002200000410000e06000406000c1300100604040b000c28040a0800021404020b00180200060600200900120204060b000610001600001002000412000401001c00000a1300002c000a0200001f001402040c0b000027000c0200002a00002b00140000002600002400040500002500002200001a000407000e0000002000001b00001300120000001c000018000019000e04001000000206000c00000602000012000402000403000400000017000202000015000011000806000600000a0000000c00000e00020d00000a000800000209000007000200000005000003000004000001)

def L1 : List ℕ := [0]

noncomputable def L2 : List ℕ := nfN L1 fun l => ups 1 1 1 l 0x1

noncomputable def L3 : List ℕ := nfN L2 fun l => ups 2 1 1 l 0x1

noncomputable def L4 : List ℕ := nfN L3 fun l => ups 3 1 2 l 0xe

noncomputable def L5 : List ℕ := nfN L4 fun l => ups 4 2 3 l 0x33c6

noncomputable def L6 : List ℕ := nfN L5 fun l => ups 5 3 4 l 0x11b606d

noncomputable def L7 : List ℕ := nfN L6 fun l => ups 6 4 6 l 0xe71b2fff0f0c

def L8 : List ℕ := [0x58a44a86a151310e, 0x3c3cc2c2c1c1310e, 0x1e1e1ee1e1e1e11e, 0x1e1e1de0e0e0c122, 0x3e3dc0c0c0c08142, 0x1f3c43c0c0c0a0a0, 0x330f8c8c7070c0c0, 0x3f3fc0c0c0c0c0c0, 0x1f1f1fe0e0e0e0e0]

noncomputable def L9 : List ℕ := nfN L8 fun l => ups 8 9 14 l 0x2998591333afdb7ea0723a8a3d56a3c7898051d

noncomputable def L10 : List ℕ := nfN L9 fun l => ups 9 14 25 l 0x11127518f9db5e1c44fde8274b830f78a5c23b14a8e529218ccc628fc2dcabd60cf414ebb064e3852

noncomputable def L11 : List ℕ := nfN L10 fun l => ups 10 25 46 l 0x1a144e6181d9b4859e5cfceba4ba759a50d18609545c335e30ceaf4cec3db00a159d6e226b1ad99531639df7d70b3ad72df15bfefb75aabef4cf9885dfc50b7b2bd965e012c73efb90de95735c6263fd4fd180f3f

noncomputable def L12 : List ℕ := nfN L11 fun l => ups 11 46 106 l 0x8c8f47db37360f3d5dd37a8ca47e16ec652d59ae8b44a75b6352e2770b0545af7e0218d72e4e3294dbca68fc5f615a9c96b0a3b3318ababe60d25df06cc89a12056fc82e58f011d3397bca8a943f02cf6f52f658760a1d205b228f4f938227ef561459042a43d1cadfb829111bc03ce24e111cfd70c4220c31d73668b02418a70485465a8d86ae4f9ab91aa31c2ea084384259a7b3df54c51a34881b0b98f7febed73bf37b70d3c8785086a22da2a0c8f174e81539a6d1b888d475ed4ef94fdf1d77b01dcdc61453a6c1b84fb3d8f51d1e339bc2773ede54bd3dc

noncomputable def L13 : List ℕ := nfN L12 fun l => ups 12 106 224 l 0x337691bb54bc40d8cd1b105ea7191ce1f1f449b70b68de9315ba560dd2b9cebfe95ceb9ead2fec6119e1f3470030ebdf58952e18e0fd274569335a9e964e7316c68323ac5d6db93dfa01bf0089c7da31a60a86c1b7f927a5a33dd3a0d0e867d6944a9865288eb320a82409db464dfbda3ec60d04eeaa10d07b3e3e2be390bf3f139761c0e9c64a1618388bc1561c12a6c9dfa3f237c1aacac5cdf1add6a22c40f797667c75b95f8f5fee79e50fcc3f2a61ddaaf70525acb2eeef7ad4bbd00e9cfc1d7afe151309070a5c68b72f9b0c0afe5afc485bfdce5c8e5ca3a28a6d97e5fb7280c7db84058547096ac405577ee72e90194f20fe6e7286789451945e6045eafd33bf0e80669d7dab1db68fb0a995b4ede02e7cd2e8f9c328441ec131ee0da7cd8403b34d9d3012f5e6e574f57264afa72c64b5cd3a6f1aba0d3cfef22c7937513808c414f5f7e7fdd60bf0653e896177e058fa0b95ade5279b9766f1057b502bb5719afb1ce18e8637c27d336e698187aba0dad9ac9613514ee965239b88b1dd80b62419d63b445e78ecd759d3052698e88788e894c346a4c2e4cff5e47a5563221d61bce86973b88b9e5553cc1b834b9ec6c1d274f3967506769dfa8c5461a6cd657caa250a59ad0451b5b26a16572d0cbb553443102cf2ab5feb61d9710f1766481d6021a1da9b76ff95fdd8b62e2262602995199553f86e39bb0a26be32dab4ab8aa29ff499906dbd

noncomputable def L14 : List ℕ := nfN L13 fun l => ups 13 224 371 l 0x5125c27dbd1381054132304964174b14613503c3dbaa9ac575fdfdafea84cbf828c77340b9a5ba3bff81522b4e78a381b54344b1158143a446558664fe80f34ad3330d896a48966dc95da84a5affe5200252ac62842ae978f2097fedb4a026cd1e28627550fd27b67e50c9d44af939c91e0bff80cc38e92f475ce8064d7ddb0c581619ee7b96531486578271b9d41adb3d13409f65148c696f8d8c414311b87c7679417f74362c411ea95d8cfae6a38986691e78dec537374ac2fb468be08ff005a81a2a6565bf9454ae2c77c151c190c87d2b45d555d630257d6f924b364ef4e14f5377df968b5e5761b13209635634b70e54c76d0f612eca48c1e3db0a99735c6e0e9ad58dd3ca7527b4fb56d294d439a18b0d311c99b38f4ad371408cb9313df424ce759f2d795cdab76944d0d7597eac81a6c2825e4be1251f0152d3e01af0c7c0c17823b568393e43fa717c5f293551f72cb3f9affd42900b1a813eebb35b7931a33374eec5240bb83a430b7d07a27fed7a894099d2ae2f8b8aef541dda5bddf12cd9951b14aa6d238cd6da36add5111401edbfd483b7a6176b923797257fff7222db908294e76301fd0b28b134b296b5d8f60e607a59781e4c64abde4f6e5d118500185f868bdb519ef968486920badc95b22b44046f7b3678facfe5af702fc4ce66efb9271b241ac34d3b529798baa523e85c707d9366e3538e8555da2309d9e3a0eebf29724c1d86876f28d1a6348297ccbe7227ac2bcf58fbde8c61679db64d253531d1a59ba9f6bc71bab3b8545d3b2b29ca31b03ed5701d02e2586620fd3d6b0b25caacdddae4674c2f0688dca63ab4f25ec30bb55f3d7438d0d62c6d97cd80350b212caaf0c7a5009d788dbcbe17866e0ac13c2852133d3e53d34991b0f827ede8758aabe9cc36d3784cee0eeaf9cf0d0bac166ed1d234d2cfceb0618419b886fe848d53ef24b96ad70ef63ab46b387cadc1c146ec79ebb91fcad71448971e64de4f8b8ea5f4af83bd5281d17fedcc10419f22c1583b25995b89e6aab43cbde93bfd19738ede54f9bd7c43b8ff253c3a551024036750cb913c2b4fc463e33579bf13a25a268f986b6ea94287cdb14a9bb93b4feddfd3d63027edd49db73a050e11028ba13cf7af41379e4bb9c7fbd23fdf749d44de0c94f23d01b1c05b282af1b7586a193c344e28f28015d676b8914f14817a54b026af74da7ef5e7afc93c22924ed5d90c5c0d3f8fbda39924aeb436be83eafa9bab9ce5e28c9a562a2a458a96b732309bcd2fccf9f3877b5685566bd6f44dba293be24e524d8b5a87a10705ce27bfe8b7adfa479ad72a792288966d413471a3318b143f0203cc1cc124e1

noncomputable def L15 : List ℕ := nfN L14 fun l => ups 14 371 244 l 0x338cc37e84be51fdd33296d10a4c6b252621a0524bfe900bff7f5543c53270d8eb5c5681d4802c59fdeecec3f02cbc630c31f6eb73d50459fb6b7b003aabdea44cedd029c81056c43db42d9359247fe886d8e029984bc1419d9457c43008f8d3c1c6c2d633ecefe0c16cc9f083f23347e733d6c70513bb24ffd75d4908e6a4e1fe7eda487b7d4f785849a4bf8216d827353fe791f0e383bcb1790881027b6b1b37b438f4247b55bf650996b60945b3d72fc77954c393522dc6d7107379b654adca1bb8a0ba4140ce2a1ab197b216322041ed505b665bb98daaa896346c05f2df932a4e521428805a256fd0e493e1c3b320f537a15bb3840b2d070717444618088fffd5ae16426bc7ebb4287ba2ab1d6d37c88fad7a7275ff3505aa9b6df6e3b6bbcc82289f7e27262356b317927243b44f7aac68b03bee6ed1dff3fe3ea1763239814d2aa2f2818fd10a2166a38660984168e5670ae179df107160742fe2f96a8b46685e5462184f6ff4856cbf75c2f5e59053e2aa8fd1d92f73279b2271100468fe0135a5453c91b5d095cdb7d504109d600eeaba349e4cb55fba123be59a1c1b3ca65d1689e388df18dce75be3bfcf208f8e0ca132b10668fc678417d772a994117dadce18646131b3003f1747c911ce0ffc85a211bcc3cd8a7d34b50c72db2c96a363ae886691fac4b8ee4a860a3c3a044a79edd84b561bcdcec7ce2fca826dec61b7def092e3dff858850e3043f40ace749eb6e85d1e13934a5f29cc4be3b0fa9a8fe532e2ab0ec5efda96db4681e8dd297c6104eec60722361b52dcd6b194aa6b1340edda3b993b5d35381ad7ab601bc91735b22a59a2fccc6d7dde902534b245c4ab8f2e08816e57b7edac051f8ef9a3f831f7792c53084039ce477ffbdd62bce26339f7e9d25381a36947cf3aabc244f4e601ea17eef44d4eb3894fe254d440c7b6f6e7afe6c4d74e9412f4

noncomputable def L16 : List ℕ := nfN L15 fun l => ups 15 244 34 l 0x1cabdbf7172bd40aa2f6dd3efbebfb7dec5178ddda27d9bf16de2ff31f800b69f76c5f90ee6078adfd1057c7769d57b9f473a4b542f8c27c6a67d65a144596a45a510d268bcc9adf2e9a7a62d9b19bf05d33fd634a9334d976c49cfe39477b4993e

noncomputable def L17 : List ℕ := nfN L16 fun l => ups 16 34 1 l 0x8884b

noncomputable def L18 : List ℕ := nfN L17 fun l => ups 17 1 0 l 0x0

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c1 : List ℕ := [0x0]

theorem s1 (a c : ℕ) (h : exts Tb 1 L2 L1 c1 a c = true) : Rng (Done Tb 1 L2) L1 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c2 : List ℕ := [0x19000000000]

theorem s2 (a c : ℕ) (h : exts Tb 2 L3 L2 c2 a c = true) : Rng (Done Tb 2 L3) L2 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c3 : List ℕ := [0xc8000000000]

theorem s3 (a c : ℕ) (h : exts Tb 3 L4 L3 c3 a c = true) : Rng (Done Tb 3 L4) L3 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c4 : List ℕ := [0x3e9194000000000, 0x19100000000]

theorem s4 (a c : ℕ) (h : exts Tb 4 L5 L4 c4 a c = true) : Rng (Done Tb 4 L5) L4 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c5 : List ℕ := [0x1ddf8eb593a208da100000000, 0x200000000, 0x5106a08000000000]

theorem s5 (a c : ℕ) (h : exts Tb 5 L6 L5 c5 a c = true) : Rng (Done Tb 5 L6) L5 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c6 : List ℕ := [0x13f5ee41c6000000000, 0x1a59f2e978300000000, 0x200000000, 0x42cc100000000]

theorem s6 (a c : ℕ) (h : exts Tb 6 L7 L6 c6 a c = true) : Rng (Done Tb 6 L7) L6 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c7 : List ℕ := [0x17e5e252c3ac878000000000, 0x22dfd3fd2408500000000, 0xa0024, 0x9285e34500000000, 0x107de400000000, 0x134fe40954e66100000000]

theorem s7 (a c : ℕ) (h : exts Tb 7 L8 L7 c7 a c = true) : Rng (Done Tb 7 L8) L7 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c8 : List ℕ := [0x19749e06d5e593d6b600f39c8713ad556c5a7be8ee2fb91ab3936fcc7578c200000000, 0x2bc9e6c9707bb40fdb64a2108500000000, 0xc72da45c6fe6c407259d00000000, 0xcbc6488d0dd500000000, 0x15bb18dd9182160700000000, 0x435b220daa00000000, 0x1518b00000000, 0x5222400000a0024, 0x4405c18da210c00000000]

theorem s8 (a c : ℕ) (h : exts Tb 8 L9 L8 c8 a c = true) : Rng (Done Tb 8 L9) L8 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c9 : List ℕ := [0x9bbfd06100000000, 0x23d7a3ce8152167059052500000000, 0x5c3d5618758bf5751ae1318300ba42dac267c3e202b449c3a34b9efb30c00000000, 0x6d5667eacd882b00000000, 0x17b8328fd3930f9c2b06d69663bf72cd2bc27c3113b7700900000000, 0x7b55fd0f17f75f75c98dc336b1700000000, 0x16a46124a61f5c7519e0ea7c864900000000, 0x5100a0044, 0x9d3b400000000, 0xa0024, 0x24a0024, 0xa411500000000, 0x4899dd3e3680000a0024, 0x16c5819fe7bb17f02f281800000000]

theorem s9 (a c : ℕ) (h : exts Tb 9 L10 L9 c9 a c = true) : Rng (Done Tb 9 L10) L9 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c10 : List ℕ := [0x2dc890f2b1d8dd4a3aa7d426aa4036b832f5400000000, 0x5a0fac95c750c748228d22cab0f82ca3adbd300000000, 0x49a93f97c8f5e0f93ce8bfdb31274e1688600000000, 0x1361978cc65493d39832b9ebf0884fdd71dc1e0f49dc5635109a00000000, 0x2f398c9773a121dac56610e1fabc5efaf51f748b5e4ee8aac9703473718e7e4ebdd023a00000000, 0x227fc5e4ad85439740c2d0fa3253da28e4161be47877fd00000000, 0x11748e6cd132f2704876a7e0e7d6302d00000000, 0x28a35bddc00000000, 0xa3e966c011ee00a0044, 0x6f26271f5133d2a28ee3b0f112a05a1f8bb243300000000, 0x1f55a9213c756fc30a3bab4cd6571908e0916f7193815091556800000000, 0x190ade042e60853eaf4c60000aa0024, 0xf3a46330d6218e256248c02db0f49d51b2f87f87e3f00000000, 0x11aef830f72f9ab4c949e7d4900000000, 0x7526a293e8c7564019edf59a00000000, 0x29451510abe28bf471c7eee20ec980b0350dcc22e6800000000, 0x25064905f69b5b26d9b18118633a5a3763c8d400000000, 0x28a0024, 0x2ac655c6e652b3a3bb7cdb962106a3536da4f7300000000, 0x3392700000000, 0x5a0024, 0x4a0024, 0x180d01bd64a1861f0a6f0a4aad402c00000000, 0x6ab7cb4642ec600014a0024, 0x13f18ed72d6873fa6ee16d00000a0024]

theorem s10 (a c : ℕ) (h : exts Tb 10 L11 L10 c10 a c = true) : Rng (Done Tb 10 L11) L10 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c11 : List ℕ := [0xa422c384000000000, 0x19a7d2cb9df465402fca00000000, 0x494554b878c513f417e2ff249f0d76bb9900d00000000, 0x17504888f45aca0284197b67c2261f5c5bcbf8eb240800000000, 0x34a83e9f5608ba450e523edc9f7a9ca0456e0e7d89f95303a06a780286b00000000, 0xc14ad1a2a1f1f66861fc8957348575aa217fdea8df57e488f7fee4c4fe75563cec48e2eb27e8c19cfe976b231be83284947526d19fd8d5ef5bc7a81ddbf93c7b75b6e40399d490417bd3b3cba83d8bf7b2b850dea1b3995bb6644877a3e70b2032f758944700000000, 0xe855fe671eb1cffb120ba9b80aa0d4fb8d58abc1260be4b200016a0024, 0x183830d7703b15a7d72f984d3400000000, 0x65539b53fb8108d1f3f9a9fe6d042e00000000, 0x2f6b0058b70ec9f1cc46c6867201fa8496d44c3b716461700000000, 0x411f7f6a99cd346fd5829ee90eb2f65269bf1e671a4ca8853312915223458b5bb7893a47810002f2388da29016f10e8aed9cb2ea5f15600000000, 0x23171700038a0024, 0x85982581c35afc07b8d1f53eb41c06add231e00000000, 0x833ffae85609a8f3ae52ba1d55260000ba0024, 0x1652d4d68b115082b8274544f5393aa2b164a3864a1251645b00000000, 0xfe73fbe1b0007d6adf77d236696fbd61000000000, 0x27712f1b2aa256f43798646b0500000000, 0xf7e9c2ccfb054ef260727c0d800000000, 0xff52561147992446e09f02e76d1db4162ddff3da2ffff0ca06c85d00000000, 0x1c33cdc8ea846804e759d611915b1007f0062, 0xf21f8d112c99796167c1f7d597f967400000000, 0x1684e3dceedd137e9239333e36ed0002fa0024, 0x3d708655dddee9d4a51e57124ceb362df9ce04923f00000000, 0x7001279323a9acda0a599dfe33713f0062, 0xd5f685a2fe40d7abe67752f5c5d295a07cabc00000000, 0x9f4add0fae061e3a8989885f2d72f3ea1fe6ca45d3b3e3f6ad2fe5598e9db900000000, 0x1e448ec6cb28002ca0024, 0x70a8089f918a82861eec510a91a52f8fc99cf200000000, 0x367305d43644bc3c00000a0024, 0x1875b0404f3db60d53bae36888645044700000000, 0x3cf520771f46f4c09920c27e08f4200000000, 0x6de72ae6d66a8355e4146170153480a0044, 0x442f13a8217fe7ac7f6031073b95c2e3300000000, 0x365d0fe5c734f2acd7a2b0931e4e00000000, 0x2a0024, 0x417839873f35999fec6c71f543a800000000, 0x71d9690914f51af2c51b9c00000000, 0x9f76fdfceb04e986c769780000a0024, 0x9867c1c44b33c50e600000a0024, 0x5a0024, 0x14c210a144af65274d2357b762b6edbba3fd9afb400000000, 0x78fcfc1b33eb5b2fb0a02a200002a0024, 0x262d17cb935f17cc93b780000a0024, 0x6fb54b5d908002ca0024, 0x15607ec74175afb900002a0024, 0x62754760c16b7210321a2d68b404e0ce680000a0024]

theorem s11 (a c : ℕ) (h : exts Tb 11 L12 L11 c11 a c = true) : Rng (Done Tb 11 L12) L11 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c12 : List ℕ := [0x35ea474def9f7eab14ae70eb6ac134987951f7b694de400000000, 0x55407d0da8e1605c82ddc038e93bb9d00000000, 0x169320d027c79f4e300f9ea0c336df219acb5132534b00000000, 0xa14dbe2e46c2d7b1f52cd6cd76985a41a00445bf1fd73a28b7064380d5c107c3fa9f9702112493632c2171da1b8384a00000000, 0x826be9aea8f6aea45ba354552b76e46fd210ffbc8959d96db507bb74b00000000, 0xde2dd12077b22b640692e9db3ed959538f3f4fca5d427e00000000, 0x515dca4a63c74f1e79133957213caffd4b5dc6dc63e7835df61b033455b3b0a6f8ad00000000, 0x3caa85dadd484292bb247ddec3ec933c42f6590fd5f6ee2789da0112cee7f04b9d517e32955de5fc2ed1a8bc9d3db86a8baafa88d41f37c51a7f6d6283d3d7dff6071ba2900a298fe752bdbe54ac1b97a1efe618445d00000000, 0x18b6e2d584027aa187def9452137db768ea9f8a1ae48733f4345c365b36b0c07504b027e9558f532cecf9315f08bf5940f83d6862a149e345a8dbfc53432af91fc65c72752132e79e52b2760a031cdf3c0c410e9f93791d60e7fe7a1119d3e6c4a4546fdc62ac29ab49f21a5d0db6f2e274880a3d642c750a60f263ba01915e2b58e1ab6ab0ea0920eabd787ae38645b5648f6a80387fd62235c99bc61e9722cdf4e49271702aedc5339300000000, 0x8ca1cfe79f30191baabebf38503790310fb6ca25ffb8982a5cd2ec104aa860069d9e10a0047, 0x74bdbabe21c432bd01f5aa00000000, 0x8b657a4b2cf75d634652805b0d21594cd360ffcb475400000000, 0x2442ac485199a9aed84a632a6d47913b43bb1afa1df86803beb726b45a718234c7db7b8f758145ef4f1861cdc866468364a657e6fb51061890ad0e7c99af71efefaf00000000, 0x1180690dd9ce4ae788ef41513e6b099cbf725db3c27a8ed36af3701f7ea104b4afd83a813dd97cb1e894b360d3a21c447101da0582bdaf2870f5bf65272ab76a27ecab7c5a74dfcb827d3e6997e7800000000, 0x29c80c2806c5623009b98482b2f17324acae009d6de73936028292724810bbce79cd8f8b139270a1bc9945051500000000, 0x1ce2911678db8758d86306cb221b72841f8cf481bacc7b5a55490e8da841a6e1fb1cff063e1e372bcc502fbd32e39a38095e7026f402473fc0a98d760881b03a1f6883389da52c17e1a3061abb708ce42162efc6451bbd4600000000, 0x1816537c45b77e1d478e00000000, 0x32d69bc0f4943234139505dcd2fd789840c41cd9dd455214b5d7a8258f9d673cc4a91d91482a0c6abddc665178ab2361e91a133773108887c8426a714596ef34b91301fcb09490f037f4100000000, 0xd188c86fddd92b7e24a4c5d73b80cb7387b18aa2998886a7a3140894d5be3ad7f9584dae9157658ed5a8bb5d881d756e3efef86e72e971b4edb37ae7a376c400025a0024, 0x5ae738300c818b83a8d9f57a4a64a18b51606e60001c200a0044, 0x4353b40003da0024, 0x739474b5249b27fcd9b44b253c7a356d85ae49df5bbdec2ae8b4766d14ac00000000, 0x4ff9c91c4920a295bf036960425f3f92a7efa0454614f09121f7a74d8881f0f97bcda32efe02fb087a1057fcedfdf8d3845c46944b18cd82847cc9a003df20025, 0xfd8a581c3c3ef015cea0b5271ee00000000, 0x11307a4dd24bd2f053aa4e2210015a320025, 0x95bd265c7c6d1be23016673854b41b0abae45d82879fc238286c89507c5f01bf9cb7ade5196cad264e4b1c59972531d70475e4c0f9323c4d959d98f540d7385572a047ed7f2ec8de88f0f1a74920833831f4fbe92c3455d2ea60a53a7ebcd57fa464c81fe0ef97cc871df8355572b70308c84dc3bf582ff7de44a4ce172dd3ebe195fbbe800000000, 0x7a22efbb88747e0207c565bc0abccf499ad736540bab0c39750563422edb70759cf634dc0a924c9ea6f8ae19001284e1ea591417542ecec00000000, 0x1ac363f36dd5a51b3442d3a84c8b693f1040d476c3a890d5000000000, 0x35e4810041, 0x63722f942cb71012dbcac8780027663a0044, 0x42209e19318624acef87664d1a5b7a873b77300000000, 0x10ba475898c8ebf14ee643aa68707200000000, 0xb359279d5172b2d7352a51fa3b5e9a82180b7e3727bc00025a0024, 0xbc5468c04c401df0ca16a60601557892f2605b027f0062, 0x100cb035952009cc01323c6ffc14acc4fab46a319805ed4c8309dabfeed0b8877f1f1c5dbaaf98318640d4534f96d27a180385c7202acd800024a0024, 0x53ccbb420045, 0x2d006e833178bcfdac0204300025, 0xa6d5dcc5fa1a86ac0e552fd13a428c0c66c472540677144bdcf17055e93dae93d49d7345fdf32aeecf288659f72c0ba9697e95855c053e0e38f46293660cb676d66384e18525def121bb20d6914e632fbf1db4a145bfd48545f7577785b3887547423f1a49fca14b50c9baa6be25dddcc70892936be3acc6b865300000000, 0x4a83995e6ddd1a4a2d7663c6f59b3815dc9c9c6a031f1bf80e4a13e3e10ca321e9a613293447f4f218bcd5b600000a0024, 0x24403000044, 0x5417da426eb383fb1bf95b8dde2110d04123eec413f0062, 0xa8e903120044, 0xf71bf53744ce0705400030a0024, 0xc2264c95b88cc5958da7d91460dd2853da61d3aec539365906a94617ace000003a0024, 0x52f205ee8107b36a991ae46fe184ca98c900000000, 0x20a552d2f643c7e8a679742c3df10361c10ab66c0ce00000000, 0x8afcd0c76a399c2349ee7309b6bf77261a8347b2681890174697643f0062, 0x6f64a85e55d6d27cc27c24fac495aa97aad28aef64dc0ef162da8dc2fd303f3da209a6b00000000, 0x1b54aeba859ad4370a2b133eb9bef1c4efa93b371727c9bff501bc00024a0024, 0x34babc0039a6890041, 0xb4cca0044, 0x1c126010041, 0x187f00025, 0x55683f16100f179b1ec8d00000000, 0x10e0060a0044, 0x2054afb990a0918f8f4df223ff0081, 0x13176c8963a2f4ecaf55400000000, 0x6b05440a0044, 0x41d26bb60b939ed687aaeda74344f364de0e7ef448174697643f0062, 0xfde52ee583a9dee4715064008e920025, 0x131dc1aa0044, 0x320895c60fc346e4db452fdc30d4f0e78cee700000000, 0x71581dd4679f72a214a8edce64756282f333f2d92f22fbc57c0189c0ca0044, 0x85d13a65c6caee2936d2cdccb7100000000, 0x1c47626f5daaa78570a1fc71c9dd2f0315dc451970203dc13059f22a644dc39488172274b48c20659c4f4f05f3bb1833b051874b628e59e58c1b0b21ffb634121ecefb7d07c8985a2a2602f8dd06d6500000000, 0x589ec5090044, 0xe183318b028b5be4968a65f34ddf856019accc46b0b36c4cf3a07a9e745b2d1769b6628afa343ff67a520d96d1c671994ec9e6dd7aff9e0abe073eaa0ae0600000000, 0x1204860a0044, 0x351eaaedcffedfc600082, 0xffe523fd48d80064, 0x1fe60fe43d0062, 0x52137cc10045, 0x167e1c7ca0044, 0x1504ebb0bd15a469d204a0044, 0x55c83ca0044, 0x761aec19bf758b8a0de4f51587fd0d21ccfac0377a6ee0866ba593e6570d5c3afd66310a776947cb00000000, 0x60e8e4ff107009ca8dbc59c482a392ad764a37e60005f4f0025, 0x1f4c72d63c8340083ba3f8f0045, 0x4e6a8ac8f0045, 0x140aacabe50390063, 0x12ca0024, 0x9ca0024, 0x480a0024, 0x37812d707344af14f187021a3607e25585783032d4a0e35df54437298f7dbd1f55ba0100000000, 0xa0fbbd000000a0024, 0x288ad94ae0047dc9c00048a0024, 0x465ccfcfc2ef8e6400004ca0024, 0x106077ca0044, 0xf5394480ac614684cf00000000, 0x23f7a2910044, 0x4e00bd06f9b36d3595987765d44a0044, 0x63a4fc8b900048a9110044, 0xd8a0024, 0x290b86284b50696aee64cd78248a0044, 0xb3196f20044, 0xc0a0024, 0x5a0024, 0xa588f3b251aedad5cde00000000, 0xbe9f60a442b2103db63f400002a0024, 0x8cd14dc0cd8f894c57c55800000000, 0x3b2b31fe205f747a0044, 0x9469a400af6880066, 0x5d8dd2d0041, 0x17dd27ba04400005a0024, 0x591fd7b62d28d5b03e3b400ccc00a0044, 0x132beb3d9fa9184b7774a266556cb949a999ccb3e29f9b08cbd97200032a0024]

theorem s12 (a c : ℕ) (h : exts Tb 12 L13 L12 c12 a c = true) : Rng (Done Tb 12 L13) L12 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c13 : List ℕ := [0x4e8d6000042a0024, 0x1b93a24598a9de65ba82f350d6436f0e0b9ed1690044, 0x7f287b8d63991eefd0061, 0x506bf1d0041, 0x1f2a3ba22657b9931ef269bdcac8ec5dae4100045, 0xa8a406a54ef82ca7a001ae80024, 0x22308059b7bfe04a5e000dda0024, 0x9340c06af1869ac57a98a7c7e45571ac6ad44061f68d8272ab562243e03a00e4, 0x265368f06615a151851b051fd937e2c67b82e08a2004a56fc6cdf1605db8458214ce38b963f0062, 0x21a49ece79bd2dfaccb9a6c10be45ef3cbbaa1f62724cb55aa18864113911a1444a0a598be1bb91f0e4860a996581e9396a54433ec7a058a6bd1e0b81b8fd06a1789990cb5152d2967329a53764252f08c23b397d352f3f0083, 0x1b2f11a7dab6d60c827427defb734c5e5973dfe5d712c3c2847b4d13adcda03a02d984eef2303f501d8cb0daea9c4b0a838010a0067, 0x84f9f0849999bffcce87719017402e194a7ef67ad8dd25058200101, 0x211f6203c1cc3d9bfd1908d55fd394b4eeebdbf612f20abd276b1cfeea55e30487d9526eb9e69757734cc0359c52a9cf8e57911b42f5e758aed60869b5965e7af7ac36f8b9a2b5a71d72be458578d7564d0df7e10ab64f1e7046b7fff01a1, 0x4762d04dc0ada2affd20765821ca606bc7b7ea1c75b5659032bcf00a3, 0xf47e60258676b8a23374ac093a454ee15f65c2be38dc8391e7488a99b415981118e275452f7b29a09b944e043501d91e600b2d5223517aff0101, 0xba941010041, 0xd1b5f7a0c971e199051fee53cf8c508c86ea93b00000000, 0x99358b13c4a9ffc6347c15ba840e9494ad9559c38fc6159a09c39e3dfd765f1e4163e2b8b22de1dad0cff0141, 0x1c727560fbd5c07c74150041, 0x19ced098789e211b7d62e07e4af81d0275046c5d707db230041, 0xd0440732c72fe937a6ccf77db6af3c9703611e82b822e896900000000, 0x1f5508cbe3d15ea93e48eece1384d10061, 0x20245ff6cc56b854217182207e878e29b6c1b2e7f7dad6fcc06caa7612eac06de00c493102452759d5c79796a64a5b7f8c9f9132b9ddc3345144de7f5843c4e53f2f7b891ab4236e5c39bce06913ab0028, 0x16b03cd3af1f6a7b7575df5b4749ba42d3bb4775228178ec243ba75c73a889b9a868b82fbdcbb5e0a0088, 0x1aef1634e3ccabf35643695eac8d71c17e5ab037c610db6cfa639002f00000000, 0x2526b15978afced40f7f3661043e8ed8b8ab644d73729cea26f7239887f05945b6f4b42eba1b4ea9ec01f181890b20fdd187716ce2a3d1531f50733f6b37178a6ab8fa180a674d6553a49a80a0047, 0x185940140ae6b626820044, 0x73bc6e06fa8c81ddf94220044, 0x9c30e04bc98aadfae98038c450015f074f55e63b631438e3a101f5c7c501378f0178015a4df3087bf97252d0da9b81266f2193e372585aeaa707124f2556508ad378e2f518b9c73231c019f593aadcb93f2100088, 0x2ff3e12efc0484fd970f558c6c7e18527d6213c7735bf216fa7edfdf473919210f15e4ee043ebef262eb728272da3bc4d93e63ccdb9e4f3a18c56868aa5fd3cea0b600000000, 0x24f041f1bc3a3722d08045925b8625594c378719c8c2a243e72df95a1a9d4ab15f985c6e8b570f31507a768a1477587d8cd99e6a2bf2438e32b8d5db6933f0103, 0x7e0b5e4b1e2a2697fd89b8f8e3bf35768fade75c8ac1d8b328803170c0cd2d3cd58c82aa4265dc8b87c541eb7e34c66128b7fd622ee81beb70d557f3b3fbcd42b7a63eaa72c1d7d2c34200c1, 0x3dea56ec7d14d94e58c9e11de6c1aac7f2b43e4571e65823118bb4cb4f600ddd92319c2cb6b597b86b76fef11cd280d61ddb486c904d180d990e68a8ec51431935ba4049ad7b0ecfe517d326210dd3690a6fb44922a0044, 0x21dd157a46db9ffae48517c0ed7c04438b0eb68a330041, 0x12539cf5ef7d64f1c415c30061, 0x3032aabc0bcd5fb2f0042, 0x2012cacd63419bb1d43ae3f421665f8335f5f01a862e375679a8c706db285fe0e11ea80465db383bedc2840be6b7781d6cc4eacfda2253db34c542f224cb3e762b57c795902716700000000, 0xb940d507a831f3e192f5eeea4858ac18f3b45c40c394c84c056a85d761c09af203e5f353cdc65cd297265b1536b12a7b14c175c850b1ae09d72d2944e8125c84859536aa0064, 0xb06a7ed2a8dcd2276bc75693a0b66f155244e9f4a665d0435fd79a12601c6b3978319ec5354614be181e198e56868dc39b0afac0bafdc59ca8cd8fbb40c19bc12e150d9affa22ad408212945533c5347da270b01790c2c6410d1520045, 0x1d20153f893d59823309c6f306ea852647c459cc6b50037a41baf71b9ee390da22ed977a7f06bacfb3056feffd564a97285a6e7111f628396bcdd46ae6d9958bf979b0ac0747b9b8943de7adf0142a00f0177cacff8e3a61c026dfb05123bc12e91e670f3c6ffbcc2d5c017eaab5966f9f17b09e66bed9b363441e8ed6f5c111130f20b3c43028fb38a6c03a7da6897e6e617c0a98cd0e235f0184, 0x349c5017458df319dd0b2c9e4c4bf5272a477a828f2aaca11d0c07d61647cf5b13686e32d820e76859d4cf2e2c09132856bed57335cd3bfc6357d052eea65ca80520dacdd14ac7cc69316ea0104, 0x11003672d7130aacce820086, 0x4811f5f3b6e8c1322c9e27e747c8e861b04204ccf311cd32a3f7fdb99ed7be6de577b0931d287ab1c1b5f224036bc8207995e902af1fc351ebb6c4e8a4a69b304834615c77e6cf45c7caa166f158d13c00145, 0x19f7411ca30fd0e1f8e3b663529c2745e6ea73dc90d528bb0652e7e8c41ee0ae7367ac38e3ba18b950c3800e4, 0xc329cff3ccfce6f6bf77a58db9ad0c52c98fbd276ff88bbee9762da3aa34f8908ee13f22e0d2fe4c65e70b80cd24ec62bccd901fc4a162cf48b8da6e47fc6d6dc52a81f3de57aefe9a16f2c466c4f676c47f8785496d1c68169ef00c5, 0x2f05f155c18b6b0e282d7e56533894300bc2ab5b810215025810bd75b5b539ad7d6e4cc8b55781200000000, 0x116a966c8cd16161f0d5dcc82810087, 0x8181b82cf760afa3576f23f590063, 0x1093e5051a918658e4cb6687898da10a8a600a2, 0x12a5fe1d646977af1919755820063, 0x1840048ac9c51a8f7df4a2584c8b5f22519878c025b6000c1, 0x1e808fe30041, 0x7047831e565c4564a6eab732fb00000000, 0x39262a812cfcde059b4639a4ac3039e004d0b0ef5172531ea8b4da45eb4686a55941b3f956e5c841b123d914a4d73dce0181, 0x3bf59ce507aea27ab771af545e76b239d84dab61c93c99062ce387a6bbf9751f480575d5ac9a527094ff29371b3c93baa7d6776ad858498ef06f8752f1da7592bd351064c613d549ec20105, 0xd2b993d613a9e98e651965bb3e52ca7e1a0044, 0x2349cf5acc163c705f8c500a2, 0x74e18ed5bb7328f1307dd455a882cdfc9800a2, 0xcef8ca79abfe2bd4affaa95d47ab200000a2, 0xa0bd4cfa736e5b30569c8c2853e0ff68d753e949f48ff33c338c4ff0f3f0062, 0x4ea159b7db5f077650172faf3d33523d999002a0044, 0x1e0044ac2baf7aca9d385cdda5f009c4ce116442a9235a95f90d45d44a23a295a57935d8e84e454e0313e61f6573ffe94a99e6d5c6f2a67f0083, 0x258cc27177a4f7f02edc2bf67b970469369c656b186db5c87c6852f23633ee520103, 0x16bf99260d2ed742376256f6a9c00399ad10351fddf520803305f423a5698a9cf43d0aaeb41e02c482033b763e6f800e4, 0x8b05417e0d8fc8a2b8c6c731c501f04946895dbaca70784c14f304b190854845c26e969569f2e38c08a14f523ec6870f35c4a01621ee8a1aed61e9cee35e904191c243717fff0101, 0xf403965b34c8fac7ba7facc0f4d63acf1d81419e475564c7aed87ba0b01a1f3be2ee7e7819e22580988ca833f61735d78e5aeffbc809f7d8012aa582afa5eb89dd913c7f0063, 0x3be42ff45d67253c18d0e89bea95280301692d065c7ec6f34bf7b9883fb57bce76281b2bb574a431bfd099a899495ad83acacd57a61088d100124, 0x1b8a7db8c926573eb86cba996c2ae220ec1408b685cc7d2bc302bd9872ed0b30eb0020124, 0x3359f6cc3cc663fc008a7afed5a309e7150f9bb2a8b80ab7877e06efe5f44fa003d72d9b25bac0b99f9ba11b8b5660603be91e8fb45973d6bffb527d5afd8102e9fde177d6c62d08fc8be9e5c3fc4243605cecece9c931929ba92b3a00e1, 0x3b7485f74a5406f66027b9e99feac1656d1b9f7c20c5d7826f466f9f4865e02e3bad6a557276c782a870b7558e509eec37ccc91db52e12d8c03607126332fa532d35d2a3ca5458844434f9b636e4fd9c5c669b159e9f07fc1edfb0141, 0x7667baac7b951e4042ee4d0f4093daab58ee7c398cf4ebee9f34a6815d207b79adab72ad375239bed3917956684da2d80f039127eccbba7ff2cd6c5d815021e8b88f657545ffd2ffff00c1, 0x251b8a4a760c2e52401a9522d52c69226076a0079865e9624d27625f5835115c4b1e516a4082b8bd931721a4cfc1a73cc7e3dadafb6a04f09dbc8106a707fc95fb4d1cca7ef8dbd15ae5641617fff00e1, 0x37aafac2c10044, 0x3513250fb03277e428a9bc4b815721f2e3cabec59c525fea7defbe49586c095741881f5cc438a915fdfd3a89288c104c46f858cec76cff0141, 0x45e6a20b2ec656901890a838ae231deca810f89df6fca031f9b900c09d619eed7da1ba5e29c6ac85e459c51835174fbbba68b900576b511a574c3e990544d5d689ff8cedf7355935a7da4b137f00a2, 0x2f1bbe5b88f0b16c5fa713120083, 0xd6fec392c7346bbad26098a01d5ef0025, 0x3c6048fe219a78aed8300043a0024, 0x3feb81187fb124414ca43d243b27c26fbb80ba1f720b068198a51b658a180a73160805cf0b6529bff0141, 0x35cf349ac470b6d5e48f41fd571cb45105369e5b3f3a5032de2dc735965854109c239f203ff00e1, 0x34c61241ea95b284109d63700a70e31a4b406fc3ebda3da5e6e9804bb69df772918bfa9fdb5a96d1800b8a0047, 0xf84e1dcdc15187ceb4c99fec0d08b367a211647a70608eaa01585ef74918396c48ebaa45b9dc09bb2e8356c4676323313480b021dd3711641b65712bc0d7a37f9608d9ebf59c1f288935ae9212d30ecebabe0b76d3609dbeeaec6e1b2dc0b248386434cba1a197b4f0604422f7df3a0192efc5b717fff0101, 0x608e7e6f4c04ec0546de7438e8b773524a7f5dd5a2c982d7998a3be32bb4df90044, 0x63175a2b22c840062, 0xdd164f370085597147fecc78fd0082, 0xcf9cde9cb10aa486fb2051d414653c1861400a2, 0x208d852005852252c94257959400e1, 0x9e53c0816952ab21e61e87512fd5d39b31689db0502b6670422bb4df90044, 0x779a4b8126417981c0082, 0x841e3ebf9f789e176bb0ada0910064, 0x779cd80e0042, 0x3b0bb85f6908c4973218bab821b9211e585b8b5c4c720d97401be8ae1851dcc972c798afd3a2ab4ca73e4467a7612f1398fa7bbfdfd907a43412a4eba4b899195591e170c3a2a1c897c049700125, 0x298b9cbc730ca0063, 0x1d9fdd85b0044, 0x3cadc10839d0061a655a3ba49dcb68fd38c4cea369ef6dd706598df0891f1c1ff7b35bb301ca7bda6c0365081170673dfbe14fbaf9bedfe1fd4a69a3accd788d48df947865b3c8f9cc1f713ace22a5d42920071212f85a71e1689fd49fdd6f083f7b87020105, 0x7618fcc604f4de800ef7088ba349c28b7c5e1eb885b7aa77def5c77e8eb0121, 0x1441e8779e5e226df1c8bd4dff858fcefd15d7f57481361150acaeb0451abae49a37ce0f8d0ec25da08740d96793a9d00224, 0x120b102a0044, 0x33f790f1f39f340082, 0x6f6b03f4473b935c0293a525af6dcfb7f7786d8f43e2f0fb6b863f54bbe4de67af98f03b2acf2c4838c601d990ea2aacecc2f0371c31de27839b883a2de99b820dcccbd847f55cb0440f45a3a99ffe665446a42cbda49673fc2a752415af83266fcf94c97fff0141, 0x5ac9be81fb659d116cb5b20e382a7b133cae78e25bf97522d06884834a7b0078bc2afb19d8703228a463d80ffa9de540ee112c2e580b5639ff908b4485eae6ce7e4fb7b28b60c74668d6b6f7796357e44058050bbf607caac3c45b0e5480894b4a0a678e370b3f01c3, 0x72666309317ee08cc2ac2111cfafbd5f1ef6f522d629389a02b00db73f5fbb74b98d0be00105, 0x48289fc99f6a07b0dae0046d1277bf297e302ee864e719127f3b7cedc01fd28c6ce46695ae1b85849ffc2138ebbc8b61b72c961dbbe11f00104, 0x1fbadc96b38701a207a2540456e63597917ceb743d5f972bc801e6d7940102, 0x2bc1fc13796cb301a1dcb6422ec73f64fbe2e7dcdb6cd5eb06943835c8ceabe0bb5de1a5ce2b28157250ce12397b15215e1c6361cffd5af09754454b6cd001c4, 0x6a0024, 0x52cd7d6207b38cb9942c45db0262e49b007afedb5eabe8023469eb4eaf6886e1c00e2, 0x59422735a2bab4ccb08bf88b0a418a36015336d9bd68e0155c1ca622894a6cd7ef10622e4fd5f637ad202075a1173e61027e531036bd56ab98f00184, 0x1b07e42898b44b743dad5e26fc33180473ae01b78057eb5e96cb1b7c0101, 0x41a2070eceadf1542c80f85716be57ec9d4b10650927d28442f019da6fec540142, 0x11323026f0045, 0x134e4b82463b0a9566dc8836fb0604c76407f49458aae2f0e986a203a5b5d35d2fc575a7b7d2b3770d80aaa2f7f8595d5f7152c1ba7719f7cb3440bef70a1240e3a0059e1c5a87a4a9ae6af31574c6480d15c25494076e09ab72579c58215169ab39dfe98e9231f3ffff0241, 0x13f2ab618d387ba7fc8951a3fc824ab01ed773e58aa83567853e0656d00c3a8df2224d8a00e2, 0xdf502ed833c0062, 0x1a4a0024, 0xcb53f1820043, 0xbffc20f64adece96380e108ed0a0a1d550081, 0x1509f49891c5d0f6f5bb9123c1fee400a2, 0x5554d2d4549e857ea6dbc0081, 0x1b866cae3dda54be7e7d7507ef100084, 0x8c2ddad7c486f7089ba6940d31e86357815a332f593656e3eb093c200a5, 0x2397dbfb496122d0af09d64a0d97acff3ff0081, 0x704e29e832fdbc4dec4aeca0bdba178d712b4f8a5ecf8a2ea207b480c2b9056bb434628d5b0bfd5fc1d05a940266a0e3e18277b9ce0721717844f129ff00a1, 0x18baff36620044, 0xb38ac1af0042, 0x2797b5b0d5da39136a0abe3af023241586590643a15e42772bedccb884f9667e8b7e021c91840098d8ad85f63cc0073d53cc068a0067, 0x13fa0024, 0x254fc864aa7d7675dccdc7de34e7ca6ffe59ca6a4f5f3434514384e8520144, 0xecd3a726a5fd623fdcbf06b7944ba3b8c6a3af3918f0da0a00a7, 0xeb7218b546bb25e940082, 0x1c06dde6b2786e5821041a0400c2, 0x13a4bbe65d8f1c1c028aea715258f4a5927b883a00c1, 0x908ffd2c7d41adb4fd4dc01b0c8ad45bd4e17b6b75351a5c8ea45eea1cabed90063, 0x97637c59c9931a22c57043e95a98c628100c2, 0x10aa53e0042, 0x46c4b1ff2d021763ffae10062, 0x5194a3848ba91de49a67b0675bb5b78cb19ab56534b2f8f0ac10124, 0x1526b83b9a38e34d4836f6df95800a10083, 0x2d979ab556af5501f64537094e358a189f75103c25476aa99323f0062, 0x4eb0592bb1e061c269ad469d00419f08f4cdf6644cc74d1897f17a506039ed1aff344a37755c7ee08501d446c709bb082fa21f2fcb29362c3106508ee7dbd0cfb0649e6b7a9862f9a4e4278a16dcabff7788ee46097a7579286372023561847de89ad4bc8f2a497ae9ac61a254d86414b97d4f1309468d08d1d469c3409191df41aaa5c00b56d40027, 0xc46266151fb50ca21aba9740c6f898ea3533b5e800a5473f75959a28794a4a58261b0081, 0x1465e6dc0041, 0x82330563339520064, 0x6dbea513ec5de20667a1ec746c461b5fc354757796ee790473400d0c870f0799cbf6bd7dab8e77480310102, 0x3b8822b98d30061, 0x1436edea731020063, 0x6aca920042, 0x16a01d6356dc1db1a0081, 0x176cf3bc9e93e86f96fb95fcb90330c89c0a69d500b0e1fe2f96bb19667eb794810d147c4ae9f8f72f455c9f31fe5a22be10ac2f8d1793a0810244, 0x160b3bc6d956015fe8f8d5c536c8c07002a54a9d22e50f87d174f7d149f4b31f7b9f5b33395cfdbafa1dd5f704400124, 0x728820955ec911bbefa0eb66bbb596a601dca76800e4, 0xf08dc9d19e50ce87d77f7f844660113a969cc8c11bc3d5e7f37d247627fbd7e6bc80205244125fab10124, 0x6e34a1310044, 0x1de7dee8337bb90063, 0x44208e1dcb71e40386b4c000a4, 0x885057c1ce510064, 0x545439144da9c39c5c24990062, 0x165befbf05cdf30b1eeee1faa9fa96e0cc17e74544245a1024f2fbcd1d48836925dbbecc75e698b765fcc221b817af47d30779aadea35edc86b281df744fcbd5cc4dd4d1faa75d63f0062, 0xbdffc768b0044, 0xf3218add7a16bdd7479e9cb09c50062, 0x7a4883abf593b6a6964e511b7e0b3c20b1401f03b7fec29992bf69836f0a744cd99c0aff766e93bf0d6c3c1a3dda8541001a4, 0x14569abe68f2def8d68c40e917eacff0081, 0x3f794b305d5a0fd61560c49b829070cc0082, 0x122aec2f0042, 0x2b19570b953cc5fa254b926f11b44141191bb0041, 0x158383019b3de16b5eaed068b40f0063, 0x9e8e25010dd6574ae80513180f13fef637ba103ae10102, 0x30954aff6085771ee29bda74ca5d2969c94057b4d45d1231c86a17aaf1df8100a2, 0x2f9d07491027eb4c5a0044, 0x17b084d4b9e522483549d431df9a6f991b31e5e93413656291a614987a0081, 0x2eec34820045, 0x42b1d01a4893acb12010045, 0x390bbb3856fe40062, 0x3f4f400af673041a74105b946d14cd5d88428133d0e0ade91f1a813954b6a9c68645f33c3647754098ada23e1b6ad520d93af00e2, 0x2a6236b85bd9c5b6bc0082, 0x196e427233b2b2f452259ee411244984a00c1, 0xb62e0022, 0x309e282600044, 0x4d520c5c10044, 0x569a355d957c1078a8887cb64b45e1affde9758b13df3032502fa389be9b4efc1035f15aefcd515cb56f80e12c63b874a62ab87890e14f531883373fc80ddaf90e8d1e010225, 0x198e99c7e53109da58207511210b1452c666ec5d91db4741f9522f33b019d1a94f1a63f03496e28d590ef27ed72af791ba115e7b373b1c2b79ad3489329143d55b807d6d782bbe5a9b3895f6ad8a67d612c9405186d320c9133caa1f9a2a44574b5c7554572220243, 0x967c15792bd034232fdd57e8d8d15a0c8196e1c665b701911be610044, 0x50f1bfc0b18b58dc389caf4625a000c4, 0xe24befbf20044, 0xa0b2fc5a0044, 0x26e680024, 0xa1cfe5658d15f3924610061, 0x19978f2fab3977964081e83978d82c1b685400a2, 0x9e32e143750062, 0x31d0f3f22a61ee030041, 0x185b31890041, 0x48ccba10044, 0x1911bd0041, 0x10a0a9800c99c4ad7e1830d0ca0083, 0x1a47f0e7bb8ec7400084, 0x2f07c356b8105f0063, 0x1eea0024, 0xc7886d8d031310ba0041, 0x17523365b280061, 0x2a62c9cb5bba0063, 0x1ad87fba178639a2d04d0175f8cb2aa79c8b4369410212bc1c30d1346452b7c4164a0aeecfa56ca202c74d1345d720295ece04d69c535d1c348cbe29b02d310264, 0xdec8fa139d8a5ad3805dd4157758e270e5ab8774200c5, 0x43a0024, 0x11779aa81f3ca63e8d983d00c43f7df0083, 0x2787d086a0044, 0x1f1e0021, 0x3f7e0022, 0x13da0024, 0x1720025, 0x6aa404b049f68b47032b6810c8b21f6767d271e715a783793cd4851f3f0ff634f36741b64288769d41eb3415f10e8a099f00e3, 0x3dff5bcc4707ceeb14880047, 0x81033a677470f7379e25b244fb099a0044, 0xec18ec800044, 0x9330ba29a9610063, 0x625080024, 0x56f10021, 0x8a0024, 0x2b17086e884aa973be9faac41418e4d62bffcfc3ebd930ebbf0c72a654287c8ad414b7fe542ca60de61a1e46c309a8411fc31b358bb5f410106, 0x4ea0024, 0xc9b64fc1fb8046c7be52b385b27ba46e3ede9b733678517100000000, 0x15def0025, 0x11bc2a7d0041, 0xd29673e6a20045, 0xa2d667002b0869e99e86a47808f9b835ed5c9ff56ee1a9c04b2536c4b0affb935f765d8c19687cd208e0ec0e6f7af0d8a0106]

theorem s13 (a c : ℕ) (h : exts Tb 13 L14 L13 c13 a c = true) : Rng (Done Tb 13 L14) L13 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c14 : List ℕ := [0xf70a78f929b4f8fa40481d6860bff0081, 0x4b4bc950041, 0x1ffd4d9e68129748d43b744200a5, 0x900086e156657d21e12dc900c2, 0x5aca386a49930fe149bd5964c8755ac0cd7e1342cf890c55ba60544525f94a9ff00a1, 0x2fae9ee580b641ca8b9810087, 0xf8afed0041, 0x3a651f5142983ca3bc2493e7d6e2cb2daabff0081, 0x18000761b8249819158213d1b701470d4a67efef187edd05db4a2a5f94a9ff0081, 0xe5ac410293bb5b0597b50062, 0x7cd8b6e295d4bd6f0082, 0x676845bc8594284652b0d4a500e968ee42cb4db4cead80cdd74f81e1dc4aaaa69d1bedb877c8ed6bd2be3142c80186, 0xf409cbccfa847288e6a0f7d87a32f70ecb4e7b0fd93e200c5, 0x42849114ddd421192e9c16840f64aa8a60095e558cd29a8bd83dd8bc930b261ac05e1a957ae000166, 0x157f80c08efae722461010087, 0x7577661357b50062, 0xad64add7fc6c9ca6e5a45957847f0062, 0x5ff693449d26adbb43d8988d6a25335e16bc946651dacb0ad9a3f369b30fa921dc11af1400c9764330200ee8a1f7f5153195accd5b935a78bf7ad88c1a09a9609c5d0afb9f85682fdf51e1349d2ec025c9c900c6, 0x5d1a727c323cf4e792e9d4d7aa33171a72c337cc313106a368ff1aca1ec9cfb60b35a8182ff4eb57615c2d27e455e1fe39dd4aaed5e1eaea0074bd3fa6209d5d7b36483e7179ff0081, 0x69eaf2b202ba8ef92ce54e77bd12589d815c1536f864668ccbd09be77607c80280da505376b4957ac78cbf0d213bf16e0a410263, 0xcc96c6e0c1a06cc10bacfee4c26a4394a254a88e1638d533210121, 0x2d301187f3eb0fb6d8decee7f6a21d7249ad0c0ab653ae84dff00a1, 0x31a4e8f8318958b8043200c1, 0x4f93dd1847ffb503f40061, 0x4d167a5f78a59f81a05359634c7f4879c900a2, 0x1deed52ddac5ff69dc8df5fc20a00a1, 0x1d12b2be510061, 0xe8d8899e43219f441b6700064, 0x10fd1ad967918bfef40082, 0x30f53d9a0043, 0x339aa25632f97d5e3710084, 0x1ea35f96df41708c80082, 0x6bad36dcc60353685773c47e6f523bcf82d72550e2ec1bb3f9dfa01ecbec0a24d964b38338422d5bc0a79fbf4cb37b1bc1025c9917de9caeef960303a0a0088, 0x159e148741fd1e73f1c7846e3d6783b62db055a32ecf4da59fe00745c8257b7fc9162c8de0244e486e6e96f3c78f531495f8d2161f7fd78ea9d5493bb00336cee62d3040f8090dd543c7ef55a17a335e239f900c4, 0x76dbfbaa02ea6f4673a35a640418287b7376dea47885c112811536a3c4ffc95ec5c38e5e639938e42ea045762c225571d13b878dbb50b3a155062807b7273fc5c532c45a7db879c19dc96ee9b6b1cfdd3bc2f72b94026749c3b8bf1454d127260362, 0xaca67e1a10b061338e1e2c75b405209466062c15201bd0ca50a739f5518a486cb75f6a56b76d488e4fb33ce66fc5fb6c33c7e22f924a15aa331b5b832f9a5a3b3e91c0ee929dd358e51419d1a8fd0c6a4e91ae0716c645ea1f68b8f62be8e5720f76dc92c2775c65d1a84c282ba0084, 0x481ac8f308b47e2ce87ba68fcc594726903523b238394d887f04b30faffd768965868cb98967cfc65b27fcdd7335401ec8ea33c8412663d2785618494ada38ea357c1430c315427d54f2418e7179ff00c1, 0x732803399f3440752e40b29c95f7541f0ae8ccb24178a3aabdcebc94894597f66e41f2ca0ea0163, 0x1cddd5cc84987a136b1db05be05ab56699e3f57167fa663e7749e9b54e0102, 0xf9fb87e0482f5c3c9daf53333c55ee20e668c3d78b399a7f0c0f2d775d91335f32b445520e2e71af879a96b20b088d33d29752679ca545cc329981a6cfeb2c9491d883e9f1b07f1ddb01e7dce713d52ff46132376227632aecb44c2b68259a4fd03e9c9172e1cd3d60904403e9b113e541fab73c10eaa985180074eacd9706e4c14ad2e31ca29a0c5e2c61bd19613f0a212a3007688eacabd23f3d76d5f27c3000469c1de02a69f9df1e5e79510d50c9f4be0858ecbd7ff793de68fd0f0257f192f1ad1c668653284fcd1d0d2a3181f5109fbb117163a8f2805d5451a216de62a6a38fcf1394bf1e518f8386eacf8bb6fc1e2637c92d85547ee46735e49812dbe2a92c40201f30c5c70de9364da1eedfdd150e11e67fe2570bd2b2691d75a060c3fa6c7c73e1e5bf10cd3f9027d17142f76678bfed6c3969ded5d4f65df494564a39d9bf07e3, 0xfe19454650d972ea3cfa3157be81bcd3511154fe1d9dd432e54bf528425fcefbda96e6e1f69d2a1a5bdf50d22166bbb5a2edbbd8f3c30691748f12c7d9415bffe118a84ec29f2b8e27cc8e53f027996e9f47b11bad3787c4959ca4dcb5f3dc5952c69ffad69f7d49dc6addc6a7d1f0243, 0x27efde99a1379f246d93bec93636c35d236994584b527234b8e38c39fb08c34cce79b679498dffbcfb2a294aa801699576e36d93d76c7a7970c76a3ef2291ee34915a1b6e7020225, 0x6a0024, 0x21e371b16e076b0f162b815c085edaa6b011f0a889ea6530f64e8d2389d53f091b4341dd268eb86ba299398fd750bb17d4b852ebe853e29a314548288db86c9ce7e7dce862c218d001e4, 0x14d6a6b355c41d4dd262836bb8e82f109b2655834fa2c4b1bb12e84e5631b97b83a3da5b2d60159a185d949ce9cae8a9723804920224, 0x12bd2a8023ac58e9d0efb7922f4a76f89c7f10e66ab18286d0a14cc80141, 0x3011f7e0d21fcd88385523d57a00c1, 0x11d8d78f0d77da95b8fc617c3475d11c9d6841fc72371c260181, 0xc621311f5bbbf2ab074c000c1, 0x3f4d34bd2d8189638141cbac08d966fe6e1e9cb52fc7ab8a37305f40ca21c3ce19773820147, 0x179f84071c3cbe601bb6f6d4a6198d62dc7d970d5e4cd960fc6231ca261632d41ca249da3642b14dd9dc4520124, 0x2a69279fa2aa4b1c0a276aa16c69010c6ee4c9166ccd2ddfc94aab436af3ee95da8ab556b6b69ef235cfbadfa17a84ca65eb518013c71aab6728bf9748123b9ff00c1, 0x12116a7384f951f5611edf615325ab7002483d9b645066fa0b797f965facc5130241bc73a000c5, 0x34ed0755a1e64cc5590229bc4dbbd9361b4921160f6f3b8a2b2afd17c5f1091ee324eaa22faf36a3fcd4fe85e099f5f666578a88127301859291b802ec8f515db49661039200ed174336b3736d3e808bba0309d70900a8, 0xd655d7c309df7faa0239247376ccef4fe52202a4a19f20738e36574857935bb2090edd9c95b484d0471a66bd5bc0df809dd59688be1e1364eead7b92bdd8611bbe9b496e210165, 0x67df66058fab4688d8ce69135099d36d942d0082, 0x2ac3572b97a744dd4e8b0406919cdf178c35ea5c13c96b866f0882033e6e9d882b3f6afad95269325a1c6ed674f118220105, 0x13c7369a45da6e905c600b0f5000e1, 0x632eba2bef0045, 0xa6756020041, 0x39368b8c717898273e530fd1d5d8e98fd2aa95e196d0b62bf4c5001a1, 0x130b9f12b5423cbba84e77c68dcfcfe2198d2251702800e2, 0x1293318e1f6c1a1522f6a020b8d4f7841099bc273a5c8f723a07f6ddd229cc38c167a8c262818fb009d6f543016c0cf581a663eb27d2893ee779008b22edbd28bae57f1202c3, 0x4507f3ed20044, 0xaabcf0025, 0x730bc85bd1915bf541d95316912700101, 0xdddcacf0a712f6a36e5f100a2, 0xba0808109e9dfa6c00083, 0x16f69beb209e1911b300084, 0xed086e810044, 0x11eed2750041, 0x47845906db431c6ab188f26d4d500a1, 0xee49856ab77025499e7606062457bf498df4c61649b47a7e37b7d2f14c0161, 0x1c9f379235ad891362ec4dffb03e689c5ffa4a1b5be8cc5b5a4ae941337cd1a88cd7881c78a50098ba0d1abe88d5800206, 0xe975437dbf585e20081, 0x1d8530fa0049f3012236105f02e2bdbb80102, 0xcbcd7b363bd959c3e21b76e6bd693a475d941327e077ee16b1b24545fc608113aff5080b675411332c49cc6138c756e75ff7641e1c244777b3ba853f78856feac848edc24d3073310224, 0x9dfaa05864d40f3d449c8dcdce9414897ac62b3dd0161, 0x61cbd1030f05ff3c49a100a3, 0x1b421e5111dbff1dd66df4365c0e590121, 0xeaecb752432f18d18f9f2ce12522acf450dabd8be4000e5, 0x8bfb49a73d76f9df371ea01940c2edc5d96f8380a807954abcb956bdb0aeecf1baf0122, 0xc19453cd423f462f00f176ad14ef6a74b83a6d41e655948900d52b26d88553ac4154dd9000147, 0x34480eee5fd9e182416cb0289d12f1b952dadcd7eae667efd23ac600184, 0x2392a8a7d37fadc9b817983c36691b29fff30547d6909f9b53a867fc0ef7297eb3edb44bb6e392d5084cce650fd717aa3197baa50d06f0d36f21349ee09f1c4d85d4bc7b1d634921ae0e0c5b0967b8b62855db2f91daa401c333776ade20020f93e4b4147e249b7b953595fe29b33a8163694004793365274f95d8d3e0b0671f99ca86baf7275010402, 0x3b39a5dae069bcab329cf543b9cd16ae78bdf99d8d15412b26bba0e9b9e2a42869695d244a3f3aecc92f69089459d3ae67bb4bbd9e831fa7c410b636b1b8f8a46eeb8e89fccc0f1800206, 0x2108d28c77ddb34bb99555b6b53ea61ed63c50d97175c42f683d7089288d99b15373ab47e954bf5dc973aa000186, 0xe80fe3a51320063, 0x43f3db492f66297ee1c379cc63b4519c11aa841ea0d83420979d8cb842c90083, 0x72c3e7003ace0022, 0x360378b07647f58035cd00a1, 0x526a14e82624cf03ceb8039d174d66904ce3fa8dfec063169000e4, 0x2abae304f9834d09d75ef4a3aefaea32ba3aafeb09a50750b1cd23e8b44ea9b00055de2adb820351ade63941786285aa48ddaa38192c00144, 0xd015954744105d86baa8118beeb6f62409e10103, 0x31dfd4d95b1810062, 0x1a870da832aabe04e60acfa0c1cbb00102, 0x341b9241fa5727fba4b71d07b2b32ac95b89d40141, 0xa66d99fde4c3237330ddb3dfee1b99a2fa7c6bb47b60065b06111973bfeab2f8bf3065d9b39a399cfd972a8dccf06915a1d9a25439220144, 0x58e4ba1c1db2bb30de8b4c7724f3d9303d50250683cf69b5cee14617b601a1, 0x195b84774e10045, 0xda90ad88536e76690082, 0x4c9cf2ca02251804ac9d979caef20d97d0a07b84b20ade5917620afb9e1526aa6e5aee22c7c9d797b1192708b20164, 0xa679e36c80615a287f6364520800e1, 0x4e6f546d1cb2d9dd1aec9000a4, 0x4b78adbfc049bdfcbc9d574a1fcc42158faccae2a8ac28c010ef3f8f26d11ed0feec33ab79b33d3d4b899e5f8185dd3bee4c001e5, 0x2099268bf9dd5b1a13257d6b1358df718e0a132c3f14695b4a23066a1573543ec2e6496463b7dcaf1adcdec1c5b1f483084970356f88f83973c6d2f8cecc2a49c8f5bf21b1be45a5517008a8dc486f989466beb0271a59c3af6037d8f41610e58109ff9b45520141, 0x37acbc0eb7b9ad6fa1964f6d51191933d00c1, 0x54b42f1abec99b3ae46fd0a412815bb769a5f4a5877621d83a0434028b26a0a00184, 0x967fb22d59f7048f25376fc6ce6bbead8c76908bc713d5cfe0285158d0c82b5600144, 0x153c1295797fc99037cf4cead371e9a5d7f3892fda626b4fad8a5bf39b48e8b1037e9ad668b6c66c2d8c19a254801e3, 0xe369f2b0ebed5338195a55531dc90ad648537f940fe0bdfc0298df51abfd43911f2024a2902f8d3c119377f705da2367001e4, 0x2091bfda08603b7be2e810cf9e715886feac85c64f080f37e4707900fa3fa88cd36284fccc02152683180183, 0xb9d7f42bc2a17ca4a52800a2, 0x89cec7ddd3ecaf82d6af365998622d0c94b10089690123fe14c887f76c95201a1, 0x37b4548d90c58ee68c2242db26fbc7468c3aefc8ae00e1, 0x174f755ad3994085c5a5d6cd0015ef8b832c87abe0d44d45bf64590ae40fafc810164, 0x1043b2d4e8f8d3cef9d8226c4b9a84d60e0bc664d19ff744f3f7b6256a310124, 0x291ee25bc50bf359be798387c51cab5d0c5280744085282b55657375d3dd3001c3, 0x609245f68dbb5b0ce9ac42b2125cc5999da36cfd762a88c432424dc2b47c1792bd65a2984a2de8d465addd0a6457f1afde3201e3, 0x83b425d95d952a4fff81a02b75955b46ff0121, 0x2a66fe8f8166a8c80081, 0x4f73e539e13ba043c0082, 0x226437a3c3a1990062, 0x2262181d0d1e11e3c77403325aa446bf2a3e03a97de5bb9d4de3d91a9c99b59798edce4d7e0ee58e45c2971a83abe00407532d44468b25fdb7383ebaf94810127, 0x25c88bf1acb7b439400a1, 0x1ad9c8d9826a252c6300c00c1, 0x59b31151b54ec2eccc6498f43e99d17d36d168b7e6ae7a3f94d3d8d27efc4b57ed3e141fb981a272e3a5ca73233a111646bd83e0b8e80c17294ce1689fbf5b617ab53a7bfed213f00e2, 0x474861dadc0c405918d47203ee34236f3d39f38ed5296fae54463500162, 0x39adf3d76d0428cb44247a7315174526eb90a4fa89035b8130ef6e5f8cc597e9ec0182, 0x19b67b7191d237d10592376459c27e2879af9564b573820101, 0x2d829b7632c4521608a96413292f5d38de0121f8624d35cddbb00123, 0x202b3096e0494e311cc2067400c2, 0x66eddd080e67aa1a5f05b343685cb7dc2c2c309f1d757b35e52140121, 0x48a0024, 0x20a8981bba4ce80b650082, 0x3a07096ebd005ac4df46730024e00d4b3e317ad495a527afeab52e659330141, 0x3ebbe8a7e3fb18612faff2c58efb93ccc91ef5504ef83ab935e736cd4a1200bc63b832afb3113578b4c6387f0123, 0x47b6a5fb756e8ec77db4b415484d150720c8ece5c916a787b4554179b2d34f0143, 0xa9c183b6e9b3d71ebb5804bb7b741266ed9a26759701dd40102, 0x27059eae30177c2a0eff6c0aa1d60cabeb7879807fc25aaf8e4220896c6bd0c9f2ff466e59f126f30d48fb80183, 0x751c4ae5e1156832e809f4d780dbd33f14bc4a703374f2a2800127, 0x8fe9ead8c54b4ead920082, 0xfb6738b5976220040082, 0x1165454a7afcb83f6010067, 0x120e71d31257d5b00082, 0xb372e4dd912619dd45c17ad8aee800e2, 0x7bf8044eb8fce206285ee7595149dd140c358a3c5b37ae11ec0b1df66905844bf810166, 0x1146d5ddf1e0c98625923b02aaffb5180102, 0x69c3ddcec142bd30953d782dd309bc80100c8, 0x52fa26a165e97a6e40082, 0xb62dbd409b10063, 0x7b18eb6310b379499051be11a4dddefdd603412336cefae32cc2a562e90f90c7800c1, 0x424480b30041, 0x2b44d7559bc96855df0cc5b4798cafb107b9793e3998fcc2e3d580142, 0x29b2c63704e082ef86ee3174be400e1, 0x48dadbe8486ed1a43bf17d25ab160c182379143f4c0d9857ac1d4450bde3cda8e7800186, 0x170e8b1115d6af16f626d9a6800c2, 0x3b0d9e25d0652335367a68e6da75de9f2a3c4000c4, 0x5e6ad19029707f0a115699897bf5c905b49847b7fbb4d00144, 0x340930aa20044, 0x1971eb17852701fe404dd2e9653ec4ac2e8a17c90dbd634442c19f17d514ae414911d16f031411eca001c3, 0x32a8831e0d2cf2cc722f1e6aea29246c4effa7c60101, 0x15c5ff60d823aabdcfa6e14519da8f1e0165777ac9c0efa0a540182, 0x5aec8c6df963fd307c9894342a0bcd701467e94153a2f6f1db3fdfaa98a6679ae75db93c6e3a2d6ecdb6a676600184, 0x4a9d2800044, 0xcabaff0c7f3dbc5e8e3947636707e0101, 0x1491dfe5f2b81ddf92503a67232e972581ed57b00161, 0x3ad08c16b4601404123ff90cb200e1, 0x15692dbb39f3e5d8fe4885342800bf17ae8abe5fccc0e0a82fa5d81238fdcb48a03c76bc3a201e1, 0xccfa302ec7c492e9a57b20a93e4c6e8698f1d1174158906c596f01a00184, 0x674db6bd29c0061, 0xd939f2a50041, 0x10be82f30041, 0x3bace2c17c6b171f73b9ddda7e81b5b753dd00142, 0xa75a62a4620044, 0x2416fad91764c425979e8d41afa900e2, 0x251839d01b0044, 0x1902340e20d43c530ab49000c1, 0xc2ecc0e762fe829ab3524c389e703f81a755b3600124, 0x35e61a0e10a9b301a4d69e60bea595f7f4672450121, 0x433ee21f0149824c31f240a6ee8534c44e3550295dba85bf1a3c516fd01a2, 0x1773b570a5980a42b32b3c51ef3aeaa8374e63ac10124, 0x14c8ead479d6a0063, 0x164b9a9b8fd6531fe0081, 0x5015b731c22580063, 0xd4f7af9c3247ece271974d600c1, 0x12bcd0a689aeb410b43515c4d292e51031eb963bf86c20a00144, 0x392eaadee7d6a21f14cbd94f9bcc9dc55fd2a1ad4236d0917c9d4dbac5e2e24a6f18ca00c0f10c82c587766904fdf4fc670e326c1883d0f3481df5e14e8162d6f50100e46cd1fa77b2b60fa8dbbfcdfd19610245, 0x1e3df0c61fd3e2f90e5c2af027dd8b936b0fd3465033410104, 0x20186eae8c599cce02985e787dec3a3bb9af504c100c5, 0x1f86d88ca605d7d408c290e0865ac6b029b193ab500c2, 0x867474450041, 0xc1c4f867509487010068, 0xc0f085710044, 0x4ab1f41eddc4f421daa606800c2, 0x1e71578ef8938cc298001ca8b8bbb7925a0100a7, 0x1ace0b565cd5c0062, 0xa41a8038829adac20081, 0x3931fcb35941ee71a604dd956f6955a3416a1fa77329bfe1d3f9010126, 0x83a2fda0e8f711682fd0b52b0c00e2, 0x3fe590b47633720064, 0x2f72aeb410ae176289e6c6f94a74369f912b086a1d51227490dcd6db676f88707101c4, 0x383c913ee713762c177485165026ad23601606260ed0f350032417b714275b5c0eedf7d2ccb0b8a9d37fe98119bb4101a5, 0x28fa625fe930dbcf2e1e214940fa6d1f48e90ade190ab06f972640121, 0x4f071a8b8b2c41d0081, 0x8b718129a150061, 0x1bb992321424942c20083, 0x4f6103ed723e7b0bea5662602090082, 0x6882e395ffa548b650082, 0xbf88a27413afe8476ba80864f86caf800e2, 0x61e2c6da1e0b940480e20f1a98f13949cad28ca328bd74b604061fa1028ab26dcb04c679151a6e9c93b9f9514c62920724a13ec21578ee60c01327a101e5, 0x4a4f99478f2ad0062, 0x52cd8e4fff48095d9d017638c1016d95a2782fd1b02f000162, 0x1b2f7818818326513efc1300ccd2b16f672be4540161, 0x147b4fdd6b79536138efb9400c1, 0x888a54cc2df2e79e8fd1350850c11dce00102, 0x9fc322b185a8f2f45cda0aefe190dc9cc2135d607b4c0101, 0x3f028fc0239c1b11cd71c6d3b54600e1, 0xd7fbfdb0e92e690854852e4eb3864c9424d6f5849e36bb833d5dfb9ad0181, 0x12c00cd0a6918fcd1fd075c128f9872e576250a52e96e77f9c0141, 0x31f93d9aa2a1b1435febeb31e401e19d1c33e6b9b311400126, 0x99324f246102f7f8d5e283cd6c21be19a30121, 0x2ceee80003eeca3307ff313d756ce0fe0160bb60db05702ec00145, 0x50927fe934d86e3b26517c23610be64148c100457b9b49280141, 0x18e1c0657435f0c3b24017a01d080a00080121, 0xb8e684427db921dbc7b183200c1, 0x40ffc7b5bc5afeedcc98a6fec6c20053c01e0492287f9805915262d23e01800145, 0x36fcc2998852d3521bbdca9e721300e1, 0xfe7f741c9c0340cc29d733fcdd56846fe0f856ed97b9987740677cf16c753842893716ba56001c4, 0x2a05152e9f49e7c07d93272c003b1fcd64c15a00e1, 0x5f9e424d27d56a9cb8275ffc1d3aea47bf59a48b97d6885ee552057ed0e7ec600124, 0x849df8fcbebd1bce4e2b8cf774d6ca2facd198b4fd85f5400102, 0x53536c82879794c8763c58f721544160101, 0x3a1dfa10d56b0db1fd3db4568d3926ea132890cb400124, 0x9dc2af15777b528538a97f400cbc466ab0d68a966ab25306f88fe5500163, 0x27df95b268b90b3aff555d9c75391e250000c8, 0x3502dd9641ff413570d890087, 0x6b8dc70bb9b2810064, 0x62c06307c8084a1532434484e7f86ca03d905fc0765ee985872010106, 0x15b0ca95f0063cc582df9335a7fa6ecc00101, 0xb22517a30041, 0x39f6fa98137d9197520044, 0x3a0024, 0x39c44c10400044, 0xc024350c8505bb24e0082, 0xfd39ac582b1aa9f21baf78b488aad9a5763515d301a570f2b7d1a253edf36029f6356d562b997ec79c10166, 0x3dd929325e2e8dc4ffb7b8ce40fb9ec8b48716f3a20104, 0x30f90b03c0dff0932d710b2bb6580084, 0x632022db22c320c3e1d964e000a5, 0x60f166a0041, 0x1b9aeeb9fcd64caee54e5eed0aa6c228e1d06a0435123aaa45f852c7f6f3ebe93210125, 0xcd95ae87f20720c34fe64fb121b115219c800a6, 0x23aae415d9dd5608bf8e000ef2117e9b52fba4962e5df4337ec6cb439be5c7aaa9c60cad9dec13822d01a20f0d53b9aeaab97b8ac0ffaa3836f24c1ad23b217416e7929418f4e7ac38a0165, 0x180bc30614003d0062, 0x796a2943d9df43e09db3f09354dfa00a1, 0x3b97976203e3710064, 0x6d63446a6b5c88d5999976f7d910b8a490102, 0xb877ad217c35c70bfbaa71560c0cedeed1929349a4caf80531b0014b680564dd65e97923dd4c034f16a37a5878fc1e90c8f000c5ebde6c442ea6078e4d781f53bcb8f8620bcc522610264, 0x41df1a4a561d3756f98fe68a47530ebe85f867d6d0161, 0xce690fb7ba415db24d1a5d800c2, 0x870321f1a5712d2af132c74724da127685000e4, 0x25ee7a93a6c091100182b10dd637c87801fa16be802d51ecfa8ae938d36df306cc00126, 0xe5f9d2d4792e3c8cb99ae0904b1bee49c8937296287d017bfbaeeab2f80121, 0x18d371293ed2ecce8b9a24c815217dcff71b4365b0dfd8c3886f8b2612528dbf90323fc900184, 0x1998575d631a56edb1b5648e79ca22440101, 0x360e9a4a83310061, 0x9dae02f57e20d9700082, 0x180685e0661ba436f1de2b5000c1, 0xa5f2e79a727b4fe1e0e50343b4515eac678efa557aec9f3b5fab7373630af2df112f504caf9012001a4, 0x2815d654d8a2e2af7733a79d6f149da7bcc893415f59bbf3daa0141, 0x319b4c56a1b1880a63eb000a1, 0x37b2f5c31c65f602b67fab29d375b8bb875da2509c526823d04b235bfa73bead10aeffef871c1473ce4b0c54488e7daaa3f2224414409801c3, 0x5b91f77449e71aceeca234c9eea114e6db5f7fb765c962cf4c21325e10c0df0660639caf0e80121, 0x78a466c7032ebb75b71d3cbc2c8b6338ccc600102, 0xc48afc08091c32d31c4c63db6ad564e91e016a0bc15c4331680183, 0x187e738fa20044, 0x243dc62db0044, 0xc4e631d0aecc7f107b6dae03823d2e0f5c7e3a3a54c48994760121, 0xe130331ba745a7ad0082, 0x617f8ee9125e50288c149fab6cd913b03c15160dc54d2c7863fb48c6575dc0141, 0x1539d46b9efb5a3bdfd555cc873767482e6c9f60e44d100124, 0x15b36e1de867a35e87c696777cc215500101, 0x2474f762d38258b0b206e5f860000c3, 0x1487a280044ef16f6f607d8c3b05f852979b50db7f80d52b9c7e6de8ba50121, 0x573fb8284ca74d0062, 0xe666a4fa10045, 0xf47f5f463c22e491010068, 0x30df6b1ea4cdc5c7414a7900a2, 0x7fe5fb5095e90089f88aa0f37f1a95100101, 0x49acb18734114fbec14b5349ccb100e2, 0x126a98da1715806ca19a9ca5f5b96b5f0083, 0x14283f7ee36fee825490082, 0x92e86f76d537e8973dc6b3cb3576586c73ccc0c3039e5062b5bfb210125, 0x4ec8bb3c8bf98f0c9f51c0e5309f9f2c7d6b1b5089ff7f7b800145, 0x87bd3f1f5c132e57e06d31f0cf25890dbf0e5d5df9b36fb06d470ff933ed501a2, 0x114f10e9e828200e00bab5f0b00c1, 0xc75c112ec8ffeafbb52e84ccaf6940f8ac6ed37eab6c10125, 0xd29130a26443ab404d0a86cd2b8cf3bc4d58533646142f0e7a2245f5580183, 0xeceb692ac32e1cc600234bc44d3e3d5293524533163eff0161, 0xd1f4002f29aec8cd07d15811100c2, 0x1e24b4b337fad7f1189773b30679f9b66e50e7072bdf73a3cda058ef0122, 0x190d3a14ed56030b28be00478fca62eec0102, 0x2f439e0b940a20e02818e297502f1fc77369fd9aa82efd9d467689e994b5583bd3feae65f0ff00e1, 0xe391a80b2577e7d04147a777459060101, 0x437a22affe44b7102681215106534e46cf2649b5b9a2fa0af4a17744885410104, 0x11a29c170617e400d4511712af87b164e800a5, 0x20fb6c250c71c46ac422b5fd715f6919bacf00940100e7, 0x1e89d9b207ce552e7191480e0e81ebc93c0db2a040122, 0x1ef6bc120e5c5fb280082, 0x118ef27c7869d52389078aa1211d7aa7e4c0102, 0x6b075c242dcc4708250800a1, 0xbf1f8b115a6b0ced8821c4f984ecab2150000e6, 0x9859fab59eeca8b9bf9f9e74cb41c9b9ba3d559e0161, 0x2f0ae5ee831b99127d0082, 0x3746bfec82536fed8dbd8b68c470f09fbc1600104, 0x3a5bb0024, 0xf1176cd6546c0f3b60c50ef4c084245f5d0e6d780314e1950db0fdc513768ffb3b6801c3, 0x59ca66fadb02cd1841419809ce08f49adb9a85d7cbfd0c4cefa6563da00145, 0x377a476bb8b6add15c7d2d60a00e1, 0x3e91de023f289389e8a6400e1, 0x2ae9ec15055b5127b18cbcb49fb60393336adaf4c3e94f7f863282b6c93d5693d00184, 0x9bccf0c83148e3fd1d451cc48d4f7773565913e213b81f80163, 0x1a12a0eecbcf2205ab2c2adab46af7e3115340102, 0x1129c5dd82183db2dd68cb293f4fc41420101, 0xa055bd6f31c0daf53c31177a39f800e1, 0xa2377288670f31b9e1af6c93c5677f87d3eac1537d4a221a90b2e795c806a1ada801c3, 0x2e898cbbdf31fa75b028fc52794af72e79d0404092c1a2b30938d00164, 0x5eef0df2aba16a7d6c17cf18a5e72866e460101, 0x17ae7f1d8c36b96c94d4936c50c2200e1, 0x536ab9e6af7ce4e04caaaa2b8d18c00e2, 0x2088946f42462ebabed6510c0810e00e1, 0x27e96851567ed3eeed72ed1e3fc4513593215a3aeb80161, 0x5736fb94dece22dce8f191a58e259ca807e8a5876c6d0bee8919f480163, 0x9d3ae533722bc45ead604c84be900e1, 0x3e214b80746ed90062, 0xcdc507bba3ac9b9f9d4ce6dabf5b80101, 0x55d18415332c6a54b458de65e0467e68fe10cbebcdb61d6c9abdecf590141, 0x2183d82c1cd18b09bdbd34dc3813ecb22d448f7f52f40102, 0x4844c957d08be403a816b0b28ef660f19e940be0d162a6e6d00124, 0x1a13b9a12dce9b36ef805e951202550be690121, 0x44b76e909420062, 0x621d31509e130b652d073e00a2, 0x435d8a2a37507e556821a338303bd50560121, 0x38e456ef9fb1f9ab8cffab186490895e2900121, 0xd83684d8e6e10061, 0xd110be5ca7fa167756f190ac372e6bad69b3137127c187298ea590d01e1, 0x1379e6d31dbdc9c260ef7eb15d8bf9415d0121, 0x2527502bdf0f26c0081, 0xe033468a6c3f2c41ea1000a1, 0x108bce72b0791f8c40dcc487c5a23f62f2cf39eaf993c7a893fa416f0090606a8da5d7e97011a801c2, 0x20cfc5ca25a917244a1fad0d489a6497e19100104, 0x48a0024, 0x14edacd034321c5610082, 0x1963a1a1725ae9ab6c425cf9f57584fc0102, 0x1103659e0a26e8352d46ab0fce0c546c983a1086d9249358f0600e1, 0x705df3c04310a6f0e283d6e06c3064fd4b5a95ba92c00124, 0xf29ac6d2081b22b74252984aa54204930b3134d534e5f97fcd91d74503039439845fdd8bb920c50360801a4, 0x133f2f2ba5f0f883810081, 0x1274e3af9f605159c2c2830dbc00c2, 0x1d40a5bf9f2219c9ac4e7689c22b8bbbd96d7d88e8dc8a48bf0d8f9c07e3b74c55679c04c57781a78ec550d96662af3d324590203, 0xc6073d531e79a050d53b23af0d553f13dae4830045462e6a53502c8dd58ba345a33a8ccde192903d8109698baebdc4424ff1bc359c00206, 0x479d20025, 0x36727b328c5cc41974de2ee580f0053c2a4fc1200104, 0x102653dda3da4f0063, 0x806c63129630ee501054e6c5b1cab640121, 0xb21900025, 0x2029aa051b2892c4a377406dc370f06900e3, 0x24351d6c3554cec996b53c044b96d190a927810100e7, 0x15740423833bd60062, 0x1344f0025, 0xeef5e171490a8d12b27d10288f2e4c0c77fcc1a49176810125]

theorem s14 (a c : ℕ) (h : exts Tb 14 L15 L14 c14 a c = true) : Rng (Done Tb 14 L15) L14 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c15 : List ℕ := [0x766bf63fed3250062, 0x64d34f3e0ffbb46780082, 0xba92b50c4e7d4120064, 0x684a63e4aa781c90062, 0x8489d448c84a0c20081, 0x3aa0851ec748bc5ec74098f09e2ccfb0ff2eca5242b7205bc4910a6ad810167, 0x224ab2b7fcb20bc15102583faf531ff49b21cd71c45eaad80ea2bcb1fb217c53cfe3c88d500ce1e2014c2c06824204868e07340402c2, 0x1b4c0d33d30eeaaf5cf218a671e0ac6ca9f7558bc3bdd05f55a1471d12d5718fb39001a3, 0x5a274f00b23a767edc350b2709203a0f72d87344f040a5f731e20506693991d01f27c8de645f0d0c77ed001e3, 0x20bd4d00279f9312882d8183612e09e57322bba6267d70f044e26dc348b545001c4, 0x7f31df543b2b9339f6a8af8982e3b34e592d1dc709acc8b3b872ceadbe3fe43cede5ce05b80223, 0xad7eaa49050a61e159979062f998991f2f3461f6508a3f5b196bb4dbcc7e7a70a84fdbda3f84f92a200205, 0x66769b4bd77e0935a49d4272bbe3048d12c39300c7b0241917f06f00144, 0x1b635587eaacf002c6e5ed24dc66d7939a28ba420d6228a27f774b1965077afdbebf96d7757813e78620a5d104a67b4d828fa000265, 0x501743d4d5f84bd4897969c044c1c09b76504f353aca3bd78592405d29d7b399911da001e4, 0x103baed159e04489562366d346b83b02b77850a166bc8fde8e80a79b2a0c9bdad2f39cd0ccc70f02154da4b6ccebc02e2, 0x2ed704b081deab1d44569ff991cde1ce867951f429600124, 0xadd4bebc511c40062, 0xfe97203df5f9d703c00082, 0x766e20f9f3bad602180083, 0x29a768dac3949c3020068, 0x25092956bed692812936810087, 0xda37bb930041, 0x1c5ed24d0041, 0x57e1f7803bf774c10065, 0x2779510e8a9e90062, 0x2775f175c810045, 0x15fd127d30041, 0xa8dffa6c3907c9d1da8b1fac307c18ab1b416822db34ee24de6ffcf0163, 0xb3f20022, 0xe2217ba50041, 0x9f3e940220044, 0x7900bb4a97757c47a0082, 0x5d73c6d50041, 0x41efde3ee7b61f38229153e43b503367e4df26c6d9809cfa8128ab65f1a40890185, 0x140d731fbc40526f900082, 0x578bbcc4f25702cee71861c38a00e1, 0x1c5b695c7174c5460082, 0x27a645436153c11e08dd0fd6f761203aef6160e0ca0101, 0x15076a04db53ed74d0d26e9e6b0987ff42297e44bce7e5cb5735dd0bc7bd19aec76305b0f83b44f60d101e4, 0x92d41634ab642678d9d555fce68941c443b98df81bc112853117c91f55d62f67459ab38982c9cd48c7d7f40c054f06d11a8b10204, 0x4471ce8e27599e12d21a00c1, 0xbcd592fd382cdae89dc0400c1, 0x11784dabbab625dc674208a00c1, 0x22e8ae3e09f5bf39ce9e00a1, 0xcdacbaf051b0912b8f7a06dc6325d3100121, 0x185781894284bd10062, 0x6660520d0041, 0xb41a48de8c9fe0062, 0x2523f2320041, 0x19455a37944d4f64a2a7294c480a00e1, 0x1ee08f829d53fb454c1ef2f53c4c63ebfa213b4061c4b32dc7a8a4096490181, 0x40c07f7cc541000435d838aeec596819becd68c9f669f690121, 0x3eaaccbd3ee543c63edfd61d80b191beec109a08c13f7900e1, 0x17b6fca4f80296767ef92c500a2, 0x4b67af3e560b67b709213c362d7703900e1, 0xeca5d571c8aca5a31a17c5a915ab304cc8cc36aae00101, 0x2ddf4fc878c11c143ac4527f47fb58562d852932fc5a763b611a359ea5343691646a4f44e1819ce8e9cd60de71f6e32e3bf61424f2bcea0b6070ad9396576ae457393b50af1f3f2f6c418b73d00a301ea01e4, 0x3cdd249fee94ea49657814cc40b21ded92a83c9af500124, 0x1a5b3b7ca98dfefa8225127aec00c1, 0xa11cc7175396c04572ca6e4224c0100a8, 0x5727dbd1e7bcf05961dad8685c3420e991e4ce151c4800144, 0x7baa2581753347dc9845bb1c4d022c8000e6, 0x19be2e8c1a289a2715fe9b55d7a0cb7c789e391787e826f780141, 0x306bc9330093ea486009896819581de22e00104, 0x5239a03f2b4c78dc0f220e53548040f8689bbee0121, 0x52ab74786ed09d1b7746d9200a2, 0x172123300e2579eb1d0082, 0xe0114bb1c47f6b56c0ba00a1, 0xe5ab0024, 0x3383b0024, 0x335682cf50239740081, 0xa1527e3832c040062, 0x68ebf0a8180d41cf571e28836f0f63f6a9d3b57b15898daac0162, 0x531a0e0aa1697e0af701138a46dbb248f0143c62e59dcdd46eb201975fee0161, 0x95887a1dcfc1ee38bb1608b98b9454341c46c000e6, 0x1979432bef1268bce1e8ed5320f7465bd9979e0f86aa7badd63540121, 0xa5b875491d0838f1b6b68ee8ebef6ee55a2e0392ecc7db575fa3d9707d840182, 0x1fd13897bbe94e31ee3f18de017ed71e71fc99cae7a7f1243207c61bb5396a1faf782a634f6c2001e5, 0x3f90e20260041, 0xb66453ee12cb155e9487f58df373e622ad9cb5cdf38e5defe654abd43a00184, 0x5e69f8a30c8b51824a680f3dbfdb775100c1, 0x7254033aae239474d5dcf3423c6cb98e6c409d16450e3d8f487db802b8685cdec8360181, 0x5288b6a8ad900fd9b28f9226ea775648e18b20121, 0x1102d6323aff0219714480c23925a369e56d405885bbbacc25609094b48001a4, 0x769f836bd9db0defe26f93ce94f4750d235c520c4e954bcf5c7d057d181b001a4, 0x444c4d62853de4c8cb8cc114e0f06c3933759d7e11d2ec2096c947b5acd4215538570897cc5fc26fa6fe11d7d5f0620b93e91c010262, 0xb24108a34dec40c431408f537773317083aa571ce2048060a0dbe970e7e2400e9d98c0e253146aec497a7373c2a7f7c32aa7215fb4631d8a14aff2c0eaed6417a3a0a5e7d4c1ac5ce215e7c3d5cac36c10325, 0x67b4b892db4d6fc31dfc57a18c1136474a0121, 0x736757abe6aa756f6866b7a00a1, 0x4cb5de32f20044, 0x439df7e86165dd538f0659df6177a000e1, 0x43696c6c2d50d3934f264000a1, 0x262b6f000f82ea18ac890f14cc1dadcf61351700122, 0x1cc7630b98371fdb265d7f22c5d50feaacf7ab5aae3d2fd19a2254313865f10144, 0x18a5ded22e874799ea32824870bd22e489c6fc444b9f5f545d258b35ab6c98c59347fba1148594658682ccab6d51d397dc9ba6ef9cd74f0177b62cd863604ccf583224f82002a5, 0x241fed1c95e4a537377e1beb3e5aca48ec64b3a5c976cb0bb5bd254c8d15801a3, 0x3c44d4d369d950062, 0x49e1897a76b97e927de61c1b4e8100a7, 0x39bdf334906bd03bde30aa9f8e7aad8fc441d8eda72c0142, 0xc738d4c771716a08c5d0ff4010088, 0xf8835d4142ce6693090082, 0x1b524b77e23ce932ea028f7db437598b80101, 0x13e1c161865685386e94683cee25893d67b00121, 0x178028d596762f907530334b298ee48e6f4a0121, 0x795f6b954ff55945bb983875e46f204f80d20f73311ac62248c4ddfad00121, 0x256fd2074825bf1e4589529143ac240091b56f28fde761c5ef8078665f1a5664c90141, 0x48dc18240dfa8f5425d85556a834340bd6320049d89e1efeecfb04bd0f597363a68ec96a80183, 0x2e7dcd2fe20a38c05ec4d48e31d8473545523df1ab3955d10121, 0x1babc3cde2242a4c183ee26af0e0f125fa4280122, 0x4774d2c7f3c2d77cfc650df18ce6dd598c29d0b64ca89cebc6a0161, 0x3ee0b3db0769cddc41224247499e40269f8148029600142, 0x9f46b7b6374d4bc8587abd68fdcfa00135d0121, 0xbb1b7e1b0f5b4839e7411fbe905636f328080101, 0x1595776c9934d04067bb1ccc90b7ea08b69274f691cf975474d7aa881eab00164, 0x3157c12861b9c40062, 0x1584f9410041, 0x15887a5892587290e00082, 0x3ce2cc34a08bfcf600a1, 0xfd1fb6da8554ada800a1, 0x87d40be2c8d0849b8400a1, 0x1642b05b7c2b9f7d899d33f79a00c1, 0x39251a363c4d821f68eb5d6a53a0561da80c52ffc435ccb4be25e0fac07381d980ad5e6155e3aed177495f97d18d2e4da58db39d2e272ff193de857b1ec590bd05e1ed740780361, 0x6b7b7c425281f1b1e1fad5ca00a1, 0x4abc20a913da4acbe15a3805882a4a400e1, 0xc1d70630a21ba6dd8b9b0cfbfbe992000c5, 0x2e0a42bc4919d3645d2e83d393720e60101, 0x2d7bd16974a81a6788993240e191c3f0992f20116bc4e6c32298f00124, 0x87ddbaa5d077d9cee85a12d14a0bf75e8305eebc41b40ded86a374d3a057b58a20fd0101a6, 0x81543ac3f725c34ce3ceab2499e63080ff0101, 0x5fb55e49da280061, 0x1e29219b3e38b37cfc16b5e5bac1a7d1efa8e1e74fe37213a70c63400ec981e4433faeda636806801e3, 0x16fe355c0271ac5c40fcad00a1, 0xfb5e72c9a572b7173418200cfb6f9ab5cc1ab07da19c50d705d00144, 0x1fe79781105cf8237ed41de5e2fc436c44e015c0ff00124, 0x173abcbc60513e127e46be768b477bca8afda44fb843840162, 0x80600507c0d2eafd5b878c0e6b10691dd385ed1843501650c37e3460141, 0x63406415e043cd1c30e22103c63734dc231e500124, 0x170e5888dba73f7f799c147b2e63305f2b7338000124, 0x648e1657716828dd35ef5bc830a0f36fa7c0101, 0x21bb97184522604443bb01d5ff08bb282a16255e8b3bd307c414b0648e3b317ac3a01e7b823240cf59248c892b9eb7a76539210284, 0x4578177ec83224c2ec21a2c9d970d143b8959f3ccf065cf0251f490003c2427b8c91b04c13b2006a99f4e9386a68fb75c6f87fb8efaae875775a339629000e10283, 0x19e8cc87af20dfc898f81a0cb2c7e7ae2071a964eea18207541a527b70374000186, 0x380673c171f115d28c1000a1, 0xbf20c3c0afd7b6c34a0b57d7e00c1, 0xf7f77c484f05efcefbc62a13509d524045b98eff7a00102, 0xe74e7ae6ce3def40082, 0x1ccb851d518b099f6e00a1, 0x4d31279fec4bbc1cf81c00c1, 0x26ce422ecfdb6db80082, 0x6e68cc9dfc497acd0ed99d32008afc92ab9cfee8f071ba4d8ffbe8440181, 0x31427b2a53e8d7466a5e7cd00c2, 0x1f1ba1ea5bb704cb1310f73ff95131688ffe940122, 0x11d1ae86a6fd968504aa15a8a559bfc2740101, 0x17b53f03ba13cb9c2f30e56a1d57b8f36e5a352cf1fcab8e4025ce490162, 0xc44dc7ec87164f57c453b9fa60dea1c6dc0c14e5a40c1105e3938523707a5d79cc3e77dcdde11f64b21904d5f5688712dd6edf528d2286e6a002e4, 0x29a34a5597ffdb07f0af038b5786400c2, 0x1c053e866a78f8acdf570cec00c1, 0x92fae8863afd3ccffed4b549ffea5e9d463d332551ca9fe484fb4d6a791e9aa37e4ca28a56ccdad2e80223, 0x5e2aecebeec546f9d567f93c852bf05280101, 0x2096ace95cf802e33440fad7aa40c3103e26231606028ae9a6b23227e27bf0c4a55f123901a3, 0x275aed422288d8e1cab5bf7c93a8375696d578c93f75f1b837a7ce13536576e5873a7670b188f0dd7a2e4ba4972c69e225856d72136dfe0b07a5676a51668fcfff2c5703ca1652e84e4e6b9419c46d717bce6e73700442, 0xa86dcd9a55d320d28d82f1c1976c1e11e7ecc4eb9dbd749b3da4a8ae4a9a508c48b7ecf5d4df1cfd9f39271c2eef83cbbbcb00283, 0x8a894ea3b5f91a12eaf86c1114909f053662450121, 0x9bfccd3eb820061, 0x62d3e6e0c060cc68ef2bdd47970d26d66526ada31c882ed1510350071bd85e00593e676e30addcc64c7f477870df4ecb012be25f6d1310284, 0x131ff4757efb02aa39fbf983b6725b7fb9de35b54449b3db6800127, 0xdbe0560c5b6455106744b35ac74108f10214f4440141, 0x5f414f0ce891a6d44dd7f259a9ef9d9ee1531e8ca0fe7aa3f8300164, 0x6f6ad2534566c47d5d0b02bcceab3e00e1, 0x1abd58461b18e8294ed7dd90c200e1, 0x2d4ab9ed6494823f6528793627f9b94ba55df25f987172e730dc6185fb2e4ebae5feb9bb3228d9328a1016ce49cd65199159b051afee1eae08570008d7191456d2c403a2, 0xca929e0bf19ced319329d3116a8dc00e1, 0x16ac738a7c195c8c4c19492ab1b147180101, 0x5832383d2b68623f6ed04efe52a7ca6ed870637200009611a0141, 0x2d79d1fcb5d725ffc2df42500a1, 0x8b47e2749d047b586d469f3ea2ee00e1, 0x7841a00e2a99272bd6c2a9d222b2e4702dc345ca4dba3c4a71666854e7f12f10dd3d161faacb4de8f25a22f8bd15d738089528786037e8187b872fc02b3fbab20f1f930955ffd9387bd4d8816a0ab4fb3603e1, 0x2c0a32101099e80a9070220a79a61e0a077e5c9ab934c5df6691f4f1aaf8b4569320b2ef9559c6f1c898905699dff5d60bc5d97592df60019e123a42c96ec02e1, 0x9c62b481e6de991177471e00c1, 0x1e1d780e9d6d97108971ac73776d172cfe7ec42b42347ec0142, 0xf8e5758fbfdef6771c192eb6800c1, 0x6f53c17e6f680fd9c40082, 0x8f06bb46b9182c680082, 0xbcefc9402ebd57e95aa92b63a00c1, 0x65d1c84e881325eed353e681ae7d83dcbeba4d8b7b6fe44e641180164, 0x58b59ce0ae911271a882ef3bdf72bd746e78bdaeffb4e66a46f58a10bc6b10183, 0x2a31be91a6ad193e6f4a875053a13452b4f85bf27ce4aab385271732f5523b82a5b127d319101c4, 0xa060fe9f930969afc4aa0c1447826ce3403ed21f6edc57200144, 0xdeb0d167f0a9f2cf4a1d59cacd39c00e1, 0x19d4455839f1280062, 0x17f6e6db698e41dedc1fe3c4800c1, 0xd25dc21469f368effb21b31a1c00e1, 0x41ce2947c6ae4a73e39ca14e611a2005c98d057438f80121, 0xb7d97f1c2d38bfe19c400a1, 0x30492ee013dc60081, 0xe5fd9b1563c3e131c8892505ae4e1d7e1660121, 0x19edb5c27808b2f6889006b00599c152000c5, 0x1307058840c8c1fdb8606773507fc740e1bb80123, 0x975c53283e986e12d37aa02ee4ac00e1, 0x4aabf1918559540062, 0x5a931bf4129109f2b2c0e0090964fc9ae73e6e3e3d9f8e1ce31f6f4f21580183, 0x83e5f1997e614351eb347b6fa58544b19c941d200e1, 0xfedc2a3eb6a7618554dd1aeb3d8968dc5c5346000102, 0x89b8b97d58bbebd206ca76b3538566f5cce52f673bdad2e8ba5159c424981a05a78966101a5, 0x2ed86d5b007cf82bfa8f2451f1f665b5f42298994e8a351638b5f076b0e3fdc2fa0ed58e19d78aaa9b3862dda93b80c9c93c2f8306f78879350bfc753f784ecaf9702614538d6448c2346fb8cd10aad4408003a4, 0x1723e265fa34c39d4b9296c37bfae95ef00890d6ca0141, 0x622a82beb6abbd3f3b7ec19a50c16927cc66400c1, 0x225fdd9ab882a8181b03dc954e2aae0101, 0x3daea652d7a402b65fae22b6c7933050fd2101f800104, 0x25ffe98371396a713768f249f32ece715119d45c00106, 0x22e6e85755f6a5b1bc9bbba4803cf7c47f73a2fbfb0e01c91f507976e9fc91e86cb1cb042ad661f24c7f12d40001a3, 0x1015960465ffae224adac28435a52254f213e434a58d5d207a635c700161, 0x1140d98f20e336bd1c0ae687a50fff05c59e3f048a69c78e1f37e06000dfb4c65c5b4e3f9801a3, 0x16714b1f94afb1af8421cc259ce4d116ee8ae17680122, 0x31864bc323906f247a8ad4705697f7c91d2b1039c80351fd5518dcd65464ce3bb986ece615d92801e2, 0x1a113be39209fc150ed6413c3f0c6f46684aabe68df17c46556e77dc40b422408d8c0393ea42c4b9a93c38a30ad34b6cfc02a8f2f321b002a2, 0x4c37785ab43f495008654d48ea7a1ada280385d753ce9f25dfa08cb3ba8a847d5706c6486be3fb8001c4, 0x51d4b7165a53780082f35500119dd18f113652a7921258e51d00104, 0x1967b0c2062443c323c42143606d9729711c8997eaf840142, 0x328f658a15f75d193e00a1, 0x8a4c19dcea360e5dde3124e853400e1, 0x228b30b2b46ce1edfa79ae00a1, 0x404ea8ac2eb83145fa00a1, 0x1b3f9a220e307d67f97bea60c913e99fe4ba5778cd38b0e495286c77988c316418c61d5fbcd345cb7e75ef296c5a84b581b6bc49e78dfbdc2eb4a725102a4, 0x83fcc773c4946dbc5934b8d2badc4d31a0e32f96ef3cc8c10303600164, 0xa60b1a1516d74ae0b67f3b6acc2000e1, 0x932c782e715c2107e2ebb63bed47a32da48e8369717a0161, 0x10efe41c3035d6b4bb116b03336b6ad8740101, 0x4518baf8d634570976cde6cb94f668d68a2aeda8fff313eb7bfe797248620a000186, 0x1a0a0abe787e4eaa2b13f59abfbdcfc2ccf5090c00e2, 0x299a4a5c58739c29ef304e7581fd10594c9e85df190bfd7273774763b769046034c643c9c5ec131c890e5e7940360d5b9618fd9be20cb902c3, 0x1b7713da4d10fe75f5b22c5438000c1, 0x2678baf612b3c0a23edae2c753d073000e1, 0x56490de02641679463417be53fb8da5e849be01e217ef367d63cea4d5376206f5ad6a3f9957131d3064e1b21801e3, 0x665305f17900610efcedaef4c8c7c365361b4a791be033c553100124, 0x589be1f25a47f72857ed1d33995a8c3f56f94e000c5, 0x82e9821d3dfc2d406200686361343dce19e29ed67600125, 0x5c1eaf8febd2f00e7fa3d9996ecf550633ef2037d806ee0fd1c58ff7b409e001a5, 0x7b313e2a7ef37e67df38bc00c1, 0x109ed644039c8c9a3aca9d1ad8240800e1, 0x113a28e621e78c28ef7bbed7ff77c92800e1, 0xc06f5224c1a80084bef016a1029e4482334d21378b3068b51bdba1b5fae9e360d087ed3601a739142d2a57a99ace85b54b9456489f5242c1a002a5, 0xb7625850cbe969544055ce4030e6b463d620f3b51e0d863efb00164]

theorem s15 (a c : ℕ) (h : exts Tb 15 L16 L15 c15 a c = true) : Rng (Done Tb 15 L16) L15 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c16 : List ℕ := [0x2d2547af853b5510062, 0x31262a560eb43c23f92db13338058b470000c6, 0x13c650e88fee4e85b003a6312d923691f671412ce86d5d72a0dfe65f70ec71e920d76a7eadad3a5f714ea3f05c58c3d5f5ae1e68263a84ebd44377d3e0ff03e1, 0xb67c8d6efa43da71664f648d252e4be5bf742d8288d1387e54ef5c300164, 0xc78a34002c5b0ef349468ee57717d889a4f8a0d643f70eec1594e8f54b2f85f54e593e815a089d88c002a1, 0x2d66f5c8a9f1b40c53d456220c8ed87edbc308d967f27d85be733aa99b5847e5726c70cc6da632e0a08d3ac6c8002a2, 0x16f81770f6e558f67dd022a040a451a256f9e163945f572d2f95b9240c210f961a73a49144572a8124df62985774bec8180283, 0x1df293015494004eb5e743a76f17ad4bb0a75b3ef880fe66128b865057325fdc397ccc07b4fbbe39187810242, 0xaa36dfec8c2acdf2c997821cc0f643071e2389a3d543854de9f9c172e4289f2f33e47c87e73d3aecd101bedce8c1db99c311e5daf31101e4, 0x96f6d3c22fd387b8146e50dafdd4d678503db40121, 0xd3533b1e99d5d5f2756583ef0d0ea13162aa95ce714d43e2a893467ef0caa7383494b1101c4, 0x7ee6b6b57d453463b490c1f9a19d7fc3725b27bf8ca3c0141, 0x2d623244237ec07f0125c1df39e925a2fb6c9b7c66e3afae8bd8ca718fdd773bc0bfc773eddc84398a0f4800263, 0x2511aa2f2f995539cdb0c4c3124467cb0c7f118d385a53d0d18e6a913412cbc1ac3388856b9e2260ca96bd2e2843774dff730e30b125402e2, 0x1ccb9a0fb38cd8fe07f0239c417b7494b4e56c7bb908aa623b91601cc309333f3040bfa0a725c21afb1410224, 0x1493591a8643f1b7684b04ce9448419f3ab99b4f7ebd5778554be59d52c6cde11641631ae625b4ab56b59da1b582d10363c983d1de0d8802a2, 0x4debf54713af675f00e3a6536d190ad400144535973036f6c81db544af716200b1ab61e789462d149b4cf5bc0180263, 0xdac56363ebfc2718e7de3edb32221a154c7caaaad285457648a2cff53e2f711d1ae230a12117c6678ea42933310a0c8f4eca967b880402e2, 0x36ad743f0c1093c06c0b797501c74b23645aa522afc6bdb95efd266e9b737d161e25e1db3ec198625a499606e0a634bc0f7b8593c5185c1fd9549ba400322, 0x59dfd2abd1ff3a33a06df528f6662d6d4a9003652e9c10052d32323fcd78855c354e1e280201, 0x65f203d54e75a1657cec869fa6a947604b37d8c01c8952371027a08be4e657a25d7d36dfe4001e3, 0xa8090588eb145a0ab686f3eec5984c35c4f15728d11a6941e748a815647104e7cf14cd340e6146ee1cce675400262, 0x91c90727a1674180ac6477f630f8703eaeae035adae8dc0013ddf85c971f5710bae39e459001e4, 0x61f8ce26891b1c214de9fa996a7ffbf558aeac934cfc728f1a249e9128a97e1d09586578dd50d4c1b011ba445c6519c97b7383ffa13400302, 0xf47d6a2244f27aa884e5df9d712ff4cd03b1743a5bee07b6ddff92ff2fd10231ac69c025cfaaaa71b28aefe42cd93ed4d8f0002c4, 0x3d7dbd23503710aaacb52809bddad46c091d9b88fc308c80e47cd51fce316ad12717cbd9a00e75ca15255b99200264, 0x2b57da6364f84855cf1e6e7691f85a475b4cba69f81402f390b1dc87ef331894f675d9c12460e10918672f0947e5fa06d5eb77214402e2, 0xf692f5d89a0019f902f32a2f1c94402b7d664a9bd2f8a904c946ecc6637d70b298038a850c3ecca2d3aab16d2d623d8002a2, 0x3bd3fd710177356f260914f3afdfa50a68accdfec42fbf4a95dc6c1725f0a27f82dba001dae61035cde288604300244, 0x1026634ea5be97f449633313bd0c228b08ca821e5ee3da14867482ff517890531f306974120528e26330f3ecda026e91d01180283, 0x447278242a8ccdf3be58e9c84c6c0905148a910c66afbe9868cfa99e23e29c1ada6b042ba3302152dc1b34120bc04501eff5e98802c3, 0xddc0de88deaa2b3ab915ee3519930f19f362740ecd3bcef37a3cbfd447d937d0f796da4e3c8fece4884ddfc34695f49bc867ad8802c2, 0x5e7804f64afe61535c0986c7076ce0d35bb34d5e55a16354100caa893676cb320b42ff5b555b8c681bbb3981031e2180283, 0x4714304bc929eac07b1b62a22aae97991320339914095439ca027d33c1e15c85d10878c9a30282650df4943ea07eff3d3e6c6800285]

theorem s16 (a c : ℕ) (h : exts Tb 16 L17 L16 c16 a c = true) : Rng (Done Tb 16 L17) L16 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def c17 : List ℕ := [0x10cf925bc802496efe794343ef1f47098d76b211d527ef7aea3d9e5eaa98c26f0ca62682121d1734ea5e309508986a0d9201b2d11e7df0982c3e952eeaa9f0db02e024f7d08da1e03a1]

theorem s17 (a c : ℕ) (h : exts Tb 17 L18 L17 c17 a c = true) : Rng (Done Tb 17 L18) L17 a (a + c) := exts_done h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def g15 : List ℕ := [0x3d9cf6b401c8a44d08d53f6fde9de7be2abe48b032562b074334c63508a2045c30163, 0x5b63285a61454562ea244a0c1215dce65fe540fb81310681e02565e83305499c0d11ae67ab31470660301c6, 0xe7f8a147e92e2a5a857a50a1304e92e857da95cd2d1179f0141, 0x9b0d498346358f376f1b03fce7cf7e16efc5f8061bc0ac69110f4c40145, 0x19c38ece05fde1d52e7d3abbecb86cce4a97b66e4cd8f109351ad4990c5012173e03e832b2fde9c9362f018d8b47acac07c4ca061439a3d851d31c7e751daeab2b9c421f9b175c5f732bbe43df2ac3c10f89965214712c52fb88a12f4ba70862666d82aafce2911d7cda941178d3e3c87bb5a1818d24042ea8801d4b79423cf7a1b909a403a4, 0x14f7fec02424fe167e7735a77a1af615117ecd819dc7eef555b19c19d9c3e3fcc7a15a3478337d9d6488c9c2a8a4a2ec15e214bb48dc9b53fd77fba602cb40af164a4a755860923f9813dd64ef850ab02b767d38aaaac81eed13e4ef27ffdfc5fba6cb333ef53247ff722c9a4da3ddf2087f0e5198414caffeb3460ab79c4b0ff2e3f5ab4ff9d12f0dfef83a6a94824173a3c9374657232cec28d7b7bca6af77ec630563, 0x53a32698c676c75a9428cd70c7231aba1f57106abfad21d80cd2a77e3ba350c3e35bdf4dab060e1d6b142f4806bcaf2644103e9a0d644d1679b6ff4101bedf84abaadad4fd65b0ea77750e2bf0cfac6b1b4f3394a42997d088a2df117d5b07bc584378da91430f333b3672890dc42277509568c25c55b92e13b03648a0a02d14edb6314910b778fe6fcfff44a08172597d58c954b692eb984bc4eeab1df56c6bc889a4b673ef108e2324b6340349a5f37456ce9d0d3e5c7702d69ee527cbcbec006f976198d7f0b39e30a02, 0x5e786e748c94edc8d1f0e460f86b7f881289bc14eb905379b30b107d35ca857b205eb338924c321bf539b003c47c269744ba70fe75b95f664c5cee898d24865137fe66726f0f7f2bedf40d7b905a4a2a28c7bcc30fc9991fbcbd7403960551b8cc2bed90618bc27237a0fd2f83173260d651a822cdc78ba3f7a69bd5fe1ffa13b615a9bd2501401a2faf17c4f4b5bb0723, 0x1d164d6257b09f4f4b085e0e83609841a0b6e163eda9f36d997ed309d89322903c479404030686ec73c8539085a3aeec61ee76d76007b15b665aa077b4d7a3a940638a084bbfb4185e0684ebeaa1a09f47ed82dd6ac3db50c4b57d2baecc32304c2, 0x37feed0c988255626f21cd81c2e449a68a1a167a98c7dc2c0142ead773cb2d1ab06dfc40213e4b4e43a875a3fa810dc3a1ad357916a5d8c021446fffe3281c49dd74837f35cdcd9676a9cef152af3ad3660e5df7dbe30de63f552ff26745a22b559af45094fea5d9468f71c7f9974e19aefcd4665d4ddfb83daede4720858bcdd04d357870d1c7eb689301f5fddf5ba060f6cc86aea18f7597627dabee22abf518387b03ec3efccce1e2b8bc63245408288fe059047907bfb94b2c96fd5a822610752207a3904e2370b2af8fb484dbddd1786a3bde2a1ec61fb90a628e38f81e562b40eee9f0841c36b6465e1ed30ae2, 0x1f62f5e862b59ce625abd31312cc033bdf2373379bb22409c3c63692648aca85d01872b4af6aae53e230d229228fcdda5681e529f8f6d30a27c12b96784b7da44192b8ea7ccb14754e90005ecd24493eaec57be7c45e5ccf6187304a3, 0x2bf0d6191a9f658856de690fdd69e658b11dbb0fcfb0868767a2020407dc29e30232f0bc8c8c8f18a70b072865dde9fc89c7bddc4159122e0b57ae8faaf71bef8eeb425d8004fca3923303c3, 0x1be3d75facfffc5f5a3adfc763e763d86ca4dda6c072b17c19cb8053effcc9b8e7b3f1d04ae586b808637832e4ecb8ab63b430263, 0xdd25472457ca6a268a44c6abb9109b9b9a87142e12e080ec332afed21b6cfe6e337cfa5c028c388467ec13f2b9549debc81b3da43e52ca09343d57bed92466721fb0d0019d2b9d92b57ba16b51bf8b851052481a712d8101653410ef8ffea60196d460c77aa5bde2fd58263aacc06f420b9a9093c93e365c9fbaf9ff4eaa5e76548285da2bc3e043abb7c468adb552dfcba0d129d2a873018a2c5aeb33966b0663, 0xbd4428d566300259ab157d55601bfbe0dd59881c908afcaac3d612a898a27939e893363bc07de73ef9704bf4cd23fd6119f3ec4b7b7d97d16bdf23f0a36a84503dadd92b1df98360c0acf947b16a2862e5620b49170171f303e4, 0xe199020da70adacc39e0516a947e309105ff2f4f803d76f0e2b3113dabf0898eca0a83866440de00a1296d28f3c4bb423961d1cb9071ed19cbc306748272253a27a944f4982abd4762c394759bc26445a39299b5cb538308cf13636732f30be9916da1c4c769b816aa5b17eff9352c87f0ca4b46b245130564, 0xed2b7149313eac38d7cb65fc62240ea8e0370c95ac9ab48f71eee5ab62803f7beb656b5f7e8f5d4329e67aa9d0be92e122d326c7f773c53cb31f0f01997f3edafdd94eb8e17e786f9d2d1611b3a7877d61685ce8d55390866fa5ed96e0a72dbc1503e4, 0x30a2b71d03765030a41ee0a6448c9a90c1e55c9af5f776deeb50124, 0x43d5d028de9de4083e2eac10412d13fd38bbbdaee8f95bd31f604c85a230145, 0x775feb880f879613511e79e26ec7ca477f9821221032e8f74e567b609862a304b38d8f9c351a8baea4fab3f766e8a300a23aab860830e271baa9a1013b6c66f06c71fac5820643528c1c55f473aafe29e9e0b3925fc5f31c62dfdcc1851530e958bdb33567d9bd226eb302c4, 0xb4d18eabafbeb04d8445ca794f90c146b4e6e99c33810317b2eb0143, 0x146df5a558d8bed9c246440c9c8bcad8e09f68cb15fba3b2bb60445d900262f4abf9d25b9cb11a113ccfa91bcd045b42922c29f0bdcb49fc4e61c56aaa54085a19a6db42ccd69f36f9959dcec836d4fb4bcc9846b323fe50e7c948bbe0bfff25be852d11650324, 0xdc564394443634d4e13601bb9f600ccd1b2cf7f2a7f237f41e5bad0132730144, 0x66db9f728849512d08fa6db218a662cc5b99aa7206ac755e3e40f21b03c050147, 0x2451f0fd256afd1f9616d4e19d753d36c7b77aa5a37be0c255aa308e53d49bb1da1746631a5e48be31c4c6f9a9eb36a5a1874700157f7d41e1c284ba86e5c30284, 0x13c9a037400d15b10716b7b698b520e4283b73907504454f392f40d3878e0a03ec402301a4, 0x10d0e11ce95f03c1e285dad61778ea48428612e338691e5291a2d9a867c0633a650165, 0x3b15f3cffc9b909770c7148bab4b3910dd1c43d5266bf7746037db0ee361a702221d08e2cf53829f390c9846ca633cf1fd63bc5a680bf0953b841f2cea73cd28e040253f93bdcf5a93357646ce5aecdcc118827ebee642dba9ded42cba785474ab8f86e47ff734f5f4173b4db3653fa06e98d6c9dc4727a67f13e6a9f9742ea9b16435e3ba6b9daced3da030b37f7eb59462822202c051e71ac9b6f0cdf433796fbad027ffdbcbda17c706065289d0b73d4c888fbde100399e564aad5f192b46d6390818f5b344dcc28e20d67feccd881814ba4cadd7c7ee416a8ab8c514677db10b6a83d7919bcbf86dd19e5864e622e73d582bdcad121c935a61308a3, 0x118fa77089c4766f1413c0fa615931e8ecf39a0f814325e9d3b6fc5b8a6ef3875461137f09e5af086ef43714298e0780066a300cbaa8302e6168896386e1818d45031aa460b1bc1d0615e8e3e498aca3ae33715dcfd6d85b71513cab297826b13da3717e59be730e239578289d04e9161ccf74187e39304755d4924e54beaae149198655a49b61fcb3cf53c73627f5f714abe173d51d1d5f07a31a7a3aeff6adad5bc9c2fdf37b6112b7220fe2e47bdea0d3bf1cdb3a24e5feb87a90dc2036efd90b6eb0afe2315eefdc7a4317a5a4e6d6decb0fc0708d7b316f29c06e8324d30763, 0x140fd11878ef01042968acf0971bca4a2761f23c746a8ff45cc8f169178731f69c366a4fd482a5ab71c83bf19695e5db02c2da7b5997db1e6c103f37273169b785ec746861122d12063a0f338d2400141c63571967752bbb16e0e0d433b6473cedde588ce6ad42ac6ba7300fec823e687443de50ed67015b7d2050c61c607cc11027c90ce4d2669f4b0e692b9d4ccb9d0d6dedf7eb68b1ec787b0583, 0x31216aedb3c282b5cde20122fa008b801fa04f1a1a55ea2f2e5cdc0a00f9a6e3b292fb4d6c237d53b09abfdfe568d99ececb5871f73d16a62071c53c95fcdb0000d06e356011f8fc80f95a4ed190f66b056597749ec05e36b151c4e39f4f3c0c819effdd37bb7d77b0e1548ef0762ff1431d38ac2d1cbe32dd3a5a68000a0287dd22980433686f28b3e0677caa6d1b4013343943e32848047c6da0cc83c771ddeba8cd6f7fb6c80c7606cdc37207522808de65ee96505011bf6b87b0763, 0x344e4d981aeab03901b16bfbb7af6fb218cd5bef4c06d975b3f2727fa710d63ba538df7bd4074fa5ea5417f2db47c4e00461e63605e5e534b5d23ba883c4916e6a7a312b05a10ea7c3bf0fc4bec6a1c08e99330364, 0x5c0b0a7052afaac978a731b678da7e1fb8e67b428f2701a0e8abf352326843ea3b14c417a2185697ac4afe1888c32949d21054d9ac8fb270b2ffc1dd32d2b115f6ec590153f504590ee98c94a843a98d8f3ea49da600cbd502f975d324f12c7b0b8c59b0c5e1289bae6c5bf97f2e8f753479365a918f878711e3b548cee4638a0097831af72a31cca93305589cd213f2b060c4ce8d292e4a22f3d41228889f888a84d684dfbd76050eeca9a3db41cda034f0607f09fa0d65cfacafb5fe91cca0046a790137144bb36145d378c4b76995d455e8e4a68b2d6c2fcfe128b8db23e2294c0a50a40e53998545b7d66670b3de4bb8ee7f7d85ea59cdee12d2688cd22cf85af1484724a7bdea52f7b55a66431c32d2d45c2268b36bf528ee86a7259f3a61c1fadab25005f80225887e3a9dc35b65694fa496f0b63894a2b09e3, 0xec44f764f5c55a962e7a13f918aaed6286c3e594e104757026510b376b5a1db1dd65cb2e320e994d7eff20b4f8577a503d7f3d7a66ec99430265, 0x2b3b6a05d041b0db44ba5340472804a470bae238f019dc1c932560b3b9782f445c290d10d84f16446e6786506509e1609dd9b334aac95e2b297fa476ebd145aa8ea9b84922d668f0071f31129c21838eb544be5d2620f9562e28865e42e0b4aa5a1caa2358014b3b6f121e5fa25e27a29b7ad9f72a7c6df876d4b2ff0db90c16e40198d8fc5a3aa4b49e020a9db201a91adedd220efcb28ab7c84c8b25ed7ec9db563285db3999f89892ed417bf8d8150524, 0x171e6139544ce15380e22af0746f63a3df5c207187018a830106, 0x7be643e1844ff53d354a9c92d4417d97e938ac5904ceb1fcabbd1e62ebf53dec056da3e2ed9e3a05b7175ab030206, 0x4ae7e3aafd73fb6492d711f5ac5be9eaab35fae68a0dbbf18e1a9fc51a7630125, 0x2155d0bc19f1dc585207070ac5180f593b631e4c5fa4d5c54d537aa616843634596a572925d3a5a92220d0622944bb4f72d21a3ae300b5038a419459210e6d0cd827d16c6376a96afbcaede71b6d480044d2e9452d60c0d153224629a4de0fccad448665eae173f83a50077a7a793ff50fd0738f69477ef446d08c8bd50b4e9fbc6e5f94a092f7c049126283573d8ef031dbc1e0766791ba2b4d9905ea568ca27da7ae9fea8b4f6ef51ab710fb4df6b10d5dcbf95f5479e1a02e7af42f47b144990a1730524, 0x1a6fe175d1b68e9e12e159869598973780ff5de8073228f91665434990c330f905acb3cbcd72b5f176acf7b426b333ea3e7761c723f98a6cbccb43b11b9209183aa8dd60db218f267c707054e07f0a63c915ab439342bb0f3f56ced462d6b84dd7236fdf9c8b619e526e38635e9fd96ab25bfeb5ab1530537709c9a84790946f343d8330fe31a6c698b0873888a77ec435e68adc3dd37af0eb8810ed89db419ad37d90de2e22b8c846978a41e26508a3f20fd995e3477550b18af6f633e790e7a26d053707cc2e224ca0666b709ccdd1fd8b15a6d3110494068d3931460c70b0dd2921c4a4b90c565ec169536d76e5f99c77e55c3513a077d017844270fa65ed191eb5dbd6d072eea8eb95601fbf5c0a00f4a83b1b5bdfff2b6bfa4d2ba1f000f239626caca381b155376c01c16d961b430a63, 0xe589f51ff56c934681b14e1997c8c61a4cde966b65b18e8da1cc709e07e0331dba8eb2942821ae81b837a382ac5b4745a82cb595adafe7cf703ed0077856cef53cdf2775c4c8032c68491434afb009ed9f4f42ee3061ed95b04391bf0e4549d263af6c49545f4a72414b4ec84d0be7e629b6af8b1aec371ec4e52449a95ab3bca094aa9bdd08c6b284597ba24d29569f7eb916c7ca86763c6d90d679436390e795f9e09525799734ac1754627dc7ce68dc6c7610fd6bdf7d09b36d7152dcd6f698714957fba75b5f63bb0b96e634936b318ac2740e183698f6eaf6eaa793a70ccb3d5376f5234fa9b48330c6171bb0384e4e26a4c6d035a812cd59da0faf77d56fc201a70f59af2bb0b360a86bb50ee8d676a03c214f1011bca4bc4962ee600797bddf10ad2d2a943c77d2a60076732b45d19c1e013700fb8c7c499097ce21501988ba65894a49be6dbcfeec5502cc64417badc089ec9f46439c5f3a01fc05b6b5c6d7c006e15e186d1bf33d1a29af27c4a5e4d2f5b83aec57ed8a669ad3eb702c258f85fa4cb18c7f8611049ce80049180624f202154729c8b1cd1ba7f6e4d8b332a379f2e81933ab7a9a1d23015b772db651b0fd981974e498a24122d17386017dfea7873446b1bf6eef2708122c303c36b60160fc0070ea1b4af7a2f4d5e2e94beddfda4ebcb77a626632db6e9baa9ff1145bc6e4f34962baee5eb62372b8a94f4b70b69683d54b217ec39b5d8e614c7afd3495ce2e3eb9eb66af3f95146ebbcc5619649362042eede1bfeba1967b0d856e4bb5247bf8a078a27ce825a6593031c661a406891f96002c9f818ec95ba6c44e1deb99a9383eac4b7b0dfa9e426760cd4e506b70a9dc94e0e1bd3e3c6325d39979cdf62be49192602941dc7082da3020b4268d7dcb1ba09eebf42d1811d16f25441d7aca286762d741571440deb9de16f3fb280f449fcdbd3782e42451d5a29620a7c8acb715597ccabe30e8a3313cc050b0f7bc66fedf0ec3e9f55801ed790b206da2aa3bec4585fd078b9d0c089f538dfa98420717e1, 0x17364925e209398f8c90f2596296bea7fb6f75c8724a1cf67ddf474850126, 0x26b89d362d6f4787494d15d318487696ce9383fcf7dc99b69bf99a8f731226a83b7486a4401a5, 0x64eab4143d9fcdeef51ba3fef3619a600043c83f6e8483ea27153bf03d78bb035830186, 0xb1bc192ee472b9743b2ea2a334e333c66b39213c4c285a1084bb50144, 0x2f395f2971b7f5342d664266e682d2faa1a8feecb1255c9b1e5f2926d504d3dc7037b94df767d3a301c3, 0xf7cd16a68f29a56df740a14cac89c6518a73c2915868ff92845cd7ef49751de44cdea4f6cd110944e587202d39b6fb2a590a50a4d190e3d4ef505b806785f130c23e1c933333f33be15a427f232e9d1f41ae4ce6a3e8d3ac8323b2baefcc8ba478de97864b407afa11dd14a3d743792bd993df0738c5e7b7b344c8811091bfdb61fb2aabc9e268f9a02fad0fa0a99b86874f43254f1be31c18166a6061c64ee003c266304e4, 0x2ab62d62a888ff75bcfab2498e4f87ab715048a14096fc03d27012ed5e9dc6421978181597426562d55beba629e80afcfd64acb0e17676ea430286, 0x140eb3b4df09ac5aafd58e1671fa96d843ebd7c5071525d936f2fa930f1db16b23a2d81bd05e734f0be89ebebfdfb291ff4fe3df14858c26f4bccc79114d5d3e9eb3044311d180d04dd7e706628b2191b2a50382daadcb02a7576ef67704ffddfec447dcbbb1f9bf955e6455a0f42b48085784a4b63edffcc3eda2fd98dc18dac03cff78e62b35d34f0a7fe30d5ab8a2407c290d8cf760bdd2d3a7169a2592f751c6a503fd604a4391095a8d236fdc137ff6ebedb9a8d730603, 0x5d0f429ba880281fdb2dc0bc61ca3decf25ec41bcb4b3e4ee319a7261437d6b5a30165, 0x501994df56d3ba04d2b6136700f85034aeb95d41302438cd41bb1a642f268609ebaac8fbb52ece056f83f1001017c8db7af5aac8e87f16df7342f26a493f74f0d22a715dd11208b3f3b6984ea1066a6c07aa7dd645cadb2c0b31ddb665d301c634f08f35a2088552b594cb1309bb2d842fea4796f145d1f1a2f638500074a46780a82f4e8ef904fd388128b9f710b724f61f910b54122f90b345738e1f8051fd2a11d5b3c602cdbad3d30564, 0x63048eafe72ee908e722ae717242e4e1b8421e08607ce9e842528d0b72ba0678fd91b969d7dd604228a2fc31cab7b88d29c1b8d588c965d1c8104f822e69fc6df1c63da8559bafbf3eae762969cd93c0c524504f13710b612a670e1679c9af604625e094b28fb7e4f0df20c80897c3a1289e5d8208d42592dbcaf62682a10da6341222cbee1613dfc22bd0e052a1e259bcd82b08a9262464d39e871ceea9040aefe1e5aebea1899661cc2424bea4b465f37227bd4e2045d6e363cbb444ba6303ad82863998292440df04500ba3e2e9329832fb840b4f36647f3d7477f6291faab31612dce1c813a861dd771b03d26b55a33e030b255cb063996bb0bf7d90b543a6c6e0859b087a96baa4826550dd00fe06d0ac6fe96b9721695cf40865390c5c96b1401e4f287dd26afa86f1fb1b9135c2b26035ff5cc1ba85eafd5d563e6049fda06fe3b4fb0babd77b272cd365d7572a631cf49d5361c2493b58eb66c57714eab007d787eb6e4800888f3e4913365d29aff7add7715d106089dd9b05b2ef0b8e02b60bb7cb36e8c2ee62a3d59b709308597cd35095c43f551103f9420402ea18c294cb563a42160f7730ce2, 0x13cb5f287a279cf04a6969c9d878df0816a0d725aa13ce8a8d1102cdcd2621483797f4fec8a6d4c4bebe1eef05efc25029af7ffe8960ed7dd86fea7a9ec145f03f68de6048046626a718d959146fdc10b7e4e6477b3c070bd89f38323f1bb26fa3566b37705ed5f09a562f90a79772cee427c9ed1c9cde5bd2ea319827b6c5d259fbdc2385521887a3b65f33404def5f6536c452cc25111b48de365d0673d1230b15223048cee41f82d0859049f6649185f79b1bdbfb78253afecd4534ae440a38ce3a2bfcd16385519c1c0313b3241eb7360803134a5d0358281505c6277ff7ca24975219508eb242b0843, 0x1e67d540e3db9acbdbe4d9433901a07868cf3a864a05834a37a77004ba9f412e6857a4ed46d5cfa064f36efd532c8693ddb7dc776ef4669f0b90a8b8726cd850925b908c55a1a4ac641f932a5e305c0b2129186f97fc68530122b1ff292d1db244350ce666bc32809e2b0717dd585ab2c3d24b300a1484845573f9bb923ebebaa7ebd1f0010a7d36592c2879352d57e35c378f24428d3c263d88e65dae6a239b771df64e8c7e787ea012066762801a7c0f528102055fbb4369c5c0af7ed2099cf5f11f82555e0fa00cfc101bfdc3da7f4f86282a1e24c1dddc9d5f53701ad9947ad919fe9f6847dbf1ed5c1a077c4bef4636253cbeb99420445f441621e09f8b08c3, 0x472f1b4acb3b03daa632fb7a1984e067def021c77660a409f9bda7c8d685f2ef8f810f9ea9e6cdbec43889ac0ba6e5ea0e1a1f874508caed11eaede432517c696fa8b9ed8fd980a91c665128b091e27e64d336d7d2ea808ca1139bd41c62a5891212c28ad29876a27c4f750ee6c43e665a9b9817fccee85a73722d3e5a0270fd20383143bdb801a5c5cb6fa27d55de20452aa8d61bf197050d3c520d4c39e7c9723b36283870b591a306c3, 0x1ed200d7c4d1b52f87750fa21bff7e6171128eca57e6da9c139bda62ba04e6d5f52e0a15b8b62b19d3b85050affabea008afa96f648fabed7ff2f164b49ae4b0e30304, 0x51a6c921245393a10a83d08f64730e07fd949e89e5758adbe6484ed6875226f098775a58928211082bd66a81665467ec744c91f8b3ec3add46af47a87d9d07742d0b49ebdccf63dfb95dc321970175fc4405b7b55bc28eb3700661a6de90dd582212ec1699cc17f3ac30543, 0x16a360b5bc13a2e0c498a35a1d579181b68608f7c4935cc78eb00a15cc8268fde263290573baf76f1d6ef8fa5e987a467131639e4e34d4a408cc2a13df9f700fa3992b7d9d506624eb1c9fad18c8f537804cd69b284a5a4a8215c65c8808683f5d71154d464ee06e33221a41d2042a4b3abbd61c48d56bf4681f0204ace290d78251d64b3db533840b4ba570ed83ed6cf849396d7dec4af752b51585f6f36f6f208ab69f83f89946b2348c1be446d19d411ced02973cf5ac85da7b472875ece72f0075b18badba8acd077f97d9e739d42c4fb2e4429964f32df7e71baa8339475b576d191a9e88f38657bbbf73303e1af7d2debf89061099beabed3c74fb9524600d3366809acb9e3360c3f6fe602922f0d2d05a4c496570a2506b0788b75904d58099cbeb60c35b3f1e564ddc63c46909ead55038e38ae69fa0b3a105d115b5d06ea3fccb874374d80f12e076baaa59d89dfcf812c28145c1c17a4eaf930678adaed4d442b1e3813b74c88bceff2da6281a0ffee6a09cfc46a7811708b4c4c23f805dadb6d3cd75c3409897140ec3967cb33ef53fe98817face067d2a7482ce2d542d0053edbe0bdb16e64db7bb43b9f23b9d124c4b402e96f50a67d853be4e8e22916533c9648aa8097f42a8b58af4bc44dda544f966bc2cb2286fef5f6662d1c903158d49b662349dcf4e33510743a713b5496f41ad8b01bdf805e00357baa07a24114e1baf4b43b7a76b86c401b7a67705257904aaca97aed923910656321a7b2cc6b2f9ec8ccd72f5d74160492d5c0ddd69491313b0f8c25e42c3f4bb02b4d38e420e6ca89dbfca714e10a738883fd6b6c8bd86be824d48ca40a66b634285695d6c22e61cc01bd6fe80c9f57b63f71bf226d8779d3bbb68feda967cc2af3dbb90f8fd371b7bff03a215c711f62848f8b87f9d3ab1c316095f4cf6379b119dd39dfe25c290cea9803c2ba64a7496d518d6bb18b70e511d06a45593c7219616db13ef19d7b85d6bc97f38f92bfffffffff0ec1, 0x2603d9325d0b903fecf2cec9cad150aa6f03308a9c9223923a75ea4d02bb77df60c2881d9c072b3f8f4e009720f3c54674fd4e090865c339a541f9e9417da201df09ea9af78df22c0ae83a48af08b4ddfeeb053478f18d47b8f8ad093858d5fc516bf6ecd2a88de68009be521f62cc0f854a96a9c48b0063f017fe66d3cbce9214f76636e065b11971a751207a9a97957427033c8953a73b0683, 0x1614ef7d09ae0a73bafa13cd82274323f329fa2d042c3707b0a989529405162a30165, 0x14c252ab859baf9c396a6709b7343e8d871e0c01b16a1a455d9e60b64dc92b0816d6b3b46dc54954bd1ad6dd52d8b583f0ba17d88a8658edfbd2b640d1de1071f04a504ece5be9941b3ce53f3bd52f2977c45155925cb813fe6daf815fdb4c987c227e37aa044371699ad4e8560fa0a3fd5cb11854b989cd5d812a908b67475ace71bf4fd544146f73717d8fd494e4064bd5b437b62066eb05e3, 0x11ea9fb74b27fc9f96f664535c7c681c10522e52c9d45de165a2a0ef8d7fa23524cf9a278c67caed0401e5, 0x243e23104f1b19f4a3f19900c9afec616fa0536c08d67faca2124d66ec05a1cf9701e1, 0x558b23863d2b6b323fb3cf472e1118302745912ab21ddceac444dc2eff517899f80dc851c1eb787498b7115acc15f5343d994e4406c25af5cf3cb33eac43a7c9485c33d132ca16709b519b7ab7db8301f61bb44c868c693eec6cb1f3acf63a96a0cb186b8fd575b660c42dff1fb0f1cb800e24495dda6db109a2e33162c0ba3d119f057fa109a467d1a4fb0fc3bff046306c3, 0x2ea93b70afba82e4586d2d86ed3d8c5eaf66a004bb8836e9bc9cd5acfee133c04974dcf841a7764a5ea30224, 0x3598c6ecb774ad7b212a363aac57828452b7ab64248ccd7897449469bcbca248deffcd9226eaac8bf3c3bde6b2b3270ded52941ca078f1e0457d47304f9cc95af6636cd7c7204c03898013078385cba23d61ef1b83f17e70d6e05d0bc9180b04d1025730502, 0xfa37f8cd4f35022e05c147d0217ce34f03991f4c99259d22e3f059467dfd8af55a3a9fe3f7ad7fa46fab47413522ee1e5be30245, 0xa5d1585d6a3b54c2b91cca9d0a9553b49833831a2acf468d8a1744af4ccfbfe8aa19119a74827869efe786335544c3d209340ae40e82e9b97909b0f341d503c3b186234302c5, 0x43cb47a25f8cdca97f016acce71c3b4daf8e494117c2ea978fdae4114d7d423401a3, 0x105fc95dd8522942240619707d205d052430cad84c3d4b7bd4b7c8d00227c6ff3e91b1dc384310df8f63809a44e9c35bd725e39083500f7c64f47d8473f264feb24fe119f75e7acb83686782ed058ab07cf78b455c9c7c3dd400fbc464e5ba3ccedb070b689fa2a612ff374dece8ad7395912f0d934bd9280420b9739f601660889bde64ec1e78219b8147a0cb169ba6a776c8704ee1c73e0a95cc73404e4, 0x111bfb457c5dacf2dbb36dfdce4a716b171b26a5cdc2dafd22f33043daec4d4b842ec8f72077753d283e6b4c0d19065f0192525669894b2f1f20d66441ad2472d7b38a02f4d9cf14aa5db7ba3d313a965d2875afb6b3123296e46050613499578ed1ac56db572d4eb247e9ba7b3e3a1d0492c0208db27b5666368be4e042372d279ec8a3f986f9a34830a846a93c3c0503, 0x877f873bbcc210d93a825afebb09061e1d0f60b567b6399171d94a574d39306f66e8b2a7bfc8f452799eabb63880fa9755d55a30d4eb2798bc244f34f32e442bc28f4aa772c16f6de7a4c56477858b0286051c934e610c0fafc9850d61d8152bd2324e33a09b82ab51784badd470072ca112b2efeac5915817e0e562488814e43440ab288004b571b2987cf16d91a3e0f9583782a38516304e4, 0x52b3d53b622592acd82aa4dc070a0acb8845174bba60851c3f71726d17ece8cc587bcc497e1f4e88e450ab3f32fb5466303b34530264, 0x1b3d6b4d3364b57c3d24650ea8acb0d52dd9c6590a813ee2e6f91a499b86d55d7649b6ed44238013adf46be95909577e481810475bb289a9f8f4d674518505d78b634d5469469d3c6bdca7e898f4a3206a167a7d8a19a4302ea918e24dd384c163d88e666df43bba4b0b81f5cb439e5236684cae8b4a5e6205bde9ebc1613066ae9903a3e1f725d09121a98f641982779d499cbd80e78663d6d8c2a814bc5206d8ece11736baa154b9acad9269bb0f249d3983739b5ff9d8c4cf91b67b10147753d4e2be2c1201c197f30a996f19e8ad79e3b1363fc6d123ac48f73d91e663a491eb207123fc561aefa79b3b34007c45c58cec6724a13506309c3, 0xc92b7dc50d8962a0f73bc59e6d36e9d91f95f2c0c73751e5543d41eee42dc831b420676544e646231f2c0d6958874d797ade39aeafed821214306fb59f25bb988ff9b15efed0ca529dc90296850bd60c6d685d51466fd5fad5743518106ce6ea6b7bff36814fdb2fc1d1135b2d0a285b594a7c365951158c484d9974cd9ad6a1c8b7b6b7878baeaf1a6b0d0445915393990000b7178e59de63d137bef07c52437a48a4661387296e3008cd8884082e37aa897076f8cf4b9e1cfad2099ecaca7ab43abce12c79d90d75de7fc48130a450e9744b6b0aca75fbc79d480ba7d3cecc877ced76f518dd3d5f15a1ab09ddd23718792e9f6e1080044a073972f927492dfcb9801fff8060f5f4b92d4e6ec62cac9a21320dc90d228e0a6fae2cb99ed50f559305944cf1af1bdf0901f145ceb77d00fe9179f8eec820dd25392dc650e9369f5a0b065ba74dc6180578c3cf5a7b8a4278e83034260f69f7beef259fc643248d94c095a15994582e5292fc1b7c6c95f9342e13cd33e9ca30b4e6f797d5f2ec02f7412a196d40d2d730325f3397897e1192f485754e3f1aa1ac26fe96015e7f36157ea5071c3a9b44bcf649558041f81bc6fd7a15fabb3daea74f6aa97b563c18a9a607394e090ad09b806ca95a3b87a518658905f75afc293b6a8f077606a0d7ef99ddcbccc2584eacc1ad9d505cffa9d3f9344450c4c79ee268251eda460203652a22ca346b72d853bcf34e2cb0d511a4a24e81731e727b4a7ce43c3af8446bda813498d7e5f9435d7c2ec0dca41c175785ad401ddebdca767c79b7fcb1d8891c91509774705b1251ae7ab9e654b1abfcc62fabf95dcc4af94c7ab9a01ac046f6e18f47efef78a5fda6d3f71541, 0x277fe228b318c4a2fb902f44d68e4c9bf3f5f05f21441a667f0a0b577722d1f894c662f0adb1e5cbdd331d84996d8e5f14c833bae0d149d57b61c98559d302a4, 0x82c1f69a2f5f78f4ad2dea918f339a341fe01aaabb6f09603e42d7f2a8694869c623e34929393bd627054513bed852c18edb0f2006ce5142100d843a323390dd2d58083d7fd78baac3e10977c3dd03be41cfebd14422384128433c78bd96bbeefa5375ac4b1ea6fd5464657359d308be752b60c33d7cc1992f01d74be216c9360480dfd37cd1d3055c2bbf34fb1f31b399bdfda431d4457ce7ce9d6c417303d039c22bd3a2a0b001c3e2fccc22eb4f5a5859cf1f69c9a501035e595bc60cfb2a49259d63c5bfcff5fc15b2ca551b7dd7daaf6080ea3fb4d67cf92e308f74ffb942b5dfe3736e676b6129cebdadb524a11a218530228ace1afc70f621c353afb97bb6194bb80036755004dd124794f33250d49157ebe5b4e81f895073f5ac8739dda238d74b372d184a08ed19604553832950f482c8d5349c6d02ece8b360179e83987020dcbd65238fd5590be93ee6fce3cb4ced6f796fe4292fa3e4eaefbfca553cdf0411794e7f69461905be4d30b02, 0x4dec435b7168c398a9081d3098c0df2504155891c5f568debb19715c55e3b471461e3011d38653da28ad69501f29f0ecee0fc7e56d53d1010a9dbc93f343f3151a79242034f24834da381f40aeae64449e2eb25c180ce6cf767abf85c84b823618d5a487f4e68f687f667828d9730484, 0x342b8b7cf3c6555b9df24c00cadf11b624f91f13f9ce1be498c92552d916878d4874c2b5bbbe258484d30d1e0ba59e565a0275460c073c5d4de5e4b48b85e7d76b1b1ee25758cd3edf4ffaa9931667bf9185f2a34871516f90257da1f2d5eb0ecb4d432a595235ff2301f343d388bf70ab1980e3dc630563, 0x184713b6f49328d37dcc6d48c9814f0b9bc4b536816df3e0b892734b2f86ded772096d2288b7202aae9a54e071097e4391e029243c8c498c832e3d81b3358525048a4ea405cf46ff5c04d2a16cf0c4652384c2bad3a9e604f8e284f9832c719093cfd2c31d604c2848ae740b18fd9832d235423c5415c6f5bd886c0590aa8e80b9a37001c6c84a6d0141bde5e8795ab8353b3fa6f7106fcdf42938a9bdc619df1f8f75c877e0bbd6f3df88306c3, 0x40e2944370670374a8cbffc8d9e2e78338ca62d468d89582b0f9aa94bcc61dfa3a590a76beb725ed8a8ba13fdc7ed2ca4e023c4f364045d5c15e8027ed24de69d69bb49387d75e0e8e4c8be85bc1a8c46bdb78498e3153dc3a1852a000ec30507ff3c2c299c81bcbe00ef59fdeb797a2d89530f0fc600f5213f007fb96fb80f9bc7eed052ce0b8e400885e50c00b5f5bcf5f02d8cbe9c93f88a4e2ea7ed35ffc67fa52dcd5f0d85f25b70a51befb061ff754ed064db575d482fd49a23adf78f2dd5a340816def7ac9ca7df9b147de77fcf6ac52534ff64cc8e4d8aaac0f3f80ec1d3d05caa956427ba8617b691faaab25d6cf74ee787360fe591240a23, 0x81ee1487535e598d9f188009916175711247f263944aa56034ce1a9cca0fd4a181d9c8d40f87c0f9d709b318dd546c51f94fb5e976e122aa7ab648dfbb8a87f777ace731e38a8696eb912db398d8c507b5169bf9a61e64a60d813757b05971bc5dfd0043553ebc4f479c3c2d5857655ab9be793f700113441847eeedf0e535f8d158b720e6311b4ca310f95e557f88bcbe80c4083bea9b7650e61bb0dd02f0f457e1c0acae4dda38ae4bf214b0683, 0xf5bb54fe26450adb074ee03a7c070603b2eb0a4b9819fa409cd8e6ddf8bd68071dc3dd2656bb96d9364048aef4df85841195369f23bc937e88e31b2bf75b78642642fca9e3a6bd9aa033df7f71ba13defa3daf1ccb1062e29348edee8e459ecfd6abb3f394ff1d1d78253d856f695dc06e8adec56d4e7d37f50eac24fedae6f12f05fea239cd82eee2e86217beb2818055fa224bec9a8791072e701da81691cddb7bbe749a705a53d305f471b6cff5d2e8b901a8fb939de7e037bbc360b7922b24f2727f97699ea23da752c6251feaef11ee693ff02a67b99b2fe9b03db1e5a0787602c99f5c44ce3f3b8ce2d2cf8c90aac07da7fa398926a1e7c0effe77c11fbd91743d367eebe2932f5ed070421b3b089394a0803f7b86fc94edb924265e9bc32ebac3412d0b4a6273e90703eb4ad93d1e53f04e6cb06fff36b8c12b0972dc58e301c15ffcd27c8c8362a01c45f51dc6663dc23e8fab76f60c53dd33f8304cfe116a5461ddc7f0ebc795837a5bbcb85a694a61d8717a2873650dab48383c0b8fc74e34802a0fbbdb15c982a393fa354b0fc03c6904538539bc742cdae8c67ab58f9db14a4252ed48ebb46c197162837e0d31e3504c3ba6a1b6caaf3dba823075bd816f9c4671fc472fd16a227ba416a1785c78946e61f142071181, 0x2209ce34ffc207f49a7a5f238fc3c5fb531e805c09dcb7667a9b9e3a5305c6110ea23b61756ab9227bd2b6af154e84b548b230a5544516597242f92b13401a6a218d7da58363e73f335f56a8ca0b0b78718840e2464a8e9d3423e5032041a29c6cab527c12303a5, 0x5e7ec05d08df3740f2b650504a80a6db1f1e517b0cb19ba543942407c739f0000b7527005d8c58b065e2cedebebeaa93ee63ca478b4f02bdeacf212de5707af37f0302e5, 0x1655d187f0204e455715bdcf8fb43ac3949cdd5c79cc31b09a7c312c38330928ac7dd1a7c8754507167fc2724800c9f6ee08b5c28fc0b8f3d9c716803e2902068a67808830285, 0x25121a594b0334e0e16bb5f13eaf06809b0339645caf3fdfa1b604bffc52db10a7c01f96e89577d642a38d9959d91c4f3dbd2af8f60c36ca72dfc09b865e72785d5ec41426a1bba52e2584bd27f84d42e5ad6783b0ec01ed7cc58ffb440823adf358873c341fc71d6aca5e8b2961b179c249c489bd494ef979f175bf3f2fb560772ce7829d6874f0c83f784c13ff3bd8d4e507a95dc42d6bdf0b796444ee752afafe4b76fb4b6ab88727e3157c5522c5bd43267dbb98ddcbf43313040c574099b38ab1cf48e9be118e1abd8bbc3c00c3cfa08cee935c10acde79779ad18b9747c0008d8b1801e0d15592728044b9f16df1048aa61134c3a7a3ad314f13454adc17b2a501b4c6fa5eb17ea76a3be495e73169fa8e055b010074dd0bb9a041d6b4a7aafbba8e024de1c59a0b817502b8439296e880b6cc1ff942c36f40242d8a69dcfd396df4fb1a8d49513678cd012264b941d9f9dac2ef4b2c9f189b5ece1366e571350bb20a65c94d47d15cdad177b810da2c146d5950e6eaa17cf3039ff8fb000e9854aba651d775d24f4d99d0ef2f2080ee000fa876d7f30e42, 0x23b1f67e6fd97f53d858477f26364184b08f47bec49a3068e7a0191c2b25c417c93316552a487fa4dc23fc0363bf0da14b22302566ee3bfd41274b3568bcc2976f74050aebfbb73ae734de812f611f58c030187a456656de60bd5ccb560f7cffe1181106f03aa47637fadea4d81cc02a857b7617008b47298f39e59c71081a08c0707709017639746cdf6a5192eb97e5e0a4d7006160a0898f8e5304d5baab65b207c311f902cebe019c76d7d47ded9c9d4db9086d0055dce0e45a1e3c4151254bdb97c0bec78d92eb318aaa19fdb502d6e365af6cbec2b7c7c6c5e04bf8ba17f049e5dac6b49664da84361f7113703080da8408dfd81a41cbfc0715634e99b1ad4dafab5637afcde0afb551c4d5da208a328791ce156d89ee64e49964ea6c6ef12690dbd48035c44c8e3ae3e10f13b22037325dd3d07bc8f0c2d10fa839dad630038c27f5ddf8ad2ab2d3b7260a9f20c79fd7e39841f5c667a9a2856b3dd00787abb08c0d6d0bd336ccc454438af7a13a348ca87a6e6f1b96b4563eb2b5ac6311d42f524c5f9856077ee805806fdbc75349251b7a968d455f3f541557354165cbb9349010c0792d371450c8e0d44742e5552d5858a2851299a6f2b8a99dbade513a0978c54bb3a9cac6b3521223a6df70ed793d6a3763b5b8cf1e7da91b88dcef34e646c7e7b7b80d931e1a5bd2786a69b76b80dfa31f661f38611f1a564e06b50fd68515a993796c3a510eec0621809aa3e6f8c4a88795c3321e3a65f6c6f12746247a29030d4ac1cd8ba9eee2778c1d3273e338374ff546537f4fae8ba1b1c16b08cce05c6d8dc087c3cf826aa97d7d63a4203263243c12881d59877e0e3912811296497ebfe77b30dfc45dc5d1294d339297c006ffa757e86ec16452545f04e6aeafdd43f1ce8ec4ac3e02ccb62cfaaae3266f88a1703fb5be1b206221e07d60f235ccdd7fbd31e06f691ffbf80b88dcf24383bc456e573bcb4d8d5f532611ba5f8c3f7c5b39eb7905a2ba773be058207a47964d47dfbc74892b171f387c09b1a35f18181dc6ee8827208b800ffb3b3847169fbefaebbe5934e302d0746a6a239a31d51d3c83491ed87a79bd6d9b0927202ea2f37036128fe7484871981, 0x88ab09f9091e2325881fe90863bf0791d79e122fb24a7497dd3a970d23e8c1ea63515dd935c0c0d01e30223, 0x13b1295dc39e4b0c61031a3ff9990f9c90f41f1aa7416e56052217cb3a07484e5d9df8a914752df2342a105be9101c5c8f6d721b7eb9691ea8a776c9f97cb0b84f716414a2c49f18fad684b2e9392b50c45d476c9836695dfa637c93ed2c54e25a6e06ddd00ff3d4172a144e6e105c39aa5eecf7c0fbbbc4aedfc3009e7458250ae859010076654ec8dca0b99a9f079365e1138a384b0850e778c2c67544a494787f21e8422ed5425288866e15cc9adee0dd39046c13333d41669ee31642ac8b055db8e19057d39fa41eba2598ea6e09d8be9cb6e749c0923, 0x1ffe9774540d8808945f6133eee6e32327ff8dedeb771fee25043c8b401409b6c3fae6a48a6eed2b4bc76228bc9d856aa8007d29edc07ffe38134ed32ace247de18ec4a74c9792fb825e34b20efff1c749a40f50e833bf403e4, 0x30c26d155f8056122fd4a66fbffbc79194030d06fe4b0b6aeab727d5f1feb4ab30031a97cabfda062cbe84260fc999661ce35a43496bc64869bdaf06067a02723c27d47e203dd5b546f444a784b2d0c9d077c83a5fb23cf1af44c62ac963610a9286a65d2629fa874f85ac183a6fc887cd293c7ea9df37fc8cde7a5c1fc8bccd73472b1fdfecaeb52d11c671124d5c56dd1287e34f3d734b5ecc90541253189793e6e08dae499a21674ada1cab59fe26269eb3cbd44c63d59bb144dad30643, 0x563349c80ddbddfc42968c6a9f41fecee882e73104c8fdc66b7296aae929c5d78902dc1a5a7ba4c544613cf9b60f3f59a9c16b28cf617aafcb0812215313ef874bd8174c24685fa2e42fa04e6c35a48a807962b49796dc5e89ff0ef78aae06a05844065d9f60c301a7fe2868fc304c4, 0x5933f83ee4bd3062f8e08e8a57867b94dc47bee445f70ef106ad4fa20d6a69ba6ba03ee84c6f6570516b5058135edd560de5f7b31ff083a664f84e5010249632d69e25ff8a508f01ac86c73f3c22334607f7119e022272b447bba3a76b97ef966f85261e563619751e4c26f74433eb3401d1129df78d4573eb557dfbb23f74fda444be1730643, 0x12219daab47c42a3b3b9e73ea48c024ff2336fe0300efb8d46308d2eecd66b4482f9463597491436d94c09b2e736c23038a06979c9c20ad958c147513aabeefce8b96289b51a2399a2960f1f5b6802d9e513b59d55d929f5261417fa2e7bb4b66a7a9e77e2225f4915354d2cdf344d3c2f2580275c520f6b7735923bdaff1bd2c3bdbaca294509a24a19c6077245b58708c4b663c8a48676f0d36d7ad66131cb08d5fa33dd4ac4eadf56e4c110fb48e5bc671ec677e055d72a29fdc52b08f9dbca7973874070043ceac9cd2f4e908485027e83619a145e50cce35eddba5f404b6aaccdda6c761b0231fe9358db34ba864973eae186a5ab310d6634a0a8efdee1f24e6c13508fa8928d011e9b3984bd4dfa1aa67994816dce69cbdc3d16352f58350e062463eb529f30ce6354d3ac51117e079bc02556115310374a500d83309f7e75b95d307ee412aa2a57f12c4ec8b2ee5853b85eb8a53456a42113940846b9659031b4715cb25092b63d396c3cdcc8517e2d3ccf6864b890d783c681764654ec7ec2d69a27f0cf91f524bde161383074125f9bde3c1788a900b129736ab674b7b60e436efea4d1130e02, 0xc151c791b90dcafc145a1798f15ce872504106b6daf1929ef569de1d0dacdb2c05b0754113f540f8b5c604b532ad64c2f13c5325bdfc80d76a0524a1d7c9534f08df968d3252cf3069fc182d98840c9202b67679eb62ff64961fed48fc4f905ee4e3db510e81dda4ac12acd2444eaf42a791c8e3a55f0ae266ebd54f1ee6056a551891fd2d859070b4d317712a354390e7b58c718bd846c617050f5ee5d50d67276eb131e4a87271f84d1ed271ab1264ef9e3590d369f0e766d7075d58011553af22367dad36ce51d4b105f49a4a478a6781d411689a39c06f0ac6ecc7b519069b72e422e6e18b3d463cac1f84a6e3cd23ed76e5b88f9378d674a38810ad54df5ecb6ae1bb9c0af331643cd7529ed64479710de668c1a846896831ce0b0673f5de8e745ed2f8cf474830435359ba372ffdd2db6d18af533d7730b9320e9f9258ea3b87d87fa11cc2c0f7354614645785105183f517c3c357fdbcb8f63eaa91018c72bdc6839ea01b986cebbf10398a0dc461731122, 0x21b3c1886b28ba6dfedde0897a00ab3cc282b3fcd43103e5b7219ec30b2b04b40a8de3891d91a664fe8f906b81821a9c0fddd7c7a192e10babf11bceeb876a187fab6f3b3647a86bbb164bf0f915407eb3249f507f54051c6411a23423f81e417e4c78e5767a06e4c34c11bc02aef0c7f2cc77a1a71963fd2bc0f8135b04c3, 0x44d42746155d04799acff69970fe3003a016d371d2b1becce7249381d5f2830125, 0x86a719ec19a54563e20175a886ed308d535131144f67a14ef3f7df2e359bb6f499e87918ea59b0844ef76e018321c41db46b589f41de982835de317bf39da7de6db7302e4, 0x2dadc907ff7dc71f018a4c4aefacbc26cb6ec77509d29a26fc6ec901e6ebc3d621c504b7e84d180b0ccbf516d68289f554cd04f66db09f6d571cc5449b204c9a561360b90e114f94fcf1a5395303a4, 0x22c53062066efae4e8317ab50f1259e27d145b88f3abdef77c92ead1e363bb7622d54d92927baacfcba3f8c9e3b8692d42598b30283, 0xf30c3843a61a3816c016801921d0e8576ad99866cb6824149467ef8a9bf588420037ee5ae8f592ea610833aa6d82dd99d48dceb0eef7818f8bc9ba93158a0a11d81999c30305, 0x69d6727f7bf3d62a2874a93a7ecbfe57aacf5ad534381df28a3a9d8f535e9a9feff3e636a9ae038b43acfb7dc5412bc05b114eb68f1dd155102833e7c0cab0c540f3e630b2a30325, 0x6dcb805280b40473bf227fb3e19e9b3d61aae46ec1adfa64ba494797c282c07b00f0706c583a267ea212ca711626414def770f20482e011c804fef4970fbb40411a693a8263730867e64092e02b8e6668922990806deaa012e36941b98ee7d6d59aab73782a739e1ca8d15267555e24127fc3964fe0c7bd2915f04b80cdbe91111d7bd02a4650a7715872897d07e49792c5e585fd488c3ab81de2db015eb6305e3, 0x13f74b66d0e255ead41828259aa8e55f1ebac52eb1f892987b33b1fe8a1a58544a10d4a32dfa10fbf4be2d38f2e7b7095cd384a23d18929da0958db2d411999e8726c0b363510fa1e4b52932c87c1b1c5be8b4bda4d56519360af14b859c59530484, 0x6448096dd2700bcfbeff1ca0d0aae4b812ef133617083f3f0e934df3f61db51e45f93085adfb457710b81b4a64d75b72fa0586d5b087e09cc36de4492db62a6f299448fc4701466db0045039c90e69bebace4995fbdeca644723beb7990235fffe63e98ff93be290d1a71e51bb8d2009a919537f1b90300d45c5b87f6f22ea23de4dce185878e2a3808bf2c1fefda7929cbeb60a06dadeacf9b0c7fd2d76a16dfd49a4da6a8ea719102a7b81c7e49712d927f387e42ba7883898ee487cfdd23239a59cee50d2ed3dfdb38f2295b86ea989851aaa284255320bc00f8ac0b7c3af7d0c297fc4fea03fa0c2c4dcf68c828062363776ef897f5f3e2e5607deccc5c535bfa652518afd1d43d0d7186145adf7df47b646b176d2039ae3a64b8ac240b20b9dc1f68d41d03445c9188a9f37dad36b584fed7301c53e746b0fc8dd3c9b58a810ce9846eac1a97ff29591ddc332b7b141e844d7142a06db5a0d10fd462f3b18249f0f32d1d29c8f80b1ec851b56c838684d0d002e016cb95cef0edfe298ab9eb903bd95c51025f9872fe79e780f9eef89f4d29488a02a7e13d58d924c28e05cc52fcddb83c37c33c43c1a4bb95974b54fa4f5eefe0dc148a5f2ba3411b07e604d3e85fa1c533f059ff48e02fc3e09bbb12d9cff4a511a30ea2, 0x791661b59136d38809b11ea616c120a3e49f68c3f58b8146fa0aea01fd763d15e5a1a384305ed5ede406ce3782a194c454bf30537cb43e3928047f248fbe293a0fae78cff9dbc9922ae30922fcf09a38c1412e8ca4fd051ed0a086b8b8821797fd118b1c521ced91b1409bf0fe158b87fa8379e078a2992987fdb22681bdfc8028ae5038e200c3fcf163dff9884ad565271f48be7ede25f09304566136e9b48d3f93b480ebd23a4036be531d482ef00a67dbf23bca66b71eea95ad5eab8f4ccc8c8876c31226e5cf06e2b54c584517a5b7eff6d06a069a88eae2c1d5c754e0ffc80865c9a23a2bfa8df9770881, 0x1727143fae110612abd2e33dc69bc8fb3bbb0de868535287f95515b2671004c6291bd5189ea692d209a00de2b1ae36c77806ba1c3e930156b352ddd0bda61c045d14156ec855eff36afd5ce8fd1c4ab3e52f3c563faed92c6a6a9a67e1b48df81298fc197cd1ed38e6f23fa6a3079fd12935c1d5933423d70c12f549832fa95c247c3e08002dc894e80ef7f41f22a085ba31e11d96fe4a0a28f2e9ec727a0543b07e3, 0xb229cc45854bf5080072f037aebaf652e2dbb2856c45678e8aa922ecb1ecbef2e27c1c2ac2405f53212676dde2faaa19bb588e8b563bbb4c5b82553c288ab35fefc24b14461b64a57bf36fa4033b3785814d4b6912dec748165fe30482, 0x34ab02cc3355913a90681e0795a7ed3d674b4c6b9e5da5a7dbc3ea782761be17ab7fa9ccc690f5f3f0815dc990cf2ffee9ab056dda4bf5b8f26116b7e8b400af51d40c8d77320ddb5a8f36bfb14ed7e7c6bea43f01263c830424, 0xe1b14a640e05d54fc3b57153588f453f08d032ac5f82e10f4c167f59733475cd0b494ad3f929969236f1b9b92bb20bb0d1449439ba92b42eaf302d7a2a1380a24dea298ea6f05e5b90b75c4e96c1dbb37238f393e8d79262ee1de521ba955c1f55f80430647230504, 0x502ebff060b3e2524863bf64411ef052e574cd2cae44bdb4f83d38e34633fc24e3372e7185310691c4f1e8361da3c4fbbaf10950dfbac8c954cd2b28d50d9ec017eb9f81b174e23a7024b0a10be8a30324a349e4217b20272852709a946eefc0d370300cb46bbf46eabe5304a4, 0xa574b9d802d7e96be4e6d4621b4d1a95b388c45169e11b2b26ae342176cec6e0d54817d2e509301e4, 0x841b7b451c8defb8c1c4da4533566ced8215acf01e7981ed260575a52383f8263bf5a04029c7e956f2dc7c67f455397028851f0ec43180a8159c5b2ea80dd9c19b0383, 0x1e64915a20d3d376884709212d6d2262595b99b162e6d31f897825cd573343e1464181209b8eb8df4056b0b290b540ba7ecc654a55762d27f0a624c74f221f210b5f665a95c500d5df4e9d8b0dd2e9948cedb74d4500b30443, 0x87a32595cce9b682303d885643dd321e908cabd15ec975904d970142, 0xfb79694c58d460df9cf099902fb3956412ac5a0ab13a32f403b121409250bc1f50c702a7fe88af59b824ddb019c7512e400f8bb64b929cad2f67f730284, 0x37606cd2503555b13c50bf33c00875a822e1681e00e3, 0xa50b93bdd0460b81568496a4ca7f9d0f3d3ee4deb92d7924d0ff90b245a50aaec8301a5, 0x3a32ba89ffdb4291337a06fbe96c9d08b3074405314915fa27c205adbc942fcbec300a6af58659a729753c990d6f725a0c30284, 0x1c343d601683baf09f0897984995734e2e99fc88a93fc288a3641750d6cccfb477a640145, 0x85634e735301057aa404e1f1ad0acd638960876dc2a88e41214e17c3f3e7c29d2c5646a947af29e307091479615be76635030245, 0x63559affae0713b44d63b378f72fd7da6b5c9304ef09caeb87292da148796b56f3983078bff852efc1f82e276e25c5f4722b18adc16a416d01cc6e688a6421a546d4489fada51d8371a2d0f08585ced69abc15e2f09ebc90db5ea7f2dad2f016263b70d95cc8de801c55a6ba08c2e096c40434666752be84531ef027ba9bc8ebf7802bfd224d059069da41e577838bdc081358c4662d4148d1b93336f4aa0c7e3e7ca2dcf40675c18c9e563a38cf098b3f9c1a38da9059de70d681e92c58311916b65ffb91b4ce5057384a487f088c6c79402e5c032f82a6128a8c5462c792738af456a42d760147c975b4c7e15aa5ce343fcdd7afcac14ba4ee37a15fd3f642a73a704065367f439c8da77040f47c540b31889b32845704e6ff8e6a35a56aabb185bb71796e13013bc38f6b7d37d06231163ab33f9bd3d27c059c5a1b2c6e90e83e46ddc2e4ba80c17085388f2109dbb32519809387ddcba7eec541fb752d0a18a5c2cc481e3ecd55b967acecb42620e375f03a110d9becae618bf40cf54e3a303c595ca86bc8baac953fbad5c1e2bb382797993bd42a3217128ebfafc79dbe63d5f933a5f813dc94c1a58159927d61073397cf3d6703aaab314a2b351fa931a8d6766760e04999848011488950055b4ca422fb4f5d0f449f07d0b1bfea989d9926d9ddde73bef75a3df0ad609a2deed0d7d80eb4c5ec141e8ad94e7047ef93c574d53c86789bf91d771561, 0x2a051d14b61cac9a3fea0fde7169ac8fbc67df080f562bb38a693ae22e44718f0343efd46102725271cad378e4f6c0e5d3d3b9bb85eced34c8486504f2bb00c88ced1778a29df29e5fc0cc3a74a28e6f5042cda29ba1a1d73565dcdef64cdde6f3292ef1edab6c776c60c37765c3f115f6197bd154f5b879864d3a77f5ed4e0c003dd646e82f21815bd5a35c24b273f2810973862891111eac8187d528a5bd300b3b66ed1d4618cd6df0850665b8f0cf002f5d6d21dad168ea9f51ef2c64f6b32584c230764, 0x2bcda24538969086fdf7a2a74b01d98378cc028a46ac265650d0b3324831a8cb473e04b3d243a89604dea6693142ca3fadb3015f7c13cc6af908f242308e66525b788125885a64e536051c58ebf5a5e9bb10172943a4acb65f7b89af9a28b0cd74ef5a7bf0706d5cc2b5ac11f025db78aedcd8a2948f6115fd6fa459646f69557a1f10397c87f922f231bcee9aa11c7457c39ba594cda5243adcd6ecaba3bcce809af3965c9a7fe8cda1a87cd118eb09ed7dc48929cd584c74f13748add5a26ca7a1102bb4e7f3661ecf887aea692f575d04d49dd370a22, 0x39dc2352f8aabc4055265479196ae37f96e316c1b2842ee004063ca2c21e325e359a67bcf8346b213d5851ca0d6e06a87c44ed4e41449760cb57ddbaa8483978f16f15a214c5bfd722e5f16da2679512acff15a9894adc554894c436303e4, 0x16fe785166932307a4fee663f61ee26680f9e481e8aede34fc51a0045b26fd27643edfc4b6658b4e0f5995626bbd5bca2f6e60ed97db5659a48aa8c51646b8aa2c0e6e3e3b34894932bde572633d2005208303e4, 0x4da86482c68b26fa19b8b450e426358aa73cdea873db3e556a1619cdca0dd822de89d5d41b6cbcafe932c9d5d1662bfde014c8c9bca9d411dde94d73493f32f98a25f2274827b7885b3aea4fb5516dc2092ce94000288409cd4a8477cc0dacaea05abb401d7f58df4d71ac0e468b6d9359f347cceb70ab1f050e5f334feb09600e10f45620b877844299d9ee04e9c438444c53a721ce280628c9f67c0c42906cbe0d2964b1f4e24f035cd9d63f84d1c0122a08ade451b4e80dec4806e9aca9b0ca423839d9f05f8ce08a2f67fd8892ba39640e0cb1d2eb3e9f000c3233ed9ae70fc3d6db07e3, 0x1701509fa4ffea9480501eb9cf9d45975920be3c00432b50bd48ff5e15b512b213c7c233d4b5c402314fb2eab2486fe17c86c30c41a510ef5fe0a35446756220e14a76f5f88a2fe100f0cc53510a6e6030345, 0x2687506547dbf8d70ba45ade0f673e538edb52528a8563f383a4bf22a66b7c192e7f57d0bbb111f9561e043ef9e0627e440dcf7946c3deefccd3f2b08af92523778a79282fb7f3edc8b025074d9bd8d3ba08952e7947ec2cacad4806c2be315731a51a7b5656e907a250e175e5ab0ccc1ffd2d0c52d3e21698cdedbc167461f0c346e130b544e84bd37d34d80f33d6a5bc17a6c2c2d1ceb5a5ce5948bfde05eca2b0da30a3e36aa6d8bcd5593778b939e3c89a3363712a8813aeb8f0ab054909b51d3ccba7c3f03437c22090dc3ed6329aaa16cc620867aff4f6cf564308e0b64408e03aef60d6a4f90478ab08b2f1e60e2ea4d56a9a183b6b1c54367d62480e7862aab2c381f4a099102c1883ff0011f6d57ac169e9c417a2a74145e880d0ff5d4e4df5e161fe808d328812e12afa65cc041416037077bd9e9865ee2e4269c424816b200362746b34d64b3f011238669767a9d64ce6e0e0490f91532377cbd67d67a09f14dac9cc39bb110073f853ae97f0ec1, 0x46551ad083332c2131d36180018efd16ebb8a76ebc70ebb233c5785a57800dcc960cd430184, 0x214ffec6dbb39bd92594a1a86449ee45997e4ac2ba91dbf2bc0ccbbc4f321ed7dba68dc2fd4dfc97df1aabe81bc1895551ff6f77906e507c4a8f08d443a368a99aa82eb0e5a017286b3229e4a04833325b7c507010b5b805628162a9338b3e512ec2af34dee1ca832db252203e40ce4a1a9e160af35f7f20418b0b5527ac8c6f3df1059871dfeecbec2ec7bf39d65771d79ff110529d98a3eebdcec8b8b3710affe9a888977dd90b8a8ccae8e043470ef7486ab8af4d2b14b8eb91ca471316de2c6df1f586665b8050d4c2e345d1dec2a531d1604e8a1cfbeb2083a2046f76bb9d3df93c7077d7015c7d14aafaca7bfb6130a02, 0x5cb973004e282ee157732649b9254ab64e723057a7e5617b59a938915be98f3c05dd8b38141772c00b54489401e4, 0xd7f6d817f79ed9182db7425626ba7899036e02d9c15f78720fd2ef0c996cf8251ba1e733e10942590f54682fe716b1d65b6a95aaa368e2c3c2a2f821b5cc3813c28e28119ecc581b5e817d20d30e0ee1f407dde6bca13ade42be98803cc657d0f8fd2e8ca22d015af7fbffedba3b7523149d8118696af5c589966d792179de13a03a9b5722901301da33b64839e5020ff8672021afd793ca9119ed5853250f44801eb55ed200e3fc5565196b0603, 0x924f5b61f2e0e2a4dbb10013c421a2f843cfadecf707ca5eb36c3f7205a809029eef8daff679728f79e1b95c5cc96b8888974209423cff30302, 0x12be106acd5c04012fc058dbaa09df3f885f12ca95d7bb0a697ca172a0f966825a05ef11d8acc9aed0f133cd55705e6a1edf412292d10cf6e19654d115a646e2921b0256030c6b31cc8ae5830384, 0x822845c1127b35bbc7c321dfb510fcb6d3e459ea281012bc6aee64472795737b7d02de0d0f34fcf016979744c0bb75523d0e0daec0e24499d4a51d88b74d43f934051f9d6e5742e228a99e506d4ed57978cca777caca715f2c76fc36322f950393345f1c80347d89897556123a4764056d647cea0d21adbfe5ca91550eded0532f6ec6872a5580460c7035a0caa8ae8994fcab449666188279a872ee5eb27e392f1a68441e50fdb2297644f039e0c9945ea989ab7b5cd9ed69f6cf52c7273377e9d11cdd1949c4ae371e9f2c2740ad48797982ed3c18998a34ef38c2a8c25334b0983, 0x1851c5191300b0203b9983e584091dc6cabbcca6c77412f6db6de808c9d9772df332ce3d7ffa8426ea2930243, 0x350877d8bb944e09ed90230a5644de6f1fb36f7ab82c20a923027d0d3feac060f8954a6593ea0f66f1538f7440ec4af331208cce4302a5, 0x1728f84a61554db917c5fdf49b54ad60820348c9144777de5c49bde239b6b2ab405ae3fecfdbfb40b2d4155f56d72ca62cb498f205b0d5dbd8113062cefff13a042b30343, 0xde9ffd353ee7fa1a93c50a7da3f1814107febd9af5399f70db424ea8221dabb352b9df2171d83f2f8bd67772b2d18f13090e347b328a60d7de0f03b6a856a03034a24200ce9b520f9c1c67d4fe791ca91a56926b57d11d544f072dabc2640b7ad4d5c56ef5183cd444133b532715124fd8a59cbc709625869b343f78a3243a54af789c57af32ec53a347006a1fbff1f1ef5a8a281c0fd543034659ebbc3d8c2db12c21f9f6ff618131b8cf41b4e34b08ff979670bff289bb04191ce2560225a2a6b2768694120aecc25062bf092eb9485dcc373b1a804d9b16e420d05572f9538a5f60b55ccee39019cd84eff07673e51c82510a42ed9682a2bd3a1492622d9a75ae991006e945102607afc783aa55202cbb7d1d0de677a81d8cbc72e2cbbfd65e94b99de5d12e572f0ad63e13a4308bf43355ca5225a900f6a135800f56cd92e41cbb0824c1d2d03f748f429e08151f28557b6ea0da3868028ed67b15d41690667cbb530d22, 0x78680f0a8157ae718eabaa82255a8d162ad6517634f81fb579a202a6129740e1ee65398a589d83c4e4fa620b60eb227900580979d4c12e5419089db7bbaca74e7574ada321845bac2ef122b38370c430c660db94a1fc34c9eb315600087fab391f2daccef8139092341675ad6154a2be30d6d0e0ef1a194c1ead2b7e111e0b102c0c295c281bd44ae52fc20e5d2517080265be0afd96df7c584b120893ae602c358a177583bc5931f88c06db17fe7933427514e9cdaa826054c949b79d6a3573c01066714248de41fa853ff9107ed7a9e0614951ec2f7dc7407b878b5274522660657b9d719339a316dc353ec71f41d7ce6401c836b30b42, 0xb12d4293f07a7a658d5458ccc2c515dfda2b612e88aabb58cf2d125d6846beeb52c12c0878d3a9af8cb6dcd0ce67663c14b87b3bf3aaeef3e456f19286a4aa3a964390bedfe445d0401327b1d2186267a2885c8f875074b04bfc55d25e7d6012ddde8d108b209517ea2521dbeb2c0d4921a3589af1672fa5117a66921407d6bef153fa41e9d51dffd2de2285f555caf65f1a99b0456a98d02659f471911701134f648badf9793b4a6058afe6c2bd3e20d87796c2131b8bfa9799bca32813854a7f181518a9975cabf04c208a770f7e3aaa9be969b193a7563f7d6b07c3, 0x2c5f5d2b8a4f3c6d5a228c860b5937d96409353cefc58f394f310249e24bbfdaa5e1557aad421d3f6bc40ff0b0223, 0x31cefbea0637eaa3969bc679c5842ca031223b97ac1a7f2828d9fdc850145, 0x133947d4189a15389a56b2da2772c4a929b592c1103062647a3e465668846876a9402600e214dcbbad09a47c7da518fc24abec64441497a0174bb7731ce6bea8144e2889ddc6fb5db028b9777a484d80d6af8780735621026298faa7ff355645a7ec0ee2b01b9096fc4295789533daa81705c9fec1f9b33c5c4c48acc3f8a1bd612040bce143b28b508921cd7e920295bc85ddb1c9b0aa46dc734d2a019fe5c153959c732c26b095c2d83c4a814b2012e2a6450898352a33cdcdf58074ca9904f6d3e698d4bdbf8d533029fdc795391fe1f5c86710a82ef38921eed2b72df1792b08c3, 0x6858ce7bec3a93013ada2403c24e7252457c640cc66dd837252b5a2fe8c1d8aa6d927df9b0328950401e6, 0x5474ddeede7da5185939b7d97fde6977a0195e290a5a5656e56dd31a931874a72fa337b3f9d6883f21815455f5f2d762715630264, 0xc19747417080c570c274da9fb55ce624b0e6d5c7ca16daaef1aa0d658b901d655b8894102e2ffb38f92a640205, 0x52d3fcc75376b6fa76f2899797dc9a5fc269ade4ee171a2973dd6fbb39f1e457b99d72147270b35792c25c755d46f959556a30245, 0x77a1f4bff621a0fc2fec155dea4e5df9543de19ce7459f86e8a73d2d35f4b8848915b2287711f7922c982dc8fe33954e9ee53b13144562f1d80f57c4cd036258eaad0d24b89e54f8d5c8df5904a3b9cedb487a17d87f2a651e898cbc81fce54f1649949403a238e2cd9f04bb5921ca22a30c4d314aa1d3a7ac387e4a23cd329b5ff74497ac06287abe864b8a97411d3b74e00426cf0caa05bc751d4f3e69d58e8ae69a2bb786f15a9377660dda399343775e4606dbb8afc81d813912ad3e6ca3160ad69eb15c7fe21625c2764d9b0202cbff15d995db00c1bde71388100bbeeffde44a2edbe9b1bec02be46f4ff4b5b7567d1030a02, 0x1f9bf5e05db384a640a761fa0fabc0759c134a867b0243d33f963e1ddfcc632670a2d42d271dce4b79245718ef191ef917fc47a20a29c7bef8c250b7e8d5e1911ee4f7a9d6f317bbd869fa9bc6df230365, 0x241782bf0dcbf22607e996db14a0d97a160e590093c2edc4438a6e487362f964ca77f686677032be84d5df91324502738f3b6b7c23c7a395911a19d94e9b31151885b115846f72677aab57e2a9c52cf0d1a8338cc17dc16c080e1c314e418427342ee1f1426bc7005c4c1b6b7336f2e696918d7b25a6d172e77ff86dbd33caea68d3d4b055399167e75de07a7581947737a1e20437177cda6207550ac46643594b39506d6d4e542797e54aa2fd942fd921fd49afa025b06e3, 0x15257e9d1f48bf9dc91e73f58878dc590e5b3951ebfa7589210c303593c9fa7f1e928b7a96884f95b0abcc9a913a921642f7c2c7452e33a9da93cd3cf181e37ba25a3ecd66481207af99e7b0350364, 0x7b218782790548a418f4101b09b57d9ae3d984c983696510bc33d13e12085dbf635bb7b9eee712ea8682d7084085d423786ef652442412629d8a237d83243b9ea1f21ed190304c46047d07e843562f276fdf6ae6a9987cdbd7d90fe7f2cde1ec7dd721ba98a828ee0d9e58074977fb371ec6c7a63d17d6df86209431aa567d2e60746104d63b391d534a0b6e501b01906e114a80173beee74e96d35759719b1e088d6b50aa712bb8aaa7fc360567a0f1dd971f5ee10d2bc5040932aadcea3ca0c3eba35ae0fdbacba46ec7416ba5d0b8165c93b41541c00f0b5a4256a5821c505cb497cc3998ea895f9c135ea4792117b9a8c5ad55431a8ca6b83de2dcb1e7b8eedb98f37a6177ca3bd2fb2d7978424f3bd8c6f92838749e4a833e8f91f2eb1ed9d932ecf0105f99bf0d7e02d097e0f7bb6feddab6173a7d9b46956e57e3761671975c4402583e050490d2af579199d75030d94db762f3eda6907fc386060bcd76b3606eebd7fac93cfc6104b442a082ffc233a9e555409aa826961b01abcdd03bda038d1306c1d0221dea60a7b1ab190c96380b33725b290eefb7adf9b1ae969a9ab1458bd5dde976ff2f730d22, 0xe3573e6e1856d33aa6ce38a1c450401fd3ee9ceaa73c8f2600b6146cdeedac6c34372a0f41f1188bcc3d124471ca14a3c21ce9256f2c9e9e718a7f349dfa82be011555f0382e9ee49530978518d7da617ed3269986b520451cc9c20ad6c6d27249fdd6253598e4c740e98eeafef0b536f2e954e8976bae50bccb7bce6d155b4301bc1346451630daf5fea955225a2675b4a68c6ae2e15c2b1fd5018c37f4b8169f2e00140e5483f62575f44fbc856844a43551548d29ded52b68a939e45f7f793c5d0265d998a485d570d4c99e6217379288cbea48858d6488ac6570476305e4cf3c919a1fdc35f46b290f30ce4fbc28febc8a5c50d3c41141c7d6049bd258f73debec91f1863044b6f7819bbcfdd039cafde4dfda63e017099bdace70a9935b496062adb8785c615be557bb19c707cda10b8bc500f417e49316c55bb1e75e1343fb06a23de0959bb044df423f4b69d718d90726c9285861adae6328ef0b8ee86a89c5cb8bdfab5e51043e443e7b46e067165b636b44289b4abf8bc2c5444d4e77a58855df48385745e1b211c8c21dab5012d6d9730f22, 0xc9e2fcd81af2e27f8befaa836fdfefd07c1115b0a8d6df4c8874de5662a9a0ff7cc7a51d37d585d1ecde3f4a781df112ffad807544a00cf8fb35274115f0cf74c61a085754aae6994dabc92c02e64b3a4e6242a3e11a9fe0b716d5b715652c95e8e2c7315cdc09881ad391e653ad6f063153d7818fa23b3658d7e584fc2a746e0831ff21729fececfa9a1035f4540583, 0xd15d4728713d1230f6a09576c45c024ba752596818a2dc4a1c48f4c43492ccaedce882e7a8335408ce38303e466ab449fe50330264, 0x1946704a47792e97ced2e4659fdfa6fca82d9327fce9b9a528d8b69b4ccc28f6a63f8d3d567a01173bf1c2eb1e1e8983aa399a6905610b10aae6b02c3, 0xe7f66343babbc68587c870e595d3e06e59864428223f98630a08d2e3f43b13a856a9659ca38f0cc8642a573f5f0ff4a097afdce7299c11a444d1f71f084e6c6dbcff18c840764062a08b9ce2bcf7d9d983966336080e1fcd849f3ebc06993c59525432859819e3b44c076607f2b92b4534c0406e2682a369dcefe02e314f9c698e2d1ab54d8a950603, 0x1a51efd2fd4ca6af217341c0b8d215388c40e0479d3f9633fef08b9847a04277e945212a048cc5800b44c695ca8085d3edd3803b0fe353ddfc3e08c6a09a8763d300646834dac251445a7d00805934f16b5f9ef1100ef05ab578ebabe0ccc801d82e9bcb0c63ce4dd2a2df1f3dd706c95de9dffff3a950f0acf7901d57ce8f43c7bcdb130a3063dc29768352e1a97a82490e6629144b504b370d01d505794a538c688dc254842b09b1c4877b7ab245ea7f7a06c888b86de2c28fb8c57f31240ffa7f1764a37165429e35099c28fbbf9990bbce191e64e7c5edbb0a907223d686117e30a22, 0x26da1be2e5fba88ed01b6d293812b12d3474a720e9887c302ccc659a98a7e08b8ae654e696a6d08c4ff7e96352fe051d1b4ee3e3d4d7abf0c5062874d7706a854c69a4e388f55c443c8a35e7200a28d1d64279b64c5c89ba5fa9b82054d0d0e099b792c44ddd5ef7e0ec6a4d610c294640b098b29f1d624187d9cb8ad6ae5e16caab92856529c5fc020ceac74a99b67c86355537af3c096d483ee3ba5c43572b9f535d9258e230cf95b7f87901f3a41a4b793f55c515051f92e46b8f532e34e7708ddee4a1812f32fdf7b3d188a3b862a51c95302e9a81970564439a93330dae0aeadde79f54e13a01fb69a91793a814bee79b56f778330c9fb3948c1807835a70adb7c2aa0a8577fd70ab095e61261a4c526c1a9e62f2692a8ab686b554582918335491cd9477d878f0b0cd0fa07d429d6032fab75f3d3a0d6a36905231e6e6a112cc5bc8a3015aa04e50c7394514a0467766b329fb449c34b85b56a15f72735f19134d5786993b9fc0d5065369126cfd07a02148c70fd54b9042dda42cccd7bc36645c357c34ace9890861bb7ea22104fa2c7604940a027ff82dafd85e1a6237e20513ffcb83cd8e9a1ba5e6f7dcb0d94f8ef12371381, 0x31576cbb82c0095778078d491652aad7912731de5359dcfa1fa5ba28727b8a4ae62705276d246ba5901e0561bc57a81afbd75e5e19a8daf8f465190ce8329cb7549a1a9f23362f2e7d9e370803bfb3cc5797d91bbe57e5e2cc3690abd3103305d73cbbb4d98d9e024d018285a89bf2d7fdd87169cebf01457743baf0ae63ed3e07e888071116c30683, 0xc669351db276c30e75ff5658f2f90796328ded07b919e3ad480f9ace3952cd217510d5f2ded807f4264b1a59770b2ff1ea2d4716197039875f6f19fb8ce10889ce03ae7141273acb8f87d806ea0fa8fe31cd891ff59a9f82af56486f46be32480d4ce4c9ebe258f5b1cb612dbe3096714e3b70382805eb26b6809b50668e722abba71c018670ba8bc87d69c8fc2259bcfb104903df7e6c29005c284568252f346f65fe266fd20ae518e357a5ffe0ac3cea91b82a6fc2c455afc1f53969b8a14782c03a752f63e7f342e071130902, 0x1b1b5b586b4ce9b0e91b0d62917559de6d844c2b989d2d3dc3fb5d8f21280f99cc10bc76b16d756c03b409d08ee77156bc7ff4b30264, 0x253016fd7856e0f76757e83c0ebe998c3e8779ac53bcb573508897a262557822e0ea1c4c502512a69e50ec8337b1a67b54f2750f8509034b29633ce1b480b610594a2f6e8ee57156e93c32823728dffa856f62eb56a83d3a1fea2f8e9b43f6a696a71928bb2378267a5b999094b8d8c11598276a76a00faab82d1b055f63d8dbf311b52ca2eb7cd365f931d6ca514ac2e1cc3f59e01452675340e8a94be83c5d329b02d58c9f4a968260dfb5cc42a6242a4f563381eeaeccef8626c9b2a51deb4231425027f7dbb770c335bc3c1e8b09c3, 0xf93edc4e7761c2c8bf99d3860a60d3ad255a883980bab19d933ec738f94711a526d23d5af34e24b085210c8b7c1b9ef9dfc3ed02ad9cdd8828258fab252f0c4cc71a5e83172cbd1e832e461d9de2c3ba4afa024303a4, 0x76126e4990fe851c1952b430966725bf22b64daac13281cfa915d0b21cfbbae27f3929230165, 0x27fe36f341529c74163c35ae0822cf56461fdf6912bf76484b7ff14641557aca7d3a840153f826e8e3fc09af40ae210d7ad27b622499de6600a4793f8dccaa39e9d00d037bf2890ae6c93e6184a6efd76c225bb29ec7a296faa585a7bce33674912020304a4, 0x207054596be7eb7c74594d6544008246aa489652593f8ebab1e7cba601e89b6d797696228cad1ce6ba97fd4f42a94e7a2e5ac45a1c9ed1b710c7038cdc04a41d7073f0142453022c5a191e27d714b3c8950501c326cf183fd6c6c9f6aa7ed1e7ae7f98003f73de15e0b7587945d2e93a3b7e5404c15f324e0e21e820ee40d0734d4989deb8983a36a366555d6265408e498231f9d2f4ec894fa12ed745d91b153d539382a2180e639b3ca9db77c7d859dce570d8e1e0c61e60dcd3e757f8e3fe15d9df6fc432915a157c5cf46b43fa39de94e99aec804612563d2396ac36c3bccbb6b0863, 0x916f530b97556bd16a029dad579cbeca0d0d12471b81251fdcc8f409d8229a917c132bcfe391c9ddb1d792fb4e55fe13d3a14630285, 0x2badf06c87d99049a813ee7c02cdcdcb5220550e9a41e672bf299e5308b935b2406cf1fee220d504e0bcc9964c62fc9f324b5b576ec0f93bc5a663e13339a370558fba44ec776dc055deb7180a12a08b56c86bb6b6577f3bfd45071dd5c49a3d8f9de7f0bc8817d3895978b68a7286b1a3e8168d35ecd7edac624c9b67e1d0d4e28762dfae1fcc00b10d5f6c11eec0be278cd5d1041c5cce54fcc26d248f8404c85df27cc49931058c66e088e3fbbcbd7239d9b6e6d11cfc9a383bdd112934c0fceb466fee7825c1f939f0a22fc09bef709c1, 0x2caf7442c4ed87ef5076ba6e903a3220c85dab8b8bc97ac8c238388d6a75220724147046b73294bcf276f426aca6ff5bab0667ba59a4652184d3c8bf2eec68b6e90b166257cbe5b10ac2ad6a7b595fcdf5b877106b1e3bb9bfd0d0aeb93ea17d97475d94ae96ba655641996e892e304c3, 0xcc2e6e650079f0167e41e330711aa26b3e6fb01916b63596cb6e88214b4e7eb19a9a2b457b7a684f73ff071d83ce968ed03a752bd1f72674ca8e93d2f64d56a98a5c3a29d3a4e8355d4d34535c5049fc84f89ac67517b0423, 0x55a96f8ab7d7f95930f54ab19546cb82a6b48c50bae6dbfa46d7048a4e8fe99821fff15ca024d7bf9025118fcb3589061ffec6d8571805097860fc00e7b75317498280d0449eb3831dc785d368d80db65e54da5b2a269ec4eb2e7da217d630a379d6d46749f2fec65ad89cea74848cb9e3fb95df5e47ee09b883e305e4, 0x2738924a7832f83f0cf78c2aff19ae7b72a84becb7391c356d029e0681729f6ce44c279be930cd401a4, 0x6e1248bbec38eb03d56c2e9b6a4ecfc517494971840ec61da34016a814a3f0e2400141611b73a7a35f567c5fe700f0bedad81936240243, 0x3a17ef361153ea9e5525d459e3eaaff2ecf91f20549b3c1f20b60622150bab2bbf5587713d7125787dd1adcafd04fca1cbb3e91a3cd83b18280e0688fea51caafdd1629be832e1b82ccc10b8a8b49c384a3bc7c676d9af0e35f23114974a897d03a34d5ba4c0c7f188fec381a670bbf7849d10ac2d8b79a37d4bcd146af10b622218c8144185b5d0661ffe4385c5bd398d58725ef4e04bc78fed528710313765acdfc8d96435b1a52ab30383ed40d7b608e96e51a5b3ee55355298839551556118f6bf9b314785c49927cc50200bfdd47f5fca4e5bdd45ab86b7a53a6f26021dad6f88da577797e23d7828a3c5ff9a016083c28d7729500db07eff00c2cba821f2964a127d0e138a33e6a1e021a1cb8c4fbf106de437f27286aea0ad67c8d3e053b18d8fdf1666cb893201b9ed55952feb0dfce450773761359a91372b1cc80ec6e1734395b188aca721a5520c3de1395db50de77c2fcf9f78a56d6677cabc114f3b0234fda667e67c469ebf6dfb43f17db71141, 0x6c66072920f154f109b1d596e62298459027f332fbdc5128880491a3a6267dde191ecc49971a54d1de21b17ba8304031b96b4f4e482d5c9b301fbc8def3e441d8d0223a8f7fa553569efba28ffe32255bf95f69ca097b6dcfc11e6130f3376ceb19d4705dfa624f594056b8d936b98751671442aa25a79908822d5254cbd2ebe61bde276f7e7b9e77281db8adabca18c30e89c53c19bafd62293ff9b1f8c315c37a175dafab652ae6c08f46bf6869effb3b355a376ba613c1495b65594f494fc34163933cd993fea792e8fbb425cb4a7da6df59832760cf594823beca9d738cab7e536858a0b3aa5654f027da1e4e31e89ca97da666a8fcf13cc313126a18eff5fd80d79da9ddd95fb2da6f37cd43ff71e61c29369584d9f991a788191bdc03c03fde8655b98641360f800acc62bc755ef79b8b7069d2c128919487bc4dc12a49044284dbe79087e8dd919d1d77a3b0297c11a2511a118db2b67331c365009ec15c247c9d53d8a99b815b5a5a12dca818f3cb57f9d28346a3de59272854fb5e3e5b643f8f81a1ac261c0248372e11330e82, 0x27bea2fb4f08810ffc48b7b302f2da9b8f298b6fb2c809c057217dd8495b31d6f6556e05630185, 0x37bd4606f8411dd6b7a68aad12dcedd8420c7f6e974ef94f79ed09291b29e5e1391a613b287386ac623fbab63bc127fcc7308d20e303932141e2ac986161ed07d723c458549e6e832b3eb036fed47e79497e9a23afb4db147cef24f9aa0af04d3be9f000d572d75f90a7239effa62d77fb9f296600d00cfda4df2a62c3115c84a07ecd31b2e7d3855c7eb6a8b7ba60c8e4a9930492d30643, 0x1b35a4e8a49f760195ddda6ee277136c23471f29e29a3166a7691440f62d615b8b68fe53c78bd025024a59e98e6b55e4eafd38f8691f5bd66e6b509036c594e8c8ec096da56005edf37f1694bd85b502759908ff4412d9f6c03ca9744f5900433a578072cafaf85f9a8f30955be4ba52d9bb9c5e88d1f20eabdf539864baa5f0c775516e38d95a5ebfc733e390c3b809eaae7d7693f65e7690ec309f5a8959c14e100c560c14a2f730f0866051fb5a293fe3ffbef71ad89d865d7a39740823, 0x2eaefcba19b04764fdd5b2bc5696c10d1f1fdf5fc1ba6563b71512cbc70d23d2cd7e2c26ed7e5fd20c6e01a4f97a98f04a586458fc2af54f2c6a0b3f70f7764fa7b5a7fe0ea3ac9f908983765250e30382, 0x147376df7a558065bd27a2b4be3c80438a8fe1a7e8da2e2800e02db70d5e808d0768a02630316602dfe9ee1f7ef6ad005267edc19684e0dd5e1ed9656ff2f3dcacc6cb01dc719121453f0fc3979a9d7ad001d470c8eefa1401a8acaf3a4ad7503639188ce304a4, 0xe1e2a6ef22e965fc1f55fd1123843b1bafa36f22fd04f373b8e2969da51105d35f1b226c9990132de22f8fa3af657782291f698367b7bd90081e0f7a91d71d220f46862639bbb4164c99f558452cf4c01ab11d3c53a0da4e39b03e3, 0x1541e5273773de37bc8de98729493a1d122fefe1004f68a1048f0206cf167f4ecf3d94c8bef2a6860a896eca93616fcc428ce7c1acdc27f929c0492c76b70db9d0bd087c8ec234d82c8a67aa004189ef6e4d717ab1f27ecd2ee7e8ee937b02705d8ecd5b89a3d781118b755c14ab59785bd42905fd1abec0066fdf701d751f864363f9d79a21252f6a7ce73c7bc06eedf506290ad12581697da870584, 0x836e59bbcc3efdfc98ae61e3d469c8825b03f424ba9b7558fa45a2b7eb113efe08b885f6ff9f305bff8d490342f49a3575d6f40e01685374acee0837c3390d7f2f9b3ae29be2e7aa06caa321c2e66192049dbc45fa71097b93167cdd23e226b5bdb96d51b724f54d50bf9060e61a34a2d9ec3fa697478d653416b6226da7544f4911234f05db5ce2ae0f1d88011073b05c3, 0x3812dfad4e6973691b7e9bc3a12acfe26948974e4819ac0fa117b9a5324a1be172a2b81db500e6dd0733e7627227bf05b941d28f74c20ad7548caf26651020d4279cee1f328ed6536113ee1b9e939d5b34617df43085e1c0bdf9c20ec664aba6382328d7d5e33ee9850c499a9c00f72af14077ed36f1dac10c895313a04c80b1d29deaf674d5e56cc610c123151f83ebc4e3d7d774a14890c040cb4eb805ecba33048f6f8f34fe7d63dcfbfcfd8e105f0788781183645bda26a32cbeec9f19bd26242c013558cb9e7231b3b7d93c29eb1c425e8b6edf74638f5ade2489728c380b7a1b58008b82aa87e8b23ea109b466ba08d6aa51314323c93b63b730ac7e51ffdbe18b7a08ed0b4e8145c51f46b1ab70668dffc5e850ae5abe9ee7ed4e7c27084bf955f4a93ddae9a2748dc7b1553ce520e6fbfc08ca5f988abda5b3ae50df0c02, 0x2c6a0c05e6a47342d3a6f359664623965fe30a1bf08faf7d51c79c771d444393a2034e6c301a5, 0x63602e8b8538b367f35a1d7388375840098d3ead2c0c6e4ee65719420fa4ebd301b668c30185, 0x37004185c2fe4729f1b5acb0316bcfa221a32353cac40ed1f74653bf2fd808fd50c20b779446d36791a63590ad4deabea53206da58030284, 0x230159689d712a062ecd7550c9ecc5726f2465ad75cb64817a460ef8aa906a770c1132e71a6840e98040185, 0x2a1c4d14e6996e5a9555120b4e7b953b64d8c733dd991e6f95733c308973d07da4de7e949086032182c60700a4afbb9e56a5183d537f95a28569110c93acfc05f62e44d400a1277d0b28cc3c67b8f6dbf1a4030462, 0x2d0248a73ec1fd6c90976afd0d1d081c29688c889dc9d3def4cd9f517ce79a33d03807114db4800f2fc6e2989a0a90af1fffe1d9018de1498c3cc5384ef39bbc2205994d44b8c467b55803829f46db0298562a356249376cb2281433dba35d1a1a2ed5f28d1ebd27aa4d65a4d812b3e5e48dd930583, 0x3693d6d997f2e0cec5d9058972e4e05e98e7c3a87831a3319cfa45be84bccdc342abc18b11d2481b08a6230205, 0xf05328c878a5d5f736bccd6bc58224b8eeffd9fa59c068c3c45db4183a7e0187ee4a7438c64c9d3541a230205, 0x2875ca83bf7ef644309f673c7d8cc0651ffce9e1d11bd45d2f9e41a303a5eccd9e45e3c95d84da44702427be478f835807ccde770cb10e514ffcce8f360714829dd772c0353b0eaf55ed0359693bc52cc70547adc0a3448bfc04eb6d163353c3ce9092c367a49baa94abaf830503, 0x6dd0fb6e045e0a9345f8441bdbb714dbc71c628531fe5733f6f92490b3989d15bd059cae94a3bc1ca6b89245bff73935ad7bb2d1923cf94217750a139370f71c7fe3e1bf951acc485086cea8292765aed3944532bcf875006304c2, 0x2d93ffe34a7576bdda7a05776e7b06e608356a720a13a492b883664d79990402221203cd4ef349ce46b2fd89e4abf279be34e139090aafc5bd8c7339233abb10b4a4d70d3c6afe5c5e6de19f0ac77110ac92da4f99c2e6101052611524cd304a4, 0x2fe67b14f94f28001b8c02e68dfcb3c6d003f2bcf6b1bb184298ba04eea3df61d6379cdbd0d5a3fb0aea1afd88e41007e8ec9dcbb9e7b519a06533f5e6cc63935919153ef58e7016a085cf8f35d12db96807dbdc292b779c3b2ef13490e0ac598a774e856fe8b9aefca6cf7d7e4036a30524, 0x15082a198605f25e38e067cc9e975319dc0fd216eae386d57e5795954b0162, 0xf16d30fb92868c8937d3e458dbf3d4a7d4ef6e1d57351aa91ef5ace2cfd821f59ab26def5734b877e16fecf2198a571f7cc2b6157736c5f3bcc66bcabd578be6d87cf9e9d6a27bc2cfd9bc7c220963b1fd2ebc62a912066cb4f6d20d720b0dc2ea855bd7154cde5208839ed134430503, 0x658e876d3073a2b9b311193b117a72c86e9ef26f2e0f694ec45aec023cb2bbff6a1705ddb28a5ebc24f3d5cc01830231cb7840ee7ffe441249fdb2ed5cea2ff6e9ad0345df22f0d405bf2bfceed3a85fa09650fe73b932cbc457e1850f95cce1df8758c3f96d98030562, 0x5170030a47867031c349004e183391eb7ac613d61eb99ff72eb61ae3c30fbaf2bd256965265beb93006de180220e4604d2fac98dcf2f610ac1d9525a086fa5207c8de4745721d487d8d0a6fe875e4f3edcc7e471e8d4db4a95d76d5f3b0503, 0xc2db2d41aa5490ff295e9d6490cd82476f0e77efe942f12d754d40678040ecb1c7d3a8c51da8e336a38e8d6ed856dbb576e02670d621e443786f26a1c740c67ae461973ec0f3f73179c6db250fca8f271fd8cfc2b98266a6c0a9954419153e6b32493a64b6750d3d819319b4dcb71b55650058b645aac9eec5f03f4bc0343be3cda3cccf0e2c026f4c966c29ebe7ea5169116460b88e5be80e6cd474d58de7bb2be1ab5d076112c235979e256c368989a97011ce039ad545ce74fac19a2a1341845bb00e8261fec2fba1f24a96766fe8258cc8f5ffa1cc3f64708c3, 0x3e620807ff87cb34f4f39cf334dd1a41bc72c4f47cb39512324dbf2295a0e83fbbca9234f7a0541022b3a259dfe830b2071fd4960912f9ef0dcfe3b32294defceefe4c06147adef6571dcace96a09dcd49b10b9b0709512b24efeb6d047800046237667e9519a6569f0241cc2e03feb315ebaef92fac85dedd8f08941a78b4bc232ca49ad2dd066d41171e3bcb9b42ff72544779025881dfaa94c4214b1410166b29751dfeb09e319a890850e13613878c06d0f8ae8445265b56821b7173669591da52c9c4ee88b58703123a6b4acb84524ccccd049cfa57cc4a364cce597066fab3ed3175a94be5dadff7c8828be01928293eee4a7530d7a9dad67c4ad1a0d4fdc779143b8f8f2930ba2, 0x1215d038afdd576c111b4b589cd5226e0c969a0a64502ef4fb8785a9ab7a65ea8447a2129a6b3aebd6f0354a00d673f0c300a0cfe6005e74e60afee3f26184dccf119ca3890c45aa62e53b4eeca6a56413db34902079d6e1edf3f0493230424, 0x165ad1e21bbaae777c037d5d403c3b79a9ee9f44c339f54971be9cff3a75b121e33a027962fd763ef383148a632e4ca4b2816a5e1483285f1d9574cebc025ef10921af7ccb406e0c41702c5a49a94e2c85c356511587ec3a11fd153c943cb109097e07304c3, 0xb791e1cf65feeee8ca8868d28bc0da6f3ab1f6f13bc81f5dde4e167b1dc263a0f171a029420fe236b01e3, 0x344ca43c6a3dffb7ec6864e31c14915eed40ff4ee583e5aa29dc5bc8f4862c7819e3960af5f57417e0ebb6073fec54cf92cf3da07dd1f3458c6163361f77ce518cbc58db78d2b48a0cc692c5b533d49ece13a8e0532d3cd168a6da21ee9835ffbe2e540ff2195c43b3730404, 0x61602d9e3f1efa533911b52e8a4df68446f250b386f485c1844b95f392345568183b63984d84aab517011c42f430206, 0xdda953718349aa03eac07860f1b1223de2139ec162d88ae9f450edb19c2e0183ee81d3171a3c92f48126825372dbf367f34189c90b6613d4d1c2cbd5d669fafb80b1c96b13748b14ae47ebd7c379dee8b71ff3e549f04bb448a9847320634e3ac5306ca87467b8b2796e752cbca934fbfb17b19d6083a64a9931444c6770f80bb48d0a66d4737cd0f2a208854c85f0affe3407c6ef69a92780a8dab56a94555659d20b6550439c7aa6655a907cb6509693a0847be73e5711d87de4867711fd1d3d06eed4fb4b30d501acc961adda8b5790cb249bc868bc84c90be624b8ecc352cf6ea16f21989d298c6e22f691a775842c8de4d2d0ba9c77bd0437827aae28105604e0162b16bd3f7fd45b8f1675a4228083cbfcab49a3b9369f741d269679cb30bc2, 0x1d5d3200e632d28fc53f8a3797b7781d243fafbf52f3dbca5d8ad9e5ab627e528da0c3986bba80d9c8365e5fa63c3bb520415eadcb04c76f9fb17a21bf79976043042d852469da6cf8ec40e4c5442041e8ea2bf9a96f5df01a000f4479eda9d04787ee4b9b4e37b01bee7173309a608e82a30523, 0x94efdc5d67e32e56c50812283955f01fc4a060d1c0fa8989bb8a1fd04915da20ae7e2496332469e379598f0a30b8685e4b8058e42d465f3db72ef872bc157795dd56955a834fbedae98af32a9b2eda35b8b0e469b0d4a6ac3864b4cc97adf04e2bac9de34299143aaac30543, 0x4c780187f4c547ab999e57f16cebca0a89b17cfbaebd591a78bc3baf926af7dcb841d5683d297976693e77d1edb9105c0e2267e91c12d0b7748330891848fe74e25aad80c2f3aaad9710e1db331441d01e13f19a4f0647bca1b7d40c782d9f6abfafb274b04c3, 0x159cc2cf1abac10277f1043a0f8335257f95b19b1a834187ecafb7543fddd425e3e9fea67761b2f0f76a9af5e61b0fcfab0e1e44537280264aecdc336c8d11b22dce90732c52f8bad1a16baa0f29e476d0935daccfd6fb8435c8533e27da253f045f9556a38bfc7e4de8b12966f8db05a3, 0xfe3616660203620741204ea8f891f4d04ba7af4435dc5a05620db24454cad1e28320c9bc0f51678463c83bde32abb925bef073750defaea1dac992fef83e295cbb30bb0eb26d9be2dd8b2562eb4f60042712e900e6509b0a6b00ed4bd4438ed953ed35f442972d74ab12f4b52fdc63f104c06fb243910f84adfda48824e8cda84ecebe5ab14f7bbf8bdf8614f208228eded0c5add050eef8f934318f960deac0e69246728d8c5354b0eec56cf9c5e6f4950015919f6010a17307a3, 0x6de96e787dbc246191e27eb708af85a724f5101152344d9f4b438d907507479aa19347038400bedba0c9d28c4f75a5160411597782f4a8864c97afb1cffdc6be2a15187abf55cd7ad0dd8b0d3895f93da04fa5f085d344b6a73bb8cf705b14eaa9ad23669d276ece3c9300d143a48c89bdd2d17898754cfc5f4d3235a37eef19ea4a48d08166f296729728a20626b6589d622a8637e51478bfe5b3c8119be372488a6822b8621dbe9c579a99853a1b5834c230783, 0xc120e2a26131f98f65d5186cc726e3ad1f48fe64746bd7c5f4c1f54748eafa5536229f65e4e83ff102bc4b133775fa5dfbce18ff62f531ddc6f4f14de1defa3344f71da4f9c15b81fc4be46cd46f4a9110018962b5be96a4cc26979b4e4ff5492012b60934bd0bec43915bbacb68266c69a1f34b8e8e09eb2180c855650630543, 0xa1b842e3fdfb88b0650cf04df4fe039ab8e194ce7bcc5086387320b9e605dabbc8473325b50f674d51e2cb546cced0b815ad4c0523c91f47100d1dc6a29d755fd2ef5e2aee7391b25050eebb795f4b03c3, 0x8937aeafbc47eba192d001e44841c2f4b6e96ab8a4268c7efe084a115f8217cd38d3236076e74dfa0cc556e530d10f64a19761a7fd916271e34a0e011c0050f4184416648d054d82395861146619049d74be8ace10bdfedee28f37d50c47cf81019884e09757010662b677360f0674f7ea549eae66384db05c3, 0x153c120d15f12f7f22ea4791ad34731357f3b22fc8b2ccd364514abbeb96bb6ea8acb0121a53a3c192f02160ea0e04f3b188f7af3a17f592630f931c0aa6d01d38b3095144236311c01d20f55303a4, 0x5d80320653d89cdeaf79b4465e892b3902090388e59f4465554df73cfcfe1454ddd6a840a4a44f14628f7bab504ba6617a581bd4549c9d3b146d5bfbed5d2508ca50847f57e41554222934a250539217e45e0047d10e193088c9abbb0463, 0x1a8d69d1cc8f03440918fd91fb847214d54f677ca7229b6b94bda5f5c05d254a744a73848d471897e199e1582fa04e75432f9bfaeac3a82f19b7e6b5878eebe29f31decd4756755004c653028a5c1971565d653d65ac3093d40404, 0x134191ba27b9ebc995334ef65f47adbc9753cbf08e5c83bf7165e683e9d4721d900ade9667d299c608611110e7a82b1dbf53316778f9283e3024040ca93fc662b39fc027de9a7da177b715d00b2e05ab3b1b74f63c97e6e47813254f159166a19ea61883c62c638577589d7c98dbb527d254bb55d82acd544739fce16824b42a357c290fe9abe29bf3e77c1419ffd1c86663d59ce3b83c949f52a6f5eb3ef6e26e65743f312892d9cac2a71b457611a10621d60727c1fb6d7deb1ce4ae720a29a2ff3f8d34656cd19c786300ce763de4381c14e4eae783be4ecbcaa8a5cdf356b1bcd9dc5585995b589221bd7e43426d9fdd8322b7a074badb6260016b06d1f7991fbe2fee654abf1602aec9d32d3c35cbc882be3d9cfb6748fc22c9298971da3b9cff8dbddc1afde60cb0efb5e4457d50b27b99474e92655fb2c21fd0f7bed2dfa30ca2, 0x1195c055cab51785e6a6ec79071b5c7e2c7a482ce328a68b41a6f4c5b0162, 0x1251cb2968762403d673d17c3662048bf51a8a8ab8f4acb1845db725a63950b4aa071973242866240cb615666b26ed30244, 0x20fa9a3e07b3a02014d138e33f440a7101992a3da09d5fc9dbeba7d3675c5f9314857982d01c3, 0x1d407d30afb247a3e0137b2858a55f16c61438106a97cb60ae56e2ec14819ec4dba0bcaacb1f3d97e211f61379e6e05348cd7840245, 0x1b7516f4d302587827a0527c4a02346df83baecb2901a258bbe45bbab6cdedb1b2d70f40e9c27b9464f479dad5f7570739e98e6e4e506912c90f77136ff7b02731ba7883724bfe4ae2eb4f3842b52058934c263452e5494e89cfd822b692ea58669652f6119b530464, 0x17fff20bb123c4aca945fb9cb445f64ba20ec3e8678d9fa820cdf5a30997e21aa1fe7657fc27098105a2b704b95d2967b3acc4de1591a628049c3682e50fd204479d016fb437e7ae23bffa809671fdbd54a357f6e4ead3a11350c6452fdbe09f5e12a5c753d505c00d9a9419767304a4, 0x5295cd5d5245cd7ef870e2e34fc639241387fb9630ba7502e2a48eecc3991f5ba415d62149d08de26437232695dd7e32966f365b06452e5650b5111592247c76cebbf53b5bd01637748e7af9399f28a0e6abcdb25f35a637d1d04e66345be72ec05b8b40d50f098068a3a729ac10c07efffb2889bcaf95ef76193510045b496dac778149d5173246a06b49250d0b62e0f77a1441c5a873e6aba0455db97b64d80eae2a4fbe608f05488c4f387f18a7825f86c3167af94f6fc75989938e45a325c5c3b85f546fac8b2fc8398a70f3c05aa844985445132401e125bc8daad717ee22735663c5965a4a831eb9fc924ac169ee4acf8c32e86c207a854876ded24e583b78c1907b830f54d14c14aa72030ae2, 0xdd944463f966cf71ecd570c64ba03bfc6cfbdb4197b2fd78a6567a7ca48a55bb6748fa63aa7861d55b448eca18883feb0263, 0xc17aaedc019870492d12899feb8183ca5a8c45e264371160fa50612560e297e1743325a6065c0ba1423c4aedddfe2b266f45f5e6b513d25cf28115c6f3a439a502a4, 0xe2135cbadf178602559415d3d5d38818054979d074d49b8ebe123c5c6103b860f37842a03bcdb9d41a73e0d8db9466b032dc0cb44a169f0d86c6a2c9d5980e5de19c9962312ad02a0a28aaf74d43f55beb96bdb27377771f7fafe3966d6fdda13e3f3fe00644194831e2facab3824f0981cdd82942ff12deae7e6a80ded468edf9d488ac507c92e8cc1ade3d092a917a872d0a73268f80915ef949cfdb8ee7656a2a4cd275383b1f5bfdfc562b148e009e48c56660c13d8cb31144b4b1948aa207362bde1cabeca1acb0943, 0x36283a5d0531f26413dcadaaf91685492955915c4da8fbed544e4f6f94c48207db50e302df100904e739ef5ba6af3676918ee9fc8dee7b793727a3feb27c660dc8c6a615d46cc0c2aa1bf68695893e731a851f6edab649a0fe7b9f22df20bd0e9b2d8486c2e672dec970b93e109c3cfadb671c417fe75866e2c3b85aa8eeb25bc8c1b911db76b63a0c1b06c3, 0x3b6894fa7f64606147ae93781e8b65c7baae8a78c9883fd7fa1b2b07ef7607fbb8c9279ccfab77dba334522a65039a9dae757a9d1955a2b4f929dc7a856c6555ca255755ff6bf8f446f8d7c36b507e1a4d2a4f7e6140c3671ab8b472a5c2ddc167c07e149097bb836f06c9bd8d70bf5c3c4bb368e7d3eca54c011ccfab14912c194b9f2261a76d3c66425a2fd3e253715aea656849cc62fb62e22292ca5dde0621dec0c5c3daafdf73fbb6c1b5e3b5f3ae8d20fd95eb0b888269f91f2561aa1795b0683, 0x3b5462d15f98837ff0253c64505911f1ded67a576219b76da5997e0786939aa6bf9b2a3e17c9fcee1b32a376a46b5b55c7e3cb5b07c2d9c86b915077e8e6f5b552246a641012aa30363, 0x5f85f034cc4c45df1eb929275c8929b0111df3a555f453d68e8002851493fe8d2b4fd6735a356b4020350f5f642d3cdb5b81c54a8a72ed50be08ebb3953ba9346174cdeaabbd9f8337a7b9ef5e854817b9cacd0b103bbfdf874a330502, 0x4b136d039f57e48ca775b69c6635682e27614dd66ecc5552c7c983bdf86670cc0d6dfd67e748c02c38099e04157e533ae6d9a0cc41bf7372beeb3237605491a4cd519726a3a2ca953fe55c301efc13abd9cee375e2689affcfc30b0423, 0x2db3b79a0bcb2d9c61a5b8f897614c80e42967d0a29049eedabf2f0999eca12d184a9f4fc10180aac29ce0899ca27b68511bfea61d7e76f2102dc84aa7e064d81b3fe10dfa452d3d34ac0c68b5ec03a59ef5b1b4c187d253989d983e24879ba0a803e4b49a1d30523, 0x2daaf837c9a6b26e0bde272fac9369f3fa7eb72062239e9ba0ea61f1e7b7f7a63b47f2fa0e7e6fd9f3bab6593105891f084dbd5323c7302c3, 0x14cf87e546fe03cf2346096201645173278ac062670096a09ba33ce2123e02e9eeb407556d3b822c6dca9e34f539a0954eb3b4a1cd4702d3ade38f0d990db5a7f33b6193b6c1728347b3799cb580e60658f1f918261e2b8f915d2a5c68f9d85cc9405acc8fc1258043c33ca14d8ff81e8f226e8987a00a89e8667f50f7b43ab5f84da3efdcec61aa797e01f53fef306a4, 0x403fee39402413a14fe9a0a43eb912af9986b5659964e2992e509dc6ebe67954f2588e116ce4d3d9b4d05ba248e3ee2247052fdc95eab60ef31e9888fed1056df157b384d2878dc3ebb0b643c0fa157da9f6bea029e1fce65fdce07ea6cb822ce0480f7ea8ac24f40f304c4]

theorem t15 (a c : ℕ) (h : segR Tb 15 5 L15 g15 a c = true) : Rng (NoCfg 15 5) L15 a (a + c) :=
  segR_sound (by norm_num) (by norm_num) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def g16 : List ℕ := [0xa4dbfda6370fb34227e266e6109d22e2e352252ea2603094c834911d02050127, 0x3bf8a032a5a58f57593e1ebceeb769f99a6841664dcb4f86c043bfd65dfec7eb8e657c9a40184, 0x2ce97da32bd0ddcd9ec57b8d2a118ee6889293a4874266045f3899212b257e7b4b4250f0170cce0272d595f273293917c936b168d9696d2afe53222ca13651d8670eb885ad6c5688e484e903c634f48ac24cf0c596021d73cec5389e40bb243b724cf6a42c044b1e45392457cdf514df83a362e2020a9ad85d8c49032bd030e2da82aca07f6873037d793df04fc0429bda88bd67ee0dce062c90812a00ac40f78fbcd77322e80004f8086aaf809a057d22efc783501972eb6bc73eed99dba5d6c909ca990a563fd4c02cecb51cba197f040087e2dd45abc86993fe874fc23e9c7ab1e3d6caa80ee15daf5cdb057b0ac7d385ce1968619d33010d52c1b876821e507d4a21a099c048c4c266ff8d384cdcf7bf1776812929022b8e6df949c6d19ac79e326c3ee11373d25ce8f2628b319794aac8551fbfb186d7408941ad2db2258ee4154cafb9031cf57c66eaa47f4109f8a0f007f0c81, 0x646c449156e3b6731043451440ee5cec5ba8fdcefee50e76fae213c8669c123c0fe896eca15b5169097bcbfba130243, 0x4b2ffa96f320cc6c1bc93fbc85c5be40a1daf89122966e13b1eaebb451a8e59e669f93ea54c336f32f8df24f62f7a5a29f54b7cd3c5d0e81292ea2e733cb21f2c0891bba2a43892f04e0bb31cf11e343522bd98e2fece130483, 0x13ad16352cb56231495453fafe6ae58cd860d56b2cec49e42933e17287da8169306d4bc9c4fbb4239b3be28f831555b4cd53cec43947d4b64627b89d23a4f20c03459484931905b57f548d54b6e02cd8d44f4130444, 0x23bad9764061accdd2a29ee6acffd0394b398d51eb1ce14469c7a90e6b12dc8617c68deae47bdfbc380ca2ae48bcbb5fe538e811bd3864790382a0b02f8b9c7328aaedb2b79748b1dc5b5b402b1e230403, 0x83ceb0439707dd41c949687515c6f8d5dd32f1522ea904cf1cf0e5afc0a83f530b5a6b921e4787947617a7316c811be5861ae6a17fe18d13fb47e17a84aaa530cf2662c0cbacdb145487da6ecdc6289c5cd6f618603e3, 0x451e6db662c87ac9e8d7937be9eea3979833effb59478f64a2dc124b579841a1fae6e3e6b360265ec9426e6f12777a92bfa6f869224557087f27d7e2bc8dd2c7d857d0342ba3a35d615e3f51973c56ae7f3c2afc4c5b51a069ec3ecb8ac5ee63a1d4e4338abbb413dadfbdd624619e1b347b1ca8d8dd771535364578d2c1f402c1bf174acc2c151fe1ffab47f66d1bf3cb701417311c331f019db946108cf536cd0070763, 0x2e8dce1de705f6ec784ff2def727fd5688c650a95b750342143f4e5ce333cbfefe767d10f1d2c35c9a63211c5571723aef95237c2cb09f849b0804bece14ef6ad0302c4, 0x41ead9741921b34ed9832d6b0b699e754c3893c8a9a32d98c97dd231beed5b693af3e21392e305ac48de87f7cf8ebc52c67ae69fa590e3006b99c27c56a27d54d5cb65426e106820d3a2d8f4c1f5791c963ea63638df570b03e3, 0x74953ebb1a693445f4e0bee18dba89fffaca4756705aaa944cec98d6673b8321ff67b81182bdcaa23022a5dbeb6fcbbd895fa1c0d35e1a18a3ddf4a5e838c02465cf9683dea10930344, 0x246b2ced1def0dee29eec74898dc3fa19677576f3cc09ac9dfae0e119a8ab5ce75438933720d8ab76484ae4b5defa45e06c6a4a73cac8930f2ac9754e0b0303, 0x594e8d99e1ef062cba6ef1d1e6ef8dcf33cb961b5ce9993c99468bc404f7bd7ffcd4b73746217fd769d7430036f3ef50c65973a795a3e4077f8615bfea6213f7037ba0f3b5fcdb565e59f56da8c3b1ce9e5d96fbbce353415679c30fafb10afb67152cab04a3, 0x2eda34eebb8617daaac4cec66739273d8d3c064001c0ec9e8b1d786ccf857f1c3f113b4a4ef1ebbb60cba03be533a01950eb540b97fcd97f2f545a20808c572ac74c5b60fe1f9c918287ed17e0fe2dd0a68c2168b03e3, 0x76db01e5fa221448e9dd038842e6de012749e821891ed9b2326bf841979e4009f7d5b5a6523f116c1c1df5b42e964e65e335771ad82f8c8a57580af9d353308579c7beed828f2f98a26030ca3984f8eef67234b276654df4eb1f0e0bf574ec768c15d7d29f75131dd61005a517c9079b5304e4, 0x92917a4e7a76b4317a1a813028e61c3bc2355d7a394530d052f3d8d5e2826b60c89b911c8a58682c5e5004c250a282964f45ad110243e9338ccb78779513cb45c9f7a27093bc891f779d9c0f16c71e731efd0a1abae686050d392e9328304c3, 0x32cd32f0ca0dc8e9228c2462456e6b56f0181d69c929db028ec37a80d2c0f17accefb74bc78e068ab80ae4384843aa7c37c5ce4c1b7d25535c3f1dd52096b68abb359fec797084eb12ca97b7580a5fd1083c64d921e03bbfd1ec5a98186bf455a8224f4f466f7304a4, 0xb0f4adfa35c7734c6fbf0d1f0164df070cefb2e150283196b3126465a35d1ed1d227463362eaf760bf31575de41cbe2fa8f11a7cc190c289d4e71194198a763c522029f85ae638bfe80ca1b8ad8ba00bfcac4ec0b9f759bcec95aef04cd11a0b3d95e3ed54a5aae3b16777466cc44641305a3, 0x65396e38ab5bf6d0053c61be69c3c0f983ea04df21112c23b3427ccc14e4a89a46f5cbd98f52595b19720bd9d729d0c94f222aae6b6dd25d95db6dbcdfd58cff64f72d89afaa0e59303a2, 0x8cb49eb73aabf2310b79e7dbaa49392d3bd53cb78a803e07513914b93a59db67fa9d7e0cf247f6d08e2ce709f17de2c68cdf1cf634f1599950081f91a5fcaa3f430362, 0xf84a1e35f12c3981600cf65c8fb18ce67f3bbe146f464c7d54a64c13850a871aaa17f36565000930c4d845509d86713fad8fcbf74dac2c984610342e9d1f77724888803e45e349e8a8303a3, 0x11a0b6131babcb2339f498876a15f05ba697166db717de2dff3e1684b948026b340e9278107d5a56739abafd89781636e029097cf29e89701c52f9b0b0303, 0x66d15ba730360fb2d98d49fc6ba5920b5865bebe6cffed98d1e72f08f1db5f01d4e232e6dc084920bbe4f1604e6e69b78650adb030b436ab60dc1e914fce76536bc3022700a4472b29aebd7173f56a664c9df49070442, 0x2299e3b6acb1896d69ee4022a814c9c25e82212feef486e1f8694d2594b7c288e402f4c9cddb99b18a31d33c5ff0e798582b1a57247bb1dec487da1b98ca2246db99c16821e2962b3fbfd911403c3, 0x2c3bee745190abab4c62ff8676411fa4b25e44926ce506324fde487d1308766bf075ae0546faa0914eedcdee619c4396d4df31911efe9173f76747df59afa65db58075cfdb5df7a5c2e1b03c3, 0x1016af5b53e274e090a98b225245b55f4eee4c47e54c4b24f32df4773d4b45f7754d024d5a53e2ac92d0b4f0476912bf2378703228aec24445414211cb9e441e3fe8ea00a4f6050500806a03e9fef61e2a84c1bb822f94a3e1c3aedf01b0483, 0x153f7c196fa5884f37987ffb0114b17f2e8e6e3c3566c4406539dd89603926647b41c82d3c1d179b15e517168b476181ca794856f0eee38d83be446249dfa4e27c31e0cd5482c897d7b747e3e57896c43a1e762cbdae8b0463, 0xa79bdbeeac43306bf5c93d68316d577c267ac8462b1f9ed6545679c8f2fdee4e87c0e9fdabff56f9f86a4232c6a764e41c315e7a1a8a9f7f9a7fb877b0752561c77054f8738b0383, 0xa71f33f5faea06eceb610a2c9029e3aaf0ecb576435dbe0bdccf88de3fa4b15fce0b599ed98df90459b2e1617f1f64b3aaa55825d347ecb46fed92bcbf9f5894833fe75c20f9dc52eac326626f6ffca1281cf1af6e02c8f7d46151bf49f268c4304a4, 0x1e725b680fff1c35e58b63d974b8805492af2eabf7287b6f8414db9165d28acefd7f5aa68b19c3cb017a18e9ca608beeb0d42e32ae6430e2f4ac0cebcbe5ad550bb91c85d35f8209fd9f1d52324d6b3f245f111a0f87930443, 0xad24ccae7c900bb242352a86aa2a9828d7332633b246c80bedce53e3941f31cb5a49b77f22d40feb911562d6bc735a918ded1bac3b9316f7deb560652d3d94b877f4784613cb6487e49c2574b41ff0753301723ace8d92d3ee06557998aa98989210ee4ca5d622c16ce235b96228d90de311d8930524, 0x1b5914d3b370cc5f67b540a6570ad2dcb244a619b5e7fc1b0e801d7cae5388e0590a4fd29e370d534582915d324e455483688987c74ae0a1d2d5b02519ac6f874877d8501019f978b54cb97076ac2a1fc95cb64630405, 0x2c3b56343e67a30bcbd8b8ab3e3853d28afbbcbc5fdd34d8e58565255b6bbbae7c048e9e11893b9e4a5545fd690ee598591376921721adf204b80607b8bd470062f26fbc6578f9506af2a9a015209ecff70507f2d730404]

theorem t16 (a c : ℕ) (h : segR Tb 16 4 L16 g16 a c = true) : Rng (NoCfg 16 4) L16 a (a + c) :=
  segR_sound (by norm_num) (by norm_num) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
def g17 : List ℕ := [0x3400ce00b4e689c01cb65ba835e4f72d0c9b2ebb00bef548a57c8b562efbed2ec675aa60b6bf3bb1bf5a2e2d7bd7cde5d7b5914da9e9e227b01f7aea2357738c47e34c7efa2a5a61d3a6beaaba7cb07ccbf308f0e8692ea2cd3c6b30403]

theorem t17 (a c : ℕ) (h : segR Tb 17 3 L17 g17 a c = true) : Rng (NoCfg 17 3) L17 a (a + c) :=
  segR_sound (by norm_num) (by norm_num) h

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem all_checked : Cov 15 L15 ∧
    (Cov 15 L15 → Cov 16 L16) ∧
    (Cov 16 L16 → Cov 17 L17) ∧
    (Cov 17 L17 → Cov 18 L18) ∧
    (∀ M ∈ L15, NoCfg 15 5 M) ∧
    (∀ M ∈ L16, NoCfg 16 4 M) ∧
    (∀ M ∈ L17, NoCfg 17 3 M) :=
  ⟨cov_step (by norm_num) (by decide +kernel : L14.length = 371) ((s14 0 39 (by decide +kernel)).trans
    ((s14 39 17 (by decide +kernel)).trans
    ((s14 56 41 (by decide +kernel)).trans
    ((s14 97 40 (by decide +kernel)).trans
    ((s14 137 52 (by decide +kernel)).trans
    ((s14 189 56 (by decide +kernel)).trans
    ((s14 245 50 (by decide +kernel)).trans
    ((s14 295 54 (by decide +kernel)).trans
    ((s14 349 22 (by decide +kernel)))))))))))
    (cov_step (by norm_num) (by decide +kernel : L13.length = 224) ((s13 0 30 (by decide +kernel)).trans
    ((s13 30 24 (by decide +kernel)).trans
    ((s13 54 27 (by decide +kernel)).trans
    ((s13 81 29 (by decide +kernel)).trans
    ((s13 110 43 (by decide +kernel)).trans
    ((s13 153 47 (by decide +kernel)).trans
    ((s13 200 24 (by decide +kernel)))))))))
    (cov_step (by norm_num) (by decide +kernel : L12.length = 106) ((s12 0 25 (by decide +kernel)).trans
    ((s12 25 36 (by decide +kernel)).trans
    ((s12 61 45 (by decide +kernel)))))
    (cov_step (by norm_num) (by decide +kernel : L11.length = 46) ((s11 0 46 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L10.length = 25) ((s10 0 25 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L9.length = 14) ((s9 0 14 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L8.length = 9) ((s8 0 9 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L7.length = 6) ((s7 0 6 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L6.length = 4) ((s6 0 4 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L5.length = 3) ((s5 0 3 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L4.length = 2) ((s4 0 2 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L3.length = 1) ((s3 0 1 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L2.length = 1) ((s2 0 1 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L1.length = 1) ((s1 0 1 (by decide +kernel)))
    (cov_one)))))))))))))),
  fun h => cov_step (by norm_num) (by decide +kernel : L15.length = 244) ((s15 0 57 (by decide +kernel)).trans
    ((s15 57 54 (by decide +kernel)).trans
    ((s15 111 56 (by decide +kernel)).trans
    ((s15 167 56 (by decide +kernel)).trans
    ((s15 223 21 (by decide +kernel))))))) h,
  fun h => cov_step (by norm_num) (by decide +kernel : L16.length = 34) ((s16 0 34 (by decide +kernel))) h,
  fun h => cov_step (by norm_num) (by decide +kernel : L17.length = 1) ((s17 0 1 (by decide +kernel))) h,
  Rng.mem ((t15 0 9 (by decide +kernel)).trans
    ((t15 9 11 (by decide +kernel)).trans
    ((t15 20 11 (by decide +kernel)).trans
    ((t15 31 8 (by decide +kernel)).trans
    ((t15 39 6 (by decide +kernel)).trans
    ((t15 45 7 (by decide +kernel)).trans
    ((t15 52 5 (by decide +kernel)).trans
    ((t15 57 7 (by decide +kernel)).trans
    ((t15 64 10 (by decide +kernel)).trans
    ((t15 74 4 (by decide +kernel)).trans
    ((t15 78 4 (by decide +kernel)).trans
    ((t15 82 5 (by decide +kernel)).trans
    ((t15 87 4 (by decide +kernel)).trans
    ((t15 91 4 (by decide +kernel)).trans
    ((t15 95 9 (by decide +kernel)).trans
    ((t15 104 5 (by decide +kernel)).trans
    ((t15 109 13 (by decide +kernel)).trans
    ((t15 122 4 (by decide +kernel)).trans
    ((t15 126 3 (by decide +kernel)).trans
    ((t15 129 1 (by decide +kernel)).trans
    ((t15 130 10 (by decide +kernel)).trans
    ((t15 140 6 (by decide +kernel)).trans
    ((t15 146 8 (by decide +kernel)).trans
    ((t15 154 5 (by decide +kernel)).trans
    ((t15 159 4 (by decide +kernel)).trans
    ((t15 163 8 (by decide +kernel)).trans
    ((t15 171 7 (by decide +kernel)).trans
    ((t15 178 6 (by decide +kernel)).trans
    ((t15 184 8 (by decide +kernel)).trans
    ((t15 192 12 (by decide +kernel)).trans
    ((t15 204 7 (by decide +kernel)).trans
    ((t15 211 6 (by decide +kernel)).trans
    ((t15 217 8 (by decide +kernel)).trans
    ((t15 225 10 (by decide +kernel)).trans
    ((t15 235 9 (by decide +kernel))))))))))))))))))))))))))))))))))))) (by decide +kernel),
  Rng.mem ((t16 0 2 (by decide +kernel)).trans
    ((t16 2 1 (by decide +kernel)).trans
    ((t16 3 5 (by decide +kernel)).trans
    ((t16 8 5 (by decide +kernel)).trans
    ((t16 13 5 (by decide +kernel)).trans
    ((t16 18 6 (by decide +kernel)).trans
    ((t16 24 6 (by decide +kernel)).trans
    ((t16 30 4 (by decide +kernel)))))))))) (by decide +kernel),
  Rng.mem ((t17 0 1 (by decide +kernel))) (by decide +kernel)⟩


namespace Six
def Tb : Tab := (0x1753904a6821753904a6821753904a68271530a9648271530a964821537904a682715904a6382157049a36821735096a428157094a36821753904a68275390461a821753904a6821753904a68217539064a8257391064a82, 0xf974f4b00f920f4b009610f4b0a9631f5b00ff75848096510f5b000a61f3b095431f5b00ff80f4b0a8510f5b009840f4b000a90f3b00a941f4b0a8541f5b00f964f4b00a810f4b00ff10f4d1a9531f5b00a651f4b000a41f3b0fff756560fa860f5b0f9860f5b006410f4b0a7510f5b098610f5b00f631747000a10f3b009740f4b00fff854500a860f4b0a9651f5b098751f5b0a9751f5b008650f4b00f540f4b009850f4b009640f4b009650f4b000ff6737000fa6f3b000f81f3b096431f5b095210f5b098651f5b000920f3b000fa0f3b000631f3b000a31f3b009865f4b009620f4b0a8620f5b0a9520f5b0a8520f5b000f64f3b00ff95848000097f2b0000f8727000074f2b000064f2b000020f2b000060f2b000070f2b000941f3b008531f4b00fff0f4d1a8631f5b00fff7646000f75f3b00ff6454500ff845450000ff727000a40f3b009810f4b086210f5b0ffff7656008640f4b006420f4b00a950f4b00a531f4b00fff8949000841f3b00ff40141000008717000f90f3b00ffff54500a874f4b006531f4b00fff144400f975f4b00ff75f4b086431f5b00a984f4b00a961f4b00a851f4b000960f3b000a80f3b000f31737097510f5b00f72014100a640f4b000760f3b006520f4b009860f4b0a8640f5b0a8650f5b0f742015100a820f4b0a8751f5b000540f3b000090f2b000860f3b000094f2b0a9540f5b00fff454500ff514440000f0f2d100641f3b000006717000651f3b000a75f3b009531f4b00ffff84800a970f4b000fff434005420f4b0a9640f5b00fff7848087420f5b000610f3b00a650f4b00fa60f4b000001717000851f3b086520f5b0000f1727000971f3b00a740f4b000861f3b000940f3b0000f67270000a9f2b000a97f3b009651f4b000931f3b086420f5b000520f3b000961f3b00fa94f4b00f210f4d100a65f3b00ff74141097420f5b000620f3b00003172700a964f4b00ff3104000ff7564600ffff646008420f4b043210f5d100640f3b00ffff04d1a9820f5b0a9510f5b008520f4b000974f3b000f80f3b000a70f3b00a831f4b000750f3b008641f4b000820f3b096420f5b00a960f4b00a940f4b000831f3b0f3210f5d100f86737095420f5b000009818000fff131000510f3b00fff104000f420141000a96f3b000a94f3b00f74014100f831747000a74f3b009520f4b000006515009420f4b008651f4b000fff53500a865f4b000ff5838000fff838000086727008631f4b0000f982800063173700f86174700ffff9490000ff42400f975848000ff0f3d10f864545000061727000f61737000ff0131003210f4d10000f414000ff543400f531444000f31434000f8173700ffffa4a000f20131000ff9838000420131000ff41310000ff828000fff636000ff6535000ff143400072013100742014100000f818000000111000ff8535000005818000ff7131000fff03000000ff1f300ff563600000f515000004111000f7013100003142400008172700000ff1c200fff03d100f40131000861737000f10f3d100008515000006f1c200210f3d1000014140000ff5250000ff1210008317370000f5828000007f1c20000f111008631747000005414000001f1c200f74131000010f2d100009f1c2000071110000f5424000f51434000ff7838000005616000004f1c2000401210000f6525000f64535000f95838000000f1c200f865350000f1424000004515000005f1c2000201210000f0121000f97838000740131000064525000070121000086525000f84535000008f1c200f75838000ff45350000f41210000f8525000007818000fff939000ff7636000ff1030000864535000000f1f300f310300000758280005314340000f5626000074121000f756360000958280000514240000978280000ff62600008452500097583800000f6160000f7121000ff89390000f78280000076160000ff020000fffa3a0000f45250000ff02d10007562600003102000000f01000000f01d1000010100000089190000f76260000f10200000ff92900000f9190000f89290000ffa2a00000fa1a0,
  0x4a80982b20b308927345a03f0e85525324d203318a31917341b3534632d13914132e24612037082290694e11393282592334c35235f04b27c05626826384597e023b6516c03724aa4834ca0ab21b51a1aa6902f178035836a2ab4c246a19b58850b1f255925a7583837600133717d059837364264954947103b4a351913b6da3e25294525c16537135334e206b5c83f017b2230b86816604324b142b0192c105940956007831854a3685486704f80da52227a2723624c00d21836116627221a34d00493324f03b26282714293981e11881c83b074170a5514313525d05b023a1b13313235121c02923511a236109a2090ba25261a35a5e02491d023830931b63022b3431a832171071126a17826113a44358120b5136b04685a131275005b1f10713e12430292e007a62a53015a2316011585a033007225342351806347044b6e07011c16803d012b48a05a1616d04736482322621e030a1524603903480041826104110530fa0f11724583330a34920097004514911490d152817116316a7022682e10c861214b2a33494623701324411383425420310e12881915c03c112970343004b0c12815903800ca5213a02116503224811681530582a831334b3084887400f01a12516206080b164028a02b2703e01330f230b2b14034502aa38103a40b0d01283c01b034a0731191183025096221621300382c03201f02910680525026a036012340150304321a41a2d04a23036002a10702f024b44a2a213154152060a50a0235803501485500b21214121704b028241814312a42119021831022108111a21224a18106a0610114a100b42a4280911a024803230011b48220114a5102300924484901121090030510623110c00e04400880a801a08a3013410ea5405081802b01514101500181601082500aa24211303051126012244210b24160214250004834022a0b02900e20602281035011100410120014804a040804a0500c210a2400211414200a14221201401112221020a22080422102802a010040a40209040002804020210108220a02a2200102000080220200a008000200a000, 511, 0xa100ca030406102c18250cd80408242108082904b61008d00104221410380404d804042a181c1e281c6a141078141c48127c3c06113e040c54281838011c022a08ba013c4a4210cc14207a1c080a781c3c011ca637004a031974013c4406089e1e10de010c4042152005082c5b04f8010446011c64051d180d0d020100a4003e680e1c66421c402a3c18253818250c980400f000382a060d4c0100f00306040118a6060c360614500f0dc2182022461822461cbc13141a2a0412330424420414103c3e1e082a046830383c6a14390e2a383a6908242d080e3a0810411cd001380c0108041c080e461c0a13012a75041c18183005080e78095204102e100ce2011c3e1e1c224630380424ac01007a0320042d1d2c012c0c010a2a780d3c180c62420464040c8c0414cc1414282a04e2010498042040410138000122151c1e2a0522040880013c040e3c020f3822141c3e3c142e0168023b144404f80821580813012615182a0420225b1c46021c84023c2812001280140a131026054006131028040df80400008c04240620042b08aa0d00009c18060258061300008b140412082c4658044058a20f98a20f08b0011d080f3c2a12300c013c18280000932c38013c180130380d1c281e1806053038013c1812085e1c1c860100e4030c4805143a2a04bc013836143402060cda0164041c38082458020f0c7e18147e1800065804064f044c01041e180c36420cf004002009040a3700a6150c5805096001040a29000e0a0c4e0504c418042c1404041800b803005400000411080e14087204080e2d0c481204204c003e15080e6f0494011c760100f600019e0a08c6011c9c050586040c281200e00a0d1601080404000096181e011c4a0e1c38041c5c130832013816010824381c1c2a0cbe0114520d08062820622d1c26261c4404088e011c220168022d14021c0c06420808210c9e0504481030740104101201500a1c1a7b0c9e1e0d0e010c14330c360504c00104bc043c3c06180a290412281c180e382a1c1898041c560108243b086c013c9201006c033c2a25045a040cc0013c2e0104a410041a0208123804b001086e0d3c54051872011cae011cac010d4e0110480401be0004ba040c6c020d00010500010c3401054a040806231c183c200e381844041d0a01386a29380c130cd80200185d000c8f04e6041c34130c920100009504fe01051404046401046204005e1508e001143c011c08130ca8040cf6011c3633085c0500321508ae0104ba010c98010d540108420119020618020610ac0124740100a00310be01185a02141a631408011c7204140813184804fd26061c02630c16041c0a143c5a0514080458041c04221d192037144a0104e2040c70010442103806051ca201306e0d580a240c0e7a380440386e571c48047408053c8402141a02200a3200e803185601041a4f080204081a0d000090080e1c68041c38aa0d380a240c1a0200564b00025804364e10361420303b040a143c0a7f04021814061308fe010c8c010010150562010c10060822290c14120044151058141c3605080a10048c180c0401081a0104bc020c641e00c4030c08100508010c067a04d6013c300e005a0a1c5c0e0c06370858143d6e01008a03005c030c220600c41500e0001c14050c140500ee0320bc540cce0d1072040c72041ca606141a0d08ac01040c1804f60118d00104ac012030381436141414010c42010c90010c20730426053c7005147401183c011c021c04340408040600ee001c2e050900010c42040c2e100c12050c06331c1401080a711c0413082441002a0a047c041c0a5605281800fc03041201145c130c043c01a00008241c3cac01342a0620043b04600d08361420063b0416060406420410371c221414160f3c26056c08052c160f3826040cf401086a010446040c620e0c6a010cb0013808051c021e14221420aa0d3caa0d0020350c621200540a00d20a002815003e030c402900200a0462010420290c1c370d46010c9a01006a00043a04056c0110ea06047a040802121c4c120c643c20063808ce0d000a150804010c7a06084a01040e371d1e01085a040c6c0518082904180620542b1c54020c0a2908063b14402a30cc141cfc020c340e104604047401004c151c1a2a0480010c2a060c581e0846040c26051c0c060c2c7314020604960104b60500c80000008a04720408380108103b0808020c1e0e08e2010c100e1050012012320c80010848040460040c8e0104840400124d20623a1872040c3601082206302a06006e09340805140c011c0c133c0228046e0d0000892c08050c044c080e7120041c201c410c301e048c04084c0404201d0c840400043e00ae0000400a0478140c1c421c0801042c3c04043c582a1c1c2e010c3a0e04123c0420282c08020c040c04b2011c5c021c5405082e100856013c4a0e1c1e0e0c222900c200011c0018ca05580a130c4c0200500000360a080a32042405046c04042c4204a4040c880108242b14820100008020581c04064c0c60040c40370d14043c14013c0c120c6e0d00008800008658160f186e0d1cc2023c0c06140406100c011cda013c1601047a1000120b1c020f1c023c0000820810380c127c00120a1c1c0e042037041c04003c15042a040074000402120c0c06107401083e01044204001a031c52571c78140c2804082605081c0104960618080400fe00040e330c5601009c0a083a01080e381c0c011c26050806050c64061c040e1c6e0d1c160f0c0412082c722008211c0e330c221418041220641c0c3206044004041a04001259082021007e65188201005435000a3e0004650c60010058030c12120c0c12002c0a04041e0c9606080e5b00045d0cd001005603043010089001040e1e0828040804320062033c2e05011a0a04c80120022d3c8a1e0cd4011448043c3005013003182229000c090060090000831c66370c0e66206421081a021c0804082a180158000c281e0406040cc601040204040637080a010c0404005403042c37040e1208260204121e1c2205042a060c22050c74011c3614084404006c0004020d0cc8011014010476013c02063016013c1e061404130c2402040c0d001a003c7e06106e0d1006052002380830050436060c10051c06021c3402140605049a011092010412040c12060c3e012008540472013c8a063c7401005815005e03004203001c0300ce09048e0104300508102b1c223308203a20543a04c4040c021208880120022b0c6c011c12121c1e1e081221181601082201080a56009c000c1a0104241e080a04000e03082e011018011cbe01009c030c1c06001c1508420404200e0c2e010c9e020c063c102e010c1e1e0cfa01042e011cd20520021c1c82010c32011c8e01082c21088601083606010603040a10040412180e14080a460004580002150c3a010c2604042602181401042e10083c010c1c0e00a80a103c010c781d009000006a0a087201040a33044c040488010c1202085e2b10380100940a0c4a01040e1404380d1c28130810210466181804060806210000430c54050062000404280060000cb80208680108520d00320a00140a0094000c062810160120023b20062d1c0e050410330006530c300e04061e0c0e1400024b000647004c00009600002003041042046a0114261300121b14a606080c0408243200d6000422060002090cb201046c01080e2b1ca805002a150c4c040c0a01040a3100c600000c150c64051c26131c4c02008a150850010876010820410c86010c022000ec031c2229040e161c04123c02120c022804a401200a21001235000c3e0c0a060c380404100e08062d1c5001043801043e010c5a04044a0100007900061f08102d08063a042c1e00065a180c010c380d0c04280c1a0d1c3801045806000650002c0304240e1018060cae01080e413c2a06047c010456010078430c48020c4005007a0a08080500364a045c04000415082c3b0406280820321c020e0076003c46020c7c01040e061c1601000076082c1c0c44040c480400260b1c0201140e141c060500044b0c0a12085c020c30051c660608380d0c34021c2a060c0e2f0430010440010012621802011c180108202d0c7a050858060070000046000c2602081601042604081e0110080104dc011c0e1400004b082604001208040a06044e0100220a006400003809000219082c4108202b1c0a05080654048c011c02280000620c5806142a06042c0e000a5c0c0a041c300e0c0c040c38011c1e0600025d040a040404040428040c2201041212008800004e0a08043b0c0e1d0408101008040408050420121c0406001058000e4a00020308042d045c02049801040a1204062e00005c0012200410061c02060c041e00006d0404060444040020003c020e00006600400304063c0c400e0034030818011402010022000c1e0604520d3c08050412060c8201001e150c020e0448041002013c44020468010490010814010c7601002e0a043c0100060a0436010c0e330406170c500108121c0486010c060e0066150000670c5402080801100e14080a21182a0600300a00005a00100a08020608101c04040d0c520d00a00000700a040e2000061a042005040c04003400045e0214160100123f04060e000a1d007c000c1e01000059081232080e3108122b0002270000501002060c08050c08040c3c010c0e0508123a0c620200005304340d00840300045f0024030042000c04060000640806020460010c0206042c05007e150408021c0a02000e270048031c280200062c0c0801002608080638043201042c060c6801003600080804043401041a01040a3d0080000000550c0a05002603000e190c060500520900002f1c080504500100003d102a0600004d005a03002a030000520c18010000510034093c08020c040e004c03004000040e1d000e43080c010c140104120500003f04040e04060504220100004704180100003e004403005600002c00003c0000120c040804003a000408010402060c0602080201041c01040e2f00080a003000000049041001040e05000048000027041005040a01000045000044040401000a0a041401043a010c28020416011c0c02000031000011004e0000001d000e000c0c02001203044201001200000035041e011c0802004a000c16010006000046030006030c04020c02010c020c0c0c0100002c002803040e0c0000390c0a02001e00000e11041a0d00002e003e000000360412020000340c0802000020042002000030040a05003200002e00000211001a09000608000403000607000023000c03000a03040c01040402040a0200002200001900001f04240200060b00001a00160000180004060200001b00000c000017000409000016001c0004020100000b001400000800000803000008000c00000a00000007001000000400000200)

def codes : List ℕ := [0x1286420, 0x152ca80, 0x1b950ec, 0x26b3cae3bbba0c82eb72abf5abd863ac8cbeb688774b98973e621bd32af434beadf44f5f05b49282a44279f32f51597054eaef66802a6fbb23986c753b0af126a83e12fe62577f1f86e8e52fd7a9443ceea35d99a92426dc77317aae965807d3e41361fcd88e7b0eef7c64c35eefbd5005f178fc5a19fa9dc0371681c765690f7b752d5d471a2f0b7b4150da5f90f6aa576146d88300215bfdd3d99d386a2ff60626ba62255130a3802e7e5b7b3eb5319de6a3538eb3f87c0405e6d0dc23435ef7b663e81e56316231a5ccc17f441b12ff221fec0e2fd3738d2de7eed3fe93074c04b9c5afb03d2f003742a0a0c2cd0ac8000e1bb275d1f6dca18ac2d703ec2c462a31f77ba49ceb1bb7d9d2f087f9e79366787b5fedaf94c464deef1c94db5b0157fedeb1837ac5b96f8ab347dba31ddf8a7e3dd88197dcce66cc4972c6be54e24f0b3e74ff7fc321228239b6baf5ffa7a93816c62b4c6a8e819bbcbc73bc7b8e9e4303e0a1acf1cfc8a14c120735dc3e7ee3795f30f8245b2aa8d2b10e6f055c702d4fe283bf5642a763478b079c8f9d0cea08ffc78a4a6282c72e7a0c023efd85cf75e5758624218ed90f6ffc021b79d28dc1e3d7b704ead5112b6431040a9ee15a1a2099e352a0a5bde878afcb5b214975ab1be1b14f5ea7e3388d1dab0aab55b067107dfb3193459b0e0c79ef0fd677bd2c4445e9a9fe9bd6a1ebd7dbe45c7de87a62889, 0x1a86420, 0x560a2e6ac4427fbea168771e292a159b1ffad9abf5e81afd25ca4000aa34213e67954275445b700ab9d478e0486f29f0ccad0154049ba0dbf4a041de664f2a34e9f5df5b6d741380068d, 0x152a840, 0x1286420, 0x1a86420, 0x1530a80, 0x12ca840, 0x1b7530e, 0x1b90eca, 0x1b950ec, 0x197530e, 0x152ca80, 0x1b6a840, 0x1a86420, 0x1286420, 0x1bead4f8bbd547ca1b5ef0f2e34cb6674ce454f49676ccbc6e6eae64e7394fc873b81e9947295453b7c1663a108665466017be5bb9ce327d30b691e1eafbd6a8aef3d52ba3d9a27e6d97ffc26c649014ea121155bae67ea20408bc5097299bec3669c461a7cb21a81c1a17bfe624b87f57ffe6208c55e982181f078504d66358aaec89baf6dec752801729b98a00e2cb1b52003e0a59e392dbe2c5559027d29628670a5a587465d7b03508b28f3e36930818fbc64e8bf745a139565e3572630e4fe248466a6c4d5ada13dcec31f9c34ff14d650f81a953289aca812407705e38c6ce2e9a5d7126822a07cf62a728f85a1f51268f0c1515a59854c259cc09b37bae7a002471252822d766fc69f86cb8476e4bbecd2cf88ae3b458c71cb2314143ddbff2b07fe2b69a3c5841b3042da9ca8fc73c5517dcf580ae0408ba9f60e07c4188dbc619bd114372040749af5343e35168d70528929c4f076ff3d6118bb5556cd5c9b7d0a79620b24c45f40adffdad9155ff9a8d13250a55c40e01f7237a24bd7a9d50dcd5e73516536d5877af6826bec319b47e5d31b75797fd39151ffd82ea095c9f4993b1583019dad6cfc26261cb5b85faa060ae8b5a90bd2aaf643a9f7f922b27c27220ffe2c61893a0e42b10a7be9fe65cb8aabf8cea603686a7e9408c7f4e61157945c82d5c8716a3095bec051cb9a40f50afa7e80b94d8326c60c22472c0a7789f8af328c30ce62a33d0a246cb3ee70c4e53154213cc7049161c02637ab569446b8e5056c346cdcd33205d4de1da551b7fded5d8465c7120ac93aedd05746a2abe3834e83d15ae174a6e83300cfaab3020b2336a026c7f9be2da7b7f81728bab061d869c70417e9bc60f894d978ce7c57963919902013b6a6a64dff87160fd374003c55a6691bb326ee207224a103b6a6a942a480ef6df3d91c25d6d6b3c668a824e5981417e2d581bb68a18ae4dc8d2bf50a56afcf384b8e54f35f8ec5dbbada0ab20f3aeb3e83b51e355982ea3ae48b49306a4d98a0b86a8e05cfad1d409a2d87602842759a8ef6846857659565a23e06857dbca7adba9a6da58bae99d4eef729d226d5d39e611634fa05b13bf776e8b9dcaf46906f7b0751051dd9454254db354961c5ee3bda651bf9f8fa3b4ceb18cc00688c98a4a29db1d5d497c3c3a456b0762ed4ac22ea5c0ae2a7901f7bcdfb5a2e6e968169d6db3d33a68940a377b9be683f287c214c62499fd113302e6e3804c9853b56a040e57e8851af40ec700d324966bd13fe9539a33d116c292104d543f76b92d2f49c6cc1629103c3a6171b5721b7f7081343067b3dae8ce363eb86cf133af1e50a2e8843ac0d74d9a902feb84162ac7dcdfa22f71fa67f1946d0915b0da83ecfe1c9f327aa4f6e56e91e58efc460206701249bd5e1b45db5a33a21c6c579d852512890f97e6956ee9ba1a6998a2e333a99719c790e6e3b985c3d3f6e9c1929056d42393f212b667cb0e88988b312772651b79563ded141c276dec73d7f52f50855162f66d728477f3dc6eebcb89076f209ff622a568f041d848205674b2626b2bec434508356fd746f5afdddc6f6196dac25fafde846002b307f78ede34fcd6d47f2f70eb32b3f3576d81d9b5cf4b85d5c3f18555f0cc1cacc0d799fa61e1e3cf417fc929cfb976f2e12b6ce78a28ad7db37ed4c68c4bf3178aae8aed7245b7a1f54e614d308187179ac407fc3e78ae383f210aeadfa2228477b6d5041dff657723bb065c5, 0x154cdbf520c1e7c5d8a7c7f940ce3e0b629511e5e5a9040aa50fcb9ca684ab73ac3aa294708ae25a89b8b858612d62afdfe6e5f71b81bac0429e275f0ff9c565c4aaf302910e6b5bc018c949de7b4aa174d866c24085dd35e2497f5d00cf1fee9b364580c9d17b83aa3d2837d82c39df6c155d9077a71c65841e05b46cee896efc1189aaffd52fa5bbcfadcecf96700bf317baefcbdbb4510a4b244b9c1ac98380306eb7cd96ebe010239d2c21df54717cd42d1fc171f0ad604a072d66b72c23b93eec1ed6f395a4fcc7616216068a08fb5f7c3d9aa31dccaf4e4d8aac4a2f2af7527d8e2d184ef53a08c7634e9498b2ad539ab1ac0c0df040a9a8087418fc4160b, 0x1a86420, 0x1b52ec2, 0x14ee05d60114eefbd23fbb753f32e2deac2f5ea06a3681acd107f2dfba9862228b4848ece497f98c52d42bda304abcb6a1d400b66380d15b5cf5ec1af79413a68b1b7f24b302e71aafd16bdd5b0c73eb23a28068000bc716d985b2fc35947d78833fb039a61697498192c45689e4bbfb5648bd8feff12ed5c745827724afe59763a4e8362e0c6c1420678ae2df17038e44f7eef463a60931172fdcec24d78e1301047233cea1bc22aab0c93a4be94b7154d3671877c437396970d90283ac334c717248ec32f5fd53f0f65e679dd113c0b74a5869a2ea64390025dd063ff5c31b1316c50f5951cb3b7a1f3cade66ed75ebf5741016fca02d357a70b4ed8fe598a3ebdf2627699fe2a93a3d386f7a7f83ba6b7bd3fa3e8c591da16dd4c0f4951a14db90650b2332d814bac34ebaec9aa0020e6a68aac529970da9bc1a8943178bd0c233ef92a33a056c0a86c4a7c1b5f3e2c246530c361264c2d2a09a954356b2ab966fc86646f8358b83d1b755be838bf2c613b5779b1246fff06eda9402309, 0xc0a7a75faa352ae55b305e1625f8eb6ef6724bf924d7572e46eef91cd7b611e443198a6a6d46ccfa7fc49e44a19debe8626ed683877a2061ae32360bf664a42b65564016467b130909ddfb75829712e3f66bc0b0f6ed53f7c3c0cd16470da62f03af73f24b40e6acfa393d70ca50a7a1e4ea887adb49b32f7eb0108b8b5ae19f9bbe8140e947f412f98d09a276eb252f3984202d9268cd26a3c8dbb3601e0d1344c104688347cc09f754b02ddb198865a453110e9b3b1a120af281012c58f0ed25e0dd93d37815f4f4ca049ad8d933555920dc42b27632bccb18048015403b9b5b4d0e90b6c1da51794a766a0d94bd77d94ff18749864d996429c57092536c2c7780a0665dfbca88e9938316fa80644d22ef9084774a1db104add4d0b2d40486f026a583696e062bf1fbb75851d5d44f988ba1dd075c5e652203e6770c2b232d0512d022e7b3e17033b4b397589d9b16ddb708c807f960d31986fb198e06dae128882e5055dc4aa958a9e5f7418e5bd319fc60e4a902da9401187f38d5d35b8c7ae011295ab74a6802309, 0x1530a80, 0x446b40a605309cb56a28013873f97fe4162eeff633223522fde6ee33dcee87d3236085735104771f032505987253c33b59bef3bdf263ef5deedfe798a94ddda4d716e17e0e88c03a10d8c131721b52c77f9acdbea05e5782c61dedab20be57b5bb2c2947b31e282d32c586f39bbbea4f3d8b7ecb908476203d6e611a011156e89a6273e4168e85ea511abb41400c8b, 0x69ad10b4f19a800c5f61bac105056b49d9256722eb98cd1d4be1a4496c3109b2a36a084e5dcaa17c8612bc0d75e9a22b92e26a356fdce34d92c348a79c2e560401d6f4719162c169e54d53cedf9c0826660f7acb8daa325e62d85a626c43bca37c0da6293f42feb0f3dad511ad91252e7431d178373e1e759f938748bd634073344e7836db14b76fbff07d4437abe6ea0ba225d1c1a6cbb129e5b461a368b3b8bb534dd335b3ab4a90d1c152f79f6f46b9dc2c6c02fbb7fc8a03feaf13f2dc9aabfdc0dfbe94ae46ed8100124b, 0x1530a80, 0x1aa6420, 0x1530a80, 0x197530e, 0x1686420, 0x1530a80, 0x1d1811b463a1daaef1c16ce3e79a20c33399ebb898b1e373b54b8023a27cdd05a98707a0c20130fdf32e1b1146cab315314e44d96df237551adf154a248d78d165d8c4b14d2aec0970227fc8ffbce4a6f592478b3d0d3809032a7681dd45cffa4164365320c9bd45cfdc6fb0baed264c0e2c4cbf923cce96c92d6e9a09255fd02ebe5279ca303476323a4fd012629dc775fa0c3ab9cc27fd098f5ed064f8e96c7e12a729feabb139cacca01ec15d1e4eb81fcf7fa627a4ece340b173126192c41309cb72cd3ed8197b9746450d10166aac2d53dd1fc12713c3c8db01818bfb028e06a0ef056ab43498fc6c767afd6bce949f9533b2539123e66822e429f0cb99573556c49bebbf69b347819afdef2f742e6a0b028097b35f918469430006d9e1944da845179d9ce122ca124944dac0449308c916e1fa915a0b91b438dde274d5b67c5821978f0c689afa51a76fb4005adf516be703c1e4bfd58274bcaa3cec9aceb25e17321cdbb28e18049599a78dc0ae19d0a6ce0ee3df62bc5192eb8a10864063c2b7173d4fb17b6937ac4fdc26be96040b3a057ee8a688791904df7c702fe320eb643617209bec59c181cc7f27d018bc915ee3badf9c8abebc35e6a788f8935c99b492f5c3abd00852fc5f7d47eef49c1ecc4efb1f9a7ab39cbe40913ef56d77daa7713eb36999ab4ee7d476e2d2acc406fa01c7cbc8e0f13db6ff0017ed6df41fe7c6a71461a3acef3c8ae9d41d9a03a60a49c38941bad5d1ee305e0f990be3925ce205431697bc5f8e65c2f5d5f456ce1866159c70bc590cebf64dc214aa1836fca6fa6848af1e3cd7bd8f2ff4da5abca8c09597b42adf17bf4cecf87a47623f5a76b21059f9334ceeddeffc4a6bd95bbcfde04f8cb1d9d783eaeced3db0c896c4d8734e9def37702efee1a481faa4bdf06a05f2eaadcf9570d84e60a022a317e5849ca703423393eee7d81113f488fe1875c9d1eb25f0fb11dcbb9ed5e786d6797646b3870c86993cf388f2eb15809ea096d1853740e6052984b48de9efe2e47b8bdc81e2b98b0145bcfa9f5c808ec19b8d9932f6408d81aaa6144fde4fd46b6670d1e1f8cc3c98fd30bfb87e2d51886f4caacc174da431ba00ee18de208f98a529996bbdb843adb940405e51dda48a560de3507d271e489ab2d146ea2887d0e5710dc0068a2e58ca25409ab2ccaf012fb2fef70c6336a9682239422f612a3fa1d872148e23c208b1cf10f08e2a8d81c409c050f5518369a324dc2037ae453f54da0e2b05b0c379072169cc1020b7143c988ef8c70e20e10d97ebcfd5cf1a339830770b8ac8d11df4a3187fb2787fdb67ef96a6acb33d320393b2a10fcaf83daa0f937b48d1d263a793a8a2b9b1cdf52402e655c5bfedabdccb5fbd9999da150e8b8802169c7f267a6e64b95ed9544533d27b6510898f620ed9a3ba32ba143c3193746fed31e5a03c12f9b9ac1cb4977ab587f0565f233fcdc436da17c3357e39896303d41e10b76336b3186194c9f16bb7680df033580d8d9ad655a506ddc29c217534665aa5b8d3ed2815996758476197cecce21cef2b128c1247cb18128436a36a2b958532f7d1d2985775467feb860a649b0a59b1e602f509d13b8c42f782f2160c9b107f9f27ff832b85dd4e8ca0f21762af4114d3095c6b65a21d92e46c7b2fec6d1d2ba6ff213da8ff185d1eea202fb940c683a3817e6f3feda73068c5, 0x1530a80, 0x1286420, 0x2054e9c48c17e8588b3afb66e1b65dffc94a93c9d1c0f28e183527be5cfb2771d165c10daab2e25d92a9026b2ab9b5055b7412ce505a8789869f8a2eee4142c41a8dc8b498a722aa2706fc0568de142784f046ad62f24f08edae2692559259069eb7da6afc7fe3cb494e317484e0562ff0d9b0b24cc19c26cea14f190e5167d588abd0e3b16e245959deb66a9fd37ef0a35b0d2a4658512fae763ef4dae7e2592bed32d1b53f78407055c9f19af45549b1b1d91acf9c9c768ffd8d920a703b22f0e8647d8ed836e11d74698d3543e52dc7c2c8a855e1fabefbc7d6015bf4d1567cb06b62cf7fdcacdfc42e15d59803f0a327e3707d3b0c0a3ccca39440113a4c919eeef2a91023a056e86420a30aa136d4ab02cb3417aa6c05131586c67ed21536ebad1c41681ae33f3337ab86b4de009df0c14f98ca3dfc924811042a41b1f72b5fef95065ef5ba477317e6cb0bfdf75bd122a0e887e60ef2a16dc6d5c8dde9073a7c831c52ee433c1215614b7c4896abee76b591d9b7992137560eedff56aa727ce8c5b2436d59d19e16c42826831a59733752314bddafada2506f94d4f33bce820c207bcf3a688596aef883b6258f2876508ce93a63fed354d6a3ee0e730ab2953e23a186f277b3cb342ecece80708ce2ce172036d9fbccdc794395136d112e18426c9, 0x1b92864, 0x24d02c41b30348409f0c573aaee85141e5a9da72120621994f6ac904aaed166fac54b52c181db41bbb62e2cf8cd2af92a694238eeeeb897a2319f73c007eba638fc992c9ed70409d3af24a21bc3ed4ed53f687afd6d982976d3fbb9f077296fc1c4a5b822c0c8320e71bfedb3f7517c20de2a25fd2c45d8828464bc4f673a8ccfc318196fd24abe8c3c2f8dbb08aba2c9caa4b1c3e6806daceb213387238dd87c8852c262270cc62dbdc31d5ef78b3f8a39c97f1904b75293b3acbb35563b89c440ac06ea1d16e057e90b4b3e96944be0b08b05ab656f4cb77cf5c18399ff4e9cdb27777e04a8c6c1d2a4c95e25dda8c1ec5ba425bff6424595f9354015cbeaada731de3229cf7ca0b60f1d79d32ac4676af3e67998b9c88c8fe29751ebb99c9201565278c51398adf443e67503a71eb9a0c48a851ec817f559b903f22418e57267abdf185a14ebb89922958217ffe0ff9823666ae406c5bfd444956d55922befeba3bd9f0b6c33d9f5d9a682c7dc1f25fa5cedb16a5fefc4326503cb0185da5c0b291bb6517aa141d875cbd071f00e9ba1ae4602ed817c6c711ac3871b4c56f8320dfb758303aa3b4dc172d4ddcd0ffb272168a9b87ca0e9925f353b7da09614313200e8824c9b45ccf0d9b10ed3e83aad62a93aabbff4401c26d527f9adb68524b667a6da2aaf0231eb499dbb025d87f94035130fd5a095e727ef46cfa88f397a1fdd949ec70578dad53175c69e1607c5d1237403faa89300a3a7d7540d58d15efbb1b38f156a929e6e7a95dc76b148982bdc32e52ca03892fca6170eb082ef5b816fd93974d86227bf7c871d0db0e0703a82ed9fea0503fa12d2a3a01febd5ccc69bbdf405e8b54d6e520f6221ac900249c56f211aaa3e6e87dadd98baaa0d79a84609eefdccff74cbadc3321877774c6eb6350473148ba327f90980ce7c2b484ba2ca62e2c968da259205dd7521e5d069083a911cc402cec9b318d1f6f5b93f161fed67af19639d11e535837c26757e9e12f2ccafcba4c820ad6033197dc8c7464bbfce97f055a204643716575ba87333ccfd954fed234d2e4d2c2d97a8195b3f1f786a03b7c759ec68d19ff003c379b6dd5e1f23a274e56b68eb9b6e8d7d919b9327aad94a3533fc2170a7569e487c9986a10d4fb3dac2abb331d61bef69fa99b90d5bf2c1071c34d9923c8c707a6cdac0acb4f3271c46b4ce8fc912ab84d59d8f88258bedcaedbe3c9a317cbc8d36134a471448457a02bd4a17af278946ff016e417849d2203ca1d9a431a2d050f025cca22576f6097ef71c6cbf6d83d8a374346f7ef165582055b7f7076260e69ef4dab0d37fbb6ffd658725c9dc485a31cfb7d1105afcd247bdae8b270d11dcd7c7b8f903210e52426531ad5bb501fa364032c6e5ba430d2423f41f6ba5427794841da1356922b3c6205c556adce5076795fc189ee8e05841bc3ea0bd38c12d082fd5f3a4bfa162346b433fbba7d6657c56d68ea433bdd627cdb785306672985ae8704f9e738fb8cd7b8966cda4a817edb975ce2dcb044e11dc910f99b584646d567683e1c0775c61084fabd06dc5444179fcd6d2696e82254f1a7154ff949b4e5ea1cbbe3699dfcb818035f877daf3aeb33f29baeaa047e6e4499092d3011ff22abeeb6b32925e9c011d4e93928be3db630fa38aba73601664ab4d7a38730083912170ffe16a2331bb7f255a0d23a2d19cc9078256c7055a307b2feba14669ef2899e79b4d9f2b7ce63c3d7a521e8ecb5bf156eb6375127cd234b1d252a9ee18599004e1ca34fac80dbe3dce7d4919273eca4446bb60fd597dc269bbb2be65d5fccc4af4b9a4616a92a17a42c418f5a2099a99363c856cf57c10003f9764827342aeae30a488542a3614650bc4b642c6533fe5fb4cf3c41f55c643ca6ab8c6a20e4cb635cabc2feffdd6aceeb3aaf84ed43461d713f432816526b471f33eafde246ec4d34c2e82b853ec2f76d933d999aac35e764a6a95e3e91fdf70a3f706aacc6cc6ec280b0fafdfec853f54a661f7b679e1d60e69cc6b2f29b399bd8af7743587ca2b3a278f7a7722eef2d8c717febf8c076399647021dd4dc2a74483ca404b7bdcf5b2ecac90e88ef3dc692cbfd0f94c1e13208d6f36015eb9ece93f803cc73cb80331917941e1b6e234a5dd26602fe4ed19ab7f612afe41534ebe2daa719de9443cc588470dab4f561ae8670bf09e10d89492c876c4a88d305582cd5cecb20f35e98db012caf00b888e679a1ada8c5bbeeabacdb993b04ab5c3048d69c7430b7faf0a07b252d9b185cc0e4c3da572fdd36607ce0295eb5e3325dcebaa39cf325a5933faf0b2197a8109daf39180a59c5e8a00190334a1a57f7718eb8c6fcdffd1feb7f665bf4be41af49ecb839ba06b74dcc3b70e0afa8f0a758564d683860b2439d75f0d4a4ea0a1652ebf9950bb03e0ad8b6cf6a509d99133ceb0527eea3fa6f1cb0ed9746d8462699cf4ce5b1b09f73377135583a4e635d7d15713b2f44cc9e6c242b27f749460e565051e7eaf31c950e7bfcd7d426734b7dfaab33f16551272ca6e9ec6eda5eb17f56647d3150ce995140e7733af0cbfd9a1fc4742c604edb0353d2022fb2615e52bae9df69a586ad367d3fd88ee69bba5a5f641d70c0c0246bed3613632db6068680ade3c75c1c906991764180cff5ed10b33fc078bac22e385a6c98c1b3184859c6e479065f15af74b4fa6b3501c3e22c316285edff82f97f4f38dfc7462a05696520f9d379c20e5a553e4c2f94ed935f56f5afe905714fbdec19f457cd6f6f8857a5280afc05d7c8294df517e47149fc4129e04e5c7606dbd8e29eb1b3ff816fdf13079967f48890b99f9f49154d18c8caf370eca44bacb1d7e7f150c63081aff3a5ae19ffd0763dc63453547bd617fd84deb273c181b7098e9c1560e8ce77f1b30ffd3fde77525951598a67f54de1c7db363404939937aeaf8a4370902590b00ec3219b6c2272425cd1d5c627339582f3a6e7791d96ab0f13a8cb902bef14d6df36ba8bb587d425e35407dbfbd6c13181fe10c349d3dd4de2e73d251b6af43630dfde03761bdcd963439b102c1b2511bf11d4db5a62abe0b515b61f43a752ab4af8bd4edd16c217d37917441ae4e0c185365c56b750f4223396df231165d288bc1a39968e8146bdbefb311c1e451680f01d678511638305e3748a3968d05afe595f7a6754932c4ddcd04b10891a2f8f99590695f50153e334fdfd96b881cafe35f0d9eee43ea6f3b1aa8c93538cbe0743d9e27214976ee8319fe147d8d0ff2738b1ad59bfcb9145f8809f4718d860b59a8a6a62369b719408f1bfe863f653d65d7491da67a8284ffab032294caa11ebcd4d527839f34825539c7e02705108e7f37c5f6b765897e1de5f021df3f7df85e413ec8725190a62ed04cc977360c3fd045ac47b1f17a313abd5eddff8e121f8ff404cc9af101b1c0595768face105104abdf9632d5c7128aeb537d9db48af21ad2e5276c32462caa037e71c97d063d4eab30dfc94529222c68c2fea69d9e102f999d854ee299ce491c4d00c0ca737fe3107e096ea8f633c763aeca4d91a3fbaf21081b64391201a09bef3ca9a4c3b8abf67f5ad02deea7f7d6a82756622743dc2034ee23252923b9982e394532aa6afc13be79143b8c63573f627b018729e13bfb6559ac7612f69718f5e911183e132f95a51ffdb62b2c7247556f0f2c4192c0b109d732a331e4df0e8889aabc943b4097216a88a27695c56f7cd5faf3db282fb2927aef71442c0196336f4a5c804a97dfee10975a35a90d121e7f2429eff235bdc8a7a2492388366f8470429e1ae6637bf738be787507a479d99fb53035f09d36f006f50d32cfd88af08613c37db7b979cffdf3c9bf93b6b79e53b848cb391678477fd6dc28951555f8cbbc6dd90e06e97308f696bef266e9b8ae65c83716751de927ddbe7f87c097a0c862427ef8d116be53c892ab2262ba8a09f477be16e38fc2ebe61af437d3626a6bd5dcba3a02dc9b36427c0ef44261d7c65d24aa0c5248a5d45669b5f8f4c53869226ba24b7137c67eaea01d2b52313610eb10c0f3d299f9825f5f9837094e63d46a50223624adc1105fe5a609a3d7507e821f2dbb82417f8d2bcf00da8620a95ecc94b5d35a24fda2c3d98f4dd8ae55f1c88f16a76e3fe2be05913639ac8dd88e0d03a121c6cfdca61b15bb40860c1403d94cf32fdba0bf154d11fe7c0de4bdae62ac1af7e34c4af13998bd7e3a4d5fa092eacfd9afca6e0e0c6d84ede59f24b69a236001dec7f7fc8c2f83b35376e90003, 0x1aa6420, 0x5d551d39729158c1954881932eaf9e1840dae96b6254eb28e3064fc031c200cd155a414ce79cdbde148e764548505bc0b219d6e1d66bc41e825e6f5900888c10d4c601caecb6d68760d626f3c5e2f344dd89ee19fb9190c44c0565d167922e36ae529cb872ea1440290e54c528752e1b0b25ae1cb923bcc6ba0a75f13b638f999ba611f8b8bf88304b081e66d34dc560a5cbd70fb424928612d0201cd2b599a97df4e14e6349d6799d337c9d7f5f6888a168d72831c9202a9375e16113063ed923f3e97c7dfa2fa613bc222989f0657a79659ead4830547a161d173805d87aa6cb5c53bb87196d754b0ebbfb65dd24bb9b7f4867074d68aee2f65bba5f3351fb33c5a8592dadcea282ae8fb003f4e68badd3b881628522619a8179eeb6e7966700a76945e11c9007edf90c2db37348d4ed42944534b05243e928c529c29129f186d9dbb4574424ea4c6e8d43d871777a2c19ce64278991ef5bddc96176079ec5f5b87913d832563eff00c99a801d9069ffcb32e89a2858920512de1db9950ad310ed2cd2ee226457d5ad57434b9753d58d8c4f0531a282d7f33fd5c07546c78403b095a48fa4feff86c61278d50cd4944e4d49ca3bbef364b3896766f0fbf7a1ab609a065852e12d1001891a1b3d77637a14b7f861d4517cf99c75ef885c713f3b928da9bb46158ab880b1a6b695b73d0eb06b8d0aca25db7375d5294aba91598a583014d225d6b9afd276f9714fd4186ce1a96b261603663152a2e14690df182de962205acd1c8519a65a12f8d6bb814af618679dc41269c5801e2be28056e5d288ee73a237fdac988117245ba7a303df76873e68419f833f7435fb7caecc96fadc3cd7bf128536ab6f2a92799fbf14dd0e9a8390368ea8ff44e0441a74de3d36e82673d2ec974ca0cd85d6e5be2532fd91ac4155cf0a480ab80dbcda48309b43bfac5c5067ee5f41526ae4ead790185923c909883e1c9f57ed96cc28e9f7f4dc724be7acaf5e78c1e425a8b32fe4270b1809dc26f70ed1070e444654cf106dfe78a88a521e3d07b2f11adba485a2e416225d42d01b662ace0aa1380d6b469edfd508d067d153c2035e4740a2efff23f4eb2262e8f3ca370a04539f7d17711eb657123fbc6a8f68b58128eec253f504db5601721cadedf7ccf32d22c5b8a6c6200506f628dd9a7a37868e48ff24753b26c766d35e3b135b2d503debb104d1672c22525912154c6116b51bc92d834091d8eb14269bb005e259826f2ea5ac78052830d546d4a102f2dc0130e79c317f3bd20c1cce93707460692c59f489b9b06f92dae9e98fb698390acda334450a8f35cc7ef8d75d3c2da4ced63773ac9090f456c1cad9f723700faa742a2a15b2cdc5537a2f032ca7786b2fe8991a60d9c64294a2fff66b65b97d4b0cef8b7b0ac7ef193ecb0856425b7cd350f671497ce8d9893692beaf415371ef52f4227711ce81bf3ed2f7b90fbd00aa1ca5c9df64ca4473d0a90abd2a31259db071a12297a8f0fe6a8e66163966b83a9f48c64bf4b23c6d49e23373a770632da97d879f31c3791f9a2c75487bc8fa2b4217fca180984b47314e2a1025bfc53c9308d0e1eeb92de5bdd409ea3318f913a9a2fa91146f2b3939189835172319d2ca45f8dd871aedda0616229e0f78c5b043c245bcfead642f44ced5df526d481bf1ce904f1c5d90a53336c8d6cd67bcde8643f9cf663b55ba2effac5c4141228b7ad927a8bb50edd1506b14fab4756d852aecc6dc9c8caa29ca25841923953ed62c54b1ce598296425d533b2fe775face58bd26975b1dd12af2d45702b3fabde4dc6491387aba2093bfe84658f4f759421260001eca19b69fcd85cf235d124cebe8fa208d4bd1d4c899fbbd6ecca2fe7cbf58f16783fc3d923dd45d3150730095edd8db59b6d0017b4d1fb661b9c6b832a99e5fcecf6f0c20026bb4ca66eb3702dd2f8d4529336253d6fe03d8326f3e513c477c50dedee663293fefb529c2507278c5d1903066f1d0b5f99e9c626ef88c11ddcab14e53eb10991b7ea986a2456a7b9b28e9990868ff712c2857eb54896be2ab6008be2b6a87ae6c28e6e2d1b68fc3891de97ef3deeb68a3437950097fe9d1f44c25067870f14769b5a1c660debb8ca97553c9e0d3ce29c542df62f17ab1e977388ca854f7a4c9fc997050fdb41e6b254e6845f45796c5d7f437f24c4dd27270574c69bb27700a7572ff1fd99aa8645f512dc95bcba8fb97650932b05e653852da9ef682ddc65bae37662a53c48970758775df9ddddfbb91858db7feb39c368c8d98df46f3c37c6c2f62c7a6a959342db5cdc8fd1b72dff2d43bf1155825f87847268085, 0x1b92c40, 0x1a86420, 0x1530a80, 0x1530a80, 0x172ea64, 0x1b88620, 0x1686420, 0x197530e, 0x3ae1c3ffc4c03735d774b78b732ec1e88d16d5900977c4aa56f8cc1f4700dd402231b83e89af0ace8e5ca5f9254c68600d8ac71b3d6e7e081210c6b9edbcfdebb95760282551551d9a71112e2496b60bce58ec4c6f9bbf20a86ac5a5d4cd6506f2547e86992ec765a9011fbe204d75240d9a977c98d3f963b85bbd54960b96e2ccd846d92b129acdb0f6cf1ce7203555b1d5775317eb645bc02d18faf83d63c4652126b7ae88f9764504120bf71ebfaf92e8a9b2b0176624b7b98c14a4e4eca83349b4e66ae508435377cd3cab7b4c54af40614dacb53bd95a4d4cc95da2c0cdbba11213366fdf8a3f3f71d9ad4fbe32eb5da957fb9a24a85c86a4a880bcfc86251a05b84b0e0892c3c7446744e0bc414f61662ee971e2a70513022f1e93b78d933145a39894dfbfdad74178b51433cefa2f7b2f77c7a1852e4d22e4a211ebacea400fe116fb662996e1f1be732532dd9841b406846dd6737848983b09f52001d0b, 0x1686420, 0x1530a80, 0x1286420, 0x1530a80, 0x152a840, 0x1530a80, 0x19d46370d855e5a81241df91262f4573505039ba6c5c68add311ca628bf915f1e64dd82034d, 0x1c7c958417d3538407b3e52b8345fd0c3b4418a18ee3a0fb68d4a28b159d0064973e6ebab76d5c6d752e05d93643cc1938da7e3396628cb54cec62bf3ee1aa935fcbafb8e7015cdb929941e54c2684e0312b0250277d4ae8cbba5baa9a5ac031f8a2fe9b65dd5f4592299be507a77f27255c0b604fa821ae02fe6c9126d64031b124339851f0ced22b917fdef91541565b31715b091300743ea1c156b0be8b41d693a14b157c5ac00bb08d8e3cb1de34c3936c400b30ce9451fa1ba1993b012d1d2750a3ffe21f44c8142003e3fd4d0c316370dbaad7b1a56569c42d1bf0e325e19f5c21207b2eea2a2c18bfa9dc136ca6da4217a75ece60ca5b7a95bc8aa13bcd88db00805c54657836250462435556ef222c274e990927e128ba635228a991978bff267211d37b2a2d80830fce722791d5096ccec3a5311a864e82c32ee2381f80285fd8995f58dab0ff351e4e4eb7bfc18ab3d672818e54ba6d300ca50056eefcaa2821004372e9b4f6a74c94b6f3c16cefb62029cfe893943f3f4ab568e41f3f2758e6ddaca9a8a59df58b7f62f2ed8d88a6c0c64701ef1ddf4c7d057864704ef93952202209, 0x1952ec2, 0x1b7530e, 0x1530a80, 0x2162654fdf5cfbd842786797b5cf6f727ba912bb13e550a384e8efb27ea171857b82be89ae247d62598f984d405f10b795762bdf20a83e7f06bac8a54b199d378e723e51271bb97919cf20ab7b51e5e9eebee82c55b9bcb9f75598b64649c4d01bb32c0b549d62c95e55a6c5e57ce107297edc2122afbe35085ec3483920e373ed690ecc89a98e73634f754c80015f85a80263b8c7d5e1e2a9fedc2996f6e887ee139893b403461ab9fec9530e863d369f0824ac189cf6e2258058b795637d7e69098e386e24227fe31d432dcfd25a8398db1f7e06e5478bee98347681dfdb3b94524f491177be614aada6ae7c58256b18e2b07d693f9b7755239a13884793dd619dbb5f9085018b8057a2cd5076ebafdcd90fd9ffe34cc15a8d3685f99a2a9eb720128a3027b2f129905ff25135ce2eea5241f11366c8364f4fc9c74ed9c8b5d01d059363ddabd0c48d09dbb5cd92585beb96eefcfd7e9150d2a987e36d65b5325209d8fb68415755dfe4b36afe39f89a52e750f3432ad1f5f960bf9f2709313b6aa1d3e62af6183e7ee0802e8e20304f846f6951f13cd54bf2403e218217094eab050d7494087976889fab860f7f83e0e382c2d9ae269d10347a8ed9f6371e31fda577ed25ed10e6fb62146cf3f79feb6889f1ca87a725831b76fc5dfbf3dccae49ccc9aea2dbedcc8e7ff83dd17985152b42765ef6223918d854a5e4e4cb30c5c0d6b4d2e7ff621de28813aec94a0832b4b8b7442f709771e62aee5ce661ba4062070f243c462dd2cf92994d923d95e8645982c344dbc8371002f3232604a72e1b6301195a9d8b010787343969ee4f062ead674d37c7e0f637644b0f1a27e8be8e863eb72f86b8092255a321bd9a610c2acf37a79ce1b100f23eac54f70d89cb3289cd3a561a27563dfcf7a3fd608be7e5c384c120d848f40780944883d5feefdd8e2a16f1602bbc4ecd050d4e32edb274a7fccb42bc52f22f2e380c04997cc3f9182eeb3c4b00b69ec8250ca7d1676ae2a04b09a5990b405e5c16904416fdb75b875809a3cae1e62348dd3cfd53ad520c1415d665dfcd8d39cac439871759da99704d9fc3da4046828a8ca84641e20a2b1ed30aec4e4891e5e97bd613b80d2e76c27c54f9b81807745589a1d98b39855d7532dd153f773d23a17e1e97856f43a7863e3e6053f3fa6f7374b0aef81f2f414a94826ae1840a1f8b0b35e245bbfb39384cb066046b757ac5298e762d366288ce1c6e3aa3bdfd6718d7644d7d1532402adb824259f1eb351842581ea6dd9cf68648220c9281b88ddf257300257719f0fca356c552f519eac39752ef3e0dbfd17abe06bb1a0608dfb659fd67c24e9f210a050c7, 0x1952ec2, 0x1c8b45cd122cbb37bfee840bb2d541b4940354267c6efaf63a741c6c86d6e15f72ba172b2c56e4ae3708d58472a0b38075c141f2544b767989756c59c494bcc02f754cda7da0e30922dea61735c8a4521f1d3a312559022db5e86e8213f9f0142ce315c9a54e58241d1fc7b8298a53967e2785f5c08d1b1d20bf30f4e7d85ed84a7100a40e07287cd0f092df3cd718753032f4962d2985bff40772f791e800e4b, 0x6e4eb4dee210641af5213f3595e54f87797e612e2857c06037ec6c35506bec4557d4514c6aa4074191b0778ef9a32ce4ec66041b1ec2d052d32d3b0dc7235b830205cf, 0x1286420, 0x1b70eca, 0x1530e64, 0xa86420, 0x85e13fa3af0d1df947abd1a208efdf9d593738a2f53548a2e2b56d86dc1a78b81691e0832f13b2d6d73399b9cd79a59c2044b, 0x1686420, 0x7117bc8375991437199dd0d9db584235a50dc6c49005e6af941a6c7cc4131e50654a426983bc842260832f5777fafc4bd320591c2f820b6989e75dee4134ad2b26fd6ba07db36c7be040e0b0556d9e940113f7de6da523320e9deed972118f9eb8da05cf49c0e462034bc91dbf82be43c7a424ce00fe964b937e9915c0a6cea43d85dfa1efc9efe55f4312634108fe470959ef23ba9db4461f39a1c365f4abf05e470b2bc510c9c4fe82e9873a0e7213196e9504c68e933320d8bf56568ff121aa086c5a7a7214478fb66a8a4c559e27ca0c3e1008a287ebf2d50b822a70f66d1cc7fb433a14c8f9cd99c0a553080128d, 0x8a5171b322c281e61a3254ff42d8f858830d8a16e0a53a4b368f55b55c1e571d54fac77b8f8df303e74523b41ecc60a1e3855b09396da4d098e80cd416486f622ffac3c05ee08819422ab48528724a4421adef6696bb4208c31c5c4c65763ddbe858df058acc1c27131dcd4890493516fa23fb93b6b4be6c23dceb9e9c360a03ad4536d7a96c5bccaa6eeeea1b1a3ca2bed96b134cf232e99d13ac5d2d7d7139eeca2521073ff0499d8dc61bc78c7b42be5c6f0d21f8da3443215eb0f16df30aea2da2ddb24f441d06875a4cc93f9355a37c5999c78ada4abb27f641273f57d54eb3bfada6167a4c3a3f92c6f2ec83e6356dd21432f2c461ea6df0adf402d36354ea4baeb504c8760e2b7511fb7f9100dfa09b22f1f9a2e8bc61efcae5059525ae609f61da8646f114d8795e07fb878296ec0fb6797474fcee1e2c35f05ef6acff642848ed25e77eebfc3f4b9a83e9ee81d9e4884af35b554bf6c7f2251709c322f02681c155b1b35a3546b2030c552bedab567d09073e02117c9ce641bf700bb33403bf54f39426910229ebdc4804db93cc59ae967a55a6a2487545b5f22850ae0fa601b5b2bf5c5dfe8a921a79a6d0007bfd734f2ad1a0e6d84b4630c732a373c807ce084d7c1a3556bfcea7102c681c19a791f03607ec46c28c065aaabb4bb40b70b386e941fd97386070f76fc0f55d105c309abf22ae356321f4d6ae8ea55a3fc93f1218444787cb658720da0f8239b80abae8f70112b3baa508aa03a7f16e173634f17fbb7be68747f121a1f1253e8caf79a0952db7e035dc5821f283999fab276bfbcaff5732d26cbbef7bbb4030c9, 0x1286420, 0x1530a80, 0x1b950ec, 0x1cad982edab9706eeff22895927c05d36a3227ef05543832e6b72f02f7b77d2c520b7a30df8abf0b53d2283575bec47a2fa7be9c17d5f7d84050d, 0x60a0d76d1da1cdcb6cc267c0b3494ce1a88e9e584cbaec5e2bec5f93e63bbe519d7dac3ae507292d15af852e30007153d345065437c5e5312aded6965fee62bca0a8e8aa18cf27dd81ad420b8cfcb74f9b3f164dc37a84861706821c34ad91852643e8210c5ee03f441cf9dcbcfe8d85d623949a807818c3c0fc0f8dc57157508bc66be9e4d02dc33585e4fa4fec7f5fdf72d7c79281932bca56cc4513fca66edec58adb8bd4820378d37748dcf50312fb2245370e54fc89469000e8d, 0x1c5f6937ef339b9c972fafb51b677cc9c416469853511eac9c9dc2438eff7a40f6c020e6a7943e47f118f5d254c565cd6eb02ba1ed9082ce64f1b3f82d366a1d1737f1d9203b6f4ca94ab167d454a29b75e881f0af0b828bfb266343322335c0680200b08e12e9090a21ebe3754abf966b0dad8e87ecb2e4f08619d7ef90c7a81797ba759a50d4c9e2f5f0a895e30f8779cae8c302a436b1828abdb34d973c5a0a71448d638994db98ea080d2bf5f6981cfbce2e421b7947f30cff8cbaef2c687bd18c608e74eedc6765a40d387e7061263a2cf591e802fdfb7102dabb98ff635ff21ad80d9a6ec39458f27348a25cce5fd98025fad6a9eac5e997d2ba4fae7676c5561cb8cc19f346c72f43d5b9e0e93e1396fdf87760ddfd2332af7d8b5bfe27610e0f457923beb3af58b1f8eba6d360d1579fbb4f61cb8f998d24ee8a154213c98335d49355c475194e5e27b82f17257a004f4b72e3ee27dfa006b76403e5fca0ca0ff45e59400a1070dcfec637a3e9886e81b1309e05411fe864bf602dc2f8b925902e14f21d576b760c694c6f4b3dc640b18f6329a7538f93dc1d0154ea5b86e6d923e1251c441bda8e8c0d5823aba02149, 0x1b950ec, 0xbf24cae4d1675ec06587ece65485c3b24c2f147d7c2f10d88c975106cabc61717b53ccf3910c6a6663f8c24318f435461450a9a910134c805daf1a8761d312f13d778b2b9ff046dac5ef769320eb019188b9cea934b87b11224ef9bd610baf2c8065d14506dbcb02a802058471eef96a7b6d39d239a6168f87b074dff793251e81b6aac7d104944dd5dec999bfe49e040c0f, 0x1530a80, 0x1a86420, 0x1530a80, 0x1a86420, 0x1886420, 0xa3563c5eecc621fa7faa3b2cbe94ae117bc0e3707892c894bc94945efa7455c891a1b2840fd4309180405, 0x1a86420, 0x1886420, 0x6b95237012ad60d4306aa25032540a1c264546c22ab4c0a158e524e8717af10b633450bbcbffc116f62a7b100ef6c8734b001983dff7e4c8ca90b1e7db14f512d73788ed6e615212a732e611855075ad2cc507b5ba4bf1e30faddcde2823bb3eccf01d1842e50cf658c328713968d3b8b989e99a77acf765b851b929dc082dbee5470e42c1386db222d896984870d755500142a764cf62566f942264289244934bdd0622830058228e4e048cc2c3fcc1ccc7e774a4d36259090d853cdb151eba0704e43f020646114b, 0x1530a80, 0x1a86420, 0x1a86420, 0x152ca80, 0x1b8eca0, 0x6aeca7a3fcbf20fdda6a4083f3d34b28765d138b5166c3842a382eeeebd1558cde7b6d854b31af83b57999f93c7f0a2cd8bbd3976c5e917f881199e3dd4571764b0a0bea75a438e9b16b5c5f305fd1c387964de23d9b49a31a8e6ebc0488be656061fdc5fe73dcec69f756d3a0971bc000a0d, 0x7c4fc0b85be02344fe04c23bdee8a3658d905c1e72ae56abb8cfe07196fd72f512160ec433b9eecc5fdf9f6c63e68d7a5e23c6e0cb9221dacc4cb3d258059a5b0629cffa471dec79aeb7eafdd0a38c8f10360575d942dd47defbe9ff91e7212b13255534827d14c5df1189cb3d1baacd56b86fbbede2fd4f951a664364da5437875c47f47487af1b94ae3eb40affce6ced1189b1f803968bf794c7c3d07fa666e369f1b2e3f719bee73d0e79aae4ad88a782133a0b73129335854cc2eb048214a60797ba8b4cf824aedf81ac7075990020cf27f454fd4493d8c5e975cacaca19625c1e79042d807f7633e7c473bee515aa772f4b24421b55d614a7b2f5b09d44de3466b34702490f36f93d08c6b75b004965bdb4bd4122ce710221ced9d00fb021ab5a83c5b65f1d9814db33a68b54721c2c983db8adcdd0f257499e6be0bcaea290b2147448a46305402c68866f82798b410ee382fc0c5f37992df0f433a3f113c96b056d43226bd6f4ab16640d47ae59dacfec243cd9691c93d051a17d5c7ae1a8def6efb49f97b72fe70505dc609f2db2f545f5ad07ae758324482eeaca6f280370d299d6eb5b96d1fd206cdb7b442b8e0111ede49b8af6435d06af532f1ecbc840a6140b515f2bb08aea980d50a7cc73318aff176c9fc1729ca701721d04443d40c7692b2700cf7a6a2eef8a27a0f141fefaab7bd78ee9dff1eb82dd3a3f61653741df0357c92d1a24d80d37ec3cfb45463264444b5d1225ffd87c2a94c8b5fcec19a20a6ef267771abb64b9046da68d4fb7676ce529d91cf4ecee88738e636cb625f55784ecdb599f65545b86e88a45066f0d85bb44dea202af6ccf499c7e690976884c3db8cfdc6998b42712068e5c50628cdfb8598d79399a6d3bd6a40576d92aaaa721f66fd58efa8ec298a80e7d37c2edfb6bf55538c09fb97633a25eefe1905e2ff57a985d1d526c0fe2e8af6709eaa91e2b680011d3e6e3a412a846191be98bd757898f23cca3e01fe26813ec41563a2983b6a0d334c3faef1636be16db62e1905726bd3c3ba4fe8d8e9bcb7e478f031e229165d2c88b7641dc8cdf7c013144ba40843de15156a2143ba8508bf8a3d4a58da74fc478393fa63c9bb7e8f465b4e675a00a2bdf638fee039f3144c22f6c346cf2d410739164d41539b78e00dd526f9d39888530d8415cfa8e1a8af72e5132f44241fa6337a3d33f9c7efcf0cf12860d946d622927164d67da9df4c1feed112d88caa063417ca6d35f1c5d95fe7737b5b8431b25299c92f59fe5b9f2093ffd8fe54092e3f24aca94b0e9b35fa6c4f58dc6fba554447509d00a1c984425c8ebd79316d507820e21e60b771e4353702250de5d2a65c76965cd4635933949ceb31af35d9ad8e9845d50b117bf9de29281b7a7722c159ceabe9571ed402e5b7c2fbf006bc4304acae60d0cede7f8343b5e29a66eb2701313ea6d8d63f4acc11839359aac689b05f0ad60cf3b110dc2b88d5c28111f4132216ebd1ab9f51b619807059262b7ffc812b44ee509b171dfbfd9273ace54fa36a987b79dfcef96ccf0e351eb7a82cf476baa95043acbffcb7ef251bc75611711caed7bad46753cbea6307c1dc3a7d359af5421263932a32b2877240efbc58d14bb8477a4e148e7b261f08a5e18f3fc5543b66feb25ef668de2cf7642b1d9bb55465e5471317fd82853b690d6e14c06584f176371cb72ba41d1cc6a74e70b2f6bc9ec2c7e89933cc639f3153af09c82cf30f1e8a7fa415a1221a3ef7fb36639c57c92c2daaee346ddd9e917d9b1b15375c45ff3718ce97ec024cab381aa1c351029d2fc49ff979cd0ed513608bc98f0f7e2b13d8ddac5fde9a05a5984bece466f1a0e17ab779669bd7eee28a639dfe214baf3141298e4a93fbb5948b30dff843adaebd9d0fde0f7f999ed7f1bf18a6a2ac79a04fa1ffef61527b9af8c7b327dde41ef4572ca04d751d75f1fbb0a7896899c8077dc32297b82d1cb8592aee4caa8738ac4089c8d618b066056da0c1271c4a7451d7f404b03cc5d84bd26665ec283c01ad8d76e24f659acbd9feea48f542b9cf696bd0aa59f5722e889baa884bda0959d860c26dbf091c9f2cfa2c50af801f94b3df217c6b4fc276a6cb55a2e14cf7c966b72a00a99d67bb5177ea2c3ac3d7bbddd0df8c6554b6e0c31d1cf4474c2d9ffc0c6e94e8ee3517b99a59bf6aab0e9f1b794ed5163ebe23f6ddc1daaf697c99ac38bb2b2f3c1f8a0d87839be5e0f03e0420e2fe6523f0df14d81ab02aa5785d12ffccf4bf710f874f32f272ad4c44a0b2b32b13443cfc418dfbc5be019b9e79adbace2245e6db71840d1845360dff4a0c25a4ae5f4260f6b37921e5119059475f17e59a6aa1d07d749a08f64453d6b1b8d3ed84fe56e4bf9827479388a919f16f72052739b7fc5ae197e75882e40ef3f2872583d8ff317173c340adc75b474c6cbb424f76d33571601932491083f77739dbf551693c4392174228bfd9fb2baf0212b88a697a3d1327c649ce663813aab364469f9e85baaa873448f34d1b35a9b7a685f332bb546c0e8d6084e0368d3fc3f23b51fcb804e25f5ca9a091ba76a4a3e47ac0d64f1c366beeff575346155c83978e22522eaf7bea75e214e57d1516a4341ef8e3ef1d5d70921178c6d76f589aa859c4934e689a1d9526faa148b03, 0x4c5a2b5583a3e35965627bf17848a6fca4ac2b54168917c7f176e3a35c6071d983a40acb3f1824e9e320099d9f550e31b73f1b733012b9c6967003aa7db43d2d9c9bf7644499f6126615559b72a78cf939c877c51ee5d1b9edea7c276dd97871ca844f0f7ecd8c3eaa784b56bae6927bd2f6a7d95f39ffddd7435dad48f8727250ff57cacc15eb12ea891b4ccdefb710994a41bb091867d83a2a3ab4a29caf1e337b9e9e7783c5ae041c4a02b07343e0b49272c32dab81858e1a8494478e6a0548d112cc932ebaf2d5269b14825051139461c4f8ccdf3440faa3cb31d962ddfd531302c012cb, 0x1b6a840, 0x1286420, 0x4a054b1ce84bf6466e8bfe777cad1e4e5156d8ca29578a0f39f473cf34601c3ec1211749935c954e8b8ceb8a11b5d59a3614996388658ed49e003fb0d4598df04c4d743e31232165e1baa25f62f7f84020bc7e31340bebfc3e12996e49a26bdafa481d6caf3e29cb2b263453537ae956c8615333fb106b2a19981101d3a64ad148833a24f49274e04e279e91c5336f4801f5361245b8be879aac82d4242c757d55d0571d2c0c18d9664a0b40412471670b0c7f43c4a63e004288a98daca06721f0fe33c3bc0753a13d3fb2621c090fb4284dcc738ec6a1d44002defbd8ab20d9c5fe6f112a570eebeb88f431269149ded09fac7b59da105a055595b6c44471e98603bdd09593181b6a8d59b3f51284cd5d51a5ed0a90bb14d5bf2b729445c9f357a32cba84ff6b48f7b60d36114facfcd08b1312d27044453d6caca885d62202ff4ed49421554780dd8f1a1258280d495a59094ca4f56705fa4bcdebb6968feca8de77c137bf245658551e79238b5b34e198bfccf61b607314735cf8b149813d24fd53d59b9815cdeffdb27cd50a57e5a0b154ce654bbd1bbc3c882deb6f412315ae5bea5d59be0e386c201b98367229d703ab15280ac8dfc68488226febcb010c20a7556cd2ef82467121822d0ba8eb37dd52287c58b8a65cb64a0958afd8f79f2cc02c09, 0x37ea0160d59404abea6954478191d85eea3c257565a7bd80ba9ec98566fdcb1f0620cf2262a1708c90690058db99cc40dcdc64de10020493, 0x1730e64, 0x1530a80, 0x1a86420, 0x28fe18ab8165c2206b4434bb649d3fd5cc202499dfbfe44c4dcf010941f3492d67e8815f492cc715a656f8304044b, 0x1530a80, 0xa64ec718eda54f15ce6e79c7313f03892f126dcbdd0da7b3592139082029197e2f5ac652e3b9f6db0d2a1b9d5b073ce8279866aed6ed562cc4713de013b4d8fc387d090d0de05fbb910b34dd7fa007d2d8b1937c1b4b8d9a31468974c6d4c81e19719c0ef19f45512b590a8a1afb1d9f119d2dbb1729edfbe43d88516ac39672a5a540ea23e01f41880d5a7ba56f400f6ea3376d785c45d295231ff9b4f32ddcfa139a8d0e8e1ade7d278ad0cdfcf706d3d9fc0c0b008a69d88dd7927d9a288b8198d9ecfd3b53ebda68d5e3e9ce425f258df626597b87b0a42abfa62a1be6cf1367fad3fcf4bce4d71090dca68ea23f98238462fb1348c9efffb3ee37d60c1bffa594507ff96e57854a590c108ab5447023c3b767f32b0f00cfdc9ecb16199360b76a59ebdd206a6a868d87dac1671690f155020afbe426f79da23ddcaff212adf08da6bbfeb8d092ae1be9532ef29febc0a14d7e6da219753a8b7bedc60745a00a8641d61bcc849271fcd7aa653fabf2a1979909b4d6a6fbd631d9d86383e50ccf72b958d3ed33bd22e19fe25ff41497bb86f1ae0c9bc547b9cdf4789c2b09abc76d075ab7f6f31ecda3d0d5cd30d85c5f57de891e58d6c83b051c1016289d7051c93b0875d688d1983d3fc5d59336b6f4269016708ce48e5a5a764d51f530650322fea8ac426cca40be02a49, 0x203e804965bafda9a357d3430b895c0b376cba1c205cf981bcdce04387eeb9914a89c2a4707bb3a3850cf1a189728801d6e9116d36d386cb6625855b3db6b089d7cb3c9271fad15ed700cdd40db8ca9b403f7f8ab5022a2a8612d69d3e6d2bad2902b0f2357e7deb68d95ca1fc31f6f006dabb702c54d0029e3ed011b41f28dff85aa9150b4fbc53cb753b571e3d63b34094cb08ddd75493e00e0fce02398c42a5a72de845e2970980f71d026a138327f1730134be279c801538c623ce3f6d70b304eaf2fbdc172f369538da726ad0c73c5e7ecc54353bae611932e0e89f242c53355d5b3956569008232819c2a1f1979a70d0054e50f1e0cf2c1a334d4cb63fd31c92397d7a777ab1cf3400c2b83313f32d194a6751ee327930b5fa3a8d40c50bfd0b979b5f7e7e11406f97843d325ec76aab4ba7ed066bea9b4fc8d8e9b01f2c5b5c148e768be22497f45af536002a854d79e0bb0fb696b7bcd1c1dbc79e9bc6df0f4d69a0b65aba1a04b0f04f038bd4552652b7c614c284cc87f8b21cc610bbc1314cf89bcb789062bacbe3bf7ed61e0e211c24e3e10bf28f29f496ae46ff22f6e82a543dbeb9ed9d7d6d98412c7dd8486e6a2794d10c043353bbf1cca0c1d39be7277f98bc6da2a02fdb25abd26f0013af63e8f4edcb23f91cd190c9f97da415d2957b94624973407f87c91cd79d2d97a6655190a6702e0dd151a5833d22ee401451c5758e1e7161737bdf78ee46b58c56bba5863f6ee24002e49, 0x9005d246ee1c22e653b45f2f0aa62fc2c4588b70bb04d79d95d1ea98f3c09fc9965c6f18a0487bfb166f85ee404f2e802449c62fc8faf26e085a740b1ff03bb8d64ac34eaa6748f266e019887e2f792855b8d307bb80160bbb903e9581695d77fdb206db3e6b10f7e368d3895a0991b24519385479fbd1f3da33ca4d44f491cf8f1ba2aff2d3dbca87f97823aea8d1a91f1c405b00cabdcba3f96c63cb1760e509c37b60ccfb6a577a1c236483df91eebf38e4d62bfe19cd2795d94c164f75e8b66ccf321a9ab439f6bde3b32084c447f8341931f344328d6ca741a8aec11f66b6233deff7974161f39064d9b2fe58bfd6096558fddbef36d47ff27c5f25db2c206168f9648e2e928950fd4994d522eff565c61c3c640c817a37d370eb21f6255544e1140257ca041621b9a0358d38c64d7a24494788f3d64242c7cfdc98a3da461049d825be0812fabe15a07128071b968684550cf09c1dd2f500fb6985242c9302dc86de0f71101a65253759c93d8a8277f493ff78ebeb0216285bac2702fabcea9459e73db519c36adb686363a56a3bee1da87a09ae29eb55bf28983d87113f55af2188773ab46f5229b81791a6afceba26f83b5e658982992c130fae324fca263f0b661ab28aff10786d80338ac863ef9e45ff229580f99a0f16adf206023b4e1a9b196f79483fe8efdcfd243d30021642491db885c1dd60624eb7b6f0485866f76d80e3e900e42d679a8b9c938f97c2b402ec9, 0x22ce41b36c9cd1829ae868a604717ccee7ebb1e634c9e936b58b9c750bad0f34ed3df67948ad412f5b477aaaa7c4fcddc50a5496f30201817d06a20589, 0x1b2c840, 0x1b9750c, 0x1b70a86, 0xa39de489b8b3258800148ef5ece219d2d4754e0c69dfd1094586c61f140b03939aa4fa16ac92309203ec24607127d17dafeec71a65b27727a7671e8cc63fe37b5b9a7c9a7bb003b1db8de3d773581cf22c0c05987a6f367f5d9791eebdb97fda51bbb8c4652337be14a93ed97fae62aac1a529ee88728f5a1c516f0f6383496b975e70736db0c2ef393e95adf481096135432f8df85366ac3d086342c271e920a5be3b32482e9113b356e562db4ba4746254db006f8cc3da46bc259e58109e9e04d3156af4cb3dd37b966ef499954c4a56a2b459b687c22aefaab044518caad6bc841c552401deb1acac8062c3341091ce6bf6658bedaf616f494666199e1692dd6739c85269b01514bf6af01f919dc018cb, 0x152a840, 0x1530a80, 0x810bd6143b83fb68606e9122fc3e1920993f3f426f5ad69ff47c45c897cd1a375e7f6ea5c3ea4808037491bc16a4ca25ee140601dc56f7e9000eb502ff1bee64d249c40be1dc8ff1dc661bb19a9b7ccf455176c1a21589eda66dea8ed249cb552cd592e3145608e16f52863eede8f076b3b7545659541b7e9cad6481eb47904921e49bc0a2b575de523292bd00afa4d4e6c820d8010802e516ea0c3969d502c9fedfb5658992a0eb7a70403144ea127bb5251ee83495cea22c0f520122d67a600ffa3f33d10b02c2993baa8856e361d8894ba756975af63e184d55d7008eae57aee497d366e3dbe3edb3034555100d378791d27f374589dcf1e20538ed68442d0ae52597da3a9838f42bf8dac2dd91210979cc014d8e1503af69101eedc4d84e136475440d8aed87dce4a1a73d917592cdc91a1f065c0cfa5cc53393a721482e5861b98bb7b5450f65704fe02977a766a543ab70d0c2a9d5b387b50a247964db5686b8fdaefe9883e305aeb10b51cdae51faa5a333ab4c1044b612a39935a2c4284314c537fde6bce667a938fbd9c22db5c688f0e0743785dff71aa8afb2f66a5f5df1e81c979f2f43d9e806cfc2fcd8e7500ca9cdab63a7a37a7d031128d4dff276d18c2981cbdf40eebc8717938a22983bfd33f440b61a3d7e761a196445e49ff560d0a963ea905284b7009c0b47f351a0e38cb3a770505f4a6dd4e74f9b049b4b2b1496e53b3aa46f3cac19139cc5545691dcc17bb2a199fddd8e759fed32dbd8b358269f3df1844e15b532793653f1f40665c89742f13929b81a4ee09a8a8c401ff4cd94ef7cf0f1bf5d15a0d5c52406aad4485f509bc9841d9cf97ebf4b93c314f914312da99be6546e3ea5777274a2ea82501d80dd06e8c3bf6ab715d1d8773400275fb6c278561c47aec9b67e5fefd0c5da32772a75f07b07ebf41ef20f2b03d71f25d2129660a4fce6cc4700b737758928dcc14b51de5f8ab16e19f65b726da944563f91dbb141fe752176599563dc6a74b5b12924af3f5b6329d6933b31ceeb618d8697688a5cfd07c03b47, 0x224bdcff375817e7ef396a73c2396cd6288c56c0f9fbb0578e426a8a71df565683786751899eb77608c6e789294f9b59df2875ca8bee750721c02aee4f023682a57768d7f57eb17b567f97abe8ae89f6c0f80af0a6517e7e35e775779152bb756f0407cf, 0x3fa7bd706262bf2d2ba0a4742c6c5f14ad6e63a94012cf2add2476b7bfbe91d81350b0e0ca6fdf164a209f059c84485702044d, 0x12ca840, 0x1a86420, 0x1a86420, 0x1a86420, 0x1b8ca20, 0x1886420, 0x1b9750c, 0xb1b6046ba8ab75074b4719806a39cfa9b605adbbe471fdfd623a8428198b8579a8efa654fe8d5c67c355df8a1e9519562be7b898785e76911d9e930a11b515414dfffd8600f0b8d0a9dd9b13b5d2c7377a99f2b20796984bd339f5338aa4a2030eb71f33488494fabfce5ccfbc0e3e07b4358d184e44d04de0237fb30897814d72733b3e08abd823dafda687d07f0f4d7af0962cf408466faa26a626f859b653a39f53839fbfa5740efc10999b1f25baa0b5afacf60c9124b961a8e231ca1e39bb60647aae5f6ad662d53e0dd596e8a4f76ee1c2398ca51bcaf60c9d45de400ba8f77685eb1fe9d26292a00e0163dbfa627e770cdf43e73e6ceebff07ec3037e641ae6f3c4368015cb, 0x1530a80, 0x197530e, 0x1b8ca20, 0x197530e, 0x10ea640, 0x1286420, 0x1b7530e, 0x1b52ec2, 0x197530e, 0x197530e, 0x71935713159dadbe8d1f051902c7759f6650a67d4cd715273ff6cf6b2921350dbbb911cdd43cee0fe6782da2c817f76dcd053ce667251dc182958321d42a3714f37afec75b45ac93aa3b850e8fe2da8eafb30fd7ec050911be23e7d0cd74fa185b53ae54f34e369692cf65c67777c45b00098d, 0x1b6a864, 0xca6420, 0x1970eca, 0x1686420, 0x170eca0, 0xb8b9668faab22d695d9810930cf6ab3b81eb5a0d3289edfdd4c2aac791f75be70e8520387, 0x1b90eca, 0x2bac23d01e7ec0cb605eb60c9ab6c85f79b8c94b6feb187b1bd20e4d743ff4aa33e503b3143a25eada07bff3365797678059c82070a6f7960204cf, 0x1970eca, 0x1970eca, 0xa86420, 0x795d6b7e822bf921b2a6ecbd478037fc67cfa031b2ba44f2c19c02566af0d0c909832ed12f11530abf8a1292a5e31dc5db24a7bb4b15e505fdc6ecc2549bcb5c17eae63b1cec4a583ab9dc6e0206cd, 0x1970eca, 0x50dbe9c0399d5069968742c4207a1636d7e1981b6df16d852e43574ef4cacf501796720bf80a27309cff1e523ba515f973fe73438e213ce2ba022eba6d50ac4a5a332863e19ea2584a91a14a02c1f2515669ce0ec58a6de33dab62dfa5ea5926da18c726530f41eeeca882e73333147cbabf46ae8e3a08a8e5251a9ee2cd90f6527895b89aabb9f91f4c25a44514aa5824f9bc3d00168e72c30a112791edf8d6404f1b83ea41b246068e093e6ce85d8e3dd9e9a65868019da7862830e597c8d1912449f2e520650cd115fb37540884e4166ec79fec870caae435f780ca9808b97b800f0d, 0x1b8ca20, 0x1b70eca, 0x1970eca, 0x1530a80, 0x1b70eca, 0x1970eca, 0x1530a80, 0x79260e60127937b07347d2d6a27d1b12119d293c29d96931beeae15bb65b51c2030b, 0x1b7530e, 0x6149ccf389ecd4147198098ff43c70fd8eaecf49ffcbbf8b9f57de2abb57a44005987bd51e4b5c00a42284de7566831877f1884648432e88dd8b48d8597fb543ee3199cd69daea902930a27f36fefe34ca8cc6257a25229b829f5b3091d14965c81c33c3069ce07df3b2c0513c4b79f774fc95c1f932a939dfe40f4381202e9cbb002a5ca19245a61c6c045ca62d730a97471710d6ba2179951122a9df66a71e2e28cf82233a1a09d459fd6a5fdf76596857b31a1bdece70a4da483b16a9bd10c15f6758c97e5d26abdf1956c5b0b13edd0bf3d1f50ec724a74e44edecd990889c495d791b5dc1bddfbb2624ebc3fa640c7fec0b595464dfd572603d68d79be8cfac1ce13574bade70a679b190009751077d1e929a8c2b5129a48c2b0b506d3ddc00d70c03f22a3ab77e8e662b538abc5ba487efe93df7bb9113ab01cf601f8cfc44108ea78deb6ab0ae9673c32d2e24b367c19ce5cce6cc33a06d7b00b2a7f4b9be98e36181063581266dd636b1644b63e5a32e0fd16b6c8d95f09802de8f23cadefb576fc972402489, 0x12ca840, 0x3cd09e27b60ffaf4dce717cb648f56fac0925efcb522443aedd0af7b24fbe032fa430983d6c95ed8460ba33f213eccb0d9655f4d6971e5b9dda84c003efe892c4897618303c5a8e05e336eab63d278f67b35c164ea372647d5a4add97ecc760647209928b71c54291a11dc7d29e11130a36fdfa2dbdd2add2bdfa22187d3caceedeed5b0f40814f11212df4cb06b185e5aa1afb3ab7dada5ac085d284bd7405f2c3c3cd58587f2645726b37e32701032c1a7610f1dee4ec316933b5ef5c88a255e338627fd0513254c6c6ad7b1f33e39f99b538dd49e30587cef9be66d229ac05df6d66622905c88507a9d20ab8238de01c51400148b, 0x1aa6420, 0x170ca62, 0x1530a80, 0x1b8ca20, 0x1b97530, 0x1aa6420, 0x4fe624c00828a35c1d52f1c0859a4b2190e025f3b9a86cb8a02020f, 0x22e6dc59896a2076ec6aa82f22b2daafbe5894983b3b7409bf74cbeff630d38863c076ada87c560b23ffc70eaece34ce43f888e06f063478fc7581fcf23049aa30d88186e3e045ff788e7813c4e300074d, 0x1b6a840, 0x2c6d48cd504d7c9ec2fe55622bad129b624e53f76192ddb3364582c26202c7, 0x2f81257e08327339407a94173058468c928bd55fca40a263c4cdd3ea9daef809966aa07c851faa5f00aa297eb132c05cba377439d27f7edf9785cf3f4d6dc4058b, 0x1aa6420, 0xb51e9a9d43a9bad8eb8d6177304b39dae219250d6370cdd6881d5413802fc1ccd71d82f76347f793c044044b15cabb00926c77ea359a348ed08f07491b65a46b3072e5cbbc11a7f9cd8d4497f2ad27b1f6a10da1ad6e9d6a0e6a1b911ac3c49f817f2d245b30b1fdbf6916a52eb38932b050467bd275c314f984512374dfc24adea60d3a74420b8b, 0x1530a80, 0x2091c882aa44be9ca9658c5ce74124e7d0da96eec54bd3ac2dcb0675e76d370c213ace06a765a702a5ea7f8f99e811c23c900cd9ceb46eb8224ac6ca4c34bad7831a1f81cbcc3b3a609a86fbcbccac3425c07c6534359f19274bf67874c404c28dd05747002a7f9f56fbe764494492008860b19dc1ef9621fa0ea18c6f988c6f650f89f51e79d61d878dcc070e97076e0b6d797445c5ff9e87052f597d1b08e7592bbb276317b3a03ed2c4492e86d458295cd15d2838b628b54971f5edcf72afbe7d72ea66a96f0797a8da94685761edfe9d07d31380b1577b1c47eb969f47007b30719af521491ac840fa2b2eba23deced1e81c66787f2f0006f38c88e3b695b771270a06687ea11ba80262c7f97bb2f7d9b53053960683026b84d093686fff27e5d8cecc20201496c059aa0db305183ebf9ba4f9b388e0cc9e50df7eab2d5c798adb74bdddbd0ae2b04b090a5c641911dbaa6a7e990e2c50d81f48d9889d0f32e64d5801991129fdb8361c5319cd9e1e7dde15b95df85eb9a1685f67c2cb9e76e5e08c1e366ac8454ed19824610d1003ecbb08b60d2a799a3279124933c3d25b303a24a3fb49dfa4a793de89da6ce7ee1854230a9b76b14b4c8a526fbcff134bc18126b6b5c38b0ff0e50de8aaf26891ffadb62b38d1e5e9ddf8eb552b786337690fbb42eef2aec6b51ba5ed0a210f19ab680d41fc438edc2ae480ee82fb03d3aadbd292e75e2b945601a8c16834d871a59afb6575d65a21bb4770136aac68e268f9fcc26426e3d7fdfefe017d2eee60d6b8b80b58d622bc7a61373111921a657f88210cc3d1d3126dad20f1de55f86d5884fce69deed969a128a945a9dd7f8bdbe596c4ddc7242816b19cb48cff0de2dc1638b03607, 0x24c40655f0138011f5f15003571f218260d9e5a79f1e1bc0603479c78f6782d5aad41b35468a45a8be39c165fcb8de00514440ee6ef966eeeb85d7cea5e83c31e67652565876be92b9ac78ac16214b96dc76b323fddd6d8b22d773a5cf39a46a3234ae7dc6037cf735e914d808ec4468e8880bb54599cc4bbd89203b6a9433ba80cd80621e2e6d010e6305a1cfbbf8561357bcc9634576b13777be0a6a43c53a8769dfc6c9612c6b397129a3a000fcb, 0x9f432c602d5fb03b074116d436309467c21cbfc25449129ff36cf62d4ebfb1220309, 0x1530a80, 0x4973d4953f6d1feaf3c1bedcf788ff2c04b811ad7f3319b4ef1a5bdf4710a5b588529cfbf36f05b24920003cf, 0x1b8a420, 0x1a86420, 0x1b72864, 0x1a86420, 0x1530a80, 0x1530a80, 0x1530a80, 0x1530a80, 0x1286420, 0x1970eca, 0x1530a80, 0x1970eca, 0x1686420, 0x1286420, 0x1bd588e7834623f647c0e26b9627b6140987ba2b7401825894ed7e8850320af53d905b3187f93c32b7c9c10a3c19daf0020411, 0xa86420, 0x1530a80, 0x1970eca, 0x16cd0a09e427ceaa66265f03229414ba688721f6b6f61e588a43ae1b0a389959e97aa0ec30abae130a81b305ffc8130c5a00c6a08cabf70325685930e6f8c0911b4a720f71974ae7a472acd988d1aa39f7ff5b2efe2246145f3d5acf4e8f623528812c2098b, 0x1970eca, 0x14ca840, 0x1b950ec, 0xa86420, 0x1970eca, 0x1a86420, 0x1b950ec, 0x1972864, 0x1970eca, 0x2ce7c2163a6e3a410aee42bee58c30e9014219b24b2471b9c56e114c749bb8c5e0ea93fc50f89d850b781e31a9084bcbcdb90e6cacefc6f171e2f7c4b53d3c945b1e8152f7c678af5fcb9d13e6adc75eef4fe16796fa27d4f08b699e3865535f98415e31faed6879cb4651d29a5371ced8d7b34326ee4027bcd5f18bf316464159f94d4aef6f6dea19d20fee06f56ed5fb4def443202b4fa7c92116f0d7be8a93d80624ecdc9671c2ad130466c866b6f5c88d626911333b8a1c8e0ac7f45412a97542b5a3a941af3ad87b1cdc9a88d6b74fc696823fc19f77e333bdc9d0bb64b310ec9708635a8fa45b23f1420f8449be02a1be09131b6e6b54a9d9620e0c58fdb6044e457afababdd6e5955ed4307cfcca11b4b83bdc4763b4e3bab43f5db54c461d75a6978c1219d4905cfa37f2b5d6a3589e9e392a1219ed5e3a6221ac92a15cd5eab43d552d8501e24358e781acf1e10d8b065554f784e46722f304c17d55c2b885221d89, 0x1b2c840, 0x1b97286, 0x81a4d5a21d04eda946748e9e8128c9343285a630927df3ff34e08b365d0c14d5dc4d64eea318ab3988b91d27a22ab4af8bccf86ffaec429c9b8a9454ebe7df9f4c86e8b4a638ea7f4767df606652e6e22f35e5601e3b8e5680ab50b14a7b7ff36f9374a2e1bba2270688da9ec11447b5d88608ff53d0cbe3dd402092c830624bcd13bb57c043329511ae816bed35c725164903774031117062fe69c06158ec43465083a5e8466832eca6b7c262000e4d, 0x1a86420, 0xa80eac4d44c4ebba8adbef240a116c234f55503d554ccf24075d404abf17eaa7f0b20dd03e2285998f31066b3518902354660b0e6e05303a3eaf50bcfa2643a614010ad0d79a6d2d7d57317d8df63f3d4711da24f81311ca1eb5461b5c05885e942eedf69adb5b678dedc0907873841c412056cbd289840a4b, 0x32d7173ef3a3ee718cf7a297c8e4be8352b49f6afe1eba5f9aeb1d36153d682e9fda1b5dfc5481f3be7a4affe6c8d2381daaa71624f5a5613be31e684c823dce936d0f8631d163c49246b653cd6fd66f33ff634c1da5a9e2ef67e5dcc53f73eaf6329e15a9412ba669caf765694ee9d07ef6bfde23501c05544d7e500a31c7f6effbc6ebd958b30ec8b7b025a6a0a9649c9e0a92bbb1e6d7f3f047304e9ef37c4da1456c20f89, 0x1530a80, 0x1b8eca0, 0x1686420, 0xa86420, 0x1b97530, 0x3896c7a757c94da0d6dfbe264348a1cfbe102588bd7798b773e0f0195e622f4cd4865c194a422e90170003cf, 0x354ec006b0ea5ca03327b878800ce83875af5e1a78cbcf78be024fd546be81dbf7eba51ffe1692fe4158a1fb82ff40d75b2ff0cfb97b0b1f3b19435d0149d35fe8622b9612914806bd2f47beb62e6b41eedf6fddeba535bc4802c74684bc21a2ffbeb56db96b983d0e14a017adfed26d0b41821ebc7b40feb1ffd97c9656716e496a81a8bffaa6afef46d8ba4e0f8c9e6a218c5cde06577a75e07e6a9b4301411153319ccc784a53b2cd4d3698d19331280da94f75edc088ba2390c37c1521f54229a1faa7dfa2a7673934175cabcc8ae8ae583ae1e03870f957132b8601e3cc7bbe300140b, 0x1b68620, 0x52fd240c7e919c24c719bde362c30af733c54c12301303f4f65582eb3e83b157bd9d674bf83e7ec40059a6a0d4b45e48c38a0fe2847dda7b826e1559650ecab9015cda893ce973ecf1aa60805ed68b2ab4e2491a8452f19d8b6b47fb417ce1c7ea9efe78984caa297c4983b67d4eb79854a9b889bd9c07c8805af1f601639fa8f90b3cc9a28e4c80849ade3b3040f3fb28150bc4aa5d32acabb95e3bfc71b7f9f11bac2b111e59658c2e2844ee5a714ef93cde5af0ab483348dc60ecf70d9371aec38fd90c1570dd027473e9004e4ac9dceacd008b62c52eed74bc0bacf019d9eca5c75f7396ce9c9356377268c1120c113e62175c85e057d76e51a8517f3cc8b7f08aec616e279b2763e148f211e5345c05b5cf7d2a670d5e29c94600d0d51287f7a5b54a03809ce15ade6d801eb7fab248a2b55e01b09, 0x16ca620, 0x3d1a8ab9f074b4d6ddb2eb6a6d183baa04275096b496dbc84024b, 0x1286420, 0x1b970a6, 0x1530a80, 0x156d8bdf0b0655edcc4f4bece38877d7669142e20478e7ae8aa4bd681734a75b4ed89264f1c00bdee4a4040393, 0x1b6a840, 0x1686420, 0x1b70a80, 0x1286420, 0x1686420, 0xa86420, 0x1686420, 0x1686420, 0x1686420, 0x1970eca, 0x1530a80, 0x1a86420, 0x1730e64, 0x1972864, 0x1886420, 0x1530a80, 0x1b72864, 0x1286420, 0x152ca80, 0x1530a80, 0x1530a80, 0x1530a80, 0x1530a80, 0x1d60d37ff04b71a1a79baeac03cff6bf95a370400002231f26a981ceb6d00c35a62f612ff65e677365e2c9a12fb5da4a2bf180d0c9ea6b0c94f8e902089089337dd0925212b9bbd5a595489bccfc3789a7fe83fd4851e45480258a82912a6e0f5e08536749a90be6dd5dd8d34441acfec505a344c2ab9175e90b2cadbf3603675105728d233ed47d2df16474cbf63ccd974f18ed48e46030a3b4c79e4b4544f2e0112dba77ca7ff9599c138d5bbe2d4581702da5518b9e56fb16d1897fe5c7b62811ab621e7f57ca7dbd912baeaeab3b0b804afa09643c18c7bd23093941228510422e47544cacbbbaa836da4a4416ce42dd12c2cfa05cc112a88f58db47ade2355f088a96ec2b1563971496df5c8defabe828f6b6e5c5fc9a4af552fd3d745c768b422f483fe839e37645c0ca3e5fb121b66b107a08254d5c7d5cd455b481ae3ab878afd01c065a5e0ddcfc2a5a53d11af8177135cf1492eae18d7f1c6dc19217dd39ea76357cf1a1641d09, 0x2536588d6098af296e974c5a0ab8c9f545f72c9c68463f02ab37b9b298bdc8cf15b088f142034b, 0x1530a80, 0xa86420, 0x6478a3f08bf0ad834dd2b350cab10d5e51b54aea3e1daec21acde091e1b86470e72eb4b506dc478ac63411764a42f4f49dda643d968172647ce283456b3628a9e19812cb0ee850cd3ca310352c3c1aee7bf5f071cf9bba84d8a3bc22ab09024ef148ee6db27cc5fd5b4e1bab461fc42869ea567fa4a75762a43541abcba0ccfeea2fcc88486a69b77f2a3f4727b419d350eb660ec1236d0ed431a5fb2ac79a445cb022201e27f9bf75da0a107a9a0b7ab9cfede2f4c14a26b74d344e21a40b64a7b2b0b05aa9ef5e020f8d, 0x1530a80, 0x10ca620, 0x1686420, 0x1b97528, 0x10ca620, 0x1530a80, 0x1886420, 0x1b70a80, 0x1a86420, 0x967539f683259244e73cf2bd9e75023490efe793dd03482f142b94ab9cc1ba56472280059c3a179f4b42e8eca8618c2f9c90e5f248354f247881e3259850b820cc11e9496c3797bbcf3cf5256e0d283b48afeea02ebd3319fef83556e4570593de3527b053abca32be297cfad250ebbb2f4f9a88f1979e4859c4f563e9d90995c1672762c5550d4302b6e2b4f6e5090d6685930cda205f8cfa5958806b028ffee23558271c86b44c1bae19e593cea4ac0e7d5fdf172ca3fcdade26adf2da9664f627843f4a0a36cdcece59db29f663be111d39eabbf6394acfc73a8ba1b18c07e42eb7e9bad5984f3c20e2fe6a98c3eb2485b4d51df88bb467286b7cd9b731220aed52cde7daad10d8a41f781e7a04495d305439dc7743e1d5cb13e44873cf98e6022f77fc96753367f9e12cf522efca6ffb4cf9cebd5eecc2834921dc47b8fff9429614c32e7ddc980fdd240d29d1cee9c50ff5abcf6c5a30e37947b28db5285f00de64a92819a401ecb, 0x1686420, 0x1286420, 0x1686420, 0x1686420, 0x1a86420, 0x1972864, 0x13a24d09e8639a5c3085c7c00f40af9b1464dfbe8af1cceccd22054a527e5a7a063cf8aa753f32929965923b35efe83528340ecb560fdd3dff8f0517940f40a7fd2004bd35db6b004fc4fedb1eeb3ae4e30d67247eef2945f122b5dd20361bbf5f63cba4fb6f92aa4a31f25238b0ea5cc8b17e6e5276aeb6f812ee02094f, 0x1b92864, 0x14eca80, 0x1530a80, 0x7467aeaec6e28e0fd53b7dfd368aa95ca5997dfaa9c08bd7b9bb1f51e20e55b4e8d92922c4b17a6220d5383cb058a4ab32e9898837f6b987c91ea9970d1d28818faadc6c930477866b56a3764b459d097929490486531ce78cfcc7666db8b7b3ad44adfc174701e97cf1c8fe5b81c1d6d80994f0b97b4304ffea57e1d909ac18b97561503fceb73cda405bdd6e9f1d26e0f935e3092e5f703ae0e4638c6d54a6ec30abaf003973fa3bef6b29ec05362cc0ceeccdb1e235938440c9f5070e7199ebbf91b462e669c22155fde320d0a414d3441a51d21adeb10d5deceba15c6355c3391396782497e5bd02de04f2dc354d4aa45f705b28089a453bae1d55206d5e0af4e637d6c36115229bcf6e66a3c0c8801cbb3fdb08cc831b64a36d070393f05f8ca042d0e36eca7adcdac05bb32e6638de4d7ed29288657e473a46a06dc6f2b4d9bd255b02794e3df67453084b841cc9, 0x1aa6420, 0xa86420, 0x1b52864, 0x1a86420, 0x1530a80, 0x1286420, 0x1286420, 0x1530a80, 0x1286420, 0x1a86420, 0x1b750ec, 0x1686420, 0x1b72864, 0x2a2a31c00913acd0b2ebe607c57fddb8de8cf3be838697d4aa4f9b353995a040ffbfa33764b07481ccf744479261b6386afaf89d73817fce629b9de1469d5d5b003997ee36abc360aab306c887f3b98ecc9eb927f9cd2b777540fa11139b52cde71f8c8e9f8e6e9af6943586fa124fc389a830e4ae60b24c8b7ef971d56932d59eaab0daf7d16ce6e12b8fbb75ab15e9b9f1eddc457e1e17c86245d000e0d, 0x9e412cf2306f9c7d6fd4200f595b3d48de2a3b55b02c6f1e15488eadc5c9971d15f93887a9cbcaa5f6ed04e4224ad689c8676b9dc1e648f5871ebe9daf517c8e8986d25e9950acd842d82612526cc0078b, 0x1b72864, 0x1b97286, 0xc25c93c2f56358b41c794df9987004aa822c858cfdac20bf1dd48dab01934a7127da99f7e41ea7abf1d391600449, 0x18b62684657fc717e5ab525972fefe1bcb1a8b5c4251c72ee1f648805583b5c414d2946da8ff618250efe0fcc8d3c19c2e728fbd5266a294488dea2790af404d549126c947e94e8927b5a886d6ee0c35632eae859d9dcf8172857eaa9b3622cfb899acfc654bd5ff033968a00db50e602d13470917f9e08f8593b9770f5e3e5e6dd593502110ed0a06ecf4805fa5c4c6940307fd524626a570458c5f8961f5edd32040b8f, 0x4e5f3e7989eb10f7f665c91b5be85587d7d2043ecf6b08abbac6d9ef8e5b8bbc94c40349, 0x1b8ca20, 0x1b8ca20, 0x1a86420, 0x170ea40, 0x1530a80, 0x1b70eca, 0x1530a80, 0x1530a80, 0x1b2c840, 0x1b970a0, 0x1b97286, 0x1686420, 0x1b7530e, 0x1aa6420, 0x2fe4221c2d9060548cde90f8be37feda18f6e630d3c907d834f2fe67f6f21ba9f63ba34e7324fce86b96251f115405ae5794e003e7a651a6e903bef08c51055d5e2d803be9ad1bedaa07df82198e1a969a9591dc995f212ebd08f2b2dd40644b5bc6f62e23d2af31fbcfe58aa9d0ded880bb5895f99800a0d, 0xd27a335d4da782fc0cd0f8b903ab3269aebcda444138ddbec1b83a2e046e4e1c7a62de247b676a6eeb3e568031c89e02044f, 0x1b70eca, 0x1886420, 0x1a86420, 0x1b52ec2, 0x1b2c840, 0x1886420, 0x1b88642, 0x1a86420, 0x1530a80, 0x1972e64, 0x1a86420, 0x197530e, 0x1a86420, 0x6e9d00febdab82f953bbf15871378537d3876662be64585726e3274d43ec46a3510fe4c46f36ea24a84e445c62f066463083fc608297b81008a1b4ceb0ab89c226d1b41b127d3d8f6fe708e3343635c384aae5f0bca28584d5d19d144f14f24073a233e0408cb, 0x1530a80, 0x16ca620, 0x1530a80, 0x1530a80, 0x1b7530e, 0x1530a80, 0x1b8eca0, 0x1b90eca, 0x1b70eca, 0x1b70eca, 0x1530a80, 0x1aa6420, 0x1aa6420, 0x1b9750c, 0x1530a80, 0x1b97530, 0x1530a80, 0x12ea640, 0x1b70eca, 0x21af32489a02414f31d766fe7a9e28bd7f7e53303df1a2b2fdf5294acb635095161c6d2ecf5126a1da75613fe30020411, 0xf0d8c9b203f21dcb67ac14b2205408fd02de5dd823bd06292bcded0c1b6a51ca53f43cf33691520203cb, 0x1728640, 0x56b75deece3c9ca713d8a67f366951baed8e2072a9fb5e82a377a3a878c30bb8c88028c373fbb9ff3935adec5dc8ff5d33f17d1d338dcc9f691f52909b44022b6b2e2bf0b5fca9f8cf199a0a0ec5c9406d1bee85fcc7e32bdceaec1053d7ac8b74efc7986b8d5bb6d04be22bd68cd83cc988a7ec59b0d7895165c097525edd6624acd4692c14bb4134d4ae12689639e089a5b30752bb54ea3fdd52fd9c1fb91adfc96ec82120a689a3f225bcec33806c411f6f419d079e363d635ed085dbb0386bb51318d8176384f71f02957eccaf9453342e2e56e5aa1dd2aa65cb62b1fa95e06fd3cb82133dbfec78b4219921f1e07dc30da8cb43def97097836c08f4e305e023d3bd5faab699b973f400d7cf59a7872561bdcda542267d72ddc02f683d84c684178b, 0x1b88420, 0x130ea64, 0x1530a80, 0x1b8ca20, 0x1686420, 0x1b950ec, 0x1aa6420, 0x1a86420, 0x1b6a840, 0x1a86420, 0x1286420, 0x1b68620, 0x1b2c840, 0x1aa6420]

-- Even codes pack six distinct independent indices. Odd codes supply the
-- original extension witness for a graph surviving this test.
def idx (w i : ℕ) := Nat.land (Nat.shiftRight w (Nat.mul 4 i)) 15

noncomputable def six (M w : ℕ) := allB (fun i =>
  Nat.ble (idx w i) 13 && allB (fun j => Nat.beq i j ||
    (!(Nat.beq (idx w i) (idx w j)) && !(tb M (Nat.add (Nat.mul 14 (idx w i)) (idx w j))))) 6) 6

noncomputable def check (M w : ℕ) : Bool :=
  if Nat.mod w 2 = 0 then six M (Nat.div w 2) else segR Tb 14 6 [M] [Nat.div w 2] 0 1

def Valid (M : ℕ) := NoCfg 14 6 M ∨ ∃ w, six M w = true

theorem block (a c : ℕ) (h : run check c (dropL a L14) (dropL a codes) = true) :
    Rng Valid L14 a (a+c) := by
  refine rng_run (fun M w hw => ?_) h
  unfold check at hw
  split at hw
  · exact Or.inr ⟨_, hw⟩
  · exact Or.inl ((segR_sound (by norm_num) (by norm_num) hw) 0 (by decide) (by decide))

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem verified : ∀ M ∈ L14, Valid M :=
  Rng.mem (((block 0 8 (by decide +kernel)).trans
    ((block 8 8 (by decide +kernel)).trans
    ((block 16 8 (by decide +kernel)).trans
    ((block 24 8 (by decide +kernel)).trans
    ((block 32 8 (by decide +kernel)).trans
    ((block 40 8 (by decide +kernel)).trans
    ((block 48 8 (by decide +kernel)).trans
    ((block 56 8 (by decide +kernel)).trans
    ((block 64 8 (by decide +kernel)).trans
    ((block 72 8 (by decide +kernel)).trans
    ((block 80 8 (by decide +kernel)).trans
    ((block 88 8 (by decide +kernel)).trans
    ((block 96 8 (by decide +kernel)).trans
    ((block 104 8 (by decide +kernel)).trans
    ((block 112 8 (by decide +kernel)).trans
    ((block 120 8 (by decide +kernel)).trans
    ((block 128 8 (by decide +kernel)).trans
    ((block 136 8 (by decide +kernel)).trans
    ((block 144 8 (by decide +kernel)).trans
    ((block 152 8 (by decide +kernel)).trans
    ((block 160 8 (by decide +kernel)).trans
    ((block 168 8 (by decide +kernel)).trans
    ((block 176 8 (by decide +kernel)).trans
    ((block 184 8 (by decide +kernel)).trans
    ((block 192 8 (by decide +kernel)).trans
    ((block 200 8 (by decide +kernel)).trans
    ((block 208 8 (by decide +kernel)).trans
    ((block 216 8 (by decide +kernel)).trans
    ((block 224 8 (by decide +kernel)).trans
    ((block 232 8 (by decide +kernel)).trans
    ((block 240 8 (by decide +kernel)).trans
    ((block 248 8 (by decide +kernel)).trans
    ((block 256 8 (by decide +kernel)).trans
    ((block 264 8 (by decide +kernel)).trans
    ((block 272 8 (by decide +kernel)).trans
    ((block 280 8 (by decide +kernel)).trans
    ((block 288 8 (by decide +kernel)).trans
    ((block 296 8 (by decide +kernel)).trans
    ((block 304 8 (by decide +kernel)).trans
    ((block 312 8 (by decide +kernel)).trans
    ((block 320 8 (by decide +kernel)).trans
    ((block 328 8 (by decide +kernel)).trans
    ((block 336 8 (by decide +kernel)).trans
    ((block 344 8 (by decide +kernel)).trans
    ((block 352 8 (by decide +kernel)).trans
    ((block 360 8 (by decide +kernel)).trans
    (block 368 3 (by decide +kernel))))))))))))))))))))))))))))))))))))))))))))))))) (by decide +kernel)

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
theorem coverage : Cov 14 L14 :=
    (cov_step (by norm_num) (by decide +kernel : L13.length = 224) ((s13 0 30 (by decide +kernel)).trans
    ((s13 30 24 (by decide +kernel)).trans
    ((s13 54 27 (by decide +kernel)).trans
    ((s13 81 29 (by decide +kernel)).trans
    ((s13 110 43 (by decide +kernel)).trans
    ((s13 153 47 (by decide +kernel)).trans
    ((s13 200 24 (by decide +kernel)))))))))
    (cov_step (by norm_num) (by decide +kernel : L12.length = 106) ((s12 0 25 (by decide +kernel)).trans
    ((s12 25 36 (by decide +kernel)).trans
    ((s12 61 45 (by decide +kernel)))))
    (cov_step (by norm_num) (by decide +kernel : L11.length = 46) ((s11 0 46 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L10.length = 25) ((s10 0 25 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L9.length = 14) ((s9 0 14 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L8.length = 9) ((s8 0 9 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L7.length = 6) ((s7 0 6 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L6.length = 4) ((s6 0 4 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L5.length = 3) ((s5 0 3 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L4.length = 2) ((s4 0 2 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L3.length = 1) ((s3 0 1 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L2.length = 1) ((s2 0 1 (by decide +kernel)))
    (cov_step (by norm_num) (by decide +kernel : L1.length = 1) ((s1 0 1 (by decide +kernel)))
    (cov_one))))))))))))))

theorem rejectSix {C : SimpleGraph (Fin 21)} {v : Fin 21} {M w : ℕ} {f : ℕ → Fin 21}
    (ha : ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set _) → J.card ≤ 6)
    (hf : Fit C v 14 M f) (hw : six M w = true) : False := by
  have row (i : Fin 6) := Bool.and_eq_true_iff.mp (allB_iff.mp hw i.val i.isLt)
  have bound (i : Fin 6) : idx w i.val < 14 := Nat.lt_succ_of_le (Nat.ble_eq.mp (row i).1)
  have pair (i j : Fin 6) (hne : i ≠ j) : idx w i.val ≠ idx w j.val ∧
      M.testBit (14 * idx w i.val + idx w j.val) = false := by
    have h := allB_iff.mp (row i).2 j.val j.isLt
    have hn : i.val ≠ j.val := fun e => hne (Fin.ext e)
    simp [tb_eq, Nat.beq_eq, hn] at h
    exact ⟨fun e => Bool.eq_false_iff.mp h.1 (Nat.beq_eq.mpr e), h.2⟩
  let g : Fin 6 → Fin 21 := fun i => f (idx w i.val)
  have inj : Function.Injective g := by
    intro i j e
    by_contra ne
    exact (pair i j ne).1 (hf.1 _ (bound i) _ (bound j) e)
  let J := Finset.univ.image g
  have outside (x) (hx : x ∈ J) : x ≠ v ∧ ¬ C.Adj v x := by
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    exact (hf.2.1 _).mpr ⟨_, bound i, rfl⟩
  have fresh : v ∉ J := fun h => (outside v h).1 rfl
  have hJ : C.IsIndepSet (insert v J : Finset (Fin 21)) := by
    intro x hx y hy ne
    simp only [Finset.mem_coe, Finset.mem_insert] at hx hy
    rcases hx with rfl | hx
    · rcases hy with rfl | hy
      · exact absurd rfl ne
      · exact (outside y hy).2
    rcases hy with rfl | hy
    · exact fun e => (outside x hx).2 e.symm
    obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨j, -, rfl⟩ := Finset.mem_image.mp hy
    intro e
    have h := (pair i j (fun eq => ne (congrArg g eq))).2
    rw [hf.2.2 _ (bound i) _ (bound j) e] at h
    contradiction
  have h := ha _ hJ
  rw [Finset.card_insert_of_notMem fresh, show J.card = 6 by
    rw [show J = Finset.univ.image g from rfl, Finset.card_image_of_injective _ inj]; simp] at h
  omega
end Six
end OpenTarget

open OpenTarget

private theorem occurrence (C : SimpleGraph (Fin 21))
    (hmax : Maximal (fun D : SimpleGraph (Fin 21) => D.CliqueFree 3) C)
    (hα : ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set _) → J.card ≤ 6) : Occ C := by
  have hC := hmax.prop
  have hm : ∀ u v, u ≠ v → ¬ C.Adj u v → ∃ w, C.Adj u w ∧ C.Adj v w :=
    fun _ _ => BBHFinite.saturation_witness hmax
  have ha : ∀ J : Finset (Fin 21), C.IsIndepSet (J : Set _) → J.card ≤ 7 :=
    fun J hi => (hα J hi).trans (by decide)
  have h6 (v : Fin 21) : C.degree v ≤ 6 := by
    rw [← C.card_neighborFinset_eq_degree]
    apply hα
    simpa only [coe_neighborFinset] using C.isIndepSet_neighborSet_of_triangleFree hC v
  have h7 : ∀ v, C.degree v ≤ 7 := fun v => (h6 v).trans (by decide)
  by_contra ho
  obtain ⟨v0, hv0⟩ : ∃ v, C.degree v ≤ 5 := by
    by_contra! high
    obtain ⟨v, -, hv⟩ := Finset.exists_min_image Finset.univ (fun v => C.degree v) ⟨0, Finset.mem_univ _⟩
    replace hv : ∀ w, C.degree v ≤ C.degree w := fun w => hv w (Finset.mem_univ _)
    have hd : C.degree v = 6 := (h6 v).antisymm (high v)
    have hc := nonN_card C v
    obtain ⟨M, hM, f, hf⟩ := fit_of (show (nonN C v).card = 14 by omega)
      (goal_of hC ha ho Six.coverage subset_rfl (by omega))
    rcases Six.verified M hM with h | ⟨w, hw⟩
    · exact ho (occ_of_noCfg hC hm h7 ha hv hd h hf)
    · exact Six.rejectSix hα hf hw
  obtain ⟨c15, c16, c17, c18, g15, g16, g17⟩ := all_checked
  replace c16 := c16 c15
  replace c17 := c17 c16
  replace c18 := c18 c17
  obtain ⟨v, -, hv⟩ := Finset.exists_min_image Finset.univ (fun v => C.degree v) ⟨v0, Finset.mem_univ _⟩
  replace hv : ∀ w, C.degree v ≤ C.degree w := fun w => hv w (Finset.mem_univ _)
  have hc := nonN_card C v
  have h5 := (hv v0).trans hv0
  by_cases hd : C.degree v ≤ 2
  · obtain ⟨W, hW, hWc⟩ := Finset.exists_subset_card_eq (show 18 ≤ (nonN C v).card by omega)
    obtain ⟨M, hM, -⟩ := goal_of hC ha ho c18 hW hWc
    rw [List.eq_nil_of_length_eq_zero (show L18.length = 0 by rw [L18, nfN_eq]; rfl)] at hM
    simp at hM
  obtain h | h | h : C.degree v = 5 ∨ C.degree v = 4 ∨ C.degree v = 3 := by omega
  · obtain ⟨M, hM, f, hf⟩ := fit_of (show (nonN C v).card = 15 by omega) (goal_of hC ha ho c15 subset_rfl (by omega))
    exact ho (occ_of_noCfg hC hm h7 ha hv h (g15 M hM) hf)
  · obtain ⟨M, hM, f, hf⟩ := fit_of (show (nonN C v).card = 16 by omega) (goal_of hC ha ho c16 subset_rfl (by omega))
    exact ho (occ_of_noCfg hC hm h7 ha hv h (g16 M hM) hf)
  · obtain ⟨M, hM, f, hf⟩ := fit_of (show (nonN C v).card = 17 by omega) (goal_of hC ha ho c17 subset_rfl (by omega))
    exact ho (occ_of_noCfg hC hm h7 ha hv h (g17 M hM) hf)

private theorem mask : ∀ i j : Fin 11, i < j →
    (158495020111019088292975255562 : ℕ).testBit (i.val * 11 + j.val) = false →
    (i.val, j.val) ∉ tl := by decide

theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro C ht _ ha
  let fam : Set (SimpleGraph (Fin 21)) := {D | D.CliqueFree 3}
  obtain ⟨D,hCD,hmax⟩ := fam.toFinite.exists_le_maximal (show C ∈ fam from ht)
  obtain ⟨f,hf⟩ := occurrence D hmax (fun J hj => ha J fun x hx y hy hxy h => hj hx hy hxy (hCD h))
  have avoid (i j : Fin 11) (h : i < j)
      (hb : (158495020111019088292975255562 : ℕ).testBit (i.val * 11 + j.val) = false) :
      ¬ C.Adj (f i) (f j) := fun e => mask i j h hb (hf i j h (hCD e))
  refine ⟨⟨⟨f, ?_⟩, f.injective⟩⟩
  intro i j he
  refine ⟨f.injective.ne he.1, ?_⟩
  rcases lt_or_gt_of_ne he.1 with h | h
  · exact avoid i j h (by simpa only [min_eq_left h.le, max_eq_right h.le] using he.2)
  · exact fun e => avoid j i h (by simpa only [min_eq_right h.le, max_eq_left h.le] using he.2) e.symm
