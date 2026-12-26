import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1
import Mathlib
-- Credit: @wholien, unbalanced row enumeration and embedding certificates.
-- Credit: @kumagi, balanced case generator, soundness and prefix bound adapted from
-- https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/Erdos1182.erdos_1182.variants.small_values.R2.H2.R1.H2.R2.H1.R1.H3.R1.H1.R1.H2.lean
/- The light rows have weights 2, 3, or 3 and 3. Enumerate sorted columns
for each weight profile, filtering disallowed light-row intersections.
The certificate checks the additional edge between the two light endpoints. -/
open Finset SimpleGraph
open scoped BigOperators
namespace LightRows
def wt (k : Fin 3) (i : Fin 5) : Nat :=
  if k = 0 then (if i = 0 then 2 else 4) else if k = 1 then (if i = 0 then 3 else 4) else (if i.val < 2 then 3 else 4)
def rowCount (L:List Nat) (i:Fin 5):Nat:=(L.filter fun r=>r.testBit i.val).length


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem rowCount_cons (a:Nat) (L:List Nat) (i:Fin 5):rowCount (a::L) i=(a.testBit i.val).toNat+rowCount L i:=by
  cases h:a.testBit i.val <;> simp [rowCount,h,Bool.toNat] <;> omega


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem rowCount_le (L:List Nat) (i:Fin 5):rowCount L i≤L.length:=List.length_filter_le _ _


set_option synthInstance.maxSize 512 in
def colValid (w : Fin 5 → Nat) (L : List Nat) : Bool := decide (
  (∀ x∈L,31-x∉L) ∧ (∀ i j:Fin 5,i≠j→∃ x∈L,x.testBit i.val≠x.testBit j.val) ∧
  (∀ i j:Fin 5,i≠j→ w i≤3→ w j≤3→∀ x∈L,¬(x.testBit i.val=true ∧ x.testBit j.val=true)) ∧
  (∀ i j:Fin 5,w i≤3→ w j=4→
    (∃ x∈L,x.testBit i.val=true ∧ x.testBit j.val=true) ∧
    (∃ x∈L,x.testBit i.val=true ∧ x.testBit j.val=false)))

def colGen : Nat→Nat→(Fin 5→Nat)→List (List Nat)
  | 0,_,rem=>if ∀ i,rem i=0 then [[]] else []
  | n+1,lo,rem=>
      ((List.range 31).filter fun r=>decide (lo≤r ∧ ∀ i:Fin 5,(r.testBit i.val).toNat≤rem i ∧ rem i-(r.testBit i.val).toNat≤n)).flatMap
       fun r=>(colGen n r (fun i=>rem i-(r.testBit i.val).toNat)).map (r::·)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem colGen_complete (L:List Nat) (lo:Nat) (rem:Fin 5→Nat)
    (hs:L.Pairwise (·≤·)) (hlo:∀ r∈L,lo≤r) (hhi:∀ r∈L,r<31)
    (hcount:∀ i,rowCount L i=rem i):
    L∈colGen L.length lo rem:=by
  induction L generalizing lo rem with
  | nil =>
    have he:∀ i:Fin 5,rem i=0:=fun i=>by simpa [rowCount] using (hcount i).symm
    simp [colGen,he]
  | cons r R ih =>
    have hR:(r::R).Pairwise (·≤·):=hs
    have htail:R.Pairwise (·≤·):=List.pairwise_cons.mp hR |>.2
    have hlow:∀ x∈R,r≤x:=List.pairwise_cons.mp hR |>.1
    have hhigh:∀ x∈R,x<31:=fun x hx=>hhi x (List.mem_cons_of_mem _ hx)
    have hr:∀ i:Fin 5,(r.testBit i.val).toNat≤rem i ∧ rem i-(r.testBit i.val).toNat≤R.length:=by
      intro i
      have h:=hcount i
      rw [rowCount_cons] at h
      have hh:=rowCount_le R i
      omega
    have ht:∀ i:Fin 5,rowCount R i=rem i-(r.testBit i.val).toNat:=by
      intro i
      have h:=hcount i
      rw [rowCount_cons] at h
      omega
    rw [List.length_cons,colGen]
    apply List.mem_flatMap.mpr
    refine ⟨r,List.mem_filter.mpr ⟨List.mem_range.mpr (hhi r List.mem_cons_self),decide_eq_true ⟨hlo r List.mem_cons_self,hr⟩⟩,?_⟩
    exact List.mem_map.mpr ⟨R,ih r _ htail hlow hhigh ht,rfl⟩

def colPrefix (w : Fin 5 → Nat) (a b:Fin 16):List (List Nat):=
  if a.val≤b.val then
    ((colGen 5 b.val (fun i=>w i-rowCount [0,a.val,b.val] i)).map fun L=>[0,a.val,b.val]++L).filter (colValid w)
  else []

def colEdge (cols:List Nat) (i j:Fin 18):Bool:=
  let a:=min i.val j.val
  let b:=max i.val j.val
  (if a<8 then
    if b<8 then false
    else (cols[a]?.getD 0).testBit ((b-8)/2) == decide (b%2=0)
  else decide (a≠b ∧ (a-8)/2=(b-8)/2)) ||
    decide (i≠j ∧ 8 ≤ i.val ∧ 8 ≤ j.val ∧ i.val%2=0 ∧ j.val%2=0 ∧
      (cols.filter fun r=>r.testBit ((i.val-8)/2)).length≤3 ∧
      (cols.filter fun r=>r.testBit ((j.val-8)/2)).length≤3)

def certMap (c:Nat) (i:Fin 10):Fin 18:=Fin.ofNat 18 (c/18^i.val)

def colCert (a:List Nat×Nat):Bool:=decide (Function.Injective (certMap a.2) ∧
    ∀ i j:Fin 10,i<j→(72057645653176374:Nat).testBit (i.val*10+j.val)=false→colEdge a.1 (certMap a.2 i) (certMap a.2 j)=false)

def remFit (r n:Nat) (rem:Fin 5→Nat):Bool:=
  let f (i:Fin 5):Bool:=let b:=(r.testBit i.val).toNat; b≤rem i && rem i-b≤n
  f 0 && f 1 && f 2 && f 3 && f 4


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem remFit_iff (r n:Nat) (rem:Fin 5→Nat):remFit r n rem=true↔∀ i:Fin 5,(r.testBit i.val).toNat≤rem i ∧ rem i-(r.testBit i.val).toNat≤n:=by
  unfold remFit
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro h i
    fin_cases i <;> tauto
  · intro h
    have h0:=h 0;have h1:=h 1;have h2:=h 2;have h3:=h 3;have h4:=h 4
    tauto

def remZero (rem:Fin 5→Nat):Bool:=(rem 0==0)&&(rem 1==0)&&(rem 2==0)&&(rem 3==0)&&(rem 4==0)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem remZero_iff (rem:Fin 5→Nat):remZero rem=true↔∀ i,rem i=0:=by
  simp only [remZero,Bool.and_eq_true,beq_iff_eq]
  constructor
  · intro h i;fin_cases i <;> tauto
  · intro h;have h0:=h 0;have h1:=h 1;have h2:=h 2;have h3:=h 3;have h4:=h 4;tauto

def fastGen : Nat→Nat→(Fin 5→Nat)→List (List Nat)
  | 0,_,rem=>if remZero rem then [[]] else []
  | n+1,lo,rem=>
    ((List.range 31).filter fun r=>decide (lo≤r) && remFit r n rem).flatMap fun r=>
      (fastGen n r (![rem 0-(r.testBit 0).toNat,rem 1-(r.testBit 1).toNat,rem 2-(r.testBit 2).toNat,rem 3-(r.testBit 3).toNat,rem 4-(r.testBit 4).toNat])).map (r::·)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem fastGen_eq (n lo:Nat) (rem:Fin 5→Nat):fastGen n lo rem=colGen n lo rem:=by
  induction n generalizing lo rem with
  | zero=>simp [fastGen,colGen,remZero_iff]
  | succ n ih=>
    rw [fastGen,colGen]
    have hfil:(List.range 31).filter (fun r=>decide (lo≤r) && remFit r n rem)=
      (List.range 31).filter (fun r=>decide (lo≤r ∧ ∀ i:Fin 5,(r.testBit i.val).toNat≤rem i ∧ rem i-(r.testBit i.val).toNat≤n)):=by
      congr 1
      funext r
      apply Bool.eq_iff_iff.mpr
      simp [remFit_iff]
    rw [hfil]
    congr 1
    funext r
    rw [ih]
    congr 2
    funext i
    fin_cases i <;> rfl

def fastPrefix (w : Fin 5 → Nat) (a b:Fin 16):List (List Nat):=
  if a.val≤b.val then
    ((fastGen 5 b.val (![w 0-rowCount [0,a.val,b.val] 0,w 1-rowCount [0,a.val,b.val] 1,w 2-rowCount [0,a.val,b.val] 2,w 3-rowCount [0,a.val,b.val] 3,w 4-rowCount [0,a.val,b.val] 4])).map fun L=>[0,a.val,b.val]++L).filter (colValid w)
  else []


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem fastPrefix_eq (w : Fin 5 → Nat) (a b:Fin 16):fastPrefix w a b=colPrefix w a b:=by
  unfold fastPrefix colPrefix
  rw [fastGen_eq]
  congr 4
  funext i
  fin_cases i <;> rfl

def fastCert (a:List Nat×Nat):Bool:=
  decide (List.ofFn (certMap a.2)).Nodup &&
    (List.finRange 10).all (fun i=>(List.finRange 10).all fun j=>
      if i<j then (72057645653176374:Nat).testBit (i.val*10+j.val) || !colEdge a.1 (certMap a.2 i) (certMap a.2 j) else true)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem fastCert_sound (a:List Nat×Nat) (h:fastCert a=true):colCert a=true:=by
  unfold fastCert at h
  obtain ⟨hi,hm⟩:=Bool.and_eq_true_iff.mp h
  apply decide_eq_true
  refine ⟨List.nodup_ofFn.mp (of_decide_eq_true hi),?_⟩
  intro i j hij hb
  have h1:=List.all_eq_true.mp hm i (by simp)
  have h2:=List.all_eq_true.mp h1 j (by simp)
  simp [hij,hb] at h2
  exact h2


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem fastAll_sound (L:List (List Nat×Nat)) (h:L.all fastCert=true):L.all colCert=true:=by
  exact List.all_eq_true.mpr fun a ha=>fastCert_sound a (List.all_eq_true.mp h a ha)

def symGate (w:Fin 5→Nat) (a b:Nat):Prop:=
  ∀ i j:Fin 5,i<j→w i=w j→
    (a.testBit j.val=true→a.testBit i.val=true) ∧
    (a.testBit i.val=a.testBit j.val→b.testBit j.val=true→b.testBit i.val=true)


set_option maxHeartbeats 12000000 in
set_option maxRecDepth 30000 in
theorem coverage (w : Fin 5 → Nat) (hw : w 4 = 4) (L:List Nat) (hlen:L.length=8) (hs:L.Pairwise (·≤·))
    (hzero:L.head?=some 0) (hhi:∀ x∈L,x<31) (hbal:∀ i,rowCount L i=w i) (hv:colValid w L=true)
    (hg:symGate w (L[1]?.getD 0) (L[2]?.getD 0)):
    ∃ a b:Fin 16,a≤b ∧ symGate w a.val b.val ∧ L∈colPrefix w a b:=by
  cases L with
  | nil =>simp at hlen
  | cons z L =>
    simp at hzero
    subst z
    cases L with
    | nil=>simp at hlen
    | cons a L=>
      cases L with
      | nil=>simp at hlen
      | cons b R=>
        have hlenR:R.length=5:=by simp at hlen;omega
        have hab:a≤b:=(List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).1 b List.mem_cons_self
        have htail: R.Pairwise (·≤·):=(List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).2).2
        have hlow:∀ x∈R,b≤x:=(List.pairwise_cons.mp (List.pairwise_cons.mp (List.pairwise_cons.mp hs).2).2).1
        have hhigh:∀ x∈R,x<31:=fun x hx=>hhi x (by simp [hx])
        have hb16:b<16:=by
          by_contra! h
          have hb31:b<31:=hhi b (by simp)
          have hf:∀ x∈R,x.testBit 4=true:=by
            intro x hx
            have hx1:=hlow x hx
            have hx2:=hhigh x hx
            have hbit:∀ x:Fin 32,16≤x.val→x.val.testBit 4=true:=by decide
            exact hbit ⟨x,by omega⟩ (show 16≤x by omega)
          have hRcount:rowCount R 4=5:=by
            unfold rowCount
            change (R.filter fun r=>r.testBit 4).length=5
            rw [List.filter_eq_self.mpr hf,hlenR]
          have H:=(hbal 4).trans hw
          rw [rowCount_cons,rowCount_cons,rowCount_cons,hRcount] at H
          omega
        let a':Fin 16:=⟨a,by omega⟩
        let b':Fin 16:=⟨b,hb16⟩
        refine ⟨a',b',hab,hg,?_⟩
        have hrem:∀ i,rowCount R i=w i-rowCount [0,a,b] i:=by
          intro i
          have h:rowCount ([0,a,b]++R) i=w i:=hbal i
          have he:rowCount ([0,a,b]++R) i=rowCount [0,a,b] i+rowCount R i:=by simp only [List.cons_append,List.nil_append,rowCount_cons];simp [rowCount];omega
          rw [he] at h
          omega
        have hm:=colGen_complete R b (fun i=>w i-rowCount [0,a,b] i) htail hlow hhigh hrem
        rw [hlenR] at hm
        unfold colPrefix
        change _∈(if a≤b then _ else [])
        rw [if_pos hab]
        apply List.mem_filter.mpr
        exact ⟨List.mem_map.mpr ⟨R,hm,rfl⟩,hv⟩



def Result (k : Fin 3) (a b : Fin 16) :=
  ∃ D:List (List Nat×Nat),D.map Prod.fst=colPrefix (wt k) a b ∧ D.all colCert=true


set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_0_0 : Result 0 0 0 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_0_1 : Result 0 0 1 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_0_2 : Result 0 0 2 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_0_3 : Result 0 0 3 := by
  refine ⟨[([0,0,3,12,22,26,29,30],200747974472),([0,0,3,14,20,26,29,30],201290280524),([0,0,3,14,22,24,29,30],201834475784)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_0_6 : Result 0 0 6 := by
  refine ⟨[([0,0,6,9,23,26,28,30],201698409390),([0,0,6,11,21,24,30,30],201698409390),([0,0,6,11,21,26,28,30],201698409390),([0,0,6,13,19,24,30,30],201698409390),([0,0,6,13,19,26,28,30],201698409390),([0,0,6,15,17,26,28,30],201698409390)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_0_7 : Result 0 0 7 := by
  refine ⟨[([0,0,7,10,20,25,30,30],201290280524),([0,0,7,10,22,25,28,30],200747986136),([0,0,7,12,18,25,30,30],201290292188),([0,0,7,12,22,25,26,30],200747974472),([0,0,7,14,18,25,28,30],201290292188),([0,0,7,14,20,25,26,30],201290280524),([0,0,7,14,22,25,26,28],201084405090)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_0_14 : Result 0 0 14 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_0_15 : Result 0 0 15 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_1_1 : Result 0 1 1 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_1_2 : Result 0 1 2 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_1_3 : Result 0 1 3 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_1_6 : Result 0 1 6 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_1_7 : Result 0 1 7 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_1_14 : Result 0 1 14 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_1_15 : Result 0 1 15 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_2_2 : Result 0 2 2 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_2_3 : Result 0 2 3 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_2_4 : Result 0 2 4 := by
  refine ⟨[([0,2,4,9,23,24,30,30],201698409390),([0,2,4,9,23,26,28,30],201698409390),([0,2,4,11,21,24,30,30],201698409390),([0,2,4,11,21,26,28,30],201698409390),([0,2,4,13,19,24,30,30],201698409390),([0,2,4,13,19,26,28,30],201698409390),([0,2,4,15,17,24,30,30],201698409390),([0,2,4,15,17,26,28,30],201698409390)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_2_5 : Result 0 2 5 := by
  refine ⟨[([0,2,5,8,20,27,30,30],200747986136),([0,2,5,8,22,27,28,30],200747986136),([0,2,5,10,20,27,28,30],200747986136),([0,2,5,10,22,27,28,28],200747986136),([0,2,5,12,16,27,30,30],201290292188),([0,2,5,12,18,27,28,30],201290292188),([0,2,5,12,22,24,27,30],201084405413),([0,2,5,14,16,27,28,30],201290292188),([0,2,5,14,18,27,28,28],201290292188),([0,2,5,14,20,24,27,30],201084405413),([0,2,5,14,22,24,27,28],201084405413)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_2_6 : Result 0 2 6 := by
  refine ⟨[([0,2,6,9,23,24,28,30],201698409390),([0,2,6,9,23,26,28,28],201698409390),([0,2,6,11,21,24,28,30],201698409390),([0,2,6,11,21,26,28,28],201698409390),([0,2,6,13,19,24,28,30],201698409390),([0,2,6,13,19,26,28,28],201698409390),([0,2,6,15,17,24,28,30],201698409390),([0,2,6,15,17,26,28,28],201698409390)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_2_7 : Result 0 2 7 := by
  refine ⟨[([0,2,7,8,20,25,30,30],200747986136),([0,2,7,8,22,25,28,30],200747986136),([0,2,7,10,20,25,28,30],200747986136),([0,2,7,10,22,25,28,28],200747986136),([0,2,7,12,16,25,30,30],201290292188),([0,2,7,12,18,25,28,30],201290292188),([0,2,7,12,20,25,26,30],201084405090),([0,2,7,12,22,25,26,28],201084405090),([0,2,7,14,16,25,28,30],201290292188),([0,2,7,14,18,25,28,28],201290292188),([0,2,7,14,20,25,26,28],201084405090)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_2_12 : Result 0 2 12 := by
  refine ⟨[([0,2,12,15,17,20,26,30],201698409390),([0,2,12,15,17,22,24,30],201698409390),([0,2,12,15,17,22,26,28],201698409390)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_2_13 : Result 0 2 13 := by
  refine ⟨[([0,2,13,14,19,20,24,30],201696624798),([0,2,13,14,19,20,26,28],201696624798),([0,2,13,14,19,22,24,28],201696624798)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_2_14 : Result 0 2 14 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_2_15 : Result 0 2 15 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_3_3 : Result 0 3 3 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_3_4 : Result 0 3 4 := by
  refine ⟨[([0,3,4,8,18,29,30,30],399107159864),([0,3,4,8,22,26,29,30],399107159864),([0,3,4,10,16,29,30,30],399649465916),([0,3,4,10,20,26,29,30],399649465916),([0,3,4,10,22,24,29,30],399441806213),([0,3,4,12,18,26,29,30],399107159864),([0,3,4,12,22,26,26,29],399107159864),([0,3,4,14,16,26,29,30],399649465916),([0,3,4,14,18,24,29,30],399441806213),([0,3,4,14,20,26,26,29],399649465916),([0,3,4,14,22,24,26,29],399441800705)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_3_5 : Result 0 3 5 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_3_6 : Result 0 3 6 := by
  refine ⟨[([0,3,6,8,16,29,30,30],399441805890),([0,3,6,8,20,26,29,30],399441806213),([0,3,6,8,22,24,29,30],399441806213),([0,3,6,10,20,24,29,30],399441806213),([0,3,6,12,16,26,29,30],399441806213),([0,3,6,12,18,24,29,30],399441806213),([0,3,6,12,20,26,26,29],399441800705),([0,3,6,12,22,24,26,29],399441800705),([0,3,6,14,16,24,29,30],399441806213),([0,3,6,14,20,24,26,29],399441800705),([0,3,6,14,22,24,24,29],399441800705)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_3_7 : Result 0 3 7 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_3_12 : Result 0 3 12 := by
  refine ⟨[([0,3,12,12,18,22,26,29],399441800705),([0,3,12,14,16,22,26,29],399441800705),([0,3,12,14,18,20,26,29],399441800705),([0,3,12,14,18,22,24,29],399441800705)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_3_13 : Result 0 3 13 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_3_14 : Result 0 3 14 := by
  refine ⟨[([0,3,14,14,16,20,26,29],399441800705),([0,3,14,14,16,22,24,29],399441800705),([0,3,14,14,18,20,24,29],399441800705)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_3_15 : Result 0 3 15 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_6_6 : Result 0 6 6 := by
  refine ⟨[([0,6,6,9,23,24,26,28],201698409390),([0,6,6,11,21,24,24,30],201698409390),([0,6,6,11,21,24,26,28],201698409390),([0,6,6,13,19,24,24,30],201698409390),([0,6,6,13,19,24,26,28],201698409390),([0,6,6,15,17,24,26,28],201698409390)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_6_7 : Result 0 6 7 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_6_8 : Result 0 6 8 := by
  refine ⟨[([0,6,8,11,16,21,30,30],201086189682),([0,6,8,11,18,21,28,30],201086189682),([0,6,8,11,21,22,24,30],201698409390),([0,6,8,11,21,22,26,28],201698409390),([0,6,8,13,16,19,30,30],201086189682),([0,6,8,13,19,20,26,30],201698409390),([0,6,8,13,19,22,24,30],201698409390),([0,6,8,13,19,22,26,28],201698409390),([0,6,8,15,17,18,28,30],201698409390),([0,6,8,15,17,20,26,30],201698409390),([0,6,8,15,17,22,26,28],201698409390)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_6_9 : Result 0 6 9 := by
  refine ⟨[([0,6,9,10,16,23,28,30],201084405090),([0,6,9,10,18,23,28,28],201084405090),([0,6,9,10,20,23,24,30],201084405090),([0,6,9,10,20,23,26,28],201084405090),([0,6,9,12,16,23,26,30],201084405090),([0,6,9,12,18,23,24,30],201084405090),([0,6,9,12,18,23,26,28],201084405090),([0,6,9,12,20,23,26,26],201084405090),([0,6,9,14,16,23,26,28],201084405090),([0,6,9,14,18,23,24,28],201084405090),([0,6,9,14,20,23,24,26],201084405090)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_6_10 : Result 0 6 10 := by
  refine ⟨[([0,6,10,13,16,19,28,30],201086189682),([0,6,10,13,19,20,24,30],201698409390),([0,6,10,13,19,20,26,28],201698409390),([0,6,10,13,19,22,24,28],201698409390),([0,6,10,15,17,18,28,28],201698409390),([0,6,10,15,17,20,24,30],201698409390),([0,6,10,15,17,20,26,28],201698409390),([0,6,10,15,17,22,24,28],201698409390)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_6_11 : Result 0 6 11 := by
  refine ⟨[([0,6,11,12,16,21,26,30],201084405090),([0,6,11,12,18,21,24,30],201084405090),([0,6,11,12,18,21,26,28],201084405090),([0,6,11,12,21,22,24,26],201696624798),([0,6,11,14,16,21,24,30],201084405090),([0,6,11,14,16,21,26,28],201084405090),([0,6,11,14,18,21,24,28],201084405090),([0,6,11,14,21,22,24,24],201696624798)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_6_14 : Result 0 6 14 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_6_15 : Result 0 6 15 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_7_7 : Result 0 7 7 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_7_8 : Result 0 7 8 := by
  refine ⟨[([0,7,8,10,20,22,25,30],399441806213),([0,7,8,10,22,22,25,28],399441806213),([0,7,8,12,18,22,25,30],399441806213),([0,7,8,12,22,22,25,26],399441806213),([0,7,8,14,18,20,25,30],399441806213),([0,7,8,14,18,22,25,28],399441806213),([0,7,8,14,20,22,25,26],399441806213)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_7_9 : Result 0 7 9 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_7_10 : Result 0 7 10 := by
  refine ⟨[([0,7,10,10,20,20,25,30],399441806213),([0,7,10,10,20,22,25,28],399441806213),([0,7,10,12,16,22,25,30],399441806213),([0,7,10,12,18,20,25,30],399441806213),([0,7,10,12,18,22,25,28],399441806213),([0,7,10,12,20,22,25,26],399441806213),([0,7,10,14,16,20,25,30],399441806213),([0,7,10,14,16,22,25,28],399441806213),([0,7,10,14,18,20,25,28],399441806213),([0,7,10,14,20,20,25,26],399441806213)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_7_11 : Result 0 7 11 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_7_14 : Result 0 7 14 := by
  refine ⟨[([0,7,14,14,16,18,25,28],399441806213),([0,7,14,14,16,20,25,26],399441806213)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_7_15 : Result 0 7 15 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_14_14 : Result 0 14 14 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_14_15 : Result 0 14 15 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case0_15_15 : Result 0 15 15 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group0_0 (b : Fin 16) (hab : 0 ≤ b) (hg : symGate (wt 0) 0 b.val) : Result 0 0 b := by
  fin_cases b
  · exact case0_0_0
  · exact case0_0_1
  · exact case0_0_2
  · exact case0_0_3
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 0 4) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 0 5) hg).elim
  · exact case0_0_6
  · exact case0_0_7
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 0 8) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 0 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 0 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 0 11) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 0 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 0 13) hg).elim
  · exact case0_0_14
  · exact case0_0_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group0_1 (b : Fin 16) (hab : 1 ≤ b) (hg : symGate (wt 0) 1 b.val) : Result 0 1 b := by
  fin_cases b
  · exact ((by decide : ¬(1:Fin 16) ≤ 0) hab).elim
  · exact case0_1_1
  · exact case0_1_2
  · exact case0_1_3
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 1 4) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 1 5) hg).elim
  · exact case0_1_6
  · exact case0_1_7
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 1 8) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 1 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 1 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 1 11) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 1 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 1 13) hg).elim
  · exact case0_1_14
  · exact case0_1_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group0_2 (b : Fin 16) (hab : 2 ≤ b) (hg : symGate (wt 0) 2 b.val) : Result 0 2 b := by
  fin_cases b
  · exact ((by decide : ¬(2:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(2:Fin 16) ≤ 1) hab).elim
  · exact case0_2_2
  · exact case0_2_3
  · exact case0_2_4
  · exact case0_2_5
  · exact case0_2_6
  · exact case0_2_7
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 2 8) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 2 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 2 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 2 11) hg).elim
  · exact case0_2_12
  · exact case0_2_13
  · exact case0_2_14
  · exact case0_2_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group0_3 (b : Fin 16) (hab : 3 ≤ b) (hg : symGate (wt 0) 3 b.val) : Result 0 3 b := by
  fin_cases b
  · exact ((by decide : ¬(3:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(3:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(3:Fin 16) ≤ 2) hab).elim
  · exact case0_3_3
  · exact case0_3_4
  · exact case0_3_5
  · exact case0_3_6
  · exact case0_3_7
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 3 8) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 3 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 3 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 3 11) hg).elim
  · exact case0_3_12
  · exact case0_3_13
  · exact case0_3_14
  · exact case0_3_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group0_4 (b : Fin 16) (hab : 4 ≤ b) (hg : symGate (wt 0) 4 b.val) : Result 0 4 b := by
  fin_cases b
  · exact ((by decide : ¬(4:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(4:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(4:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(4:Fin 16) ≤ 3) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 4 4) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 4 5) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 4 6) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 4 7) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 4 8) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 4 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 4 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 4 11) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 4 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 4 13) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 4 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 4 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group0_5 (b : Fin 16) (hab : 5 ≤ b) (hg : symGate (wt 0) 5 b.val) : Result 0 5 b := by
  fin_cases b
  · exact ((by decide : ¬(5:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(5:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(5:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(5:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(5:Fin 16) ≤ 4) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 5 5) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 5 6) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 5 7) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 5 8) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 5 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 5 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 5 11) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 5 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 5 13) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 5 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 5 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group0_6 (b : Fin 16) (hab : 6 ≤ b) (hg : symGate (wt 0) 6 b.val) : Result 0 6 b := by
  fin_cases b
  · exact ((by decide : ¬(6:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(6:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(6:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(6:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(6:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(6:Fin 16) ≤ 5) hab).elim
  · exact case0_6_6
  · exact case0_6_7
  · exact case0_6_8
  · exact case0_6_9
  · exact case0_6_10
  · exact case0_6_11
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 6 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 6 13) hg).elim
  · exact case0_6_14
  · exact case0_6_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group0_7 (b : Fin 16) (hab : 7 ≤ b) (hg : symGate (wt 0) 7 b.val) : Result 0 7 b := by
  fin_cases b
  · exact ((by decide : ¬(7:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(7:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(7:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(7:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(7:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(7:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(7:Fin 16) ≤ 6) hab).elim
  · exact case0_7_7
  · exact case0_7_8
  · exact case0_7_9
  · exact case0_7_10
  · exact case0_7_11
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 7 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 7 13) hg).elim
  · exact case0_7_14
  · exact case0_7_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group0_8 (b : Fin 16) (hab : 8 ≤ b) (hg : symGate (wt 0) 8 b.val) : Result 0 8 b := by
  fin_cases b
  · exact ((by decide : ¬(8:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(8:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(8:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(8:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(8:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(8:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(8:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(8:Fin 16) ≤ 7) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 8 8) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 8 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 8 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 8 11) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 8 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 8 13) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 8 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 8 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group0_9 (b : Fin 16) (hab : 9 ≤ b) (hg : symGate (wt 0) 9 b.val) : Result 0 9 b := by
  fin_cases b
  · exact ((by decide : ¬(9:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 7) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 8) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 9 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 9 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 9 11) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 9 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 9 13) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 9 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 9 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group0_10 (b : Fin 16) (hab : 10 ≤ b) (hg : symGate (wt 0) 10 b.val) : Result 0 10 b := by
  fin_cases b
  · exact ((by decide : ¬(10:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 7) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 8) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 9) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 10 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 10 11) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 10 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 10 13) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 10 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 10 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group0_11 (b : Fin 16) (hab : 11 ≤ b) (hg : symGate (wt 0) 11 b.val) : Result 0 11 b := by
  fin_cases b
  · exact ((by decide : ¬(11:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 7) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 8) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 9) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 10) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 11 11) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 11 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 11 13) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 11 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 11 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group0_12 (b : Fin 16) (hab : 12 ≤ b) (hg : symGate (wt 0) 12 b.val) : Result 0 12 b := by
  fin_cases b
  · exact ((by decide : ¬(12:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 7) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 8) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 9) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 10) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 11) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 12 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 12 13) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 12 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 12 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group0_13 (b : Fin 16) (hab : 13 ≤ b) (hg : symGate (wt 0) 13 b.val) : Result 0 13 b := by
  fin_cases b
  · exact ((by decide : ¬(13:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 7) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 8) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 9) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 10) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 11) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 12) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 13 13) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 13 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 0) 13 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group0_14 (b : Fin 16) (hab : 14 ≤ b) (hg : symGate (wt 0) 14 b.val) : Result 0 14 b := by
  fin_cases b
  · exact ((by decide : ¬(14:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 7) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 8) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 9) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 10) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 11) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 12) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 13) hab).elim
  · exact case0_14_14
  · exact case0_14_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group0_15 (b : Fin 16) (hab : 15 ≤ b) (hg : symGate (wt 0) 15 b.val) : Result 0 15 b := by
  fin_cases b
  · exact ((by decide : ¬(15:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 7) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 8) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 9) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 10) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 11) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 12) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 13) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 14) hab).elim
  · exact case0_15_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_0_0 : Result 1 0 0 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_0_1 : Result 1 0 1 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_0_2 : Result 1 0 2 := by
  refine ⟨[([0,0,2,13,21,27,30,30],203676828688),([0,0,2,13,23,25,30,30],203676828688),([0,0,2,13,23,27,28,30],203676828688),([0,0,2,15,21,25,30,30],203676828688),([0,0,2,15,21,27,28,30],203676828688),([0,0,2,15,23,25,28,30],203676828688)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_0_3 : Result 1 0 3 := by
  refine ⟨[([0,0,3,12,21,27,30,30],200747974472),([0,0,3,12,22,27,29,30],200747974472),([0,0,3,12,23,25,30,30],200747974472),([0,0,3,12,23,26,29,30],200747974472),([0,0,3,13,20,27,30,30],201290280524),([0,0,3,13,21,26,30,30],200135882676),([0,0,3,13,22,25,30,30],200137771920),([0,0,3,13,22,26,29,30],200139661488),([0,0,3,13,23,24,30,30],201834475784),([0,0,3,14,20,27,29,30],201290280524),([0,0,3,14,21,25,30,30],200139661452),([0,0,3,14,21,26,29,30],200137771884),([0,0,3,14,22,25,29,30],200135882640),([0,0,3,14,22,26,29,29],200135882640),([0,0,3,14,23,24,29,30],201834475784),([0,0,3,15,20,25,30,30],201290280524),([0,0,3,15,20,26,29,30],201290280524),([0,0,3,15,21,24,30,30],201834475784),([0,0,3,15,22,24,29,30],201834475784)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_0_6 : Result 1 0 6 := by
  refine ⟨[([0,0,6,9,19,29,30,30],200747986138),([0,0,6,9,21,27,30,30],200747986138),([0,0,6,9,23,26,29,30],200747986138),([0,0,6,9,23,27,28,30],200747986138),([0,0,6,11,17,29,30,30],201290292190),([0,0,6,11,19,28,29,30],203742951886),([0,0,6,11,21,26,29,30],203742951886),([0,0,6,11,21,27,28,30],203744841454),([0,0,6,11,23,24,29,30],201698438392),([0,0,6,11,23,26,28,29],203742951562),([0,0,6,13,17,27,30,30],201290292190),([0,0,6,13,19,26,29,30],203742951886),([0,0,6,13,19,27,28,30],203744841454),([0,0,6,13,21,26,27,30],203742951886),([0,0,6,13,23,24,27,30],201698438392),([0,0,6,13,23,26,27,28],203742951886),([0,0,6,15,17,26,29,30],201290292190),([0,0,6,15,17,27,28,30],201290292190),([0,0,6,15,19,24,29,30],201698438392),([0,0,6,15,19,26,28,29],203742951562),([0,0,6,15,21,24,27,30],201698438392),([0,0,6,15,21,26,27,28],203742951886)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_0_7 : Result 1 0 7 := by
  refine ⟨[([0,0,7,8,19,29,30,30],200747974472),([0,0,7,8,21,27,30,30],200747974472),([0,0,7,8,22,27,29,30],200747974472),([0,0,7,9,18,29,30,30],201290292188),([0,0,7,9,19,28,30,30],200747986138),([0,0,7,9,20,27,30,30],201290280524),([0,0,7,9,21,26,30,30],200747986138),([0,0,7,9,23,26,28,30],200747986138),([0,0,7,10,17,29,30,30],201290292190),([0,0,7,10,19,28,29,30],200747986136),([0,0,7,10,20,27,29,30],201290280524),([0,0,7,10,22,25,29,30],200747986136),([0,0,7,10,22,27,28,29],200747986136),([0,0,7,10,23,25,28,30],200747986136),([0,0,7,11,16,29,30,30],201290280524),([0,0,7,11,17,28,30,30],201290292190),([0,0,7,11,18,28,29,30],201290292188),([0,0,7,11,21,26,28,30],203677143580),([0,0,7,11,22,25,28,30],203745051370),([0,0,7,11,22,26,28,29],203743161478),([0,0,7,12,17,27,30,30],201290292190),([0,0,7,12,18,27,29,30],201290292188),([0,0,7,12,21,26,27,30],200747974472),([0,0,7,12,22,25,27,30],200747974472),([0,0,7,12,22,26,27,29],200747974472),([0,0,7,12,23,25,26,30],200747974472),([0,0,7,13,16,27,30,30],201290280524),([0,0,7,13,17,26,30,30],201290292190),([0,0,7,13,19,26,28,30],203677143598),([0,0,7,13,20,26,27,30],201290280524),([0,0,7,13,22,25,26,30],203745051370),([0,0,7,13,22,26,27,28],203743161802),([0,0,7,14,16,27,29,30],201290280524),([0,0,7,14,18,25,29,30],201290292188),([0,0,7,14,18,27,28,29],201290292188),([0,0,7,14,19,25,28,30],203812970842),([0,0,7,14,19,26,28,29],203811080950),([0,0,7,14,20,25,27,30],201290280524),([0,0,7,14,20,26,27,29],201290280524),([0,0,7,14,21,25,26,30],203812970842),([0,0,7,14,21,26,27,28],203811081274),([0,0,7,14,22,25,26,29],203809191382),([0,0,7,14,22,25,27,28],203809191706),([0,0,7,14,23,25,26,28],203812970842),([0,0,7,15,17,26,28,30],201290292190),([0,0,7,15,18,25,28,30],201290292188),([0,0,7,15,20,25,26,30],201290280524),([0,0,7,15,22,25,26,28],203745051370)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_0_14 : Result 1 0 14 := by
  refine ⟨[([0,0,14,15,18,21,25,30],201086230350),([0,0,14,15,18,21,27,28],201086230350),([0,0,14,15,18,23,25,28],201086230350),([0,0,14,15,19,20,25,30],201698450056),([0,0,14,15,19,20,26,29],201698450038),([0,0,14,15,19,21,24,30],202310658424),([0,0,14,15,19,21,26,28],203812865884),([0,0,14,15,19,22,24,29],202310658388),([0,0,14,15,19,22,25,28],203810976316),([0,0,14,15,20,23,25,26],201086230348),([0,0,14,15,21,22,24,27],202310658388),([0,0,14,15,21,22,25,26],203810976316)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_0_15 : Result 1 0 15 := by
  refine ⟨[([0,0,15,15,17,22,26,28],201296274706)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_1_1 : Result 1 1 1 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_1_2 : Result 1 1 2 := by
  refine ⟨[([0,1,2,14,23,27,28,28],397886731788),([0,1,2,15,22,27,28,28],397818823656),([0,1,2,15,23,26,28,28],397750904186)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_1_3 : Result 1 1 3 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_1_6 : Result 1 1 6 := by
  refine ⟨[([0,1,6,10,22,27,28,29],399216947621),([0,1,6,10,23,26,28,29],399829167652),([0,1,6,10,23,27,28,28],400441376344),([0,1,6,11,22,26,28,29],399829272591),([0,1,6,11,23,26,28,28],1191430071003),([0,1,6,12,22,26,27,29],399216947298),([0,1,6,12,23,26,26,29],399829167652),([0,1,6,12,23,26,27,28],399829162144),([0,1,6,13,22,26,27,28],399829267083),([0,1,6,13,23,26,26,28],993070676343),([0,1,6,14,18,27,28,29],399216947621),([0,1,6,14,19,26,28,29],399829167652),([0,1,6,14,20,26,27,29],399216947298),([0,1,6,14,21,26,27,28],399829162144),([0,1,6,14,22,24,27,29],399216947298),([0,1,6,14,23,24,26,29],399829167652),([0,1,6,14,23,24,27,28],399829162144),([0,1,6,15,18,26,28,29],399829272591),([0,1,6,15,18,27,28,28],400441481283),([0,1,6,15,19,26,28,28],1191430071003),([0,1,6,15,20,26,26,29],399829272591),([0,1,6,15,20,26,27,28],399829267083),([0,1,6,15,21,26,26,28],993070676343),([0,1,6,15,22,24,26,29],399829272591),([0,1,6,15,22,24,27,28],399829267083),([0,1,6,15,23,24,26,28],993070676343)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_1_7 : Result 1 1 7 := by
  refine ⟨[([0,1,7,10,22,26,28,29],597576447866),([0,1,7,10,22,27,28,28],1192042296542),([0,1,7,12,22,26,26,29],993682912898),([0,1,7,12,22,26,27,28],597576651626),([0,1,7,14,18,26,28,29],795323518202),([0,1,7,14,18,27,28,28],1192042296542),([0,1,7,14,20,26,26,29],993682912898),([0,1,7,14,20,26,27,28],795323721962),([0,1,7,14,22,25,26,28],826580845675)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_1_14 : Result 1 1 14 := by
  refine ⟨[([0,1,14,14,16,22,27,29],399216947298),([0,1,14,14,16,23,26,29],399216947621),([0,1,14,14,16,23,27,28],399216942113),([0,1,14,14,18,20,27,29],399216947298),([0,1,14,14,18,21,27,28],399216942113),([0,1,14,14,18,23,24,29],399216947621),([0,1,14,14,18,23,25,28],399216942113),([0,1,14,14,19,20,26,29],399829167652),([0,1,14,14,19,22,24,29],399829167652),([0,1,14,14,20,23,24,27],399216947621),([0,1,14,14,20,23,25,26],399216942113),([0,1,14,14,21,22,24,27],399829167652),([0,1,14,15,18,20,26,29],794711298207),([0,1,14,15,18,20,27,28],794711292699),([0,1,14,15,18,21,26,28],794711391807),([0,1,14,15,18,22,24,29],794711298207),([0,1,14,15,18,22,25,28],794711292699),([0,1,14,15,18,23,24,28],794711391807),([0,1,14,15,19,20,26,28],993070780959),([0,1,14,15,19,22,24,28],1191430071003),([0,1,14,15,20,22,24,27],794711298207),([0,1,14,15,20,22,25,26],794711292699),([0,1,14,15,20,23,24,26],794711391771),([0,1,14,15,21,22,24,26],1191430071039)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_1_15 : Result 1 1 15 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_2_2 : Result 1 2 2 := by
  refine ⟨[([0,2,2,13,21,27,28,30],203676840356),([0,2,2,13,23,25,28,30],203676840356),([0,2,2,13,23,27,28,28],203676840356),([0,2,2,15,21,25,28,30],203676840356),([0,2,2,15,21,27,28,28],203676840356),([0,2,2,15,23,25,28,28],203676840356)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_2_3 : Result 1 2 3 := by
  refine ⟨[([0,2,3,12,21,25,30,30],200139661452),([0,2,3,13,20,25,30,30],200071753320),([0,2,3,13,21,24,30,30],200003833850)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_2_4 : Result 1 2 4 := by
  refine ⟨[([0,2,4,9,23,25,30,30],203744864784),([0,2,4,11,21,25,30,30],203744864784),([0,2,4,11,23,25,28,30],203744864784),([0,2,4,13,19,25,30,30],203744864784),([0,2,4,13,23,25,26,30],203744864784),([0,2,4,15,17,25,30,30],203744864784),([0,2,4,15,19,25,28,30],203744864784),([0,2,4,15,21,25,26,30],203744864784),([0,2,4,15,23,24,25,30],203742975216),([0,2,4,15,23,25,26,28],203744864784)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_2_5 : Result 1 2 5 := by
  refine ⟨[([0,2,5,8,21,27,30,30],200747986136),([0,2,5,9,19,28,30,30],1201327622372),([0,2,5,9,20,27,30,30],203745074700),([0,2,5,9,23,24,30,30],203677155248),([0,2,5,10,23,25,28,30],200747986136),([0,2,5,10,23,27,28,28],200747986136),([0,2,5,11,17,28,30,30],1201293615980),([0,2,5,11,19,28,28,30],992492468499),([0,2,5,11,21,24,30,30],203677155248),([0,2,5,11,22,25,28,30],203745074700),([0,2,5,11,22,27,28,28],203745074700),([0,2,5,11,23,24,28,30],203677155248),([0,2,5,12,17,27,30,30],203812982508),([0,2,5,12,20,27,27,30],203809203372),([0,2,5,12,22,25,27,30],203809203372),([0,2,5,12,22,27,27,28],203809203372),([0,2,5,12,23,24,27,30],203811092940),([0,2,5,13,16,27,30,30],201290292188),([0,2,5,13,19,24,30,30],203677155266),([0,2,5,13,22,24,27,30],203743185132),([0,2,5,14,19,25,28,30],203812982508),([0,2,5,14,19,27,28,28],203812982508),([0,2,5,14,20,25,27,30],203809203372),([0,2,5,14,20,27,27,28],203809203372),([0,2,5,14,21,24,27,30],203811092940),([0,2,5,14,22,25,27,28],203809203372),([0,2,5,14,23,24,25,30],203811092940),([0,2,5,14,23,24,27,28],203811092940),([0,2,5,15,17,24,30,30],203677155266),([0,2,5,15,18,25,28,30],201290292188),([0,2,5,15,18,27,28,28],201290292188),([0,2,5,15,19,24,28,30],203677155266),([0,2,5,15,20,24,27,30],203743185132),([0,2,5,15,22,24,25,30],203743185132),([0,2,5,15,22,24,27,28],203743185132)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_2_6 : Result 1 2 6 := by
  refine ⟨[([0,2,6,9,21,27,28,30],203744864784),([0,2,6,9,23,27,28,28],203744864784),([0,2,6,11,21,27,28,28],203744864784),([0,2,6,13,17,27,28,30],203744864784),([0,2,6,13,19,27,28,28],203744864784),([0,2,6,13,21,24,27,30],203742975216),([0,2,6,13,21,26,27,28],203742975216),([0,2,6,13,23,24,27,28],203742975216),([0,2,6,15,17,27,28,28],203744864784),([0,2,6,15,21,24,27,28],203742975216)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_2_7 : Result 1 2 7 := by
  refine ⟨[([0,2,7,8,21,25,30,30],200747986136),([0,2,7,8,21,27,28,30],200747986136),([0,2,7,9,17,28,30,30],1201259603757),([0,2,7,9,19,28,28,30],992526480722),([0,2,7,9,20,25,30,30],203745074700),([0,2,7,9,20,27,28,30],203745074700),([0,2,7,9,21,26,28,30],203677155248),([0,2,7,9,23,26,28,28],203677155248),([0,2,7,10,23,25,28,28],200747986136),([0,2,7,11,17,28,28,30],992560487114),([0,2,7,11,21,26,28,28],203677155248),([0,2,7,11,22,25,28,28],203745074700),([0,2,7,12,17,25,30,30],203812982508),([0,2,7,12,17,27,28,30],203812982508),([0,2,7,12,20,25,27,30],203809203372),([0,2,7,12,21,25,26,30],203812982508),([0,2,7,12,21,26,27,28],203811092940),([0,2,7,12,22,25,25,30],203809203372),([0,2,7,12,22,25,27,28],203809203372),([0,2,7,12,23,25,26,28],203812982508),([0,2,7,13,16,25,30,30],201290292188),([0,2,7,13,16,27,28,30],201290292188),([0,2,7,13,17,26,28,30],203677155266),([0,2,7,13,19,26,28,28],203677155266),([0,2,7,13,20,25,26,30],203745074700),([0,2,7,13,20,26,27,28],203743185132),([0,2,7,13,22,25,26,28],203745074700),([0,2,7,14,19,25,28,28],203812982508),([0,2,7,14,20,25,25,30],203809203372),([0,2,7,14,20,25,27,28],203809203372),([0,2,7,14,21,25,26,28],203812982508),([0,2,7,14,22,25,25,28],203809203372),([0,2,7,15,17,26,28,28],203677155266),([0,2,7,15,18,25,28,28],201290292188),([0,2,7,15,20,25,26,28],203745074700)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_2_12 : Result 1 2 12 := by
  refine ⟨[([0,2,12,13,16,23,27,30],201086230350),([0,2,12,13,17,22,27,30],203810987982),([0,2,12,13,17,23,26,30],203812877550),([0,2,12,13,20,23,26,27],203809098090),([0,2,12,13,21,22,26,27],203810987658),([0,2,12,13,22,23,24,27],203809098090),([0,2,12,13,22,23,25,26],203809098414),([0,2,12,15,17,20,27,30],203810987982),([0,2,12,15,17,21,26,30],203812877550),([0,2,12,15,17,22,25,30],203810987982),([0,2,12,15,17,22,27,28],203810987982),([0,2,12,15,17,23,24,30],203812877550),([0,2,12,15,17,23,26,28],203812877550),([0,2,12,15,18,21,25,30],201086230350),([0,2,12,15,18,21,27,28],201086230350),([0,2,12,15,18,23,25,28],201086230350),([0,2,12,15,20,21,26,27],203809098090),([0,2,12,15,20,23,25,26],203809098414),([0,2,12,15,21,22,24,27],203810987658),([0,2,12,15,21,22,25,26],203810987982),([0,2,12,15,22,23,24,25],203809098090)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_2_13 : Result 1 2 13 := by
  refine ⟨[([0,2,13,13,19,20,26,30],203745179712),([0,2,13,13,19,22,24,30],203745179712),([0,2,13,13,19,22,26,28],203745179712),([0,2,13,14,16,21,27,30],201084445758),([0,2,13,14,16,23,25,30],201084445758),([0,2,13,14,16,23,27,28],201084445758),([0,2,13,14,19,20,25,30],203811092940),([0,2,13,14,19,20,27,28],203811092940),([0,2,13,14,19,21,24,30],203812982508),([0,2,13,14,19,21,26,28],203812982508),([0,2,13,14,19,22,25,28],203811092940),([0,2,13,14,19,23,24,28],203812982508),([0,2,13,14,20,21,26,27],203809203048),([0,2,13,14,20,23,24,27],203809203048),([0,2,13,14,20,23,25,26],203809203372),([0,2,13,14,21,22,24,27],203811092616),([0,2,13,14,22,23,24,25],203809203048),([0,2,13,15,17,20,26,30],203745179712),([0,2,13,15,17,22,24,30],203745179712),([0,2,13,15,17,22,26,28],203745179712),([0,2,13,15,19,20,24,30],203745179712),([0,2,13,15,19,20,26,28],203745179712),([0,2,13,15,19,22,24,28],203745179712)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_2_14 : Result 1 2 14 := by
  refine ⟨[([0,2,14,15,18,21,25,28],201086230350),([0,2,14,15,19,20,25,28],203810987982),([0,2,14,15,19,21,24,28],203812877550),([0,2,14,15,20,21,24,27],203809098090),([0,2,14,15,20,21,25,26],203809098414),([0,2,14,15,20,23,24,25],203809098090),([0,2,14,15,21,22,24,25],203810987658)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_2_15 : Result 1 2 15 := by
  refine ⟨[([0,2,15,15,17,20,24,30],203745179712),([0,2,15,15,17,20,26,28],203745179712),([0,2,15,15,17,22,24,28],203745179712)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_3_3 : Result 1 3 3 := by
  refine ⟨[([0,3,3,12,20,26,29,30],598358595169),([0,3,3,12,22,24,29,30],597746480113),([0,3,3,14,20,24,29,30],795493550449)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_3_4 : Result 1 3 4 := by
  refine ⟨[([0,3,4,8,19,29,30,30],399107159864),([0,3,4,9,18,29,30,30],402104365048),([0,3,4,9,21,26,30,30],1212347582983),([0,3,4,9,23,24,30,30],401968421168),([0,3,4,10,17,29,30,30],402172272856),([0,3,4,10,18,29,29,30],402168493720),([0,3,4,10,22,25,29,30],402168493720),([0,3,4,10,22,26,29,29],402168493072),([0,3,4,10,23,24,29,30],402170383288),([0,3,4,11,16,29,30,30],399649465916),([0,3,4,11,21,24,30,30],401968421186),([0,3,4,11,22,24,29,30],402102475480),([0,3,4,12,23,25,26,30],399107159864),([0,3,4,12,23,26,26,29],399107159864),([0,3,4,13,17,26,30,30],1212313576591),([0,3,4,13,19,24,30,30],401968421168),([0,3,4,13,21,26,26,30],993070676343),([0,3,4,13,22,25,26,30],402104365048),([0,3,4,13,22,26,26,29],402102475156),([0,3,4,13,23,24,26,30],401968421168),([0,3,4,14,18,25,29,30],402168493720),([0,3,4,14,18,26,29,29],402168493072),([0,3,4,14,19,24,29,30],402170383288),([0,3,4,14,21,25,26,30],402172272856),([0,3,4,14,21,26,26,29],402170382964),([0,3,4,14,22,25,26,29],402168493396),([0,3,4,14,23,24,25,30],402170383288),([0,3,4,14,23,24,26,29],402170382964),([0,3,4,15,17,24,30,30],401968421186),([0,3,4,15,18,24,29,30],402102475480),([0,3,4,15,20,25,26,30],399649465916),([0,3,4,15,20,26,26,29],399649465916),([0,3,4,15,21,24,26,30],401968421186),([0,3,4,15,22,24,25,30],402102475480),([0,3,4,15,22,24,26,29],402102475156)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_3_5 : Result 1 3 5 := by
  refine ⟨[([0,3,5,8,18,29,30,30],600395630968),([0,3,5,8,20,27,30,30],600327606540),([0,3,5,8,22,25,30,30],1223401549663),([0,3,5,10,16,29,30,30],598800771614),([0,3,5,10,20,25,30,30],1227775239731),([0,3,5,10,22,24,29,30],597576442358),([0,3,5,12,16,27,30,30],598834783801),([0,3,5,12,18,25,30,30],1227775239733),([0,3,5,12,22,24,27,30],597610454545),([0,3,5,14,16,25,30,30],1227775228067),([0,3,5,14,18,24,29,30],795323512694),([0,3,5,14,20,24,27,30],795357524881),([0,3,5,14,22,24,25,30],831056647349)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_3_6 : Result 1 3 6 := by
  refine ⟨[([0,3,6,8,17,29,30,30],400441376344),([0,3,6,8,18,29,29,30],399216942113),([0,3,6,8,20,27,29,30],399216942113),([0,3,6,8,21,26,29,30],399829162144),([0,3,6,8,22,26,29,29],399216947298),([0,3,6,9,16,29,30,30],400441481283),([0,3,6,9,20,26,29,30],399829267083),([0,3,6,9,21,24,30,30],1216755267833),([0,3,6,10,16,29,29,30],399216942113),([0,3,6,10,20,26,29,29],399216947298),([0,3,6,10,22,24,29,29],399216947298),([0,3,6,12,16,27,29,30],399216942113),([0,3,6,12,17,26,29,30],399829162144),([0,3,6,12,18,26,29,29],399216947298),([0,3,6,12,20,26,27,29],399216947298),([0,3,6,12,21,24,27,30],399829162144),([0,3,6,12,21,26,26,29],399829167652),([0,3,6,12,22,24,27,29],399216947298),([0,3,6,12,23,24,26,29],399829167652),([0,3,6,13,16,26,29,30],399829267083),([0,3,6,13,17,24,30,30],1216755267833),([0,3,6,13,20,24,27,30],399829267083),([0,3,6,13,20,26,26,29],399829272591),([0,3,6,13,21,24,26,30],993070676343),([0,3,6,13,22,24,26,29],399829272591),([0,3,6,13,23,24,24,30],995744040436),([0,3,6,14,16,26,29,29],399216947298),([0,3,6,14,18,24,29,29],399216947298),([0,3,6,14,20,24,27,29],399216947298),([0,3,6,14,21,24,26,29],399829167652),([0,3,6,14,23,24,24,29],399829167652),([0,3,6,15,20,24,26,29],399829272591),([0,3,6,15,21,24,24,30],995744040436),([0,3,6,15,22,24,24,29],399829272591)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_3_7 : Result 1 3 7 := by
  refine ⟨[([0,3,7,8,16,29,30,30],597938842268),([0,3,7,8,20,25,30,30],600327606594),([0,3,7,8,20,26,29,30],600325717044),([0,3,7,12,16,25,30,30],598936802977),([0,3,7,12,16,26,29,30],598358595169),([0,3,7,12,20,25,26,30],598936802977),([0,3,7,12,20,26,26,29],598392607069)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_3_12 : Result 1 3 12 := by
  refine ⟨[([0,3,12,12,18,21,27,30],399216942113),([0,3,12,12,18,22,27,29],399216947298),([0,3,12,12,18,23,25,30],399216942113),([0,3,12,12,18,23,26,29],399216947621),([0,3,12,12,21,22,26,27],399829167652),([0,3,12,12,22,23,25,26],399216942113),([0,3,12,13,16,22,27,30],399897291457),([0,3,12,13,16,23,26,30],400509505657),([0,3,12,13,17,22,26,30],1013954286547),([0,3,12,13,20,22,26,27],399897296965),([0,3,12,13,20,23,26,26],400509505657),([0,3,12,13,21,22,26,26],1191430071039),([0,3,12,13,22,22,24,27],399285286561),([0,3,12,13,22,22,25,26],794711292699),([0,3,12,13,22,23,24,26],399285275545),([0,3,12,14,16,21,27,30],399216942113),([0,3,12,14,16,22,27,29],399216947298),([0,3,12,14,16,23,25,30],399216942113),([0,3,12,14,16,23,26,29],399216947621),([0,3,12,14,18,20,27,29],399216947298),([0,3,12,14,18,21,25,30],399216942113),([0,3,12,14,18,21,26,29],399216947621),([0,3,12,14,18,22,25,29],399216947298),([0,3,12,14,18,23,24,29],399216947621),([0,3,12,14,20,21,26,27],399216947621),([0,3,12,14,20,23,25,26],399216942113),([0,3,12,14,21,22,24,27],399829167652),([0,3,12,14,21,22,25,26],399829162144),([0,3,12,14,22,23,24,25],399216947621),([0,3,12,15,17,20,26,30],400543611193),([0,3,12,15,17,22,24,30],399931496137),([0,3,12,15,18,20,25,30],399387195577),([0,3,12,15,18,20,26,29],399421207477),([0,3,12,15,18,21,24,30],399353288329),([0,3,12,15,18,22,24,29],399421312129),([0,3,12,15,20,21,26,26],400577518441),([0,3,12,15,20,22,25,26],399999310633),([0,3,12,15,21,22,24,26],399931496137),([0,3,12,15,22,22,24,25],399421312129)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_3_13 : Result 1 3 13 := by
  refine ⟨[([0,3,13,14,16,20,27,30],796985934344),([0,3,13,14,16,21,26,30],798749450920),([0,3,13,14,16,22,25,30],798817358728),([0,3,13,14,16,22,26,29],798817358404),([0,3,13,14,16,23,24,30],797528240396),([0,3,13,14,19,20,24,30],993716908561),([0,3,13,14,20,20,26,27],796772646334),([0,3,13,14,20,21,26,26],1192042296578),([0,3,13,14,20,22,24,27],795323518238),([0,3,13,14,20,22,25,26],795323512730),([0,3,13,14,20,23,24,26],795357624025),([0,3,13,14,21,22,24,26],1192042291070),([0,3,13,14,22,22,24,25],795323518238),([0,3,13,14,22,23,24,24],1194715655434)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_3_14 : Result 1 3 14 := by
  refine ⟨[([0,3,14,14,16,20,27,29],399216947298),([0,3,14,14,16,21,25,30],399216942113),([0,3,14,14,16,21,26,29],399216947621),([0,3,14,14,16,22,25,29],399216947298),([0,3,14,14,16,23,24,29],399216947621),([0,3,14,14,18,20,25,29],399216947298),([0,3,14,14,18,21,24,29],399216947621),([0,3,14,14,19,20,24,29],399829167652),([0,3,14,14,20,21,24,27],399216947621),([0,3,14,14,20,21,25,26],399216942113),([0,3,14,14,20,23,24,25],399216947621),([0,3,14,14,21,22,24,25],399829167652),([0,3,14,15,18,20,24,29],794711298207),([0,3,14,15,20,20,25,26],796772541700),([0,3,14,15,20,21,24,26],794847429001),([0,3,14,15,20,22,24,25],794711298207),([0,3,14,15,21,22,24,24],1194715550800)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_3_15 : Result 1 3 15 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_6_6 : Result 1 6 6 := by
  refine ⟨[([0,6,6,9,19,24,29,30],201537791248),([0,6,6,9,19,26,28,29],201537796756),([0,6,6,9,21,24,27,30],201537791248),([0,6,6,9,21,26,27,28],201537791248),([0,6,6,9,23,24,26,29],201537796756),([0,6,6,9,23,24,27,28],201537791248),([0,6,6,11,17,24,29,30],201537791248),([0,6,6,11,17,26,28,29],201537796756),([0,6,6,11,19,24,28,29],201537796756),([0,6,6,11,21,24,26,29],201537796756),([0,6,6,11,21,24,27,28],201537791248),([0,6,6,11,23,24,24,29],201537796756),([0,6,6,13,17,24,27,30],201537791248),([0,6,6,13,17,26,27,28],201537791248),([0,6,6,13,19,24,26,29],201537796756),([0,6,6,13,19,24,27,28],201537791248),([0,6,6,13,21,24,26,27],201537796756),([0,6,6,13,23,24,24,27],201537796756),([0,6,6,15,17,24,26,29],201537796756),([0,6,6,15,17,24,27,28],201537791248),([0,6,6,15,19,24,24,29],201537796756),([0,6,6,15,21,24,24,27],201537796756)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_6_7 : Result 1 6 7 := by
  refine ⟨[([0,6,7,8,16,27,29,30],200891663969),([0,6,7,8,17,26,29,30],201503884000),([0,6,7,8,17,27,28,30],202116098200),([0,6,7,8,18,27,28,29],200891669477),([0,6,7,8,19,26,28,29],201503889508),([0,6,7,8,20,26,27,29],200891669154),([0,6,7,8,21,26,27,28],201503884000),([0,6,7,9,16,26,29,30],201503988939),([0,6,7,9,16,27,28,30],202116203139),([0,6,7,9,17,26,28,30],1002900313713),([0,6,7,9,18,26,28,29],201503994447),([0,6,7,9,18,27,28,28],202116203139),([0,6,7,9,19,26,28,28],1190885875418),([0,6,7,9,20,26,26,29],201503994447),([0,6,7,9,20,26,27,28],201503988939),([0,6,7,9,21,26,26,28],992526480758),([0,6,7,10,16,27,28,29],200891669477),([0,6,7,10,17,26,28,29],201503889508),([0,6,7,10,17,27,28,28],202116098200),([0,6,7,11,16,26,28,29],201503994447),([0,6,7,11,17,26,28,28],1190919881810),([0,6,7,12,16,26,27,29],200891669154),([0,6,7,12,17,26,26,29],201503889508),([0,6,7,12,17,26,27,28],201503884000),([0,6,7,13,16,26,27,28],201503988939),([0,6,7,13,17,26,26,28],992560487150)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_6_8 : Result 1 6 8 := by
  refine ⟨[([0,6,8,9,19,21,30,30],202150005448),([0,6,8,11,17,21,30,30],202150005448),([0,6,8,11,17,22,29,30],201537791248),([0,6,8,11,18,21,29,30],200925571217),([0,6,8,11,19,21,28,30],202150005448),([0,6,8,11,19,22,28,29],201537796756),([0,6,8,11,21,21,26,30],202150005448),([0,6,8,11,21,22,26,29],201537796756),([0,6,8,11,21,22,27,28],201537791248),([0,6,8,13,17,19,30,30],202150005448),([0,6,8,13,17,22,27,30],201537791248),([0,6,8,13,19,19,28,30],202150005448),([0,6,8,13,19,20,27,30],201537791248),([0,6,8,13,19,21,26,30],202150005448),([0,6,8,13,19,22,26,29],201537796756),([0,6,8,13,19,22,27,28],201537791248),([0,6,8,13,21,22,26,27],201537796756),([0,6,8,15,17,18,29,30],201537791248),([0,6,8,15,17,19,28,30],202150005448),([0,6,8,15,17,20,27,30],201537791248),([0,6,8,15,17,21,26,30],202150005448),([0,6,8,15,17,22,26,29],201537796756),([0,6,8,15,17,22,27,28],201537791248),([0,6,8,15,18,19,28,29],200925576725),([0,6,8,15,18,21,27,28],200925571217),([0,6,8,15,19,20,26,29],201537796756),([0,6,8,15,19,21,24,30],202150005448),([0,6,8,15,19,21,26,28],202150005448),([0,6,8,15,19,22,24,29],201537796756),([0,6,8,15,20,21,26,27],200925576725),([0,6,8,15,21,22,24,27],201537796756)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_6_9 : Result 1 6 9 := by
  refine ⟨[([0,6,9,9,18,23,28,30],202218228146),([0,6,9,9,20,23,26,30],202218228146),([0,6,9,10,16,23,29,30],200891663969),([0,6,9,10,17,23,28,30],202116098200),([0,6,9,10,18,23,28,29],200891669477),([0,6,9,10,19,20,29,30],201503884000),([0,6,9,10,19,23,28,28],202116098200),([0,6,9,10,20,23,26,29],200891669477),([0,6,9,10,20,23,27,28],200891663969),([0,6,9,10,23,23,24,28],202116098200),([0,6,9,11,16,21,30,30],202218228146),([0,6,9,11,16,23,28,30],202218228146),([0,6,9,11,18,21,28,30],202218228146),([0,6,9,11,18,23,28,28],202218228146),([0,6,9,12,16,23,27,30],200891663969),([0,6,9,12,17,23,26,30],202116098200),([0,6,9,12,18,21,27,30],200891663969),([0,6,9,12,18,23,26,29],200891669477),([0,6,9,12,18,23,27,28],200891663969),([0,6,9,12,20,23,26,27],200891669477),([0,6,9,12,21,23,26,26],202116098200),([0,6,9,12,23,23,24,26],202116098200),([0,6,9,13,16,19,30,30],202218228146),([0,6,9,13,16,23,26,30],202218228146),([0,6,9,13,19,20,26,30],202184320898),([0,6,9,13,20,23,26,26],202218228146),([0,6,9,14,16,19,29,30],200891663969),([0,6,9,14,16,21,27,30],200891663969),([0,6,9,14,16,23,26,29],200891669477),([0,6,9,14,16,23,27,28],200891663969),([0,6,9,14,18,19,28,29],200891669477),([0,6,9,14,18,21,27,28],200891663969),([0,6,9,14,18,23,24,29],200891669477),([0,6,9,14,19,20,26,29],201503889508),([0,6,9,14,19,21,24,30],202116098200),([0,6,9,14,19,21,26,28],202116098200),([0,6,9,14,19,23,24,28],202116098200),([0,6,9,14,20,21,26,27],200891669477),([0,6,9,14,20,23,24,27],200891669477),([0,6,9,14,21,23,24,26],202116098200),([0,6,9,15,17,18,28,30],202184320898),([0,6,9,15,17,20,26,30],202184320898),([0,6,9,15,18,19,28,28],202218228146),([0,6,9,15,18,21,24,30],202218228146),([0,6,9,15,18,21,26,28],202218228146),([0,6,9,15,18,23,24,28],202218228146),([0,6,9,15,19,20,24,30],202184320898),([0,6,9,15,19,20,26,28],202184320898),([0,6,9,15,20,21,26,26],202218228146),([0,6,9,15,20,23,24,26],202218228146)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_6_10 : Result 1 6 10 := by
  refine ⟨[([0,6,10,11,16,23,28,29],200925576725),([0,6,10,11,17,22,28,29],201537796756),([0,6,10,11,17,23,28,28],202150005448),([0,6,10,13,16,19,29,30],200925571217),([0,6,10,13,16,23,27,28],200925571217),([0,6,10,13,17,19,28,30],202150005448),([0,6,10,13,17,20,27,30],201537791248),([0,6,10,13,17,22,27,28],201537791248),([0,6,10,13,17,23,24,30],202150005448),([0,6,10,13,17,23,26,28],202150005448),([0,6,10,13,19,19,28,28],202150005448),([0,6,10,13,19,20,26,29],201537796756),([0,6,10,13,19,20,27,28],201537791248),([0,6,10,13,19,22,24,29],201537796756),([0,6,10,13,19,23,24,28],202150005448),([0,6,10,13,20,23,24,27],200925576725),([0,6,10,15,17,17,28,30],202150005448),([0,6,10,15,17,18,28,29],201537796756),([0,6,10,15,17,19,28,28],202150005448),([0,6,10,15,17,20,26,29],201537796756),([0,6,10,15,17,20,27,28],201537791248),([0,6,10,15,17,22,24,29],201537796756),([0,6,10,15,17,23,24,28],202150005448),([0,6,10,15,19,20,24,29],201537796756)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_6_11 : Result 1 6 11 := by
  refine ⟨[([0,6,11,11,16,21,28,30],202218228146),([0,6,11,11,18,21,28,28],202218228146),([0,6,11,11,21,22,24,28],202184320898),([0,6,11,12,16,21,27,30],200891663969),([0,6,11,12,16,23,26,29],200891669477),([0,6,11,12,17,18,29,30],201503884000),([0,6,11,12,17,21,26,30],202116098200),([0,6,11,12,17,22,26,29],201503889508),([0,6,11,12,17,23,24,30],202116098200),([0,6,11,12,17,23,26,28],202116098200),([0,6,11,12,18,21,26,29],200891669477),([0,6,11,12,18,21,27,28],200891663969),([0,6,11,12,18,23,24,29],200891669477),([0,6,11,12,21,21,26,26],202116098200),([0,6,11,12,21,22,24,27],201503889508),([0,6,11,12,21,23,24,26],202116098200),([0,6,11,13,16,17,30,30],202218228146),([0,6,11,13,16,19,28,30],202218228146),([0,6,11,13,16,21,26,30],202218228146),([0,6,11,13,16,23,24,30],202218228146),([0,6,11,13,16,23,26,28],202218228146),([0,6,11,13,17,22,24,30],202184320898),([0,6,11,13,17,22,26,28],202184320898),([0,6,11,13,19,22,24,28],202184320898),([0,6,11,13,21,22,24,26],202184320898),([0,6,11,13,22,23,24,24],202218228146),([0,6,11,14,16,19,28,29],200891669477),([0,6,11,14,16,21,26,29],200891669477),([0,6,11,14,16,21,27,28],200891663969),([0,6,11,14,16,23,24,29],200891669477),([0,6,11,14,18,21,24,29],200891669477),([0,6,11,14,19,21,24,28],202116098200),([0,6,11,14,21,21,24,26],202116098200),([0,6,11,14,21,23,24,24],202116098200),([0,6,11,15,17,18,28,28],202184320898),([0,6,11,15,17,22,24,28],202184320898),([0,6,11,15,18,21,24,28],202218228146),([0,6,11,15,21,22,24,24],202184320898)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_6_14 : Result 1 6 14 := by
  refine ⟨[([0,6,14,15,19,21,24,24],202150005448)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_6_15 : Result 1 6 15 := by
  refine ⟨[([0,6,15,15,17,18,24,28],202184320898),([0,6,15,15,17,20,24,26],202184320898)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_7_7 : Result 1 7 7 := by
  refine ⟨[([0,7,7,8,18,25,28,30],600395631040),([0,7,7,8,20,25,26,30],600327606594),([0,7,7,8,22,25,26,28],600392061856),([0,7,7,10,16,25,28,30],598936803013),([0,7,7,10,18,25,28,28],598936803013),([0,7,7,10,20,25,26,28],597712572901),([0,7,7,12,16,25,26,30],598936802977),([0,7,7,12,18,25,26,28],597712677517),([0,7,7,12,20,25,26,26],598936802977),([0,7,7,14,16,25,26,28],798749450992)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_7_8 : Result 1 7 8 := by
  refine ⟨[([0,7,8,8,19,22,29,30],401966321700),([0,7,8,8,21,22,27,30],401966321664),([0,7,8,8,22,22,27,29],401964431502),([0,7,8,9,18,21,30,30],398975238622),([0,7,8,9,19,20,30,30],398907319152),([0,7,8,10,17,22,29,30],402034346110),([0,7,8,10,19,20,29,30],402034346110),([0,7,8,10,19,22,28,29],402034345786),([0,7,8,10,20,22,27,29],402032455930),([0,7,8,10,22,22,25,29],402032455930),([0,7,8,11,16,21,30,30],399577872284),([0,7,8,11,16,22,29,30],399577872284),([0,7,8,11,17,22,28,30],401966636592),([0,7,8,11,18,21,28,30],402036340636),([0,7,8,11,18,22,28,29],402034450744),([0,7,8,11,21,22,26,28],402034661020),([0,7,8,11,22,22,25,28],401964851388),([0,7,8,12,17,22,27,30],401966321664),([0,7,8,12,18,21,27,30],401964432114),([0,7,8,12,18,22,27,29],401964431502),([0,7,8,12,21,22,26,27],401966321340),([0,7,8,12,22,22,25,27],401964431484),([0,7,8,13,16,19,30,30],399509859500),([0,7,8,13,16,22,27,30],399509859500),([0,7,8,13,17,22,26,30],402034661038),([0,7,8,13,19,20,26,30],401968421166),([0,7,8,13,19,22,26,28],402034661038),([0,7,8,13,20,22,26,27],401966426298),([0,7,8,13,22,22,25,26],402032875834),([0,7,8,14,16,19,29,30],399441834892),([0,7,8,14,16,21,27,30],399441834892),([0,7,8,14,16,22,27,29],399441835180),([0,7,8,14,18,19,28,29],402168481732),([0,7,8,14,18,20,27,29],402168481408),([0,7,8,14,18,21,25,30],402168482056),([0,7,8,14,18,21,27,28],402168482056),([0,7,8,14,18,22,25,29],402168481408),([0,7,8,14,19,20,25,30],402170371624),([0,7,8,14,19,20,26,29],402170371300),([0,7,8,14,19,22,25,28],402170371624),([0,7,8,14,20,21,26,27],402168481732),([0,7,8,14,20,22,25,27],402168481408),([0,7,8,14,21,22,25,26],402170371624),([0,7,8,15,17,18,28,30],402036445630),([0,7,8,15,17,20,26,30],401968421184),([0,7,8,15,17,22,26,28],402034661038),([0,7,8,15,18,20,25,30],402034451122),([0,7,8,15,18,22,25,28],402034451122),([0,7,8,15,20,22,25,26],401966426676)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_7_9 : Result 1 7 9 := by
  refine ⟨[([0,7,9,10,16,23,28,30],598834783837),([0,7,9,10,17,20,30,30],1227775239749),([0,7,9,10,18,20,29,30],598222569637),([0,7,9,10,18,23,28,28],598834783837),([0,7,9,10,19,20,28,30],993716908561),([0,7,9,10,20,20,27,30],796772646352),([0,7,9,10,20,23,26,28],597610553725),([0,7,9,12,16,23,26,30],598834783801),([0,7,9,12,17,18,30,30],1227775239751),([0,7,9,12,18,18,29,30],796772646354),([0,7,9,12,18,20,27,30],597610454545),([0,7,9,12,18,21,26,30],795357624061),([0,7,9,12,18,23,26,28],597610658341),([0,7,9,12,20,23,26,26],598834783801),([0,7,9,14,16,18,29,30],796918037840),([0,7,9,14,16,19,28,30],798681426492),([0,7,9,14,16,20,27,30],796850013428),([0,7,9,14,16,21,26,30],798749450938),([0,7,9,14,16,23,26,28],798749450938),([0,7,9,14,18,18,28,29],796772646336),([0,7,9,14,18,19,28,28],1192076308765),([0,7,9,14,18,20,25,30],795323512730),([0,7,9,14,18,20,26,29],795323518238),([0,7,9,14,18,20,27,28],795323512730),([0,7,9,14,18,21,26,28],795357624061),([0,7,9,14,19,20,26,28],993717013213),([0,7,9,14,20,20,26,27],796772646334),([0,7,9,14,20,21,26,26],1192076308801)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_7_10 : Result 1 7 10 := by
  refine ⟨[([0,7,10,10,17,20,29,30],399829162144),([0,7,10,10,17,22,28,29],399829167652),([0,7,10,10,19,20,28,29],399829167652),([0,7,10,10,20,20,27,29],399216947298),([0,7,10,10,20,22,25,29],399216947298),([0,7,10,10,20,23,25,28],399216942113),([0,7,10,11,16,22,28,29],399897297001),([0,7,10,11,17,22,28,28],1191532101841),([0,7,10,12,16,22,27,29],399216947298),([0,7,10,12,16,23,25,30],399216942113),([0,7,10,12,17,18,29,30],399829162144),([0,7,10,12,17,20,27,30],399829162144),([0,7,10,12,17,22,25,30],399829162144),([0,7,10,12,17,22,26,29],399829167652),([0,7,10,12,17,22,27,28],399829162144),([0,7,10,12,18,20,27,29],399216947298),([0,7,10,12,18,22,25,29],399216947298),([0,7,10,12,18,23,25,28],399216942113),([0,7,10,12,20,22,25,27],399216947298),([0,7,10,12,20,23,25,26],399216942113),([0,7,10,12,22,22,25,25],399216947298),([0,7,10,13,16,17,30,30],400577518477),([0,7,10,13,16,19,28,30],400577518477),([0,7,10,13,16,20,27,30],399999310669),([0,7,10,13,16,22,25,30],399999310669),([0,7,10,13,16,22,27,28],399999310669),([0,7,10,13,17,20,26,30],399931496173),([0,7,10,13,17,22,26,28],399931496173),([0,7,10,13,19,20,26,28],399931496173),([0,7,10,13,20,20,26,27],399421312165),([0,7,10,13,20,22,25,26],399387404917),([0,7,10,14,16,19,28,29],399216947621),([0,7,10,14,16,20,27,29],399216947298),([0,7,10,14,16,22,25,29],399216947298),([0,7,10,14,16,23,25,28],399216942113),([0,7,10,14,18,20,25,29],399216947298),([0,7,10,14,19,20,25,28],399829162144),([0,7,10,14,20,20,25,27],399216947298),([0,7,10,14,20,22,25,25],399216947298),([0,7,10,15,17,18,28,28],400543611229),([0,7,10,15,17,20,26,28],399931496173),([0,7,10,15,18,20,25,28],399999310669),([0,7,10,15,20,20,25,26],399387404917)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_7_11 : Result 1 7 11 := by
  refine ⟨[([0,7,11,12,16,17,30,30],598936802977),([0,7,11,12,16,18,29,30],598358595169),([0,7,11,12,16,21,26,30],598936802977),([0,7,11,12,16,22,25,30],598358595169),([0,7,11,12,16,22,26,29],598392607069),([0,7,11,12,17,18,28,30],598290780673),([0,7,11,12,17,22,26,28],598290885325),([0,7,11,12,18,18,28,29],597780596665),([0,7,11,12,18,21,26,28],597712677517),([0,7,11,12,18,22,25,28],597746689417),([0,7,11,14,16,16,29,30],796772634688),([0,7,11,14,16,18,28,29],796772646336),([0,7,11,14,16,21,26,28],798749450938),([0,7,11,14,16,22,25,28],798817358728)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_7_14 : Result 1 7 14 := by
  refine ⟨[([0,7,14,14,16,16,27,29],399216947298),([0,7,14,14,16,18,25,29],399216947298),([0,7,14,14,16,19,25,28],399216942113),([0,7,14,14,16,20,25,27],399216947298),([0,7,14,14,16,21,25,26],399216942113),([0,7,14,14,18,20,25,25],399216947298)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_7_15 : Result 1 7 15 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_14_14 : Result 1 14 14 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_14_15 : Result 1 14 15 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case1_15_15 : Result 1 15 15 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group1_0 (b : Fin 16) (hab : 0 ≤ b) (hg : symGate (wt 1) 0 b.val) : Result 1 0 b := by
  fin_cases b
  · exact case1_0_0
  · exact case1_0_1
  · exact case1_0_2
  · exact case1_0_3
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 0 4) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 0 5) hg).elim
  · exact case1_0_6
  · exact case1_0_7
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 0 8) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 0 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 0 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 0 11) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 0 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 0 13) hg).elim
  · exact case1_0_14
  · exact case1_0_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group1_1 (b : Fin 16) (hab : 1 ≤ b) (hg : symGate (wt 1) 1 b.val) : Result 1 1 b := by
  fin_cases b
  · exact ((by decide : ¬(1:Fin 16) ≤ 0) hab).elim
  · exact case1_1_1
  · exact case1_1_2
  · exact case1_1_3
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 1 4) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 1 5) hg).elim
  · exact case1_1_6
  · exact case1_1_7
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 1 8) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 1 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 1 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 1 11) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 1 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 1 13) hg).elim
  · exact case1_1_14
  · exact case1_1_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group1_2 (b : Fin 16) (hab : 2 ≤ b) (hg : symGate (wt 1) 2 b.val) : Result 1 2 b := by
  fin_cases b
  · exact ((by decide : ¬(2:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(2:Fin 16) ≤ 1) hab).elim
  · exact case1_2_2
  · exact case1_2_3
  · exact case1_2_4
  · exact case1_2_5
  · exact case1_2_6
  · exact case1_2_7
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 2 8) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 2 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 2 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 2 11) hg).elim
  · exact case1_2_12
  · exact case1_2_13
  · exact case1_2_14
  · exact case1_2_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group1_3 (b : Fin 16) (hab : 3 ≤ b) (hg : symGate (wt 1) 3 b.val) : Result 1 3 b := by
  fin_cases b
  · exact ((by decide : ¬(3:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(3:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(3:Fin 16) ≤ 2) hab).elim
  · exact case1_3_3
  · exact case1_3_4
  · exact case1_3_5
  · exact case1_3_6
  · exact case1_3_7
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 3 8) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 3 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 3 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 3 11) hg).elim
  · exact case1_3_12
  · exact case1_3_13
  · exact case1_3_14
  · exact case1_3_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group1_4 (b : Fin 16) (hab : 4 ≤ b) (hg : symGate (wt 1) 4 b.val) : Result 1 4 b := by
  fin_cases b
  · exact ((by decide : ¬(4:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(4:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(4:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(4:Fin 16) ≤ 3) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 4 4) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 4 5) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 4 6) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 4 7) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 4 8) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 4 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 4 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 4 11) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 4 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 4 13) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 4 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 4 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group1_5 (b : Fin 16) (hab : 5 ≤ b) (hg : symGate (wt 1) 5 b.val) : Result 1 5 b := by
  fin_cases b
  · exact ((by decide : ¬(5:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(5:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(5:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(5:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(5:Fin 16) ≤ 4) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 5 5) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 5 6) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 5 7) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 5 8) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 5 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 5 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 5 11) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 5 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 5 13) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 5 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 5 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group1_6 (b : Fin 16) (hab : 6 ≤ b) (hg : symGate (wt 1) 6 b.val) : Result 1 6 b := by
  fin_cases b
  · exact ((by decide : ¬(6:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(6:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(6:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(6:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(6:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(6:Fin 16) ≤ 5) hab).elim
  · exact case1_6_6
  · exact case1_6_7
  · exact case1_6_8
  · exact case1_6_9
  · exact case1_6_10
  · exact case1_6_11
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 6 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 6 13) hg).elim
  · exact case1_6_14
  · exact case1_6_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group1_7 (b : Fin 16) (hab : 7 ≤ b) (hg : symGate (wt 1) 7 b.val) : Result 1 7 b := by
  fin_cases b
  · exact ((by decide : ¬(7:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(7:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(7:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(7:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(7:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(7:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(7:Fin 16) ≤ 6) hab).elim
  · exact case1_7_7
  · exact case1_7_8
  · exact case1_7_9
  · exact case1_7_10
  · exact case1_7_11
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 7 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 7 13) hg).elim
  · exact case1_7_14
  · exact case1_7_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group1_8 (b : Fin 16) (hab : 8 ≤ b) (hg : symGate (wt 1) 8 b.val) : Result 1 8 b := by
  fin_cases b
  · exact ((by decide : ¬(8:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(8:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(8:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(8:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(8:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(8:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(8:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(8:Fin 16) ≤ 7) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 8 8) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 8 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 8 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 8 11) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 8 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 8 13) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 8 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 8 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group1_9 (b : Fin 16) (hab : 9 ≤ b) (hg : symGate (wt 1) 9 b.val) : Result 1 9 b := by
  fin_cases b
  · exact ((by decide : ¬(9:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 7) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 8) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 9 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 9 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 9 11) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 9 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 9 13) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 9 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 9 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group1_10 (b : Fin 16) (hab : 10 ≤ b) (hg : symGate (wt 1) 10 b.val) : Result 1 10 b := by
  fin_cases b
  · exact ((by decide : ¬(10:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 7) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 8) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 9) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 10 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 10 11) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 10 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 10 13) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 10 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 10 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group1_11 (b : Fin 16) (hab : 11 ≤ b) (hg : symGate (wt 1) 11 b.val) : Result 1 11 b := by
  fin_cases b
  · exact ((by decide : ¬(11:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 7) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 8) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 9) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 10) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 11 11) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 11 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 11 13) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 11 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 11 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group1_12 (b : Fin 16) (hab : 12 ≤ b) (hg : symGate (wt 1) 12 b.val) : Result 1 12 b := by
  fin_cases b
  · exact ((by decide : ¬(12:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 7) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 8) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 9) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 10) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 11) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 12 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 12 13) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 12 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 12 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group1_13 (b : Fin 16) (hab : 13 ≤ b) (hg : symGate (wt 1) 13 b.val) : Result 1 13 b := by
  fin_cases b
  · exact ((by decide : ¬(13:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 7) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 8) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 9) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 10) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 11) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 12) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 13 13) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 13 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 1) 13 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group1_14 (b : Fin 16) (hab : 14 ≤ b) (hg : symGate (wt 1) 14 b.val) : Result 1 14 b := by
  fin_cases b
  · exact ((by decide : ¬(14:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 7) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 8) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 9) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 10) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 11) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 12) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 13) hab).elim
  · exact case1_14_14
  · exact case1_14_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group1_15 (b : Fin 16) (hab : 15 ≤ b) (hg : symGate (wt 1) 15 b.val) : Result 1 15 b := by
  fin_cases b
  · exact ((by decide : ¬(15:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 7) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 8) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 9) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 10) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 11) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 12) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 13) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 14) hab).elim
  · exact case1_15_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_0_0 : Result 2 0 0 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_0_1 : Result 2 0 1 := by
  refine ⟨[([0,0,1,14,22,26,29,29],204901280420)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_0_3 : Result 2 0 3 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_0_4 : Result 2 0 4 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_0_5 : Result 2 0 5 := by
  refine ⟨[([0,0,5,10,22,25,29,30],200747986136),([0,0,5,14,18,25,29,30],201290292188)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_0_7 : Result 2 0 7 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_0_12 : Result 2 0 12 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_0_13 : Result 2 0 13 := by
  refine ⟨[([0,0,13,14,21,22,25,26],205033538154)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_0_15 : Result 2 0 15 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_1_1 : Result 2 1 1 := by
  refine ⟨[([0,1,1,14,22,26,28,29],204901280420)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_1_2 : Result 2 1 2 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_1_3 : Result 2 1 3 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_1_4 : Result 2 1 4 := by
  refine ⟨[([0,1,4,10,22,26,29,29],204969304848),([0,1,4,14,18,26,29,29],204969304848),([0,1,4,14,22,25,26,29],204967415280)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_1_5 : Result 2 1 5 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_1_6 : Result 2 1 6 := by
  refine ⟨[([0,1,6,8,22,26,29,29],200747986138),([0,1,6,10,18,28,29,29],399216947298),([0,1,6,10,20,26,29,29],204969514764),([0,1,6,10,22,24,29,29],204901595312),([0,1,6,12,18,26,29,29],205037422572),([0,1,6,12,21,26,26,29],205033643436),([0,1,6,13,20,26,26,29],205033643436),([0,1,6,13,21,26,26,28],205033643436),([0,1,6,13,22,24,26,29],205035533004),([0,1,6,14,16,26,29,29],201290292190),([0,1,6,14,18,24,29,29],204901595330),([0,1,6,14,21,24,26,29],204967625196)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_1_7 : Result 2 1 7 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_1_12 : Result 2 1 12 := by
  refine ⟨[([0,1,12,14,18,21,26,29],205035428046),([0,1,12,14,18,22,25,29],205037317614),([0,1,12,14,21,22,25,26],205033538154)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_1_13 : Result 2 1 13 := by
  refine ⟨[([0,1,13,14,16,22,26,29],201154254798),([0,1,13,14,20,22,25,26],205033538154),([0,1,13,14,21,22,24,26],205033538154)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_1_14 : Result 2 1 14 := by
  refine ⟨[([0,1,14,14,18,20,25,29],204969619776),([0,1,14,14,18,21,24,29],204969619776),([0,1,14,14,18,21,25,28],204969619776)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_1_15 : Result 2 1 15 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_3_3 : Result 2 3 3 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_3_4 : Result 2 3 4 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_3_5 : Result 2 3 5 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_3_7 : Result 2 3 7 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_3_12 : Result 2 3 12 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_3_13 : Result 2 3 13 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_3_15 : Result 2 3 15 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_4_4 : Result 2 4 4 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_4_5 : Result 2 4 5 := by
  refine ⟨[([0,4,5,10,18,25,29,30],201541575892),([0,4,5,10,22,25,25,30],201541575892),([0,4,5,14,18,25,25,30],201541575892)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_4_7 : Result 2 4 7 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_4_8 : Result 2 4 8 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_4_9 : Result 2 4 9 := by
  refine ⟨[([0,4,9,14,18,21,25,30],201541575892),([0,4,9,14,18,21,26,29],201541570384)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_4_11 : Result 2 4 11 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_4_12 : Result 2 4 12 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_4_13 : Result 2 4 13 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_4_15 : Result 2 4 15 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_5_5 : Result 2 5 5 := by
  refine ⟨[([0,5,5,10,18,25,28,30],201541575892),([0,5,5,10,22,24,25,30],201541575892),([0,5,5,14,18,24,25,30],201541575892)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_5_6 : Result 2 5 6 := by
  refine ⟨[([0,5,6,9,18,24,29,30],201507668644),([0,5,6,10,17,24,29,30],201507773583)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_5_7 : Result 2 5 7 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_5_8 : Result 2 5 8 := by
  refine ⟨[([0,5,8,10,17,22,29,30],200929355861),([0,5,8,10,22,22,25,29],202153784584),([0,5,8,14,18,21,25,30],201541575892),([0,5,8,14,18,22,25,29],202153784584)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_5_9 : Result 2 5 9 := by
  refine ⟨[([0,5,9,10,18,20,29,30],201541575892),([0,5,9,14,16,18,29,30],200929355861),([0,5,9,14,18,18,28,29],202153784584),([0,5,9,14,18,20,25,30],201541575892),([0,5,9,14,18,21,24,30],201541575892)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_5_10 : Result 2 5 10 := by
  refine ⟨[([0,5,10,10,17,22,28,29],202222007282),([0,5,10,10,20,22,25,29],202222007282),([0,5,10,12,17,18,29,30],200895448613),([0,5,10,12,17,22,25,30],200895448613),([0,5,10,12,18,22,25,29],202119877336),([0,5,10,12,22,22,25,25],202119877336),([0,5,10,13,16,22,25,30],200895448613),([0,5,10,13,17,22,24,30],200895448613),([0,5,10,13,22,22,24,25],202119877336),([0,5,10,14,16,22,25,29],202222007282),([0,5,10,14,18,20,25,29],202188100034),([0,5,10,14,20,22,25,25],202222007282)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_5_11 : Result 2 5 11 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_5_12 : Result 2 5 12 := by
  refine ⟨[([0,5,12,14,18,18,25,29],202153784584),([0,5,12,14,18,22,25,25],202153784584)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_5_13 : Result 2 5 13 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_5_14 : Result 2 5 14 := by
  refine ⟨[([0,5,14,14,16,18,25,29],202222007282),([0,5,14,14,18,20,25,25],202188100034),([0,5,14,14,18,21,24,25],202188100034)],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_5_15 : Result 2 5 15 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_7_7 : Result 2 7 7 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_7_8 : Result 2 7 8 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_7_9 : Result 2 7 9 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_7_11 : Result 2 7 11 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_7_12 : Result 2 7 12 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_7_13 : Result 2 7 13 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_7_15 : Result 2 7 15 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_12_12 : Result 2 12 12 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_12_13 : Result 2 12 13 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_12_15 : Result 2 12 15 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_13_13 : Result 2 13 13 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_13_14 : Result 2 13 14 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_13_15 : Result 2 13 15 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem case2_15_15 : Result 2 15 15 := by
  refine ⟨[],?_,?_⟩
  · rw [←fastPrefix_eq]; decide
  · apply fastAll_sound; decide

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group2_0 (b : Fin 16) (hab : 0 ≤ b) (hg : symGate (wt 2) 0 b.val) : Result 2 0 b := by
  fin_cases b
  · exact case2_0_0
  · exact case2_0_1
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 0 2) hg).elim
  · exact case2_0_3
  · exact case2_0_4
  · exact case2_0_5
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 0 6) hg).elim
  · exact case2_0_7
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 0 8) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 0 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 0 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 0 11) hg).elim
  · exact case2_0_12
  · exact case2_0_13
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 0 14) hg).elim
  · exact case2_0_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group2_1 (b : Fin 16) (hab : 1 ≤ b) (hg : symGate (wt 2) 1 b.val) : Result 2 1 b := by
  fin_cases b
  · exact ((by decide : ¬(1:Fin 16) ≤ 0) hab).elim
  · exact case2_1_1
  · exact case2_1_2
  · exact case2_1_3
  · exact case2_1_4
  · exact case2_1_5
  · exact case2_1_6
  · exact case2_1_7
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 1 8) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 1 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 1 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 1 11) hg).elim
  · exact case2_1_12
  · exact case2_1_13
  · exact case2_1_14
  · exact case2_1_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group2_2 (b : Fin 16) (hab : 2 ≤ b) (hg : symGate (wt 2) 2 b.val) : Result 2 2 b := by
  fin_cases b
  · exact ((by decide : ¬(2:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(2:Fin 16) ≤ 1) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 2 2) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 2 3) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 2 4) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 2 5) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 2 6) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 2 7) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 2 8) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 2 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 2 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 2 11) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 2 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 2 13) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 2 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 2 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group2_3 (b : Fin 16) (hab : 3 ≤ b) (hg : symGate (wt 2) 3 b.val) : Result 2 3 b := by
  fin_cases b
  · exact ((by decide : ¬(3:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(3:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(3:Fin 16) ≤ 2) hab).elim
  · exact case2_3_3
  · exact case2_3_4
  · exact case2_3_5
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 3 6) hg).elim
  · exact case2_3_7
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 3 8) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 3 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 3 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 3 11) hg).elim
  · exact case2_3_12
  · exact case2_3_13
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 3 14) hg).elim
  · exact case2_3_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group2_4 (b : Fin 16) (hab : 4 ≤ b) (hg : symGate (wt 2) 4 b.val) : Result 2 4 b := by
  fin_cases b
  · exact ((by decide : ¬(4:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(4:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(4:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(4:Fin 16) ≤ 3) hab).elim
  · exact case2_4_4
  · exact case2_4_5
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 4 6) hg).elim
  · exact case2_4_7
  · exact case2_4_8
  · exact case2_4_9
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 4 10) hg).elim
  · exact case2_4_11
  · exact case2_4_12
  · exact case2_4_13
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 4 14) hg).elim
  · exact case2_4_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group2_5 (b : Fin 16) (hab : 5 ≤ b) (hg : symGate (wt 2) 5 b.val) : Result 2 5 b := by
  fin_cases b
  · exact ((by decide : ¬(5:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(5:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(5:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(5:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(5:Fin 16) ≤ 4) hab).elim
  · exact case2_5_5
  · exact case2_5_6
  · exact case2_5_7
  · exact case2_5_8
  · exact case2_5_9
  · exact case2_5_10
  · exact case2_5_11
  · exact case2_5_12
  · exact case2_5_13
  · exact case2_5_14
  · exact case2_5_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group2_6 (b : Fin 16) (hab : 6 ≤ b) (hg : symGate (wt 2) 6 b.val) : Result 2 6 b := by
  fin_cases b
  · exact ((by decide : ¬(6:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(6:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(6:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(6:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(6:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(6:Fin 16) ≤ 5) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 6 6) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 6 7) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 6 8) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 6 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 6 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 6 11) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 6 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 6 13) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 6 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 6 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group2_7 (b : Fin 16) (hab : 7 ≤ b) (hg : symGate (wt 2) 7 b.val) : Result 2 7 b := by
  fin_cases b
  · exact ((by decide : ¬(7:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(7:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(7:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(7:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(7:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(7:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(7:Fin 16) ≤ 6) hab).elim
  · exact case2_7_7
  · exact case2_7_8
  · exact case2_7_9
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 7 10) hg).elim
  · exact case2_7_11
  · exact case2_7_12
  · exact case2_7_13
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 7 14) hg).elim
  · exact case2_7_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group2_8 (b : Fin 16) (hab : 8 ≤ b) (hg : symGate (wt 2) 8 b.val) : Result 2 8 b := by
  fin_cases b
  · exact ((by decide : ¬(8:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(8:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(8:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(8:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(8:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(8:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(8:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(8:Fin 16) ≤ 7) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 8 8) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 8 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 8 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 8 11) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 8 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 8 13) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 8 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 8 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group2_9 (b : Fin 16) (hab : 9 ≤ b) (hg : symGate (wt 2) 9 b.val) : Result 2 9 b := by
  fin_cases b
  · exact ((by decide : ¬(9:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 7) hab).elim
  · exact ((by decide : ¬(9:Fin 16) ≤ 8) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 9 9) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 9 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 9 11) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 9 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 9 13) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 9 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 9 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group2_10 (b : Fin 16) (hab : 10 ≤ b) (hg : symGate (wt 2) 10 b.val) : Result 2 10 b := by
  fin_cases b
  · exact ((by decide : ¬(10:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 7) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 8) hab).elim
  · exact ((by decide : ¬(10:Fin 16) ≤ 9) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 10 10) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 10 11) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 10 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 10 13) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 10 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 10 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group2_11 (b : Fin 16) (hab : 11 ≤ b) (hg : symGate (wt 2) 11 b.val) : Result 2 11 b := by
  fin_cases b
  · exact ((by decide : ¬(11:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 7) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 8) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 9) hab).elim
  · exact ((by decide : ¬(11:Fin 16) ≤ 10) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 11 11) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 11 12) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 11 13) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 11 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 11 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group2_12 (b : Fin 16) (hab : 12 ≤ b) (hg : symGate (wt 2) 12 b.val) : Result 2 12 b := by
  fin_cases b
  · exact ((by decide : ¬(12:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 7) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 8) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 9) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 10) hab).elim
  · exact ((by decide : ¬(12:Fin 16) ≤ 11) hab).elim
  · exact case2_12_12
  · exact case2_12_13
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 12 14) hg).elim
  · exact case2_12_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group2_13 (b : Fin 16) (hab : 13 ≤ b) (hg : symGate (wt 2) 13 b.val) : Result 2 13 b := by
  fin_cases b
  · exact ((by decide : ¬(13:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 7) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 8) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 9) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 10) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 11) hab).elim
  · exact ((by decide : ¬(13:Fin 16) ≤ 12) hab).elim
  · exact case2_13_13
  · exact case2_13_14
  · exact case2_13_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group2_14 (b : Fin 16) (hab : 14 ≤ b) (hg : symGate (wt 2) 14 b.val) : Result 2 14 b := by
  fin_cases b
  · exact ((by decide : ¬(14:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 7) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 8) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 9) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 10) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 11) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 12) hab).elim
  · exact ((by decide : ¬(14:Fin 16) ≤ 13) hab).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 14 14) hg).elim
  · exact ((by unfold symGate; decide : ¬symGate (wt 2) 14 15) hg).elim

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem group2_15 (b : Fin 16) (hab : 15 ≤ b) (hg : symGate (wt 2) 15 b.val) : Result 2 15 b := by
  fin_cases b
  · exact ((by decide : ¬(15:Fin 16) ≤ 0) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 1) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 2) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 3) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 4) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 5) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 6) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 7) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 8) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 9) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 10) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 11) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 12) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 13) hab).elim
  · exact ((by decide : ¬(15:Fin 16) ≤ 14) hab).elim
  · exact case2_15_15

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem results (k : Fin 3) (a b : Fin 16) (hab : a ≤ b) (hg : symGate (wt k) a.val b.val) : Result k a b := by
  fin_cases k <;> fin_cases a
  · exact group0_0 b hab hg
  · exact group0_1 b hab hg
  · exact group0_2 b hab hg
  · exact group0_3 b hab hg
  · exact group0_4 b hab hg
  · exact group0_5 b hab hg
  · exact group0_6 b hab hg
  · exact group0_7 b hab hg
  · exact group0_8 b hab hg
  · exact group0_9 b hab hg
  · exact group0_10 b hab hg
  · exact group0_11 b hab hg
  · exact group0_12 b hab hg
  · exact group0_13 b hab hg
  · exact group0_14 b hab hg
  · exact group0_15 b hab hg
  · exact group1_0 b hab hg
  · exact group1_1 b hab hg
  · exact group1_2 b hab hg
  · exact group1_3 b hab hg
  · exact group1_4 b hab hg
  · exact group1_5 b hab hg
  · exact group1_6 b hab hg
  · exact group1_7 b hab hg
  · exact group1_8 b hab hg
  · exact group1_9 b hab hg
  · exact group1_10 b hab hg
  · exact group1_11 b hab hg
  · exact group1_12 b hab hg
  · exact group1_13 b hab hg
  · exact group1_14 b hab hg
  · exact group1_15 b hab hg
  · exact group2_0 b hab hg
  · exact group2_1 b hab hg
  · exact group2_2 b hab hg
  · exact group2_3 b hab hg
  · exact group2_4 b hab hg
  · exact group2_5 b hab hg
  · exact group2_6 b hab hg
  · exact group2_7 b hab hg
  · exact group2_8 b hab hg
  · exact group2_9 b hab hg
  · exact group2_10 b hab hg
  · exact group2_11 b hab hg
  · exact group2_12 b hab hg
  · exact group2_13 b hab hg
  · exact group2_14 b hab hg
  · exact group2_15 b hab hg

end LightRows
open LightRows in
set_option synthInstance.maxSize 512 in
set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H2_R2_H1_R1_H3_R1_H1_R1.H3 := by
  intro L
  dsimp only
  intro hlen hs hhead hhi hbal hc hd hl hm hg
  have hw : ∃ k : Fin 3, rowCount L = wt k := by
    rcases hbal with h|h|h
    · exact ⟨0,funext h⟩
    · exact ⟨1,funext h⟩
    · exact ⟨2,funext h⟩
  obtain ⟨k,hk⟩ := hw
  have hv : colValid (rowCount L) L = true := decide_eq_true ⟨hc,hd,hl,hm⟩
  have gate : symGate (rowCount L) (L[1]?.getD 0) (L[2]?.getD 0) := hg
  rw [hk] at hv gate
  obtain ⟨a,b,hab,hg',hmem⟩ := coverage (wt k) (by fin_cases k <;> decide) L hlen hs hhead hhi (congrFun hk) hv gate
  obtain ⟨D,hkeys,hall⟩ := results k a b hab hg'
  rw [←hkeys] at hmem
  obtain ⟨⟨L',c⟩,he,heq⟩ := List.mem_map.mp hmem
  change L'=L at heq
  subst L'
  obtain ⟨hi,h⟩ := of_decide_eq_true (List.all_eq_true.mp hall _ he)
  exact ⟨⟨certMap c,hi⟩,h⟩
