import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib
-- Credit: @wholien
-- Credit: @kumagi (the parent reduction's indexing argument, strengthened below)
/-! The dense five-branch cores with at least five edges. Try the exterior
alone, then attach a single vertex of the independent ten-set. In a failed
placement, its allowed neighbours are restricted. Counting these incidences
produces two small attachments or a larger independent set. -/
namespace DenseFiveBranch
open SimpleGraph Finset
open scoped Classical
abbrev V := Fin 23
abbrev G := SimpleGraph V
abbrev E := Fin 13 → Fin 13 → Bool
abbrev R := Fin 13 → Bool
def mask (m : Fin 4) : ℕ := ![14855280693082744087392632874,4951760378943817067685560330,604831853708092460023990,40564825856395375891792278241302] m
def goal (m : Fin 4) (C : G) := ({ Adj := fun i j => i ≠ j ∧ (mask m).testBit ((min i j).val*12+(max i j).val) = false, symm := ⟨fun i j h => ⟨h.1.symm, by simpa [min_comm j i,max_comm j i] using h.2⟩⟩, loopless := ⟨by simp⟩ } : SimpleGraph (Fin 12)) ⊑ Cᶜ
def loc (w : ℕ) (i : Fin 12) := (w >>> (4*i.val)) % 16
def ix (i : ℕ) := Fin.ofNat 13 i
def check (m : Fin 4) (e : E) (r : R) (w : ℕ) := decide (∀ i : Fin 12, loc w i ≤ 13 ∧ ∀ j : Fin 12, i < j →
  loc w i ≠ loc w j ∧ ((mask m).testBit (12*i.val+j.val) = false →
    (if loc w i = 13 then r (ix (loc w j)) else if loc w j = 13 then r (ix (loc w i)) else e (ix (loc w i)) (ix (loc w j))) = false))
variable {C : G} {m : Fin 4} {g : Fin 13 ↪ V} {s : V} {e : E} {r : R} {k w : ℕ}
structure Fit (C : G) (g : Fin 13 ↪ V) (s : V) (e : E) (r : R) : Prop where
  outside : ∀ i, g i ≠ s
  edges : ∀ i j, C.Adj (g i) (g j) → e i j = true
  real : ∀ i j : Fin 13, i.val < 5 → i < j → e i j = true → C.Adj (g i) (g j)
  row : ∀ i, C.Adj (g i) s → r i = true
lemma place (f : Fit C g s e r) (ok : check m e r w = true) : goal m C := by
  have H := of_decide_eq_true ok
  let a (i : Fin 12) := if loc w i = 13 then s else g (ix (loc w i))
  have D (i j : Fin 12) (h : i < j) : a i ≠ a j ∧ ((mask m).testBit (12*i.val+j.val) = false → ¬C.Adj (a i) (a j)) := by
    obtain ⟨ne,bd⟩ := (H i).2 j h
    unfold a
    split_ifs at * with x y y
    · exact (ne (x.trans y.symm)).elim
    · exact ⟨(f.outside _).symm, fun z l => Bool.noConfusion ((bd z).symm.trans (f.row _ l.symm))⟩
    · exact ⟨f.outside _, fun z l => Bool.noConfusion ((bd z).symm.trans (f.row _ l))⟩
    · refine ⟨fun h' => ne ?_, fun z l => Bool.noConfusion ((bd z).symm.trans (f.edges _ _ l))⟩
      have h' := congrArg Fin.val (g.injective h')
      change loc w i % 13 = loc w j % 13 at h'
      have := (H i).1
      have := (H j).1
      omega
  have inj : Function.Injective a := by
    intro i j h
    exact le_antisymm (le_of_not_gt fun t => (D j i t).1 h.symm) (le_of_not_gt fun t => (D i j t).1 h)
  refine ⟨⟨⟨a,?_⟩,inj⟩⟩
  intro i j h
  refine ⟨inj.ne h.1,?_⟩
  rcases lt_or_gt_of_ne h.1 with l|l
  · apply (D i j l).2
    simpa [min_eq_left l.le,max_eq_right l.le,Nat.mul_comm] using h.2
  · intro z
    apply (D j i l).2 _ z.symm
    simpa [min_eq_right l.le,max_eq_left l.le,Nat.mul_comm] using h.2

def score (r : R) (i : Fin 13) : ℕ := if r i then 1 else 0

def left (k : ℕ) := ix (k % 16)
def mid (k : ℕ) := ix (k / 16 % 16)
def right (k : ℕ) := ix (k / 256)
def allow (k : ℕ) (r : R) := if k < 13 then !r (ix k) else
  decide (score r (left k) + score r (mid k) + score r (right k) ≤ 1)
def eraseEdge (e : E) (a b : Fin 13) : E := fun i j => e i j && !(decide (i=a ∧ j=b ∨ i=b ∧ j=a))
def eraseV (r : R) (a : Fin 13) : R := fun i => r i && decide (i ≠ a)
def cover (m : Fin 4) (k : ℕ) : ℕ → E → R → ℕ → Bool
  | 0, _, _, _ => false
  | n+1, e, r, z => if z%4 = 0 then allow k r else if z%4 ≠ 3 then check m e r (z >>> 2) else
    let a := ix ((z >>> 2)%16)
    let b := ix ((z >>> 6)%16)
    let l := (z >>> 10)%65536
    let u := (z >>> 26)%65536
    (if a.val < 5 ∧ a < b ∧ e a b = true then true else cover m k n (eraseEdge e a b) r (z >>> 42)) && cover m k n e (eraseV r a) (z >>> (42+l)) && cover m k n e (eraseV r b) (z >>> (42+l+u))
lemma restrictRow (ht : C.CliqueFree 3) (no : ¬goal m C) {n : ℕ} (f : Fit C g s e r)
    (h : cover m k n e r w = true) : ∃ t : R, allow k t = true ∧ ∀ i, C.Adj (g i) s → t i = true := by
  induction n generalizing e r w with
  | zero => simp [cover] at h
  | succ n ih =>
    rw [cover] at h
    split at h
    · exact ⟨r,h,f.row⟩
    split at h
    · exact (no (place f h)).elim
    simp only [Bool.and_eq_true] at h
    let a := ix ((w >>> 2)%16)
    let b := ix ((w >>> 6)%16)
    by_cases hab : C.Adj (g a) (g b)
    · have drop (i) (d : ¬C.Adj (g i) s) : Fit C g s e (eraseV r i) := by
        refine ⟨f.outside,f.edges,f.real,fun j l => Bool.and_eq_true_iff.mpr ⟨f.row j l,decide_eq_true ?_⟩⟩
        exact fun eq => d (eq ▸ l)
      by_cases ha : C.Adj (g a) s
      · exact ih (drop b (fun hb => C.isIndepSet_neighborSet_of_triangleFree ht s ha.symm hb.symm hab.ne hab)) h.2
      · exact ih (drop a ha) h.1.2
    · have neg : ¬(a.val < 5 ∧ a < b ∧ e a b = true) := fun l => hab (f.real _ _ l.1 l.2.1 l.2.2)
      have h0 := h.1.1
      rw [if_neg neg] at h0
      refine ih (e:=eraseEdge e a b) (r:=r) ⟨f.outside,?_,fun i j hi hij he => f.real _ _ hi hij (Bool.and_eq_true_iff.mp he).1,f.row⟩ h0
      intro i j l
      simp only [eraseEdge,f.edges _ _ l,Bool.true_and,Bool.not_eq_true',decide_eq_false_iff_not]
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact hab l
      · exact hab l.symm

open OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1

def cert (m : Fin 4) (e : E) (k z : ℕ) :=
  decide (k < 13 ∨ (left k ≠ mid k ∧ left k ≠ right k ∧ mid k ≠ right k)) &&
  cover m k 31 e (fun _ => true) z
set_option maxHeartbeats 3500000 in
lemma finish (S : Finset V) (sz : S.card = 10) (ind : C.IsIndepSet (S : Set V))
    (ht : C.CliqueFree 3) (ha : ∀ A : Finset V, C.IsIndepSet (A : Set V) → A.card ≤ 10)
    (out : ∀ i, g i ∉ S) (edges : ∀ i j, C.Adj (g i) (g j) → e i j = true)
    (real : ∀ i j : Fin 13, i.val < 5 → i < j → e i j = true → C.Adj (g i) (g j))
    (h : cert m e k w = true) : goal m C := by
  classical
  by_contra no
  obtain ⟨hl, hc⟩ := Bool.and_eq_true_iff.mp h
  have restr (s) (hs : s ∈ S) := restrictRow ht no (g:=g) (s:=s)
    ⟨fun i eq => out i (eq.symm ▸ hs),edges,real,fun _ _ => rfl⟩ hc
  let D (i : Fin 13) := (S.filter (C.Adj (g i))).card
  have pos (i) : 1 ≤ D i := by
    by_contra! hn
    have b : C.IsIndepSet (↑(insert (g i) S : Finset V) : Set V) := by
      have none (s) (hs : s ∈ S) (ad : C.Adj (g i) s) : False := by
        have : 0 < D i := card_pos.mpr ⟨s,mem_filter.mpr ⟨hs,ad⟩⟩
        omega
      intro u hu v hv ne ad
      rcases mem_insert.mp hu with rfl|hu <;> rcases mem_insert.mp hv with rfl|hv
      · exact ne rfl
      · exact none _ hv ad
      · exact none _ hu ad.symm
      · exact ind hu hv ne ad
    have := ha _ b
    rw [card_insert_of_notMem (out i),sz] at this
    omega
  have pair (i j : Fin 13) (ne : i ≠ j) : ¬ (D i ≤ 3 ∧ D j ≤ 4 ∨ D j ≤ 3 ∧ D i ≤ 4) :=
    fun q => no (two_small_attachments m C ht S sz ind (g i) (g j) (out i) (out j) (g.injective.ne ne) (Or.inl q))
  let A (i : Fin 13) (s : V) : ℕ := if C.Adj (g i) s then 1 else 0
  have sm (i) : ∑ s ∈ S, A i s = D i := by simp [A,D]
  have bound (s) (r : R) (f : ∀ i, C.Adj (g i) s → r i = true) (i) : A i s ≤ score r i := by
    unfold A score; split <;> simp_all only [if_pos, Nat.zero_le] <;> grind
  by_cases hk : k < 13
  · obtain ⟨s,hs⟩ := card_pos.mp (show 0 < (S.filter (C.Adj (g (ix k)))).card from pos _)
    obtain ⟨r,hr,f⟩ := restr s (mem_filter.mp hs).1
    simp [allow,hk,f _ (mem_filter.mp hs).2] at hr

  obtain ⟨ab,ac,bc⟩ := (of_decide_eq_true hl).resolve_left hk
  have sum : ∑ s ∈ S, (A (left k) s + A (mid k) s + A (right k) s) ≤ ∑ _s ∈ S, (1:ℕ) := by
    apply sum_le_sum
    intro s hs
    obtain ⟨r,hr,f⟩ := restr s hs
    simp only [allow, if_neg hk, decide_eq_true_eq] at hr
    exact le_trans (Nat.add_le_add (Nat.add_le_add (bound s r f _) (bound s r f _)) (bound s r f _)) hr
  simp only [sum_add_distrib,sm,sum_const,sz,smul_eq_mul,mul_one] at sum
  have := pair _ _ ab; have := pair _ _ ac; have := pair _ _ bc
  have := pos (left k); have := pos (mid k); have := pos (right k)
  omega
open OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
def pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
def code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
def core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
def need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
def eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
def edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
local instance inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
abbrev Key := Fin 9 × Fin 9 × Fin 9 × Fin 9 × Fin 9
def qMax (a b c d f:Fin 9):Fin 5:=Fin.ofNat 5 ((8-a.val-b.val-c.val-d.val-f.val)/2)
def grid (e:Fin 14):List Key:=
    (((List.range 9).flatMap fun a=>
      (List.range (9-a)).flatMap fun b=>
      (List.range (9-a-b)).flatMap fun c=>
      (List.range (9-a-b-c)).flatMap fun d=>
      (List.range (9-a-b-c-d)).map fun f=>
        (Fin.ofNat 9 a,Fin.ofNat 9 b,Fin.ofNat 9 c,Fin.ofNat 9 d,Fin.ofNat 9 f))).filter
      (fun z=>decide (eligible e z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2 (qMax z.1 z.2.1 z.2.2.1 z.2.2.2.1 z.2.2.2.2)))

def exterior (j : Fin 14) (x : Key) : E := edge j x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2 (qMax x.1 x.2.1 x.2.2.1 x.2.2.2.1 x.2.2.2.2)
def solved (j : Fin 14) (x : Key) := ∀ m : Fin 4, ∃ k w, cert m (exterior j x) k w = true
def batch (j : Fin 14) (l : List Key) (b : ℕ) : Bool := match l with
  | [] => true
  | x::xs => decide (∀ m : Fin 4,
      let z := b >>> (50*m.val)
      cert m (exterior j x) 0 (z%2^50) = true) && batch j xs (b >>> 200)
lemma batch_ok (j : Fin 14) (l : List Key) (b : ℕ) (ok : batch j l b = true) : ∀ x ∈ l, solved j x := by
  induction l generalizing b with
  | nil => simp
  | cons x xs ih =>
    rw [batch,Bool.and_eq_true] at ok
    intro y hy
    rcases List.mem_cons.mp hy with rfl|hy
    · exact fun m => ⟨0,_,of_decide_eq_true ok.1 m⟩
    · exact ih _ ok.2 y hy


def moves (j : Fin 14) : List (Fin 5 → Fin 5) :=
  if j = 11 then [![0, 1, 3, 2, 4]] else
  if j = 12 then [![0, 1, 2, 4, 3],![0, 1, 3, 2, 4],![0, 1, 3, 4, 2],![0, 1, 4, 2, 3],![0, 1, 4, 3, 2],![1, 0, 2, 3, 4],![1, 0, 2, 4, 3],![1, 0, 3, 2, 4],![1, 0, 3, 4, 2],![1, 0, 4, 2, 3],![1, 0, 4, 3, 2]] else
  if j = 13 then [![0, 2, 1, 4, 3],![1, 0, 3, 2, 4],![1, 3, 0, 4, 2],![2, 0, 4, 1, 3],![2, 4, 0, 3, 1],![3, 1, 4, 0, 2],![3, 4, 1, 2, 0],![4, 2, 3, 0, 1],![4, 3, 2, 1, 0]] else
  []
def value (l : Fin 5 → ℕ) := (((l 0 * 9 + l 1) * 9 + l 2) * 9 + l 3) * 9 + l 4
def counts (z : Key) : Fin 5 → ℕ := ![z.1.val,z.2.1.val,z.2.2.1.val,z.2.2.2.1.val,z.2.2.2.2.val]
def ordered (j : Fin 14) (z : Key) := (moves j).all (fun p => decide (value (counts z) ≤ value (counts z ∘ p)))
def reps (j : Fin 14) := (grid j).filter (ordered j)
set_option maxHeartbeats 0 in
lemma moves_ok : ∀ j : Fin 14, (moves j).all (fun p => decide (Function.Injective p ∧ ∀ i k, core j i k = core j (p i) (p k))) = true := by decide +kernel
def part11_0 : List Key := [(0, 0, 0, 0, 1), (0, 0, 0, 0, 2), (0, 0, 0, 0, 3), (0, 0, 0, 0, 4), (0, 0, 0, 0, 5), (0, 0, 0, 0, 6), (0, 0, 0, 0, 7), (0, 0, 0, 0, 8)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_0_ok : ∀ x ∈ part11_0, solved 11 x := by
  exact batch_ok _ _ 0xcba98763512072ea61d944c81cba98765312072ea61d94c481cba98763512072ea61d944c81cba98765312072ea61d94c481c65a9873b120596a61f2c4c8165a987cb3120596a61f2cc481bc659873a120719661ee84c81c65987ba3120719661ee8c481a876cb53912061d972ea44c81876cb5a9312061db2d6a4c48192ba31c78654715daea604c81c97ba268145366c8c71e9a15186cb54a973215962b2e4c5c81658cba9731206299532e4dc855cba98764321715e6ea0c5881c75ba986342155f2ea618d085 (by decide +kernel)
def part11_1 : List Key := [(0, 0, 0, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_1_ok : ∀ x ∈ part11_1, solved 11 x := by
  intro x hx; rw [part11_1,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x22944f2e41d91,by decide +kernel⟩
  · exact ⟨0,0x161b2ea5c5009,by decide +kernel⟩
  · exact ⟨0,0x8ac264053b1d62ac99014f075cb68a9725431400c800cb2f89c264053b1d626c99014f075cb68a9725431400c800cb2fa968cb7254314030000caa77ac264053b1d5eac99014f075cb68a9725431400c800cb2f79c264053b1d5e6c99014f075cb68a9725431400c800cb2fa968cb7254314030000caa7876acb9254314077000ca1f00008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x22b2da549d0c5,by decide +kernel⟩
def part11_2 : List Key := [(0, 0, 0, 1, 2), (0, 0, 0, 1, 3), (0, 0, 0, 1, 4), (0, 0, 0, 1, 5), (0, 0, 0, 1, 6), (0, 0, 0, 1, 7), (0, 0, 0, 2, 1), (0, 0, 0, 2, 2), (0, 0, 0, 2, 3), (0, 0, 0, 2, 4), (0, 0, 0, 2, 5), (0, 0, 0, 2, 6), (0, 0, 0, 3, 1), (0, 0, 0, 3, 2), (0, 0, 0, 3, 3), (0, 0, 0, 3, 4), (0, 0, 0, 3, 5), (0, 0, 0, 4, 1), (0, 0, 0, 4, 2), (0, 0, 0, 4, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_2_ok : ∀ x ∈ part11_2, solved 11 x := by
  exact batch_ok _ _ 0xc7658ba1924071d96e2a44811cba7659814026c71d968a50211876cb5a290461d972ea448118765c1ba29404721d96ae4811c9ba8427631571d9626e85081c7658ba9412071d962ea50481cba98762503172ea5e194804dc76ba958031272ea5da14c0852bca94781635716dda84a5201cba21794368572ea5da14c0852acb94781635595eb2c4a61016a9cb5871402685b2d64a101dc9ba84726531715daea604811c76ba94853125ee6131a94c498acb792643155961f2ea45081657cba9841206b1d8c96c6611cba98657023172ea61d94804dcb6a985703125b2ea615c0c49cba98657023172ea61d94804dcb6a985703125b2ea615c0c4961cba259840761ea72d94804d8c67a95b03125b21ea56c0c49b9c87426a513715a6e84a1d01c98ba67435214b2612e99c4d5a8cb74269513594632ea5c9016a8cb57914026b21d09ac654d7cba98264513715daea605081c76ba98453125e72e89a0514dcba98765201372ea61d94804dcba98765203172ea61d58084dcba98765201372ea61d94804dcba98765203172ea61d58084d76a9cb8520135daa632d4804d76a98cb520315f1aa616c084dc2ba9153847671da62e94804dc7698ba520314ae6131e984d55acb892134765a1eb2e54804d687cba9520316b21d086da54dc7ba649852317145eea618901c76ba9842531725d92ea094c5 (by decide +kernel)
def part11_3 : List Key := [(0, 0, 0, 4, 4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_3_ok : ∀ x ∈ part11_3, solved 11 x := by
  intro x hx; rw [part11_3,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨3,0x161db2c2b64490000800020f000080001cf0000800018f0000800014f00e2000031c04380000c3,by decide +kernel⟩
  · exact ⟨0,0x232c49e981255,by decide +kernel⟩
  · exact ⟨0,0x21f196c4a9241,by decide +kernel⟩
  · exact ⟨0,0x21c498316e925,by decide +kernel⟩
def part11_4 : List Key := [(0, 0, 0, 5, 1), (0, 0, 0, 5, 2), (0, 0, 0, 5, 3), (0, 0, 0, 6, 1), (0, 0, 0, 6, 2), (0, 0, 0, 7, 1), (0, 0, 1, 1, 1), (0, 0, 1, 1, 2), (0, 0, 1, 1, 3), (0, 0, 1, 1, 4), (0, 0, 1, 1, 5), (0, 0, 1, 1, 6), (0, 0, 1, 2, 1), (0, 0, 1, 2, 2), (0, 0, 1, 2, 3), (0, 0, 1, 2, 4), (0, 0, 1, 2, 5), (0, 0, 1, 3, 1), (0, 0, 1, 3, 2), (0, 0, 1, 3, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_4_ok : ∀ x ∈ part11_4, solved 11 x := by
  exact batch_ok _ _ 0x58c763b42a19721dad6a44811c8752b1a43696f144a29c1259c68a9475b1025a29f2d4650096a9cb854120771aa5215c2c49c9ba84576321721dae9465009c876b9a5412066e1cf1a85149cba98765023172ea5e194804dc76ba95203185d72ea5880c615bca9473218671ed5a8865201c76ba95203185d72ea5880c615acb9478213659e972c865201976cb852031a6b1449a6c121d59ba84c72613715e6e9218c41c76ba948531256e6131e9884d8acb7956432159e172ea450816a5cb7198204629d8f2e451496cba9875301272ea61d94c049cba9867530215b2ea615c0c496cba9875301272ea61d94c049cba9867530215b2ea615c0c49687acb95301261ea72d94c04987a9c6b530215b21ea56c0c495cba639128477165ae8c611c1c98ba63124755ae613169cc49a8cb7456932161d972ea40c85865cba9302175aa1d32e54c49c9ba68745321715daea6050c1c76ba984531259f2ea6114c495ba9876c142056ea631d850815ba9876c412056ea61db10481165a987c2b04596a61f2c481165a9817c2b404596a631ec811c5a9876b1420716a62dd85081c5a9876b4120716a61dad048176598cb1a2405d96722e848117cb659a81402705d966ca90211c65987b2a04719661ee84811c659817b2a404719662de88117659cb8a14205d9662b2c508176598cba41205d96632e90481 (by decide +kernel)
def part11_5 : List Key := [(0, 0, 1, 3, 4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_5_ok : ∀ x ∈ part11_5, solved 11 x := by
  intro x hx; rw [part11_5,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨4,0x9cba8735d62162404b1ed75a90032000031c672ea15f481989012c7b5d6a400c800014b008e000021c00020000c4c00020000b4c00020000a4c0002000094c07d8000103,by decide +kernel⟩
  · exact ⟨0,0x321d4ac284da5,by decide +kernel⟩
  · exact ⟨0,0x1a315ec869241,by decide +kernel⟩
  · exact ⟨0,0x1960709ee9025,by decide +kernel⟩
def part11_6 : List Key := [(0, 0, 1, 4, 1), (0, 0, 1, 4, 2), (0, 0, 1, 4, 3), (0, 0, 1, 5, 1), (0, 0, 1, 5, 2), (0, 0, 1, 6, 1), (0, 0, 2, 2, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_6_ok : ∀ x ∈ part11_6, solved 11 x := by
  exact batch_ok _ _ 0x98ba73c64512715a2ea51c4c1c87ba516930466e1cf1a85149c6ba987541025aea61d4710096ba98c75412071aea615c500976acb49581025daa63146d00976a9cb8541205db2d29642049bc6a9875410271aa61d46d009c6a98b7541206f1aa615c500987695cb1a24061da716e848118cb5271604a9721449ed812a5c76ba495810271da62d469009c769ba85412071ee919642049a876cb95410261da72d4690098769cab541206b21da56c5009 (by decide +kernel)
def part11_7 : List Key := [(0, 0, 2, 2, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_7_ok : ∀ x ∈ part11_7, solved 11 x := by
  intro x hx; rw [part11_7,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x1b21ce92c4965,by decide +kernel⟩
  · exact ⟨2,0x10a87695c4db442a1da56d371c6583b7a1249400c800cb2f618cb579d34a5462f19e74d29c6583b7a1249400c800cb2f00c00000a4d45f2da2b4d25517bc68ad34971960ede8492500320032cbc03000002535176cabd4389545daeb350e25c6583b7a1249400c800cb2f67194cbda38555c652f368e19c6583b7a1249400c800cb2f00c00000a4daa44d5d236f15a9136748dcb71960ede8492500320032cbc03000002530294000083d461b2acd35e56185bac34d7971960ede8492500320032cbd462532ceb5d961894bc3ad7571960ede8492500320032cbc03000002936a9135847dbc56a44da11f72dc6583b7a1249400c800cb2f00c0000094c0a500001cf0000800018b0000800014b0868000021c2250000083,by decide +kernel⟩
  · exact ⟨0,0x1962b2d25cc41,by decide +kernel⟩
  · exact ⟨0,0x22b2e519cc495,by decide +kernel⟩
def part11_8 : List Key := [(0, 0, 2, 2, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_8_ok : ∀ x ∈ part11_8, solved 11 x := by
  intro x hx; rw [part11_8,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x1b21ced284965,by decide +kernel⟩
  · exact ⟨800,0x80000c31461b2deb4c250000800020f000080001cf0000800018b0000800014b00e2000021c0438000083,by decide +kernel⟩
  · exact ⟨0,0x316da29c6500d,by decide +kernel⟩
  · exact ⟨0,0x22f2a519cc495,by decide +kernel⟩
def part11_9 : List Key := [(0, 0, 2, 2, 4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_9_ok : ∀ x ∈ part11_9, solved 11 x := by
  intro x hx; rw [part11_9,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x1b21cec284965,by decide +kernel⟩
  · exact ⟨4,0x506cba8d7319645b2e9600b5d9018dc7b625a400c800018b008e000031dc232e9b548659cba5628d137400c80001cf008e000052c00020000c4c00020000b4c00020000a4c0002000094c0948000103,by decide +kernel⟩
  · exact ⟨0,0x32e9a60dc1485,by decide +kernel⟩
  · exact ⟨0,0x32ea6195c0c85,by decide +kernel⟩
def part11_10 : List Key := [(0, 0, 2, 3, 1), (0, 0, 2, 3, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_10_ok : ∀ x ∈ part11_10, solved 11 x := by
  exact batch_ok _ _ 0x69c873b4251a7166da129cc41c65b48a702195b2e9215c08656acb94587301661db2e914481965cb817a2045aa72e150481d (by decide +kernel)
def part11_11 : List Key := [(0, 0, 2, 3, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_11_ok : ∀ x ∈ part11_11, solved 11 x := by
  intro x hx; rw [part11_11,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨800,0x80000c331e605ad4b6810000800024f0000800020f000080001cf0000800018b0000800014b010e000021c04e8000083,by decide +kernel⟩
  · exact ⟨3,0x1c5a6316f4829901cd8b7625a672c4a151b69d00320000a4c023800018b80c7ba1d6259645a9230af55d00320000b4df2c4a59176a100320000a4c03a800014b0000800024f0000800020f000080001cf0282000031c0ab80000c3,by decide +kernel⟩
  · exact ⟨0,0x2631dad469009,by decide +kernel⟩
  · exact ⟨0,0x2722e91d94805,by decide +kernel⟩
def part11_12 : List Key := [(0, 0, 2, 4, 1), (0, 0, 2, 4, 2), (0, 0, 2, 5, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_12_ok : ∀ x ∈ part11_12, solved 11 x := by
  exact batch_ok _ _ 0x7ba9865c14205eea5a1471009765ba918c2045b1eea550482187a9c65b142061ea5b146d009865c47ba02195a32d1d680865c7a9865b142071ea5a146d009c657a918b2045af1ea5504821 (by decide +kernel)
def part11_13 : List Key := [(0, 0, 3, 3, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_13_ok : ∀ x ∈ part11_13, solved 11 x := by
  intro x hx; rw [part11_13,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨800,0x80000c3321d94682752dc08716a49db5400c80002d30000800020f000080001cb0000800018b0000800014b013e000021c05a8000083,by decide +kernel⟩
  · exact ⟨0,0x32a6d161c0c59,by decide +kernel⟩
  · exact ⟨0,0x3169da6d20c41,by decide +kernel⟩
  · exact ⟨0,0x316d1c29a60c5,by decide +kernel⟩
def part11_14 : List Key := [(0, 0, 3, 3, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_14_ok : ∀ x ∈ part11_14, solved 11 x := by
  intro x hx; rw [part11_14,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨800,0x80000c33061d96e8136581a9d706c5b4400c8000313a0851794cdb6400c80002d30000800020f000080001cb0000800018b0000800014b019a000021c0718000083,by decide +kernel⟩
  · exact ⟨2,0x5b15eae750216a9041b5cd87400c80003137a9045c1bd86400c80002d3000080001cb0000800018b0000800014b016e000021c0668000083,by decide +kernel⟩
  · exact ⟨0,0x196b1e52e0c41,by decide +kernel⟩
  · exact ⟨0,0x1b16e91e60c05,by decide +kernel⟩
def part11_15 : List Key := [(0, 0, 3, 4, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_15_ok : ∀ x ∈ part11_15, solved 11 x := by
  intro x hx; rw [part11_15,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨3,0x1e06ea58175317081ba645dc9400c8000313000080002cf0000800028f0000800024f0000800020f013e000031c05a80000c3,by decide +kernel⟩
  · exact ⟨0,0x21db12d680865,by decide +kernel⟩
  · exact ⟨0,0x22dea5b114841,by decide +kernel⟩
  · exact ⟨0,0x22f1281e59485,by decide +kernel⟩
def part11_16 : List Key := [(0, 1, 0, 0, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_16_ok : ∀ x ∈ part11_16, solved 11 x := by
  intro x hx; rw [part11_16,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x2294c72e49d91,by decide +kernel⟩
  · exact ⟨0,0x160b2ea5cc119,by decide +kernel⟩
  · exact ⟨0,0x94d26b2e1db52534a9cb876d6a5972e1cd04900320032a9c95ce6b2d21b52573a9cb486d6a5972e1cd04900320032a9e1d972ea4d04900c0003287c8e1172e69db523845bc9a76d72d96a61cd04900320032cbc8e1172ea5db523845bca976d72d96a61cd04900320032cbea5972e1cd04900c00032a9c8dd172e6a1b523745bc9a86d72d96a61cd04900320032cbc8dd172ea61b523745bca986d72d96a61cd04900320032cbea5972e1cd04900c00032a9e1d972ea4d04901dc003287c105000014700008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x1ab2d661d04c9,by decide +kernel⟩
def part11_17 : List Key := [(0, 1, 0, 0, 2), (0, 1, 0, 0, 3), (0, 1, 0, 0, 4), (0, 1, 0, 0, 5), (0, 1, 0, 0, 6), (0, 1, 0, 0, 7), (0, 1, 0, 1, 1), (0, 1, 0, 1, 2), (0, 1, 0, 1, 3), (0, 1, 0, 1, 4), (0, 1, 0, 1, 5), (0, 1, 0, 1, 6), (0, 1, 0, 2, 1), (0, 1, 0, 2, 2), (0, 1, 0, 2, 3), (0, 1, 0, 2, 4), (0, 1, 0, 2, 5), (0, 1, 0, 3, 1), (0, 1, 0, 3, 2), (0, 1, 0, 3, 3), (0, 1, 0, 3, 4), (0, 1, 0, 4, 1), (0, 1, 0, 4, 2), (0, 1, 0, 4, 3), (0, 1, 0, 5, 1), (0, 1, 0, 5, 2), (0, 1, 0, 6, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_17_ok : ∀ x ∈ part11_17, solved 11 x := by
  exact batch_ok _ _ 0x6ba987c451205aea61f1144816ba9875c41205aea61d7104817651a29c8b045daa722d4481176a9815c2b405daa60570ad01c6a987b4512071aa61ed14481c6a9875b412071aa61d6d048187695cb2a14061da716e884118cb769a5140261da72d690481b9c873564a127166ca129cd81c769815b2a4071da6056ca9015acb9428730661da72e914481876cb95a412061db2e56904816851c27ba4095a315ec4a9241c87ba965031272ea61d58c0855bca94821736716ca29da500dcba518243796572e9225cc4995acb948217365a1f296e48411687cb15a2940632a515ec4d89c9ba54827136714a252e9c0d9c87ba94563126272e95d04d89cba98765023172e9661d8804dcb7a986503125f2ea61940c497bca94513682716dca8da5201cb7a986503125f2ea61940c497acb9458361259eb166c852016a9cb7851402572a51e2cc499c9ba847562317165ca2e990c1c76ba495831272e611d68d8858acb7956431259d6b2e520481576cba9283045e172ea518c09cba98765023172e9a61d408c5cba98765031272ea61d5880c5cba98765023172e9a61d408c5cba98765031272ea61d5880c556cba329840761e9a72d408c587acb965031261eb2e55880c5b9c87465a231714a58eea011dc98ba57412635b2612e95cc49a8cb7465923161e9b2d4824c5587cba9264036b21d196ce4857cba98654231715e6ea0990c1c75ba98421365e72e9960d085cba98765032172ea61d940c85cba98765031272ea61d58c085cba98765032172ea61d940c85cba98765031272ea61d58c08576a9cb8503215daa632d40c8576a98cb503125f1aa616cc085c5ba219387467166ca28dd181c98ba572146372dda6168c085a8cb745693125a1eb2e540c85587cba92640362972c9e4118d97ba64c583217165ee88da101c95ba738412666dd93168e085 (by decide +kernel)
def part11_18 : List Key := [(0, 1, 1, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_18_ok : ∀ x ∈ part11_18, solved 11 x := by
  intro x hx; rw [part11_18,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x1e172ea518c09,by decide +kernel⟩
  · exact ⟨0,0x161f2ea518c09,by decide +kernel⟩
  · exact ⟨1,0x5a8726dcb4305661c9b72d0c1a978cb456321400c800caa758a2bc07396d5628b2c1ce5b5cb78a9456321400c800cb2f5892bc073a6d5624b2c1ce9b5cb78a9456321400c800cb2fa978cb4563214030000caa701dc000040d6b0a101cedb55ab284073c6d72de2a5158c8500320032cbd670a101cedb559b284073c6d72de2a5158c8500320032cbea5e32d158c8500c00032a9c077000021300008000147000080000c700008000087,by decide +kernel⟩
  · exact ⟨0,0x22b2de5950c85,by decide +kernel⟩
def part11_19 : List Key := [(0, 1, 1, 1, 2), (0, 1, 1, 1, 3), (0, 1, 1, 1, 4), (0, 1, 1, 1, 5), (0, 1, 1, 2, 1), (0, 1, 1, 2, 2), (0, 1, 1, 2, 3), (0, 1, 1, 2, 4), (0, 1, 1, 3, 1), (0, 1, 1, 3, 2), (0, 1, 1, 3, 3), (0, 1, 1, 4, 1), (0, 1, 1, 4, 2), (0, 1, 1, 5, 1), (0, 1, 2, 2, 1), (0, 1, 2, 2, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_19_ok : ∀ x ∈ part11_19, solved 11 x := by
  exact batch_ok _ _ 0x9bca74583216715e52ce28981c769358b124a5e6e9320d8855a9cb8357461259d672e9204c16a9cb78403156b260d5ec5189c7ba985640125ee96631900497ba98c46502171eea6194104987acb490561261e9726d9004987a9cb46502161f2d29a41449c6b4a259831771e9662d90049c7a98b4650216f1ea619410499875c16ba420661f1449ae9019cb6281504a75a72d229c0855bc62519a48377166ca1298dc1c9862b4a137565ae93209cc556acb94582317661d72e990049987cba4650216b260d5ec51898651c27ba40972e9625d8804dc87ba962031561b2ea5c80c556bca94582713716e0a8dd9241cba51824369761ae93249cc556acb9458271361f29a5016c498a9cb764021561aa532c9cc55c9ba64857231715a2ea51c8c1c87ba945631261b2ea509cc55cba97865032172e9a5e140c85cb7a9863021572ea61d58c085c573b162a49872e9a5e140c85cb7a9863021559ee9324e08557acb94583612661dab2d40c85987cba63021559ea532ce0855c9ba84657321715e6e98a0d01c76ba493821572e611d68d885 (by decide +kernel)
def part11_20 : List Key := [(0, 1, 2, 2, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_20_ok : ∀ x ∈ part11_20, solved 11 x := by
  intro x hx; rw [part11_20,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x1f260ec284995,by decide +kernel⟩
  · exact ⟨800,0x80000c31c25b2e2b4c550000800024f0000800020f000080001cb0000800018b00e2000021c0438000083,by decide +kernel⟩
  · exact ⟨0,0x19d726d02860d,by decide +kernel⟩
  · exact ⟨0,0x1b1ee91424c61,by decide +kernel⟩
def part11_21 : List Key := [(0, 1, 2, 3, 1), (0, 1, 2, 3, 2), (0, 1, 2, 4, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_21_ok : ∀ x ∈ part11_21, solved 11 x := by
  exact batch_ok _ _ 0xc8ba9765402162e9725d900498c7ba96402155f22ea59008556c7ba450931859eb1652c0e05976c48ba02155e72d21a808557cb45a9621387169d2c9a4e01ca9b478603156add8b2504e15 (by decide +kernel)
def part11_22 : List Key := [(0, 1, 3, 3, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_22_ok : ∀ x ∈ part11_22, solved 11 x := by
  intro x hx; rw [part11_22,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨800,0x80000c32e61d86817531b09876a4cd51400c80003130000800024f0000800020b000080001cb0000800018b013e000021c05a8000083,by decide +kernel⟩
  · exact ⟨0,0x1aeb1225c0c55,by decide +kernel⟩
  · exact ⟨0,0x1a2d1eb164c05,by decide +kernel⟩
  · exact ⟨0,0x1a311c2d6a4c5,by decide +kernel⟩
def part11_23 : List Key := [(0, 2, 0, 0, 1), (0, 2, 0, 0, 2), (0, 2, 0, 0, 3), (0, 2, 0, 0, 4), (0, 2, 0, 0, 5), (0, 2, 0, 0, 6), (0, 2, 0, 1, 1), (0, 2, 0, 1, 2), (0, 2, 0, 1, 3), (0, 2, 0, 1, 4), (0, 2, 0, 1, 5), (0, 2, 0, 2, 1), (0, 2, 0, 2, 2), (0, 2, 0, 2, 3), (0, 2, 0, 2, 4), (0, 2, 0, 3, 1), (0, 2, 0, 3, 2), (0, 2, 0, 3, 3), (0, 2, 0, 4, 1), (0, 2, 0, 4, 2), (0, 2, 0, 5, 1), (0, 2, 1, 1, 1), (0, 2, 1, 1, 2), (0, 2, 1, 1, 3), (0, 2, 1, 1, 4), (0, 2, 1, 2, 1), (0, 2, 1, 2, 2), (0, 2, 1, 2, 3), (0, 2, 1, 3, 1), (0, 2, 1, 3, 2), (0, 2, 1, 4, 1), (0, 2, 2, 2, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_23_ok : ∀ x ∈ part11_23, solved 11 x := by
  exact batch_ok _ _ 0xcab493685712716a1a6d1cc81ca9b4683127572ea4da1055c9cb6a9358470262e9f259500858b7a94c6021562eb125d81449c67251ab4938596b0a52dce01987c4ab6021569f2d1a484e157cb4a6592318715a92dca60c1ca9b4685137269f2d1a484e15c672519b4a3859724ace1d2818cb7261504a965f2d1a884e157bca94682315716e5a9ca10c1c65b47a921385b2e91d6484e17acb94682315595e72e9208c16a9cb58473025e9b2d652080d7c6ba459280372e9e61940c85cb6a985731205b2ea615cc4818bca94673512715ac9e0ea501cba836941572632e91a544dc98acb946735125962b2dca4d016a9cb57284035b2a5216cc49dc9ba846753127161aea51cc81c96ba85431275a72ea150c49d7bc4a09685215eea7219500857ba984c605125eea6131814496c5ba4298307596b0a52e0dc187ac49b6051261eb126d81449c6b451a2983771698a6d20dc1ca9b4685137271ea612d814496c5ba42983075970a6e1e900d9cb876a514025a61f2d690481b9c8736a4512716da6a1c900dc65b49a831275b2e92560c49da9cb83674512594a6932e00dd698cb572a304669b2d611cc096857c32ba40959720acde9241cb6a985731205b2ea615cc4818bca946735127161adea48c11cba836741592632e91a544dc98acb94673512596a0a72dd0c16a9cb58473025b2a5216cc49dc9ba8467531271661ae89d0c1c65ba94821375a72ea150c49dcba98657201372e9e619408c5cb6a985721305b2ea615c84c17bca94683512716d8a9ce5201cba7369415825b2ea615c84c17acb94683512594a9cf2e41216a9cb582740369db2d64e1009c9ba84675213715e5ae8a0d01c65ba94821375ae61316884dd8acb697541325962b2e49d0c1658cba9274036b1945cace611cba98657301272ea61d940c85cb6a985731205b2ea615cc481cba98657301272ea61d940c85cb6a985731205b2ea615cc48165cb2a938047596b0a6ce11c16a9cb58274035b21ea56cc481c9ba846753127158aea60dc11c65ba93841276716e9a09d00d65cba9827340596a32c8de501658cba9274035a972e0a51cc1c9ba68745132715a6ea09cd01c56ba982730466d9470e8a1d1 (by decide +kernel)
def part11_24 : List Key := [(0, 2, 2, 2, 2), (0, 2, 2, 3, 1), (0, 3, 0, 0, 1), (0, 3, 0, 0, 2), (0, 3, 0, 0, 3), (0, 3, 0, 0, 4), (0, 3, 0, 0, 5), (0, 3, 0, 1, 1), (0, 3, 0, 1, 2), (0, 3, 0, 1, 3), (0, 3, 0, 1, 4), (0, 3, 0, 2, 1), (0, 3, 0, 2, 2), (0, 3, 0, 2, 3), (0, 3, 0, 3, 1), (0, 3, 0, 3, 2), (0, 3, 0, 4, 1), (0, 3, 1, 1, 1), (0, 3, 1, 1, 2), (0, 3, 1, 1, 3), (0, 3, 1, 2, 1), (0, 3, 1, 2, 2), (0, 3, 1, 3, 1), (0, 3, 2, 2, 1), (0, 4, 0, 0, 1), (0, 4, 0, 0, 2), (0, 4, 0, 0, 3), (0, 4, 0, 0, 4), (0, 4, 0, 1, 1), (0, 4, 0, 1, 2), (0, 4, 0, 1, 3), (0, 4, 0, 2, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_24_ok : ∀ x ∈ part11_24, solved 11 x := by
  exact batch_ok _ _ 0xc765b8a2943071da96e0a50c1c7a65892b30471d962ca924c187659cb2a34061d9726e88c118cb765a294037261d96ce9009c7658ba2934071dad660a8d01c7b658a2940371d9624ace901876cab52943061db16aca50c1876cb5a2940361db2d4a924c187652cb3a04961d8b16e8e4118cb765a2940361d972ca924c1c7658ba2934071d96e2a48c11c7b658a294036f1d9628a500d8765cba2934061da972ca4d01876cb5a2940361db2d4a8e501c765ba82934071d962e8a4d01c7658ba2930472dd960a8e5019bc4a3782615596e5eb120c816bac4593028771ae8d65c12098bc4a3792615595ed320aa4c16bac459703826e1b116880e5dc78261a54b3959729ee0a50c16cb825a4039761b2d169c0a4d8cb4a7692315715e9a2d248c1c76b485a2139715dae128a4c1658270c3ba49595f0a24ee9016cb825a70493725a096cc129d9bca74863125715eda60a8d01cba576829403715da60ace9019acb748631255965f2e920c8165acb7948302595f2e924e08165c470b2a938596dcab124e016bac4597038262ea5db145009c6572a9b40385971eae60900d6a9c45b7038269b2d165c0e09cab493786512715daae60900dc76b4a5931286af15da520c0996572cb8304a5965f22e88c116cb9358704a271a60d6dc1289b7c651924a38716e5e98a10c1cba576948302715dae8a520c1657cab928430596a5f2ca10c1659cb782a304595f2e8a520c1658370c2ba495971cae0e92416cb835a7049272ea5da14480dc5768ba29340715dae2a48c11cba5769284036e315da8e500965cb7a92834059629f2ca4d0165acb7928403595f2e0a8e501c9ba74865132715eda68a10c1c57ba6928403715ee98a520c1cba98760531272ea5e1940c85c76ba958312072ea5da144c09c5762ba39048715cadaa4e011cba576928403715dae8a520c165cb7a928340595cb2ea4e01165acb792840369972de4a100dc576ba928340715e5ae8a0d01c57ba6928403715ee98a4e10165cba9728340595eb2e4a0d01657cba9283045a972dca4e101b8c4726a3915596e1309e8e418bac479603156f21c9a904e55ac6b845932075962930e6c9c18a9c47b6031562b2d1a4c49d5 (by decide +kernel)
def part11_25 : List Key := [(0, 4, 0, 2, 2), (0, 4, 0, 3, 1), (0, 4, 1, 1, 1), (0, 4, 1, 1, 2), (0, 4, 1, 2, 1), (0, 5, 0, 0, 1), (0, 5, 0, 0, 2), (0, 5, 0, 0, 3), (0, 5, 0, 1, 1), (0, 5, 0, 1, 2), (0, 5, 0, 2, 1), (0, 5, 1, 1, 1), (0, 6, 0, 0, 1), (0, 6, 0, 0, 2), (0, 6, 0, 1, 1), (0, 7, 0, 0, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_25_ok : ∀ x ∈ part11_25, solved 11 x := by
  exact batch_ok _ _ 0x5ba98762c34056ea61d8b0d015ba98762c30456ea61c98f10165a9c872b430596a631cad0c165a987c2b403596a61cb12cc165a987c2b340596b261cacd0165a987c2b403596a61cb0ed01c5a98762b340716a61d8acd01c5a98762b304716a61c98ed017659b8c4a3205d9662f128c8176c598b4a3025d966312ce8817659c8b2a4305d96e720a90c176b598a2c3045d96630ad28c176598cb2a3405d9726a0acd0176c598b2a4035d96628b0ed01c659b872a430719662dca90c1c65987b2a403719661cad28c176598cb2a3405d96722e88c1176c598b2a40371d9662ca900dc65987b2a3407196e61ca8d01c65987b2a403719661cace9017659cb82a3405d96632ca8d0176598cb2a3045f19660ace90187659cb4a23061dad671288c18cb765a4930261d97252ca8c18765acb2934061db16a4acd018cb76592a40361d96a4b0ed01c765a8b4932071d962ad24c81c7b658a4930271d962d28e4818765cba2943061d96f2a4900d8ba76592c3046f21d96924c098765ca92b43061f29ad4a50c18cb765a4930261d972ca924c1 (by decide +kernel)
def part11_26 : List Key := [(1, 0, 0, 0, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_26_ok : ∀ x ∈ part11_26, solved 11 x := by
  intro x hx; rw [part11_26,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x1a172ea5cd085,by decide +kernel⟩
  · exact ⟨0,0x161b2ea5cd085,by decide +kernel⟩
  · exact ⟨0,0x25349acb876d494d2a72e1db595a8cb764321400c800caa725739acb486d495cea72d21b595a8cb764321400c800caa7587acb9643214030000ca1f0000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x1972ea61d0c85,by decide +kernel⟩
def part11_27 : List Key := [(1, 0, 0, 0, 2), (1, 0, 0, 0, 3), (1, 0, 0, 0, 4), (1, 0, 0, 0, 5), (1, 0, 0, 0, 6), (1, 0, 0, 0, 7), (1, 0, 0, 1, 1), (1, 0, 0, 1, 2), (1, 0, 0, 1, 3), (1, 0, 0, 1, 4), (1, 0, 0, 1, 5), (1, 0, 0, 1, 6), (1, 0, 0, 2, 1), (1, 0, 0, 2, 2), (1, 0, 0, 2, 3), (1, 0, 0, 2, 4), (1, 0, 0, 2, 5), (1, 0, 0, 3, 1), (1, 0, 0, 3, 2), (1, 0, 0, 3, 3), (1, 0, 0, 3, 4), (1, 0, 0, 4, 1), (1, 0, 0, 4, 2), (1, 0, 0, 4, 3), (1, 0, 0, 5, 1), (1, 0, 0, 5, 2), (1, 0, 0, 6, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_27_ok : ∀ x ∈ part11_27, solved 11 x := by
  exact batch_ok _ _ 0x6ba9c87514205aea631d450816ba987c514025aea61d71048176a98cb512405dab24616c90176ca98b514025daa60570ad01c6a9b875142071aa62dd45081c6a987b5140271aa61d6d048187691cb5a24061d9726e848118cb769a514027061da6ca9015cb5a942873167166ca129cd85c7b698a5140271da6056ca9015acb9428731661db26ad45081876cb9a5140261db2e56904812c5ba48917365a31d6c4a92415cb218a4379672ea61d58c481cb5a94827631716ca29da504dc875ba496312716e9225cd8855acb948276315a1e9472e4901587cba496312632a515ed8c49c5ba94827631714a2ea51c4d9c98ba57463126272e95d18c49cba98765123072e9661d8840dcb7a986513025f2ea61944c09c52173b6a948716dc84da9261cba2173694854b2e9165e04d9ca598427b61359d684b2e41215a9cb7843621496a532de04d9c9ba845726137166de298904dc52ba497813672e6115e9884d85cba927461359e2b2e545081587cba94631262972c9e4518dcba98765123072e9a61d448c1cba98765130272ea61d5884c1c621b35a948772e9a61d448c1cba98765130272ea61d5884c152cba163948761e9a72d448c187acb96513024b2a5162dc4d9bc216359a874715a486ea0d1dc69ba213847565b2e944e11c958cb74a9623161e9b2d4864c1587cba94263156a1d32e498c5c5ba98746231715e6ea0990c5c57ba984263171d6ea61098c5cba98765132072ea61d944c81cba98765130272ea61d58c481cba98765132072ea61d944c81cba98765130272ea61d58c48176a9cb8513205daa632d44c8176a98cb513025f1aa616cc481c5ba219387467164ae84e11d9c98ba213746566c8c7229d195a3cb215897645a1eb2e544c815a8cb37914626b0c8562de5917cba98564321715e6ea0d9085c97ba56834215e72e95a0d085 (by decide +kernel)
def part11_28 : List Key := [(1, 0, 1, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_28_ok : ∀ x ∈ part11_28, solved 11 x := by
  intro x hx; rw [part11_28,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x1e172ea518c49,by decide +kernel⟩
  · exact ⟨0,0x161f2ea518c49,by decide +kernel⟩
  · exact ⟨0,0x54a2bc67391d5528b2d9ce475cb75a9846321400c800cb2f5492bc673a1d5524b2d9ce875cb75a9846321400c800cb2f957acb8463214030000caa70000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x16b2de6118c85,by decide +kernel⟩
def part11_29 : List Key := [(1, 0, 1, 1, 2), (1, 0, 1, 1, 3), (1, 0, 1, 1, 4), (1, 0, 1, 1, 5), (1, 0, 1, 2, 1), (1, 0, 1, 2, 2), (1, 0, 1, 2, 3), (1, 0, 1, 2, 4), (1, 0, 1, 3, 1), (1, 0, 1, 3, 2), (1, 0, 1, 3, 3), (1, 0, 1, 4, 1), (1, 0, 1, 4, 2), (1, 0, 1, 5, 1), (1, 0, 2, 2, 1), (1, 0, 2, 2, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_29_ok : ∀ x ∈ part11_29, solved 11 x := by
  exact batch_ok _ _ 0xcb5a947863217166de91a0c49c769358b124a5e6e9320d8855a9cb8357461259d66932e00c5698cb715a3046b260d5ec51897ba9c86514205ee9a721450817b6a9815c2045eea63159048187a9c615b42061f1aae5450818cb7a964120561ea72d590481c6b4a259831771e9a6e145081c76a9815b20471ea62d590481695873c42b1a661d71ae8481159862c1b437a72584a2dc1295bc62519a48377165ae0a90dc5c9862b4a137565ae93209cc555acb9468732166299f2d45081986cb715a2046b260d5ec51896c5ba473219861f196c869241c87ba962130561b2ea5c84c156bca94582713715ae291e484dc875ba496312716e91a609cc56acb9458271361e99672c5081587cba4963125b2a5162dc84d6cba94582713715a2ea51c8c5c98ba57463125a72e9611c84dcba97865132072e9a5e144c81cb7a9863120572ea61d58c481c573b162a498716dda8c49261cb7a9863120559ee9324e085565cb73a12948661dab2d44c815a9cb73124865f2a515ae0c49c9ba84576321715e6e9218c85c59ba7843621716612e9cd885 (by decide +kernel)
def part11_30 : List Key := [(1, 0, 2, 2, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_30_ok : ∀ x ∈ part11_30, solved 11 x := by
  intro x hx; rw [part11_30,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x1d660f12c49a9,by decide +kernel⟩
  · exact ⟨800,0x80000c31c65b2e2b4c150000800024f0000800020f000080001cb0000800018b00e2000021c0438000083,by decide +kernel⟩
  · exact ⟨0,0x19f166e06900d,by decide +kernel⟩
  · exact ⟨0,0x2716e91e0c499,by decide +kernel⟩
def part11_31 : List Key := [(1, 0, 2, 3, 1), (1, 0, 2, 3, 2), (1, 0, 2, 4, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_31_ok : ∀ x ∈ part11_31, solved 11 x := by
  exact batch_ok _ _ 0x8ba9c765142062ea5f1855009876ba915c2045f22ea59048157a5983c4261b59eb1652e0c41976c48ba02155e72d21a80855c5b47a9682317169ed09a4e05ca9b478603156add8b2504e15 (by decide +kernel)
def part11_32 : List Key := [(1, 0, 3, 3, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_32_ok : ∀ x ∈ part11_32, solved 11 x := by
  intro x hx; rw [part11_32,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨1056,0x800010305a1eeb275411000080003130000800020b000080001cb0000800018b00e2000021c0438000083,by decide +kernel⟩
  · exact ⟨0,0x1aeb1225c0c55,by decide +kernel⟩
  · exact ⟨0,0x1a2dd6b124c41,by decide +kernel⟩
  · exact ⟨0,0x1a311c2d6a4c5,by decide +kernel⟩
def part11_33 : List Key := [(1, 1, 0, 0, 1), (1, 1, 0, 0, 2), (1, 1, 0, 0, 3), (1, 1, 0, 0, 4), (1, 1, 0, 0, 5), (1, 1, 0, 0, 6)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_33_ok : ∀ x ∈ part11_33, solved 11 x := by
  exact batch_ok _ _ 0x6cba9875132072ea61d944c81cba9867513025b2ea615cc4816cba9875132072ea61d944c81cba9867513025b2ea615cc48156cb31a2984761ea72d944c815a9cb68314725b21ea56cc481b9c87456a3217166da28dd085c56ba9384127716612e99cc49a8cb7456932161d972ea4c4095a6cb83941276b21d15ace4857cba98564321715daea60d049c76ba98431255e72e95a0d085 (by decide +kernel)
def part11_34 : List Key := [(1, 1, 0, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_34_ok : ∀ x ∈ part11_34, solved 11 x := by
  intro x hx; rw [part11_34,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x22972dda4d085,by decide +kernel⟩
  · exact ⟨0,0x161b2ea5084dd,by decide +kernel⟩
  · exact ⟨0,0x958e6b2d21f52563a9cb487d656a32d19c8c500320032a9d509ea772c4d954279adcb136656a32d19c8c500320032a9c03000001870000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x2172ea5d908c5,by decide +kernel⟩
def part11_35 : List Key := [(1, 1, 0, 1, 2), (1, 1, 0, 1, 3), (1, 1, 0, 1, 4), (1, 1, 0, 1, 5), (1, 1, 0, 2, 1), (1, 1, 0, 2, 2), (1, 1, 0, 2, 3), (1, 1, 0, 2, 4), (1, 1, 0, 3, 1), (1, 1, 0, 3, 2), (1, 1, 0, 3, 3), (1, 1, 0, 4, 1), (1, 1, 0, 4, 2), (1, 1, 0, 5, 1), (1, 1, 1, 1, 1), (1, 1, 1, 1, 2), (1, 1, 1, 1, 3), (1, 1, 1, 1, 4), (1, 1, 1, 2, 1), (1, 1, 1, 2, 2), (1, 1, 1, 2, 3), (1, 1, 1, 3, 1), (1, 1, 1, 3, 2), (1, 1, 1, 4, 1), (1, 1, 2, 2, 1), (1, 1, 2, 2, 2), (1, 1, 2, 3, 1), (1, 2, 0, 0, 1), (1, 2, 0, 0, 2), (1, 2, 0, 0, 3), (1, 2, 0, 0, 4), (1, 2, 0, 0, 5)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_35_ok : ∀ x ∈ part11_35, solved 11 x := by
  exact batch_ok _ _ 0xcba98765301272ea5e1940c85c76ba95031285d72ea580c4a1cb5a9478631271d5acaa4c211c765ba394128571dae8a500e15acb9478631259eb166ca10c1576cba394128559f2e8a500e1c5ba94786312715e6e92184c9c76ba94831255ee6131a8c4955acb7984613259e172ea4900d6a5cb72930486b1d854eca61185c46ba7213961ed96b124c418bac479603156f21c96904e59ac5b8469321761f16ae45900d587a369c124b62b2d164dc859c5b4a8769321716a1a6d1cc85ca9b4583721662b2d164dc85957c4b26a931862e9e595304818bca967412055a2ea715d0481c57261ab49386631ead9450815a972c4b138669f2d164a0c59c5b47a968231715a9cad244e1ca9b4586731269f2d164a0c597c5ba469281362571c85ac1295cb6192437a865f2d168a0c59cb5a74968231715e6d29a08c5c985ba467312716e91da4a0c55acb749682316259f2d528481598cba46731265d72e90a0c595683c172b4a972e9e61944c81cb8a967312055e32d168e4859cb5a947683217162da925cc85c87b45a39216632e91659cc495acb947683216a61f2d944c81587cb4a39216572a521acdc85c9ba8456732171626e919cc85c58ba94673127256ea190dc8567bac98514205eea6195304817ba986c5140259eea61710481ca5983674b1261eb24596c90187ca96b5140261e986570ad01c5b46a928137716ada50a0dc5ca9b458673125b1ea616d04816c5ba4921837661d71ae884115cb6192438a75972d26a0c49dcb5a64928137716da6a1c904dc985ba467312672e91619cc495acb649281376619f2d528481598cba46731266972da104dc97c5ba461389261f196c4a9241cb8a95760312632ea55d80c49cb5a948672317162da925cc85c87b45a69312632e91659cc495acb9486723161f29584a6d01587cb4a69312572a521acdc85c5ba9486723171662e989d0c5c58ba94673127256ea190dc856cba9875123072e9e619448c1cba9867513025b2ea615c84c1c57361b2a948716d9cc4a9261cba7361294855f2e9165a0c49ca598476b2316629f2d9448c15a9cb68412735d6a532da0c49c9ba845672317165ee98a10c5c57ba496831272e6115a89cc5 (by decide +kernel)
def part11_36 : List Key := [(1, 2, 0, 1, 1), (1, 2, 0, 1, 2), (1, 2, 0, 1, 3), (1, 2, 0, 1, 4), (1, 2, 0, 2, 1), (1, 2, 0, 2, 2), (1, 2, 0, 2, 3), (1, 2, 0, 3, 1), (1, 2, 0, 3, 2), (1, 2, 0, 4, 1), (1, 2, 1, 1, 1), (1, 2, 1, 1, 2), (1, 2, 1, 1, 3), (1, 2, 1, 2, 1), (1, 2, 1, 2, 2), (1, 2, 1, 3, 1), (1, 2, 2, 2, 1), (1, 3, 0, 0, 1), (1, 3, 0, 0, 2), (1, 3, 0, 0, 3), (1, 3, 0, 0, 4), (1, 3, 0, 1, 1), (1, 3, 0, 1, 2), (1, 3, 0, 1, 3), (1, 3, 0, 2, 1), (1, 3, 0, 2, 2), (1, 3, 0, 3, 1), (1, 3, 1, 1, 1), (1, 3, 1, 1, 2), (1, 3, 1, 2, 1), (1, 4, 0, 0, 1), (1, 4, 0, 0, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_36_ok : ∀ x ∈ part11_36, solved 11 x := by
  exact batch_ok _ _ 0xc769852b3a0471dae614a8d01c756982b304a571da60acc1298769cb5a230461da72d4a8d018c57692b304a5721da4acc12995c4b87a23165a1ed671288c1587c496b213a55a1f252c80e9ac5b849731265a1f16a4acd016857a92c304b55a1ea4b0c12dc5b4a87963127162a5ed184c9c87b456a31295721dad28c0a55bc4a38976125a1ed710aa4c1587c4b6a312955a1ee8b0c125c85761a24b395a329ed4a50c16857cb2a403955a1f2ca900e5c5b4a87963127162e9d25848dc87b456a21395721daca900e59687c52b340a5a1f164cae9016857cb2a403955a1f2ca900e5cb5a849761327162e5d29848dc857692b304a5721da4acc1295acb849761325a29f2d4a50c1685cb72a403955a32dca900e5687520c3ba495a15f0ae8c2516cb875a2049355a1f2ca900e5c876b52a9403721ed588ea501c8576b2a40395721daca900e568cb752a39045a1eb2d4a4d01685cb72a304955a32dca8c125c9ba84576132721dae94a4d01cb58762a304956f21d8a8c1255bc4a379681259ee56b120c815bac47931286572e8de505a0985c4b76a231959ee16b124c815bac479613826e1711e884e598c5ba479231659f296e0a50c1576c48ba21395d72d21a884e58cb4576a29137162ad1da48c5c57b486a21395f16d21a884e59c5ba478361259f256e0a90c15cb937a416826572d1e984e09cb5a94786312716612dda8c85c765ba4931285f2e915a4c4a15acb9478631259e632d528c815a7cb96431285e972e590c4a157c461b2a93859ef1690a4e015bac4796138262dd86964b101ca59837b461259eb1652e0c81576c4ab931285d72d29a4c4a1c5b4a7698312716ade51a0c85c57b4a6931285f16d29a4c4a19c5ba478361259f256ce290815cb9378416a26572d1e984e09cb5a94786312716e5e98a10c5c765ba4921385f2e915a484e15acb9478631259ea72d4a10c1576cba4921385e972e590c4a18c5ba479361259f216cca92415cb837a416925d72ea58084e1cb5a94786213716e1e98a50c5c765ba492138716e91e584a0d5acb9478621359e2b2d4a4d01576cba4921385f2a515ac84e1c5ba947862137161eea518c49c97ba56421385e72e959084e1 (by decide +kernel)
def part11_37 : List Key := [(1, 4, 0, 0, 3), (1, 4, 0, 1, 1), (1, 4, 0, 1, 2), (1, 4, 0, 2, 1), (1, 4, 1, 1, 1), (1, 5, 0, 0, 1), (1, 5, 0, 0, 2), (1, 5, 0, 1, 1), (1, 6, 0, 0, 1), (2, 0, 0, 0, 1), (2, 0, 0, 0, 2), (2, 0, 0, 0, 3), (2, 0, 0, 0, 4), (2, 0, 0, 0, 5), (2, 0, 0, 0, 6), (2, 0, 0, 1, 1), (2, 0, 0, 1, 2), (2, 0, 0, 1, 3), (2, 0, 0, 1, 4), (2, 0, 0, 1, 5), (2, 0, 0, 2, 1), (2, 0, 0, 2, 2), (2, 0, 0, 2, 3), (2, 0, 0, 2, 4), (2, 0, 0, 3, 1), (2, 0, 0, 3, 2), (2, 0, 0, 3, 3), (2, 0, 0, 4, 1), (2, 0, 0, 4, 2), (2, 0, 0, 5, 1), (2, 0, 1, 1, 1), (2, 0, 1, 1, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_37_ok : ∀ x ∈ part11_37, solved 11 x := by
  exact batch_ok _ _ 0x5acb9468732155a2b2d25cc8556acb894372155aa532e0dc85c6ba9458732171a16ea51cc85c65ba94837217196ea520dc857ba9c86154025eea6319450817b6a985c402159eea617100855c6ba429831755ab0a52e0dc5876a915c204b5a1ea4570812dc6b45a92873171aad650a0dc5ca9b468573125b1ea616d00855c6ba492873155b0a6e1e904d5986cb4a731255b2d26a0dc85c65ba49287317196e69209c4dc9865b4a7312672e91a15cc4956cba4928731558a72e9204dd5a9cb684731266972da11cc49562173c8ba4955b1c84e2d2a55cb21738a4964972d1a9e44e1cb6a945827137196e291e484dc62b45a8913771ae916609cc55acb9468271355ab226dc904d562cb4a89137572a51a2dc84dc6ba9458271371966e9209c4dc65ba9482731725ae9611c84d6721c35ba49872e9e619448c1cb6a985720315b2ea615c80c5c52163b7a948715ac84dea521cba2153794864b2e9165a04ddc621735ab984595e8872e4d2167acb213948569db2d44e5209c5ba69847231715a6e921c8c5c59ba68427317256e9a109cc565cba98472315962b2e49d0c5658cba9427315a172ea509cc5cba98657310272ea61d944c81cb6a985730215b2ea615cc085c263b15a948771ac9684e521dcb6a985730215b2ea615cc08556cb31a2984755a8f2c4a521d5a9cb31284766b0c8566e11d9bc532169a8747158ee864a1d1c56ba13928476f0c8565a29d186cba95743215962b2e4dd0856a8cb5793421629b2d5e4d085c5ba98674321715a6ea1d0c85c59ba67834217256e99e0d0856ba9875c23045aea61d4b0d016b5a9827304c55aea609cc13176a9c85b24035daa6314ad0c1765a982c403b55daa60b100ed76a9852c3b045dab2614acd01765a982c304b55daa60b0c12dc6a9875b230471aa61d4acd01c65a9827304b571aa609cc12dc876b95a430261daa6d530c8187569c4b302a561da712cc0a9c876952b4a0361dae714a90c187569c2b403a561da70ad00e9a876952c3b0461db2694acd0187569a2c304b561da68b0c12dc769b85a240371da62d4a90c1c756982b403a571da60ad00e98769c52ba40361db1648ee90187569c2b403a561da70ad00e9 (by decide +kernel)
def part11_38 : List Key := [(2, 0, 1, 1, 3), (2, 0, 1, 1, 4), (2, 0, 1, 2, 1), (2, 0, 1, 2, 2), (2, 0, 1, 2, 3), (2, 0, 1, 3, 1), (2, 0, 1, 3, 2), (2, 0, 1, 4, 1), (2, 0, 2, 2, 1), (2, 0, 2, 2, 2), (2, 0, 2, 3, 1), (2, 1, 0, 0, 1), (2, 1, 0, 0, 2), (2, 1, 0, 0, 3), (2, 1, 0, 0, 4), (2, 1, 0, 0, 5), (2, 1, 0, 1, 1), (2, 1, 0, 1, 2), (2, 1, 0, 1, 3), (2, 1, 0, 1, 4), (2, 1, 0, 2, 1), (2, 1, 0, 2, 2), (2, 1, 0, 2, 3), (2, 1, 0, 3, 1), (2, 1, 0, 3, 2), (2, 1, 0, 4, 1), (2, 1, 1, 1, 1), (2, 1, 1, 1, 2), (2, 1, 1, 1, 3), (2, 1, 1, 2, 1), (2, 1, 1, 2, 2), (2, 1, 1, 3, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_38_ok : ∀ x ∈ part11_38, solved 11 x := by
  exact batch_ok _ _ 0x65c48ba79231595ee0b1284e56bac459783126e1b1168a4c5d5c6b84a7923155a2b12de48c55a96cb47831255b2d21e8a4c5c6b45a97823171a296d1e48c5c6ab459783127196d21e8a4c55c6ba487932155a71ed2a0c85598c46b3a2176572d1a9e0c49cb6a9457832171a6d691e0c85c695ba47831271ae915e4e0855acb9467832155a6b2d1e0c85569cba478312569b2e5d0e08565c47ba29138596f1e90a4e056bac4597831259e2ea54500b15c6b74a2913855b1eae60904d5a96cb4783126972d1a5e0c49c6b45a9782317195ed2a4a04dc6ab459783126b1ad165e0c495c6ba497823155a71ed2a0c85598c46b7a3126572d1a9e0c49c65ba497823171966d29e08c5c695ba47831271ae915e4a0c556cba497823155aa72dca10c5569cba478312569b2e5d0e085568371c2ba4955b1e0c4ad2a55cb83712a4966172d1a9e4c49cb6a945782317196de92608c5c68b45a7931271ae9165e084d5acb9467823155aa32dca50c5568cb4a79312572a519eca0c5c6ba9457823171966e91e08c5c65ba9478213725ae95d0a0c5cba98657310272ea5e1944c81c76ba951302859f2ea544c0a1c56321b7a9487158ec869e611cba532179486714c86de925a1ca698457b321596b1e6ce1085657cba394128596a532de0c49bc598467a321715a6e91e0c85c56ba49783126f26115d8e88586cba95743215961f2ea4d049687cba943125629b2d5e4d08565c48ba79231596e3109e8e458bac479603156f21c9a904e555c6ba489732155ab22d1e4c49587a369c124b62b2d164dc859bc6a9358471271a96d21e4c49ca9b468372156f2a4da1451c967c4b25a931862e9e719450818b6a9c5740215a2ea715d0085c57261ab493855a9f24ad0e055a972c4b138669f2d164a0c59c6b45a9782317196ad1ca60c5ca9b4685731269f2d1a4a0c557c5ba4692813559f26d22884d5986cb4a731255b2d1ea4a0c57c6ba45928137196e6921c84dc65b47a928315f2e91a56084d75cba4692813559e72e9208c55a9cb68473125e972da52084d5683c172b4a955b21ecc492a5cb6a985730215e32d168e4859c6835172ba497195ce0ac6a51c658327b1a4971960c9ec6925 (by decide +kernel)
def part11_39 : List Key := [(2, 1, 2, 2, 1), (2, 2, 0, 0, 1), (2, 2, 0, 0, 2), (2, 2, 0, 0, 3), (2, 2, 0, 0, 4), (2, 2, 0, 1, 1), (2, 2, 0, 1, 2), (2, 2, 0, 1, 3), (2, 2, 0, 2, 1), (2, 2, 0, 2, 2), (2, 2, 0, 3, 1), (2, 2, 1, 1, 1), (2, 2, 1, 1, 2), (2, 2, 1, 2, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_39_ok : ∀ x ∈ part11_39, solved 11 x := by
  exact batch_ok _ _ 0x96c4587b2a135966f121e88c5658c497b213a6197125ec84e95c6ba489731255aa5321ecc855876cb4a31296172d19e8c4a5c65ba489731271a96d21e4c85c68b457a3129631ad15e8c4a565c4b87a9312596f2291e4c85658c4b7a3129619712de8c4a55c6ba489731255b2a2dca50c55876cb4a21396172d19e884e5c6b4587a29137196ad21e48c5c68b457a2139631ad15e884e55c6ba489721355b262dca90c55876cb4a213955b2d229c4a4dc65ba4897213719652e1e88c5c8765b4a2139632e919d484e556cba489721355a632e91cc495a8cb674213962972d9d084e55c6ba489731272e9a605cd4095876cb3a41295b21c6ce88165c65ba48973127196e291e4c85c876ba49312571ae9225c4d4956cba489731255a2b2d25c4c9587cba493126632a515ecc499c6ba5984731271962ea51cc49c98ba67431256272e99d0c49565c4b987a321596e5eb120c856bac4593821766db1168e085d (by decide +kernel)
def part11_40 : List Key := [(2, 3, 0, 0, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_40_ok : ∀ x ∈ part11_40, solved 11 x := by
  intro x hx; rw [part11_40,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0xd94a631d2f6936529847bcda72de596080e9100320032cbc9d8d6272d2b527635894cbad72de596080e9100320032cbc03000002479257368cbda46495cda1336adcb79658203a4400c800cb2f00c0000081c958e631f6d2925639847dcba72de596080e9100320032cbc03000001c7000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x25972e09cc129,by decide +kernel⟩
  · exact ⟨0,0x261b1d6e880d1,by decide +kernel⟩
  · exact ⟨0,0x16b2e51a1c4c9,by decide +kernel⟩
def part11_41 : List Key := [(2, 3, 0, 0, 2), (2, 3, 0, 0, 3), (2, 3, 0, 1, 1), (2, 3, 0, 1, 2), (2, 3, 0, 2, 1), (2, 3, 1, 1, 1), (2, 4, 0, 0, 1), (2, 4, 0, 0, 2), (2, 4, 0, 1, 1), (2, 5, 0, 0, 1), (3, 0, 0, 0, 1), (3, 0, 0, 0, 2), (3, 0, 0, 0, 3), (3, 0, 0, 0, 4), (3, 0, 0, 0, 5), (3, 0, 0, 1, 1), (3, 0, 0, 1, 2), (3, 0, 0, 1, 3), (3, 0, 0, 1, 4), (3, 0, 0, 2, 1), (3, 0, 0, 2, 2), (3, 0, 0, 2, 3), (3, 0, 0, 3, 1), (3, 0, 0, 3, 2), (3, 0, 0, 4, 1), (3, 0, 1, 1, 1), (3, 0, 1, 1, 2), (3, 0, 1, 1, 3), (3, 0, 1, 2, 1), (3, 0, 1, 2, 2), (3, 0, 1, 3, 1), (3, 0, 2, 2, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_41_ok : ∀ x ∈ part11_41, solved 11 x := by
  exact batch_ok _ _ 0xc57ba369481255edb12628c495bac47938216716e8de58520957c46ba8923155daf120aa4c55bac479683126e1711e8a4c59857cb46a291355db2ad26084d576c48ba29316172d1e9a484d8c76b45a291371d96d2a6084dc765b84a293162f1d9692484d67935182cb4a59d60e4b06e916759328c1b4a59d64ca306d29c67ba4598321719ed652a0c85c675ba493821719d6e924e08556cba479832155a5f2e920c85567cba493821559f2e924e08557c46ba2983155ef1a90a4e055bac4796831262ea5db141049576cb4a2983155db2ad24a04d5a976c4b83126972d1e5a0c49c7b46a95823171d96d2a4a04dcba7659483126af1d96520c495c6ba4792813559f26d22884d562c47b9a13855b2d1ea4a0c5c67ba4592813719d52e62884dc675ba49283171ae91e56084d56cba4792813559eb2d24a04d567cba492831569b2de52084d572163c8ba4955db084e2e9255cb21738a4964972d1e9a44e1c621835b7a947195e086cea51c657812b3a497195e04ace92565cb7a948231595eb2d2608c565acb79428315a972de50a0c5c576ba948231715daea5208c5c57ba6942831715ee9a50a0c56352c17ba4985970dec4a9261c76ba958302172ea5da140c49c56731b2a9487159c4ee8a611cba5631294876f0c8569a521dc763215ab9845d94f2c68a611765cb13a294871cc85a966e119c57ba684321715daea610c85cb95768a342166f15da28d08565cba9784321595eb2e610c8565acb78934215a972de24d0857ba9865c23045eea5a14b0d01765ba928304c5eea596080f1187a9c65b240361ea5b14ad0c18657a92c403b61ea5970812cd87a9c65b240361eb1a54acd018657a92c304b61ea597080ed1c7a9865b230471ea5a14acd01c657a928304b71ea596080ed165c4b98a73125966ea311c4c9698c457b312a6721d96d00e8965c4b98a731259672e129c48d698c457b213a7261d96c8128d5c6b94a8713255a72a12dc48d96587a2c304b6a61d97080ed1c6b4598a721371a6d6129c48dc98b4675213a721e596c8128d987cb46a52036631dad4a90c196587c2b403a7261d96c8128dcb6a9458713271a6d6129c4c9c658792b304a721e596c80e91 (by decide +kernel)
def part11_42 : List Key := [(3, 1, 0, 0, 1), (3, 1, 0, 0, 2), (3, 1, 0, 0, 3), (3, 1, 0, 0, 4), (3, 1, 0, 1, 1), (3, 1, 0, 1, 2), (3, 1, 0, 1, 3), (3, 1, 0, 2, 1), (3, 1, 0, 2, 2), (3, 1, 0, 3, 1), (3, 1, 1, 1, 1), (3, 1, 1, 1, 2), (3, 1, 1, 2, 1), (3, 2, 0, 0, 1), (3, 2, 0, 0, 2), (3, 2, 0, 0, 3), (3, 2, 0, 1, 1), (3, 2, 0, 1, 2), (3, 2, 0, 2, 1), (3, 2, 1, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_42_ok : ∀ x ∈ part11_42, solved 11 x := by
  exact batch_ok _ _ 0x576cb49a831255edb12628c85579c468b312a655f11a2cc4a957c4698b2a1355daf126288c5579c468b213a655f11a2c84e9576cb49a821355da93262c8c559876c4b213a6572d1e1884e9c765b49a821371d96d26288c5cb976584213a66f1d961084e9567cb49a8312559f26d228c855986cb4a312755b2d26a04dc9c675b49a8312719d52e628c85c9867b4a3125672e91a1cc49556cb7a948312559e72e920c495a9cb684312766972da10c49d57c46ba8923155e6db12288c557bc46a8931255db1262ca8c55c7ba468932155eb1ad224c8557a6cb48931255f2d1a28e485c76ba458932171dad69224c85c76b45a8931271dad1628e48557c46ba8923155da312e8a44d57bc46a893126d5f11aa24c49576cb4a8923155dab12e248c557a6cb48931255f2d1a28a4c5c765b4a8923171da96d2248c5c76b45a8931271dad1628a4c55c6ba4789231559f22d2a48c5569c47b8a31255b2d1ea2484dc67ba4589231719ed692248c5c675ba48921371ae91e14a4c556cba4789231559eb2d2248c5567cba489213569b2de10a4c5567321c8ba49559cf086e2a515cb63218a497558c8722d29e5cb5a94786321715eda9224c85c57b46a89312715ed1aa24c49c65a9478b321595eb2d224c85657cb4a8931271aa5161cec859c57ba684321715daea610c85c576b9a8431266f15da28d085 (by decide +kernel)
def part11_43 : List Key := [(3, 3, 0, 0, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_43_ok : ∀ x ∈ part11_43, solved 11 x := by
  intro x hx; rw [part11_43,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x94df29a7612d000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x32a6d1e18c495,by decide +kernel⟩
  · exact ⟨0,0x31e9966d204c9,by decide +kernel⟩
  · exact ⟨0,0x31ed1aa560c49,by decide +kernel⟩
def part11_44 : List Key := [(3, 3, 0, 0, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_44_ok : ∀ x ∈ part11_44, solved 11 x := by
  intro x hx; rw [part11_44,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x94daa5e3712d000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0xaa54da1f36d1000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x15eb1a52e04c9,by decide +kernel⟩
  · exact ⟨0,0x171ee91a604c9,by decide +kernel⟩
def part11_45 : List Key := [(3, 3, 0, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_45_ok : ∀ x ∈ part11_45, solved 11 x := by
  intro x hx; rw [part11_45,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x995ea52370ed000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x16a711e1884ed,by decide +kernel⟩
  · exact ⟨0,0x15eb1a52e048d,by decide +kernel⟩
  · exact ⟨0,0x15f11aa6e084d,by decide +kernel⟩
def part11_46 : List Key := [(3, 4, 0, 0, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_46_ok : ∀ x ∈ part11_46, solved 11 x := by
  intro x hx; rw [part11_46,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x8d5ee9a76131000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0xae8d5e5a3711000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x8d5edaa52335000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x8d5dae926371000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
def part11_47 : List Key := [(4, 0, 0, 0, 1), (4, 0, 0, 0, 2), (4, 0, 0, 0, 3), (4, 0, 0, 0, 4), (4, 0, 0, 1, 1), (4, 0, 0, 1, 2), (4, 0, 0, 1, 3), (4, 0, 0, 2, 1), (4, 0, 0, 2, 2), (4, 0, 0, 3, 1), (4, 0, 1, 1, 1), (4, 0, 1, 1, 2), (4, 0, 1, 2, 1), (4, 1, 0, 0, 1), (4, 1, 0, 0, 2), (4, 1, 0, 0, 3), (4, 1, 0, 1, 1), (4, 1, 0, 1, 2), (4, 1, 0, 2, 1), (4, 1, 1, 1, 1), (4, 2, 0, 0, 1), (4, 2, 0, 0, 2), (4, 2, 0, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_47_ok : ∀ x ∈ part11_47, solved 11 x := by
  exact batch_ok _ _ 0x8657c4ab92136195f12a6c8c58ca65794213b6b2195e5084ed8756c4ab931261d5932a6cc858a975c4b31266a32d1e54c499c7568ba4931271d5ae2a50c85cba7569431286af1d5a50c4a1865cb479a32161971ed268c85865c47b9a312619711e6ce8858657c4b9a2316196df12688c5865c47b9a312619711e6ca8c5875cb469a23161d71ad2688c58756cb49a21361f2d1658a8c5c756b489a23171d5a2d2688c5c7568b49a21372dd5a250a8c58c7ba469532161db16d268c85876c45b9a31261db116e68c49c76ba459832171d96e2a50c85c765ba89431271ee91a54e085a876cb59432161d972ea50c858765cab943126b21d966cd0859865c47b2a136195f12ea484d8657c94b2a31672195ed2884d875cb46a932161d71a92e4c858756cb4a392161d5b2d28e485c756b48a932171d5a2ad24c85c7568b4a392171d5a2d28e48586c45ba792316195f12e8a44d8cb657a493126f2195e924c49875cb46a291361d5932a6c84d8756cb4a293161f2d169a484dc756b48a291371d5ae2a5084dc7568b4a293172dd5a292484d6521938c7ba45961e4870ee916587912c3b4a5961e44b0ed29c7658ba4923171d962d2a48c5c7b658a4293172dd96290a4c58765cba4923161d972e9248c5876cb5a4293161db2d690a4c5568731c2ba4955a1c4f2caa515cb68312a497714c85ae2925dc573216b8a94715d8e0ac6a51c576328b1a49714c85edaa251a876cb59432161d972ea50c858ca7659b34216b21d966cd085c765ba89432171d962ea50c85c7b6589a342172dd96268d085 (by decide +kernel)
def part11_48 : List Key := [(4, 3, 0, 0, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_48_ok : ∀ x ∈ part11_48, solved 11 x := by
  intro x hx; rw [part11_48,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x8d5ee9a76131000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x22eb11a54c49d,by decide +kernel⟩
  · exact ⟨0,0x21ad5eb1244c9,by decide +kernel⟩
  · exact ⟨0,0x21b116e9e4c49,by decide +kernel⟩
def part11_49 : List Key := [(5, 0, 0, 0, 1), (5, 0, 0, 0, 2), (5, 0, 0, 0, 3), (5, 0, 0, 1, 1), (5, 0, 0, 1, 2), (5, 0, 0, 2, 1), (5, 0, 1, 1, 1), (5, 1, 0, 0, 1), (5, 1, 0, 0, 2), (5, 1, 0, 1, 1), (5, 2, 0, 0, 1), (6, 0, 0, 0, 1), (6, 0, 0, 0, 2), (6, 0, 0, 1, 1), (6, 1, 0, 0, 1), (7, 0, 0, 0, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part11_49_ok : ∀ x ∈ part11_49, solved 11 x := by
  exact batch_ok _ _ 0x5ba9876c432156ea61db10c855ba987c6342156ea61f18d085c65a987b4321596a61f2d0c8565a98c7b43127196a62dcd08565a987c4b231596a61f12c8c565a987c42b31596a61f10acc5c65a987b4321596a61f2d0c8565ca98b734217196a62dcd085c5a9876b4321716a61dad0c85c5a987b63421716a61ed8d08575698cb4a3125d5a722e90c857cb569a431286f1d5a690c4a17569c48ab2315d5a6312ac8c575698c4ab2135f15a6290acc5765cb49a83215d96722e90c857659cb8a43125db2d16a4e085bc65987a4321719661ee90c85c6598b7a43126f196629cd0857569c48ba3215d5a62f128c8575698c4b3a215d5a6312ce8857569c48b2a135d5a722e9084d75698c4b2a315f15a62d2884d76598cb4a2315d966312e88c576c598b42a315f19662d0a8c5c65987b4a231719661ed288c5c65987b42a31719661ed0a8c55763219c8ba455da4e0b06e915769328c1b4a55cc85b26e291bc65987a4321719661ee90c85c6b598a734216f196629cd0857659cb8a43215d96632e90c8576c598ab34215f19662acd085 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma full11 : ∀ x ∈ reps 11, solved 11 x := by
  have eq : reps 11 = part11_0 ++ part11_1 ++ part11_2 ++ part11_3 ++ part11_4 ++ part11_5 ++ part11_6 ++ part11_7 ++ part11_8 ++ part11_9 ++ part11_10 ++ part11_11 ++ part11_12 ++ part11_13 ++ part11_14 ++ part11_15 ++ part11_16 ++ part11_17 ++ part11_18 ++ part11_19 ++ part11_20 ++ part11_21 ++ part11_22 ++ part11_23 ++ part11_24 ++ part11_25 ++ part11_26 ++ part11_27 ++ part11_28 ++ part11_29 ++ part11_30 ++ part11_31 ++ part11_32 ++ part11_33 ++ part11_34 ++ part11_35 ++ part11_36 ++ part11_37 ++ part11_38 ++ part11_39 ++ part11_40 ++ part11_41 ++ part11_42 ++ part11_43 ++ part11_44 ++ part11_45 ++ part11_46 ++ part11_47 ++ part11_48 ++ part11_49 := by decide +kernel
  rw [eq]
  intro x hx
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact part11_0_ok _ h
  · exact part11_1_ok _ h
  · exact part11_2_ok _ h
  · exact part11_3_ok _ h
  · exact part11_4_ok _ h
  · exact part11_5_ok _ h
  · exact part11_6_ok _ h
  · exact part11_7_ok _ h
  · exact part11_8_ok _ h
  · exact part11_9_ok _ h
  · exact part11_10_ok _ h
  · exact part11_11_ok _ h
  · exact part11_12_ok _ h
  · exact part11_13_ok _ h
  · exact part11_14_ok _ h
  · exact part11_15_ok _ h
  · exact part11_16_ok _ h
  · exact part11_17_ok _ h
  · exact part11_18_ok _ h
  · exact part11_19_ok _ h
  · exact part11_20_ok _ h
  · exact part11_21_ok _ h
  · exact part11_22_ok _ h
  · exact part11_23_ok _ h
  · exact part11_24_ok _ h
  · exact part11_25_ok _ h
  · exact part11_26_ok _ h
  · exact part11_27_ok _ h
  · exact part11_28_ok _ h
  · exact part11_29_ok _ h
  · exact part11_30_ok _ h
  · exact part11_31_ok _ h
  · exact part11_32_ok _ h
  · exact part11_33_ok _ h
  · exact part11_34_ok _ h
  · exact part11_35_ok _ h
  · exact part11_36_ok _ h
  · exact part11_37_ok _ h
  · exact part11_38_ok _ h
  · exact part11_39_ok _ h
  · exact part11_40_ok _ h
  · exact part11_41_ok _ h
  · exact part11_42_ok _ h
  · exact part11_43_ok _ h
  · exact part11_44_ok _ h
  · exact part11_45_ok _ h
  · exact part11_46_ok _ h
  · exact part11_47_ok _ h
  · exact part11_48_ok _ h
  · exact part11_49_ok _ h
def part12_0 : List Key := [(0, 0, 0, 0, 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_0_ok : ∀ x ∈ part12_0, solved 12 x := by
  intro x hx; rw [part12_0,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x2290c72e49d95,by decide +kernel⟩
  · exact ⟨0,0x190f2ea46009d,by decide +kernel⟩
  · exact ⟨0,0x24369acb875d490daa72e1d75a964cb873512400c800caa7243697cba85d48d1a9f2e6175a964cb873512400c800caa78764cba935124030000ca1f24359acb876d490d6a72e1db5a964cb873512400c800caa724739acb586d490d69f2e61b5a964cb873512400c800caa78764cba935124030000ca1f6584cba937124077000c99700008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x1ab2d261d44c9,by decide +kernel⟩
def part12_1 : List Key := [(0, 0, 0, 0, 1), (0, 0, 0, 0, 2), (0, 0, 0, 0, 3), (0, 0, 0, 0, 4), (0, 0, 0, 0, 5), (0, 0, 0, 0, 6), (0, 0, 0, 0, 7), (0, 0, 0, 0, 8)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_1_ok : ∀ x ∈ part12_1, solved 12 x := by
  exact batch_ok _ _ 0xcba98763512072ea61d944c81cba98765312072ea61d94c481cba98763512072ea61d944c81cba98765312072ea61d94c481c65a9873b120596a61f2c4c8165a987cb3120596a61f2cc481bc659873a120719661ee84c81c65987ba3120719661ee8c481a876cb53912061d972ea44c81876cb5a9312061db2d6a4c481c9ba28736145715daea604c81c76ba98254135e72e89a0514d8acb692574135962b2e4c5c81658cba9731206b1950c2c661d7cba98526341715e6ea0c5881c72ba98631455e72e94a118c5 (by decide +kernel)
def part12_2 : List Key := [(0, 0, 0, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_2_ok : ∀ x ∈ part12_2, solved 12 x := by
  intro x hx; rw [part12_2,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x22972c8245d91,by decide +kernel⟩
  · exact ⟨0,0x161b2ea5c1049,by decide +kernel⟩
  · exact ⟨3,0x196026b2c5cb56580a9cb172d6a5a32dc950c500320032a9d95c26b2c60b56570a9cb182d6a5a32dc950c500320032a9e1dab2e4950c500c0003287d6282f11864b558a0cb46192d72da2a5c950c500320032cbd6242f11868b55890cb461a2d72da2a5c950c500320032cbea5a32dc950c500c00032a9d5e82f11864b557a0cb46192d72da2a5c950c500320032cbd5e42f11868b55790cb461a2d72da2a5c950c500320032cbea5a32dc950c500c00032a9e1dab2e4950c501dc003287c10500001930000800014f0646000031c19c80000c3,by decide +kernel⟩
  · exact ⟨0,0x22b2da549d0c5,by decide +kernel⟩
def part12_3 : List Key := [(0, 0, 0, 1, 2), (0, 0, 0, 1, 3), (0, 0, 0, 1, 4), (0, 0, 0, 1, 5), (0, 0, 0, 1, 6), (0, 0, 0, 1, 7), (0, 0, 0, 2, 2), (0, 0, 0, 2, 3), (0, 0, 0, 2, 4), (0, 0, 0, 2, 5), (0, 0, 0, 2, 6)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_3_ok : ∀ x ∈ part12_3, solved 12 x := by
  exact batch_ok _ _ 0xcba98657023172ea61d94804dcb6a985703125b2ea615c0c49cba98657023172ea61d94804dcb6a985703125b2ea615c0c4987cba659023161ea72d94804d8c67a95b03125b21ea56c0c496cba298531477166da28811c5c98ba576041266d94f22851c9a8cb742695135962b2e4811c56a8cb57904126b21d09ac654dcba98765201372ea61d94804dcba98765203172ea61d58084dcba98765201372ea61d94804dcba98765203172ea61d58084d76a9cb8520135daa632d4804d76a98cb520315f1aa616c084dc5ba9328741671da62e94804dc7698ba5203172dda6168084d5acb892734165a1eb2e54804d687cba9520316b21d09ac654dc9ba58726341715e6ea081185c76ba98254135d72ea60d9049 (by decide +kernel)
def part12_4 : List Key := [(0, 0, 0, 3, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_4_ok : ∀ x ∈ part12_4, solved 12 x := by
  intro x hx; rw [part12_4,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨3,0x31d96a4602f49b765a9180cd272ddaa561008500320032cbf21d964682f49b876591a0cd272ddaa561008500320032cbc0300000293a5876c90bd216961dae433485cb76a9584021400c800cb2f00c0000094f1d96a4236c49b765a908dc1272ddaa561008500320032cbc0300000213000080001cf0000800018f0000800014f0402000031c10b80000c3,by decide +kernel⟩
  · exact ⟨0,0x1aa72d61c1049,by decide +kernel⟩
  · exact ⟨0,0x196b1e6c81205,by decide +kernel⟩
  · exact ⟨0,0x1972dea4a0105,by decide +kernel⟩
def part12_5 : List Key := [(0, 0, 0, 3, 4), (0, 0, 0, 3, 5)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_5_ok : ∀ x ∈ part12_5, solved 12 x := by
  exact batch_ok _ _ 0xcba98762503172ea5e194804dc76ba958031272ea5da14c085cba98762503172ea5e194804dc76ba958031272ea5da14c085 (by decide +kernel)
def part12_6 : List Key := [(0, 0, 0, 4, 4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_6_ok : ∀ x ∈ part12_6, solved 12 x := by
  intro x hx; rw [part12_6,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨3,0x161db2c2b64490000800020f000080001cf0000800018f0000800014f00e2000031c04380000c3,by decide +kernel⟩
  · exact ⟨3,0x172e1da8274850000800020f000080001cf0000800018f0000800014f00e2000031c04380000c3,by decide +kernel⟩
  · exact ⟨3,0x161c31ae864b50000800020f000080001cf0000800018f0000800014f00e2000031c04380000c3,by decide +kernel⟩
  · exact ⟨3,0x161d832c68b650000800020f000080001cf0000800018f0000800014f00e2000031c04380000c3,by decide +kernel⟩
def part12_7 : List Key := [(0, 0, 1, 1, 1), (0, 0, 1, 1, 2), (0, 0, 1, 1, 3), (0, 0, 1, 1, 4), (0, 0, 1, 1, 5), (0, 0, 1, 1, 6), (0, 0, 1, 2, 2), (0, 0, 1, 2, 3), (0, 0, 1, 2, 4), (0, 0, 1, 2, 5)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_7_ok : ∀ x ∈ part12_7, solved 12 x := by
  exact batch_ok _ _ 0xcba98765023172ea5e194804dc76ba95203185d72ea5880c61cba98765023172ea5e194804dc76ba95203185d72ea5880c6165cba27094186629f2d4818c5976cb852031a5d672e1880c6959ba84c72613715e6e9200d85c98ba752041656e6131e8498d6cba9875301272ea61d94c049cba9867530215b2ea615c0c496cba9875301272ea61d94c049cba9867530215b2ea615c0c49687acb95301261ea72d94c04987a9c6b530215b21ea56c0c4965ba92c83417721e6e994c049c879b6a5302156e6131e8498d6acb8925341761d972ea40c85865cba93021756a1d32e4498dc9ba68745321715daea6010c5c76ba984531259f2ea6114c49 (by decide +kernel)
def part12_8 : List Key := [(0, 0, 1, 3, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_8_ok : ∀ x ∈ part12_8, solved 12 x := by
  intro x hx; rw [part12_8,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨800,0x80000c301da32d6b48650000800020f000080001cf0000800018f0000800014b00e2000021c0438000083,by decide +kernel⟩
  · exact ⟨0,0x32e94a01c5259,by decide +kernel⟩
  · exact ⟨0,0x322dda9481245,by decide +kernel⟩
  · exact ⟨0,0x321d6c9829065,by decide +kernel⟩
def part12_9 : List Key := [(0, 0, 1, 3, 4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_9_ok : ∀ x ∈ part12_9, solved 12 x := by
  intro x hx; rw [part12_9,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨4,0x2a6f215f485989012c7b5d6a400020000c4c017800014b000080002d30000800029300008000253013e000041c05a8000103,by decide +kernel⟩
  · exact ⟨0,0x321d4ac284da5,by decide +kernel⟩
  · exact ⟨0,0x32e2a5d480d85,by decide +kernel⟩
  · exact ⟨0,0x32e960a41cc59,by decide +kernel⟩
def part12_10 : List Key := [(0, 0, 2, 2, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_10_ok : ∀ x ∈ part12_10, solved 12 x := by
  intro x hx; rw [part12_10,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x232a5182c4dd5,by decide +kernel⟩
  · exact ⟨800,0x2000030c510cb8a7d4965442f229f525951a8769c04db400c800cb2f6018579cb4ad580561e6f12b5501cd8b7a496400c800cb2f00c00000a4dc061b2f6925570168bcda4955461b2deb4c2500320032cbc03000002530000800020f000080001cf0000800018b0000800014b0344000021c0dc0000083,by decide +kernel⟩
  · exact ⟨0,0x1962b2d240dc5,by decide +kernel⟩
  · exact ⟨0,0x1972ea1e410c5,by decide +kernel⟩
def part12_11 : List Key := [(0, 0, 2, 2, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_11_ok : ∀ x ∈ part12_11, solved 12 x := by
  intro x hx; rw [part12_11,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x1b21cec284965,by decide +kernel⟩
  · exact ⟨800,0x80000c31461b2deb4c250000800020f000080001cf0000800018b0000800014b00e2000021c0438000083,by decide +kernel⟩
  · exact ⟨0,0x316e1a8dc1245,by decide +kernel⟩
  · exact ⟨0,0x3215ecd829065,by decide +kernel⟩
def part12_12 : List Key := [(0, 0, 2, 2, 4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_12_ok : ∀ x ∈ part12_12, solved 12 x := by
  intro x hx; rw [part12_12,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x1b21cec284965,by decide +kernel⟩
  · exact ⟨4,0x245b2e9600b5d9018dc7b625a400c800018b708cba1d6259672ea1cc758950032000073c023800014b00008000313000080002d3000080002930000800025301f6000041c0888000103,by decide +kernel⟩
  · exact ⟨0,0x32e9a60dc1485,by decide +kernel⟩
  · exact ⟨0,0x32ea6195c0c85,by decide +kernel⟩
def part12_13 : List Key := [(0, 0, 2, 3, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_13_ok : ∀ x ∈ part12_13, solved 12 x := by
  intro x hx; rw [part12_13,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨800,0x80000c331e605ad4b6810000800024f0000800020f000080001cf0000800018b0000800014b010e000021c04e8000083,by decide +kernel⟩
  · exact ⟨800,0x80000c31c5a32d6b48250000800020f000080001cf0000800018b0000800014b00e2000021c0438000083,by decide +kernel⟩
  · exact ⟨0,0x26319ec941285,by decide +kernel⟩
  · exact ⟨0,0x25a1709c2d069,by decide +kernel⟩
def part12_14 : List Key := [(0, 1, 0, 0, 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_14_ok : ∀ x ∈ part12_14, solved 12 x := by
  exact batch_ok _ _ 0xc9ba58764132715d2ea60d809c74ba986302566d5070e8a1d9 (by decide +kernel)
def part12_15 : List Key := [(0, 1, 0, 0, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_15_ok : ∀ x ∈ part12_15, solved 12 x := by
  intro x hx; rw [part12_15,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x2b14858ed261d,by decide +kernel⟩
  · exact ⟨0,0x160b2ea5cc119,by decide +kernel⟩
  · exact ⟨0,0x94d26b2e1db52534a9cb876d6a5972e1c904d00320032a9c95ce6b2d21b52573a9cb486d6a5972e1c904d00320032a9e1d972ea4904d00c0003287c8e1172e69db523845bc9a76d72d96a61c904d00320032cbc8e1172ea5db523845bca976d72d96a61c904d00320032cbea5972e1c904d00c00032a9c8dd172e6a1b523745bc9a86d72d96a61c904d00320032cbc8dd172ea61b523745bca986d72d96a61c904d00320032cbea5972e1c904d00c00032a9e1d972ea4904d01dc003287c105000014700008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x22b2d6589c50d,by decide +kernel⟩
def part12_16 : List Key := [(0, 1, 0, 0, 2), (0, 1, 0, 0, 3), (0, 1, 0, 0, 4), (0, 1, 0, 0, 5), (0, 1, 0, 0, 6), (0, 1, 0, 0, 7), (0, 1, 0, 1, 1), (0, 1, 0, 1, 2), (0, 1, 0, 1, 3), (0, 1, 0, 1, 4), (0, 1, 0, 1, 5), (0, 1, 0, 1, 6), (0, 1, 0, 2, 2), (0, 1, 0, 2, 3), (0, 1, 0, 2, 4), (0, 1, 0, 2, 5), (0, 1, 0, 3, 3), (0, 1, 0, 3, 4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_16_ok : ∀ x ∈ part12_16, solved 12 x := by
  exact batch_ok _ _ 0xcba95872613072e9625d8804dc87ba965031272ea61d58c0858bca94573612716ca29da500dcba876950412721dae9650085cba98765023172e9661d8804dcb7a986503125f2ea61940c497bca94583612716dca8da5201cb7a986503125f2ea61940c49a7cb6359481259eb166c812056a9cb78504126b1d8d66c5209c9ba845726137165ca2e990c1c98ba574136272e6115e8498dcba98765023172e9a61d408c5cba98765031272ea61d5880c5cba98765023172e9a61d408c5cba98765031272ea61d5880c556cba329840761e9a72d408c587acb965031261eb2e55880c56cba95283417714a58eea011dc98ba572146365b2e960c51c96acb8957341261e9b2d4824c5587cba92640361972ea4dd009c9ba78562413715e6ea0990c1c95ba72841365672e9ca104d9cba98765032172ea61d940c85cba98765031272ea61d58c085cba98765032172ea61d940c85cba98765031272ea61d58c08576a9cb8503215daa632d40c8576a98cb503125f1aa616cc085c5ba219387467166ca28dd181c98ba572146372dda6168c085a8cb745692135a1eb2e540c85587cba92640362972c9e4118dc9ba785624137165ee88da101c52ba98731465672e9ca104d9 (by decide +kernel)
def part12_17 : List Key := [(0, 1, 1, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_17_ok : ∀ x ∈ part12_17, solved 12 x := by
  intro x hx; rw [part12_17,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x1e172ea518c09,by decide +kernel⟩
  · exact ⟨0,0x161f2ea518c09,by decide +kernel⟩
  · exact ⟨1,0x5ac284073b6d56aca101cf1b5cb76a9548321400c800cb2f59c284073b6d566ca101cf1b5cb76a9548321400c800cb2fa976cb5483214030000caa70000800014700008000107000080000c700008000087,by decide +kernel⟩
  · exact ⟨0,0x22b2de5590c49,by decide +kernel⟩
def part12_18 : List Key := [(0, 1, 1, 1, 2), (0, 1, 1, 1, 3), (0, 1, 1, 1, 4), (0, 1, 1, 1, 5), (0, 1, 1, 2, 2), (0, 1, 1, 2, 3), (0, 1, 1, 2, 4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_18_ok : ∀ x ∈ part12_18, solved 12 x := by
  exact batch_ok _ _ 0xcba96875023172e9625d8804dc87ba962031561b2ea5c80c5568c7b35a2419716e0a8dd9241cba6270814956da1cf28852556acb9458271361e99672c10858a9cb76204155b2a5162c49cdcba97865032172e9a5e140c85cb7a9863021572ea61d58c0856bca9458271372e9a5e140c85cb7a9863021572ea61d58c08576cba2593418661dab2d40c85987cba6302155b2a5162c49cd7cba62593814715e6e98a0d01c98ba56214735db2e96484e11 (by decide +kernel)
def part12_19 : List Key := [(0, 1, 1, 3, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_19_ok : ∀ x ∈ part12_19, solved 12 x := by
  intro x hx; rw [part12_19,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨800,0x80000c301e632dab48550000800024f0000800020f000080001cf0000800018b00e2000021c0438000083,by decide +kernel⟩
  · exact ⟨0,0x272d8a01c5295,by decide +kernel⟩
  · exact ⟨0,0x2631d6d881285,by decide +kernel⟩
  · exact ⟨0,0x261db0942d069,by decide +kernel⟩
def part12_20 : List Key := [(0, 1, 2, 2, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_20_ok : ∀ x ∈ part12_20, solved 12 x := by
  intro x hx; rw [part12_20,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x1e6e9320c4995,by decide +kernel⟩
  · exact ⟨800,0x80000c31c25b2e2b4c550000800024f0000800020f000080001cb0000800018b00e2000021c0438000083,by decide +kernel⟩
  · exact ⟨0,0x315e52ce28981,by decide +kernel⟩
  · exact ⟨0,0x26f29d160c859,by decide +kernel⟩
def part12_21 : List Key := [(0, 1, 2, 2, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_21_ok : ∀ x ∈ part12_21, solved 12 x := by
  intro x hx; rw [part12_21,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x1f260ec284995,by decide +kernel⟩
  · exact ⟨800,0x80000c31c25b2e2b4c550000800024f0000800020f000080001cb0000800018b00e2000021c0438000083,by decide +kernel⟩
  · exact ⟨0,0x19f256ce01285,by decide +kernel⟩
  · exact ⟨0,0x1a5e30d42d069,by decide +kernel⟩
def part12_22 : List Key := [(0, 2, 0, 0, 0), (0, 2, 0, 0, 1), (0, 2, 0, 0, 2), (0, 2, 0, 0, 3), (0, 2, 0, 0, 4), (0, 2, 0, 0, 5), (0, 2, 0, 0, 6), (0, 2, 0, 1, 1), (0, 2, 0, 1, 2), (0, 2, 0, 1, 3), (0, 2, 0, 1, 4), (0, 2, 0, 1, 5), (0, 2, 0, 2, 2), (0, 2, 0, 2, 3), (0, 2, 0, 2, 4), (0, 2, 0, 3, 3), (0, 2, 1, 1, 1), (0, 2, 1, 1, 2), (0, 2, 1, 1, 3), (0, 2, 1, 1, 4), (0, 2, 1, 2, 2), (0, 2, 1, 2, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_22_ok : ∀ x ∈ part12_22, solved 12 x := by
  exact batch_ok _ _ 0x7968c35b240a59724ace1d2818cb7290614a571e60dac852957bca94682315716e5a9ca10c1cba7269413855f2e91a544a0d7c6ba459280372e9e61940c85cb6a985731205b2ea615cc4817bca94682513715ac9e0ea501cba7269514836e31c9a8c525587cba26934155962b2dca4d016a9cb572840361db2d68a4c119cba865743127161aea51cc81c65ba9483127715aea520dc816c5ba42983075970a6e1e900d9cb876a514025a61f2d6904816857c32ba40959720acde9241cb6a985731205b2ea615cc4818bca946735127161adea48c11cba8367514926f21cda9452498acb94673512596a0a72dd0c16a9cb5847302629b2d651cc09cba98657201372e9e619408c5cb6a985721305b2ea615c84c17bca94683512716d8a9ce5201cba7369514825b2ea615c84c17acb94683512594a9cf2e41216a9cb582740369db2d64e10097cba96583412715e5ae8a0d01c65ba7293148715ae9ca4e1018acb697541325962b2e49d0c1658cba9274035a972e0a51cc1cba98657301272ea61d940c85cb6a985731205b2ea615cc481cba98657301272ea61d940c85cb6a985731205b2ea615cc48165cb2a938047596b0a6ce11c16a9cb58274035b21ea56cc481c9ba846752137158aea60dc11c65ba92841376716e9a09d00d65cba9827340596a32c8de501658cba9274035a972e0a51cc1c9ba68752143715a6ea09cd01c56ba98273047256e98a0dd0186cba9547320596132ea4dc09684cba973025629b2d524dc81 (by decide +kernel)
def part12_23 : List Key := [(0, 2, 2, 2, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_23_ok : ∀ x ∈ part12_23, solved 12 x := by
  intro x hx; rw [part12_23,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x22b2d1a4c49d5,by decide +kernel⟩
  · exact ⟨800,0x80000c31c2a32e5b4c550000800028f0000800024f0000800020b000080001cb00e2000021c0438000083,by decide +kernel⟩
  · exact ⟨0,0x1962930e6c9c1,by decide +kernel⟩
  · exact ⟨0,0x2b1ae1164c81d,by decide +kernel⟩
def part12_24 : List Key := [(0, 3, 0, 0, 0), (0, 3, 0, 0, 1), (0, 3, 0, 0, 2), (0, 3, 0, 0, 3), (0, 3, 0, 0, 4), (0, 3, 0, 0, 5), (0, 3, 0, 1, 1), (0, 3, 0, 1, 2), (0, 3, 0, 1, 3), (0, 3, 0, 1, 4), (0, 3, 0, 2, 2), (0, 3, 0, 2, 3), (0, 3, 1, 1, 1), (0, 3, 1, 1, 2), (0, 3, 1, 1, 3), (0, 3, 1, 2, 2), (0, 4, 0, 0, 0), (0, 4, 0, 0, 1), (0, 4, 0, 0, 2), (0, 4, 0, 0, 3), (0, 4, 0, 0, 4), (0, 4, 0, 1, 1), (0, 4, 0, 1, 2), (0, 4, 0, 1, 3), (0, 4, 0, 2, 2), (0, 4, 1, 1, 1), (0, 4, 1, 1, 2), (0, 5, 0, 0, 0), (0, 5, 0, 0, 1), (0, 5, 0, 0, 2), (0, 5, 0, 0, 3), (0, 5, 0, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_24_ok : ∀ x ∈ part12_24, solved 12 x := by
  exact batch_ok _ _ 0xc659b872a430719662dca90c1c65987b2a403719661cad28c176598cb2a3405d96722e88c1176c598b2a40371d9662ca900dc65987b2a3407196e61ca8d01c65987b2a403719661cace9017659cb82a3405d96632ca8d0176598cb2a3045f19660ace901bc659874a320719661ed28c81c6598b74a3026f196611ce8818765acb2934061db16a4acd018cb76592a40361d96a4b0ed01c765a8b4932071d962ad24c81c7b658a4930271d962d28e4818765ca92b43061f29ad4a50c18cb765a4930261d972ca924c187659cb2a34061d9726e88c118cb765a294037261d96ce9009c7658ba2934071dad660a8d01c7b658a2940371d9624ace901876cab52943061db16aca50c1876cb5a2940361db2d4a924c187652cb3a04961d8b16e8e4118cb765a2940361d972ca924c1c7658ba2934071d96e2a48c11c7b658a294036f1d9628a500d8765cba2934061da972ca4d01876cb5a2940361db2d4a8e501c765ba82934071d962e8a4d01c7658ba2930472dd960a8e501a876cb54932061d972e924c818765cab493026b21d952ce481865cb47a290359729ee0a50c16cb825a4039761b2d169c0a4d658270c3ba49595f0a24ee9016cb825a70493725a096cc129dc5769ba28340715eda60a8d01cba576829403715da60ace901657c9ba483205965f2e920c8165acb7948302595f2e924e08196572cb8304a5965f22e88c116cb9358704a271a60d6dc1289c576b982a430716e5e98a10c1cba576948302715dae8a520c1658370c2ba495971cae0e92416cb835a7049272ea5da14480dc5768ba29340715dae2a48c11cba5769284036e315da8e500965cb7a92834059629f2ca4d0165acb7928403595f2e0a8e501c57b9a628430715eda68a10c1c57ba6928403715ee98a520c1cba98760531272ea5e1940c85c76ba958312072ea5da144c09c5762ba39048715cadaa4e011cba576928403715dae8a520c165cb7a928340595cb2ea4e01165acb792840369972de4a100dc576ba928340715e5ae8a0d01c57ba6928403715ee98a4e10165cba9728340595eb2e4a0d01657cba9283045a972dca4e1019c57ba648320715daea520c81c576b9a4830266f15d928e081 (by decide +kernel)
def part12_25 : List Key := [(0, 5, 0, 1, 2), (0, 5, 1, 1, 1), (0, 6, 0, 0, 0), (0, 6, 0, 0, 1), (0, 6, 0, 0, 2), (0, 6, 0, 1, 1), (0, 7, 0, 0, 0), (0, 7, 0, 0, 1), (0, 8, 0, 0, 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_25_ok : ∀ x ∈ part12_25, solved 12 x := by
  exact batch_ok _ _ 0xcba98764532072ea61d914c81cba98764530272ea61d18d4815ba98762c34056ea61d8b0d015ba98762c30456ea61c98f101cba98764532072ea61d914c81cba98764530272ea61d18d48165a9c872b430596a631cad0c165a987c2b403596a61cb12cc165a987c2b340596b261cacd0165a987c2b403596a61cb0ed01c5a98762b340716a61d8acd01c5a98762b304716a61c98ed01c65a9874b320596a61f12cc8165a98c74b3027196a611cec817659b8c4a3205d9662f128c8176c598b4a3025d966312ce88176598cb2a3405d9726a0acd0176c598b2a4035d96628b0ed01 (by decide +kernel)
def part12_26 : List Key := [(1, 1, 0, 0, 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_26_ok : ∀ x ∈ part12_26, solved 12 x := by
  intro x hx; rw [part12_26,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x2b19054eca61d,by decide +kernel⟩
  · exact ⟨0,0x9b14d2ae275d25b634ac89d7721aa6d1cc49500320032cbc9b150e6e2b5d25b6439c8ad7721aa6d1cc49500320032cbe61b2d51cc4a900c00032a9c8f1592ade76125b364ac79d8721aa6d1cc49500320032cbc8f151a6deb6125b3469c7ad8721aa6d1cc49500320032cbe61b2d51cc4a900c00032a9d69b2e124c49d01dc003287c9194f2ea75e125643bca9d78721aa6d1cc49500320032cbc8d9532e6b5e125634bc9ad78721aa6d1cc49500320032cbe61b2d51cc4a900c00032a9c9194f2ea761d25643bca9d87721aa6d1cc49500320032cbc8d9532e6b61d25634bc9ad87721aa6d1cc49500320032cbe61b2d51cc4a900c00032a9d69b2e124c49d01dc003287c10500001870000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x8d95d32e2a75236584cb7a9d561db2ea50c490032003287c914dab2e25f5235469cb8a7d6569b2e1d0c4900320032a9c914dab2de635235469cb7a8d6569b2e1d0c4900320032a9d61db2ea50c4900c0003287c07700001870000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x16b2da61d04c9,by decide +kernel⟩
def part12_27 : List Key := [(1, 1, 0, 0, 1), (1, 1, 0, 0, 2), (1, 1, 0, 0, 3), (1, 1, 0, 0, 4), (1, 1, 0, 0, 5), (1, 1, 0, 0, 6)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_27_ok : ∀ x ∈ part12_27, solved 12 x := by
  exact batch_ok _ _ 0x6cba9875132072ea61d944c81cba9867513025b2ea615cc4816cba9875132072ea61d944c81cba9867513025b2ea615cc48156cb21a3984761ea72d944c815a9cb68214735b21ea56cc481c5ba962874137166da289d0c5c56ba92841375b16ea4a104dd5acb8967241361d972ea4c409562cba9831475a972e0a504ddc5ba98672314715daea60904dc96ba52831475a72e94a0c51d (by decide +kernel)
def part12_28 : List Key := [(1, 1, 0, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_28_ok : ∀ x ∈ part12_28, solved 12 x := by
  intro x hx; rw [part12_28,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x1a972e0a504dd,by decide +kernel⟩
  · exact ⟨0,0x169b2e0a504dd,by decide +kernel⟩
  · exact ⟨0,0x958e6b2d21f52563a9cb487d6562b2d89d0c500320032a9c950db2e6a1f525436bc9a87d72e16a589d0c500320032cbc950db2ea61f525436bca987d72e16a589d0c500320032cbe562b2d89d0c500c00032a9c07700001870000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x16b2e259c904d,by decide +kernel⟩
def part12_29 : List Key := [(1, 1, 0, 1, 2), (1, 1, 0, 1, 3), (1, 1, 0, 1, 4), (1, 1, 0, 1, 5), (1, 1, 0, 2, 2), (1, 1, 0, 2, 3), (1, 1, 0, 2, 4), (1, 1, 0, 3, 3), (1, 1, 1, 1, 1), (1, 1, 1, 1, 2), (1, 1, 1, 1, 3), (1, 1, 1, 1, 4), (1, 1, 1, 2, 2), (1, 1, 1, 2, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_29_ok : ∀ x ∈ part12_29, solved 12 x := by
  exact batch_ok _ _ 0x7958c36b241a6271dac9412858cb7290514a671e60d6c852997c5ba4692813716e5a9ca10c5cba7259413865f2e916584a0d7c5ba469281372e9e61944c81cb8a967312055b2ea615cc4818c57b26a3419716e1a9ca50c5cba7259614836e31c968c525985cb726a39146a61f2d944c815a9cb672148361d72da884e519c5b8a6743127161ee9924c85c56ba94831275b16ea520c49d9c5ba4683712661db16e880519cb875a604125661f2da900858c5ba469371272e9a561c804dcb8a95760312632ea55d80c49c857b36a9412716e1a8de5085cba8357614926f21cd69852495acb9468271361d5b2ea480515a9cb6841372572a51a2c49cd6cba9875123072e9e619448c1cba9867513025b2ea615c84c1c57361b2a948716dda8ca5205cba7359614825b2ea615c84c175cba62934186629f2d9448c15a9cb682147369d72da4c52097cba56293814715e6e98a0d05c56ba72931485b16e9ca4c521 (by decide +kernel)
def part12_30 : List Key := [(1, 1, 2, 2, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_30_ok : ∀ x ∈ part12_30, solved 12 x := by
  intro x hx; rw [part12_30,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x22b2d164c49d9,by decide +kernel⟩
  · exact ⟨800,0x80000c31ea632c5b4c150000800028f0000800024f0000800020b000080001cb00e2000021c0438000083,by decide +kernel⟩
  · exact ⟨0,0x21eb1a52c0d45,by decide +kernel⟩
  · exact ⟨0,0x2b16e11a4c85d,by decide +kernel⟩
def part12_31 : List Key := [(1, 2, 0, 0, 0), (1, 2, 0, 0, 1), (1, 2, 0, 0, 2), (1, 2, 0, 0, 3), (1, 2, 0, 0, 4), (1, 2, 0, 0, 5), (1, 2, 0, 1, 1), (1, 2, 0, 1, 2), (1, 2, 0, 1, 3), (1, 2, 0, 1, 4), (1, 2, 0, 2, 2), (1, 2, 0, 2, 3), (1, 2, 1, 1, 1), (1, 2, 1, 1, 2), (1, 2, 1, 1, 3), (1, 2, 1, 2, 2), (1, 3, 0, 0, 0), (1, 3, 0, 0, 1), (1, 3, 0, 0, 2), (1, 3, 0, 0, 3), (1, 3, 0, 0, 4), (1, 3, 0, 1, 1), (1, 3, 0, 1, 2), (1, 3, 0, 1, 3), (1, 3, 0, 2, 2), (1, 3, 1, 1, 1), (1, 3, 1, 1, 2), (1, 4, 0, 0, 0), (1, 4, 0, 0, 1), (1, 4, 0, 0, 2), (1, 4, 0, 0, 3), (1, 4, 0, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_31_ok : ∀ x ∈ part12_31, solved 12 x := by
  exact batch_ok _ _ 0xc769b85a240371da62d4a90c1c756982b403a571da60ad00e98769c52ba40361db1648ee90187569c2b403a561da70ad00e9c769852b3a0471dae614a8d01c756982b304a571da60acc1298769cb5a230461da72d4a8d018c57692b304a5721da4acc129c7698b5a430271da6e1528c81cb57694a302856f1da528c0a1a687925c3b045a1f16a4acd016857a92c304b55a1ea4b0c12dbc87a6594302721e5a952cc81c8576b4a30295721dad28c0a5687cb45a29035a329ed4a50c16857cb2a403955a1f2ca900e59687c52b340a5a1f164cae9016857cb2a403955a1f2ca900e59c87652b3a04721eda54a8d01c857692b304a5721da4acc129687cab5924035a29f2d4a50c1685cb72a403955a32dca900e5687520c3ba495a15f0ae8c2516cb875a2049355a1f2ca900e5c876b52a9403721ed588ea501c8576b2a40395721daca900e568cb752a39045a1eb2d4a4d01685cb72a304955a32dca8c125c876ba592304721dae94a4d01cb58762a304956f21d8a8c12568cb7a5943025a1d72ea50c096a5cb8493027569b2e124c09d8c5ba479231659f296e0a50c15cb827a413966172d1e984a4d8c5ba479261359f256e0a90c15cb827a61493725609ecc52999c58b27a34167166de09a8d05c765982b314a66315dac84e91a5cb9768431259e632d528c81576cba493128559f2e924c0a19c5ba478361259f256ce290815cb9378614a271660ded85289cb5a94786312716e5e98a10c5c765ba294138716e91e584a0d8c5ba479361259f216cca92415cb837a614925d72ea58084e1cb5a94786213716e1e98a50c5c765ba2941386e315da8c524985cba769341259e2b2d4a4d01576cb82a3149559f2e0a8c125c5ba97682413715e61ae8850dc76ba5294138571ee98a500e1cba98765301272ea5e1940c85c76ba95031285d72ea580c4a1cb5a9478621371d5acaa4c211c765ba294138571dae8a500e15acb9478621359eb166ca10c1576cba294138559f2e8a500e1c5ba97682413715ee5aa084d1c76ba5293148571ee98a4c1215acb7986214359e172ea4900d6a5cb7293048569b2dca4c121c9ba7856413271d96ea610c09c95ba74830265672e9d20c099 (by decide +kernel)
def part12_32 : List Key := [(1, 4, 0, 1, 2), (1, 4, 1, 1, 1), (1, 5, 0, 0, 0), (1, 5, 0, 0, 1), (1, 5, 0, 0, 2), (1, 5, 0, 1, 1), (1, 6, 0, 0, 0), (1, 6, 0, 0, 1), (1, 7, 0, 0, 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_32_ok : ∀ x ∈ part12_32, solved 12 x := by
  exact batch_ok _ _ 0xcba98756430272ea61d518c81cb5a98473026572ea611cc0996ba9875c23045aea61d4b0d016b5a9827304c55aea609cc131cba98756430272ea61d518c81cb5a98473026572ea611cc09976a9c85b24035daa6314ad0c1765a982c403b55daa60b100ed76a9852c3b045dab2614acd01765a982c304b55daa60b0c12dc6a9875b230471aa61d4acd01c65a9827304b571aa609cc12d76a98c5b43025daa72152cc817c56a94b3028571daa52cc0a1c876b95a430261daa6d530c8187569c4b302a561da712cc0a9a876952c3b0461db2694acd0187569a2c304b561da68b0c12d (by decide +kernel)
def part12_33 : List Key := [(2, 2, 0, 0, 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_33_ok : ∀ x ∈ part12_33, solved 12 x := by
  intro x hx; rw [part12_33,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x364528c7abd94d194a2deb3656a871c49305b400c800cb2f364258c79bda4d18962de73696a871c49305b400c800cb2f6c871a4b30594030000caa72746358cba9d491d8d62f2a756a871c49305b400c800cb2f2743658cb9ad491cd962f26b56a871c49305b400c800cb2f6c871a4b30594030000caa701dc000081e09914df2f6698246537bcd9a5aa1c7124c16d00320032cbe0990d5f2f6a58246357bcda95aa1c7124c16d00320032cbdb21c692cc16500c00032a9c07700001c7000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x364528c7abd94d194a2deb365c87a9b463125400c800cb2f364258c79bda4d18962de7369c87a9b463125400c800cb2f687cb54a31294030000caa7274635c8abd9491d8d6e2b365c87a9b463125400c800cb2f274365c89bda491cd96e27369c87a9b463125400c800cb2f687cb54a31294030000caa701dc000081c9a114df2f6692486537bcd9a721ea6d18c49500320032cbc9a10d5f2f6a52486357bcda9721ea6d18c49500320032cbda1f2d528c4a500c00032a9c07700001c7000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x265483cb7a9d4951a0f2e9e75254386cb97ad5962a5f2d04c900320032a9c03000001c7000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x1ab2e255d04c9,by decide +kernel⟩
def part12_34 : List Key := [(2, 2, 0, 0, 1), (2, 2, 0, 0, 2), (2, 2, 0, 0, 3), (2, 2, 0, 0, 4), (2, 2, 0, 1, 1), (2, 2, 0, 1, 2), (2, 2, 0, 1, 3), (2, 2, 0, 2, 2), (2, 2, 1, 1, 1), (2, 2, 1, 1, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_34_ok : ∀ x ∈ part12_34, solved 12 x := by
  exact batch_ok _ _ 0xa659c28b3417596b2249ecd056875a92c314b6a5961f084ed1bc56a8794312715a629d2cc85c8756b4a312972d5a1e904e496c5ba48973125972a2dca50c56875cb2a41395972d229c4a4d6c5ba4897213597262dca90c56875cb2a4139725961ecc52899c56b87a3412715ae25ca8d05c875692b314a6715a1ec84e9165cba87924135962a5f2c850d687cb52a41395b21c692cc1656c5ba489721372e9a605cd4096875cb2a41395b21c6ce88165c56ba4897213716da29ca50c5c8756b2a41396f15a1e88524d65cba8792413596329ee484d1687cb52a31495b21c68ed0165c5ba687923147162d9ea484d1c87ba52631495ae1c70e90165 (by decide +kernel)
def part12_35 : List Key := [(2, 3, 0, 0, 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_35_ok : ∀ x ∈ part12_35, solved 12 x := by
  intro x hx; rw [part12_35,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0xd50a61daf36935249876acdb72ea596100dc900320032bac994d231e6eb5263548c79abd72ea596100dc900320032bac0300000247c27635948dab709cd965236e9cba965840372400c800caeb00c0000081c950f25a35ee92534c968d7ab72ea596100dc900320032bac03000001c7000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x3196ea11cc0a5,by decide +kernel⟩
  · exact ⟨0,0x3219e56e900c9,by decide +kernel⟩
  · exact ⟨0,0x322e9d9650c09,by decide +kernel⟩
def part12_36 : List Key := [(2, 3, 0, 0, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_36_ok : ∀ x ∈ part12_36, solved 12 x := by
  intro x hx; rw [part12_36,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0xd94a631d2f6936529847bcda72de596080e9100320032cbc9d8d6272d2b527635894cbad72de596080e9100320032cbc03000002479257368cbda46495cda1336adcb79658203a4400c800cb2f00c0000081c958e631f6d2925639847dcba72de596080e9100320032cbc03000001c7000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x25972e09cc129,by decide +kernel⟩
  · exact ⟨0,0x261b1d6e880d1,by decide +kernel⟩
  · exact ⟨0,0x2632dd9688c11,by decide +kernel⟩
def part12_37 : List Key := [(2, 3, 0, 0, 2), (2, 3, 0, 0, 3), (2, 3, 0, 1, 1), (2, 3, 0, 1, 2), (2, 3, 1, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_37_ok : ∀ x ∈ part12_37, solved 12 x := by
  exact batch_ok _ _ 0xc987b65a4302661e9ad530c8196587c4b302a6721d96d00e89a987c65b3402661f1a94acd0196587a2c304b6a61d97080ed1c879b65a2403721e5ad4a90c1c658792b403a721e596c8128d987cb46a52036631dad4a90c196587c2b403a7261d96c8128dc879b65a2403721eda54a8d01c658792b304a721e596c80e91 (by decide +kernel)
def part12_38 : List Key := [(2, 4, 0, 0, 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_38_ok : ∀ x ∈ part12_38, solved 12 x := by
  intro x hx; rw [part12_38,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x432a9876d5cb508ea61db56f1cba965840372400c800cb2f35249876cadb4c95261daeb71cba965840372400c800cb2f00c00000a1c98d5229e72f5236548a79bcd72ea596100dc900320032cbc0300000247a27365948dbc688dd9652372dcba965840372400c800cb2f00c0000081c94d2a5a35f2d2354a968d7bc72ea596100dc900320032cbc03000001c7000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x21972dd28c0a5,by decide +kernel⟩
  · exact ⟨0,0x21daa572d00c9,by decide +kernel⟩
  · exact ⟨0,0x21f2e99650c09,by decide +kernel⟩
def part12_39 : List Key := [(2, 4, 0, 0, 1), (2, 4, 0, 0, 2), (2, 4, 0, 1, 1), (2, 5, 0, 0, 0), (2, 5, 0, 0, 1), (2, 6, 0, 0, 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_39_ok : ∀ x ∈ part12_39, solved 12 x := by
  exact batch_ok _ _ 0xcba98657430272ea5a151cc81c65ba948302772ea596100dc97ba9865c23045eea5a14b0d01765ba928304c5eea596080f11cba98657430272ea5a151cc81c65ba948302772ea596100dc987a9c65b240361ea5b14ad0c18657a92c403b61ea5970812cd87a9c65b240361eb1a54acd018657a92c304b61ea597080ed1c7a9865b230471ea5a14acd01c657a928304b71ea596080ed1 (by decide +kernel)
def part12_40 : List Key := [(3, 3, 0, 0, 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_40_ok : ∀ x ∈ part12_40, solved 12 x := by
  intro x hx; rw [part12_40,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x10caa61db572d423a9876d5bc490ea61db16f500320032cbcd49261db2b6d32549876badc4950e631edab500320032cbc0300000287263548a79cbd48d95229e6f35c26543b8ad97400c800cb2f00c0000091e89cd965236f1a23765948dcb49d972d2b64e100320032cbc0300000207000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x10caa61db572d423a9876d5bc490ea61db16f500320032cbcd49261db2b6d32549876badc4950e61f1af6900320032cbc03000002872635487ac9db48d9521eae77126c543b8ad97400c800cb2f00c0000091c9e8d965236f123a765948dcb4b2dd9692760d00320032cbc0300000207000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x90de9a6172f5000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x90ddaa56336d000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
def part12_41 : List Key := [(3, 3, 0, 0, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_41_ok : ∀ x ∈ part12_41, solved 12 x := by
  intro x hx; rw [part12_41,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x94df29a7612d000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0xb294de5a36d1000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x94df1aa522f5000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x94ddb292636d000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
def part12_42 : List Key := [(3, 3, 0, 0, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_42_ok : ∀ x ∈ part12_42, solved 12 x := by
  intro x hx; rw [part12_42,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x94daa5e3712d000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0xaa54da1f36d1000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x94da9e6132f5000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x94d9ea52336d000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
def part12_43 : List Key := [(3, 3, 0, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_43_ok : ∀ x ∈ part12_43, solved 12 x := by
  intro x hx; rw [part12_43,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x995ea52370ed000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0xaa595e1336cd000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x995e9260f2f5000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x995d2a4e336d000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
def part12_44 : List Key := [(3, 4, 0, 0, 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_44_ok : ∀ x ∈ part12_44, solved 12 x := by
  intro x hx; rw [part12_44,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x9d972d2b64e1000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0xb2dd9692760d000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x9d9712e8e635000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x9d9532cea761000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
def part12_45 : List Key := [(3, 4, 0, 0, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_45_ok : ∀ x ∈ part12_45, solved 12 x := by
  intro x hx; rw [part12_45,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x8d5ee9a76131000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0xae8d5e5a3711000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x8d5edaa52335000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x8d5dae926371000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
def part12_46 : List Key := [(3, 5, 0, 0, 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_46_ok : ∀ x ∈ part12_46, solved 12 x := by
  intro x hx; rw [part12_46,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x9d972d2b64e1000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0xb2dd9692760d000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x9d9712e8e635000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x9d9532cea761000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
def part12_47 : List Key := [(4, 4, 0, 0, 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part12_47_ok : ∀ x ∈ part12_47, solved 12 x := by
  intro x hx; rw [part12_47,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x9d972d2b64e1000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0xb2dd9692760d000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x9d9712e8e635000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
  · exact ⟨0,0x9d9532cea761000080001c3000080001830000800014300008000103000080000c300008000083,by decide +kernel⟩
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma full12 : ∀ x ∈ reps 12, solved 12 x := by
  have eq : reps 12 = part12_0 ++ part12_1 ++ part12_2 ++ part12_3 ++ part12_4 ++ part12_5 ++ part12_6 ++ part12_7 ++ part12_8 ++ part12_9 ++ part12_10 ++ part12_11 ++ part12_12 ++ part12_13 ++ part12_14 ++ part12_15 ++ part12_16 ++ part12_17 ++ part12_18 ++ part12_19 ++ part12_20 ++ part12_21 ++ part12_22 ++ part12_23 ++ part12_24 ++ part12_25 ++ part12_26 ++ part12_27 ++ part12_28 ++ part12_29 ++ part12_30 ++ part12_31 ++ part12_32 ++ part12_33 ++ part12_34 ++ part12_35 ++ part12_36 ++ part12_37 ++ part12_38 ++ part12_39 ++ part12_40 ++ part12_41 ++ part12_42 ++ part12_43 ++ part12_44 ++ part12_45 ++ part12_46 ++ part12_47 := by decide +kernel
  rw [eq]
  intro x hx
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact part12_0_ok _ h
  · exact part12_1_ok _ h
  · exact part12_2_ok _ h
  · exact part12_3_ok _ h
  · exact part12_4_ok _ h
  · exact part12_5_ok _ h
  · exact part12_6_ok _ h
  · exact part12_7_ok _ h
  · exact part12_8_ok _ h
  · exact part12_9_ok _ h
  · exact part12_10_ok _ h
  · exact part12_11_ok _ h
  · exact part12_12_ok _ h
  · exact part12_13_ok _ h
  · exact part12_14_ok _ h
  · exact part12_15_ok _ h
  · exact part12_16_ok _ h
  · exact part12_17_ok _ h
  · exact part12_18_ok _ h
  · exact part12_19_ok _ h
  · exact part12_20_ok _ h
  · exact part12_21_ok _ h
  · exact part12_22_ok _ h
  · exact part12_23_ok _ h
  · exact part12_24_ok _ h
  · exact part12_25_ok _ h
  · exact part12_26_ok _ h
  · exact part12_27_ok _ h
  · exact part12_28_ok _ h
  · exact part12_29_ok _ h
  · exact part12_30_ok _ h
  · exact part12_31_ok _ h
  · exact part12_32_ok _ h
  · exact part12_33_ok _ h
  · exact part12_34_ok _ h
  · exact part12_35_ok _ h
  · exact part12_36_ok _ h
  · exact part12_37_ok _ h
  · exact part12_38_ok _ h
  · exact part12_39_ok _ h
  · exact part12_40_ok _ h
  · exact part12_41_ok _ h
  · exact part12_42_ok _ h
  · exact part12_43_ok _ h
  · exact part12_44_ok _ h
  · exact part12_45_ok _ h
  · exact part12_46_ok _ h
  · exact part12_47_ok _ h
def part13_0 : List Key := [(0, 0, 0, 0, 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part13_0_ok : ∀ x ∈ part13_0, solved 13 x := by
  intro x hx; rw [part13_0,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x22908ef275d958a423cb9d76571aea61d50c8500320032cbe2508ef2b5d9589423cbad76571aea61d50c8500320032cbe9a72e1d50c8500c00032a9de908ef2761957a423cb9d86571aea61d50c8500320032cbde508ef2b619579423cbad86571aea61d50c8500320032cbe9a72e1d50c8500c00032a9e19f2ea550c8501dc003287e2908ef275d598a423cb9d75671aea61d50c8500320032cbe2508ef2b5d5989423cbad75671aea61d50c8500320032cbe9a72e1d50c8500c00032a9de908ef2761597a423cb9d85671aea61d50c8500320032cbde508ef2b615979423cbad85671aea61d50c8500320032cbe9a72e1d50c8500c00032a9e19f2ea550c8501dc003287da172ea5d0c850414003265e290caf275d958a432cb9d76571aea61d50c8500320032cbe250caf2b5d9589432cbad76571aea61d50c8500320032cbe9a72e1d50c8500c00032a9de90caf2761957a432cb9d86571aea61d50c8500320032cbde50caf2b619579432cbad86571aea61d50c8500320032cbe9a72e1d50c8500c00032a9e19f2ea550c8501dc003287e290caf275d598a432cb9d75671aea61d50c8500320032cbe250caf2b5d5989432cbad75671aea61d50c8500320032cbe9a72e1d50c8500c00032a9de90caf2761597a432cb9d85671aea61d50c8500320032cbde50caf2b615979432cbad85671aea61d50c8500320032cbe9a72e1d50c8500c00032a9e19f2ea550c8501dc003287da172ea5d0c850414003265c221000008700008000103000080000c3,by decide +kernel⟩
  · exact ⟨0,0x12a08ef275d954a823cb9d76572daa61d50c8500320032cbd2608ef2b5d9549823cbad76572daa61d50c8500320032cbea5b2e1d50c8500c00032a9d29c8ef2761954a723cb9d86572daa61d50c8500320032cbd25c8ef2b619549723cbad86572daa61d50c8500320032cbea5b2e1d50c8500c00032a9e1db2ea550c8501dc003287d2a08ef275d594a823cb9d75672daa61d50c8500320032cbd2608ef2b5d5949823cbad75672daa61d50c8500320032cbea5b2e1d50c8500c00032a9d29c8ef2761594a723cb9d85672daa61d50c8500320032cbd25c8ef2b615949723cbad85672daa61d50c8500320032cbea5b2e1d50c8500c00032a9e1db2ea550c8501dc003287d9632ea5d0c850414003265d2a0caf275d954a832cb9d76572daa61d50c8500320032cbd260caf2b5d9549832cbad76572daa61d50c8500320032cbea5b2e1d50c8500c00032a9d1e8caf27619547a32cb9d86572daa61d50c8500320032cbd1e4caf2b619547932cbad86572daa61d50c8500320032cbea5b2e1d50c8500c00032a9e1db2ea550c8501dc003287d2a0caf275d594a832cb9d75672daa61d50c8500320032cbd260caf2b5d5949832cbad75672daa61d50c8500320032cbea5b2e1d50c8500c00032a9d1e8caf27615947a32cb9d85672daa61d50c8500320032cbd1e4caf2b615947932cbad85672daa61d50c8500320032cbea5b2e1d50c8500c00032a9e1db2ea550c8501dc003287d9632ea5d0c850414003265c221000008700008000103000080000c3,by decide +kernel⟩
  · exact ⟨0,0x1a28af0c1247568a2cb30491d72da2a5d0d48500320032cbda24af0c128756892cb304a1d72da2a5d0d48500320032cbea5a32dd0d48500c00032a9d9e8af0c1247567a2cb30491d72da2a5d0d48500320032cbd9e4af0c128756792cb304a1d72da2a5d0d48500320032cbea5a32dd0d48500c00032a9e1dab2e50d48501dc003287d628af0c1247558a2cb30491d72da2a5d0d48500320032cbd624af0c128755892cb304a1d72da2a5d0d48500320032cbea5a32dd0d48500c00032a9d5e8af0c1247557a2cb30491d72da2a5d0d48500320032cbd5e4af0c128755792cb304a1d72da2a5d0d48500320032cbea5a32dd0d48500c00032a9e1dab2e50d48501dc003287d962b2e50dc850414003265da286f100e4b568a1cb40392d72da2a5d0d48500320032cbda246f100e8b56891cb403a2d72da2a5d0d48500320032cbea5a32dd0d48500c00032a9d9e86f100e4b567a1cb40392d72da2a5d0d48500320032cbd9e46f100e8b56791cb403a2d72da2a5d0d48500320032cbea5a32dd0d48500c00032a9e1dab2e50d48501dc003287d6286f100e4b558a1cb40392d72da2a5d0d48500320032cbd6246f100e8b55891cb403a2d72da2a5d0d48500320032cbea5a32dd0d48500c00032a9d5e86f100e4b557a1cb40392d72da2a5d0d48500320032cbd5e46f100e8b55791cb403a2d72da2a5d0d48500320032cbea5a32dd0d48500c00032a9e1dab2e50d48501dc003287d962b2e50dc850414003265c221000008700008000103000080000c3,by decide +kernel⟩
  · exact ⟨0,0x22b2da4d1d485,by decide +kernel⟩
def part13_1 : List Key := [(0, 0, 0, 0, 1), (0, 0, 0, 0, 2), (0, 0, 0, 0, 3), (0, 0, 0, 0, 4), (0, 0, 0, 0, 5), (0, 0, 0, 0, 6), (0, 0, 0, 0, 7), (0, 0, 0, 0, 8)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part13_1_ok : ∀ x ∈ part13_1, solved 13 x := by
  exact batch_ok _ _ 0xcba98761503272ea61d8540c9cba98765103272ea61d9440c9cba98761503272ea61d8540c9cba98765103272ea61d9440c9c65a9871b032596a61f06c0c965a987cb1032596a61f2c40c9bc659871a032719661ec680c9c65987ba1032719661ee840c9a876cb51903261d972e8640c9876cb5a9103261db2d6a440c9c9ba78365421715daea4600c9c57ba698103266dd9316860c98acb693574215962b2e441cc9658cba9710326299532e45cc9c9ba58763421715e6ea0418c9c75ba986341255f2ea618d049 (by decide +kernel)
def part13_2 : List Key := [(0, 0, 0, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part13_2_ok : ∀ x ∈ part13_2, solved 13 x := by
  intro x hx; rw [part13_2,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x22948f2e41d91,by decide +kernel⟩
  · exact ⟨0,0x161b2ea5c1049,by decide +kernel⟩
  · exact ⟨3,0x520987dcb4a65482a1f72d259a958cb746321400c800caa7250978dcb4a649429e372d259a958cb746321400c800caa7875acb9463214030000ca1f52809acb674d54a02a72d9d35a958cb746321400c800caa752709acb684d495c2a72da135a958cb746321400c800caa7875acb9463214030000ca1f520987dcb4a65482a1f72d259a958cb746321400c800caa7250978dcb4a649429e372d259a958cb746321400c800caa7875acb9463214030000ca1f01dc000064c0f880001070000800014f0614000032c19000000c3,by decide +kernel⟩
  · exact ⟨0,0x22b2d6591cc85,by decide +kernel⟩
def part13_3 : List Key := [(0, 0, 0, 1, 2), (0, 0, 0, 1, 3), (0, 0, 0, 1, 4), (0, 0, 0, 1, 5), (0, 0, 0, 1, 6), (0, 0, 0, 1, 7), (0, 0, 0, 2, 2), (0, 0, 0, 2, 3), (0, 0, 0, 2, 4), (0, 0, 0, 2, 5), (0, 0, 0, 2, 6)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part13_3_ok : ∀ x ∈ part13_3, solved 13 x := by
  exact batch_ok _ _ 0xcba98657013272ea5a141c48dcb6a985703215b2ea615c0c85cba98657013272ea5a141c48dcb6a985703215b2ea615c0c8587cba659013261ea72d94408d8c67a95b03215b21ea56c0c85c6ba539287417166da289d005c98ba67534125af21e5680c85a8cb74619532594a32ea5c5016a8cb5790412629b2d5e41049cba98765102372ea61d41848dcba98765103272ea61d58048dcba98765102372ea61d41848dcba98765103272ea61d58048d76a9cb8510235daa72142c48d76a98cb510325f1aa616c048dc769ba85102371da6e142848dc7698ba5103272dda6168048d5acb892764105a1eb2e54408d687cba9510325aa32dd64048d95ba23c781647149eea618501c76ba98534125e72e95a0d049 (by decide +kernel)
def part13_4 : List Key := [(0, 0, 0, 3, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part13_4_ok : ∀ x ∈ part13_4, solved 13 x := by
  intro x hx; rw [part13_4,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨3,0x765cba49d8215d5af29276085cb76a9584021400c800cb2f650a9827d1cb5816a609f46f1cb76a9584021400c800cb2f5c76982b4ad156d9e60b12b45cb76a9584021400c800cb2f00c00000a4d59f2e3692485576bc8da492172ddaa561008500320032cbc0300000253576cbad9482155daf2b652085cb76a9584021400c800cb2f00c0000084c0df8000107000080001cf0000800018f0000800014f04ec000032c14600000c3,by decide +kernel⟩
  · exact ⟨0,0x1aa72d61c1049,by decide +kernel⟩
  · exact ⟨0,0x196b1e6ca1005,by decide +kernel⟩
  · exact ⟨0,0x1972dea4a0105,by decide +kernel⟩
def part13_5 : List Key := [(0, 0, 0, 3, 4), (0, 0, 0, 3, 5)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part13_5_ok : ∀ x ∈ part13_5, solved 13 x := by
  exact batch_ok _ _ 0xcba98761503272ea5e194408dc76ba958032172ea5da14c049cba98761503272ea5e194408dc76ba958032172ea5da14c049 (by decide +kernel)
def part13_6 : List Key := [(0, 0, 0, 4, 4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part13_6_ok : ∀ x ∈ part13_6, solved 13 x := by
  intro x hx; rw [part13_6,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨3,0x21db2d6b64850000800020f000080001cf0000800018f0000800014f00e2000032c04380000c3,by decide +kernel⟩
  · exact ⟨3,0x32e1da9674490000800020f000080001cf0000800018f0000800014f00e2000032c04380000c3,by decide +kernel⟩
  · exact ⟨3,0x21db16e8a4750000800020f000080001cf0000800018f0000800014f00e2000032c04380000c3,by decide +kernel⟩
  · exact ⟨3,0x21d972caa7450000800020f000080001cf0000800018f0000800014f00e2000032c04380000c3,by decide +kernel⟩
def part13_7 : List Key := [(0, 0, 1, 1, 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part13_7_ok : ∀ x ∈ part13_7, solved 13 x := by
  intro x hx; rw [part13_7,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x6172ea5d900d,by decide +kernel⟩
  · exact ⟨0,0x16072ea5d900d,by decide +kernel⟩
  · exact ⟨2,0x8516a9dcb4306145a6b72d0c1a968cb754312400c800caa77516a9dcb4305d45a6b72d0c1a968cb754312400c800caa7876acb9543124030000ca1f510987dcb3a65442a1f72ce59a968cb754312400c800caa7150978dcb3a645429e372ce59a968cb754312400c800caa7876acb9543124030000ca1f01dc000040c0002000052c0002000032c10e8000087,by decide +kernel⟩
  · exact ⟨0,0x22b2da515cc49,by decide +kernel⟩
def part13_8 : List Key := [(0, 0, 1, 1, 1), (0, 0, 1, 1, 2), (0, 0, 1, 1, 3), (0, 0, 1, 1, 4), (0, 0, 1, 1, 5), (0, 0, 1, 1, 6), (0, 0, 1, 2, 0), (0, 0, 1, 2, 1), (0, 0, 1, 2, 2), (0, 0, 1, 2, 3), (0, 0, 1, 2, 4), (0, 0, 1, 2, 5), (0, 0, 1, 3, 0), (0, 0, 1, 3, 1), (0, 0, 1, 3, 2), (0, 0, 1, 3, 3), (0, 0, 1, 3, 4), (0, 0, 1, 4, 0), (0, 0, 1, 4, 1), (0, 0, 1, 4, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part13_8_ok : ∀ x ∈ part13_8, solved 13 x := by
  exact batch_ok _ _ 0xc7698ba5024171da6e2814851cba7690854126d71da68810615876cb9a201461da72e8148518769c5ba20415721da6ac0851c4ba9158732671d9662e81085c7698ba5402171da62e950085cba95871623072e9625d8408dc87ba965032172ea61d58c0495bca94812736722dda94a5005cba52817349672ea61d58c0495acb948127365a1eb2d4a41056a9cb8075412695b2e248105d9cba5871423671626e905cd81c87ba965432172e1cd5a8a5054acb895713265a1d72ea41085687cba9540216b21cd5aca505cba98765013272ea5e181448dcb7a986503215f2ea61940c85cba98765013272ea5e181448dcb7a986503215f2ea61940c8565cba2798410662972dd8408d987cba6503215e632e9940c85c9ba847165327165ee8da1041c98ba754321672e611c68d9497acb8956342159d632ea409056a8cb70954126b1d8d42ca611c9ba487561327145eea6190c1c76ba98543215d32ea6058c95cba98765013272ea61d4580c9cba98765032172ea61d5840c9cba98765013272ea61d4580c9cba98765032172ea61d5840c987a9cb65013261ea72d4580c987acb965032161eb2e55840c9c6ba93587421721e6e94580c9c87ba965032156e6131e848d9a8cb7463951261e9b2d4424c9876cba9503216b21d18ec654979ba68c543127159eea604d01c75ba98432165e72e9960d049 (by decide +kernel)
def part13_9 : List Key := [(0, 0, 1, 4, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part13_9_ok : ∀ x ∈ part13_9, solved 13 x := by
  intro x hx; rw [part13_9,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨3,0x21db2e6b54850000800024f0000800020f000080001cf0000800018f00e2000032c04380000c3,by decide +kernel⟩
  · exact ⟨0,0x232d49e985025,by decide +kernel⟩
  · exact ⟨0,0x21f1a6d4a9005,by decide +kernel⟩
  · exact ⟨0,0x21d498726e901,by decide +kernel⟩
def part13_10 : List Key := [(0, 0, 1, 5, 0), (0, 0, 1, 5, 1), (0, 0, 1, 5, 2), (0, 0, 1, 6, 0), (0, 0, 1, 6, 1), (0, 0, 1, 7, 0), (0, 0, 2, 2, 0), (0, 0, 2, 2, 1), (0, 0, 2, 2, 2), (0, 0, 2, 2, 3), (0, 0, 2, 2, 4), (0, 0, 2, 3, 0), (0, 0, 2, 3, 1), (0, 0, 2, 3, 2), (0, 0, 2, 3, 3), (0, 0, 2, 4, 0), (0, 0, 2, 4, 1), (0, 0, 2, 4, 2), (0, 0, 2, 5, 0), (0, 0, 2, 5, 1), (0, 0, 2, 6, 0), (0, 0, 3, 3, 0), (0, 0, 3, 3, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part13_10_ok : ∀ x ∈ part13_10, solved 13 x := by
  exact batch_ok _ _ 0xb7c652a14938715daae60500dc76b4a1932586b2c5165c0e194acb93781625595eb2c5260c16a9cb5871304685b2d6520c1d0cba9876451272ea61d941049cba980764521432ea619d50497bac049685125eea6319410497ba9c08645215ef0129a461490cba9876451272ea61d941049cba980764521432ea619d504987a96cb5024161ea71ac148518cb6275a1409721949ee85025bac983674125716ada5060dc1c7a9b086452171ec129a4614961cba459830761ea72d94104987a9c0b645214321ea5ad50499685c27ba41066319ec969005c98ba67523015b2ea615cc841b9c8736a4125716da6a1c500dcba6285714095b2e92460c95da9cb836741255966b2d060dc19a6cb8540217672851a2c0dd54cba96581327715a6e8521cc1c98ba67523416532e9a048dd5cba98657132072ea1a545c0c9cb6a985732105b2ea615cc8416bca94812537716e1a8de5041cb6a985732105b2ea615cc841a8cb73694125596a32cde5041a96cb85732105b2a5206cc95dbc948167a3257165aea1c500dc65ba49812375a72ea150c85d4acb89671325594632ea5d0c16a8cb5791304469b2d625d00dcba98756042172e9661d81085cba98765402172ea61d95008556ba987c20145aea61f0148516ba9857c204155aea631c0851cba98756042172e9661d81085cba98765402172ea61d95008576a98cb502415daa722c148517cb6a9085412715daa6c810615c6a987b201471aa61ec14851c6a9857b2041571aa62dc085176a98c5b04215da96632c108576a98cb540215daa632d50085 (by decide +kernel)
def part13_11 : List Key := [(0, 0, 3, 3, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part13_11_ok : ∀ x ∈ part13_11, solved 13 x := by
  intro x hx; rw [part13_11,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨1072,0x8000103022eb1c9b5645000080002d30000800028f0000800024f0000800020f00e2000032c04380000c3,by decide +kernel⟩
  · exact ⟨0,0x31daea560c841,by decide +kernel⟩
  · exact ⟨0,0x1971eae60500d,by decide +kernel⟩
  · exact ⟨0,0x1b16e91c64c21,by decide +kernel⟩
def part13_12 : List Key := [(0, 0, 3, 4, 0), (0, 0, 3, 4, 1), (0, 0, 3, 5, 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part13_12_ok : ∀ x ∈ part13_12, solved 13 x := by
  exact batch_ok _ _ 0xcba98760542172ea5e1941049c76ba95802145c32ea59148616c51b47a9308596f1e9064e01876c4b0a12595e3012da849654bca93781625716dda8524e01cba4179623855c32ea5914861 (by decide +kernel)
def part13_13 : List Key := [(0, 0, 4, 4, 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part13_13_ok : ∀ x ∈ part13_13, solved 13 x := by
  intro x hx; rw [part13_13,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨2,0x5876cb3ad91440002000082c0002000072c0002000062c0002000052c0002000032c0438000087,by decide +kernel⟩
  · exact ⟨0,0x232c51e980e55,by decide +kernel⟩
  · exact ⟨0,0x21f196c528e41,by decide +kernel⟩
  · exact ⟨0,0x21c518316e8e5,by decide +kernel⟩
def part13_14 : List Key := [(0, 1, 1, 0, 1), (0, 1, 1, 0, 2), (0, 1, 1, 0, 3), (0, 1, 1, 0, 4), (0, 1, 1, 0, 5), (0, 1, 1, 0, 6)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part13_14_ok : ∀ x ∈ part13_14, solved 13 x := by
  exact batch_ok _ _ 0xcba98756031272e9661d80c49cba98706532172ea61d94c049cba98756031272e9661d80c49cba98706532172ea61d94c04987a9cb56031261e9672d80c4987acb906532161eb2e594c0496cba598321477166da28c91c1c98ba576240366d8cb22851d5a8cb7456931261c2b2e594c49587cba9624036b21d15ac64c9c9ba78653421715a6ea11c8c1c63ba985721459f2ea610c855 (by decide +kernel)
def part13_15 : List Key := [(0, 1, 1, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part13_15_ok : ∀ x ∈ part13_15, solved 13 x := by
  intro x hx; rw [part13_15,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x22972d9e4900d,by decide +kernel⟩
  · exact ⟨0,0x161f2ea500c99,by decide +kernel⟩
  · exact ⟨3,0x750928dcb4a65d428a372d259a976cb548321400c800caa757209acb864d55c82a72e1935a976cb548321400c800caa7750928dcb4a65d428a372d259a976cb548321400c800caa700c0000084c06a80001070786a9dcb12541e1a6b72c495a976cb548321400c800caa7078acb216d9541e2af085b655cb76a9548321400c800cb2f0789cb216da541e26f085b695cb76a9548321400c800cb2fa976cb5483214030000caa701dc000084c0b18000147000080001cf05b0000032c17700000c3,by decide +kernel⟩
  · exact ⟨0,0x1eb2e2594d085,by decide +kernel⟩
def part13_16 : List Key := [(0, 1, 1, 1, 2), (0, 1, 1, 1, 3), (0, 1, 1, 1, 4), (0, 1, 1, 1, 5), (0, 1, 1, 2, 2), (0, 1, 1, 2, 3), (0, 1, 1, 2, 4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part13_16_ok : ∀ x ∈ part13_16, solved 13 x := by
  exact batch_ok _ _ 0xcba95876013272e9a25c1448dc87ba90653216172ea5c40c9958c7b36a1429715ae290249cdcba6283714955b2e9166048dd8acb9457321661d698b2e45018a9cb7056412632a515ec0c99cba95876013272e9e561804c9cb7a9806532172ea6159c40c9c673b25a941872e9e561804c9cb7a9806532172ea6159c40c9c673a259b4186629d972c04c9987cba0653215b2a5162c48ddc7ba93658421716e5e101a88dc98ba76432155a72e9e10c855 (by decide +kernel)
def part13_17 : List Key := [(0, 1, 1, 3, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part13_17_ok : ∀ x ∈ part13_17, solved 13 x := by
  intro x hx; rw [part13_17,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨801,0x987cb5ad62140002000093c0002000083c0002000073c0002000051c03880000c300002000032c00b8000087,by decide +kernel⟩
  · exact ⟨0,0x272d8a29c5015,by decide +kernel⟩
  · exact ⟨0,0x2631d6d8a9005,by decide +kernel⟩
  · exact ⟨0,0x26189c716e901,by decide +kernel⟩
def part13_18 : List Key := [(0, 1, 2, 0, 2), (0, 1, 2, 0, 3), (0, 1, 2, 0, 4), (0, 1, 2, 0, 5), (0, 1, 2, 1, 0), (0, 1, 2, 1, 1), (0, 1, 2, 1, 2), (0, 1, 2, 1, 3), (0, 1, 2, 1, 4), (0, 1, 2, 2, 0), (0, 1, 2, 2, 1), (0, 1, 2, 2, 2), (0, 1, 2, 2, 3), (0, 1, 2, 3, 0), (0, 1, 2, 3, 1), (0, 1, 2, 3, 2), (0, 1, 2, 4, 0), (0, 1, 2, 4, 1), (0, 1, 2, 5, 0), (0, 1, 3, 0, 3), (0, 1, 3, 0, 4), (0, 1, 3, 1, 0), (0, 1, 3, 1, 1), (0, 1, 3, 1, 2), (0, 1, 3, 1, 3), (0, 1, 3, 2, 0), (0, 1, 3, 2, 1), (0, 1, 3, 2, 2), (0, 1, 3, 3, 0), (0, 1, 3, 3, 1), (0, 1, 3, 4, 0), (0, 1, 4, 1, 0)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part13_18_ok : ∀ x ∈ part13_18, solved 13 x := by
  exact batch_ok _ _ 0x54cb90a8723661daa72d450c1876cb95a413061db2e56904c16851c47ba3095a315ec528e41c87ba96502146032ea5d18855cb5a938047265a1ed4532a4c15bac4807239671ae8e25c10555bca9384172671612dea5880dcba5184723966f150629c8e59c85762ab40395a1eb24c16c516cba389704156972d201c8e59c5b4a1897326716ae25d80d09c87b456a12396af161e508c195acb938417265a1f296e5040d587cba69324061172e9c0c9a59c5ba48037265a30dee5690055cb9380724a6572ea1e58840d9bca84573216716e629d810c9c875ba694230716e9201c9a4d9acb845732165a1d72ea4c051587cba6942305721ca5ace9019cba587431267166102e9cc99c87ba96532146132e95c188e5cba90875632172e9625d80c49c87ba965321072ea61d588c05cb5a94807623721d6daa4c051c875ba694230721dae96500c5cba98765042172e9e42159085cb7a9865021472ea6015d18856c51b47a930862f1e825590858c7ba964021562ea7015d18855bca9378142671ed5a8524e01cb7a9865021472ea6015d1885ca5983704b2659eb1652c4e019cb7286a1405725d8a2e85015c5b4a179832671691e6da0c09ca951b472386572a4de2c8519a5cb4179382659eb166d04e015a9cb48703266b1505e6c8e199c5ba470382659f256ce01285cb7a986532105f2ea6194c841b9c8537a4126715ee69018a0dc76b45a912385f2e915a448e1a9cb8375412659ea5472e10c1598cb4a7032666972de108c19c9ba837564217151eea61808dc98ba753214672e60dd6899055cba9768102372ea255d804c9cb7a956812305f2ea55a048c18bca94573216716e1e8d89241cba837260495632e9165c0c99a8cb5379412659d6b2e0e45015a9cb78423065f2a515ac48e18cba9765342171662e9d810c9c97ba86432155e72ea190c8558acb5974312659ea32d5064c1576cba98423052972e1e4c189cba98765032172e9661d80c49cb7a986532105f2ea6194c841cba98765032172e9661d80c49cb7a986532105f2ea6194c84157cb62a3984059e8d672e10055a9cb78624035e632e994c8419cba576841237166de29810c9c57ba96842305ee6131a848d5 (by decide +kernel)
def part13_19 : List Key := [(0, 1, 4, 1, 1), (0, 1, 4, 1, 2), (0, 1, 4, 2, 0), (0, 1, 4, 2, 1), (0, 1, 4, 3, 0), (0, 1, 5, 1, 0), (0, 1, 5, 1, 1), (0, 1, 5, 2, 0), (0, 1, 6, 1, 0), (0, 2, 2, 0, 2), (0, 2, 2, 0, 3), (0, 2, 2, 0, 4), (0, 2, 2, 1, 1), (0, 2, 2, 1, 2), (0, 2, 2, 1, 3), (0, 2, 2, 2, 2), (0, 2, 3, 0, 3), (0, 2, 3, 1, 1), (0, 2, 3, 1, 2), (0, 2, 3, 2, 0), (0, 2, 3, 2, 1), (0, 2, 3, 3, 0), (0, 2, 4, 1, 1), (0, 2, 4, 2, 0), (0, 3, 3, 1, 1), (1, 1, 1, 1, 1), (1, 1, 1, 1, 2), (1, 1, 1, 1, 3), (1, 1, 1, 1, 4), (1, 1, 1, 2, 2), (1, 1, 1, 2, 3), (1, 1, 2, 2, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part13_19_ok : ∀ x ∈ part13_19, solved 13 x := by
  exact batch_ok _ _ 0xca59b38674217169ae61d0c49cb85a974321662f16a5d0c8596958c37b142a62715adca90055cb7293814a65d72d1aa448e1c958b376a4217165da2d28c85cba59874321671660ddaca9055783c26ba41972ea1e58540c9cb8a95610327572ea59e040c9c783b25a9416715adc8e28525cba7253814965f2e9166048d958cba37694216a5632dc580c95a9cb87432165e972e250c8598c5b9a7634217161ee9924c85c59ba87432166316ea59d0c85cab392784615595eeb26010c96a957c8b42307195ea6e0900d6540c3ab982759693242e09cd6a94058c327b61eb0e6d8145165c4a0b98237596b2e50209cd87ca93b6041561eace7181451695872c4ba305965322e9c80d6cb598a72304651972e00c9e9b6c4519a3827596f26a1c0d096985ba7c32406f19662908c1db6c5419a3827715ae521e80c9c65b39a821475b2e8e560851dc9a382674b155972a6e1c10c96985cb7a42305972d24209e8dc6b4519a8723715aa6e1c10c9c98b467a12356f15a629c900d6c5ba4908723661db0ee940516985cb7a42304e61f2da901456857c2ab943059632ad01ca4d6a9c45b8032769b2d16600c9dc893726b4a15597262cdc92816cb9382704a565b2d16a00c9d9bca84673215716e5aa1c10c9c87b46a91235632e919e448d59acb84673215596a72e1c10c9659cb4a8032765972d2a00c9d0cba9876352172e9a421d4c49cb8a90763215632ea41d8c8558bca946723157161adea4c811cba5689724036315ae9e508c18acb94672315596b226dc10c9658cba794230632a519ec48d56ba987c514305aeb261d450c16ba9875c41305aea61d7104c17651a49c8b035daa722d4500d76a9815c4b305daa605712cc1b76a985c30145da96632cc05176a98b3c50416ddaa63140c51c6a987b5143071aae61d450c1c6a9875b413071aa61d6d04c15c40b39a872661da716e9040d59840c7b326a61da72d68c501c95872b6403a61da6f294500d8769c15b4a3061da7056d28c1c540b39a872671652e029c98dc984057b326a71da6056d28c1a8769cb5304161d9726e8c0518cb769a3041572a1da6cc1055c5b490a872367166ea101c98dc7698a3b50416b1da62d40c51 (by decide +kernel)
def part13_20 : List Key := [(1, 1, 2, 2, 2), (1, 1, 2, 3, 1), (1, 2, 2, 1, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part13_20_ok : ∀ x ∈ part13_20, solved 13 x := by
  exact batch_ok _ _ 0xac5b9478321659e696312c8c1598c47ba12366572d1e2848d956c4b18a932761d6f105a80e55ba61c482397596e8e270851dca59638b412761e9726c58c11587c46ba12396172d19e848e5 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma full13 : ∀ x ∈ reps 13, solved 13 x := by
  have eq : reps 13 = part13_0 ++ part13_1 ++ part13_2 ++ part13_3 ++ part13_4 ++ part13_5 ++ part13_6 ++ part13_7 ++ part13_8 ++ part13_9 ++ part13_10 ++ part13_11 ++ part13_12 ++ part13_13 ++ part13_14 ++ part13_15 ++ part13_16 ++ part13_17 ++ part13_18 ++ part13_19 ++ part13_20 := by decide +kernel
  rw [eq]
  intro x hx
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact part13_0_ok _ h
  · exact part13_1_ok _ h
  · exact part13_2_ok _ h
  · exact part13_3_ok _ h
  · exact part13_4_ok _ h
  · exact part13_5_ok _ h
  · exact part13_6_ok _ h
  · exact part13_7_ok _ h
  · exact part13_8_ok _ h
  · exact part13_9_ok _ h
  · exact part13_10_ok _ h
  · exact part13_11_ok _ h
  · exact part13_12_ok _ h
  · exact part13_13_ok _ h
  · exact part13_14_ok _ h
  · exact part13_15_ok _ h
  · exact part13_16_ok _ h
  · exact part13_17_ok _ h
  · exact part13_18_ok _ h
  · exact part13_19_ok _ h
  · exact part13_20_ok _ h
def table : ℕ := 0x68c185a12d322580000688960000000000000000000000000000000000000000001a10e068cb00001086b000000853b00000216ac350d800000000000000000000000000000000130658000000000604ec0000000002a31a0000000000000000000000000000000000000000001a0658000000000606acb886800000000000000000000000000000000000000000000000000000000000002d41600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c88b000000654b000000000220ce088bb00000198ac44cd800000000000000000000000000005852c0000000000000000001405d800004631a000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088b18620ed421d8000000000000000000000008887600000000000000000000000000000000000000588acc686800000000000002205d800000000000000000000000000000000000000000031316000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000c852c000000000000009c23540cd800000000000000000000000000000000000000000000000000000000000004cc16000000000000000000000000000000000000000000000000000000000a3235310d8000000001084ec0000000000000000000000000000000000000000000000050b160000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002223c00000000000000045cb000000000000000463b8c238232ac468d80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000141cb0000000000000000000000000000198868000070156000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001423b000000000216868000000000000000000000008c156000000000000000000000002328618c2b0000000001c21580000000000000232158000000000000000000000000000000000c68580000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000221cb000000000000000000000000d4234000000000702360000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000068c16000000000000000000000000000000000000000000000003888d0000000001a10d8000000001086ac000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000001c2858000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002223b000011323400000000000000000000000000008c23600000000000000000000000000004688d00000c88ac000000000000000000220cd80000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000088b16000000000000000000000000000000000000000000000000000000000000023285800000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011a230000028c1b00000e206c000000000000011a06c000000000000000000000000000000000a322c00000000000000000000000000000000000000000000000000000000000000000000000e222c0000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000011a22c000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000
def num (r : Fin 10 → Bool) : ℕ := (if r 0 then 1 else 0) + (if r 1 then 2 else 0) + (if r 2 then 4 else 0) + (if r 3 then 8 else 0) + (if r 4 then 16 else 0) + (if r 5 then 32 else 0) + (if r 6 then 64 else 0) + (if r 7 then 128 else 0) + (if r 8 then 256 else 0) + (if r 9 then 512 else 0)
def incidence (r : Fin 10 → Bool) (i j : Fin 5) := if i = j then false else r (pairBit i j)
def kind (r : Fin 10 → Bool) := Fin.ofNat 14 ((table >>> (19*num r)) % 16)
def perm (r : Fin 10 → Bool) (i : Fin 5) := Fin.ofNat 5 ((table >>> (19*num r+4+3*i.val)) % 8)
def classified (r : Fin 10 → Bool) := decide (
  (∑ i : Fin 5, (univ.filter (fun j => incidence r i j = true)).card) ≥ 10 →
  (∀ i j k, incidence r i j = true → incidence r j k = true → incidence r i k = false) →
  (kind r = 11 ∨ kind r = 12 ∨ kind r = 13) ∧
  Function.Injective (perm r) ∧ ∀ i j, core (kind r) i j = incidence r (perm r i) (perm r j))
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
lemma classify (r : Fin 10 → Bool) : classified r = true := by
  have h : ∀ a b c d e f g h i j : Bool, classified ![a,b,c,d,e,f,g,h,i,j] = true := by decide +kernel
  have eq : r = ![r 0,r 1,r 2,r 3,r 4,r 5,r 6,r 7,r 8,r 9] := by funext i; fin_cases i <;> rfl
  exact eq.symm ▸ h (r 0) (r 1) (r 2) (r 3) (r 4) (r 5) (r 6) (r 7) (r 8) (r 9)

noncomputable def tags (C : G) (p : Fin 5 ↪ V) : Fin 10 → Bool := ![decide (C.Adj (p 0) (p 1)),decide (C.Adj (p 0) (p 2)),decide (C.Adj (p 0) (p 3)),decide (C.Adj (p 0) (p 4)),decide (C.Adj (p 1) (p 2)),decide (C.Adj (p 1) (p 3)),decide (C.Adj (p 1) (p 4)),decide (C.Adj (p 2) (p 3)),decide (C.Adj (p 2) (p 4)),decide (C.Adj (p 3) (p 4))]
lemma tags_ok (C : G) (p : Fin 5 ↪ V) (i j : Fin 5) : incidence (tags C p) i j = true ↔ C.Adj (p i) (p j) := by
  fin_cases i <;> fin_cases j
  · simp [incidence]
  · exact (decide_eq_true_iff (p:=C.Adj (p 0) (p 1)))
  · exact (decide_eq_true_iff (p:=C.Adj (p 0) (p 2)))
  · exact (decide_eq_true_iff (p:=C.Adj (p 0) (p 3)))
  · exact (decide_eq_true_iff (p:=C.Adj (p 0) (p 4)))
  · exact (decide_eq_true_iff (p:=C.Adj (p 0) (p 1))).trans (C.adj_comm _ _)
  · simp [incidence]
  · exact (decide_eq_true_iff (p:=C.Adj (p 1) (p 2)))
  · exact (decide_eq_true_iff (p:=C.Adj (p 1) (p 3)))
  · exact (decide_eq_true_iff (p:=C.Adj (p 1) (p 4)))
  · exact (decide_eq_true_iff (p:=C.Adj (p 0) (p 2))).trans (C.adj_comm _ _)
  · exact (decide_eq_true_iff (p:=C.Adj (p 1) (p 2))).trans (C.adj_comm _ _)
  · simp [incidence]
  · exact (decide_eq_true_iff (p:=C.Adj (p 2) (p 3)))
  · exact (decide_eq_true_iff (p:=C.Adj (p 2) (p 4)))
  · exact (decide_eq_true_iff (p:=C.Adj (p 0) (p 3))).trans (C.adj_comm _ _)
  · exact (decide_eq_true_iff (p:=C.Adj (p 1) (p 3))).trans (C.adj_comm _ _)
  · exact (decide_eq_true_iff (p:=C.Adj (p 2) (p 3))).trans (C.adj_comm _ _)
  · simp [incidence]
  · exact (decide_eq_true_iff (p:=C.Adj (p 3) (p 4)))
  · exact (decide_eq_true_iff (p:=C.Adj (p 0) (p 4))).trans (C.adj_comm _ _)
  · exact (decide_eq_true_iff (p:=C.Adj (p 1) (p 4))).trans (C.adj_comm _ _)
  · exact (decide_eq_true_iff (p:=C.Adj (p 2) (p 4))).trans (C.adj_comm _ _)
  · exact (decide_eq_true_iff (p:=C.Adj (p 3) (p 4))).trans (C.adj_comm _ _)
  · simp [incidence]


def branch (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
set_option maxHeartbeats 18000000 in
set_option maxRecDepth 40000 in
theorem indexedOutside :
  let branch (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (a : Fin 23) : Prop :=
      ∃ b∈T, ∃ c∈T, b≠c ∧ C.Adj a b ∧ C.Adj a c
  let pairBit (i j : Fin 5) : Fin 10 :=
    Fin.ofNat 10 (if (min i j).val=0 then (max i j).val-1 else if (min i j).val=1 then (max i j).val+2 else if (min i j).val=2 then (max i j).val+4 else 9)
  let code (e : Fin 14) : Nat := ![0,1,3,7,15,20,21,28,29,54,58,62,126,220] e
  let core (e : Fin 14) (i j : Fin 5) : Bool :=
    if i=j then false else (code e).testBit (pairBit i j).val
  let need (e:Fin 14):Fin 5→Nat:=![![2,2,2,2,2],![1,1,2,2,2],![0,1,1,2,2],![0,1,1,1,2],![0,1,1,1,1],![1,1,1,1,2],![0,0,1,1,2],![0,1,1,1,1],![0,0,1,1,1],![0,0,0,0,2],![0,0,0,1,1],![0,0,0,0,1],![0,0,0,0,0],![0,0,0,0,0]] e
  let eligible (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) : Prop :=
    a.val+b.val+c.val+d.val+f.val+2*q.val≤8 ∧ need e 0≤a.val ∧ need e 1≤b.val ∧ need e 2≤c.val ∧ need e 3≤d.val ∧ need e 4≤f.val
  let edge (e : Fin 14) (a b c d f : Fin 9) (q:Fin 5) (i j : Fin 13) : Bool :=
    if i=j then false else
    let u := (min i j).val
    let v := (max i j).val
    if v<5 then core e (Fin.ofNat 5 u) (Fin.ofNat 5 v)
    else if u=0 then decide (v<5+a.val)
    else if u=1 then decide (5+a.val≤v ∧ v<5+a.val+b.val)
    else if u=2 then decide (5+a.val+b.val≤v ∧ v<5+a.val+b.val+c.val)
    else if u=3 then decide (5+a.val+b.val+c.val≤v ∧ v<5+a.val+b.val+c.val+d.val)
    else if u=4 then decide (5+a.val+b.val+c.val+d.val≤v ∧ v<5+a.val+b.val+c.val+d.val+f.val)
    else
      let s := 5+a.val+b.val+c.val+d.val+f.val
      decide (s≤u ∧ v<s+2*q.val ∧ (u-s)/2=(v-s)/2)
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  ∀ (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (hT : T.card=13)
    (x : Fin 5 ↪ Fin 23) (hx : ∀ i, x i∈T ∧ branch C T (x i))
    (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w)
    (e : Fin 14) (hc : ∀ i j : Fin 5, core e i j=true ↔ C.Adj (x i) (x j)), let B := univ.image x
    let U := T\B
    let L := fun i : Fin 5 => U.filter (C.Adj (x i))
    ∃ a b c d f : Fin 9, a.val=(L 0).card ∧ b.val=(L 1).card ∧ c.val=(L 2).card ∧ d.val=(L 3).card ∧ f.val=(L 4).card ∧
        ∃ q:Fin 5, eligible e a b c d f q ∧ q.val=(8-a.val-b.val-c.val-d.val-f.val)/2 ∧
        ∃ g : Fin 13 ↪ Fin 23, (∀ i, g i ∈ T) ∧ (∀ i j : Fin 13, i.val < 5 → i < j → edge e a b c d f q i j = true → C.Adj (g i) (g j)) ∧ ∀ i j, C.Adj (g i) (g j) → edge e a b c d f q i j=true := by
  intro branch pairBit code core need eligible edge
  letI inst_eligible (e:Fin 14) (a b c d f:Fin 9) (q:Fin 5):Decidable (eligible e a b c d f q):=by unfold eligible;infer_instance
  have partition : ∀ (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23))
      (x : Fin 5 ↪ Fin 23)
      (hx : ∀ i, x i∈T)
      (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w), let B := univ.image x
      let U := T\B
      let L := fun i : Fin 5 => U.filter (C.Adj (x i))
      let R := U\(L 0∪L 1∪L 2∪L 3∪L 4)
      (∀ i j, i≠j → Disjoint (L i) (L j)) ∧
      (∀ w∈L 0∪L 1∪L 2∪L 3∪L 4, ∀ v∈U, ¬C.Adj w v) ∧
      (∀ w∈R, ∀ i, ¬C.Adj (x i) w) ∧
      (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) := @packed_partition
  have indexed (C : SimpleGraph (Fin 23)) (T : Finset (Fin 23)) (hT : T.card=13)
      (x : Fin 5 ↪ Fin 23) (hx : ∀ i, x i∈T ∧ branch C T (x i))
      (hn : ∀ w∈T, (∀ i, w≠x i) → ¬branch C T w)
      (e : Fin 14) (hc : ∀ i j : Fin 5, core e i j=true ↔ C.Adj (x i) (x j)) :
      let B := univ.image x
      let U := T\B
      let L := fun i : Fin 5 => U.filter (C.Adj (x i))
      ∃ a b c d f : Fin 9, a.val=(L 0).card ∧ b.val=(L 1).card ∧ c.val=(L 2).card ∧ d.val=(L 3).card ∧ f.val=(L 4).card ∧
          ∃ q:Fin 5, eligible e a b c d f q ∧ q.val=(8-a.val-b.val-c.val-d.val-f.val)/2 ∧
          ∃ g : Fin 13 ↪ Fin 23, (∀ i, g i ∈ T) ∧ (∀ i j : Fin 13, i.val < 5 → i < j → edge e a b c d f q i j = true → C.Adj (g i) (g j)) ∧ ∀ i j, C.Adj (g i) (g j) → edge e a b c d f q i j=true := by
    classical
    dsimp
    let B := univ.image x
    let U := T\B
    let L := fun i : Fin 5 => U.filter (C.Adj (x i))
    let V := L 0∪L 1∪L 2∪L 3∪L 4
    let R := U\V
    obtain ⟨hdis,hleaf,hres,hm⟩ := partition C T x (fun i=>(hx i).1) hn
    change (∀ i j, i≠j → Disjoint (L i) (L j)) at hdis
    change (∀ w∈V,∀ v∈U, ¬ C.Adj w v) at hleaf
    change (∀ w∈R, ∀ i, ¬ C.Adj (x i) w) at hres
    change (∀ w y z, w∈R → y∈R → z∈R → C.Adj w y → C.Adj w z → y=z) at hm
    have hB : B.card=5 := by simp [B,card_image_of_injective _ x.injective]
    have hBT : B⊆T := by
      intro u hu
      obtain ⟨i,_,rfl⟩:=mem_image.mp hu
      exact (hx i).1
    have hU : U.card=8 := by rw [card_sdiff_of_subset hBT,hB,hT]
    have hLU (i : Fin 5) : L i⊆U := filter_subset _ _
    have hVU : V⊆U := union_subset (union_subset (union_subset (union_subset (hLU 0) (hLU 1)) (hLU 2)) (hLU 3)) (hLU 4)
    have hV : V.card=(L 0).card+(L 1).card+(L 2).card+(L 3).card+(L 4).card := by
      rw [card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdis 0 4 (by decide),hdis 1 4 (by decide)⟩,hdis 2 4 (by decide)⟩,hdis 3 4 (by decide)⟩),
        card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨Finset.disjoint_union_left.mpr ⟨hdis 0 3 (by decide),hdis 1 3 (by decide)⟩,hdis 2 3 (by decide)⟩),
        card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hdis 0 2 (by decide),hdis 1 2 (by decide)⟩),
        card_union_of_disjoint (hdis 0 1 (by decide))]
    have hR : R.card=8-V.card := by rw [card_sdiff_of_subset hVU,hU]
    have hsum : (L 0).card+(L 1).card+(L 2).card+(L 3).card+(L 4).card ≤ 8 := by
      have h:=card_le_card hVU
      omega
    let a : Fin 9 := ⟨(L 0).card,by omega⟩
    let b : Fin 9 := ⟨(L 1).card,by omega⟩
    let c : Fin 9 := ⟨(L 2).card,by omega⟩
    let d : Fin 9 := ⟨(L 3).card,by omega⟩
    let f : Fin 9 := ⟨(L 4).card,by omega⟩
    have hdeg (i : Fin 5) :
        2 ≤ (L i).card+((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card := by
      let D := (univ : Finset (Fin 5)).filter (fun j=>core e i j=true)
      have hsub : T.filter (C.Adj (x i))⊆L i∪D.image x := by
        intro u hu
        obtain ⟨huT,ha⟩:=mem_filter.mp hu
        by_cases h : u∈B
        · obtain ⟨j,_,rfl⟩:=mem_image.mp h
          exact mem_union_right _ (mem_image.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(hc i j).mpr ha⟩,rfl⟩)
        · exact mem_union_left _ (mem_filter.mpr ⟨mem_sdiff.mpr ⟨huT,h⟩,ha⟩)
      obtain ⟨v,hv,w,hw,hn,hiav,hiaw⟩:=(hx i).2
      have hpair : ({v,w}:Finset (Fin 23))⊆T.filter (C.Adj (x i)) := by
        intro y hy
        simp only [mem_insert,mem_singleton] at hy
        rcases hy with rfl|rfl
        · exact mem_filter.mpr ⟨hv,hiav⟩
        · exact mem_filter.mpr ⟨hw,hiaw⟩
      have h2:=card_le_card hpair
      rw [card_insert_of_notMem (by simp [hn]),card_singleton] at h2
      have h3:=card_le_card hsub
      have h4:=card_union_le (L i) (D.image x)
      rw [card_image_of_injective _ x.injective] at h4
      exact h2.trans (h3.trans h4)
    have hcard : ∀ (e : Fin 14) (i : Fin 5) (n : Fin 9),
        2≤n.val+((univ : Finset (Fin 5)).filter (fun j=>core e i j=true)).card →
        need e i≤n.val := by decide
    obtain ⟨r,Q,hrn,hr,hQ,hord⟩:=OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1.packed_exact_pair_order C R hm
    have hrl:r.length=R.card:=by rw [←List.toFinset_card_of_nodup hrn,hr]
    let q:Fin 5:=⟨(8-a.val-b.val-c.val-d.val-f.val)/2,by omega⟩
    have hqQ:Q≤q.val:=by
      change Q≤(8-a.val-b.val-c.val-d.val-f.val)/2
      dsimp [a,b,c,d,f]
      omega
    have hel:eligible e a b c d f q := by
      refine ⟨?_,hcard e 0 a (hdeg 0),hcard e 1 b (hdeg 1),hcard e 2 c (hdeg 2),hcard e 3 d (hdeg 3),hcard e 4 f (hdeg 4)⟩
      change a.val+b.val+c.val+d.val+f.val+2*((8-a.val-b.val-c.val-d.val-f.val)/2)≤8
      dsimp [a,b,c,d,f]
      omega
    have hrmem (u : Fin 23) : u∈r ↔ u∈R := by rw [←hr,List.mem_toFinset]
    have hbmem (u : Fin 23) : u∈B ↔ ∃ i : Fin 5, x i=u := by simp [B]
    have hUB (u : Fin 23) (hu : u∈U) : u∉B := (mem_sdiff.mp hu).2
    have hLR (i : Fin 5) (u : Fin 23) (hu : u∈L i) : u∉R := by
      intro h
      apply (mem_sdiff.mp h).2
      fin_cases i
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ hu)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ hu)))
      · exact mem_union_left _ (mem_union_left _ (mem_union_right _ hu))
      · exact mem_union_left _ (mem_union_right _ hu)
      · exact mem_union_right _ hu
    let p := [x 0,x 1,x 2,x 3,x 4]
    let p0 := p++(L 0).toList
    let p1 := p0++(L 1).toList
    let p2 := p1++(L 2).toList
    let p3 := p2++(L 3).toList
    let p4 := p3++(L 4).toList
    let l := p4++r
    have hp : p.length=5 := rfl
    have hp0 : p0.length=5+a.val := by simp [p0,hp,a]
    have hp1 : p1.length=5+a.val+b.val := by simp [p1,hp0,b]
    have hp2 : p2.length=5+a.val+b.val+c.val := by simp [p2,hp1,c]
    have hp3 : p3.length=5+a.val+b.val+c.val+d.val := by simp [p3,hp2,d]
    have hp4 : p4.length=5+a.val+b.val+c.val+d.val+f.val := by simp [p4,hp3,f]
    have hl : l.length=13 := by
      simp only [l,List.length_append,hp4,hrl,hR,hV,a,b,c,d,f]
      omega
    have hpn : p.Nodup := by
      simp [p,x.injective.ne (show (0:Fin 5)≠1 by decide),
        x.injective.ne (show (0:Fin 5)≠2 by decide),x.injective.ne (show (1:Fin 5)≠2 by decide),x.injective.ne (show (0:Fin 5)≠3 by decide),x.injective.ne (show (1:Fin 5)≠3 by decide),x.injective.ne (show (2:Fin 5)≠3 by decide),x.injective.ne (show (0:Fin 5)≠4 by decide),x.injective.ne (show (1:Fin 5)≠4 by decide),x.injective.ne (show (2:Fin 5)≠4 by decide),x.injective.ne (show (3:Fin 5)≠4 by decide)]
    have hpmem (u : Fin 23) (hu : u∈p) : u∈B := by
      simp only [p,List.mem_cons,List.not_mem_nil,or_false] at hu
      rcases hu with rfl|rfl|rfl|rfl|rfl <;> exact mem_image.mpr ⟨_,mem_univ _,rfl⟩
    have pL (i : Fin 5) (u : Fin 23) (hu : u∈p) (v : Fin 23) (hv : v∈(L i).toList) : u≠v := by
      intro h
      exact hUB v (hLU i (mem_toList.mp hv)) (h ▸ hpmem u hu)
    have LL (i j : Fin 5) (hne : i≠j) (u : Fin 23) (hu : u∈(L i).toList)
        (v : Fin 23) (hv : v∈(L j).toList) : u≠v := by
      intro h
      exact Finset.disjoint_left.mp (hdis i j hne) (mem_toList.mp hu) (h.symm ▸ mem_toList.mp hv)
    have hp0n : p0.Nodup := List.nodup_append.mpr ⟨hpn,(L 0).nodup_toList,pL 0⟩
    have hp1n : p1.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp0n,(L 1).nodup_toList,?_⟩
      intro u hu v hv
      rcases List.mem_append.mp hu with h|h
      · exact pL 1 u h v hv
      · exact LL 0 1 (by decide) u h v hv
    have hp2n : p2.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp1n,(L 2).nodup_toList,?_⟩
      intro u hu v hv
      rcases List.mem_append.mp hu with h|h
      · rcases List.mem_append.mp h with h|h
        · exact pL 2 u h v hv
        · exact LL 0 2 (by decide) u h v hv
      · exact LL 1 2 (by decide) u h v hv
    have hp3n : p3.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp2n,(L 3).nodup_toList,?_⟩
      intro u hu v hv
      rcases List.mem_append.mp hu with h|h
      · rcases List.mem_append.mp h with h|h
        · rcases List.mem_append.mp h with h|h
          · exact pL 3 u h v hv
          · exact LL 0 3 (by decide) u h v hv
        · exact LL 1 3 (by decide) u h v hv
      · exact LL 2 3 (by decide) u h v hv
    have hp4n : p4.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp3n,(L 4).nodup_toList,?_⟩
      intro u hu v hv
      rcases List.mem_append.mp hu with h|h
      · rcases List.mem_append.mp h with h|h
        · rcases List.mem_append.mp h with h|h
          · rcases List.mem_append.mp h with h|h
            · exact pL 4 u h v hv
            · exact LL 0 4 (by decide) u h v hv
          · exact LL 1 4 (by decide) u h v hv
        · exact LL 2 4 (by decide) u h v hv
      · exact LL 3 4 (by decide) u h v hv
    have hln : l.Nodup := by
      apply List.nodup_append.mpr
      refine ⟨hp4n,hrn,?_⟩
      intro u hu v hv he
      have hvr: v∈R := (hrmem v).mp hv
      subst v
      rcases List.mem_append.mp hu with h|h
      · rcases List.mem_append.mp h with h|h
        · rcases List.mem_append.mp h with h|h
          · rcases List.mem_append.mp h with h|h
            · rcases List.mem_append.mp h with h|h
              · exact hUB u (mem_sdiff.mp hvr).1 (hpmem u h)
              · exact hLR 0 u (mem_toList.mp h) hvr
            · exact hLR 1 u (mem_toList.mp h) hvr
          · exact hLR 2 u (mem_toList.mp h) hvr
        · exact hLR 3 u (mem_toList.mp h) hvr
      · exact hLR 4 u (mem_toList.mp h) hvr
    let g : Fin 13 ↪ Fin 23 := ⟨fun i=>l[i.val]'(by omega),fun i j hh=>Fin.ext (hln.getElem_inj_iff.mp hh)⟩
    have g0 (i : Fin 13) (hi : i.val < 5) : g i=x ⟨i.val,hi⟩ := by
      change l[i.val]'(by omega)=_
      rw [List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_left (show i.val < p1.length by omega),
        List.getElem_append_left (show i.val < p0.length by omega),
        List.getElem_append_left (show i.val < p.length by omega)]
      interval_cases hv : i.val  <;> simp [p,hv]
    have gL0 (i : Fin 13) (h0 : 5 ≤ i.val) (h1 : i.val < 5+a.val) : g i∈L 0 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_left (show i.val < p1.length by omega),
        List.getElem_append_left (show i.val < p0.length by omega),
        List.getElem_append_right (show p.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL1 (i : Fin 13) (h0 : 5+a.val ≤ i.val) (h1 : i.val < 5+a.val+b.val) : g i∈L 1 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_left (show i.val < p1.length by omega),
        List.getElem_append_right (show p0.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL2 (i : Fin 13) (h0 : 5+a.val+b.val ≤ i.val) (h1 : i.val < 5+a.val+b.val+c.val) : g i∈L 2 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_left (show i.val < p2.length by omega),
        List.getElem_append_right (show p1.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL3 (i : Fin 13) (h0 : 5+a.val+b.val+c.val ≤ i.val) (h1 : i.val < 5+a.val+b.val+c.val+d.val) : g i∈L 3 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_left (show i.val < p3.length by omega),
        List.getElem_append_right (show p2.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have gL4 (i : Fin 13) (h0 : 5+a.val+b.val+c.val+d.val ≤ i.val) (h1 : i.val < 5+a.val+b.val+c.val+d.val+f.val) : g i∈L 4 := by
      change l[i.val]'(by omega)∈_
      rw [List.getElem_append_left (show i.val < p4.length by omega),
        List.getElem_append_right (show p3.length ≤ i.val by omega)]
      exact mem_toList.mp (List.getElem_mem _)
    have hsuml : l.length=p4.length+r.length := List.length_append
    have hrl' : r.length=13-(5+a.val+b.val+c.val+d.val+f.val) := by omega
    have gR (i : Fin 13) (h0 : 5+a.val+b.val+c.val+d.val+f.val ≤ i.val) :
        g i=r[i.val-(5+a.val+b.val+c.val+d.val+f.val)]'(by omega) := by
      change l[i.val]'(by omega)=_
      rw [List.getElem_append_right (show p4.length ≤ i.val by omega)]
      congr 1
      omega
    have gRm (i : Fin 13) (h0 : 5+a.val+b.val+c.val+d.val+f.val ≤ i.val) : g i∈R := by
      rw [gR i h0]
      exact (hrmem _).mp (List.getElem_mem _)
    have gU (i : Fin 13) (hi : 5 ≤ i.val) : g i∈U := by
      by_cases h0 : i.val < 5+a.val
      · exact hLU _ (gL0 i hi h0)
      by_cases h1 : i.val < 5+a.val+b.val
      · exact hLU _ (gL1 i (by omega) h1)
      by_cases h2 : i.val < 5+a.val+b.val+c.val
      · exact hLU _ (gL2 i (by omega) h2)
      by_cases h3 : i.val < 5+a.val+b.val+c.val+d.val
      · exact hLU _ (gL3 i (by omega) h3)
      by_cases h4 : i.val < 5+a.val+b.val+c.val+d.val+f.val
      · exact hLU _ (gL4 i (by omega) h4)
      exact (mem_sdiff.mp (gRm i (by omega))).1
    refine ⟨a,b,c,d,f,rfl,rfl,rfl,rfl,rfl,q,hel,rfl,g,?_,?_,?_⟩
    · intro i
      by_cases h : i.val < 5
      · rw [g0 i h]; exact (hx _).1
      · exact (mem_sdiff.mp (gU i (by omega))).1
    · intro i j hi hij h
      have hv : i.val < j.val := hij
      simp only [edge,if_neg (ne_of_lt hij),min_eq_left hij.le,max_eq_right hij.le] at h
      rw [g0 i hi]
      by_cases hj : j.val < 5
      · rw [if_pos hj] at h
        rw [g0 j hj]
        have fi : Fin.ofNat 5 i.val = ⟨i.val,hi⟩ := by apply Fin.ext; exact Nat.mod_eq_of_lt hi
        have fj : Fin.ofNat 5 j.val = ⟨j.val,hj⟩ := by apply Fin.ext; exact Nat.mod_eq_of_lt hj
        rw [fi,fj] at h
        exact (hc _ _).mp h
      rw [if_neg hj] at h
      interval_cases hi' : i.val <;> simp [hi'] at h
      · exact (mem_filter.mp (gL0 j (by omega) h)).2
      · exact (mem_filter.mp (gL1 j h.1 h.2)).2
      · exact (mem_filter.mp (gL2 j h.1 h.2)).2
      · exact (mem_filter.mp (gL3 j h.1 h.2)).2
      · exact (mem_filter.mp (gL4 j h.1 h.2)).2

    have symm : ∀ i j : Fin 13, edge e a b c d f q i j=edge e a b c d f q j i := by
      intro i j
      by_cases h : i=j
      · subst j; rfl
      · simp only [edge,if_neg h,if_neg (Ne.symm h)]
        rw [min_comm j i,max_comm j i]
    suffices hh : ∀ i j : Fin 13, i < j → C.Adj (g i) (g j) → edge e a b c d f q i j=true by
      intro i j hadj
      rcases lt_trichotomy i j with hi|rfl|hj
      · exact hh i j hi hadj
      · exact (hadj.ne rfl).elim
      · rw [symm]
        exact hh j i hj hadj.symm
    intro i j hij ha
    have hv : i.val < j.val := hij
    have hne : i≠j := ne_of_lt hij
    simp only [edge,if_neg hne,min_eq_left (le_of_lt hij),max_eq_right (le_of_lt hij)]
    by_cases hj : j.val < 5
    · rw [if_pos hj]
      have hi : i.val < 5 := by omega
      rw [g0 i hi,g0 j hj] at ha
      have hfi : Fin.ofNat 5 i.val = (⟨i.val,hi⟩ : Fin 5) := by apply Fin.ext; simp [Fin.ofNat,Nat.mod_eq_of_lt hi]
      have hfj : Fin.ofNat 5 j.val = (⟨j.val,hj⟩ : Fin 5) := by apply Fin.ext; simp [Fin.ofNat,Nat.mod_eq_of_lt hj]
      rw [hfi,hfj]
      exact (hc _ _).mpr ha
    rw [if_neg hj]
    by_cases hi : i.val < 5
    · have had : C.Adj (x ⟨i.val,hi⟩) (g j) := by simpa only [g0 i hi] using ha
      have hLj : g j∈L ⟨i.val,hi⟩ := mem_filter.mpr ⟨gU j (by omega),had⟩
      have f0 (k : Fin 5) (h : g j∈L k) (u : Fin 5) (hu : g j∈L u) : k=u := by
        by_contra hne
        exact Finset.disjoint_left.mp (hdis k u hne) h hu
      by_cases h0 : j.val < 5+a.val
      · have he := f0 _ hLj 0 (gL0 j (by omega) h0)
        have eq0 := congrArg Fin.val he
        change i.val=0 at eq0
        simp [eq0,h0]
      by_cases h1 : j.val < 5+a.val+b.val
      · have he := f0 _ hLj 1 (gL1 j (by omega) h1)
        have eq1 := congrArg Fin.val he
        change i.val=1 at eq1
        simp [eq1,h0,h1]
        omega
      by_cases h2 : j.val < 5+a.val+b.val+c.val
      · have he := f0 _ hLj 2 (gL2 j (by omega) h2)
        have eq2 := congrArg Fin.val he
        change i.val=2 at eq2
        simp [eq2,h0,h1,h2]
        omega
      by_cases h3 : j.val < 5+a.val+b.val+c.val+d.val
      · have he := f0 _ hLj 3 (gL3 j (by omega) h3)
        have eq3 := congrArg Fin.val he
        change i.val=3 at eq3
        simp [eq3,h0,h1,h2,h3]
        omega
      by_cases h4 : j.val < 5+a.val+b.val+c.val+d.val+f.val
      · have he := f0 _ hLj 4 (gL4 j (by omega) h4)
        have eq4 := congrArg Fin.val he
        change i.val=4 at eq4
        simp [eq4,h0,h1,h2,h3,h4]
        omega
      · exact (hres _ (gRm j (by omega)) _ had).elim
    have hji : 5 ≤ j.val := by omega
    have hi3 : 5 ≤ i.val := by omega
    have hiR : 5+a.val+b.val+c.val+d.val+f.val ≤ i.val := by
      by_contra hh
      by_cases h0 : i.val < 5+a.val
      · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (gL0 i hi3 h0))))) _ (gU j hji) ha
      by_cases h1 : i.val < 5+a.val+b.val
      · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (gL1 i (by omega) h1))))) _ (gU j hji) ha
      by_cases h2 : i.val < 5+a.val+b.val+c.val
      · exact hleaf _ (mem_union_left _ (mem_union_left _ (mem_union_right _ (gL2 i (by omega) h2)))) _ (gU j hji) ha
      by_cases h3 : i.val < 5+a.val+b.val+c.val+d.val
      · exact hleaf _ (mem_union_left _ (mem_union_right _ (gL3 i (by omega) h3))) _ (gU j hji) ha
      exact hleaf _ (mem_union_right _ (gL4 i (by omega) (by omega))) _ (gU j hji) ha
    have hjR : 5+a.val+b.val+c.val+d.val+f.val ≤ j.val := by omega
    have ha' := ha
    rw [gR i hiR,gR j hjR] at ha'
    have hpair := (hord _ _ _ _).mp ha' 
    simp [show i.val≠0 by omega,show i.val≠1 by omega,show i.val≠2 by omega,show i.val≠3 by omega,show i.val≠4 by omega,hiR,hjR,hpair.2.2.2]
    omega
  exact @indexed

set_option maxHeartbeats 2500000 in
lemma actual (C : G) (S : Finset V) (sz : S.card = 10) (ind : C.IsIndepSet (S : Set V))
    (ht : C.CliqueFree 3) (ha : ∀ A : Finset V, C.IsIndepSet (A : Set V) → A.card ≤ 10)
    (x : Fin 5 ↪ V) (j : Fin 14) (hx : ∀ i, x i ∈ univ \ S ∧ branch C (univ \ S) (x i))
    (bs : (((univ:Finset V) \ S).filter (branch C (univ \ S))).card = 5)
    (eq : ∀ u v, core j u v = true ↔ C.Adj (x u) (x v))
    (ok : ∀ z ∈ reps j, solved j z) : goal m C := by
  classical
  let T := univ \ S
  let B := T.filter (branch C T)
  let weight (y : Fin 5 ↪ V) (i : Fin 5) := ((T \ B).filter (C.Adj (y i))).card
  let X := univ.filter (fun y : Fin 5 ↪ V => (∀ i, y i ∈ T ∧ branch C T (y i)) ∧
    ∀ u v, core j u v = true ↔ C.Adj (y u) (y v))
  obtain ⟨x,hX,minimal⟩ := exists_min_image X (fun y => value (weight y))
    ⟨x,mem_filter.mpr ⟨mem_univ _,hx,eq⟩⟩
  obtain ⟨hx,eq⟩ := (mem_filter.mp hX).2
  have best (p) (hp : p ∈ moves j) : value (weight x) ≤ value (weight x ∘ p) := by
    obtain ⟨inj,iso⟩ := of_decide_eq_true (List.all_eq_true.mp (moves_ok j) p hp)
    let y := (⟨p,inj⟩ : Fin 5 ↪ Fin 5).trans x
    apply minimal y
    refine mem_filter.mpr ⟨mem_univ _,fun i => hx (p i),fun u v => ?_⟩
    rw [iso u v]; exact eq _ _
  have ts : T.card = 13 := by simp [T,card_sdiff_of_subset (subset_univ S),sz]
  have hb : univ.image x = T.filter (branch C T) := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact mem_filter.mpr (hx i)
    · rw [card_image_of_injective _ x.injective,show (T.filter (branch C T)).card = 5 from bs];decide
  have hn : ∀ w ∈ T, (∀ i, w ≠ x i) → ¬branch C T w := by
    intro w hw d l
    have u : w ∈ univ.image x := hb.symm ▸ mem_filter.mpr ⟨hw,l⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp u
    exact d i rfl
  obtain ⟨a,b,c,d,f,ea,eb,ec,ed,ef,q,hel,hq,g,hg,real,adj⟩ := indexedOutside C T ts x hx hn j eq
  have mem : (a,b,c,d,f) ∈ grid j := packed_mem_grid j a b c d f q hel hq
  have hw : counts (a,b,c,d,f) = weight x := by
    unfold weight B
    rw [← hb]
    funext i; fin_cases i
    · exact ea
    · exact eb
    · exact ec
    · exact ed
    · exact ef
  have ord : ordered j (a,b,c,d,f) = true := by
    unfold ordered
    rw [hw]
    exact List.all_eq_true.mpr fun p hp => decide_eq_true (best p hp)
  obtain ⟨k,w,good⟩ := ok _ (List.mem_filter.mpr ⟨mem,ord⟩) m
  have qe : qMax a b c d f = q := Fin.ext ((Nat.mod_eq_of_lt (by rw [←hq];exact q.isLt)).trans hq.symm)
  change cert m (edge j a b c d f (qMax a b c d f)) k w = true at good
  rw [qe] at good
  exact finish S sz ind ht ha (fun i => (mem_sdiff.mp (hg i)).2) adj real good

end DenseFiveBranch
open DenseFiveBranch SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 3500000 in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H2 := by
  classical
  intro m C
  dsimp only
  intro ht ha _ _ _ _ dense
  obtain ⟨S,⟨sz,ind⟩,bs,small⟩ := dense
  let T : Finset V := univ \ S
  let B := T.filter (fun a => 2 ≤ (T.filter (C.Adj a)).card)
  change B.card = 5 at bs
  let p := B.orderEmbOfFin bs
  let y : Fin 5 ↪ V := p.toEmbedding
  have im : univ.image y = B := by
    apply eq_of_subset_of_card_le
    · intro v hv
      obtain ⟨i,_,rfl⟩ := mem_image.mp hv
      exact orderEmbOfFin_mem B bs i
    · rw [bs,card_image_of_injective _ y.injective];decide
  let r := tags C y
  have card (i) : (univ.filter (fun j => incidence r i j = true)).card = (B.filter (C.Adj (y i))).card := by
    rw [← im, filter_image]
    rw [card_image_of_injective _ y.injective]
    exact congrArg Finset.card (filter_congr (fun j _ => tags_ok C y i j))
  have sp : (∑ i : Fin 5, (univ.filter (fun j => incidence r i j = true)).card) ≥ 10 := by
    simp only [card]
    have eq : (∑ v ∈ B, (B.filter (C.Adj v)).card) = ∑ i : Fin 5, (B.filter (C.Adj (y i))).card := by
      conv_lhs => arg 1; rw [← im]
      exact sum_image y.injective.injOn
    exact eq ▸ small
  have tri (i j k) (a : incidence r i j = true) (b : incidence r j k = true) : incidence r i k = false := by
    apply Bool.eq_false_iff.mpr
    intro l
    have h := (tags_ok C y i k).mp l
    exact C.isIndepSet_neighborSet_of_triangleFree ht (y j) ((tags_ok C y i j).mp a).symm ((tags_ok C y j k).mp b) h.ne h
  obtain ⟨types,inj,adj⟩ := of_decide_eq_true (classify r) sp tri
  let x : Fin 5 ↪ V := (⟨perm r,inj⟩ : Fin 5 ↪ Fin 5).trans y
  have xc (i j) : core (kind r) i j = true ↔ C.Adj (x i) (x j) := by
    rw [adj]; exact tags_ok C y _ _
  have xb (i) : x i ∈ B := orderEmbOfFin_mem B bs (perm r i)
  have be : T.filter (DenseFiveBranch.branch C T) = B := by
    refine Eq.trans ?_ (OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1.branch_count_eq C T)
    ext a
    simp only [mem_filter, DenseFiveBranch.branch]
  have hx (i) : x i ∈ T ∧ DenseFiveBranch.branch C T (x i) := mem_filter.mp (be.symm ▸ xb i)
  apply actual C S sz ind ht ha x (kind r) hx (be ▸ bs) xc
  rcases types with h|h|h
  · rw [h]; exact full11
  · rw [h]; exact full12
  · rw [h]; exact full13

