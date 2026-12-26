import OMAReductions.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1
import Mathlib
-- Credit: @wholien
-- Credit: @kumagi (the parent reduction's indexing argument, strengthened below)
/-! The remaining five-branch cores with at most four edges. Try the exterior
alone, then attach a single vertex of the independent ten-set. In a failed
placement, its allowed neighbours are restricted. Counting these incidences
produces two small attachments or a larger independent set. -/
namespace FiveBranch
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
def allow (k : ℕ) (r : R) := if k < 13 then !r (ix k) else if k = 13 then
  decide (score r 2 + score r 3 + score r 4 ≤ 1) else
  decide (k = 14 ∧ (r 0 = true → score r 1 + score r 2 + score r 3 + score r 4 = 0) ∧
    (2 ≤ score r 1 + score r 2 + score r 3 + score r 4 → ∀ i : Fin 13, 5 ≤ i.val → r i = false))
def eraseEdge (e : E) (a b : Fin 13) : E := fun i j => e i j && !(decide (i=a ∧ j=b ∨ i=b ∧ j=a))
def eraseV (r : R) (a : Fin 13) : R := fun i => r i && decide (i ≠ a)
def cover (m : Fin 4) (k : ℕ) : ℕ → E → R → ℕ → Bool
  | 0, _, _, _ => false
  | n+1, e, r, z => if z%4 = 0 then allow k r else if z%4 ≠ 3 then check m e r (z >>> 2) else
    let a := ix ((z >>> 2)%16)
    let b := ix ((z >>> 6)%16)
    let l := (z >>> 10)%65536
    let u := (z >>> 26)%65536
    cover m k n (eraseEdge e a b) r (z >>> 42) && cover m k n e (eraseV r a) (z >>> (42+l)) && cover m k n e (eraseV r b) (z >>> (42+l+u))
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
        refine ⟨f.outside,f.edges,fun j l => Bool.and_eq_true_iff.mpr ⟨f.row j l,decide_eq_true ?_⟩⟩
        exact fun eq => d (eq ▸ l)
      by_cases ha : C.Adj (g a) s
      · exact ih (drop b (fun hb => C.isIndepSet_neighborSet_of_triangleFree ht s ha.symm hb.symm hab.ne hab)) h.2
      · exact ih (drop a ha) h.1.2
    · refine ih (e:=eraseEdge e a b) (r:=r) ⟨f.outside,?_,f.row⟩ h.1.1
      intro i j l
      simp only [eraseEdge,f.edges _ _ l,Bool.true_and,Bool.not_eq_true',decide_eq_false_iff_not]
      rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
      · exact hab l
      · exact hab l.symm

open OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1
def cert (m : Fin 4) (e : E) (k z : ℕ) :=
  (if k = 14 then decide (∀ i j : Fin 13, 5 ≤ i.val → 5 ≤ j.val → e i j = false) else true) &&
  cover m k 31 e (fun _ => true) z

set_option maxHeartbeats 3500000 in
lemma finish (S : Finset V) (sz : S.card = 10) (ind : C.IsIndepSet (S : Set V))
    (ht : C.CliqueFree 3) (ha : ∀ A : Finset V, C.IsIndepSet (A : Set V) → A.card ≤ 10)
    (out : ∀ i, g i ∉ S) (edges : ∀ i j, C.Adj (g i) (g j) → e i j = true)
    (h : cert m e k w = true) : goal m C := by
  classical
  by_contra no
  obtain ⟨hl, hc⟩ := Bool.and_eq_true_iff.mp h
  have restr (s) (hs : s ∈ S) := restrictRow ht no (g:=g) (s:=s)
    ⟨fun i eq => out i (eq.symm ▸ hs),edges,fun _ _ => rfl⟩ hc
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
  by_cases h13 : k = 13
  · have sum : ∑ s ∈ S, (A 2 s + A 3 s + A 4 s) ≤ ∑ _s ∈ S, (1:ℕ) := by
      apply sum_le_sum
      intro s hs
      obtain ⟨r,hr,f⟩ := restr s hs
      simp only [allow, if_neg hk, if_pos h13, decide_eq_true_eq] at hr
      exact le_trans (Nat.add_le_add (Nat.add_le_add (bound s r f 2) (bound s r f 3)) (bound s r f 4)) hr
    simp only [sum_add_distrib,sm,sum_const,sz,smul_eq_mul,mul_one] at sum
    have p23 := pair 2 3 (by decide)
    have p24 := pair 2 4 (by decide)
    have p34 := pair 3 4 (by decide)
    have := pos 2; have := pos 3; have := pos 4
    omega
  obtain ⟨u,hu⟩ := card_pos.mp (show 0 < S.card by omega)
  obtain ⟨_,hr,_⟩ := restr u hu
  simp only [allow, if_neg hk, if_neg h13, decide_eq_true_eq] at hr
  have tail := of_decide_eq_true (show decide (∀ i j : Fin 13, 5 ≤ i.val → 5 ≤ j.val → e i j = false) = true by simpa only [if_pos hr.1] using hl)
  let U := S.filter (fun s => 2 ≤ A 1 s + A 2 s + A 3 s + A 4 s)
  let L := (univ.filter (fun i : Fin 13 => 5 ≤ i.val)).image g
  have lc : L.card = 8 := by rw [show L = _ from rfl,card_image_of_injective _ g.injective]; decide
  have sep (x) (hx : x ∈ L) (s) (hs : s ∈ U) : ¬ C.Adj x s := by
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
    obtain ⟨r,ok,f⟩ := restr s (mem_filter.mp hs).1
    simp only [allow,if_neg hk,if_neg h13,decide_eq_true_eq] at ok
    have b := (mem_filter.mp hs).2
    have := bound s r f 1; have := bound s r f 2; have := bound s r f 3; have := bound s r f 4
    exact fun a => Bool.noConfusion ((ok.2.2 (by omega) i (mem_filter.mp hi).2).symm.trans (f i a))
  have uc : U.card ≤ 2 := by
    have dj : Disjoint L U := by
      rw [Finset.disjoint_left]
      intro x hx hs
      obtain ⟨i,_,rfl⟩ := mem_image.mp hx
      exact out i (mem_filter.mp hs).1
    have h := ha (L ∪ U) (by
      intro x hx y hy ne ad
      rcases mem_union.mp hx with hx|hx <;> rcases mem_union.mp hy with hy|hy
      · obtain ⟨i,hi,rfl⟩ := mem_image.mp hx
        obtain ⟨j,hj,rfl⟩ := mem_image.mp hy
        exact Bool.noConfusion ((tail i j (mem_filter.mp hi).2 (mem_filter.mp hj).2).symm.trans (edges i j ad))
      · exact sep _ hx _ hy ad
      · exact sep _ hy _ hx ad.symm
      · exact ind (mem_filter.mp hx).1 (mem_filter.mp hy).1 ne ad)
    rw [card_union_of_disjoint dj,lc] at h
    omega
  have sum : ∑ s ∈ S, (A 0 s + A 1 s + A 2 s + A 3 s + A 4 s) ≤
      ∑ s ∈ S, (1 + if 2 ≤ A 1 s + A 2 s + A 3 s + A 4 s then 3 else 0) := by
    apply sum_le_sum
    intro s hs
    obtain ⟨r,ok,f⟩ := restr s hs
    simp only [allow,if_neg hk,if_neg h13,decide_eq_true_eq] at ok
    have b (i) : A i s ≤ 1 := by unfold A; split <;> omega
    have := b 1; have := b 2; have := b 3; have := b 4
    have := bound s r f 1; have := bound s r f 2; have := bound s r f 3; have := bound s r f 4
    by_cases z : C.Adj (g 0) s
    · have := ok.2.1 (f _ z); have := b 0; split <;> omega
    · rw [show A 0 s = 0 by simp [A,z]]; split <;> omega
  simp only [sum_add_distrib,sm,sum_const,smul_eq_mul,sz,mul_one] at sum
  rw [←sum_filter,sum_const,smul_eq_mul] at sum
  change D 0 + D 1 + D 2 + D 3 + D 4 ≤ 10 + U.card * 3 at sum
  have := pos 0; have := pos 1; have := pos 2; have := pos 3; have := pos 4
  have := pair 1 2 (by decide); have := pair 1 3 (by decide); have := pair 1 4 (by decide)
  have := pair 2 3 (by decide); have := pair 2 4 (by decide); have := pair 3 4 (by decide)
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

def part4_0 : List Key := [(0, 1, 1, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part4_0_ok : ∀ x ∈ part4_0, solved 4 x := by
  intro x hx; rw [part4_0,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x1e172ea518c09,by decide +kernel⟩
  · exact ⟨0,0x161f2ea518c09,by decide +kernel⟩
  · exact ⟨1,0x15a1e6b2c10f55687a9cb043d6a5e32d188d4600320032a9d969ef12024f565a7cb48093d72de2a5188d4600320032cbd965ef12028f56597cb480a3d72de2a5188d4600320032cbea5e32d188d4600c00032a9e11eb2e588d4601dc003284d96a2f0dc253565a8cb37094d72de2a5188d4600320032cbd9662f0dc29356598cb370a4d72de2a5188d4600320032cbea5e32d188d4600c00032a9d968ef02125f565a3cb08497d72de2a5188d4600320032cbd964ef02129f56593cb084a7d72de2a5188d4600320032cbea5e32d188d4600c00032a9e11eb2e588d4601dc003284cde2b2e5891460414003273d5ea2f098253557a8cb26094d72de2a5188d4600320032cbd5e62f09829355798cb260a4d72de2a5188d4600320032cbea5e32d188d4600c00032a9dd68af02125b575a2cb08496d72de2a5188d4600320032cbdd64af02129b57592cb084a6d72de2a5188d4600320032cbea5e32d188d4600c00032a9e11eb2e588d4601dc003284d628af01ce5b558a2cb07396d72de2a5188d4600320032cbd624af01ce9b55892cb073a6d72de2a5188d4600320032cbea5e32d188d4600c00032a9d6b0a101cedb55ab284073c6d72de2a5188d4600320032cbd670a101cedb559b284073c6d72de2a5188d4600320032cbea5e32d188d4600c00032a9e11eb2e588d4601dc003284cde2b2e5891460414003273d89eb2e610d460884003262c157acb9843628000800c9475ac284073b6d56aca101cf1b5cb78a9462351800c800cb2f59c284073b6d566ca101cf1b5cb78a9462351800c800cb2fa978cb4623518030000caa7055eb2e610d8a0002003251d628af01ce5b558a2cb07396d72de2a5188d4600320032cbd624af01ce9b55892cb073a6d72de2a5188d4600320032cbea5e32d188d4600c00032a9d6b0a101cedb55ab284073c6d72de2a5188d4600320032cbd670a101cedb559b284073c6d72de2a5188d4600320032cbea5e32d188d4600c00032a9e11eb2e588d4601dc003284c157acb9843628000800c94758a2bc67390d5628b2d9ce435cb78a9462351800c800cb2f5892bc673a0d5624b2d9ce835cb78a9462351800c800cb2fa978cb4623518030000caa754a2bc67390d5528b2d9ce435cb78a9462351800c800cb2f5492bc673a0d5524b2d9ce835cb78a9462351800c800cb2fa978cb4623518030000caa7847acb9623518077000ca13055eb2e610d8a0002003251c11c811c903780956dcb2a15e0295b72ca45a978cb462351800c800caa775a2bc08496d5d68b2c2125b5cb78a9462351800c800cb2f7592bc084a6d5d64b2c2129b5cb78a9462351800c800cb2fa978cb4623518030000caa7847acb9623518077000ca1358a2bc07396d5628b2c1ce5b5cb78a9462351800c800cb2f5892bc073a6d5624b2c1ce9b5cb78a9462351800c800cb2fa978cb4623518030000caa75ac284073b6d56aca101cf1b5cb78a9462351800c800cb2f59c284073b6d566ca101cf1b5cb78a9462351800c800cb2fa978cb4623518030000caa7847acb9623518077000ca13378acb9624518105000c9cf055eb2e610d8a0002003251dd68af1a1243575a2cb68490d72de2a5188d4600320032cbdd64af1a128357592cb684a0d72de2a5188d4600320032cbea5e32d188d4600c00032a9d4e8af1a1243553a2cb68490d72de2a5188d4600320032cbd4e4af1a128355392cb684a0d72de2a5188d4600320032cbea5e32d188d4600c00032a9cde2b2e58914601dc003273c157acb9843628000800c947580976dcb2a356029db72ca4da978cb462351800c800caa775a2bc08496d5d68b2c2125b5cb78a9462351800c800cb2f7592bc084a6d5d64b2c2129b5cb78a9462351800c800cb2fa978cb4623518030000caa7847acb9623518077000ca13580937dcb2a656028df72ca59a978cb462351800c800caa735a2bc08496d4d68b2c2125b5cb78a9462351800c800cb2f3592bc084a6d4d64b2c2129b5cb78a9462351800c800cb2fa978cb4623518030000caa7847acb9623518077000ca13378acb96245180be000c9cf055eb2e610d8a0002003251d81eb2e610d4606aa003240c1f182de0c356879acb043d55a1ea72c10f5a978cb462351800c800caa7760958dcb4a15d8296372d245a978cb462351800c800caa7847acb9623518030000ca13680957dcb3a15a0295f72ce45a978cb462351800c800caa765a3bc08497d5968f2c2125f5cb78a9462351800c800cb2f6593bc084a7d5964f2c2129f5cb78a9462351800c800cb2fa978cb4623518030000caa7847acb9623518077000ca13378acb96245180be000c9cf780956dcb2a15e0295b72ca45a978cb462351800c800caa775a2bc08496d5d68b2c2125b5cb78a9462351800c800cb2f7592bc084a6d5d64b2c2129b5cb78a9462351800c800cb2fa978cb4623518030000caa7847acb9623518077000ca1358a2bc07396d5628b2c1ce5b5cb78a9462351800c800cb2f5892bc073a6d5624b2c1ce9b5cb78a9462351800c800cb2fa978cb4623518030000caa75ac284073b6d56aca101cf1b5cb78a9462351800c800cb2f59c284073b6d566ca101cf1b5cb78a9462351800c800cb2fa978cb4623518030000caa7847acb9623518077000ca13378acb9624518105000c9cf627acb98435181da000c98b055eb2e610d8a0002003251d968ef1e1243565a3cb78490d72de2a5188d4600320032cbd964ef1e128356593cb784a0d72de2a5188d4600320032cbea5e32d188d4600c00032a9c9692f21ce43525a4cb87390d72de2a5188d4600320032cbc9652f21ce8352594cb873a0d72de2a5188d4600320032cbea5e32d188d4600c00032a9d89eb2e610d4601dc003262c157acb9843628000800c947580967dcb3a2560299f72ce49a978cb462351800c800caa765a3bc08497d5968f2c2125f5cb78a9462351800c800cb2f6593bc084a7d5964f2c2129f5cb78a9462351800c800cb2fa978cb4623518030000caa7847acb9623518077000ca13580927dcb3a6560289f72ce59a978cb462351800c800caa725a3bc08497d4968f2c2125f5cb78a9462351800c800cb2f2593bc084a7d4964f2c2129f5cb78a9462351800c800cb2fa978cb4623518030000caa7847acb9623518077000ca13627acb98435180be000c98b055eb2e610d8a0002003251c1dab2e61094606aa003240d5a1e6b2c10f55687a9cb043d6a5e32d188d4600320032a9dd425a372d289750a68dcb4926a5e32d188d4600320032a9e11eb2e588d4600c0003284d60259f72ce89580a67dcb3926a5e32d188d4600320032a9d968ef02125f565a3cb08497d72de2a5188d4600320032cbd964ef02129f56593cb084a7d72de2a5188d4600320032cbea5e32d188d4600c00032a9e11eb2e588d4601dc003284cde2b2e58914602f8003273d5c826b2e19355720a9cb864d6a5e32d188d4600320032a9dd424a372d299750a28dcb4966a5e32d188d4600320032a9e11eb2e588d4600c0003284d60249f72ce99580a27dcb3966a5e32d188d4600320032a9c968ef02125f525a3cb08497d72de2a5188d4600320032cbc964ef02129f52593cb084a7d72de2a5188d4600320032cbea5e32d188d4600c00032a9e11eb2e588d4601dc003284cde2b2e58914602f8003273d89eb2e610d460530003262c157acb9843628000800c947806acb97325182c6800c8c30d5216ee20c42990c6843,by decide +kernel⟩
  · exact ⟨0,0x1ab2de6108d45,by decide +kernel⟩
def part4_1 : List Key := [(0, 1, 1, 1, 2), (0, 1, 1, 1, 3), (0, 1, 1, 1, 4), (0, 1, 1, 1, 5), (0, 1, 1, 2, 1), (0, 1, 1, 2, 2), (0, 1, 1, 2, 3), (0, 1, 1, 2, 4), (0, 1, 1, 3, 1), (0, 1, 1, 3, 2), (0, 1, 1, 3, 3), (0, 1, 1, 4, 1), (0, 1, 1, 4, 2), (0, 1, 1, 5, 1), (0, 1, 2, 1, 1), (0, 1, 2, 1, 2), (0, 1, 2, 1, 3), (0, 1, 2, 1, 4), (0, 1, 2, 2, 1), (0, 1, 2, 2, 2), (0, 1, 2, 2, 3), (0, 1, 2, 3, 1), (0, 1, 2, 3, 2), (0, 1, 2, 4, 1), (0, 1, 3, 1, 1), (0, 1, 3, 1, 2), (0, 1, 3, 1, 3), (0, 1, 3, 2, 1), (0, 1, 3, 2, 2), (0, 1, 3, 3, 1), (0, 1, 4, 1, 1), (0, 1, 4, 1, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part4_1_ok : ∀ x ∈ part4_1, solved 4 x := by
  exact batch_ok _ _ 0x8769acb1534061db26946cd018cb76951a40361da69470ed01cb3a9451827671da62ad14c41c7b698a453016ce60b1e991455bc4a38917265a1ed3146a4c16bac489703516d5b122840e5dac51b48937265a329ed4650c16cb518a403976172d28c5c9a5ba1593c84762716292ce5c981cb815a7432696c6a4f215d1893c51b48a97265a1f0564ee9016cb518a704937259462cc129d1b39a4c857627162ce529c981c1839b75426a44ee93225d5891acb849352765a25f2e914c4168acb794530166a1cb2d18c55cb6a9378450162e9e571184818c7ba964520162ea7151c58817c51b4a6293859eb0652d4e019cb51874026a6972d1c864e1917b462ca59837169d2c9a4e01c1ab4795238646dd8b292560d781593c62b4a59f246ce15281c9851b73026a70624dc96d299b91583ca4762715e52ce28981cba1593874626c660f295d189a9cb8351476259d672e9204c16a9cb784530169660f2c5d1895c6ba479180372e9e560d8481c87ba963520172ea614dc5881371562cb8a94716dce89a1241c3b157a824964c5d8b2d6a2518acb9415376259e2b2d464d016a9cb7518403606a532d5cd899cba385147627161eea518c81c59ba38174626572e8e05d1897ba968c452105eea61b1148417bca986452015eea63118944187a96cb1524061eb25946c9018cb7a951640261ea59470ad01c5b4a126938771ea61ad14841c7ba9864520156ea4f211c4991c62b49a5837661f0558ae9019cb518a7046271a5462c8129d5b26a4c918737166ca1298dc1c5926b81437a54ae9325a05cd1acb946253876619f2e91484198acb76452015aa60f2d1c8555c8ba479160272ea25945c8c1c87ba951630272ea594609cc1281573cb6a94716e0a8dd9241c2b158a634974861cf2d69a516acb9415287361dab2d4649018a9cb7516402586a532d609cd9cba51264873715a2ea51c8c1c29ba516847364b2e945a11cdcba96873521072ea619cd4841cb7a9863520172ea61cd89441c351b726a49872ea619cd4841cb7a986352014d6e932461c9916cba2375498661ab2dcd4841987cba6352014daa532ca1c555cba37261984715e6e98a0d01c25ba376918454b2e8dda4611 (by decide +kernel)
def part4_2 : List Key := [(0, 1, 4, 2, 1), (0, 1, 5, 1, 1), (0, 2, 1, 1, 1), (0, 2, 1, 1, 2), (0, 2, 1, 1, 3), (0, 2, 1, 1, 4), (0, 2, 1, 2, 1), (0, 2, 1, 2, 2), (0, 2, 1, 2, 3), (0, 2, 1, 3, 1), (0, 2, 1, 3, 2), (0, 2, 1, 4, 1), (0, 2, 2, 1, 1), (0, 2, 2, 1, 2), (0, 2, 2, 1, 3), (0, 2, 2, 2, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part4_2_ok : ∀ x ∈ part4_2, solved 4 x := by
  exact batch_ok _ _ 0x8ab493c72651716a1a6d1cc81c87b4a39625162ea4f1d18945869351c72b4a59720ec9e5281c8793b62015a72594608ed29db73982ca4651716e1aa4dd081cba3972864516cde0b2a59145a8cb72394651596632e91cc816a8cb574920368e1cb2e59145cb6a9358470262e9a5f1148418c6ba954710262ea71d1894415c27b4a61938596b0a52dce019cb72864015a68b2d145e4e1975b461ca2983715a92dca60c1c7ab459213865ed5872924a0d962751c83b4a59724ace1d281c9872b63015a7099464ded2a1b97283ca4651716e5a9ca10c1cba7293864516de60f289914529cb83a47651595e72e9208c16a9cb58473024aa60f2d19d457c6ba459280372e9a5e0d4841c86ba953710272ea61cd89441357261cb8a94715ac9e0ea501c3b725a814964dd5872caa2512acb943876515962b2dca4d016a9cb572840348ea532e19d459cba278346517161aea51cc81c89ba27364516632e89cd914576a9b8c453105daa62f114c4176ca98b453015daa6312cd44187695cb4a13061dae571284c18cb769a4530161da7152c68c1 (by decide +kernel)
def part4_3 : List Key := [(0, 2, 2, 2, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part4_3_ok : ∀ x ∈ part4_3, solved 4 x := by
  intro x hx; rw [part4_3,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x19ea4f209056d,by decide +kernel⟩
  · exact ⟨14,0x587a369c024b8000800c903987acb426d514c87b4a3962518000800cb132b2ce5ca1914600020032a3cb87c4a3962518000800cad3272ce9ca191460002003293d61f11ae808e601aa003230ede28f25b4855bc6938a12d576b2ce5ca1914600320032a3ef19caa04f5652b2ce5ca1914600020032a3e32dca8e591460090003282df2e268d1b5452b2ce5ca1914600020032a3c8cb72a3964518000800ca0bb87c4a396251803b800cad37a98cb436d514c87b4a3962518000800cb13232dca8e591460002003282cb87c4a3962518000800cad39cb3a72864518053000ca4f987acb426d514c87b4a3962518000800cb132b2ce5ca1914600020032a3cb87c4a3962518000800cad3272ce9ca191460002003293df2ca28e5914601aa003272d6a711adc0ca206a4003220c687a359bd24c721ed28e5894600320032c4ee1d8716748e9acb397286451800c800ca8fba961c57d3286df24d6887619acb397286451800c800ca8f8cb72a3964518030000ca0bb87a3c95d2166f164de84b5a1acb397286451800c800ca8fbc572a813d694acb3972864518000800ca8f8cb72a3964518024000ca0b6cb51a398472806b000c98797861a5cd24b66b1c9a1076d58cb72a396451800c800ca0b9ac518642db748cb72a3964518000800ca0b6cb51a3984728024000c987b87c4a396251806b000cad3b7861c5ad2396f29c9a0c76558cb72a396451800c800ca0bbca518632d9748cb72a3964518000800ca0b6cb51a3984728024000c9876cb58724ad9348cb72a3964518000800ca0b1b2d468e611ca0002003261ee1f128e5894600ee0032b4e72ce9ca1914602f6003293eea5471a34c9dbc8936a21d756b2ce5ca1914600320032a3ef2146988f5e52b2ce5ca1914600020032a3db2d468e611ca0090003261db2d668d235c92b2ce5ca1914600020032a3c6cb51a3984728000800c987b87c4a396251803b800cad36a95cb438d724c87b4a3962518000800cb131b2d468e611ca0002003261cb87c4a3962518000800cad39cb3a72864518053000ca4f7cb28a3964518127800c9cbb78a3c96d2156f1a4e284b55dacb397286451800c800ca8fbc672a813d594acb3972864518000800ca8f8cb72a3964518024000ca0b7cb89a346d514acb3972864518000800ca8f232dca8e591460002003282ee1f128e5894600ee0032b4dea632d0db545321ed28e5894600020032c4c8cb72a3964518000800ca0b2e1f128e5894600020032b4e72ce9ca19146014c003293e61eb2d09b545321ed28e5894600020032c4cacb3972864518000800ca8f2e1f128e5894600020032b4c9cb3a72864518000800ca4f7cb28a396451806a800c9cb5cb61a39847281a9000c9477a9c48b603158565800c843,by decide +kernel⟩
  · exact ⟨0,0x1962930e6c9c1,by decide +kernel⟩
  · exact ⟨0,0x2b1ae1164c81d,by decide +kernel⟩
def part4_4 : List Key := [(0, 2, 2, 3, 1), (0, 2, 3, 1, 1), (0, 2, 3, 1, 2), (0, 2, 3, 2, 1), (0, 2, 4, 1, 1), (0, 3, 1, 1, 1), (0, 3, 1, 1, 2), (0, 3, 1, 1, 3), (0, 3, 1, 2, 1), (0, 3, 1, 2, 2), (0, 3, 1, 3, 1), (0, 3, 2, 1, 1), (0, 3, 2, 1, 2), (0, 3, 2, 2, 1), (0, 3, 3, 1, 1), (0, 4, 1, 1, 1), (0, 4, 1, 1, 2), (0, 4, 1, 2, 1), (0, 4, 2, 1, 1), (0, 5, 1, 1, 1), (1, 1, 1, 1, 1), (1, 1, 1, 1, 2), (1, 1, 1, 1, 3), (1, 1, 1, 1, 4), (1, 1, 1, 2, 1), (1, 1, 1, 2, 2), (1, 1, 1, 2, 3), (1, 1, 1, 3, 1), (1, 1, 1, 3, 2), (1, 1, 1, 4, 1), (1, 1, 2, 1, 1), (1, 1, 2, 1, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part4_4_ok : ∀ x ∈ part4_4, solved 4 x := by
  exact batch_ok _ _ 0xbc39615a4872716d8e46291c9c6b395a184726db0e568611c9a5cb9316487261e5b2d528c4151acb936847268572e4da11c957c4b216a39862e9a5d5308418b5a9c4720165f2e8d65208597c16b45a2983662b15d86c90157a16c92438b5c72d169a4a0d1cb4275a69837146ad09e58e1c1ab4276938544b2d169e5a0d1972835c6ba46271d6d86908151c729b634a845e60d70ada91bc61275a4983716c985e6920dc2b615a794836cb18569e520da5cb72164983625db2d52884151acb726948368572dc9a520d5372c816b4a972e9a5d4e0841cb5a983720164df2d168a60591c38275b6a947146ce09e9925c1b38276a49544b0e16de9a5165cb38271a946a5db2d4e0841526cb387a19458972ce1e8651c5ba9472836171626e91c8d85c57ba942836171d6ea50a0d857659b8c4a3205d9662f128c8176c598b4a3025d966312ce8818765bca4932061da96f124c818ca76594b20361d972d28e48187659cb4a23061dad671288c18cb765a4930261d97252ca8c18765acb2934061db16a4acd018cb76592a40361d96a4b0ed01c9b482a3716571d962ad24c81c7b658a4930266e1c71914a8dca3b92784615595e932ce60816a9c458702b36adb1164c0a1d9bc4a3782615596e5eb120c816bac459302875f2e8e49185619ca3b478261559725ee8e10816cba359402875eb2d248d8561a9b482c73651715e5aad20c81ca7b496321586ae60b1d18d458bc4a3792615595ed320aa4c16bac459703826e1b116880e5dac82b479361559729ee0a50c16cb825a403975e32d28c985652ab493c78651715e9a2d248c1c27b4a6831594aea4f1d1a1453c82b47a9615595f0a24ee9016cb825a70493725a096cc129d2b93a4c78651715eda60a8d01c2793b68415a4a6e931cda14583cb79a421655965f2e920c8165acb794830268dd872e55209ca6982574b0361e9a6f114c418c67a954b10361ea72d18d4415bc4a39618275966d30ea09c19bac48630157672e8d45209d95ca3b496182759670e92e09c19cba3864015766b2d144e09d9a5b461c93872715a52e8e1c81ca9b458312766ad5872520dc986c451b72a39596e1309e8e41987c4b62015a6f19460928e5d (by decide +kernel)
def part4_5 : List Key := [(1, 1, 2, 1, 3), (1, 1, 2, 2, 1), (1, 1, 2, 2, 2), (1, 1, 2, 3, 1), (1, 1, 3, 1, 1), (1, 1, 3, 1, 2), (1, 1, 3, 2, 1), (1, 1, 4, 1, 1), (1, 2, 1, 1, 1), (1, 2, 1, 1, 2), (1, 2, 1, 1, 3), (1, 2, 1, 2, 1), (1, 2, 1, 2, 2), (1, 2, 1, 3, 1), (1, 2, 2, 1, 1), (1, 2, 2, 1, 2), (1, 2, 2, 2, 1), (1, 2, 3, 1, 1), (1, 3, 1, 1, 1), (1, 3, 1, 1, 2), (1, 3, 1, 2, 1), (1, 3, 2, 1, 1), (1, 4, 1, 1, 1), (2, 1, 1, 1, 1), (2, 1, 1, 1, 2), (2, 1, 1, 1, 3), (2, 1, 1, 2, 1), (2, 1, 1, 2, 2), (2, 1, 1, 3, 1), (2, 1, 2, 1, 1), (2, 1, 2, 1, 2), (2, 1, 2, 2, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part4_5_ok : ∀ x ∈ part4_5, solved 4 x := by
  exact batch_ok _ _ 0xb5c4176a398255ac711e68e0951bc46a793826c5711a9e4e09c6a3175b4982597068de6d20961ca35b79482705a8d6de5209c5a3176b4982715868ded2609c51a36b7948270568dade520916c4285b7a935946f10a29ce561bc4287a395449b116e29e4dc682175b4a935970609ead24d61c825b7a493705a096de924dc528176b4a9371584a1ed2a4dc51286b7a4937054a1ade924d1639285c7ba459470e4a2dd2961c39287b4a54498e5722de91c63928571ba471948e61c6e91c6239578b1a47098e55e2c69165cba48293715966b2d208dc5658cba4293715a172e90a4dc55cb394a2817661daa6d530c8187569c4b302a72e6055cd9289cab3925847615a1e96f124c815c8b3a74216972ea4960dd185cb92a35847615a1ed671288c15c892b74316a726e8d609d1852c3ab45897615a1f16a4acd015283ac79416b48f2d1629e5859cb4a358276171662d28dc859c98b4a32716566b2d160dc985b7c4615a398259ead671208c15bac479312866f1d856924e099bc4a358276159ee56b120c81598c4b3a7261672e8d611c985c93a825b476159f256e8e10815cb3a928746170e6096e9d1859cb4a35827617166ad0de0985ca9b4583726166b2d160dc98527c4615b8a9359ee16b124c8152bc47a813964b1d856d2a24dca28935b476159f296e0a50c15cb28a39746170aa4d6e1d185ac82b4593761716ae091e4d85cba8259473616af209651cd852739615c8ba459f256e0a90c152c397b814a648dd85726e291bc28935a4761716e4a0de9185c9b285a374616e70a168dd185a5cb9382476159e632d528c8158acb93274616a172e4c9d1855bc4a316928761e9a6d530c41875a9c4b30166f2a49611cc59cb16a3594872661ed5b1284c15c916b84327a706e8d65a11c9ac16b4593872661f16986cd015a916c83427b6872d165a0dc91cb4a359687271466d28e189dc19b4a36827546b2d164e19c918c4725b6a9361ed96b124c4151bc48a623974721c96d29a4dca61935b487261f296d8650c15cb61a39847271aa4d6c611c9acb4615938727169ad0624dc9c6ab4591837269b2d16460dc91893725c6ba461f256d8690c151c938b624a74661c970eda91 (by decide +kernel)
def part4_6 : List Key := [(2, 1, 3, 1, 1), (2, 2, 1, 1, 1), (2, 2, 1, 1, 2), (2, 2, 1, 2, 1), (2, 2, 2, 1, 1), (2, 3, 1, 1, 1), (3, 1, 1, 1, 1), (3, 1, 1, 1, 2), (3, 1, 1, 2, 1), (3, 1, 2, 1, 1), (3, 2, 1, 1, 1), (4, 1, 1, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part4_6_ok : ∀ x ∈ part4_6, solved 4 x := by
  exact batch_ok _ _ 0x8765c4a2b39161d97128ace45876c45a2b39161db1168ace4556b3a27c4981559eaccb1260556ab37c29481569acdf0a520557b3186c4a9255d86ce312a49571b36c8a492545ecdb2292495729186c4ba355d84a6312e8d571296c8b4a3545ca5b22d28d673a29581cb459d48ea6072d16723a589c1b4589ce962706d1c576b492a381715dad24a8e05c57b4692a381715ed1a4a8e05a6c4b3592871596a712ce085d6a9c4b3281756adb1164e09c5a63bc4592871596b0ed2249c56ca3b59482716b18ed65209c5b5c4926a387155ae710a28dc559bc46a283716e5711a8a0dc5c6a3925b4871597268ca2d1c569ca35b28471725a8d6ca11c5c5a3926b4871715a68cad21c5c59a36b2847172568daca11c515c4b36a79825586b12ce5ca151ac4b37928646d711a8e5e09 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma full4 : ∀ x ∈ grid 4, solved 4 x := by
  have eq : grid 4 = part4_0 ++ part4_1 ++ part4_2 ++ part4_3 ++ part4_4 ++ part4_5 ++ part4_6 := by decide +kernel
  rw [eq]
  intro x hx
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h|h|h|h|h|h|h
  · exact part4_0_ok _ h
  · exact part4_1_ok _ h
  · exact part4_2_ok _ h
  · exact part4_3_ok _ h
  · exact part4_4_ok _ h
  · exact part4_5_ok _ h
  · exact part4_6_ok _ h
def part7_0 : List Key := [(0, 1, 1, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part7_0_ok : ∀ x ∈ part7_0, solved 7 x := by
  intro x hx; rw [part7_0,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x20972ea59d00d,by decide +kernel⟩
  · exact ⟨0,0x14a32ea59d00d,by decide +kernel⟩
  · exact ⟨1,0x25a4bc87390d496932e1ce435cb78a9456321800c800cb2f2594bc873a0d496532e1ce835cb78a9456321800c800cb2fa978cb4563218030000caa7196072ea5d0c20002003251d60249f72ce99580a27dcb3966a5e32d158c8600320032a9c968ef02125f525a3cb08497d72de2a5158c8600320032cbc964ef02129f52593cb084a7d72de2a5158c8600320032cbea5e32d158c8600c00032a9e11eb2e558c8601dc003284c6581cba974308000800c947078acb95642180d5800c9031968ef1e1243565a3cb78490d72de2a5188d4600320032cbd964ef1e128356593cb784a0d72de2a5188d4600320032cbea5e32d188d4600c00032a9c9692f21ce43525a4cb87390d72de2a5188d4600320032cbc9652f21ce8352594cb873a0d72de2a5188d4600320032cbea5e32d188d4600c00032a9d89eb2e610d4601dc003262c157acb9843628000800c947580967dcb3a2560299f72ce49a978cb462351800c800caa765a3bc08497d5968f2c2125f5cb78a9462351800c800cb2f6593bc084a7d5964f2c2129f5cb78a9462351800c800cb2fa978cb4623518030000caa7847acb9623518077000ca13580927dcb3a6560289f72ce59a978cb462351800c800caa725a3bc08497d4968f2c2125f5cb78a9462351800c800cb2f2593bc084a7d4964f2c2129f5cb78a9462351800c800cb2fa978cb4623518030000caa7847acb9623518077000ca13627acb98435180be000c98b055eb2e610d8a0002003251c1dab2e61094606aa003240c00082de08757209acb864d55c82a72e1935a978cb456321800c800caa7750928dcb4a65d428a372d259a978cb456321800c800caa7847acb9563218030000ca13580927dcb3a6560289f72ce59a978cb456321800c800caa725a3bc08497d4968f2c2125f5cb78a9456321800c800cb2f2593bc084a7d4964f2c2129f5cb78a9456321800c800cb2fa978cb4563218030000caa7847acb9563218077000ca13378acb95642180be000c9cf196072ea5d0c20002003251c56879acb043d55a1ea72c10f5a978cb462351800c800caa7750968dcb4a25d429a372d249a978cb462351800c800caa7847acb9623518030000ca13580967dcb3a2560299f72ce49a978cb462351800c800caa765a3bc08497d5968f2c2125f5cb78a9462351800c800cb2f6593bc084a7d5964f2c2129f5cb78a9462351800c800cb2fa978cb4623518030000caa7847acb9623518077000ca13378acb96245180be000c9cf57209acb864d55c82a72e1935a978cb462351800c800caa7750928dcb4a65d428a372d259a978cb462351800c800caa7847acb9623518030000ca13580927dcb3a6560289f72ce59a978cb462351800c800caa725a3bc08497d4968f2c2125f5cb78a9462351800c800cb2f2593bc084a7d4964f2c2129f5cb78a9462351800c800cb2fa978cb4623518030000caa7847acb9623518077000ca13378acb96245180be000c9cf627acb984351814c000c98b055eb2e610d8a0002003251c00082c6887807acb9563218435000c8c3,by decide +kernel⟩
  · exact ⟨0,0x22b2de5950c85,by decide +kernel⟩
def part7_1 : List Key := [(0, 1, 1, 1, 2), (0, 1, 1, 1, 3), (0, 1, 1, 1, 4), (0, 1, 1, 1, 5), (0, 1, 1, 2, 1), (0, 1, 1, 2, 2), (0, 1, 1, 2, 3), (0, 1, 1, 2, 4), (0, 1, 1, 3, 1), (0, 1, 1, 3, 2), (0, 1, 1, 3, 3), (0, 1, 1, 4, 1), (0, 1, 1, 4, 2), (0, 1, 1, 5, 1), (0, 1, 2, 1, 1), (0, 1, 2, 1, 2), (0, 1, 2, 1, 3), (0, 1, 2, 1, 4), (0, 1, 2, 2, 1), (0, 1, 2, 2, 2), (0, 1, 2, 2, 3), (0, 1, 2, 3, 1), (0, 1, 2, 3, 2), (0, 1, 2, 4, 1), (0, 1, 3, 1, 1), (0, 1, 3, 1, 2), (0, 1, 3, 1, 3), (0, 1, 3, 2, 1), (0, 1, 3, 2, 2), (0, 1, 3, 3, 1), (0, 1, 4, 1, 1), (0, 1, 4, 1, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part7_1_ok : ∀ x ∈ part7_1, solved 7 x := by
  exact batch_ok _ _ 0xa95872c4306b5a1e5472e8c1168795a1c3b40695a1e706cc11cb3a945872167166ea100c9d9c769851b4a306ae60b1d18c155bc4a38917265da2d4712a4c15bac470623986f1d45a924c21a85172c4396b5db2146a6d00d7cb516a4930856b2d200c9e59cab493857621716ae251c0d89c87b4a39621562ea4f1d188555c39b48a17265da31464ee9015cb9370624a8725d45ace9021cb93a4857621716e628dc1189c8793b4a6215626e931cd88559acb845732165a29f2d4650c1587cba4032696b21c95ac524d6c15b47a930862ea531d814498ba9c047562162f0129e59449c75162ab493859eb0552e4e01985c4ab7012656b2d1e4c8619bac983574612716ade5188e01ca9b47832651572a4ed1e0499975162c83b4a59f2454e2d2818cb51726a40957260ded08699b8c9537a4126716de58a2900dc7683b9a421557224d2de8499a9cb8357461259ea72d4610c1598cb627a3046b260d5ec51896815c37ba40972ea4e1d81449cba98037562172e00e9e594493bca94578612716e1e8d89241cba387942651572e90e1e44998acb9457361259e2b2d464d015a9cb6278403632a515ec4d899cba385746127165ae89e10c1c97ba384621564f2e95e051897ba98c0465215eea6310194857bca980456215f2ea60115885875162ac9b0461ea59470ac1187a9615c2b4061ea58570ad01c5b4a162938771ea62d019485c7ba9804562156ea4f211c499975182c6ba4065e31449ae9019cb51726a4085672d1ea00499bc51629a48377166c992a0dc1c9851b4a237665ae9304a0dd56acb94512387661eb2d01948598acb70456216b260d46dd1898651c27ba49072ea594609c0dcba96158273072ea585609cc18c5162b73a49716e098de9241cba5183724966da1cf04a92558acb9467352161da9472e490186acb5129407632a519ec8d45c8ba7394652171662e989d0c1c87ba94356217261cee915885cba98703652172ea61cc19485cb7a9803562171eea600d5885c537b162a49872ea61cc19485cb7a9803562154ee9325e049967cba35124986629f2cc19485987cba0356215f2a5146e0d89c9ba84736521715e6e98a0d01c98ba734562171e612e8d5885 (by decide +kernel)
def part7_2 : List Key := [(0, 1, 4, 2, 1), (0, 1, 5, 1, 1), (0, 2, 1, 1, 1), (0, 2, 1, 1, 2), (0, 2, 1, 1, 3), (0, 2, 1, 1, 4), (0, 2, 1, 2, 1), (0, 2, 1, 2, 2), (0, 2, 1, 2, 3), (0, 2, 1, 3, 1), (0, 2, 1, 3, 2), (0, 2, 1, 4, 1), (0, 2, 2, 1, 1), (0, 2, 2, 1, 2), (0, 2, 2, 1, 3), (0, 2, 2, 2, 1), (0, 2, 2, 2, 2), (0, 2, 2, 3, 1), (0, 2, 3, 1, 1), (0, 2, 3, 1, 2), (0, 2, 3, 2, 1), (0, 2, 4, 1, 1), (0, 3, 1, 1, 1), (0, 3, 1, 1, 2), (0, 3, 1, 1, 3), (0, 3, 1, 2, 1), (0, 3, 1, 2, 2), (0, 3, 1, 3, 1), (0, 3, 2, 1, 1), (0, 3, 2, 1, 2), (0, 3, 2, 2, 1), (0, 3, 3, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part7_2_ok : ∀ x ∈ part7_2, solved 7 x := by
  exact batch_ok _ _ 0xbac492783615595ed30e82609657c43ba0928595f10ee824a19bc4a37826155971ca6ea100d65792c8b4a305f2e8e59085619ca3b4782615595e720ae8c1165792a8c3b405eb2d258c8561cb3a94786215715a5eca290c1c763ab4951285ef0ea59085618bc4a37926155d96ca312a4c17ba28695c3046f1ca1a924c15a78261c4395b5db14a2a6d00d7cb286a4930549f2d1a94224dcab4937865127195ca2a6d00dc76b4a3951285eea4f19144a18c39b47a26155d970a24ee9017cb286a59403725ca1ace9015cb93a47865127195ca2ea4c11c7693b4a51285e6e9318d44a19acb748631255da972ca250c1765cb28a49306b1d8616c924d56c4a0b3928755ab2e500ca1d87a9561c4b306f2a49611cc196bc4a395182755af269200dc95986cb40327a672e8da1049d56ca3b49518275972a6ce011c96985ca30427b66b2d1a0c49d5cb3a64958127715a92ce421c9c983ab46721566f0e9a1049d58bc4a369271555af1e9208e415bac472803965b2e8e250855d5768c2ab943055b1ea0a6d00d5a9c46b703285ab2d224c855dcab49386752171ad49ea6100dc87b43a6921572ea4e1909d458c39b46a271555b25ece092815cb9372804a658f2d22a4855dcb93a48675217195ee0aa4c11c87934b6a215726e9218c9d459acb8467321555aa32c9e50c1568cba72493055a1cb2e924c16c27b45a930862eb24119d4858ba9c046751262f0129a55c85c67251ab4938596b09d2e4e01987c4ab602155eb2d1a4c4a15bac983764521715a9cad260c1ca9b468315725f2a4ed1a0855967251c83b4a597249ce2d2818cb72516a4095f260dad04a95b8c9736a4215716d9ca62900dc6583b9a41275f224d2da8855a9cb83764521596a72c9e10c1629cb587a3046b260ddac91456827c35ba40972ea240d9d485cba98036751272e00e9a55c853bca94768521715adca0ea501cba3869415725f2e90e1a48558acb947635215962b2c9e4d0162acb5978403632a51dac8d459cba387645217165ae89e10c1c96ba384512764f2e9da0914576a9518cb4305daa63146d0c176a9851c4b305daa614712cc1c95872b3406a5a1e546eb100d68795c1b4a30715a1e6c6900d (by decide +kernel)
def part7_3 : List Key := [(0, 4, 1, 1, 1), (0, 4, 1, 1, 2), (0, 4, 1, 2, 1), (0, 4, 2, 1, 1), (0, 5, 1, 1, 1), (1, 1, 1, 1, 1), (1, 1, 1, 1, 2), (1, 1, 1, 1, 3), (1, 1, 1, 1, 4), (1, 1, 1, 2, 1), (1, 1, 1, 2, 2), (1, 1, 1, 2, 3), (1, 1, 1, 3, 1), (1, 1, 1, 3, 2), (1, 1, 1, 4, 1), (1, 1, 2, 1, 1), (1, 1, 2, 1, 2), (1, 1, 2, 1, 3), (1, 1, 2, 2, 1), (1, 1, 2, 2, 2), (1, 1, 2, 3, 1), (1, 1, 3, 1, 1), (1, 1, 3, 1, 2), (1, 1, 3, 2, 1), (1, 1, 4, 1, 1), (1, 2, 1, 1, 1), (1, 2, 1, 1, 2), (1, 2, 1, 1, 3), (1, 2, 1, 2, 1), (1, 2, 1, 2, 2), (1, 2, 1, 3, 1), (1, 2, 2, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part7_3_ok : ∀ x ∈ part7_3, solved 7 x := by
  exact batch_ok _ _ 0xc5a3b4978621716e68dda1085c59a3b47821672d68e5d0a185cb5a9387462159d6f120a80e55bac47931682616e8f11e4859ac5b8479321659f296e0a50c1576c4ab931286172d0e9e4859cab493578621716a2d1da4c85c58b43a7921672ea4d5d1a0859c5ba487362159d724e0ac1295cb937a416826172d24de8859cb39a4578621716e0e5da9085c58394b7a21670ee915e5a08595cba487362159e8b2e1650c1597cba43612866972e1d08d855bc4a369821761e9a7056d0c187a619c5b4036f2a49a11cc155bc4a39687215e72e185690c1598c4b3a7216672e8d611c8595c3ab49687215e6b21856cd015983ac4b721664f2d1629c859c5a3b4968721715a68ed2049dcb9a3584721666f28d611c859cb5a9368471261d6f118680e55bac48932761596e8f122449dac5b6489312761f296d8650c1587c4ab932165972d0ea2449dcab493586712716ae251d8c49c56b43a8912772ea4d611d8499c5ba468371261d724d86c1295cb938a427615972d24e2849dcb39a4586712716ce2a5d9049c56394b8a12770ee91625d84995cba468371261e9b2c5650c1598cba43721666972da104dc956c4b172a39862ea5849f15018b7a96125c405b2e8d652049dc56172ab493866299c8716c115a961c4b238769f2d144a4e19bc61725a4983715e986d248e1c7ab4612938569f2d144a4e19856172c93b4a66171c85ac1295cb6183924a771e24d44ad2999c5ba47836217165ed29a0c85c985ba436721726e9160d9c8559cb83a47621625f186d68901598cba43672156a60f2d19c855683c172b4a972ea5849e14c1cb7a961258305a32d168e449d8c61725b3a94715ed860e8925c7b83612a4956df20d44a92595acb943876216a5f186d608c15a9cb384672154ea532e19c85c5ba9483762171626e919cc85c58ba94367217216ea50d9c8557692a8cb43055da630aad0c1576982ac4b3055da60ab12cc1568a927cb43055a29f0a6d0c15687a92c4b3055a1ea4b12cc1c658297b4a035961ca6eb100d65872c9b4a30709961ee6900da658297c3b045961ca72e8c1165872a9c3b40689961f26cc11cb3a84976125715da2ca690c1c576829b4a30715da0a6d28c1 (by decide +kernel)
def part7_4 : List Key := [(1, 2, 2, 1, 2), (1, 2, 2, 2, 1), (1, 2, 3, 1, 1), (1, 3, 1, 1, 1), (1, 3, 1, 1, 2), (1, 3, 1, 2, 1), (1, 3, 2, 1, 1), (1, 4, 1, 1, 1), (2, 1, 1, 1, 1), (2, 1, 1, 1, 2), (2, 1, 1, 1, 3), (2, 1, 1, 2, 1), (2, 1, 1, 2, 2), (2, 1, 1, 3, 1), (2, 1, 2, 1, 1), (2, 1, 2, 1, 2), (2, 1, 2, 2, 1), (2, 1, 3, 1, 1), (2, 2, 1, 1, 1), (2, 2, 1, 1, 2), (2, 2, 1, 2, 1), (2, 2, 2, 1, 1), (2, 3, 1, 1, 1), (3, 1, 1, 1, 1), (3, 1, 1, 1, 2), (3, 1, 1, 2, 1), (3, 1, 2, 1, 1), (3, 2, 1, 1, 1), (4, 1, 1, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part7_4_ok : ∀ x ∈ part7_4, solved 7 x := by
  exact batch_ok _ _ 0x8675c4b3a921619d712cea485867c45b39a21619f116ce688567c4b359a82159d6f10e6a085675c4b39a8125adf1164e288567c4b35a891259d6f10ea2449675c4b3a89215adf1168e604957c46ba3982155daf10ea608557bc46a3892156df11a8e248576a35cb498215d9728d2e608576ca35b489215f1a8d6d22485c567b4a398217159ed28e6085c56b47a38921715ad1e8e248565c4b39a8712596a712ce085d6b9c4583712a66db1160dc4a965c4b3a89721596eb121e4c8565ac4b3892175ad712a0ca5c56bc4a3589721596e7121e8c85659c43b8a2175b2e8d611e4856c3ab458972159724ea1ed0856593a4c8b21758f2d1629e485c5b4a3689721715aad0e25c85c56b4a3897127296d1a0de48565c4b3a79821595eb12ce44a16bac459382176adb1164e085d6bc4a3597812596f26921cc49657c43b9a1285b2e8d6521c496c3ab45978125970e6ea1d0496573a4c9b12858f2d166a1c49c5b4a3697812715aad0e5e049c56b4a3978217296d1a4e1c49c671825b4a935962dc71288e568bc4712a3956e1b1144a8e5da56cb489372155aa312de4c855a96cb43782156b2d1a4de085c6b45a9387217196ad0e61c85c6ab45937821729ad164de0853671825c9ba459631c4e6c92968c39712b4a57218e544ad29dc5396ba48721715ace52a1c85c5b396a4782172d4e5a91e08556cba493872155a6b2d1e0c85569cba437821565b2e90de0855bc493a871265a1ca7296d0c16872a9c5b4035a1caa5712cc15bc4a389721659f2a2496d0c1587c4b3a612962d7129cc85a55bc4a38976125db2e0a5690c1587c4b3a6129632e8d5d184a55c3ab48976125dab20a56cd015873ac4b612960f2d15e984a5c5a3b4897612716628ed1c859cb8a3574612962f28d5d184a55bc473a6912859f2964a2d0c15a9c4b3782166ad711e4c4a195bc4a39786215db2e0a5690c1598c43b7a216572e8e5d0a1855c3ab49786215dab20a56cd015983a4c7b21654f2d25e8a185 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma full7 : ∀ x ∈ grid 7, solved 7 x := by
  have eq : grid 7 = part7_0 ++ part7_1 ++ part7_2 ++ part7_3 ++ part7_4 := by decide +kernel
  rw [eq]
  intro x hx
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h|h|h|h|h
  · exact part7_0_ok _ h
  · exact part7_1_ok _ h
  · exact part7_2_ok _ h
  · exact part7_3_ok _ h
  · exact part7_4_ok _ h
def part8_0 : List Key := [(0, 0, 1, 1, 1), (0, 0, 1, 1, 2), (0, 0, 1, 1, 3), (0, 0, 1, 1, 4), (0, 0, 1, 1, 5), (0, 0, 1, 1, 6), (0, 0, 1, 2, 1), (0, 0, 1, 2, 2), (0, 0, 1, 2, 3), (0, 0, 1, 2, 4), (0, 0, 1, 2, 5), (0, 0, 1, 3, 1), (0, 0, 1, 3, 2), (0, 0, 1, 3, 3), (0, 0, 1, 3, 4), (0, 0, 1, 4, 1), (0, 0, 1, 4, 2), (0, 0, 1, 4, 3), (0, 0, 1, 5, 1), (0, 0, 1, 5, 2), (0, 0, 1, 6, 1), (0, 0, 2, 1, 1), (0, 0, 2, 1, 2), (0, 0, 2, 1, 3), (0, 0, 2, 1, 4), (0, 0, 2, 1, 5), (0, 0, 2, 2, 1), (0, 0, 2, 2, 2), (0, 0, 2, 2, 3), (0, 0, 2, 2, 4), (0, 0, 2, 3, 1), (0, 0, 2, 3, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part8_0_ok : ∀ x ∈ part8_0, solved 8 x := by
  exact batch_ok _ _ 0xb9c8736a4521716da6a1c500dc65b49a832175b2e924e1485da9cb8367452159466932e00dd698cb571a304669b2d611cc056857c31ba409597206cde9241cba83976052172ea0e5d814858bca946735217161adea44c11c6583b7a42195b21ced2948658acb94673521596a0672dd0c16a9cb58473015b2a520ed485d98ba73c6451271661ae85d0c1c96ba854321766e1cf1a95049cb73a096851272ea5e194c049cba98376052172ea60dd81485c53712b6a948716d869ce5201cba37591248672ea60dd814853acb9468752159469cf2e41216a9cb581740369db2d64e100579ba84c63512715e5ae860d01c76ba95342185ee6131a94c497acb698432515962b2e45d0c1658cba91740362994b2e451cd6ba987c452105aea61f1148416ba9875c42105aea61d7108417652a19c8b045daa722d4841176a9825c1b405daa609706d01c6a987b4521071aa61ed14841c6a9875b421071aa61d6d084187695cb1a24061da716e848118cb769a5240161da72d69084159c873b4216a7166c6129cd81c769825b1a4071da6096c69015acb9418730661da72e914841876cb95a421061db2e56908416852c17ba4095a315ec869241c87ba965230172ea61d58c8415bca94812736716c629da500dc8752b1a436963144ad29cda51acb948527365a1f296e44811687cb25a1940632a504adcd9591ba52c847637146252e9c0d9c98ba174236566c54b229d18dcb52a197860372ea5e194840dcba98257163072ea6095c58c15bca94632187716dc68da5201cba98257163072ea6095c58c117cb63a5294859eb166c492016a9cb78524016b1d8c4ae521596ba73c845127165c62e990c1c98ba637541266d9cf229504987cb63a9451259d6b2e520841576cba918304629d8f2e55049cba98763521072ea61d8d4841cba98756321072ea61d58c841cba98763521072ea61d8d4841cba98756321072ea61d58c84156cba319840761ea72d8d484187acb956321061eb2e558c84161ba52c93874714658eea011dc69ba18324755ac54b26a0dd168cb74a9351261d6b2e4d8841587cba9164035aa1d32e54c497cba98364512715e6ea0590c1c37ba98654125cf2ea6195049 (by decide +kernel)
def part8_1 : List Key := [(0, 0, 2, 3, 3), (0, 0, 2, 4, 1), (0, 0, 2, 4, 2), (0, 0, 2, 5, 1), (0, 0, 3, 1, 1), (0, 0, 3, 1, 2), (0, 0, 3, 1, 3), (0, 0, 3, 1, 4), (0, 0, 3, 2, 1), (0, 0, 3, 2, 2), (0, 0, 3, 2, 3), (0, 0, 3, 3, 1), (0, 0, 3, 3, 2), (0, 0, 3, 4, 1), (0, 0, 4, 1, 1), (0, 0, 4, 1, 2), (0, 0, 4, 1, 3), (0, 0, 4, 2, 1), (0, 0, 4, 2, 2), (0, 0, 4, 3, 1), (0, 0, 5, 1, 1), (0, 0, 5, 1, 2), (0, 0, 5, 2, 1), (0, 0, 6, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part8_1_ok : ∀ x ∈ part8_1, solved 8 x := by
  exact batch_ok _ _ 0x65a9c871b430596a631c6d0c165a987c1b403596a61c712cc17659c8b1a4305d96e720690c176b598a1c3045d966306d28c176598cb1a3405d9726a06cd0176c598b1a4035d9662870ed01c659b871a430719662dc690c1c65987b1a403719661c6d28c18765cba1943061d96f2a4500d8ba76591c3046f21d96924c058765ca91b43061f29ad4650c18cb765a4930161d972c6924c1b8c762a3405971da96e0650c1c7a65891b30471d962c6924c187659cb1a34061d9726e84c118cb765a194037261d96ce900598c762b4305a71dad66068d01c7b658a1940371d96246ce901876cab51943061db16ac650c1876cb5a1940361db2d46924c165c470b1a938596dc6b124e016bac4597038162ea5db149005c6571a9b40385971eae60500d6a9c45b7038169b2d165c0e05cab493786521715daae60500dc76b4a5932186af15da520c0596571cb8304a5965f22e84c116cb9358704a171a60d6dc1285b7c652834a19716e5e98610c1cba576948301726e91c0c9a15a9cb83704625596a5f2c610c1659cb781a304595f2e86520c1658370c1ba495971c6e0e92416cb835a7049172ea5da148c05cb38a4796521715dae2a44c11c7638b5a42196e315da8e50058acb9470362559629f2c64d0165acb7918403595f2e068e501c3ba78946251715eda68610c1c76ba94032584edd8b16862517bc4a09685125eea7219500497ba984c605215eea6131814856c5ba4198307596b0652e0dc187ac49b6052161eb126d81485c5b412a698377169866d20dc1ca9b4581237671ea612d814856c5ba4198307597066e1e900d9cb876a524015a61f2d690841 (by decide +kernel)
def part8_2 : List Key := [(0, 1, 1, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part8_2_ok : ∀ x ∈ part8_2, solved 8 x := by
  intro x hx; rw [part8_2,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x20972ea59d00d,by decide +kernel⟩
  · exact ⟨0,0x14a32ea59d00d,by decide +kernel⟩
  · exact ⟨1,0x15c826b2e19355720a9cb864d6a5e32d158c8600320032a9dd424a372d299750a28dcb4966a5e32d158c8600320032a9e11eb2e558c8600c0003284d60249f72ce99580a27dcb3966a5e32d158c8600320032a9c968ef02125f525a3cb08497d72de2a5158c8600320032cbc964ef02129f52593cb084a7d72de2a5158c8600320032cbea5e32d158c8600c00032a9e11eb2e558c8601dc003284cde2b2e55908602f8003273c658acb9174308000800c94715a1e6b2c10f55687a9cb043d6a5e32d188d4600320032a9dd425a372d289750a68dcb4926a5e32d188d4600320032a9e11eb2e588d4600c0003284d60259f72ce89580a67dcb3926a5e32d188d4600320032a9d968ef02125f565a3cb08497d72de2a5188d4600320032cbd964ef02129f56593cb084a7d72de2a5188d4600320032cbea5e32d188d4600c00032a9e11eb2e588d4601dc003284cde2b2e58914602f8003273d5c826b2e19355720a9cb864d6a5e32d188d4600320032a9dd424a372d299750a28dcb4966a5e32d188d4600320032a9e11eb2e588d4600c0003284d60249f72ce99580a27dcb3966a5e32d188d4600320032a9c968ef02125f525a3cb08497d72de2a5188d4600320032cbc964ef02129f52593cb084a7d72de2a5188d4600320032cbea5e32d188d4600c00032a9e11eb2e588d4601dc003284cde2b2e58914602f8003273d89eb2e610d460530003262c157acb9843628000800c94700020b1a21c9692f21ce43525a4cb87390d72de2a5158c8600320032cbc9652f21ce8352594cb873a0d72de2a5158c8600320032cbea5e32d158c8600c00032a9c6581cba974308000800c947580927dcb3a6560289f72ce59a978cb456321800c800caa725a3bc08497d4968f2c2125f5cb78a9456321800c800cb2f2593bc084a7d4964f2c2129f5cb78a9456321800c800cb2fa978cb4563218030000caa7847acb9563218077000ca13196072ea5d0c20002003251c1e2b2e5590860356003240c65a3bc78490d5968f2de12435cb78a9462351800c800cb2f6593bc784a0d5964f2de12835cb78a9462351800c800cb2fa978cb4623518030000caa725a4bc87390d496932e1ce435cb78a9462351800c800cb2f2594bc873a0d496532e1ce835cb78a9462351800c800cb2fa978cb4623518030000caa7627acb9843518077000c98b055eb2e610d8a0002003251d60259f72ce89580a67dcb3926a5e32d188d4600320032a9d968ef02125f565a3cb08497d72de2a5188d4600320032cbd964ef02129f56593cb084a7d72de2a5188d4600320032cbea5e32d188d4600c00032a9e11eb2e588d4601dc003284d60249f72ce99580a27dcb3966a5e32d188d4600320032a9c968ef02125f525a3cb08497d72de2a5188d4600320032cbc964ef02129f52593cb084a7d72de2a5188d4600320032cbea5e32d188d4600c00032a9e11eb2e588d4601dc003284d89eb2e610d4602f8003262c157acb9843628000800c947076acb98425181aa800c90300020b7821d5c826b2e19355720a9cb864d6a5e32d158c8600320032a9dd424a372d299750a28dcb4966a5e32d158c8600320032a9e11eb2e558c8600c0003284d60249f72ce99580a27dcb3966a5e32d158c8600320032a9c968ef02125f525a3cb08497d72de2a5158c8600320032cbc964ef02129f52593cb084a7d72de2a5158c8600320032cbea5e32d158c8600c00032a9e11eb2e558c8601dc003284cde2b2e55908602f8003273c6581cba974308000800c94715a1e6b2c10f55687a9cb043d6a5e32d188d4600320032a9dd425a372d289750a68dcb4926a5e32d188d4600320032a9e11eb2e588d4600c0003284d60259f72ce89580a67dcb3926a5e32d188d4600320032a9d968ef02125f565a3cb08497d72de2a5188d4600320032cbd964ef02129f56593cb084a7d72de2a5188d4600320032cbea5e32d188d4600c00032a9e11eb2e588d4601dc003284cde2b2e58914602f8003273d5c826b2e19355720a9cb864d6a5e32d188d4600320032a9dd424a372d299750a28dcb4966a5e32d188d4600320032a9e11eb2e588d4600c0003284d60249f72ce99580a27dcb3966a5e32d188d4600320032a9c968ef02125f525a3cb08497d72de2a5188d4600320032cbc964ef02129f52593cb084a7d72de2a5188d4600320032cbea5e32d188d4600c00032a9e11eb2e588d4601dc003284cde2b2e58914602f8003273d89eb2e610d460530003262c157acb9843628000800c94700020b1a21e01eb2e558c8610d4003230c43508b0043,by decide +kernel⟩
  · exact ⟨0,0x22b2de5950c85,by decide +kernel⟩
def part8_3 : List Key := [(0, 1, 1, 1, 2), (0, 1, 1, 1, 3), (0, 1, 1, 1, 4), (0, 1, 1, 1, 5), (0, 1, 1, 2, 1), (0, 1, 1, 2, 2), (0, 1, 1, 2, 3), (0, 1, 1, 2, 4), (0, 1, 1, 3, 1), (0, 1, 1, 3, 2), (0, 1, 1, 3, 3), (0, 1, 1, 4, 1), (0, 1, 1, 4, 2), (0, 1, 1, 5, 1), (0, 1, 2, 1, 1), (0, 1, 2, 1, 2), (0, 1, 2, 1, 3), (0, 1, 2, 1, 4), (0, 1, 2, 2, 1), (0, 1, 2, 2, 2), (0, 1, 2, 2, 3), (0, 1, 2, 3, 1), (0, 1, 2, 3, 2), (0, 1, 2, 4, 1), (0, 1, 3, 1, 1), (0, 1, 3, 1, 2), (0, 1, 3, 1, 3), (0, 1, 3, 2, 1), (0, 1, 3, 2, 2), (0, 1, 3, 3, 1), (0, 1, 4, 1, 1), (0, 1, 4, 1, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part8_3_ok : ∀ x ∈ part8_3, solved 8 x := by
  exact batch_ok _ _ 0xa95872c4306b61db26946cd018cb76951a40361da69470ed01cb3a945872167166ea100c9d9c7b698a453016ae60b1d18c155bc4a38917265a1ed3146a4c15bac470623986d5b122840e5da85172c4396b5a329ed4650c16cb518a4039756b2d200c9e59cab493857621716ae251c0d89c87b4a39621562ea4f1d188555c39b48a17265a1f0564ee9015cb9370624a87259462cc129dcb93a4857621716e628dc1189c8793b4a6215626e931cd88559acb845732165a25f2e914c41587cba4032696b21c95ac524dcb6a9378450162e9e531580858b7a9c65421062eb1255c1885c75162ab493859eb0652d4e01987acb65421056b2d1e4c8619bac983574612716ade5188e01ca9b47832651572a4ed1e0499975162c83b4a59f246ce152818cb5172604a957260ded08699b8c9537a4126716de58a2900dc7683b9a421557224d2de8499a9cb8357461259d672e9204c1598cb627a3046b260d5ec51895c6ba479180372e9e4e158085cb7a9865321072ea0e55c18853bca94578612716e1e8d89241cba387942651572e90e1e44998acb9457361259e2b2d464d015a9cb6278403632a515ec4d899cba385746127165ae89e10c1c97ba384621564f2e95e05189c7ba698542015eea61b1508057ba98c65421071eea6158900587acb495620161f2a6d49900587a9cb65421061f2d29641885c5b4a162938771ea61ad50805c7a98b65421056ea4f211c4999876c25ba410661f18856e9019cb5182604a75672d229c0499bc51629a48377166c992a0dc1c9851b4a237665ae9304a0dd56acb94512387661f29ad50805987cba6542106b260d46dd1898562c17ba40972e2a5d498c05cba98765321072e1ce96418858c5162b73a49716e098de9241cba5183724966da1cf04a92558acb9467352161eb166c990058a9cb7542106632a519ec8d45c8ba7394652171662e989d0c1c87ba94356217261cee9158857cba6985320172ea619d4c805cba9876532105f2ea61588c05c537b162a49872ea619d4c805cba98765321054ee9325e049967cba3512498662b1dad4c80598acb76532105f2a5146e0d89c9ba84736521715e6e98a0d01c98ba734562171e612e8d5885 (by decide +kernel)
def part8_4 : List Key := [(0, 1, 4, 2, 1), (0, 1, 5, 1, 1), (0, 2, 1, 1, 1), (0, 2, 1, 1, 2), (0, 2, 1, 1, 3), (0, 2, 1, 1, 4), (0, 2, 1, 2, 1), (0, 2, 1, 2, 2), (0, 2, 1, 2, 3), (0, 2, 1, 3, 1), (0, 2, 1, 3, 2), (0, 2, 1, 4, 1), (0, 2, 2, 1, 1), (0, 2, 2, 1, 2), (0, 2, 2, 1, 3), (0, 2, 2, 2, 1), (0, 2, 2, 2, 2), (0, 2, 2, 3, 1), (0, 2, 3, 1, 1), (0, 2, 3, 1, 2), (0, 2, 3, 2, 1), (0, 2, 4, 1, 1), (0, 3, 1, 1, 1), (0, 3, 1, 1, 2), (0, 3, 1, 1, 3), (0, 3, 1, 2, 1), (0, 3, 1, 2, 2), (0, 3, 1, 3, 1), (0, 3, 2, 1, 1), (0, 3, 2, 1, 2), (0, 3, 2, 2, 1), (0, 3, 3, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part8_4_ok : ∀ x ∈ part8_4, solved 8 x := by
  exact batch_ok _ _ 0xbac492783615595ed30e82609657c43ba0928595f10ee824a19bc4a37826155971ca6ea100d65792c8b4a305f2e8e59085619ca3b4782615595e720ae8c1165792a8c3b405eb2d258c8561cb3a94786215715a5eca290c1c763ab4951285ef0ea59085618bc4a37926155d96ca312a4c17ba28695c3046f1ca1a924c15a78261c4395b5db14a2a6d00d7cb286a4930549f2d1a94224dcab4937865127195ca2a6d00dc76b4a3951285eea4f19144a18c39b47a26155d970a24ee9017cb286a59403725ca1ace9015cb93a47865127195ca2ea4c11c7693b4a51285e6e9318d44a19acb748631255da972ca250c1765cb28a49306b1d8616c924d56c4a0b3928755ab2e500ca1d8c67a954b1036f2a49611cc196bc4a395182755af269200dc95986cb40327a672e8da1049d56ca3b49518275972a6ce011c96985ca30427b66b2d1a0c49d5cb3a64958127715a92ce421c9c983ab46721566f0e9a1049d58bc4a369271555af1e9208e415bac472803965b2e8e250855d5768c2ab943055b1ea0a6d00d5a9c46b703285ab2d224c855dcab49386752171ad49ea6100dc87b43a6921572ea4e1909d458c39b46a271555b25ece092815cb9372804a658f2d22a4855dcb93a48675217195ee0aa4c11c87934b6a215726e9218c9d459acb8467321555aa32c9e50c1568cba72493055a1cb2e924c16c27b45a930862ea71d9508058c6ba95421075b22ea550841dc67251ab4938596b09d2e4e01965c48ba01275eb2d1a4c4a15bac983764521715a9cad260c1ca9b468315725f2a4ed1a0855967251c83b4a597249ce2d281c6593b8a01275f260dad04a95b8c9736a4215716d9ca62900dc6583b9a41275f224d2da8855a9cb83764521596a72c9e10c1629cb587a3046b260ddac91456827c35ba40972ea61d94c805c86ba95321075a32ea54c841d3bca94768521715adca0ea501cba3869415725f2e90e1a48558acb947635215962b2c9e4d0162acb5978403632a51dac8d459cba387645217165ae89e10c1c96ba384512764f2e9da0914576a9b8c453105daa62f114c4176ca98b453015daa6312cd441c95872b3406a61dae571284c18cb769a4530161da7152c68c1 (by decide +kernel)
def part8_5 : List Key := [(0, 4, 1, 1, 1), (0, 4, 1, 1, 2), (0, 4, 1, 2, 1), (0, 4, 2, 1, 1), (0, 5, 1, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part8_5_ok : ∀ x ∈ part8_5, solved 8 x := by
  exact batch_ok _ _ 0x57692a8cb43055da630aad0c1576982ac4b3055da60ab12cc1568a927cb43055a29f0a6d0c15687a92c4b3055a1ea4b12cc1c658297b4a035961ca6eb100d65872c9b4a30709961ee6900da658297c3b045961ca72e8c1165872a9c3b40689961f26cc11cb3a84976125715da2ca690c1c576829b4a30715da0a6d28c1 (by decide +kernel)
def part8_6 : List Key := [(1, 0, 1, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part8_6_ok : ∀ x ∈ part8_6, solved 8 x := by
  intro x hx; rw [part8_6,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x21d72ea4d9049,by decide +kernel⟩
  · exact ⟨0,0x15e32ea4d9049,by decide +kernel⟩
  · exact ⟨0,0x558e6b2d21f51563a9cb487d6569f2ce1184a00320032a9cd4652372ca99351a48dcb2966569f2ce1184a00320032a9d95eb2e610c8600c0003262c658acb9174308000800c943054da6b2e1d351536a9cb874d6569f2ce1184a00320032a9c558e6b2d21f51563a9cb487d6569f2ce1184a00320032a9d216b2e5cd84a00c0003284d6064df72ca99581a37dcb2966569f2ce1184a00320032a9cd4652372ca99351a48dcb2966569f2ce1184a00320032a9d216b2e5cd84a00c0003284d95eb2e610c8601dc003262c658acb9174308000800c9430002047240c15679acb483d4559ea72d20f595a7cb384612800c800caa715639acb487d4558ea72d21f595a7cb384612800c800caa7357acb9846128030000c9cf751948dcb2a65d4692372ca5995a7cb384612800c800caa7351948dcb2a64d4692372ca5995a7cb384612800c800caa7357acb9846128030000c9cf657acb9843218077000c98b194eb2e461d020002003250c15679acb843d4559ea72e10f595a7cb384612800c800caa715679acb483d4559ea72d20f595a7cb384612800c800caa7485acb9736128030000ca1315369acb874d454daa72e1d3595a7cb384612800c800caa715639acb487d4558ea72d21f595a7cb384612800c800caa7485acb9736128030000ca13357acb9846128077000c9cf751986dcb2a45d46a1b72ca5195a7cb384612800c800caa7751948dcb2a65d4692372ca5995a7cb384612800c800caa7485acb9736128030000ca13581937dcb2a656068df72ca5995a7cb384612800c800caa7351948dcb2a64d4692372ca5995a7cb384612800c800caa7485acb9736128030000ca13357acb9846128077000c9cf657acb9843218105000c98b015eb2e610d8a0002003250c000823890300020d8030c618acb9574308000800c843,by decide +kernel⟩
  · exact ⟨0,0x2172ea5cd1849,by decide +kernel⟩
def part8_7 : List Key := [(1, 0, 1, 1, 2), (1, 0, 1, 1, 3), (1, 0, 1, 1, 4), (1, 0, 1, 1, 5), (1, 0, 1, 2, 1), (1, 0, 1, 2, 2), (1, 0, 1, 2, 3), (1, 0, 1, 2, 4), (1, 0, 1, 3, 1), (1, 0, 1, 3, 2), (1, 0, 1, 3, 3), (1, 0, 1, 4, 1), (1, 0, 1, 4, 2), (1, 0, 1, 5, 1), (1, 0, 2, 1, 1), (1, 0, 2, 1, 2), (1, 0, 2, 1, 3), (1, 0, 2, 1, 4), (1, 0, 2, 2, 1), (1, 0, 2, 2, 2), (1, 0, 2, 2, 3), (1, 0, 2, 3, 1), (1, 0, 2, 3, 2), (1, 0, 2, 4, 1), (1, 0, 3, 1, 1), (1, 0, 3, 1, 2), (1, 0, 3, 1, 3), (1, 0, 3, 2, 1), (1, 0, 3, 2, 2), (1, 0, 3, 3, 1), (1, 0, 4, 1, 1), (1, 0, 4, 1, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part8_7_ok : ∀ x ∈ part8_7, solved 8 x := by
  exact batch_ok _ _ 0xa876951c3b0461db26946cd0187569a1c304b561da6870c12dcba39458726171da62d4690c1c756981b403a6ae60b1d18c155bc4a38976215a1ed7106a4c1587c4b6a321955a1ee870c125a85762c4391b5a329ed4650c16857cb1a403955a1f2c6900e5c5b4a38976217162ad0e5c985c87b4a39621562ea4f1d188555c93b48a76215a1f164c6e90158793c6b421a55a1f2c6900e5c539b48a76217162ce529c985c8739b4a621560ee931e588555acb849372615a29f2d4650c1685cb71a40396b21c95ac524d51c462b7a93859ef169064e015bac4196238762dd8a9647101ca59837b462159eb1652e0c41576c4ab932185d72d28e58861bac983574612716ade51a0c49c57b4a693218716a4ed1e18858c5ba479362159f256ce2904157683c9b421a5d624f12d88699c5ba47836217166de91a0c49c765ba493218716e90e5e1885a9cb8357461259ea72d4610c15a7cb96432186b260d5ed9049518362c7ba4959f216cc692415cb831a6249772dd8a96460c18bca94573612716e1e8da5049c5783b6a4219716e920de58853acb9457861259e2b2d464d01537cba6842194f2a515eda0498cba945736127161eea518c85c87ba94362156272e95d18c4967bac98524105eea6195308417ba986c5240159eea617108411a5983c4267b61eb24996c50187ca96b5240161e98a5706d01c5b412a6983771686d09a4e1dca9b412683756ac58b2520dd51c5ba4962837661d71ae8481159812c6b437a65458b12e0de91c5ba49628377146e692189cdc985ba412376716e90865a0dda1cb625948736619f2d5288415a9cb18423766b058966e11cd1c5ba483269761f196c869241cb8a9675230172e98a5605cc11c5783b62a497145ee0e98a51cba578312496715e0c86da925a7cb8359461261f2958866d015a9cb73864126b1e0d66d90498cba9457361271626e919cc49c98ba57463126272e95d18c496cba7985231072ea6194dc841cba9867523015b2ea615cc841c57312b6a948716c5cc9a9261cba7312694856dc58b28e521571cb625a3984661ab2d4dc84157acb19324865f05896ae4e119cba375846127164ee9da1049c39ba587641264f2e961d9049 (by decide +kernel)
def part8_8 : List Key := [(1, 0, 4, 2, 1), (1, 0, 5, 1, 1), (1, 1, 1, 1, 1), (1, 1, 1, 1, 2), (1, 1, 1, 1, 3), (1, 1, 1, 1, 4), (1, 1, 1, 2, 1), (1, 1, 1, 2, 2), (1, 1, 1, 2, 3), (1, 1, 1, 3, 1), (1, 1, 1, 3, 2), (1, 1, 1, 4, 1), (1, 1, 2, 1, 1), (1, 1, 2, 1, 2), (1, 1, 2, 1, 3), (1, 1, 2, 2, 1), (1, 1, 2, 2, 2), (1, 1, 2, 3, 1), (1, 1, 3, 1, 1), (1, 1, 3, 1, 2), (1, 1, 3, 2, 1), (1, 1, 4, 1, 1), (1, 2, 1, 1, 1), (1, 2, 1, 1, 2), (1, 2, 1, 1, 3), (1, 2, 1, 2, 1), (1, 2, 1, 2, 2), (1, 2, 1, 3, 1), (1, 2, 2, 1, 1), (1, 2, 2, 1, 2), (1, 2, 2, 2, 1), (1, 2, 3, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part8_8_ok : ∀ x ∈ part8_8, solved 8 x := by
  exact batch_ok _ _ 0x5bc473a6912859f2964a2d0c15a9c4b3782166ad711e4c4a195bc4a39786215db2e0a5690c1598c43b7a216572e8e5d0a1855c3ab49786215dab20a56cd015983a4c7b21654f2d25e8a185c5a3b4978621716e68dda1085c59a3b47821672d68e5d0a185cb5a9387462159d6f120a80e55bac47931682616e8f11e4859ac5b8479321659f296e0a50c1576c4ab931286172d0e9e4859cab493578621716a2d1da4c85c58b43a7921672ea4d5d1a0859c5ba487362159d724e0ac1295cb937a416826172d24de8859cb39a4578621716e0e5da9085c58394b7a21670ee915e5a08595cba487362159e8b2e1650c1597cba43612866972e1d08d855bc4a369821761e9a6d530c41875a9c4b30166f2a49a11cc155bc4a3968721661ed5b1284c1598c4b3a7216672e8d611c8595c3ab4968721661f16986cd015983ac4b721664f2d1629c859c5a3b4968721715a68ed2049dcb9a3584721666f28d611c859cb5a9368471261ed96b124c415bac48932761596e8f122449dac5b6489312761f296d8650c1587c4ab932165972d0ea2449dcab493586712716ae251d8c49c56b43a8912772ea4d611d8499c5ba468371261f256d8690c15cb938a427615972d24e2849dcb39a4586712716ce2a5d9049c56394b8a12770ee91625d84995cba468371261e5b2d528c41598cba43721666972da104dc956c4b172a39862e9a5d5308418bca976421055b2e8d652049dc56172ab49386631aadd490415a961c4b238769f2d144a4e19bc61725a4983715e986d248e1c7ab4612938569f2d144a4e19856172c93b4a62571849ec1295cb6183924a771e24d44ad2999c5ba47836217165ed29a0c85c985ba436721726e9160d9c8559cb83a47621625db2d528841598cba43672156a60f2d19c855683c172b4a972e9a5d4e0841cb8a976321055a32d168e449d8c61725b3a94715ed860e8925c7b83612a4956df20d44a92595acb943876216a5db2d4e08415a9cb384672154ea532e19c85c5ba9483762171626e919cc85c58ba94367217216ea50d9c8576a9c85b14035daa63146d0c1765a981c403b55daa607100edc876951b4a0361dae714690c187569c1b403a561da706d00e9 (by decide +kernel)
def part8_9 : List Key := [(1, 3, 1, 1, 1), (1, 3, 1, 1, 2), (1, 3, 1, 2, 1), (1, 3, 2, 1, 1), (1, 4, 1, 1, 1), (2, 0, 1, 1, 1), (2, 0, 1, 1, 2), (2, 0, 1, 1, 3), (2, 0, 1, 1, 4), (2, 0, 1, 2, 1), (2, 0, 1, 2, 2), (2, 0, 1, 2, 3), (2, 0, 1, 3, 1), (2, 0, 1, 3, 2), (2, 0, 1, 4, 1), (2, 0, 2, 1, 1), (2, 0, 2, 1, 2), (2, 0, 2, 1, 3), (2, 0, 2, 2, 1), (2, 0, 2, 2, 2), (2, 0, 2, 3, 1), (2, 0, 3, 1, 1), (2, 0, 3, 1, 2), (2, 0, 3, 2, 1), (2, 0, 4, 1, 1), (2, 1, 1, 1, 1), (2, 1, 1, 1, 2), (2, 1, 1, 1, 3), (2, 1, 1, 2, 1), (2, 1, 1, 2, 2), (2, 1, 1, 3, 1), (2, 1, 2, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part8_9_ok : ∀ x ∈ part8_9, solved 8 x := by
  exact batch_ok _ _ 0xc5b4a3697812715aad0e5e049c56b4a3978217296d1a4e1c49c671825b4a935962dc71288e568bc4712a3956e1b1144a8e5da56cb489372155aa312de4c855a96cb43782156b2d1a4de085c6b45a9387217196ad0e61c85c6ab45937821729ad164de0853671825c9ba459631c4e6c92968c39712b4a57218e544ad29dc5396ba48721715ace52a1c85c5b396a4782172d4e5a91e08556cba493872155a6b2d1e0c85569cba437821565b2e90de0856bc4a359827161ea5b146d0c18657a91c403b61ea5970412cd65c4b39a87215966f10ea09c5698c4b3a7215672e8da11c855653ac49b872159670e92e09c56983ac4b721564f2d1a29c855c5b46a938721715a6d28e1c85ca9b4583721666b2d160dc859cb5a9368471255af2291e4c49568c4b7a321955ae8f1225c85a56cb489372155ab22d1e4c495876cb4a321955b2d0ea25c85bc6a935847127196ad0e25c49c65b43a897216f2a4da15d0493c5ba468971255b0e2e5e904956839c7b421a55b2d0e629c853c5ba4689712715ace5229c49c56394b8a7214f2e91619e44995cba468371255a632e91cc85598cba43721666972da11cc4965c412b7a938596c7109e8e616bac412793856f05c9a924e15156cb4a7293855872ad25ca0d5a96cb41238755b2d0869e4e1bc61725a498371946d0a9e60dc65b421a79386f05c9a96520d165893c72b4a5946324edca916cb5893124a759624c871ed29bc69835a471271966e0e91c49cba6593874126f260da95d04995cba468371255a6b2d1e0c495a9cb684731266972da11cc49568312c7ba4955b060c9ed2a55cb83127a4967205c96ce92593c61725b8a9471944e0adea51c653821b7a494f05c9ad6a251a6cb83594712596a32cde504968acb59374126a1b2d64dd049c5ba83694712715a2e8e51c49c58ba69374127216e9a4dd0495bc493a871265a1ca7296d0c16872a9c5b4035a1caa5712cc15bc4a389721659f2a2496d0c1587c4b3a612962d7129cc85a55bc4a38976125db2e0a5690c1587c4b3a6129632e8d5d184a55c3ab48976125dab20a56cd015873ac4b612960f2d15e984a5c5a3b4897612716628ed1c859cb8a3574612962f28d5d184a5 (by decide +kernel)
def part8_10 : List Key := [(2, 1, 2, 1, 2), (2, 1, 2, 2, 1), (2, 1, 3, 1, 1), (2, 2, 1, 1, 1), (2, 2, 1, 1, 2), (2, 2, 1, 2, 1), (2, 2, 2, 1, 1), (2, 3, 1, 1, 1), (3, 0, 1, 1, 1), (3, 0, 1, 1, 2), (3, 0, 1, 1, 3), (3, 0, 1, 2, 1), (3, 0, 1, 2, 2), (3, 0, 1, 3, 1), (3, 0, 2, 1, 1), (3, 0, 2, 1, 2), (3, 0, 2, 2, 1), (3, 0, 3, 1, 1), (3, 1, 1, 1, 1), (3, 1, 1, 1, 2), (3, 1, 1, 2, 1), (3, 1, 2, 1, 1), (3, 2, 1, 1, 1), (4, 0, 1, 1, 1), (4, 0, 1, 1, 2), (4, 0, 1, 2, 1), (4, 0, 2, 1, 1), (4, 1, 1, 1, 1), (5, 0, 1, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part8_10_ok : ∀ x ∈ part8_10, solved 8 x := by
  exact batch_ok _ _ 0x5769b38c4a1255da62cf1284957b698c3a41256dda630e90498675c4b3a921619d712cea485867c45b39a21619f116ce6885b867c45a3912619d712e8e4498675cb4a39216f219d6924c49b865c47a39126195f12e8e4498cb657a493126f2195e924c49c658a37b49125961e8f2d24496ac587b39412729961ece5049c576a38b4912715da28ed2449c5a768b394127295da2ce504967c4b359a82159d6f10e6a085675c4b39a8125adf1164e288567c4b35a891259d6f10ea2449675c4b3a89215adf1168e604957c46ba3982155daf10ea608557bc46a3892156df11a8e248576a35cb498215d9728d2e608576ca35b489215f1a8d6d22485c567b4a398217159ed28e6085c56b47a38921715ad1e8e248567c45ba3982159d6b12ce60856bac479382156adb11e4e0855c57ba369481255daf10e6a049576c43b9a821716e8de5a1049a76cb45938125d9728d26e049765a34c9b82169f2d1a560c49ac56b47938127159ed2a4e049c567ba4938216af159e520c49c561827b4a93559c710ae2a4d567c421b8a39714609ade924dc65a937b4812595eb24ed20496cb57a39841271aa4d6de1049ac76b459381271d96d2a4e049cba7659483126af1d96520c493761825c9ba45d944e4b22e917653921c8b4a4dc609b16e691bc65937a48127195e4ee92049c9b657a384126e7195e8e104976cb935a48125d9672ce92049769cb5a384125e5b2d68e104965c4b39a8712596a712ce085d6b9c4583712a66db1160dc4a965c4b3a89721596eb121e4c8565ac4b3892175ad712a0ca5c56bc4a3589721596e7121e8c85659c43b8a2175b2e8d611e4856c3ab458972159724ea1ed0856593a4c8b21758f2d1629e485c5b4a3689721715aad0e25c85c56b4a3897127296d1a0de48565c4b3a79821595eb12ce44a16bac459382176adb1164e085d6bc4a3597812596f26921cc49657c43b9a1285b2e8d6521c496c3ab45978125970e6ea1d0496573a4c9b12858f2d166a1c49 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma full8 : ∀ x ∈ grid 8, solved 8 x := by
  have eq : grid 8 = part8_0 ++ part8_1 ++ part8_2 ++ part8_3 ++ part8_4 ++ part8_5 ++ part8_6 ++ part8_7 ++ part8_8 ++ part8_9 ++ part8_10 := by decide +kernel
  rw [eq]
  intro x hx
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h|h
  · exact part8_0_ok _ h
  · exact part8_1_ok _ h
  · exact part8_2_ok _ h
  · exact part8_3_ok _ h
  · exact part8_4_ok _ h
  · exact part8_5_ok _ h
  · exact part8_6_ok _ h
  · exact part8_7_ok _ h
  · exact part8_8_ok _ h
  · exact part8_9_ok _ h
  · exact part8_10_ok _ h
def part9_0 : List Key := [(0, 0, 0, 0, 2), (0, 0, 0, 0, 3), (0, 0, 0, 0, 4), (0, 0, 0, 0, 5), (0, 0, 0, 0, 6), (0, 0, 0, 0, 7), (0, 0, 0, 0, 8), (0, 0, 0, 1, 2), (0, 0, 0, 1, 3), (0, 0, 0, 1, 4), (0, 0, 0, 1, 5), (0, 0, 0, 1, 6), (0, 0, 0, 1, 7), (0, 0, 0, 2, 2), (0, 0, 0, 2, 3), (0, 0, 0, 2, 4), (0, 0, 0, 2, 5), (0, 0, 0, 2, 6), (0, 0, 0, 3, 2), (0, 0, 0, 3, 3), (0, 0, 0, 3, 4), (0, 0, 0, 3, 5), (0, 0, 0, 4, 2), (0, 0, 0, 4, 3), (0, 0, 0, 4, 4), (0, 0, 0, 5, 2), (0, 0, 0, 5, 3), (0, 0, 0, 6, 2), (0, 0, 1, 0, 2), (0, 0, 1, 0, 3), (0, 0, 1, 0, 4), (0, 0, 1, 0, 5)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part9_0_ok : ∀ x ∈ part9_0, solved 9 x := by
  exact batch_ok _ _ 0x76a9cb8530125daa632d4c04976a98cb530215f1aa616c0c49c3ba9152847671642e8c611d9c98ba03174654ee6131e984955acb893124765a1eb2e54c0495a8cb07934616b21d0c6da549c7ba64985321715e6ea01904dc76ba9843521725d92ea0d485c65a987b4012596a61f2d004965ca98b704127196a62dc10497560129c8ba45d5a42070ae917569018c2b4a5d4049b26e291bc65987a4012719661ee90049c6b598a704126f196629c1049586702c1ba495619c832c6a515cb86021a49771404a2da925dc750126b8a9471d58206caa51c756018b2a4971c0496daa251a876cb59401261d972ea500498ca7659b04126b21d966c10496051c27ba49859701ec869261c76ba958031272ea5da14c0852bca94781635715d882e86611cba2179436856f004969e52192acb94781635559c32ca86611567cb20a1948714049a9e6e11c9ba84726531715daea610049c76ba94853125ee6131a94c49cba98657023172ea61d94804dcb6a985703125b2ea615c0c49c061b25a948771ac16886521dcb6a985703125b2ea615c0c4956cb02a1984755a832c86521d5a9cb02184766b004966e11d9b9c87426a51371942e8a461d1c98ba67435214b2612e99c4d5a8cb742695135962b2e41d0496a8cb57904126b21d09ac654dcba98765201372ea61d94804dcba98765203172ea61d58084dcba98765201372ea61d94804dcba98765203172ea61d58084d76a9cb8520135daa632d4804d76a98cb520315f1aa616c084dc2ba9153847671642e88611d9c98ba57034614ae6131e984d55acb892134765a1eb2e54804d5a8cb07924616b21d086da54dc7ba64985231715e6ea019049c76ba9842531725d92ea094c5cba98763512072ea61d944c81cba98765312072ea61d94c481cba98763512072ea61d944c81cba98765312072ea61d94c481c65a9873b120596a61f2c4c8165a987cb3120596a61f2cc481bc659873a120719661ee84c81c65987ba3120719661ee8c481a876cb53912061d972ea44c81876cb5a9312061db2d6a4c48192ba31c78654715daea604c81c97ba268145366c8c71e9a15186cb54a973215962b2e4c5c81658cba9731206299532e4dc85 (by decide +kernel)
def part9_1 : List Key := [(0, 0, 1, 0, 6), (0, 0, 1, 0, 7), (0, 0, 1, 1, 2), (0, 0, 1, 1, 3), (0, 0, 1, 1, 4), (0, 0, 1, 1, 5), (0, 0, 1, 1, 6), (0, 0, 1, 2, 2), (0, 0, 1, 2, 3), (0, 0, 1, 2, 4), (0, 0, 1, 2, 5), (0, 0, 1, 3, 2), (0, 0, 1, 3, 3), (0, 0, 1, 3, 4), (0, 0, 1, 4, 2), (0, 0, 1, 4, 3), (0, 0, 1, 5, 2), (0, 0, 2, 0, 2), (0, 0, 2, 0, 3), (0, 0, 2, 0, 4), (0, 0, 2, 0, 5), (0, 0, 2, 0, 6), (0, 0, 2, 1, 2), (0, 0, 2, 1, 3), (0, 0, 2, 1, 4), (0, 0, 2, 1, 5), (0, 0, 2, 2, 2), (0, 0, 2, 2, 3), (0, 0, 2, 2, 4), (0, 0, 2, 3, 2), (0, 0, 2, 3, 3), (0, 0, 2, 4, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part9_1_ok : ∀ x ∈ part9_1, solved 9 x := by
  exact batch_ok _ _ 0x87a9c46b502161ea53196c0498657ac4b02195a32d1d680865987cb46a5021661f1ad1680499658cb4a02176632d1a9481c569c873b4251a71a6d6129cc05c6587b4a02195b2e9215c08655c6ba489703172e9a60dc14855876cb0a43195b21cec2849658bca946731257196e291e404dc876ba4903155b21ced2849658acb9467312555a2b2d25cc05587cba4903165b21ce92c4965cba98657032172ea5e194c049c76ba953021859f2ea54c08617bca9452318671582c4e9e611cba50137948671404ede925a17acb94683125596b1e6c2104d657cba094318596a532de00c579ba84c63512715a6e91e004dc65ba94872135ee6131a94c49cba98763502172ea61d94c049cb6a985702135b2ea615c084dc061b35a948771ac168c6521dcb6a985702135b2ea615c084d56cb03a1984755a832cc6521d5a9cb03184766b004d66e11d9b9c87436a51271942e8e461d1c98ba67425314f2612e99c495a8cb743695125962b2e41d04d6a8cb57904136b21d0dac654976acb49580125daa722d5004976a9cb8540215db2d296420498c7ba465901261db26d168049876c49b5a02161db126d68085c76ba495801271da6e2950049c769ba85402171ee919642049786502c1ba495e19700ac6a517cb85021a4965e140b06d29a558c763b42a19721eda9164049c8752b1a4369721ed1a964085c68a9475b0125a1eb2d164049687cb4a5902171aa5215c2c49cba98765023172ea5e194804dc76ba95203185d72ea5880c615bca94732186719d6c0a86611c765ba09431871940ac6925e15acb9478213659eb166c21049576cba09431859ea532d6008559ba84c72613715e6e9218c05c76ba948531256e6131e9884d6cba9875301272ea61d94c049cba9867530215b2ea615c0c496cba9875301272ea61d94c049cba9867530215b2ea615c0c4950cb63a1984761ea72d94c0495a9cb08634715b21ea56c0c495cba639128477166da281d04dc98ba63124755ae613169cc49a8cb7456932161d972ea40c855a6cb80943175aa1d32e54c49cba98765301272ea61d94c049cba98765302172ea61d580c49cba98765301272ea61d94c049cba98765302172ea61d580c49 (by decide +kernel)
def part9_2 : List Key := [(0, 0, 3, 0, 2), (0, 0, 3, 0, 3), (0, 0, 3, 0, 4), (0, 0, 3, 0, 5), (0, 0, 3, 1, 2), (0, 0, 3, 1, 3), (0, 0, 3, 1, 4), (0, 0, 3, 2, 2), (0, 0, 3, 2, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part9_2_ok : ∀ x ∈ part9_2, solved 9 x := by
  exact batch_ok _ _ 0x567cb49a8031559f26d22804d5986cb4a031755b2d26a0c1c597c652b4381a719d52e62804dc9867b4a0315672e91a1c0c55576013c8ba4955d8304ee2a515cb70138a49655c04f22d29a587c652b43a19715eda922404dc7683b1a4259715ed1aa240c5c65a9478b013595eb2d22404d657cb4a8903171aa5161c2c4d6051c37ba49859701ecc69261c76ba958021372ea5da1480c53bca94781625715d8c2e86611cba3179426856f004d69e52193acb94781625559c32ce86611567cb30a194871404da9e6e11c9ba84736521715daea61004dc76ba94852135ee6131a9484d (by decide +kernel)
def part9_3 : List Key := [(0, 0, 3, 3, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part9_3_ok : ∀ x ∈ part9_3, solved 9 x := by
  intro x hx; rw [part9_3,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨2,0x501a98d7c6b45442a61daf711150a9876bcd4400c800cb13c56719b834da6d864d61e9335c5193687ad4b400c800cb1396cb478a03158030000ca8f1a32d1d6808660002003272e8145a5e336d1150a9876cbd44416a61d92f71cb65a9483071800c800cb13b5193687ad4c6d864d61eb711cb65a9483071800c800cb137c983a64125b8030000ca8f2b1949e504e2e0002003272c00c808ead36c5718b43ad96dc60da965335c61835a79d4b400c800cb131a32d1d6808660002003272c1462a59f712db61835a79d4c6d460da9e7711cb65a9483071800c800cb132b1949e504e2e0002003272c00c8047ad3a6cb4785031980a6000ca4f1e32d196808660002003262ddb2d0768e561ab0157948dc6405db296762d100320032c4c68cb475a02198000800c9cb0516a978dc4b468cb475a02198000800c9cb0176ba59d8c44055ee9a76131cb65a9483071800c800cb132b1949e504e2e0002003272c0240047ad31e32d196808660002003262ea32d1e540c5a0354003283c78cb456a02198000800c94b78cb416a5209830c000c88778cb406a52198323800c883,by decide +kernel⟩
  · exact ⟨2,0x501a987d6c4b5442a61daf711ca9b47860315800c800cb13601cd59ba3875a61eb12c0c5600320032a3c8657ac4b02198000800c9cb05a16978cdb45ea712e180c5600320032b4dc0735aae4e152195eb12c08660002003272c2a5461db36d17a9c4b860315800c800cad36a875c4b03198047800ca4f21d5ab12c08660002003262dc69b2d364e1561ab47cd938572a6d1e180c5600320032c4c8657ac4b02198000800c9cb0a951687cdb448657ac4b02198000800c9cb7a9c4b8603158024000cad321d5ab12c08660002003262e2a5d712c0c5a0268003283c8765ac4b02198000800c94b8761ac4b520981cd000c8878760ac4b521981e4800c883,by decide +kernel⟩
  · exact ⟨0,0x15eb1a52e0c05,by decide +kernel⟩
  · exact ⟨0,0x171ee91a60c05,by decide +kernel⟩
def part9_4 : List Key := [(0, 0, 4, 0, 2), (0, 0, 4, 0, 3), (0, 0, 4, 0, 4), (0, 0, 4, 1, 2), (0, 0, 4, 1, 3), (0, 0, 4, 2, 2), (0, 0, 5, 0, 2), (0, 0, 5, 0, 3), (0, 0, 5, 1, 2), (0, 0, 6, 0, 2), (0, 1, 0, 0, 2), (0, 1, 0, 0, 3), (0, 1, 0, 0, 4), (0, 1, 0, 0, 5), (0, 1, 0, 0, 6), (0, 1, 0, 0, 7), (0, 1, 0, 1, 2), (0, 1, 0, 1, 3), (0, 1, 0, 1, 4), (0, 1, 0, 1, 5), (0, 1, 0, 1, 6), (0, 1, 0, 2, 2), (0, 1, 0, 2, 3), (0, 1, 0, 2, 4), (0, 1, 0, 2, 5), (0, 1, 0, 3, 2), (0, 1, 0, 3, 3), (0, 1, 0, 3, 4), (0, 1, 0, 4, 2), (0, 1, 0, 4, 3), (0, 1, 0, 5, 2), (0, 1, 1, 0, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part9_4_ok : ∀ x ∈ part9_4, solved 9 x := by
  exact batch_ok _ _ 0xa8cb7465932161e9b2d4c2485587cba9436206b21d196ca4c576acb49580215daa722d5008576ca98b450215f1aa62d140858602517c9ba4619e540b06e918679520c1b4a619e548306d29b9c873564a127166ca129cd81c7b698a4502172dda629140852c5ba48907365a1f00856e9255cb208a4379641b2d229e48555bca94821736716ca29da500dcba518243796572e9225cc4995acb948217365a1eb2d164085587cba496302632a515ec4d896502c17ba49872e9661d8804dcb7a986503125f2ea61940c497bca94513682716dc80da9261cba2073694854b2e9165e00d97acb945836125d9680b2e45215a9cb7843620572a51e2cc499c9ba847562317166de298900dc76ba495831272e611d68d885cba98765023172e9a61d408c5cba98765031272ea61d5880c5c620b35a948772e9a61d408c5cba98765031272ea61d5880c552cba063948761e9a72d408c587acb96503124b2a5162dc0d9b9c87465a231715a482ea0d1dc98ba57412635b2612e95cc49a8cb7465923161e9b2d4824c5587cba9426306b21d196ce485cba98765032172ea61d940c85cba98765031272ea61d58c085cba98765032172ea61d940c85cba98765031272ea61d58c08576a9cb8503215daa632d40c8576a98cb503125f1aa616cc085c5ba219387467164ae80e11d9c98ba572146366c8c3229d195a8cb745693125a1eb2e540c855a8cb37904626b0c8162de59197ba64c58321715e6ea0d9081c95ba738412666dd93168e085c65a987b4013596a61f2d004d65ca98b704137196a62dc104d765cb49a80135d96722e9004d7659cb8a40315db2d16a4204d7560139c8ba45d5a42070ee917569018c3b4a5d404db26e291bc65987a4013719661ee9004dc6b598a704136f196629c104d8756c4ab903161d5932a6c04d8a975c4b03166a32d1e540c598c7ba469501361db16d26804d876c45b9a03161db116e680c5c76ba459801371d96e2a5004dc765ba89403171ee91a54204d586703c1ba495619cc32c6a515cb86031a49771404e2da925dc750136b8a9471d58206cea51c756018b3a4971c04d6daa251a876cb59401361d972ea5004d8ca7659b04136b21d966c104d (by decide +kernel)
def part9_5 : List Key := [(0, 1, 1, 0, 3), (0, 1, 1, 0, 4), (0, 1, 1, 0, 5), (0, 1, 1, 0, 6), (0, 1, 1, 1, 2), (0, 1, 1, 1, 3), (0, 1, 1, 1, 4), (0, 1, 1, 1, 5), (0, 1, 1, 2, 2), (0, 1, 1, 2, 3), (0, 1, 1, 2, 4), (0, 1, 1, 3, 2), (0, 1, 1, 3, 3), (0, 1, 1, 4, 2), (0, 1, 2, 0, 2), (0, 1, 2, 0, 3), (0, 1, 2, 0, 4), (0, 1, 2, 0, 5), (0, 1, 2, 1, 2), (0, 1, 2, 1, 3), (0, 1, 2, 1, 4), (0, 1, 2, 2, 2), (0, 1, 2, 2, 3), (0, 1, 2, 3, 2), (0, 1, 3, 0, 2), (0, 1, 3, 0, 3), (0, 1, 3, 0, 4), (0, 1, 3, 1, 2), (0, 1, 3, 1, 3), (0, 1, 3, 2, 2), (0, 1, 4, 0, 2), (0, 1, 4, 0, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part9_5_ok : ∀ x ∈ part9_5, solved 9 x := by
  exact batch_ok _ _ 0x8603517c9ba4619e540f06e918679530c1b4a619e54c306d29b9c872564a137166ce129c981c7b698a4503172dda629140c5a85762c4390b5e1b2ad25404d7a986c4b031569f2d22580c55985762c43b0a5a1f26d29404d58793c0b426a5a32d1ea540c5bc93518a472671626dce90981c8793b4a1265626e931cd88553c5ba48907265a1f00c56e9255cb308a4279641b2d229e4c555bca94831726716ce29da5009cba518342796572e9225c84d95acb948317265a1eb2d1640c5587cba496203632a515ec498d7a5983c4260b5dab1652e0c059768ac4b02155e72d21a808559c5ba47830265db166e02904d7986cb4a03155d660f12c09a99bca745832167166de91a0c09c769358b124a5e6e9320d88558c5ba472309659f0144e2d2a56cb51038a49755b2d1e8244e18bca945736127162de91a4c09cba5183427965e2e9324d88558acb9457361259eb226c1504d576cba4982035e2a532cd88556503c17ba49872e9661d8c049cb7a986502135f2ea6194084d7bca94512683716dcc09a9261cba3072694854f2e9165e00997acb945826135d9680f2e45215a9cb7842630572a51e2c84d9c9ba847563217166de298d009c76ba495821372e611d6898c587acb496501261eb26d19404987a9cb46502161f2d29a41449695873c42b0a661f1ad29404959862c0b437a6632d1e994085bc62519a48377165ae0a90dc1c9862b4a137565ae93209cc556c5ba473209861f01449ad2a56cb518a437905632d1e8244996bca94582713715ae291e480dcba51824369761ae93249cc556acb9458271361eb1a6c15049587cba49630261aa532c9cc55cba97865032172e9a5e140c85cb7a9863021572ea61d58c085c573b162a498716dda8c09261cba51037948659ee9324e08557acb94583612661dab2d40c855a9cb730248659ea532ce0855c9ba84657321715e6e9218c81c76ba493821572e611d68d885cba98765032172e9a61d40c85cba98765021372ea61d58c085c630b25a948772e9a61d40c85cba98765021372ea61d58c08553cba062948761e9a72d40c8587acb96502134f2a5162dc099b9c87465a321715a4c2ea091dc98ba57413625b2612e95c84d (by decide +kernel)
def part9_6 : List Key := [(0, 1, 4, 1, 2), (0, 1, 5, 0, 2), (0, 2, 0, 0, 2), (0, 2, 0, 0, 3), (0, 2, 0, 0, 4), (0, 2, 0, 0, 5), (0, 2, 0, 0, 6), (0, 2, 0, 1, 2), (0, 2, 0, 1, 3), (0, 2, 0, 1, 4), (0, 2, 0, 1, 5), (0, 2, 0, 2, 2), (0, 2, 0, 2, 3), (0, 2, 0, 2, 4), (0, 2, 0, 3, 2), (0, 2, 0, 3, 3), (0, 2, 0, 4, 2), (0, 2, 1, 0, 2), (0, 2, 1, 0, 3), (0, 2, 1, 0, 4), (0, 2, 1, 0, 5), (0, 2, 1, 1, 2), (0, 2, 1, 1, 3), (0, 2, 1, 1, 4), (0, 2, 1, 2, 2), (0, 2, 1, 2, 3), (0, 2, 1, 3, 2), (0, 2, 2, 0, 2), (0, 2, 2, 0, 3), (0, 2, 2, 0, 4), (0, 2, 2, 1, 2), (0, 2, 2, 1, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part9_6_ok : ∀ x ∈ part9_6, solved 9 x := by
  exact batch_ok _ _ 0xc693518b4a2755a722d1e8c095876cb4a92036272d1a8c49d59bca8467321571a552e1e8c09c65b49a831275b2e92560c49d563072c8ba4955b1cc0a2d2a55cb30728a4964d72d1a9e40a18bca946725137196e291e4c09cba826741593632e91a5449cd8acb9467251355ab226dcd009563cb4a890275b2a5216c84ddc67251ab493855a9f24ad0e015a972c4b038669f2d1a484e15c672519b4a38559f26d22880d5986cb4a730265f2d1a884e157bca946823157196e6921c80dc65b47a921385b2e91d6484e15683c072b4a955b21ecc092a5cb6a985731205e32d168e48198bca946735127195ce0ac2a51cba836941572632e91a544dc98acb9467351255a2b2d25cc8156acb89437205b2a5216cc49d6730c25ba49872e9e61940c85cb6a985731205b2ea615cc4817bca94682513715acc09ea521cba7269415834f2e9165a009d7acb94682513595e8c32e492167acb302948569db2d40a520dc9ba84675312715a6e921cc81c65ba94831275ae613168c49d5c6ba429830755ab0a52e0dc187a9cb46051261f2d29a540855c6ba492873055b0a6e1e900d5986cb4a730255b2d26a0dc81b9c8736a45127196e69209c0dc65b49a831275b2e92560c49d562073c8ba4955b1c80e2d2a55cb20738a4964972d1a9e40e18bca946735127196e291e480dcba836741592632e91a544dc98acb9467351255ab226dc900d562cb4a890375b2a5216cc49d6720c35ba49872e9e619408c5cb6a985721305b2ea615c84c17bca94683512715ac80dea521cba7369415824b2e9165a00dd7acb94683512595e8832e4d2167acb203948569db2d40e5209c9ba84675213715a6e921c8c1c65ba94821375ae61316884ddcba98657301272ea61d940c85cb6a985731205b2ea615cc481c263b05a948771ac9680e521dcb6a985731205b2ea615cc48156cb30a2984755a8f2c0a521d5a9cb30284766b0c8166e11d9c9ba846753127158ee824a1d1c65ba93841276f0c8165a29d186cba95743205962b2e4dd0816a8cb5793420629b2d5e4d08176acb49580315daa722d500c576ca98b450315f1aa62d140c5876cb49a501361db26d29404d8769cb4a503161f2d1aa4144d (by decide +kernel)
def part9_7 : List Key := [(0, 2, 2, 2, 2), (0, 2, 3, 0, 2), (0, 2, 3, 0, 3), (0, 2, 3, 1, 2), (0, 2, 4, 0, 2), (0, 3, 0, 0, 2), (0, 3, 0, 0, 3), (0, 3, 0, 0, 4), (0, 3, 0, 0, 5), (0, 3, 0, 1, 2), (0, 3, 0, 1, 3), (0, 3, 0, 1, 4), (0, 3, 0, 2, 2), (0, 3, 0, 2, 3), (0, 3, 0, 3, 2), (0, 3, 1, 0, 2), (0, 3, 1, 0, 3), (0, 3, 1, 0, 4), (0, 3, 1, 1, 2), (0, 3, 1, 1, 3), (0, 3, 1, 2, 2), (0, 3, 2, 0, 2), (0, 3, 2, 0, 3), (0, 3, 2, 1, 2), (0, 3, 3, 0, 2), (0, 4, 0, 0, 2), (0, 4, 0, 0, 3), (0, 4, 0, 0, 4), (0, 4, 0, 1, 2), (0, 4, 0, 1, 3), (0, 4, 0, 2, 2), (0, 4, 1, 0, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part9_7_ok : ∀ x ∈ part9_7, solved 9 x := by
  exact batch_ok _ _ 0xc7658ba4932071d962d2a4c81c7b658a4392072dd96290e481875cb46a290361d5932a6c80d8756cb4a293061f2d169a480d6520938c7ba45961e4830ee916587902c3b4a5961e40b0ed29c7658ba4923071d962d2a48c1c7b658a4293072dd96290a4c1568730c2ba4955a1c0f2caa515cb68302a497714c81ae2925dc573206b8a94715d8e0ac2a51c576328b0a49714c81edaa251a876cb59432061d972ea50c818ca7659b34206b21d966cd081576cb4a3982055db2ad24e0095a976c4b82036972d1e5a080dc7a361954b2855e993262cc09576c4ab938206972d1e5a0c095c6ba4793802559f26d228c09563c47b9a02855b2d1ea4e081b7c651934a28719d52e628c09c675ba49382071ae91e560c09c78261a54b3955db2ad26080d576c48ba29306172d1e9a480d67935082cb4a59d60e4b02e916759328c0b4a59d64ca302d299bca74863125719ed652a0c81c675ba493820719d6e924e081573062c8ba4955db0c0a2e9255cb30728a4964d72d1e9a40a1c630827b5a94719d60c2caa51c675803b2a49719d600eca92565cb7a948320595eb2d260c8165acb79438205a972de50e081576cb4a2983055db2ad24a00d5a976c4b83026972d1e5a0c095c6ba4792803559f26d22880d562c47b9a03855b2d1ea4a0c1b7c651924a38719d52e62880dc675ba49283071ae91e56080d572063c8ba4955db080e2e9255cb20738a4964972d1e9a40e1c620835b7a947195e082cea51c657802b3a497195e00ace92565cb7a948230595eb2d2608c165acb79428305a972de50a0c16352c07ba4985970dec0a9261c76ba958312072ea5da144c09c56730b2a9487159c0ee8a611cba5630294876f0c8169a521dc763205ab9845d94f2c28a611765cb03a294871cc81a966e119c57ba684320715daea610c81cb95768a342066f15da28d0815c6ba439820755ab0e52e09c187a9cb46051361f2d29a540c5c6a3519b482755a6b20ed09c1598a3c4b027666b2d1a0c49d55c6ba493872055b0e6e1e90095986cb4a720355b2d26a09cc1b9c8726a45137196e6920dc09c65b49a821375b2e9256084dd5c6ba489732055ab22d1e4c09587a369c024b62b2d1a4c49d5 (by decide +kernel)
def part9_8 : List Key := [(0, 4, 1, 0, 3), (0, 4, 1, 1, 2), (0, 4, 2, 0, 2), (0, 5, 0, 0, 2), (0, 5, 0, 0, 3), (0, 5, 0, 1, 2), (0, 5, 1, 0, 2), (0, 6, 0, 0, 2), (1, 0, 0, 0, 2), (1, 0, 0, 0, 3), (1, 0, 0, 0, 4), (1, 0, 0, 0, 5), (1, 0, 0, 0, 6), (1, 0, 0, 0, 7), (1, 0, 0, 1, 2), (1, 0, 0, 1, 3), (1, 0, 0, 1, 4), (1, 0, 0, 1, 5), (1, 0, 0, 1, 6), (1, 0, 0, 2, 2), (1, 0, 0, 2, 3), (1, 0, 0, 2, 4), (1, 0, 0, 2, 5), (1, 0, 0, 3, 2), (1, 0, 0, 3, 3), (1, 0, 0, 3, 4), (1, 0, 0, 4, 2), (1, 0, 0, 4, 3), (1, 0, 0, 5, 2), (1, 0, 1, 0, 2), (1, 0, 1, 0, 3), (1, 0, 1, 0, 4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part9_8_ok : ∀ x ∈ part9_8, solved 9 x := by
  exact batch_ok _ _ 0x53cba162948761e9a72d44c8187acb96512034f2a5162dc499bc316259a874715a4c6ea091dc69ba312847565b2e944a11cd58cb74a9632161e9b2d4c6481587cba94362156a1d32e4d88576acb49581205daa722d5048176ca98b451205f1aa62d144816850127c9ba45a1e45430ae916879105c2b4a5a1e44170ad29cb5a942873167166ca129cd85c7b698a4512072dda629144812c5ba489173661db14086e9255cb218a437965632d1e9a4085cb5a94827631716ca29da504dc875ba496312716e9225cd8855acb948276315a1eb2d164481587cba496312632a515ed8c496150c27ba49872e9661d8840dcb7a986513025f2ea61944c09c52173b6a948716dc84da9261cba2173694854b2e9165e04d9ca598427b61359c69432e49215a9cb7843621496a532de04d9c9ba845726137166de298904dc52ba497813672e6115e9884dcba98765123072e9a61d448c1cba98765130272ea61d5884c1c621b35a948772e9a61d448c1cba98765130272ea61d5884c152cba163948761e9a72d448c187acb96513024b2a5162dc4d9bc216359a874715a486ea0d1dc69ba213847565b2e944e11c958cb74a9623161e9b2d4864c1587cba94263156a1d32e498c5cba98765132072ea61d944c81cba98765130272ea61d58c481cba98765132072ea61d944c81cba98765130272ea61d58c48176a9cb8513205daa632d44c8176a98cb513025f1aa616cc481c5ba219387467164ae84e11d9c98ba213746566c8c7229d195a3cb215897645a1eb2e544c815a8cb37914626b0c8562de5917cba98564321715e6ea0d9085c97ba56834215e72e95a0d085c65a987b4320596a61f2d0c8165ca98b734207196a62dcd08176598cb4a3205d966312e8c8176c598b43a205f19662d0e88176598cb4a2305d966312e88c176c598b42a305f19662d0a8c15763209c8ba455da4e0b02e915769328c0b4a55cc81b26e291bc65987a4320719661ee90c81c6b598a734206f196629cd081875cb46a390261d5932a6cc098756cb4a392061f2d169a4c09875cb46a932061d71a92e4c818756cb4a392061d5b2d28e4816830925c7ba45a15e4c30ae916857903c2b4a5a15e40f0ad29 (by decide +kernel)
def part9_9 : List Key := [(1, 0, 1, 0, 5), (1, 0, 1, 0, 6), (1, 0, 1, 1, 2), (1, 0, 1, 1, 3), (1, 0, 1, 1, 4), (1, 0, 1, 1, 5), (1, 0, 1, 2, 2), (1, 0, 1, 2, 3), (1, 0, 1, 2, 4), (1, 0, 1, 3, 2), (1, 0, 1, 3, 3), (1, 0, 1, 4, 2), (1, 0, 2, 0, 2), (1, 0, 2, 0, 3), (1, 0, 2, 0, 4), (1, 0, 2, 0, 5), (1, 0, 2, 1, 2), (1, 0, 2, 1, 3), (1, 0, 2, 1, 4), (1, 0, 2, 2, 2), (1, 0, 2, 2, 3), (1, 0, 2, 3, 2), (1, 0, 3, 0, 2), (1, 0, 3, 0, 3), (1, 0, 3, 0, 4), (1, 0, 3, 1, 2), (1, 0, 3, 1, 3), (1, 0, 3, 2, 2), (1, 0, 4, 0, 2), (1, 0, 4, 0, 3), (1, 0, 4, 1, 2), (1, 0, 5, 0, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part9_9_ok : ∀ x ∈ part9_9, solved 9 x := by
  exact batch_ok _ _ 0x76acb49581305daa722d504c176ca98b451305f1aa62d144c1876cb49a510361db26d29440d8769cb4a513061f2d1aa4540d6850137c9ba45a1e45430ee916879105c3b4a5a1e44170ed29cb5a943872167166ce129c985c7b698a4513072dda629144c1a85762c4391b5e1b2ad25440d7a986c4b130569f2d22584c15985762c43b1a5a1f26d29440d58793c1b426a5a32d1ea544c1bc93518a472671626dce90985c8793b4a1265626e931cd88553c5ba489172661db140c6e9255cb318a427965632d1e9a40c5cb5a94837621716ce29da5049c875ba496213716e9225c98c55acb948376215a1eb2d1644c1587cba496213632a515ed884d7a5983c4261b5dab1652e0c419768ac4b12055e72d21a848159c5ba47831265db166e06900d7986cb4a13055d660f12c49a9cb5a947863217166de91a0c49c769358b124a5e6e9320d88558c5ba472319659f0540e2d2a56cb50138a49755b2d1e8640e18bca945736127162de91a4c49c765ba498213716e9225cd8858acb9457361259eb226c5500d576cba498213632a515ed8c496150c37ba49872e9661d8c409cb7a986512035f2ea6194480dc53172b6a948716dcc49a9261cba3172694854f2e9165e0499ca598437b61259c69432e4d215a9cb78426314d6a532de0499c9ba845736127166de298d049c53ba497812672e6115e98c4987acb496510261eb26d19440987a9cb46512061f2d29a45409695873c42b1a661f1ad29440959862c1b437a6632d1e994481bc62519a48377165ae0a90dc5c9862b4a137565ae93209cc556c5ba473219861f194086d2a56cb508a437915632d1e9a40856bca94582713715ae291e484dc875ba496312716e91a609cc56acb9458271361eb1a6c55009587cba4963125b2a5162dc84dcba97865132072e9a5e144c81cb7a9863120572ea61d58c481c573b162a498716dda8c49261cba50731948659ee9324e085565cb73a12948661dab2d44c815a9cb73124865f2a515ae0c49c9ba84576321715e6e9218c85c59ba7843621716612e9cd885cba98765132072e9a61d44c81cba98765120372ea61d58c481c631b25a948772e9a61d44c81cba98765120372ea61d58c481 (by decide +kernel)
def part9_10 : List Key := [(1, 1, 0, 0, 2), (1, 1, 0, 0, 3), (1, 1, 0, 0, 4), (1, 1, 0, 0, 5), (1, 1, 0, 0, 6), (1, 1, 0, 1, 2), (1, 1, 0, 1, 3), (1, 1, 0, 1, 4), (1, 1, 0, 1, 5), (1, 1, 0, 2, 2), (1, 1, 0, 2, 3), (1, 1, 0, 2, 4), (1, 1, 0, 3, 2), (1, 1, 0, 3, 3), (1, 1, 0, 4, 2), (1, 1, 1, 0, 2), (1, 1, 1, 0, 3), (1, 1, 1, 0, 4), (1, 1, 1, 0, 5), (1, 1, 1, 1, 2), (1, 1, 1, 1, 3), (1, 1, 1, 1, 4), (1, 1, 1, 2, 2), (1, 1, 1, 2, 3), (1, 1, 1, 3, 2), (1, 1, 2, 0, 2), (1, 1, 2, 0, 3), (1, 1, 2, 0, 4), (1, 1, 2, 1, 2), (1, 1, 2, 1, 3), (1, 1, 2, 2, 2), (1, 1, 3, 0, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part9_10_ok : ∀ x ∈ part9_10, solved 9 x := by
  exact batch_ok _ _ 0xcb5a64938127716da6a1cd049c985ba467213672e91619c84dac5b846932175e172ad25804d587a369c124b62b2d164dc8599c5ba468371261d726d29804d5cb6193428a76272d168dc859cb5a9486732171662d299cc85c875ba469213716e925a0dc857c5ba43128965e315ac0c52a5cb8a957602135972d1e8244e1cb5a948673217162da925c8c5c87b45a69213632e91659c84d5acb9486732161dab2d1644c1587cb4a69213572a521ac9cc5c57261ab49386629b12dd40495a972c4b138669f2d164a0c597c5ba469281362571ed2980495cb6192437a865f2d168a0c59cb5a74968231715e6d29a08c5c985ba467312716e91da4a0c55683c172b4a972e9e61944c81cb8a967312055e32d168e4859cb5a947683217162da925cc85c87b45a39216632e91659cc495acb947683216a61f2d944c81587cb4a39216572a521acdc856cba9875132072e9e61944c81cba9867512035b2ea615cc481c57261b3a948716d9c84e9261cba7261394855f2e9165a084dca598476b3216629f2d944c815a9cb68413725d6a532da084dc9ba845673217165ee98e1085c57ba496821372e6115a8dc85ca5983674b1261eb26d1584818cb7a964512061f2d29a544816c5ba49218375e6181470ae915cb6192438a75972d26a0c49dcb5a64928137716da6a1c904dc985ba467312672e91619cc497c5ba46138925e315ac0852a5cb8a957603125972d1e8244a1cb5a948672317162da925cc85c87b45a69312632e91659cc495acb9486723161dab2d164481587cb4a69312572a521acdc856cba9875123072e9e619448c1cba9867513025b2ea615c84c1c57361b2a948716d9cc4a9261cba7361294855f2e9165a0c49ca598476b2316629f2d9448c15a9cb68412735d6a532da0c49c9ba845672317165ee98a10c5c57ba496831272e6115a89cc56cba9875132072ea61d944c81cba9867513025b2ea615cc4816cba9875132072ea61d944c81cba9867513025b2ea615cc48156cb31a2984761ea72d944c815a9cb68314725b21ea56cc481b9c87456a3217166da28dd085c56ba9384127716612e99cc49a8cb7456932161d972ea4c4095a6cb83941276b21d15ace485 (by decide +kernel)
def part9_11 : List Key := [(1, 1, 3, 0, 3), (1, 1, 3, 1, 2), (1, 1, 4, 0, 2), (1, 2, 0, 0, 2), (1, 2, 0, 0, 3), (1, 2, 0, 0, 4), (1, 2, 0, 0, 5), (1, 2, 0, 1, 2), (1, 2, 0, 1, 3), (1, 2, 0, 1, 4), (1, 2, 0, 2, 2), (1, 2, 0, 2, 3), (1, 2, 0, 3, 2), (1, 2, 1, 0, 2), (1, 2, 1, 0, 3), (1, 2, 1, 0, 4), (1, 2, 1, 1, 2), (1, 2, 1, 1, 3), (1, 2, 1, 2, 2), (1, 2, 2, 0, 2), (1, 2, 2, 0, 3), (1, 2, 2, 1, 2), (1, 2, 3, 0, 2), (1, 3, 0, 0, 2), (1, 3, 0, 0, 3), (1, 3, 0, 0, 4), (1, 3, 0, 1, 2), (1, 3, 0, 1, 3), (1, 3, 0, 2, 2), (1, 3, 1, 0, 2), (1, 3, 1, 0, 3), (1, 3, 1, 1, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part9_11_ok : ∀ x ∈ part9_11, solved 9 x := by
  exact batch_ok _ _ 0xac5b849731265e2b1ad164c8178a6cb4593025e32d1968e4816c8ba47593205a1f16d2a4c81689c47b5a2035a32d1e964c09cb5a849761237162e5d2984c9c876ba459302722e91d58e481c85761a24b395e1ab12d648c178a6cb4593025e32d1968a4c16c8ba47592305a1f16d2a48c1689c47b5a3025a32d1e96480dcb5a849761327162e5d29848dc876ba459203722e91d58a4c1768530c2ba495da170c2caa517cb65302a4985d94c30ad2a25cb8a94756320721eda9164c81c87b46a59302721ed1a964c09c68a9475b3205a1eb2d164c81687cb4a5930271aa5215cec81ca59827b46135db16ae60d009576c4ab921385d72d29a484e1ac5b947832165daa712d60c81576c4ab931285d72d29a4c4a19c5ba47826135da716d2a08c15cb9278416a36572d1e984a0dcb5a94786213716e5e98e1085c765ba4931285f2e915a4c4a18c5ba47923165da2b12d648c1576c48ba21395d72d21a884e59c5ba47836125da716d2a0c815cb937a416826572d1e984e09cb5a94786312716612dda8c85c765ba4931285f2e915a4c4a18c5ba47926135db16080ed2a55cb827a4169361f2d1a96480dcb5a94786312716e1e98e5085c765ba493128716e91e584e095acb9478631259ea32d4e5081576cba4931285f2a515acc4a1ca59837b46125db16ae60900d576c4ab931285d72d29a4c4a19c5ba47836125da716d2a0c815cb9378416a26572d1e984e09cb5a94786312716e5e98a10c5c765ba4921385f2e915a484e18c5ba47936125db160c0ad2a55cb837a4169261f2d1a964c09cb5a94786213716e1e98a50c5c765ba492138716e91e584a0d5acb9478621359ea32d4a50c1576cba4921385f2a515ac84e1cba98765301272ea5e1940c85c76ba95031285d72ea580c4a1cb5a9478631271d96cc28a611c765ba39412871d4c2ca925a15acb9478631259eb166ce1081576cba39412859ea532d60c09c5ba94786312715e6e92184c9c76ba94831255ee6131a8c495ca5982674b1361eb26d1584c18cb7a964513061f2d29a544c1c5a3619b4827661db12e9404d598a3c4b127666b2d160dc8596c5ba49318275e6181470ee915cb6193428a75972d26a084dd (by decide +kernel)
def part9_12 : List Key := [(1, 3, 2, 0, 2), (1, 4, 0, 0, 2), (1, 4, 0, 0, 3), (1, 4, 0, 1, 2), (1, 4, 1, 0, 2), (1, 5, 0, 0, 2), (2, 0, 0, 0, 2), (2, 0, 0, 0, 3), (2, 0, 0, 0, 4), (2, 0, 0, 0, 5), (2, 0, 0, 0, 6), (2, 0, 0, 1, 2), (2, 0, 0, 1, 3), (2, 0, 0, 1, 4), (2, 0, 0, 1, 5), (2, 0, 0, 2, 2), (2, 0, 0, 2, 3), (2, 0, 0, 2, 4), (2, 0, 0, 3, 2), (2, 0, 0, 3, 3), (2, 0, 0, 4, 2), (2, 0, 1, 0, 2), (2, 0, 1, 0, 3), (2, 0, 1, 0, 4), (2, 0, 1, 0, 5), (2, 0, 1, 1, 2), (2, 0, 1, 1, 3), (2, 0, 1, 1, 4), (2, 0, 1, 2, 2), (2, 0, 1, 2, 3), (2, 0, 1, 3, 2), (2, 0, 2, 0, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part9_12_ok : ∀ x ∈ part9_12, solved 9 x := by
  exact batch_ok _ _ 0x5acb9468371255ab226dcd049563cb4a89127572a51a2dcc49c57261ab493855a9f24ad0e055a972c4b138669f2d164a0c597c5ba4692813559f26d22884d5986cb4a731255b2d1ea4a0c57c6ba45928137196e6921c84dc65b47a928315f2e91a56084d5683c172b4a955b21ecc492a5cb6a985730215e32d168e4859c6835172ba497195ce0ac6a51c658327b1a4971960c9ec69255acb9468732155a2b2d25cc8556acb894372155aa532e0dc856731c25ba49872e9e61944c81cb6a985730215b2ea615cc085c53162b7a948715acc49ea521cba3152794864f2e9165a049dc631725ab984595e8c72e492167acb312948569db2d44a520dc5ba69847321715a6e921cc85c59ba68437217256e9a10dc855c6ba429831755ab0a52e0dc587a9cb46150261f2d29a544815c6ba492873155b0a6e1e904d5986cb4a731255b2d26a0dc85c65ba49287317196e69209c4dc9865b4a7312672e91a15cc49562173c8ba4955b1c84e2d2a55cb21738a4964972d1a9e44e1cb6a945827137196e291e484dc62b45a8913771ae916609cc55acb9468271355ab226dc904d562cb4a89137572a51a2dc84d6721c35ba49872e9e619448c1cb6a985720315b2ea615c80c5c52163b7a948715ac84dea521cba2153794864b2e9165a04ddc621735ab984595e8872e4d2167acb213948569db2d44e5209c5ba69847231715a6e921c8c5c59ba68427317256e9a109cc5cba98657310272ea61d944c81cb6a985730215b2ea615cc085c263b15a948771ac9684e521dcb6a985730215b2ea615cc08556cb31a2984755a8f2c4a521d5a9cb31284766b0c8566e11d9bc532169a8747158ee864a1d1c56ba13928476f0c8565a29d186cba95743215962b2e4dd0856a8cb5793421629b2d5e4d08576acb49583205daa722d50c8176a9cb8543025db2d2964e081876cb495a32061db26d168c818769cb45a30261f2d1964e881876cb495a23061db26d1688c18769cb45a20361f2d1964a8c18c7ba465932061db26d168c81876c49b5a30261db126d68c09c76ba495832071da6e2950c81c769ba85430271ee91964e081c85761a34b295e1ab12d64c8178a6cb4592035e32d1968e481 (by decide +kernel)
def part9_13 : List Key := [(2, 0, 2, 0, 3), (2, 0, 2, 0, 4), (2, 0, 2, 1, 2), (2, 0, 2, 1, 3), (2, 0, 2, 2, 2), (2, 0, 3, 0, 2), (2, 0, 3, 0, 3), (2, 0, 3, 1, 2), (2, 0, 4, 0, 2), (2, 1, 0, 0, 2), (2, 1, 0, 0, 3), (2, 1, 0, 0, 4), (2, 1, 0, 0, 5), (2, 1, 0, 1, 2), (2, 1, 0, 1, 3), (2, 1, 0, 1, 4), (2, 1, 0, 2, 2), (2, 1, 0, 2, 3), (2, 1, 0, 3, 2), (2, 1, 1, 0, 2), (2, 1, 1, 0, 3), (2, 1, 1, 0, 4), (2, 1, 1, 1, 2), (2, 1, 1, 1, 3), (2, 1, 1, 2, 2), (2, 1, 2, 0, 2), (2, 1, 2, 0, 3), (2, 1, 2, 1, 2), (2, 1, 3, 0, 2), (2, 2, 0, 0, 2), (2, 2, 0, 0, 3), (2, 2, 0, 0, 4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part9_13_ok : ∀ x ∈ part9_13, solved 9 x := by
  exact batch_ok _ _ 0x5c6ba489731272e9a605cd4095876cb3a41295b21c6ce88165c65ba48973127196e291e4c85c876ba49312571ae9225c4d4956cba489731255a2b2d25c4c9587cba493126632a515ecc4995c6b74a3912855b1eae60d0495a96cb4782136972d1a5e084d5c6ba497832155aa712de0c855986cb47a21355b2d29e4e0855c6ba497832155a71ed2a08c5598c46b7a2136572d1a9e084dc65ba497832171966d29e0c85c695ba47821371ae915e4e0855c6b84a7923155a2b12de48c55a96cb47831255b2d21e8a4c55c6ba487932155a71ed2a0c85598c46b3a2176572d1a9e0c49cb6a9457832171a6d691e0c85c695ba47831271ae915e4e085568231c7ba4955b0e085ed2a55cb82317a4966172d1a8e485dcb6a945783217196de9260c85c68b45a7921371ae9165e0c495acb9467832155aa32dce5085568cb4a79213572a519ece0855c6b74a2913855b1eae60904d5a96cb4783126972d1a5e0c495c6ba497823155a71ed2a0c85598c46b7a3126572d1a9e0c49c65ba497823171966d29e08c5c695ba47831271ae915e4a0c5568371c2ba4955b1e0c4ad2a55cb83712a4966172d1a9e4c49cb6a945782317196de92608c5c68b45a7931271ae9165e084d5acb9467823155aa32dca50c5568cb4a79312572a519eca0c5cba98657310272ea5e1944c81c76ba951302859f2ea544c0a1c56321b7a9487158ec869e611cba532179486714c86de925a1ca698457b321596b1e6ce1085657cba394128596a532de0c49bc598467a321715a6e91e0c85c56ba49783126f26115d8e8855c6ba439821755ab0e52e09c587a9cb46150361f2d29a544c1c5a3619b482755a6b20ed09c5598a3c4b127666b2d160dc8595c6ba493872155b0e6e1e90495986cb4a721355b2d26a09cc5c65ba49387217196e6920dc49c9865b4a7213672e91a15c84d5c6ba489732155ab22d1e4c49587a369c124b62b2d164dc8599c5ba468371255a722d1e8c495876cb4a921355b2d26a0dc859c6ba458371271a552e1e8c49c65b49a83721672e91a15cc49563172c8ba4955b1cc4a2d2a55cb31728a4964d72d1a9e44a1cb6a945837127196e291e4c49c63b45a8912771ae91660dc85 (by decide +kernel)
def part9_14 : List Key := [(2, 2, 0, 1, 2), (2, 2, 0, 1, 3), (2, 2, 0, 2, 2), (2, 2, 1, 0, 2), (2, 2, 1, 0, 3), (2, 2, 1, 1, 2), (2, 2, 2, 0, 2), (2, 3, 0, 0, 2), (2, 3, 0, 0, 3), (2, 3, 0, 1, 2), (2, 3, 1, 0, 2), (2, 4, 0, 0, 2), (3, 0, 0, 0, 2), (3, 0, 0, 0, 3), (3, 0, 0, 0, 4), (3, 0, 0, 0, 5), (3, 0, 0, 1, 2), (3, 0, 0, 1, 3), (3, 0, 0, 1, 4), (3, 0, 0, 2, 2), (3, 0, 0, 2, 3), (3, 0, 0, 3, 2), (3, 0, 1, 0, 2), (3, 0, 1, 0, 3), (3, 0, 1, 0, 4), (3, 0, 1, 1, 2), (3, 0, 1, 1, 3), (3, 0, 1, 2, 2), (3, 0, 2, 0, 2), (3, 0, 2, 0, 3), (3, 0, 2, 1, 2), (3, 0, 3, 0, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part9_14_ok : ∀ x ∈ part9_14, solved 9 x := by
  exact batch_ok _ _ 0x576cb4a3982155db2ad24e0495a976c4b82136972d1e5a084da57cb469381255e993262cc49576c4ab938216972d1e5a0c495c6ba4793812559f26d228c49563c47b9a12855b2d1ea4e085c67ba4593812719d52e628c49c675ba49382171ae91e560c49857cb46a291355db2ad26084d576c48ba29316172d1e9a484d67935182cb4a59d60e4b06e916759328c1b4a59d64ca306d29c67ba4598321719ed652a0c85c675ba493821719d6e924e085573162c8ba4955db0c4a2e9255cb31728a4964d72d1e9a44a1c631827b5a94719d60c6caa51c675813b2a49719d604eca92565cb7a948321595eb2d260c8565acb79438215a972de50e085576cb4a2983155db2ad24a04d5a976c4b83126972d1e5a0c495c6ba4792813559f26d22884d562c47b9a13855b2d1ea4a0c5c67ba4592813719d52e62884dc675ba49283171ae91e56084d572163c8ba4955db084e2e9255cb21738a4964972d1e9a44e1c621835b7a947195e086cea51c657812b3a497195e04ace92565cb7a948231595eb2d2608c565acb79428315a972de50a0c56352c17ba4985970dec4a9261c76ba958302172ea5da140c49c56731b2a9487159c4ee8a611cba5631294876f0c8569a521dc763215ab9845d94f2c68a611765cb13a294871cc85a966e119c57ba684321715daea610c85cb95768a342166f15da28d08587a9c46b530261ea53196cc818657ac4b30295a32d1d68c0a55c6b94a8712355a72a12dc4c996587c4b302a5a72d215cc0a95c6b94a8713255a72a12dc48d96587c4b203a5a72d215c80e9987cb46a5302661f1ad168c819658cb4a30276632d1a940dc9cb6a9458713271a6d6129c4c9c6587b4a30295b2e9215cc0a55c6ba489721355b2a2dce50855876cb4a31296172d19e8c4a55c6ba489731255aa5321ecc855876cb4a31296172d19e8c4a55c6ba489731255b262dce90855876cb4a312955b2d229c4e49c65ba4897312719652e1e8c85c8765b4a3129632e919d4c4a55c6ba489731255b2a2dca50c55876cb4a21396172d19e884e55c6ba489721355b262dca90c55876cb4a213955b2d229c4a4dc65ba4897213719652e1e88c5c8765b4a2139632e919d484e5 (by decide +kernel)
def part9_15 : List Key := [(3, 1, 0, 0, 2), (3, 1, 0, 0, 3), (3, 1, 0, 0, 4), (3, 1, 0, 1, 2), (3, 1, 0, 1, 3), (3, 1, 0, 2, 2), (3, 1, 1, 0, 2), (3, 1, 1, 0, 3), (3, 1, 1, 1, 2), (3, 1, 2, 0, 2), (3, 2, 0, 0, 2), (3, 2, 0, 0, 3), (3, 2, 0, 1, 2), (3, 2, 1, 0, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part9_15_ok : ∀ x ∈ part9_15, solved 9 x := by
  exact batch_ok _ _ 0x576cb49a831255da93262cc8559876c4b312a6572d1e18c4a9576cb49a821355da93262c8c559876c4b213a6572d1e1884e9567cb49a8312559f26d228c855986cb4a312755b2d26a04dc9c675b49a8312719d52e628c85c9867b4a3125672e91a1cc495576cb4a8932155dab12e24c8557a6cb48921355f2d1a28e4855c7ba468932155eb1ad224c8557a6cb48931255f2d1a28e4855c6ba4789321559f22d2a4c85569c47b8a21355b2d1ea24c49c67ba4589321719ed69224c85c675ba48931271ae91e14e485576cb4a8923155dab12e248c557a6cb48931255f2d1a28a4c55c6ba4789231559f22d2a48c5569c47b8a31255b2d1ea2484dc67ba4589231719ed692248c5c675ba48921371ae91e14a4c5567321c8ba49559cf086e2a515cb63218a497558c8722d29e5cb5a94786321715eda9224c85c57b46a89312715ed1aa24c49c65a9478b321595eb2d224c85657cb4a8931271aa5161cec85 (by decide +kernel)
def part9_16 : List Key := [(3, 3, 0, 0, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part9_16_ok : ∀ x ∈ part9_16, solved 9 x := by
  intro x hx; rw [part9_16,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x523a98d7c6b454caa61daf711352a9876bcd4400c800cb13365298c7bad448d9662deb711265398c7ab4d400c800cb1396cb478a31258030000ca871a32d1d68c0a60002003270e894da5e336d1352a9876cbd44c96a61d92f71cb65a9481372800c800cb13265398b7ac4d48d9662de9335cb65a9481372800c800cb139c7ba58431268030000ca871b1eea550c0a20002003270c00c808ead3376528cab9d46c8dd96a25335c27653a89d4b400c800cb131a32d1d68c0a60002003270c94e2a59f712db27653a89d4c6c8dd96a27711cb65a9481372800c800cb131b1eea550c0a20002003270c00c8047ad3a6cb4785312980a6000ca471e32d1968c0a60002003260e88dd9672352dab2357948dc648ddb296762d100320032c4c68cb475a30298000800c9c32536a978dc4b468cb475a30298000800c9c32376ba59d8c448d5ee9a76131cb65a9481372800c800cb131b1eea550c0a20002003270c0240047ad31e32d1968c0a60002003260ea32d1e54c49a0354003281c78cb456a30298000800c9431e32d0da940a60002003230c78cb426a50398000800c883,by decide +kernel⟩
  · exact ⟨0,0x523a987d6c4b54caa61daf711ca9b47863125800c800cb13632cd59ba1875a61eb12cc49600320032a1c8657ac4b30298000800c9c325a36978cdb45ea712e18c49600320032b4dccb35aae46152195eb12cc0a60002003270caa54e1db36d17a9c4b863125800c800cad36a875c4b31298047800ca4721d5ab12cc0a60002003260c8e9d9672352d2a935786bdc472a6d1e18c49600320032c4c8657ac4b30298000800c9c32a953687cdb448657ac4b30298000800c9c37a9c4b8631258024000cad321d5ab12cc0a60002003260e2a5d712cc49a0268003281c8765ac4b30298000800c94321d8eb12d40a60002003230c8762ac4b50398000800c883,by decide +kernel⟩
  · exact ⟨0,0x15eb1a52e04c9,by decide +kernel⟩
  · exact ⟨0,0x171ee91a604c9,by decide +kernel⟩
def part9_17 : List Key := [(4, 0, 0, 0, 2), (4, 0, 0, 0, 3), (4, 0, 0, 0, 4), (4, 0, 0, 1, 2), (4, 0, 0, 1, 3), (4, 0, 0, 2, 2), (4, 0, 1, 0, 2), (4, 0, 1, 0, 3), (4, 0, 1, 1, 2), (4, 0, 2, 0, 2), (4, 1, 0, 0, 2), (4, 1, 0, 0, 3), (4, 1, 0, 1, 2), (4, 1, 1, 0, 2), (4, 2, 0, 0, 2), (5, 0, 0, 0, 2), (5, 0, 0, 0, 3), (5, 0, 0, 1, 2), (5, 0, 1, 0, 2), (5, 1, 0, 0, 2), (6, 0, 0, 0, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part9_17_ok : ∀ x ∈ part9_17, solved 9 x := by
  exact batch_ok _ _ 0xc65a987b4321596a61f2d0c8565ca98b734217196a62dcd085765cb49a83215d96722e90c857659cb8a43125db2d16a4e08576598cb4a3215d966312e8c8576c598b43a215f19662d0e88576598cb4a2315d966312e88c576c598b42a315f19662d0a8c55763219c8ba455da4e0b06e915769328c1b4a55cc85b26e291bc65987a4321719661ee90c85c6b598a734216f196629cd0858756c4ab931261d5932a6cc858a975c4b31266a32d1e54c499875cb469a32161d71ad268c858756cb49a31261f2d1658e885875cb469a23161d71ad2688c58756cb49a21361f2d1658a8c58c7ba469532161db16d268c85876c45b9a31261db116e68c49c76ba459832171d96e2a50c85c765ba89431271ee91a54e085875cb46a391261d5932a6cc498756cb4a392161f2d169a4c49875cb46a932161d71a92e4c858756cb4a392161d5b2d28e4856831925c7ba45a15e4c70ae916857913c2b4a5a15e44f0ad29c7658ba4932171d962d2a4c85c7b658a4392172dd96290e485875cb46a291361d5932a6c84d8756cb4a293161f2d169a484d6521938c7ba45961e4870ee916587912c3b4a5961e44b0ed29c7658ba4923171d962d2a48c5c7b658a4293172dd96290a4c5568731c2ba4955a1c4f2caa515cb68312a497714c85ae2925dc573216b8a94715d8e0ac6a51c576328b1a49714c85edaa251a876cb59432161d972ea50c858ca7659b34216b21d966cd085 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma full9 : ∀ x ∈ grid 9, solved 9 x := by
  have eq : grid 9 = part9_0 ++ part9_1 ++ part9_2 ++ part9_3 ++ part9_4 ++ part9_5 ++ part9_6 ++ part9_7 ++ part9_8 ++ part9_9 ++ part9_10 ++ part9_11 ++ part9_12 ++ part9_13 ++ part9_14 ++ part9_15 ++ part9_16 ++ part9_17 := by decide +kernel
  rw [eq]
  intro x hx
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact part9_0_ok _ h
  · exact part9_1_ok _ h
  · exact part9_2_ok _ h
  · exact part9_3_ok _ h
  · exact part9_4_ok _ h
  · exact part9_5_ok _ h
  · exact part9_6_ok _ h
  · exact part9_7_ok _ h
  · exact part9_8_ok _ h
  · exact part9_9_ok _ h
  · exact part9_10_ok _ h
  · exact part9_11_ok _ h
  · exact part9_12_ok _ h
  · exact part9_13_ok _ h
  · exact part9_14_ok _ h
  · exact part9_15_ok _ h
  · exact part9_16_ok _ h
  · exact part9_17_ok _ h
def part10_0 : List Key := [(0, 0, 0, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_0_ok : ∀ x ∈ part10_0, solved 10 x := by
  intro x hx; rw [part10_0,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x2298132e55c4d,by decide +kernel⟩
  · exact ⟨0,0x161b2ea5c5009,by decide +kernel⟩
  · exact ⟨0,0x8ac264053b1d62ac99014f075cb68a9725431800c800cb2f89c264053b1d626c99014f075cb68a9725431800c800cb2fa968cb7254318030000caa77ac264053b1d5eac99014f075cb68a9725431800c800cb2f79c264053b1d5e6c99014f075cb68a9725431800c800cb2fa968cb7254318030000caa7876acb9254318077000ca1f8516a9dcb2406145a6b72c901a968cb725431800c800caa77516a9dcb2405d45a6b72c901a968cb725431800c800caa7876acb9254318030000ca1f8ac253164b0d62ac94c593035cb68a9725431800c800cb2f89c253164b0d626c94c593035cb68a9725431800c800cb2fa968cb7254318030000caa77ac253164b0d5eac94c593035cb68a9725431800c800cb2f79c253164b0d5e6c94c593035cb68a9725431800c800cb2fa968cb7254318030000caa7876acb9254318077000ca1f358acb9267408105000c94f58a4bc61290d562932d84a435cb58a9764321800c800cb2f5894bc612a0d562532d84a835cb58a9764321800c800cb2fa958cb7643218030000caa757a4bc61290d55e932d84a435cb58a9764321800c800cb2f5794bc612a0d55e532d84a835cb58a9764321800c800cb2fa958cb7643218030000caa7875acb9643218077000ca1f38a4bc61290d4e2932d84a435cb58a9764321800c800cb2f3894bc612a0d4e2532d84a835cb58a9764321800c800cb2fa958cb7643218030000caa737a4bc61290d4de932d84a435cb58a9764321800c800cb2f3794bc612a0d4de532d84a835cb58a9764321800c800cb2fa958cb7643218030000caa7875acb9643218077000ca1f356acb9874218105000c94f064c088431c68a3bc50291d5a28f2d40a475cb68a9725431800c800cb2f6893bc502a1d5a24f2d40a875cb68a9725431800c800cb2fa968cb7254318030000caa767a3bc50291d59e8f2d40a475cb68a9725431800c800cb2f6793bc502a1d59e4f2d40a875cb68a9725431800c800cb2fa968cb7254318030000caa7876acb9254318077000ca1f48a3bc50291d5228f2d40a475cb68a9725431800c800cb2f4893bc502a1d5224f2d40a875cb68a9725431800c800cb2fa968cb7254318030000caa747a3bc50291d51e8f2d40a475cb68a9725431800c800cb2f4793bc502a1d51e4f2d40a875cb68a9725431800c800cb2fa968cb7254318030000caa7876acb9254318077000ca1f648acb9257318105000c993561980dcb2a75586a0372ca5da968cb725431800c800caa7561970dcb2a855869c372ca61a968cb725431800c800caa7876acb9254318030000ca1f451980dcb2a75146a0372ca5da968cb725431800c800caa7451970dcb2a851469c372ca61a968cb725431800c800caa7876acb9254318030000ca1f648acb9257318077000c99368a3bc10295d5a28f2c40a575cb68a9725431800c800cb2f6893bc102a5d5a24f2c40a975cb68a9725431800c800cb2fa968cb7254318030000caa767a3bc10295d59e8f2c40a575cb68a9725431800c800cb2f6793bc102a5d59e4f2c40a975cb68a9725431800c800cb2fa968cb7254318030000caa7876acb9254318077000ca1f48a3bc10295d5228f2c40a575cb68a9725431800c800cb2f4893bc102a5d5224f2c40a975cb68a9725431800c800cb2fa968cb7254318030000caa747a3bc10295d51e8f2c40a575cb68a9725431800c800cb2f4793bc102a5d51e4f2c40a975cb68a9725431800c800cb2fa968cb7254318030000caa7876acb9254318077000ca1f648acb9257318105000c993356acb9874208221000c94f016acb987453833d000c8c7000215d440c608acb9257318000800c883,by decide +kernel⟩
  · exact ⟨0,0x22b2da549d0c5,by decide +kernel⟩
def part10_1 : List Key := [(0, 0, 0, 1, 2), (0, 0, 0, 1, 3), (0, 0, 0, 1, 4), (0, 0, 0, 1, 5), (0, 0, 0, 1, 6), (0, 0, 0, 1, 7), (0, 0, 0, 2, 1), (0, 0, 0, 2, 2), (0, 0, 0, 2, 3), (0, 0, 0, 2, 4), (0, 0, 0, 2, 5), (0, 0, 0, 2, 6), (0, 0, 0, 3, 1), (0, 0, 0, 3, 2), (0, 0, 0, 3, 3), (0, 0, 0, 3, 4), (0, 0, 0, 3, 5), (0, 0, 0, 4, 1), (0, 0, 0, 4, 2), (0, 0, 0, 4, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_1_ok : ∀ x ∈ part10_1, solved 10 x := by
  exact batch_ok _ _ 0xcb20a489763571d96e2a44811c8720b6a43596c71d968a50211876cb5a290461d972ea448118765c1ba29404721d96ae4811c9ba8427631571d9626e85081c7658ba9412066e1cf1a95009cba98760523172ea5e194084dc76ba95803125c32ea5894c612bca94781635716dda84a5201cba2179436855c32ea5894c612acb94781635595eb2c4a61016a9cb5871402685b2d64a101dc9ba84726531715daea604811c76ba94853125ee6131a94c498acb792643155961f2ea45081657cba9841206b1d8c96c66110cba9876251372ea61d94084dcba980762531432ea619d484d0cba9876251372ea61d94084dcba980762531432ea619d484d61cba259840761ea72d94084d87a9c0b625314321ea5ad484db9c87426a513715a6e84a1d01c98ba67435214b2612e99c4d5a8cb74269513594632ea5c9016a8cb57914026b21d09ac654d7cba98264513715daea605081c76ba98453125e72e89a0514dcba98765032172ea615d80c85cba98765302172ea61d94c085cba98765032172ea615d80c85cba98765302172ea61d94c08576a9cb8503215daa6172c0c8576a98cb530215daa632d4c085c2ba9153847671da616e80c85c7698ba530214ae6131e984d55acb892134765a15f2ea40c85687cba9530216b21d086da54dc7ba649852317145eea618901c76ba9842531725d92ea094c5 (by decide +kernel)
def part10_2 : List Key := [(0, 0, 0, 4, 4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_2_ok : ∀ x ∈ part10_2, solved 10 x := by
  intro x hx; rw [part10_2,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨3,0x21d84b36d29651c32ea5894c620002003283d61db2d2b64491c32ea5894c620002003283f2ea61c18d4860090003220c80cba96253178000800c9cf2032ea5c94c5a0002003263c80cba97263158000800c94f8c102b7a635980a5800c8c72596b2c235c499576cb0ad812480cba96253178000800c9cfc176a5b294088024000ca932032ea5c94c5a0002003263d61db2d2b64491c32ea5894c620002003283c80cba96253178000800c9cf2032ea5c94c5a0002003263f05d966ca9022014c003294c80cba97263158000800c94f8c102b7a635980e0800c8c7c50128b6a49780f8000c903,by decide +kernel⟩
  · exact ⟨0,0x232c49e981255,by decide +kernel⟩
  · exact ⟨0,0x21f196c4a9241,by decide +kernel⟩
  · exact ⟨0,0x21c498316e925,by decide +kernel⟩
def part10_3 : List Key := [(0, 0, 0, 5, 1), (0, 0, 0, 5, 2), (0, 0, 0, 5, 3), (0, 0, 0, 6, 1), (0, 0, 0, 6, 2), (0, 0, 0, 7, 1), (0, 0, 1, 1, 1), (0, 0, 1, 1, 2), (0, 0, 1, 1, 3), (0, 0, 1, 1, 4), (0, 0, 1, 1, 5), (0, 0, 1, 1, 6), (0, 0, 1, 2, 1), (0, 0, 1, 2, 2), (0, 0, 1, 2, 3), (0, 0, 1, 2, 4), (0, 0, 1, 2, 5), (0, 0, 1, 3, 1), (0, 0, 1, 3, 2), (0, 0, 1, 3, 3), (0, 0, 1, 3, 4), (0, 0, 1, 4, 1), (0, 0, 1, 4, 2), (0, 0, 1, 4, 3), (0, 0, 1, 5, 1), (0, 0, 1, 5, 2), (0, 0, 1, 6, 1), (0, 0, 2, 1, 1), (0, 0, 2, 1, 2), (0, 0, 2, 1, 3), (0, 0, 2, 1, 4), (0, 0, 2, 1, 5)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_3_ok : ∀ x ∈ part10_3, solved 10 x := by
  exact batch_ok _ _ 0xcba98657032172ea5a141cc49c65ba908721359f2ea54c08617bca9452318671ac568de5201c65ba908721359f2ea54c08617acb9468312555a872cde52015a9cb13784066b05cd66e101979ba84c6351271946e8e5e011c65ba94872135ee6131a94c498acb697542315962b2e5c104d6a8cb509741362994b2e451cdc6ba987541025aea61d4710096ba98c75412071aea615c500976acb49581025daa63146d00976a9cb8541205db2d29642049bc6a9875410271aa61d46d009c6a98b7541206f1aa615c500987695cb1a24061da716e848118cb5271604a9721449ed812a559c873b4206a71da62d469009c769ba85412071ee919642049a876cb95410261da72d4690098769cab541206b21da56c50096581c27ba4095a315ec869241c8752b0a136963140ade84da558c763b42a19721dad6a44811c8752b1a43696f144a29c12595acb948027365a29f2d465009587cba69431071aa5215c2c49c9ba8457632171626e901cd85c87ba940236566e1cf1a85149cba76395801272ea61d418c49cba97685302172dd8e96460095bca9473218671ed5a8865201cba97685302172dd8e96460095acb9478213659e972c8652015a9cb18634076b1449a6c121d59ba84c726137166de298104dc76ba948531256e6131e9884d8acb7956432159e172ea450815a7cb8694310629d8f2e451496cba9875301272ea61d418c49cba9867530215b2ea615c0c496cba9875301272ea61d418c49cba9867530215b2ea615c0c49687acb95301261ea72d418c4987a9c6b530215b21ea56c0c495cba6391284771646e8da11c1c98ba63124755ae613169cc49a8cb7456932161d972ea40c855a8cb17934065aa1d32e54c49c9ba68745321715e6ea18104dc76ba984531259f2ea6114c495ba9876c142056ea631d850815ba9876c412056ea61db10481165a987c2b04596a61f2c481165a9817c2b404596a631ec811c5a9876b1420716a62dd85081c5a9876b4120716a61dad048176598cb1a2405d96722e848117cb659a81402705d966ca90211c65987b2a04719661ee84811c659817b2a404719662de88117659cb8a14205d9662b2c508176598cba41205d96632e90481 (by decide +kernel)
def part10_4 : List Key := [(0, 0, 2, 2, 1), (0, 0, 2, 2, 2), (0, 0, 2, 2, 3), (0, 0, 2, 2, 4), (0, 0, 2, 3, 1), (0, 0, 2, 3, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_4_ok : ∀ x ∈ part10_4, solved 10 x := by
  exact batch_ok _ _ 0x69c873b4251a715ae69201c4dc985ba4073165b2e91ce00965a7cb936840255966b2d020dc5698cba407315672811a2dcc55cba98657032172ea5a141cc49c6583b7a12095b21ced6848258bca9467312571586e0e9e411cba5183794065b21ced2849658acb9467312555ab226dc104d568cba7943105b21ce92c496598ba73c6451271966e9201c4dc65ba738920466e1cf1a85149 (by decide +kernel)
def part10_5 : List Key := [(0, 0, 2, 3, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_5_ok : ∀ x ∈ part10_5, solved 10 x := by
  intro x hx; rw [part10_5,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨13,0x7c9d86b521a46bca473802598000800cad31a25cf12c496a0002003283c6acb473802598000800ca9319e60f12c496a0002003273d4660f1ed298201aa003231d5b2d26a0dc060208003240cba052c69d8374c85127b604a98000800c98b1af291ce0096600020032b4cc86127b504a98000800c94b1ab2d1ce0096600020032a4f21949ec412a601aa003221de2e85b14827507c9d81b625a721449ed812a60032003262c1e5b5706d2a16bca47380259800c800cad310c6d59b837a46bca473802598000800cad368973c4b125a8024000ca0f07c9d86b521a46bca473802598000800cad31a25cf12c496a0002003283f21849ed412a600ee003252e1c58a5736d29321449ed812a60002003262c68973c4b125a8000800ca0f321849ed412a60002003252dab2d1ce00966014c0032a4ee814b1a760dd321449ed812a60002003262c6bca473802598000800cad3321849ed412a60002003252c6acb473802598000800ca9367983c4b125a806a800c9cf51983c7b4a6081cc800c8c798512c6b4a708265800c883,by decide +kernel⟩
  · exact ⟨0,0x1a6172de90c41,by decide +kernel⟩
  · exact ⟨0,0x2631dad469009,by decide +kernel⟩
  · exact ⟨0,0x1b16e92421cc5,by decide +kernel⟩
def part10_6 : List Key := [(0, 0, 2, 4, 1), (0, 0, 2, 4, 2), (0, 0, 2, 5, 1), (0, 0, 3, 1, 1), (0, 0, 3, 1, 2), (0, 0, 3, 1, 3)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_6_ok : ∀ x ∈ part10_6, solved 10 x := by
  exact batch_ok _ _ 0x87c652b43a19715d8c6ea2411c7683b1a42596f060d69e5019c561837ab904559c72cea2411567cb31a894071460da9e6c11c9ba74865231715daea41204dcb95760a841366dd8b168520d7ba9865c14205eea5a1471009765ba918c2045b1eea550482187a9c65b142061ea5b146d009865c47ba02195a32d1d680865bac983524076716ada5020dc5c657a918b2045af1ea5504821 (by decide +kernel)
def part10_7 : List Key := [(0, 0, 3, 1, 4)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_7_ok : ∀ x ∈ part10_7, solved 10 x := by
  intro x hx; rw [part10_7,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨4,0x272e9d8a354c52f060d69e501a00020032c4cc5183ba794068000800cad309bac786d513672e99f6094c52f060d69e501a00020032c4f2ea5da1480c60090003283cc5183ba794068000800cad39cba1726d5834b3c517a894068000800cb139cb38127d6a54b3c517a894068000800cb136513cb8a49708024000ca0f30d6c5ea2501a00020032b4c05f00768c731460deea501a00020032a4cc51837b6a4098000800ca53c51830b6a497814a800c9039cba7628d5314bc1835a794068000800cb1331460ee9e501a00020032b4c26eb1e1b544d9cba67d825314bc1835a794068000800cb13cba9768520318024000ca0f31460ee9e501a00020032b4e72e85c9b560d2cf145ea2501a00020032c4e72ce049f5a952cf145ea2501a00020032c4d944f2e2925c20090003283cc35b17a894068000800cad3017c01da31cc51837ba94068000800ca9331460deda90260002003294d96ea405e334d06ba95c71d8372ea5da1480c60032003283f2940a5adf4e1ca65297b1d8372ea5da1480c60032003283da32ea54c085e00c0003272cc5183ba794068000800cad3ca05297b6d3872814a5edb60dcba976852031800c800ca0f31460ee9e501a00020032b4de32ea54c085a011e003262cc51837ba94068000800ca9309bac786d513672e99f6094c52f060d69e501a00020032c4f2ea5da1480c60090003283cc5183ba794068000800cad331460deea501a00020032a4de32ea58c085601da003252cc51837b6a4098000800ca537c813b6a520981a9800c88778cba9635210830b000c883,by decide +kernel⟩
  · exact ⟨0,0x31da0ed684825,by decide +kernel⟩
  · exact ⟨0,0x19705ece29241,by decide +kernel⟩
  · exact ⟨0,0x185630dee9241,by decide +kernel⟩
def part10_8 : List Key := [(0, 0, 3, 2, 1), (0, 0, 3, 2, 2), (0, 0, 3, 2, 3), (0, 0, 3, 3, 1), (0, 0, 3, 3, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_8_ok : ∀ x ∈ part10_8, solved 10 x := by
  exact batch_ok _ _ 0x675cb4a0983159d72ad24204d6a97cb40831559f2d2824e145b7c652834a0971d592ea4204dc76b480a32596b2c11e560c59576193c8ba4055d8724ee28115cb71938a40655c64f22d298197c652b4381a719ed6924204dc67b45a90831719ed16a420c5c56a0479b813559eb2d24204d567cb4a90831716811a5e2c4d (by decide +kernel)
def part10_9 : List Key := [(0, 0, 3, 4, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_9_ok : ∀ x ∈ part10_9, solved 10 x := by
  intro x hx; rw [part10_9,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨3,0x262d3075c9a9529f012e560c5a00020032b3cb7c0459a83168000800ca8f98bc41d726a5662d3075c9a95cba976852140800c800cb1329f012e560c5a00020032b3cb7c0459a83168000800ca8f98bc41d726a5662d3075c9a95c654ba093871800c800cb132b1ed5a520c4200020032b3cbc75a69483108000800ca8f017c017c40cb7c045a683198000800ca4f2e301169a4c5e0002003283ec701169a4e1e04cc003231c51ba98d7c604546ea61d83711cba976852140800c800cb1329f012e560c5a00020032b3e62e94718935d98ba51462cd772ea5da14850200320032c4ca7c04b9583168000800cacf6c7ba95412088047800c9cb2df01166a0c5a00020032a3e62e857109f5998ba154c27d672ea5da14850200320032c4ca7c04b9583168000800cacf2df01166a0c5a00020032a3df1aea5504822017c003262cb7c045a683198000800ca4f98bc41d726a5662d3075c9a95cba976852140800c800cb1329f012e560c5a00020032b3cb7c0459a83168000800ca8f2df01169a0c660002003293df16ea590482201da003252cb8c045a693178000800ca0fb1c045a6938781f0000c8c778c04b6a52198207800c883,by decide +kernel⟩
  · exact ⟨0,0x21db12d680865,by decide +kernel⟩
  · exact ⟨0,0x1daf169024e05,by decide +kernel⟩
  · exact ⟨0,0x1f182d16a4e05,by decide +kernel⟩
def part10_10 : List Key := [(0, 0, 4, 1, 1), (0, 0, 4, 1, 2), (0, 0, 4, 1, 3), (0, 0, 4, 2, 1), (0, 0, 4, 2, 2), (0, 0, 4, 3, 1), (0, 0, 5, 1, 1), (0, 0, 5, 1, 2), (0, 0, 5, 2, 1), (0, 0, 6, 1, 1), (0, 1, 0, 1, 1), (0, 1, 0, 1, 2), (0, 1, 0, 1, 3), (0, 1, 0, 1, 4), (0, 1, 0, 1, 5), (0, 1, 0, 1, 6), (0, 1, 0, 2, 1), (0, 1, 0, 2, 2), (0, 1, 0, 2, 3), (0, 1, 0, 2, 4), (0, 1, 0, 2, 5), (0, 1, 0, 3, 1), (0, 1, 0, 3, 2), (0, 1, 0, 3, 3), (0, 1, 0, 3, 4), (0, 1, 0, 4, 1), (0, 1, 0, 4, 2), (0, 1, 0, 4, 3), (0, 1, 0, 5, 1), (0, 1, 0, 5, 2), (0, 1, 0, 6, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_10_ok : ∀ x ∈ part10_10, solved 10 x := by
  exact batch_ok _ _ 0x6ba987c451205aea61f1144816ba9875c41205aea61d7104817651a29c8b045daa722d4481176a9815c2b405daa60570ad01c2b4a059837671aa61ed14481c6a9875b412071aa61d6d04815c20b49a873661da716e8841159820c7b436a61da72d690481b9c873564a127166c812a0dd9c9820b4a73654b260d5ed81295acb9420837661da72e914481876cb95a41206b260d5ed90096851c27ba4095a315ec4a9241c87ba96503126032ea5c98c555bca948217367158adea60c11cba518243796572e9225cc4995acb948217365a1f296e48411528cba704369632a515ec4d89c9ba54827136714a252e9c0d9c87ba94563126272e95d04d89cba98765023172e9e421588c5cb7a9865031272ea6015c98c57bca94513682716dca8da5201cb7a9865031272ea6015c98c57acb9458361259eb166c852015a9cb6378402572a51e2cc499c9ba84756231715ae5ea08c11c76ba495831272e611d68d8858acb7956431259d6b2e520481576cba932840569d8f2e4a101cba96875032172ea619d40c85cba98765031272ea61d58c085cba96875032172ea619d40c85cba98765031272ea61d58c08553cba629840761eb25ad40c8587acb965031261eb2e558c085b9c87465a231714a6e98e011dc98ba57412635b2612e95cc49a8cb7465923161dab2e540c85538cba9674026b21d196ce4857cba98654231714e6ea09d901c75ba98421365e72e9960d085c65a98704b13596a61f012c4d65ca9807b4137196a601ed04d756c049b8a135d5a7202d284d7569c08b4a315d7011ae6a04d7561a39c8b045d5a462b0ec1175691a8c3b405d468db26e011bc6598704a13719661ec1284dc6b59807a4136f196601e904d8567c4b0a9316159d32e8244d8ba56c4093176e301169a4c5d8c7b045a691361d71ad28244d875c46ba093161d711ae824c5c75b046a891371d5ae029244dc756b08a493171ec1169a604d586713c9ba405619cc72e68115cb86139a40771464e2da901dc751936b8a0471d58626ce811c756198b3a4071c64d6daa011a876cb50491361d972e81244d8ca7650b94136b21d942e504d (by decide +kernel)
def part10_11 : List Key := [(0, 1, 1, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_11_ok : ∀ x ∈ part10_11, solved 10 x := by
  intro x hx; rw [part10_11,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x21d72ea4d9009,by decide +kernel⟩
  · exact ⟨0,0x15e32ea4d9009,by decide +kernel⟩
  · exact ⟨1,0x53a2bc68490d54e8b2da12435cb78a9456321800c800cb2f5392bc684a0d54e4b2da12835cb78a9456321800c800cb2fa978cb4563218030000caa71962b2e5c104e0002003251d6024df72ca99580a37dcb2966a5e32d158c8600320032a9cd68af02125b535a2cb08496d72de2a5158c8600320032cbcd64af02129b53592cb084a6d72de2a5158c8600320032cbea5e32d158c8600c00032a9e11eb2e558c8601dc003284c658acb9704138000800c947608acb95743180d5800c9031d68af1a1243575a2cb68490d72de2a5158c8600320032cbdd64af1a128357592cb684a0d72de2a5158c8600320032cbea5e32d158c8600c00032a9d4e8af1a1243553a2cb68490d72de2a5158c8600320032cbd4e4af1a128355392cb684a0d72de2a5158c8600320032cbea5e32d158c8600c00032a9cde2b2e55908601dc003273c651acb9378048000800c947580976dcb2a356029db72ca4da978cb456321800c800caa775a2bc08496d5d68b2c2125b5cb78a9456321800c800cb2f7592bc084a6d5d64b2c2129b5cb78a9456321800c800cb2fa978cb4563218030000caa7847acb9563218077000ca13580937dcb2a656028df72ca59a978cb456321800c800caa735a2bc08496d4d68b2c2125b5cb78a9456321800c800cb2f3592bc084a6d4d64b2c2129b5cb78a9456321800c800cb2fa978cb4563218030000caa7847acb9563218077000ca13378acb95642180be000c9cf1946b2e4de0120002003251d81eb2e610d4606aa003240c00082de0c714e8af1a1243553a2cb68490d72da2a515c8c600320032cbd4e4af1a128355392cb684a0d72da2a515c8c600320032cbea5a32d15c8c600c00032a9c658acb9704138000800c947580937dcb2a656028df72ca59a968cb457231800c800caa735a2bc08496d4d68b2c2125b5cb68a9457231800c800cb2f3592bc084a6d4d64b2c2129b5cb68a9457231800c800cb2fa968cb4572318030000caa7846acb9572318077000ca131962b2e5c104e0002003251d822b2e55d0c60356003240c75a2bc68490d5d68b2da12435cb78a9462351800c800cb2f7592bc684a0d5d64b2da12835cb78a9462351800c800cb2fa978cb4623518030000caa753a2bc68490d54e8b2da12435cb78a9462351800c800cb2f5392bc684a0d54e4b2da12835cb78a9462351800c800cb2fa978cb4623518030000caa7378acb9624518077000c9cf055eb2e610d8a0002003251d6025db72ca8d580a76dcb2936a5e32d188d4600320032a9dd68af02125b575a2cb08496d72de2a5188d4600320032cbdd64af02129b57592cb084a6d72de2a5188d4600320032cbea5e32d188d4600c00032a9e11eb2e588d4601dc003284d6024df72ca99580a37dcb2966a5e32d188d4600320032a9cd68af02125b535a2cb08496d72de2a5188d4600320032cbcd64af02129b53592cb084a6d72de2a5188d4600320032cbea5e32d188d4600c00032a9e11eb2e588d4601dc003284cde2b2e58914602f8003273c157acb9843628000800c947607acb98435181aa800c90300020b7831d94c26b2e1d356530a9cb874d6a5a32d15c8c600320032a9d9424e372d29d650a38dcb4976a5a32d15c8c600320032a9e11ab2e55c8c600c0003284d6024df72ca99580a37dcb2966a5a32d15c8c600320032a9cd68af02125b535a2cb08496d72da2a515c8c600320032cbcd64af02129b53592cb084a6d72da2a515c8c600320032cbea5a32d15c8c600c00032a9e11ab2e55c8c601dc003284d8a2b2e55d0c602f8003262c658acb9704138000800c947195c26b2e0d356570a9cb834d6a5e32d188d4600320032a9d9425e372d28d650a78dcb4936a5e32d188d4600320032a9e11eb2e588d4600c0003284d94c26b2e1d356530a9cb874d6a5e32d188d4600320032a9d9424e372d29d650a38dcb4976a5e32d188d4600320032a9e11eb2e588d4600c0003284cde2b2e58914601dc003273d6025db72ca8d580a76dcb2936a5e32d188d4600320032a9dd68af02125b575a2cb08496d72de2a5188d4600320032cbdd64af02129b57592cb084a6d72de2a5188d4600320032cbea5e32d188d4600c00032a9e11eb2e588d4601dc003284d6024df72ca99580a37dcb2966a5e32d188d4600320032a9cd68af02125b535a2cb08496d72de2a5188d4600320032cbcd64af02129b53592cb084a6d72de2a5188d4600320032cbea5e32d188d4600c00032a9e11eb2e588d4601dc003284cde2b2e58914602f8003273d89eb2e610d46064c003262c157acb9843628000800c94700020b1a31e01ab2e55c8c610d4003220c00088b0087,by decide +kernel⟩
  · exact ⟨0,0x22b2de5950c85,by decide +kernel⟩
def part10_12 : List Key := [(0, 1, 1, 1, 2), (0, 1, 1, 1, 3), (0, 1, 1, 1, 4), (0, 1, 1, 1, 5), (0, 1, 1, 2, 1), (0, 1, 1, 2, 2), (0, 1, 1, 2, 3), (0, 1, 1, 2, 4), (0, 1, 1, 3, 1), (0, 1, 1, 3, 2), (0, 1, 1, 3, 3), (0, 1, 1, 4, 1), (0, 1, 1, 4, 2), (0, 1, 1, 5, 1), (0, 1, 2, 1, 1), (0, 1, 2, 1, 2), (0, 1, 2, 1, 3), (0, 1, 2, 1, 4), (0, 1, 2, 2, 1), (0, 1, 2, 2, 2), (0, 1, 2, 2, 3), (0, 1, 2, 3, 1), (0, 1, 2, 3, 2), (0, 1, 2, 4, 1), (0, 1, 3, 1, 1), (0, 1, 3, 1, 2), (0, 1, 3, 1, 3), (0, 1, 3, 2, 1), (0, 1, 3, 2, 2), (0, 1, 3, 3, 1), (0, 1, 4, 1, 1), (0, 1, 4, 1, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_12_ok : ∀ x ∈ part10_12, solved 10 x := by
  exact batch_ok _ _ 0x6851a37c9b045a1e69470ec116879a15c3b405a1e68570ed01cab49358721671da62d0294c5c7b698045a3172dda601168c5c85762b34a095da32c129644d587c4b0a32696df011aa24c55c85762934b0a5a1f2ad24144d685c47ba01395a32d1c2964c5acb4587931267162e9d24c981c87b4a39026562ea4f1d04995875163c9ba4061db144e6e9018cb51739a4065632d1e9804e5bc93518a47267162ce529c981c8793b4a1265626e931cd88559acb845732165a1eb2d0254c568acb70459316b21c95ac524dcb5a9362408759ef169024e058c7ba96402155f22ea5900855c85a937b402659f16ae60104d6a97cb4083155d72d20e809a57cb45a962138716e9e4da1009c765a938b2046add8b2504e157c5ba483260959f2544e2d2816cb51938a40755b2d1ea404e19bca74583216716e1e4da9009c769358b124a5e6e9320d8855a9cb8357461259eb242e1504d576cb938a2046b260d5ec51896851c37ba49072ea5e1814c49c76ba90582135e32ea58c08558bca94573612716de0c9a9241cba5183427965e2e9324d88558acb9457361259e29472e4d0168acb51394075e2a532cd8855c9ba847563217165ee8e19081c76ba94582135e32ea50d8855c7ba985640125ee96631900497ba98c46502171eea619410496a5983c4207b61e9726d9004987a9cb46502161f2d29a41449c6b4a2598317716ada5008e1dc7a98b4650215aea4f211c8156c5ba4732809661f1449ae9015cb6270834a95a72d229c0855bc62519a4837716da68a011cdc9862b4a137565ae93209cc556acb94582317661d72e990049598cba4023766b260d5ec51898651c27ba40972e1a9e540c85c87ba963021572ea61d58c0856bca94582713716d9e8a0d241cba51824369761ae93249cc556acb9458271361f29a5016c495a9cb738640261aa532c9cc55c9ba6485723171662e8dd9081c87ba945631261b2ea509cc55cba97865032172e9a5e140c85cb6a9805721372ea61d58c085c573b162a49872e9a5e140c85cb6a9805721359ee9324e08557acb94583612661dab2d40c85986cba05721359ea532ce0855c9ba84657321715a6e8de0901c76ba493821572e611d68d885 (by decide +kernel)
def part10_13 : List Key := [(0, 1, 4, 2, 1), (0, 1, 5, 1, 1), (0, 2, 0, 1, 1), (0, 2, 0, 1, 2), (0, 2, 0, 1, 3), (0, 2, 0, 1, 4), (0, 2, 0, 1, 5), (0, 2, 0, 2, 1), (0, 2, 0, 2, 2), (0, 2, 0, 2, 3), (0, 2, 0, 2, 4), (0, 2, 0, 3, 1), (0, 2, 0, 3, 2), (0, 2, 0, 3, 3), (0, 2, 0, 4, 1), (0, 2, 0, 4, 2), (0, 2, 0, 5, 1), (0, 2, 1, 1, 1), (0, 2, 1, 1, 2), (0, 2, 1, 1, 3), (0, 2, 1, 1, 4), (0, 2, 1, 2, 1), (0, 2, 1, 2, 2), (0, 2, 1, 2, 3), (0, 2, 1, 3, 1), (0, 2, 1, 3, 2), (0, 2, 1, 4, 1), (0, 2, 2, 1, 1), (0, 2, 2, 1, 2), (0, 2, 2, 1, 3), (0, 2, 2, 2, 1), (0, 2, 2, 2, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_13_ok : ∀ x ∈ part10_13, solved 10 x := by
  exact batch_ok _ _ 0x5a69c38b742055b2a24ded009587c46ba023962b2d1a4c49d5cab49368571271ad4ea1e5009ca9b4683127572ea4da1055c9c693518b4a2755b20e49ed2817cb93516a4086272d1a8c49d59bca84673215716d8e61e9009c65b49a831275b2e92560c49d9acb84673215596a32e4dd081698cb573a2046a5b2d60dd00965c4b072a398596f1e9008e618b7a94c602155f2e8da520815c67251ab493855b1eaca4120d5a96c720438b69f2d1a484e157cb4a65923187195d2ca8260dca9b4685137269f2d1a484e15c672519b4a3855b1e2ca4d2815cb7283904a665f2d1a884e157bca9468231571966e0e9c811c65b47a921385b2e91d6484e17acb9468231555aa72ce1d081569cba83472055a60f2e91c816783c25ba40972e9e61940c85cb6a985731205b2ea615cc4818bca94673512715ace1caa501cba836941572632e91a544dc98acb94673512595eb2e0e490168acb59374025b2a5216cc49dc9ba846753127165aea0dd081c96ba85431275a72ea150c49d52c4b06a93875eea7219500857ba984c605125eea6131814495620c4ab983755ab0812e4e1d5a920c4b8376496a4da31c12dc6b451a298377196ad00a60ddca9b468513726f2a4da15d009675983c2ba40595cb26ea0c116cb57938a402595e4f22d2881b9c8736a4512715aca92421cdc65b49a831275b2e92560c49da9cb83674512558a6932e00dd529cba40837664972d9020de95768c32ba40955b1cace29241cb6a905821375b2ea416084dd8bca946735127195ee0e8a411cba836741592632e91a544dc98acb9467351255a329ee48c11562cb38a70495b2a5216cc49dc9ba84675312715a2e8de4901c65ba94821375a72ea150c49dcba97860531272ea61d940c85cb6a985731205b2ea615cc4817bca94683512716dda8ca5201cba7369415825b2ea615cc4817acb94683512594ab2cde412163acb597840268db2d65e1009c9ba846752137158ee9e4a011c65ba94821375ae61316884dd8acb69754132594eb2e4a1d01653cba9728406b1945cace61176a98c04b5315daa63102d4c576ca98045b315f1aa60116cc5876c049b5a1361da532e8144d8769c04b5a3161f011ae6944d (by decide +kernel)
def part10_14 : List Key := [(0, 2, 2, 3, 1), (0, 2, 3, 1, 1), (0, 2, 3, 1, 2), (0, 2, 3, 2, 1), (0, 2, 4, 1, 1), (0, 3, 0, 1, 1), (0, 3, 0, 1, 2), (0, 3, 0, 1, 3), (0, 3, 0, 1, 4), (0, 3, 0, 2, 1), (0, 3, 0, 2, 2), (0, 3, 0, 2, 3), (0, 3, 0, 3, 1), (0, 3, 0, 3, 2), (0, 3, 0, 4, 1), (0, 3, 1, 1, 1), (0, 3, 1, 1, 2), (0, 3, 1, 1, 3), (0, 3, 1, 2, 1), (0, 3, 1, 2, 2), (0, 3, 1, 3, 1), (0, 3, 2, 1, 1), (0, 3, 2, 1, 2), (0, 3, 2, 2, 1), (0, 3, 3, 1, 1), (0, 4, 0, 1, 1), (0, 4, 0, 1, 2), (0, 4, 0, 1, 3), (0, 4, 0, 2, 1), (0, 4, 0, 2, 2), (0, 4, 0, 3, 1), (0, 4, 1, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_14_ok : ∀ x ∈ part10_14, solved 10 x := by
  exact batch_ok _ _ 0xc576a38b9420715da2e8e5081c5768a3b4920715da28ed248186c4205b7a936195cb12c2a4d865724cb0a396195c932c28e5568a937c2b0455a1ceb2e48115687a93c2b4055aa4e31ec811c5768a93b240715da28e6c901c5a768932b407295da24cad0165398cb7a2405961ce72ca81163c587b9a40270d961ee69009c576398b2a04715d8e2ea4811c576839b2a4070d5da2e688118765cb39a24061d972ce68901876cb5392a4061db2d4e4a901bac4927836155d5aacf1260817a9b3586c2046b1ecd65208199bc4a37826155971cee629009657b3ca9482071ae8d65e1009c7a361954b285db168e62d0097cba3694820569f2d1a540e09acb497683215719d68e62d009c76b4a5931286eb19d64e10098bc4a379261555da130ac2a4d576c428b0a3955db10a2c28e5c78261a54b39595eb24ee0811657a389c2b4061aa4d71ec8118cb4a7692315715a9ece61081c76b485a21397159ea4ed208176935cb8a2405d9724e0ae9017cb936a58402721e4daca90159bca748631257195e4eea0811c657983b2a40627195ece88119acb748631255da972e4e1081765cb93a48205d972e4e9208165c470b2a938595ef100aa4e16bac4502938771ae8d65e10096c20b47a598359d70ad28260d675c42ba093859d710ae824e1cab49378651271d94ad28260dc76b4a59312871d9492e824e1657983c2ba40595e720eca8116cb57938a40271a60d6de9009b7c651924a387159ce6ea0811c567983b2a4071660dade881176cb5983a2405d9672ce28901769cb5832a405e5b2d60ca90176385cb2a9405db0d6e0a92417cb386a5940272ea5da144c09c6385ba792407195ce2e8a411c3b657a894026cf195ea2500976cb385a29045d94f2e28a411765cb38a29405cdb2d6a24811c9ba74865132715dae8e24901c57ba6382940715ee98e0a5015cb3a469820761eb2411ad4c587a9c046b51361f0129a56cc59bc4a368271555a72e128c9c1598c4b3a0276672e8da1049d5c6a3519b482755a70e92e09c198ac47b6031566b2d1a0c49d5acb49658321771964ead21c81c98b467512a366b2d1a0c49d5b8c4726a39155972e28de50096875ba39c2046f21c9a904e55 (by decide +kernel)
def part10_15 : List Key := [(0, 4, 1, 1, 2), (0, 4, 1, 2, 1), (0, 4, 2, 1, 1), (0, 5, 0, 1, 1), (0, 5, 0, 1, 2), (0, 5, 0, 2, 1), (0, 5, 1, 1, 1), (0, 6, 0, 1, 1), (1, 0, 0, 1, 1), (1, 0, 0, 1, 2), (1, 0, 0, 1, 3), (1, 0, 0, 1, 4), (1, 0, 0, 1, 5), (1, 0, 0, 1, 6), (1, 0, 0, 2, 1), (1, 0, 0, 2, 2), (1, 0, 0, 2, 3), (1, 0, 0, 2, 4), (1, 0, 0, 2, 5), (1, 0, 0, 3, 1), (1, 0, 0, 3, 2), (1, 0, 0, 3, 3), (1, 0, 0, 3, 4), (1, 0, 0, 4, 1), (1, 0, 0, 4, 2), (1, 0, 0, 4, 3), (1, 0, 0, 5, 1), (1, 0, 0, 5, 2), (1, 0, 0, 6, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_15_ok : ∀ x ∈ part10_15, solved 10 x := by
  exact batch_ok _ _ 0x6ba9c87514205aea631d450816ba987c514025aea61d71048176a98cb512405dab24616c90176ca98b514025daa60570ad01c6a9b875142071aa62dd45081c6a987b5140271aa61d6d048187691cb5a24061d9726e848118cb769a514027061da6ca9015cb5a942873167166ca129cd85c7b698a5140271da6056ca9015acb9428731661db26ad45081876cb9a5140261db2e56904812c5ba48917365a31d6c4a92415cb218a4379672ea61d58c085cb5a94827631716ca29da504dc875ba496312716e9225cd8855acb948276315a1e9472e4901587cba496312632a515ed8c49c5ba94827631714a2ea51c4d9c98ba57463126272e95d18c49cb50a297861372ea5e194084dcba98057263172ea6015c98c5c52173b6a948716dc84da9261cba2173694854b2e9165e04d9ca598427b61359d684b2e41215a9cb7843621496a532de04d9c9ba845726137166de298904dc52ba497813672e6115e9884d85cba927461359e2b2e545081587cba94631262972c9e4518d6cba9875312072ea61d94c481cba98736512072ea61d58c481c621b35a948772ea61d94c481cba98736512072ea61d58c48152cba163948761ea72d94c48187acb93651204b2a5162dc4d9bc216359a874715a486ea0d1dc69ba213847565b2e944e11c958cb74a9623161dab2e544c81587cba94263156a1d32e498c5c5ba98746231715e6ea0990c5c57ba984263171d6ea61098c565a9873bc240596a61cef090165a9873b2c40596a61cecb1015769b38ca42055da632ce908157698b3c4a2055da62cf1288157698ba3c24055da62ceb090157b698a32c4056dda628cb10157693a8c2b0455da4e32e8811576983ac2b4054dda632ac811c659873ab240719661ceac901c659873a2b40719661ce8ad01c685b37a49025a15ecea710096857bc3a492072da15e8e5009587ba36c9420561edb0ea50815876ba3c4920561dae8f124819658a37c2b045961e8f2e48116587a93c2b40669961f0ec811 (by decide +kernel)
def part10_16 : List Key := [(1, 0, 1, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_16_ok : ∀ x ∈ part10_16, solved 10 x := by
  intro x hx; rw [part10_16,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x1e172ea518c49,by decide +kernel⟩
  · exact ⟨0,0x161f2ea518c49,by decide +kernel⟩
  · exact ⟨0,0x54a2bc67391d5528b2d9ce475cb75a9846321800c800cb2f5492bc673a1d5524b2d9ce875cb75a9846321800c800cb2f957acb8463218030000caa71962b2e5c104e0002003250dd4652372ca99751a48dcb296655eb2e118c8600320032a9d528af05ce5b554a2cb17396d72dd6a6118c8600320032cbd524af05ce9b55492cb173a6d72dd6a6118c8600320032cbe55eb2e118c8600c00032a9d5e2b2e4d908601dc003273c658acb9704138000800c943167acb95834080d5800c8c71628af19ce47558a2cb67391d72dd6a6118c8600320032cbd624af19ce8755892cb673a1d72dd6a6118c8600320032cbe55eb2e118c8600c00032a9d528af19ce47554a2cb67391d72dd6a6118c8600320032cbd524af19ce8755492cb673a1d72dd6a6118c8600320032cbe55eb2e118c8600c00032a9d21d72ea58c8601dc003284c650acb9847138000800c943751986dcb2a45d46a1b72ca51957acb846321800c800caa7751948dcb2a65d4692372ca59957acb846321800c800caa74875cba963218030000ca1358a2bc17396d5628b2c5ce5b5cb75a9846321800c800cb2f5892bc173a6d5624b2c5ce9b5cb75a9846321800c800cb2f957acb8463218030000caa754a2bc17396d5528b2c5ce5b5cb75a9846321800c800cb2f5492bc173a6d5524b2c5ce9b5cb75a9846321800c800cb2f957acb8463218030000caa74875cba963218077000ca13578acb9364218105000c9cf1942b2e611c4e0002003250d85eb2e610d4206aa003231c00082de1031528af19ce47554a2cb67391d72dd6a6118c8600320032cbd524af19ce8755492cb673a1d72dd6a6118c8600320032cbe55eb2e118c8600c00032a9c658acb9704138000800c943751948dcb2a65d4692372ca59957acb846321800c800caa754a2bc17396d5528b2c5ce5b5cb75a9846321800c800cb2f5492bc173a6d5524b2c5ce9b5cb75a9846321800c800cb2f957acb8463218030000caa7578acb9364218077000c9cf1962b2e5c104e0002003250c59eb2e560d020356003231d95066b2de0f56541a9cb783d655eb2e118c8600320032a9d94652372ce9d651a48dcb397655eb2e118c8600320032a9d5e2b2e4d908600c0003273dd4652372ca99751a48dcb296655eb2e118c8600320032a9d528af05ce5b554a2cb17396d72dd6a6118c8600320032cbd524af05ce9b55492cb173a6d72dd6a6118c8600320032cbe55eb2e118c8600c00032a9d5e2b2e4d908601dc003273d962b2e49d0c602f8003262c658acb9704138000800c943176acb9582408163800c8871628af19ce47558a2cb67391d72dd6a6118c8600320032cbd624af19ce8755892cb673a1d72dd6a6118c8600320032cbe55eb2e118c8600c00032a9d528af19ce47554a2cb67391d72dd6a6118c8600320032cbd524af19ce8755492cb673a1d72dd6a6118c8600320032cbe55eb2e118c8600c00032a9d21d72ea58c8601dc003284c057acb9843628000800c943751986dcb2a45d46a1b72ca51957acb846321800c800caa7751948dcb2a65d4692372ca59957acb846321800c800caa74875cba963218030000ca1358a2bc17396d5628b2c5ce5b5cb75a9846321800c800cb2f5892bc173a6d5624b2c5ce9b5cb75a9846321800c800cb2f957acb8463218030000caa754a2bc17396d5528b2c5ce5b5cb75a9846321800c800cb2f5492bc173a6d5524b2c5ce9b5cb75a9846321800c800cb2f957acb8463218030000caa74875cba963218077000ca13578acb9364218105000c9cf015eb2e610d8a0002003250d85eb2e610d4206aa003231d96066b2dd0f56581a9cb743d655eb2e118c8600320032a9d95066b2de0f56541a9cb783d655eb2e118c8600320032a9d21d72ea58c8600c0003284d58661f72ce91561a87dcb394655eb2e118c8600320032a9d94652372ce9d651a48dcb397655eb2e118c8600320032a9d21d72ea58c8600c0003284d5e2b2e4d908601dc003273dd4661b72ca91751a86dcb294655eb2e118c8600320032a9dd4652372ca99751a48dcb296655eb2e118c8600320032a9d21d72ea58c8600c0003284d628af05ce5b558a2cb17396d72dd6a6118c8600320032cbd624af05ce9b55892cb173a6d72dd6a6118c8600320032cbe55eb2e118c8600c00032a9d528af05ce5b554a2cb17396d72dd6a6118c8600320032cbd524af05ce9b55492cb173a6d72dd6a6118c8600320032cbe55eb2e118c8600c00032a9d21d72ea58c8601dc003284d5e2b2e4d90860414003273d962b2e49d0c6064c003262c057acb9843628000800c943176acb98425082c6800c887000216ee40c00088bc083,by decide +kernel⟩
  · exact ⟨0,0x16b2de6118c85,by decide +kernel⟩
def part10_17 : List Key := [(1, 0, 1, 1, 2), (1, 0, 1, 1, 3), (1, 0, 1, 1, 4), (1, 0, 1, 1, 5), (1, 0, 1, 2, 1), (1, 0, 1, 2, 2), (1, 0, 1, 2, 3), (1, 0, 1, 2, 4), (1, 0, 1, 3, 1), (1, 0, 1, 3, 2), (1, 0, 1, 3, 3), (1, 0, 1, 4, 1), (1, 0, 1, 4, 2), (1, 0, 1, 5, 1), (1, 0, 2, 1, 1), (1, 0, 2, 1, 2), (1, 0, 2, 1, 3), (1, 0, 2, 1, 4), (1, 0, 2, 2, 1), (1, 0, 2, 2, 2), (1, 0, 2, 2, 3), (1, 0, 2, 3, 1), (1, 0, 2, 3, 2), (1, 0, 2, 4, 1), (1, 0, 3, 1, 1), (1, 0, 3, 1, 2), (1, 0, 3, 1, 3), (1, 0, 3, 2, 1), (1, 0, 3, 2, 2), (1, 0, 3, 3, 1), (1, 0, 4, 1, 1), (1, 0, 4, 1, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_17_ok : ∀ x ∈ part10_17, solved 10 x := by
  exact batch_ok _ _ 0x6871a39c5b045a1e4c72e941168791a3c5b405a068df26d411cab49358721671da604ead501c71698a35b40705da628d6d0168c470b5a9315a1ef1016a4c56bac4805931771ae8e25c5015a85762c4391b5a1f16d28244d687c45ba09315a1f116e824c5c5b4a87963217162ad0e5c985c87b493a026562ea4f1d04995985762c43b1a59e0724ed681158793c1b426a71864dee29015bc93518a472671626dce90985c8793b4a1265626e931cd88555acb849762315a1c72ce69501681cb7935a406b21c95ac524d75c4b06a938162ea5f1855009876ba915c2045f22ea59048157a5983c4261b5dab1412e4e057a950c4b831655ea4da30412dc5b47a9682317169ed09a4e05c8a50b4327966add8b2504e159c5ba478312659c5726ea0c116cb71938a4055d660f12c49a9cb5a947863217166de91a0c49c769358b124a5e6e9320d8855a9cb835746125d966932e00c5759cba4083166b260d5ec51898c5ba47231965db216cc69241c87ba96302155e32ea58c08558bca945736127162de91a4c49c765ba498213716e9225cd8858acb9457361259c72a2e54c11576cba498213632a515ed8c498cba945736127161eea518c85c97ba56482136272e95d18c497ba9c86514205ee9a721450817b6a9815c2045eea63159048187a9c615b42061f1aae5450818cb7a964120561ea72d590481c6b4a259831771e9a6e145081c76a9815b2045aea4f211c815695873c42b1a661d71ae8481159862c1b437a72584a2dc1295bc62519a48377165ae0a90dc5c9862b4a137565ae93209cc555acb9468732166299f2d45081986cb715a2046b260d5ec51896c5ba473219861f196c869241cba98756302172e1ce9a454096bca94582713715ae291e484dc875ba496312716e91a609cc56acb9458271361e99672c5081587cba4963125b2a5162dc84d6cba94582713715a2ea51c8c5c98ba57463125a72e9611c84d7cba5986301272ea615d8c049cba9875630215f2ea61940c49c573b162a498716dda8c49261cba98756302159ee9324e085565cb73a12948662b1d6d8c0495a9cb73124865f2a515ae0c49c9ba84576321715e6e9218c85c59ba7843621716612e9cd885 (by decide +kernel)
def part10_18 : List Key := [(1, 0, 4, 2, 1), (1, 0, 5, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_18_ok : ∀ x ∈ part10_18, solved 10 x := by
  exact batch_ok _ _ 0x76a981b3c5405daa604ef1501761a98b35c405c5aa62cd710186c4507b9a13619e5712c284d867954cb0a31619e5532c28c5 (by decide +kernel)
def part10_19 : List Key := [(1, 1, 0, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_19_ok : ∀ x ∈ part10_19, solved 10 x := by
  intro x hx; rw [part10_19,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x22972dda4d085,by decide +kernel⟩
  · exact ⟨0,0x161b2ea5084dd,by decide +kernel⟩
  · exact ⟨0,0x958e6b2d21f52563a9cb487d656a32d19c8c600320032a9d509ea772c4d954279adcb136656a32d19c8c600320032a9d962b2e49d0c600c0003261c653acb9287408000800c943572948dcb1a655ca92372c65995a8cb467231800c800caa75427a9dcb1365509e6b72c4d995a8cb467231800c800caa75786cba934128030000c9cf194eb2e4a1d020002003250c959e6b2d20f52567a9cb483d6569f2ce1188600320032a9c958e6b2d21f52563a9cb487d6569f2ce1188600320032a9cd5eb2e61188600c0003273d5ca52372c699572a48dcb1966569f2ce1188600320032a9cd4a52372c699352a48dcb1966569f2ce1188600320032a9cd5eb2e61188600c0003273d95eb2e610c8601dc003261c653acb9287408000800c943023a047231c25369acb874d494daa72e1d3595a8cb467231800c800caa725639acb487d4958ea72d21f595a8cb467231800c800caa7485acb9672318030000ca138527a9dcb1366149e6b72c4d995a8cb467231800c800caa75427a9dcb1365509e6b72c4d995a8cb467231800c800caa7485acb9672318030000ca13658acb9274318077000c987195eb2e610c820002003250d5ca61b72c691572a86dcb194656a32d19c8c600320032a9d5ca52372c699572a48dcb196656a32d19c8c600320032a9d216b2e59c8c600c0003284e149ea772c4d985279adcb136656a32d19c8c600320032a9d509ea772c4d954279adcb136656a32d19c8c600320032a9d216b2e59c8c600c0003284d5e1b2ea4d04a01dc003273c657acb9843208000800c94325679acb843d4959ea72e10f595a7cb384621800c800caa725679acb483d4959ea72d20f595a7cb384621800c800caa7485acb9736218030000ca1325369acb874d494daa72e1d3595a7cb384621800c800caa725639acb487d4958ea72d21f595a7cb384621800c800caa7485acb9736218030000ca13357acb9846218077000c9cf572986dcb1a455caa1b72c65195a7cb384621800c800caa7572948dcb1a655ca92372c65995a7cb384621800c800caa7485acb9736218030000ca13852937dcb1a6614a8df72c65995a7cb384621800c800caa7352948dcb1a64d4a92372c65995a7cb384621800c800caa7485acb9736218030000ca13357acb9846218077000c9cf657acb9843218105000c987195eb2e610c820002003250c11c82388c7000211f040c267acb9583408000800c883,by decide +kernel⟩
  · exact ⟨0,0x2172ea5d908c5,by decide +kernel⟩
def part10_20 : List Key := [(1, 1, 0, 1, 2), (1, 1, 0, 1, 3), (1, 1, 0, 1, 4), (1, 1, 0, 1, 5), (1, 1, 0, 2, 1), (1, 1, 0, 2, 2), (1, 1, 0, 2, 3), (1, 1, 0, 2, 4), (1, 1, 0, 3, 1), (1, 1, 0, 3, 2), (1, 1, 0, 3, 3), (1, 1, 0, 4, 1), (1, 1, 0, 4, 2), (1, 1, 0, 5, 1), (1, 1, 1, 1, 1), (1, 1, 1, 1, 2), (1, 1, 1, 1, 3), (1, 1, 1, 1, 4), (1, 1, 1, 2, 1), (1, 1, 1, 2, 2), (1, 1, 1, 2, 3), (1, 1, 1, 3, 1), (1, 1, 1, 3, 2), (1, 1, 1, 4, 1), (1, 1, 2, 1, 1), (1, 1, 2, 1, 2), (1, 1, 2, 1, 3), (1, 1, 2, 2, 1), (1, 1, 2, 2, 2), (1, 1, 2, 3, 1), (1, 1, 3, 1, 1), (1, 1, 3, 1, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_20_ok : ∀ x ∈ part10_20, solved 10 x := by
  exact batch_ok _ _ 0xc5a3619b48275e61a8c716c11598a3c4b127666b2d160dc859c5b4a9867321715a68ed2049dc98b4576a21366b2d160dc85985c46ba721395e1ad413284e56ba50c4328976f21c96904e59ac5b8469321761f196ea4104d587a369c124b62b2d164dc859c5b4a8769321716a1a6d1cc85ca9b4583721662b2d164dc8599c5ba46837125e1724c5ac1295cb6193428a76272d168dc859cb5a9486732171662d299cc85c875ba469213716e925a0dc855acb9486732161e7186d68d01587cba46921362572e90dc85957c4b26a931862e9e595304818bca967412055f2e8da520815c57261ab49386631ead9450815a972c4b138669f2d164a0c59c5b47a968231715a9cad244e1ca9b4586731269f2d164a0c597c5ba469281362571c85ac1295cb6192437a865f2d168a0c59cb5a74968231715e6d29a08c5c985ba467312716e91da4a0c55acb749682316259f2d528481598cba46731265d72e90a0c595683c172b4a972e9da60d4085cb8a957302165e32d168e4859cb5a947683217162da925cc85c87b45a39216632e91659cc495acb947683216a55f2d8e0085587cb4a39216572a521acdc85c9ba8456732171626e919cc85c58ba94673127256ea190dc8567bac98514205eea6195304817ba986c5140259eea61710481ca5983674b1261eb24596c90187ca96b5140261e986570ad01c5b46a928137716ada50a0dc5ca9b458673126f2a4da15d0096c5ba4921837661d71ae884115cb6192438a75972d26a0c49dcb5a64928137716da6a1c904dc985ba467312672e91619cc495acb649281376619f2d528481598cba46731266972da104dc97c5ba461389261f196c4a9241cb8a9576031272e9425a09cc5cb5a948672317162da925cc85c87b45a69312632e91659cc495acb9486723161f29584a6d01587cb4a69312572a521acdc85c5ba9486723171662e989d0c5c58ba94673127256ea190dc855cba7986032172ea5a1cd4085cba985760312572ea619cc085c57361b2a948716d9cc4a9261cba7361294855f2e9165a0c49ca598476b231662b196cdc0855a9cb68412735d6a532da0c49c9ba845672317165ee98a10c5c57ba496831272e6115a89cc5 (by decide +kernel)
def part10_21 : List Key := [(1, 1, 3, 2, 1), (1, 1, 4, 1, 1), (1, 2, 0, 1, 1), (1, 2, 0, 1, 2), (1, 2, 0, 1, 3), (1, 2, 0, 1, 4), (1, 2, 0, 2, 1), (1, 2, 0, 2, 2), (1, 2, 0, 2, 3), (1, 2, 0, 3, 1), (1, 2, 0, 3, 2), (1, 2, 0, 4, 1), (1, 2, 1, 1, 1), (1, 2, 1, 1, 2), (1, 2, 1, 1, 3), (1, 2, 1, 2, 1), (1, 2, 1, 2, 2), (1, 2, 1, 3, 1), (1, 2, 2, 1, 1), (1, 2, 2, 1, 2), (1, 2, 2, 2, 1), (1, 2, 3, 1, 1), (1, 3, 0, 1, 1), (1, 3, 0, 1, 2), (1, 3, 0, 1, 3), (1, 3, 0, 2, 1), (1, 3, 0, 2, 2), (1, 3, 0, 3, 1), (1, 3, 1, 1, 1), (1, 3, 1, 1, 2), (1, 3, 1, 2, 1), (1, 3, 2, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_21_ok : ∀ x ∈ part10_21, solved 10 x := by
  exact batch_ok _ _ 0xb5c4a87932165e329acd65081587c4b6a31295e1acf169248195c4b87a231659f2e28d65081587c496b213a59ee8e1712481ac5b849731265da7228d6c90176ca38b594025da28e570ad01c5b4a87963127162a5ed184c9c87b456a312971a28dd6d24815bc4a389761259e2d68e70901587c4b6a312959ee8e2570811c85761a24b3959e328e56c90167c8a935b40259ea4e170ad01c5b4a87963127162e9d25848dc87b456a213971aa4e15cad0176398cb5a2405da14e72ca81176c398b5a40271d8e62d69009cb5a849761327162e5d29848dc68397b5a40271a0e5d6ca9015acb849761325a1cf2e568901687cb395a20458e32dd64a901b5c4a76932185d96b10ee40a15a9c478612b36ad711e4c4a195bc4a37968125db26ce9610815bac47931286572e8de505a09ac5b9478321659f256cea1081576c4ab931285d72d29a4c4a1acb457693812716a6d1da0c85c57b4a6931285f16d29a4c4a185c4b76a231959f2d68e610815bac479613826e1711e884e598c5ba47923165da328e56c901576c48ba21395d72d21a884e58cb4576a29137162ad1da48c5c57b486a21395f16d21a884e59c5ba478361259d7208e6c1295cb937a416826572d1e984e09cb5a94786312716612dda8c85c765ba4931285f2e915a4c4a15acb9478631259ea72cd610815a7cb96431285e972e590c4a157c461b2a9385dad7100a8e615bac4796138271ee8da561009ca59837b461259f2964e2d081576c4ab931285d72d29a4c4a1c5b4a7698312716ade51a0c85c57b4a6931285f16d29a4c4a19c5ba47836125da1726e88c115cb9378416a26572d1e984e09cb5a94786312716e5e98a10c5c765ba4921385f2e915a484e15acb9478631259e6b2d4a0d01576cba4921385e972e590c4a18c5ba479361259f216cca92415cb837a416925d72ea580c4a1cb5a94786213716e1e98a50c5c765ba492138716e91e584a0d5acb9478621359ceb2d4a6101576cba4921385f2a515ac84e1c5ba947862137161eea518c49c97ba56421385e72e959084e15bc4a369821761ea584ef150187ba96135c4062dea584d7101b5c4698a3127661d7102da84d698c4b3a0275672e8d61049d9 (by decide +kernel)
def part10_22 : List Key := [(1, 4, 0, 1, 1), (1, 4, 0, 1, 2), (1, 4, 0, 2, 1), (1, 4, 1, 1, 1), (1, 5, 0, 1, 1), (2, 0, 0, 1, 1), (2, 0, 0, 1, 2), (2, 0, 0, 1, 3), (2, 0, 0, 1, 4), (2, 0, 0, 1, 5), (2, 0, 0, 2, 1), (2, 0, 0, 2, 2), (2, 0, 0, 2, 3), (2, 0, 0, 2, 4), (2, 0, 0, 3, 1), (2, 0, 0, 3, 2), (2, 0, 0, 3, 3), (2, 0, 0, 4, 1), (2, 0, 0, 4, 2), (2, 0, 0, 5, 1), (2, 0, 1, 1, 1), (2, 0, 1, 1, 2), (2, 0, 1, 1, 3), (2, 0, 1, 1, 4), (2, 0, 1, 2, 1), (2, 0, 1, 2, 2), (2, 0, 1, 2, 3), (2, 0, 1, 3, 1), (2, 0, 1, 3, 2), (2, 0, 1, 4, 1), (2, 0, 2, 1, 1), (2, 0, 2, 1, 2)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_22_ok : ∀ x ∈ part10_22, solved 10 x := by
  exact batch_ok _ _ 0x9c6ba458371271a552e1e8c49c65b49a83721672e91a15cc4995cba468371255a632e91cc855a8cb674921366972da11cc4967c4b25a931862e9e719450818b6a9c5740215a2ea715d0085c57261ab493855a9f24ad0e055a972c4b138669f2d164a0c59c6b45a9782317196ad1ca60c5ca9b4685731269f2d1a4a0c557c5ba4692813559f26d22884d5986cb4a731255b2d1ea4a0c57c6ba45928137196e6921c84dc65b47a928315f2e91a56084d75cba4692813559e72e9208c55a9cb68473125e972da52084d5683c172b4a955b21ecc492a5cb7a938612055e32d168e4859c6835172ba497195ce0ac6a51c658327b1a4971960c9ec69255acb9468732155a2b2d25cc8556acb894372155aa532e0dc85c6ba9458732171a16ea51cc85c65ba94837217196ea520dc857ba9c86154025eea6319450817b6a985c402159eea617100855c6ba429831755ab0a52e0dc5876a915c204b5a1ea4570812dc6b45a92873171aad650a0dc5ca9b468573125b1ea616d00855c6ba492873155b0a6e1e904d5986cb4a731255b2d26a0dc85c65ba49287317196e69209c4dc9865b4a7312672e91a15cc4956cba4928731558a72e9204dd5a9cb684731266972da11cc49562173c8ba4955b1c84e2d2a55cb21738a4964972d1a9e44e1cb6a945827137196e291e484dc62b45a8913771ae916609cc55acb9468271355ab226dc904d562cb4a89137572a51a2dc84dc6ba9458271371966e9209c4dc65ba9482731725ae9611c84d6721c35ba49872ea5e194c481cba98376150272ea60dd85409c52163b7a948715ac84dea521cba2153794864b2e9165a04ddc621735ab984595e8872e4d2167acb213948569db2d44e5209c5ba69847231715a6e921c8c5c59ba68427317256e9a109cc565cba98472315962b2e49d0c5658cba9427315a172ea509cc576a93b85c2405daa60ed7090176a983b5c2045cdaa616cb101687bc395a4205a1ee70d69081687b39c5a4025a1ece5712881687ba395c2405a1ee68d709016879ba35c2045a2e8dd64b10168793ac5b2405a1f24e96c9016873a9c5b4025a1cea570ad01c7693a85b24071da60e96c901c76983a5b20470dda6168ad01 (by decide +kernel)
def part10_23 : List Key := [(2, 0, 2, 1, 3), (2, 0, 2, 2, 1), (2, 0, 2, 2, 2), (2, 0, 2, 3, 1), (2, 0, 3, 1, 1), (2, 0, 3, 1, 2), (2, 0, 3, 2, 1), (2, 0, 4, 1, 1), (2, 1, 0, 1, 1), (2, 1, 0, 1, 2), (2, 1, 0, 1, 3), (2, 1, 0, 1, 4), (2, 1, 0, 2, 1), (2, 1, 0, 2, 2), (2, 1, 0, 2, 3), (2, 1, 0, 3, 1), (2, 1, 0, 3, 2), (2, 1, 0, 4, 1), (2, 1, 1, 1, 1), (2, 1, 1, 1, 2), (2, 1, 1, 1, 3), (2, 1, 1, 2, 1), (2, 1, 1, 2, 2), (2, 1, 1, 3, 1), (2, 1, 2, 1, 1), (2, 1, 2, 1, 2), (2, 1, 2, 2, 1), (2, 1, 3, 1, 1), (2, 2, 0, 1, 1), (2, 2, 0, 1, 2), (2, 2, 0, 1, 3), (2, 2, 0, 2, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_23_ok : ∀ x ∈ part10_23, solved 10 x := by
  exact batch_ok _ _ 0xc6b4587a29137196ad21e48c5c68b457a2139631ad15e884e55c6ba489721355b262dca90c55876cb4a213955b2d229c4a4dc65ba4897213719652e1e88c5c8765b4a2139632e919d484e556cba489721355a632e91cc495a8cb674213962972d9d084e565c4ba978321595eacf1244a16a9c4587b2136adb1164e085d65c4b987a321596e5eb120c856bac4593821766db1168e085d5c6ba497832155aa712de0c855986cb47a21355b2d29e4e085c65ba497832171aa56d1e0c85c69b4587a2137196d29e4e08565c48ba79231595ee0b1284e56bac459783126e1b1168a4c5d5c6b84a7923155a2b12de48c55a96cb47831255b2d21e8a4c5c6b45a97823171a296d1e48c5c6ab459783127196d21e8a4c55c6ba487932155a71ed2a0c85598c46b3a2176572d1a9e0c49cb6a9457832171a6d691e0c85c695ba47831271ae915e4e0855acb9467832155a6b2d1e0c85569cba478312569b2e5d0e08565c47ba29138596f1e90a4e056bac4597831259e2ea54500b15c6b74a2913855b1eae60904d5a96cb4783126972d1a5e0c49c6b45a9782317195ed2a4a04dc6ab459783126b1ad165e0c495c6ba497823155a71ed2a0c85598c46b7a3126572d1a9e0c49c65ba497823171966d29e08c5c695ba47831271ae915e4a0c556cba497823155aa72dca10c5569cba478312569b2e5d0e085568371c2ba4955b1e0c4ad2a55cb83712a4966172d1a9e4c49cb6a945782317196de92608c5c68b45a7931271ae9165e084d5acb9467823155aa32dca50c5568cb4a79312572a519eca0c5c6ba9457823171966e91e08c5c65ba9478213725ae95d0a0c56bc4a359821761e866cdb150187a91b36c50461c6ce9a5710165c4b98a73215966f10ea09c598c137b6a405672e8da1049d5c5a3619b482755a6b20ed09c5598a3c4b127666b2d160dc859c6b4598a732171966d28e1c85c98b4675a21366b2d1a0dc85565c48ba79231596e3109e8e457bac450693186f21c9a904e555c6ba489732155ab22d1e4c49587a369c124b62b2d164dc859bc6a9358471271a96d21e4c49ca9b468372156f2a4da1451c99c5ba468371255a722d1e8c495876cb4a921355b2d26a0dc85 (by decide +kernel)
def part10_24 : List Key := [(2, 2, 0, 2, 2), (2, 2, 0, 3, 1), (2, 2, 1, 1, 1), (2, 2, 1, 1, 2), (2, 2, 1, 2, 1), (2, 2, 2, 1, 1), (2, 3, 0, 1, 1), (2, 3, 0, 1, 2), (2, 3, 0, 2, 1), (2, 3, 1, 1, 1), (2, 4, 0, 1, 1), (3, 0, 0, 1, 1), (3, 0, 0, 1, 2), (3, 0, 0, 1, 3), (3, 0, 0, 1, 4), (3, 0, 0, 2, 1), (3, 0, 0, 2, 2), (3, 0, 0, 2, 3), (3, 0, 0, 3, 1), (3, 0, 0, 3, 2), (3, 0, 0, 4, 1), (3, 0, 1, 1, 1), (3, 0, 1, 1, 2), (3, 0, 1, 1, 3), (3, 0, 1, 2, 1), (3, 0, 1, 2, 2), (3, 0, 1, 3, 1), (3, 0, 2, 1, 1), (3, 0, 2, 1, 2), (3, 0, 2, 2, 1), (3, 0, 3, 1, 1), (3, 1, 0, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_24_ok : ∀ x ∈ part10_24, solved 10 x := by
  exact batch_ok _ _ 0x56cba4789231559eb2d2248c5567cba489213569b2de10a4c557c46a9b832155dab12ce60855a9c4786b2136ad711e4e0859c57ba369481255edb12628c495bac47938216716e8de585209a57cb469381255e993262cc49576c4ab938216972d1e5a0c49ac76b459381271d96d2628c49c765ba4938216af1d96520c4957c46ba8923155daf120aa4c55bac479683126e1711e8a4c59857cb46a291355db2ad26084d576c48ba29316172d1e9a484d8c76b45a291371d96d2a6084dc765b84a293162f1d9692484d67935182cb4a59d60e4b06e916759328c1b4a59d64ca306d29c67ba4598321719ed652a0c85c675ba493821719d6e924e08556cba479832155a5f2e920c85567cba493821559f2e924e08557c46ba2983155ef1a90a4e055bac4796831262ea5db141049576cb4a2983155db2ad24a04d5a976c4b83126972d1e5a0c49c7b46a95823171d96d2a4a04dcba7659483126af1d96520c495c6ba4792813559f26d22884d562c47b9a13855b2d1ea4a0c5c67ba4592813719d52e62884dc675ba49283171ae91e56084d56cba4792813559eb2d24a04d567cba492831569b2de52084d572163c8ba4955db084e2e9255cb21738a4964972d1e9a44e1c621835b7a947195e086cea51c657812b3a497195e04ace92565cb7a948231595eb2d2608c565acb79428315a972de50a0c5c576ba948231715daea5208c5c57ba6942831715ee9a50a0c587a93b6c520461ea4ed9709018367a95b204c58e1ea56c813165c4b98a73125966ea311c4c9698c457b312a59e6ce17100a965c4b98a731259672e129c48d698c457b213a59ee8e56081315c6b94a8713255a72a12dc48d7963a85c204b59e4ea170812dc6b4598a721371a6d6129c48dc98b4675213a58f21e568812db6c4587a3912596eb121e4c85658c4b7a3129619712de8c4a596c4587b2a135966f121e88c5658c497b213a6197125ec84e95c6ba489731255aa5321ecc855876cb4a31296172d19e8c4a5c65ba489731271a96d21e4c85c68b457a3129631ad15e8c4a565c4b87a9312596f2291e4c85658c4b7a3129619712de8c4a55c6ba489731255b2a2dca50c55876cb4a21396172d19e884e5 (by decide +kernel)
def part10_25 : List Key := [(3, 1, 0, 1, 2), (3, 1, 0, 1, 3), (3, 1, 0, 2, 1), (3, 1, 0, 2, 2), (3, 1, 0, 3, 1), (3, 1, 1, 1, 1), (3, 1, 1, 1, 2), (3, 1, 1, 2, 1), (3, 1, 2, 1, 1), (3, 2, 0, 1, 1), (3, 2, 0, 1, 2), (3, 2, 0, 2, 1), (3, 2, 1, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_25_ok : ∀ x ∈ part10_25, solved 10 x := by
  exact batch_ok _ _ 0x576cb49a831255edb12628c85579c468b312a655f11a2cc4a957c4698b2a1355daf126288c5579c468b213a655f11a2c84e9576cb49a821355da93262c8c559876c4b213a6572d1e1884e9c765b49a821371d96d26288c5cb976584213a66f1d961084e9576cb4a8932155ee9b1224c8557ac4698b21355db12e28e48557c46ba8923155e6db12288c557bc46a8931255db1262ca8c55c7ba468932155eb1ad224c8557a6cb48931255f2d1a28e485c76ba458932171dad69224c85c76b45a8931271dad1628e48557c46ba8923155da312e8a44d57bc46a893126d5f11aa24c49576cb4a8923155dab12e248c557a6cb48931255f2d1a28a4c5c765b4a8923171da96d2248c5c76b45a8931271dad1628a4c55c6ba4789231559f22d2a48c5569c47b8a31255b2d1ea2484dc67ba4589231719ed692248c5c675ba48921371ae91e14a4c5 (by decide +kernel)
def part10_26 : List Key := [(3, 3, 0, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_26_ok : ∀ x ∈ part10_26, solved 10 x := by
  intro x hx; rw [part10_26,List.mem_singleton] at hx; subst x; intro m; fin_cases m
  · exact ⟨0,0x9a16a51f70ed1eda2a54c81320002003260c995ea52370ed18e1ea56c81320002003270c7b68a953204c8000800c983ac865794213b803b800ca071ce16a5ac81320002003250c995ea52372cd2657a948dc3b4eea5da140b1200320032b3c6387a95b204c8000800c9c31eda2a54c81320002003260c7385a96b204c8000800c943ab6c479381258076800c8c71f24ee19140aa0002003240c7b28a963504c8000800c883,by decide +kernel⟩
  · exact ⟨0,0x16a711e1884ed,by decide +kernel⟩
  · exact ⟨0,0x15eb1a52e048d,by decide +kernel⟩
  · exact ⟨0,0x15f11aa6e084d,by decide +kernel⟩
def part10_27 : List Key := [(4, 0, 0, 1, 1), (4, 0, 0, 1, 2), (4, 0, 0, 1, 3), (4, 0, 0, 2, 1), (4, 0, 0, 2, 2), (4, 0, 0, 3, 1), (4, 0, 1, 1, 1), (4, 0, 1, 1, 2), (4, 0, 1, 2, 1), (4, 0, 2, 1, 1), (4, 1, 0, 1, 1), (4, 1, 0, 1, 2), (4, 1, 0, 2, 1), (4, 1, 1, 1, 1), (4, 2, 0, 1, 1), (5, 0, 0, 1, 1), (5, 0, 0, 1, 2), (5, 0, 0, 2, 1), (5, 0, 1, 1, 1), (5, 1, 0, 1, 1), (6, 0, 0, 1, 1)]
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma part10_27_ok : ∀ x ∈ part10_27, solved 10 x := by
  exact batch_ok _ _ 0x65a987c4b231596a61f12c8c565a987c42b31596a61f10acc57569c48ab2315d5a6312ac8c575698c4ab2135f15a6290acc57569c48ba3215d5a62f128c8575698c4b3a215d5a6312ce8857569c48b2a135d5a722e9084d75698c4b2a315f15a62d2884d76598cb4a2315d966312e88c576c598b42a315f19662d0a8c5c65987b4a231719661ed288c5c65987b42a31719661ed0a8c58657c4ab92136195f12a6c8c58ca65794213b6b2195e5084ed865cb479a32161971ed268c85865c47b9a312619711e6ce8858657c4b9a2316196df12688c5865c47b9a312619711e6ca8c5875cb469a23161d71ad2688c58756cb49a21361f2d1658a8c5c756b489a23171d5a2d2688c5c7568b49a21372dd5a250a8c5b865c47a39126195f12a6cc498657cb4a39216f2195e924c499865c47b2a136195f12ea484d8657c94b2a31672195ed2884d875cb46a932161d71a92e4c858756cb4a392161d5b2d28e485c756b48a932171d5a2ad24c85c7568b4a392171d5a2d28e48586c45ba792316195f12e8a44d8cb657a493126f2195e924c49875cb46a291361d5932a6c84d8756cb4a293161f2d169a484dc756b48a291371d5ae2a5084dc7568b4a293172dd5a292484d6521938c7ba45961e4870ee916587912c3b4a5961e44b0ed29c7658ba4923171d962d2a48c5c7b658a4293172dd96290a4c58765cba4923161d972e9248c5876cb5a4293161db2d690a4c5 (by decide +kernel)
set_option maxRecDepth 12000 in
set_option maxHeartbeats 0 in
lemma full10 : ∀ x ∈ grid 10, solved 10 x := by
  have eq : grid 10 = part10_0 ++ part10_1 ++ part10_2 ++ part10_3 ++ part10_4 ++ part10_5 ++ part10_6 ++ part10_7 ++ part10_8 ++ part10_9 ++ part10_10 ++ part10_11 ++ part10_12 ++ part10_13 ++ part10_14 ++ part10_15 ++ part10_16 ++ part10_17 ++ part10_18 ++ part10_19 ++ part10_20 ++ part10_21 ++ part10_22 ++ part10_23 ++ part10_24 ++ part10_25 ++ part10_26 ++ part10_27 := by decide +kernel
  rw [eq]
  intro x hx
  simp only [List.mem_append, or_assoc] at hx
  rcases hx with h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h|h
  · exact part10_0_ok _ h
  · exact part10_1_ok _ h
  · exact part10_2_ok _ h
  · exact part10_3_ok _ h
  · exact part10_4_ok _ h
  · exact part10_5_ok _ h
  · exact part10_6_ok _ h
  · exact part10_7_ok _ h
  · exact part10_8_ok _ h
  · exact part10_9_ok _ h
  · exact part10_10_ok _ h
  · exact part10_11_ok _ h
  · exact part10_12_ok _ h
  · exact part10_13_ok _ h
  · exact part10_14_ok _ h
  · exact part10_15_ok _ h
  · exact part10_16_ok _ h
  · exact part10_17_ok _ h
  · exact part10_18_ok _ h
  · exact part10_19_ok _ h
  · exact part10_20_ok _ h
  · exact part10_21_ok _ h
  · exact part10_22_ok _ h
  · exact part10_23_ok _ h
  · exact part10_24_ok _ h
  · exact part10_25_ok _ h
  · exact part10_26_ok _ h
  · exact part10_27_ok _ h
def table : ℕ := 0x3444400000000000000221c800000c8521a064068c30000000000000000000000000000000000000000000000000000000000000000000000006a19000000000000000000000000000000000205c80000000000000010a38000000c6a8270d02a360000000000000000000000000000000003054800000000000000111aa00000438a0350d02e2600000000000000000000000000001a22416843000005a824a70510a362d41443899a22390d42000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008999000000000000000000000000000000000109c80000000000000020638000000b8a828cd04636000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022238000000000000004443400001084e2205c088b300000000000000000000000000000000010e2a000000000000004053800000446a044cd031a600000000000000000000000062624a8c5142360000000002221c18833313144469a221b9113200000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000308c8000000000000002119a00000198a9070c04e16000000000000000000000000ca120000026443000008b8293304a06364cc14ca11d070b20cc200000000000000000000000000000000020e1a00000000000000408b800000216a908cc051960000000000000000000000008c62942c4a2236000010a0e000002843350b150a0dd08cb210b2000000000000000000000000588a9310d308c700000606a940cd408b7000004469d08cb85195000000000000000000045c1053819170322c42463105461918c3230324630e5461518c2a223100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000008d19000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010d480000000000000002a3a00000c18a0388d06626000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000010a3a000000000000001113800001016a0468d085a60000000000000000000000000000000003222800000000000000421a80000119092305408ca30000000000000018d090000000000b885162260000000000c685181a68c8506308e3213911a2000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000020cc8000000000000000463a00000c4469850c06a1600000000000000000000000000000000000000000000000000000000000000000000000000000000000000000022c48000000000000003444300000ca829a30522c4768c12c1899850b308c200000000000000000000000000000000030a1a00000000000000405aa00001032a1888c07116000000000000001423a0000000001a10d20cc700001086a8000011137702350329d888b87115000000000000003310a0000000001c284b2226000010b0a1c28542c2700000e108d888b310a20000000001950416a060000000001950332842662105c4199883971056620ccc0899882b222100000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000002063a00000000000000210b8000010346a04cc089960000000000000000000000000000000003062a000000000000004099a00000c42a2068c08d16000000000000002223a00000c88a8000010d47000000000220cd210b78c234c429e068b88d1500000000000000000000000000000000000000000000000000000000000000000000000000000000000000000023038000010a62a22c523037000000000000004443388b130169a04cb408b20000000000000042d0a00000cc0a232853302700000000023284c21a6000011908e068b40ca2000000000214c41898685a106341a168398d05000000000214c34283285a0d0b08a1682c21a10000000000000000000000000000000003421800000000000000441980000118462340a08d130000000000000028c89000009c22800002621600000a32280000281968d0311a05d4609a1192000000000000003508a00000e222400003421600000e222a260c44c1700000e0459c409b111200000d182000002660600000d18180000344426a110d421d3843270856a10cd4215a809342110000000000000044c8a000011a229a80c35017000011a224000044196000011845a3409c0d120000111620000028586899111321d464328c8500001116180000444328990d13216260944191000011942234444688700000e1419c44338885000011941a344346885000011908a3409461118d1086340d4641a318271106cc409a841346018d1070b40a2641445818d105194063440c6880
def num (r : Fin 10 → Bool) : ℕ := (if r 0 then 1 else 0) + (if r 1 then 2 else 0) + (if r 2 then 4 else 0) + (if r 3 then 8 else 0) + (if r 4 then 16 else 0) + (if r 5 then 32 else 0) + (if r 6 then 64 else 0) + (if r 7 then 128 else 0) + (if r 8 then 256 else 0) + (if r 9 then 512 else 0)
def incidence (r : Fin 10 → Bool) (i j : Fin 5) := if i = j then false else r (pairBit i j)
def kind (r : Fin 10 → Bool) := Fin.ofNat 14 ((table >>> (19*num r)) % 16)
def perm (r : Fin 10 → Bool) (i : Fin 5) := Fin.ofNat 5 ((table >>> (19*num r+4+3*i.val)) % 8)
def classified (r : Fin 10 → Bool) := decide (
  (∑ i : Fin 5, (univ.filter (fun j => incidence r i j = true)).card) < 10 →
  (∀ i j k, incidence r i j = true → incidence r j k = true → incidence r i k = false) →
  ((kind r).val ∈ ([0,1,2,3,5,6] : List ℕ) ∨ kind r = 4 ∨ kind r = 7 ∨ kind r = 8 ∨ kind r = 9 ∨ kind r = 10) ∧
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
        ∃ g : Fin 13 ↪ Fin 23, (∀ i, g i ∈ T) ∧ ∀ i j, C.Adj (g i) (g j) → edge e a b c d f q i j=true := by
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
          ∃ g : Fin 13 ↪ Fin 23, (∀ i, g i ∈ T) ∧ ∀ i j, C.Adj (g i) (g j) → edge e a b c d f q i j=true := by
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
    refine ⟨a,b,c,d,f,rfl,rfl,rfl,rfl,rfl,q,hel,rfl,g,?_,?_⟩
    · intro i
      by_cases h : i.val < 5
      · rw [g0 i h]; exact (hx _).1
      · exact (mem_sdiff.mp (gU i (by omega))).1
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
    (ok : ∀ z ∈ grid j, solved j z) : goal m C := by
  let T := univ \ S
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
  obtain ⟨a,b,c,d,f,_,_,_,_,_,q,hel,hq,g,hg,adj⟩ := indexedOutside C T ts x hx hn j eq
  have mem : (a,b,c,d,f) ∈ grid j := packed_mem_grid j a b c d f q hel hq
  obtain ⟨k,w,good⟩ := ok _ mem m
  have qe : qMax a b c d f = q := Fin.ext ((Nat.mod_eq_of_lt (by rw [←hq];exact q.isLt)).trans hq.symm)
  change cert m (edge j a b c d f (qMax a b c d f)) k w = true at good
  rw [qe] at good
  exact finish S sz ind ht ha (fun i => (mem_sdiff.mp (hg i)).2) adj good

end FiveBranch
open FiveBranch SimpleGraph Finset
open scoped Classical
set_option maxHeartbeats 3500000 in
theorem OMA.solution : OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1_H2_R1_H1_R1.H1 := by
  classical
  intro m C
  dsimp only
  intro ht ha _ _ ex easy sparse
  obtain ⟨S,⟨sz,ind⟩,bs⟩ := ex
  let T : Finset V := univ \ S
  let B := T.filter (fun a => 2 ≤ (T.filter (C.Adj a)).card)
  change B.card = 5 at bs
  have small : (∑ v ∈ B, (B.filter (C.Adj v)).card) < 10 :=
    lt_of_not_ge fun z => sparse ⟨S,⟨sz,ind⟩,bs,z⟩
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
  have sp : (∑ i : Fin 5, (univ.filter (fun j => incidence r i j = true)).card) < 10 := by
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
  rcases types with he|he
  · exact (easy S sz ind bs x (kind r) he (fun i => ⟨(mem_sdiff.mp (mem_filter.mp (xb i)).1).2,(mem_filter.mp (xb i)).2⟩) xc).elim
  have be : T.filter (FiveBranch.branch C T) = B := by
    refine Eq.trans ?_ (OMA.R_Erdos1182_erdos_1182_variants_small_values_R2_H2_R1_H4_R1_H2_R1.branch_count_eq C T)
    ext a
    simp only [mem_filter, FiveBranch.branch]
  have hx (i) : x i ∈ T ∧ FiveBranch.branch C T (x i) := mem_filter.mp (be.symm ▸ xb i)
  apply actual C S sz ind ht ha x (kind r) hx (be ▸ bs) xc
  rcases he with h|h|h|h|h
  · rw [h]; exact full4
  · rw [h]; exact full7
  · rw [h]; exact full8
  · rw [h]; exact full9
  · rw [h]; exact full10
