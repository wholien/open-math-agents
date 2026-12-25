import OMAReductions.R_arxiv_2309_16252_R2_H1_R3_H1_R1

-- Step arxiv-2309.16252.R2.H1.R3.H1.R1.H1: hypothesis H1 of reduction arxiv-2309.16252.R2.H1.R3.H1.R1
-- Credit: @wholien
open Function Subgroup
open scoped commutatorElement Pointwise
namespace SolubleSupplements
variable {G : Type*} [Group G]
section
-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma force_top (hp : commutator G = ⊤) (N L : Subgroup G)
    [Group.IsSolvable N] [L.Normal] (h : N ⊔ L = ⊤) : L = ⊤ := by
  let π := QuotientGroup.mk' L
  have hs : Surjective π := QuotientGroup.mk'_surjective L
  have hl : L.map π = ⊥ := (L.map_eq_bot_iff).mpr (by simp [π])
  have onto : Surjective (π.comp N.subtype) := by
    apply MonoidHom.range_eq_top.mp
    rw [MonoidHom.range_comp,range_subtype]
    have e := congrArg (Subgroup.map π) h
    rw [Subgroup.map_sup,hl,map_top_of_surjective π hs] at e
    simpa using e
  have hsol : Group.IsSolvable (G ⧸ L) := Group.isSolvable_of_surjective onto
  have perfect := map_commutator_eq G π
  rw [hp,map_top_of_surjective _ hs,π.range_eq_top_of_surjective hs] at perfect
  apply top_unique
  intro g _
  apply (QuotientGroup.eq_one_iff g).mp
  by_contra hn
  have : Nontrivial (G ⧸ L) := ⟨_,_, hn⟩
  exact (Group.IsSolvable.commutator_lt_top_of_nontrivial (G ⧸ L)).ne perfect.symm

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma normal_generation (hp : commutator G = ⊤) (N S : Subgroup G)
    [Group.IsSolvable N] (h : N ⊔ S = ⊤) : normalClosure (S : Set G) = ⊤ :=
  force_top hp N _ (top_unique (h ▸ sup_le_sup_left (show S ≤ normalClosure (S : Set G)
    from fun _ hs => subset_normalClosure hs) N))

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma derived_smaller (N : Subgroup G) [Group.IsSolvable N]
    (B : Subgroup G) (h : B ≤ N) (hb : B ≠ ⊥) : ⁅B,B⁆ < B := by
  have : Group.IsSolvable B := Group.isSolvable_of_isSolvable_injective
    (Subgroup.inclusion_injective h)
  have : Nontrivial B := B.nontrivial_iff_ne_bot.mpr hb
  have step := (map_subtype_lt_map_subtype (G' := B)).mpr
    (Group.IsSolvable.commutator_lt_top_of_nontrivial B)
  rw [map_subtype_commutator, ← MonoidHom.range_eq_map, range_subtype] at step
  exact step

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma central_from_supplement (S B : Subgroup G) [B.Normal]
    (hg : normalClosure (S : Set G) = ⊤) (h : S ≤ centralizer (B : Set G)) :
    B ≤ center G := by
  have c : (⊤ : Subgroup G) ≤ centralizer (B : Set G) := by
    rw [← hg]
    exact normalClosure_le_normal h
  intro b hb
  exact mem_center_iff.mpr fun x => (mem_centralizer_iff.mp (c (mem_top x)) b hb).symm

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma fixed_free_commutator [Finite G] (N S : Subgroup G) [N.Normal]
    [Group.IsSolvable N] (hg : normalClosure (S : Set G) = ⊤)
    (hs : N ⊔ S = ⊤) {Ω : Type*} [MulAction G Ω] [Nontrivial Ω]
    (a : Ω) (trans : ∀ b : Ω, ∃ x : G, x • a = b)
    (ha : ∀ s ∈ S, s • a = a) :
    ∃ d : G, ∃ s ∈ S, ∀ b : Ω, ⁅d,s⁆ • b ≠ b := by
  let P := MulAction.stabilizer G a
  have sp : S ≤ P := fun s h => MulAction.mem_stabilizer_iff.mpr (ha s h)
  have small : P ≠ ⊤ := by
    intro e
    obtain ⟨b,hb⟩ := exists_ne a
    obtain ⟨g,rfl⟩ := trans b
    exact hb (MulAction.mem_stabilizer_iff.mp (show g ∈ P by rw [e]; trivial))
  let pool := {B : Subgroup G | B.Normal ∧ B ≤ N ∧ B ⊔ P = ⊤}
  have start : N ∈ pool :=
    ⟨inferInstance,le_rfl,top_unique (hs ▸ sup_le_sup_left sp N)⟩
  obtain ⟨D, ⟨dn,dn',dp⟩, minimal⟩ :=
    (Set.toFinite pool).exists_minimal ⟨N,start⟩
  have dne : D ≠ ⊥ := by
    intro eq
    rw [eq] at dp
    exact small (by simpa using dp)
  have dec := derived_smaller N D dn' dne
  let T := ⁅D,D⁆ ⊔ P
  have tne : T ≠ ⊤ := fun h => dec.not_ge
    (minimal ⟨inferInstance,dec.le.trans dn',h⟩ dec.le)
  have pt : P ≤ T := le_sup_right
  have ex : ∃ d ∈ D, ∃ s ∈ S, ⁅d,s⁆ ∉ T := by
    by_contra! h
    apply tne
    apply top_unique
    rw [← hg]
    unfold normalClosure
    apply (Subgroup.closure_le T).mpr
    intro v hv
    obtain ⟨x,hx,hc⟩ := Group.mem_conjugatesOfSet_iff.mp hv
    obtain ⟨g,rfl⟩ := isConj_iff.mp hc
    obtain ⟨p,hp,d,hd,rfl⟩ := mem_sup_of_normal_right.mp
      (show g ∈ P ⊔ D by rw [sup_comm,dp]; trivial)
    have hh := T.mul_mem (h d hd x hx) (pt (sp hx))
    rw [commutatorElement_def, inv_mul_cancel_right] at hh
    rw [mul_inv_rev]
    rw [mul_assoc p d x, ← mul_assoc (p * (d * x)), mul_assoc p (d*x)]
    exact T.mul_mem (T.mul_mem (pt hp) hh) (T.inv_mem (pt hp))
  obtain ⟨d,hd,s,hS,he⟩ := ex
  refine ⟨d,s,hS,?_⟩
  have cd : ⁅d,s⁆ ∈ D := commutator_le_left D ⊤
    (commutator_mem_commutator hd (mem_top s))
  intro b hb
  obtain ⟨x,rfl⟩ := trans b
  obtain ⟨z,hz,p,hp,rfl⟩ := mem_sup_of_normal_left.mp (show x ∈ D ⊔ P by rw [dp]; trivial)
  rw [mul_smul, MulAction.mem_stabilizer_iff.mp hp] at hb
  have hp' : z⁻¹ * ⁅d,s⁆ * z ∈ P := by
    apply MulAction.mem_stabilizer_iff.mpr
    rw [mul_smul,mul_smul,hb,inv_smul_smul]
  have hm : ⁅z⁻¹,⁅d,s⁆⁆ ∈ T :=
    (show ⁅D,D⁆ ≤ T from le_sup_left) (commutator_mem_commutator (D.inv_mem hz) cd)
  apply he
  rw [commutatorElement_def z⁻¹,inv_inv] at hm
  exact T.inv_mem_iff.mp ((T.mul_mem_cancel_left (pt hp')).mp hm)
end
section
variable (A : Type*) [CommGroup A] [MulDistribMulAction G A]
-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
def fixed (T : Set G) : Subgroup A where
  carrier := {x | ∀ g ∈ T, g • x = x}
  one_mem' := fun g _ => smul_one g
  mul_mem' := fun {x y} hx hy g h => by rw [smul_mul', hx g h, hy g h]
  inv_mem' := fun {x} hx g h => by rw [smul_inv', hx g h]

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
def single (g : G) : Subgroup A := fixed A {g}

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma fixed_mem {T : Set G} {x : A} :
    x ∈ fixed A T ↔ ∀ g ∈ T, g • x = x := Iff.rfl

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma single_mem {g : G} {x : A} : x ∈ single A g ↔ g • x = x := by
  simp [single, fixed_mem]

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
def irreducible (G A : Type*) [Group G] [CommGroup A] [MulDistribMulAction G A] : Prop :=
  ∀ V : Subgroup A, (∀ g : G, ∀ x ∈ V, g • x ∈ V) → V ≠ ⊥ → V = ⊤
variable {A}
-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma fixed_mono {S : Subgroup G} {s : G} (hs : s ∈ S) :
    fixed A (S : Set G) ≤ single A s := by
  intro x hx
  exact (single_mem A).mpr ((fixed_mem A).mp hx s hs)

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma moved_twice [Finite A] (U : Subgroup A) (d : G) :
    (U ⊓ d • U : Subgroup A).index ≤ U.index ^ 2 := by
  have hi : (d • U : Subgroup A).index = U.index :=
    index_map_of_bijective (MulAction.bijective d) _
  have t := index_inf_le (H := U) (K := d • U)
  simpa only [hi,sq] using t

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma comm_bound (A : Type*) [CommGroup A] [Finite A] [MulDistribMulAction G A]
    (d s : G) : (single A ⁅d,s⁆).index ≤ (single A s).index ^ 2 := by
  apply le_trans _ (moved_twice (single A s) d)
  apply index_antitone
  intro x hx
  have h1 := (single_mem A).mp hx.1
  have h2 := (single_mem A).mp (mem_pointwise_smul_iff_inv_smul_mem.mp hx.2)
  apply (single_mem A).mpr
  have hi : s⁻¹ • x = x := (inv_smul_eq_iff.mpr h1.symm)
  rw [commutatorElement_def,mul_smul,hi,
    mul_smul,mul_smul,h2,smul_inv_smul]

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma central_trivial [FaithfulSMul G A] (irr : irreducible G A) {g : G}
    (hc : g ∈ center G) (hn : single A g ≠ ⊥) : g = 1 := by
  have hall : single A g = ⊤ := by
    refine irr _ ?_ hn
    intro h x hx
    apply (single_mem A).mpr
    rw [← mul_smul,← mem_center_iff.mp hc h,mul_smul,(single_mem A).mp hx]
  apply eq_of_smul_eq_smul (α := A)
  intro x
  rw [one_smul]
  apply (single_mem A).mp
  rw [hall]
  trivial

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma central_index [Finite A] [FaithfulSMul G A] (irr : irreducible G A)
    (g : G) (hc : g ∈ center G) (hi : (single A g).index < Nat.card A) : g = 1 := by
  apply central_trivial irr hc
  intro e
  rw [e,index_bot] at hi
  exact lt_irrefl _ hi

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma abelian_layer [Finite G] [Finite A] [FaithfulSMul G A]
    (irr : irreducible G A) (N S : Subgroup G) [N.Normal] [Group.IsSolvable N]
    (hg : normalClosure (S : Set G) = ⊤) (hn : ¬ N ≤ center G)
    (small : (fixed A (S : Set G)).index ^ 4 < Nat.card A) :
    ∃ B : Subgroup G, B.Normal ∧ (¬ B ≤ center G) ∧ B ≤ centralizer (B : Set G) := by
  let pool := {B : Subgroup G | B.Normal ∧ B ≤ N ∧ ¬ B ≤ center G}
  have start : N ∈ pool := ⟨inferInstance, le_rfl, hn⟩
  obtain ⟨B,⟨bn,sub,nc⟩,mini⟩ := (Set.toFinite pool).exists_minimal ⟨N,start⟩
  refine ⟨B,bn,nc,?_⟩
  by_contra na
  have cen (L : Subgroup G) [L.Normal] (lt : L < B) : L ≤ center G := by
    by_contra h
    exact lt.not_ge (mini ⟨inferInstance,lt.le.trans sub,h⟩ lt.le)
  have hb : B ≠ ⊥ := fun e => nc (e ▸ bot_le)
  have cc := cen _ (derived_smaller N B sub hb)
  have cB : B ⊓ centralizer (B : Set G) ≤ center G :=
    cen _ (lt_of_le_not_ge inf_le_left (fun h => na (h.trans inf_le_right)))
  apply nc
  apply central_from_supplement S B hg
  intro s hs
  apply mem_centralizer_iff.mpr
  intro b hb
  change b ∈ B at hb
  have cb : ⁅b,s⁆ ∈ B := commutator_le_left B ⊤ (commutator_mem_commutator hb (mem_top s))
  have bd := (comm_bound A b s).trans (Nat.pow_le_pow_left
    (index_antitone (fixed_mono (A := A) hs)) 2)
  have strong {x : G} (hx : x ∈ B) : ⁅x,⁅b,s⁆⁆ = 1 := by
    apply central_index irr _ (cc (commutator_mem_commutator hx cb))
    apply lt_of_le_of_lt (comm_bound A x ⁅b,s⁆)
    exact lt_of_le_of_lt (Nat.pow_le_pow_left bd 2) (by rw [← pow_mul]; exact small)
  have z : ⁅b,s⁆ ∈ center G :=
    cB ⟨cb,mem_centralizer_iff.mpr fun x hx => commutatorElement_eq_one_iff_mul_comm.mp (strong hx)⟩
  apply commutatorElement_eq_one_iff_mul_comm.mp
  apply central_index irr _ z
  exact lt_of_le_of_lt (bd.trans (Nat.pow_le_pow_right
    (Nat.pos_of_ne_zero index_ne_zero_of_finite) (by decide : 2 ≤ 4))) small
end
section
variable {A : Type*} [CommGroup A] [MulDistribMulAction G A]
-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
def region (B : Subgroup G) (U : Subgroup A) : Prop :=
  U ≠ ⊥ ∧ ∃ T : Set G, T ⊆ (B : Set G) ∧ U = fixed A T

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
def atom (B : Subgroup G) (U : Subgroup A) : Prop :=
  Minimal (region B) U

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma atom_exists [Finite A] [Nontrivial A] (B : Subgroup G) :
    ∃ U : Subgroup A, atom B U := by
  apply (Set.toFinite {U : Subgroup A | region B U}).exists_minimal
  refine ⟨⊤,top_ne_bot,∅,Set.empty_subset _,?_⟩
  ext x
  simp [fixed_mem]

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma region_move {B : Subgroup G} [bn : B.Normal] {U : Subgroup A}
    (hu : region B U) (g : G) : region B (g • U) := by
  obtain ⟨ne,T,sub,e⟩ := hu
  refine ⟨?_,(fun t => g*t*g⁻¹) '' T,?_,?_⟩
  · intro h
    apply ne
    apply eq_bot_iff.mpr
    intro x hx
    have h' : g • x ∈ g • U := smul_mem_pointwise_smul_iff.mpr hx
    rw [h,mem_bot] at h'
    exact mem_bot.mpr (MulAction.injective g (h'.trans (smul_one g).symm))
  · rintro _ ⟨t,ht,rfl⟩
    exact bn.conj_mem _ (sub ht) _
  ext x
  rw [e,mem_pointwise_smul_iff_inv_smul_mem,fixed_mem,fixed_mem]
  constructor
  · rintro h _ ⟨t,ht,rfl⟩
    rw [mul_smul,mul_smul,h t ht,smul_inv_smul]
  · intro h t ht
    have p := h _ (Set.mem_image_of_mem (fun a => g*a*g⁻¹) ht)
    rw [mul_smul,mul_smul] at p
    apply MulAction.injective g
    exact p.trans (smul_inv_smul g x).symm

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma atom_move {B : Subgroup G} [B.Normal] {U : Subgroup A}
    (hu : atom B U) (g : G) : atom B (g • U) := by
  refine ⟨region_move hu.1 g,?_⟩
  intro W hw h
  apply pointwise_smul_subset_iff.mpr
  exact hu.2 (region_move hw g⁻¹) (by
    rw [← pointwise_smul_le_pointwise_smul_iff (a := g),smul_inv_smul]
    exact h)

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma atom_test {B : Subgroup G} {U : Subgroup A} (hu : atom B U)
    {b : G} (hb : b ∈ B) {x : A} (hx : x ∈ U) (ne : x ≠ 1) (h : b • x = x) :
    U ≤ single A b := by
  have good : region B (U ⊓ single A b) := by
    obtain ⟨_,T,sub,e⟩ := hu.1
    refine ⟨?_,insert b T, Set.insert_subset hb sub,?_⟩
    · intro bad
      have hx' : x ∈ U ⊓ single A b := ⟨hx,(single_mem A).mpr h⟩
      exact ne (mem_bot.mp (bad ▸ hx'))
    ext a
    simp [e,single,fixed_mem,and_comm]
  exact (hu.2 good inf_le_left).trans inf_le_right

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma atom_separate {B : Subgroup G} {U W : Subgroup A} (hu : atom B U)
    (hw : atom B W) (ne : U ≠ W) :
    ∃ b ∈ B, W ≤ single A b ∧ ∀ x ∈ U, b • x = x → x = 1 := by
  obtain ⟨_,T,sub,e⟩ := hw.1
  have ex : ∃ b ∈ T, ¬ U ≤ single A b := by
    by_contra! h
    have uw : U ≤ W := by
      rw [e]
      intro x hx
      exact (fixed_mem A).mpr fun b hb => (single_mem A).mp (h b hb hx)
    exact ne (le_antisymm uw (hw.2 hu.1 uw))
  obtain ⟨b,hb,nb⟩ := ex
  refine ⟨b,sub hb,?_,?_⟩
  · rw [e]
    exact fun x hx => (single_mem A).mpr ((fixed_mem A).mp hx b hb)
  · intro x hx h
    by_contra n
    exact nb (atom_test hu (sub hb) hx n h)

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma atom_stable {B : Subgroup G} (ab : B ≤ centralizer (B : Set G))
    {U : Subgroup A} (hu : atom B U) {b : G} (hb : b ∈ B) {x : A} (hx : x ∈ U) :
    b • x ∈ U := by
  obtain ⟨_,T,sub,e⟩ := hu.1
  rw [e, fixed_mem] at hx ⊢
  intro t ht
  rw [← mul_smul,mem_centralizer_iff.mp (ab hb) _ (sub ht),mul_smul,hx t ht]

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma many_atoms [Finite A] [Nontrivial A] [FaithfulSMul G A]
    (irr : irreducible G A) (S B : Subgroup G) [B.Normal]
    (hg : normalClosure (S : Set G) = ⊤) (bn : ¬ B ≤ center G)
    (small : (fixed A (S : Set G)).index ^ 4 < Nat.card A) :
    ∃ W : Subgroup A, atom B W ∧ ∃ g : G, g • W ≠ W := by
  obtain ⟨W, hw⟩ := atom_exists (A := A) B
  refine ⟨W, hw, ?_⟩
  by_contra! stable
  have full : W = ⊤ := by
    refine irr W ?_ hw.1.1
    intro g x hx
    have mem : g • x ∈ g • W := smul_mem_pointwise_smul_iff.mpr hx
    rwa [stable] at mem
  apply bn
  apply central_from_supplement S B hg
  intro s hs
  apply mem_centralizer_iff.mpr
  intro b hb
  change b ∈ B at hb
  have cb : ⁅b,s⁆ ∈ B := commutator_le_left B ⊤ (commutator_mem_commutator hb (mem_top s))
  have bd := (comm_bound A b s).trans (Nat.pow_le_pow_left
    (index_antitone (fixed_mono (A := A) hs)) 2)
  have ne : single A ⁅b,s⁆ ≠ ⊥ := by
    intro e
    have le := bd.trans (Nat.pow_le_pow_right
      (Nat.pos_of_ne_zero index_ne_zero_of_finite) (by decide : 2 ≤ 4))
    rw [e,index_bot] at le
    exact small.not_ge le
  have ex : ∃ x ∈ single A ⁅b,s⁆, x ≠ 1 := by
    by_contra! h
    exact ne (eq_bot_iff.mpr fun x hx => mem_bot.mpr (h x hx))
  obtain ⟨x,hx,neq⟩ := ex
  have all := atom_test hw cb (show x ∈ W by rw [full]; trivial) neq ((single_mem A).mp hx)
  rw [full] at all
  apply commutatorElement_eq_one_iff_mul_comm.mp
  apply eq_of_smul_eq_smul (α := A)
  intro t
  rw [one_smul]
  exact (single_mem A).mp (all (mem_top t))
variable {Ω : Type*}
-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma atom_independence {B : Subgroup G} (ab : B ≤ centralizer (B : Set G))
    (V : Ω → Subgroup A) (hv : ∀ i, atom B (V i)) (inj : Injective V)
    (t : Finset Ω) (f : Ω → A) (hf : ∀ i, f i ∈ V i) (one : (∏ i ∈ t, f i) = 1) :
    ∀ i ∈ t, f i = 1 := by
  classical
  induction t using Finset.strongInductionOn generalizing f with
  | _ t ih =>
    intro i hi
    by_cases h : ∀ j ∈ t, i = j
    · have e : t = {i} := by
        ext j
        simp only [Finset.mem_singleton]
        exact ⟨fun hj => (h j hj).symm,fun e => e.symm ▸ hi⟩
      simpa [e] using one
    push Not at h
    obtain ⟨j,hj,ne⟩ := h
    obtain ⟨b,hb,bj,bi⟩ := atom_separate (hv i) (hv j) (inj.ne ne)
    let w (l : Ω) := (b • f l) * (f l)⁻¹
    have mem (l) : w l ∈ V l :=
      (V l).mul_mem (atom_stable ab (hv l) hb (hf l)) ((V l).inv_mem (hf l))
    have wj : w j = 1 := mul_inv_eq_one.mpr ((single_mem A).mp (bj (hf j)))
    have hw : (∏ l ∈ t, w l) = 1 := by
      unfold w
      rw [Finset.prod_mul_distrib, ← Finset.smul_prod', Finset.prod_inv_distrib,one]
      simp
    have rm : (∏ l ∈ t.erase j, w l) = 1 := by
      rw [← Finset.mul_prod_erase t w hj,wj,one_mul] at hw
      exact hw
    have wi := ih _ (Finset.erase_ssubset hj) w mem rm i (Finset.mem_erase.mpr ⟨ne,hi⟩)
    exact bi _ (hf i) (mul_inv_eq_one.mp wi)
variable [Fintype Ω]
-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
def assemble (V : Ω → Subgroup A) : (∀ i, V i) →* A where
  toFun f := ∏ i, (f i : A)
  map_one' := by simp
  map_mul' := by intro x y; simp [Finset.prod_mul_distrib]

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma assemble_inj {B : Subgroup G} (ab : B ≤ centralizer (B : Set G))
    (V : Ω → Subgroup A) (hv : ∀ i, atom B (V i)) (inj : Injective V) :
    Injective (assemble V) := by
  intro u v e
  have h : assemble V (u * v⁻¹) = 1 := by rw [map_mul,map_inv,e,mul_inv_cancel]
  have hh := atom_independence ab V hv inj Finset.univ (fun i => (↑((u*v⁻¹) i) : A))
    (fun i => ((u*v⁻¹) i).2) h
  funext i
  exact Subtype.ext (mul_inv_eq_one.mp (hh i (Finset.mem_univ i)))

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma assemble_mem (V : Ω → Subgroup A) (i : Ω) : V i ≤ (assemble V).range := by
  classical
  intro x hx
  let f (j : Ω) : V j := if h : j = i then ⟨x, h.symm ▸ hx⟩ else 1
  refine ⟨f,?_⟩
  change ∏ j, (f j : A) = x
  rw [Fintype.prod_eq_single i]
  · simp [f]
  · intro j hj
    simp [f,hj]

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma assemble_surj [MulAction G Ω] [Nonempty Ω] (irr : irreducible G A)
    (V : Ω → Subgroup A) (ev : ∀ g : G, ∀ i, V (g • i) = g • V i)
    (nz : ∀ i, V i ≠ ⊥) : Surjective (assemble V) := by
  apply MonoidHom.range_eq_top.mp
  apply irr
  · rintro g _ ⟨f,rfl⟩
    change g • (∏ i, (f i : A)) ∈ _
    rw [Finset.smul_prod']
    apply Subgroup.prod_mem
    intro i _
    apply assemble_mem V (g • i)
    rw [ev,smul_mem_pointwise_smul_iff]
    exact (f i).2
  · intro e
    obtain ⟨i⟩ := ‹Nonempty Ω›
    exact nz i (eq_bot_iff.mpr ((assemble_mem V i).trans e.le))
end
section
variable {Ω : Type*} [MulAction G Ω]
-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma orbit_count [Finite Ω] (T : Subgroup G) (moves : ∀ i : Ω, ∃ g ∈ T, g • i ≠ i) :
    Nat.card (MulAction.orbitRel.Quotient T Ω) * 2 ≤ Nat.card Ω := by
  classical
  let Q := MulAction.orbitRel.Quotient T Ω
  let q : Ω → Q := Quotient.mk _
  have step (c : Q) : ∃ b : Ω, q b = c ∧ b ≠ c.out := by
    obtain ⟨g,hg,h⟩ := moves c.out
    refine ⟨g • c.out,?_,h⟩
    have eq : q (g • c.out) = q c.out := Quotient.eq.mpr ⟨⟨g,hg⟩,rfl⟩
    exact eq.trans (Quotient.out_eq c)
  choose b hb hn using step
  let f : Q × Bool → Ω := fun p => if p.2 then b p.1 else p.1.out
  have rep (p : Q × Bool) : q (f p) = p.1 := by
    rcases p with ⟨c,_|_⟩
    · exact Quotient.out_eq c
    · exact hb c
  have inj : Injective f := by
    intro x y e
    have eq := (rep x).symm.trans ((congrArg q e).trans (rep y))
    rcases x with ⟨c,x⟩
    rcases y with ⟨d,y⟩
    change c = d at eq
    subst d
    cases x <;> cases y
    · rfl
    · exact (hn c e.symm).elim
    · exact (hn c e).elim
    · rfl
  have card : Nat.card Bool = 2 := by rw [Nat.card_eq_fintype_card]; rfl
  simpa only [Nat.card_prod,card] using Nat.card_le_card_of_injective f inj
variable {A : Type*} [CommGroup A] [MulDistribMulAction G A] [Fintype Ω]
-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma piece_move (V : Ω → Subgroup A)
    (ev : ∀ g : G, ∀ i, V (g • i) = g • V i) (inj : Injective (assemble V))
    (f : ∀ i, V i) (g : G) (fix : g • assemble V f = assemble V f) (i : Ω) :
    (f (g • i) : A) = g • (f i : A) := by
  let w (j : Ω) : V j := ⟨g • (f (g⁻¹ • j) : A), by
    have h : g • (f (g⁻¹ • j) : A) ∈ g • V (g⁻¹ • j) :=
      smul_mem_pointwise_smul_iff.mpr (f _).2
    rwa [← ev, smul_inv_smul] at h⟩
  have moved (j : Ω) : (w (g • j) : A) = g • (f j : A) := by
    exact congrArg (fun a : Ω => g • (f a : A)) (inv_smul_smul g j)
  have h : assemble V w = g • assemble V f := by
    change (∏ j, (w j : A)) = g • ∏ j, (f j : A)
    rw [Finset.smul_prod']
    exact (Fintype.prod_equiv (MulAction.toPerm g) _ _ fun j => (moved j).symm).symm
  have e := inj (h.trans fix)
  exact (congrArg (fun k : (∀ j, V j) => (k (g • i) : A)) e.symm).trans (moved i)

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma blocks_bound [Finite A] (V : Ω → Subgroup A)
    (ev : ∀ g : G, ∀ i, V (g • i) = g • V i)
    (bij : Bijective (assemble V)) (M : ℕ) (mpos : 0 < M)
    (sizes : ∀ i, Nat.card (V i) = M)
    (T : Subgroup G) (moves : ∀ i : Ω, ∃ g ∈ T, g • i ≠ i) :
    Nat.card A ≤ (fixed A (T : Set G)).index ^ 2 := by
  classical
  let Q := MulAction.orbitRel.Quotient T Ω
  let : Fintype Q := Fintype.ofFinite _
  let F := fixed A (T : Set G)
  let e := Equiv.ofBijective (assemble V) bij
  let spec (x : F) (c : Q) : V c.out := e.symm x c.out
  have coord (x : F) (t : T) (i : Ω) :
      (e.symm x (t • i) : A) = (t : G) • (e.symm x i : A) := by
    apply piece_move V ev bij.1 (e.symm x) (t : G) _ i
    change (t : G) • e (e.symm x) = e (e.symm x)
    rw [Equiv.apply_symm_apply]
    exact (fixed_mem A).mp x.2 t t.2
  have inj : Injective spec := by
    intro x y hxy
    apply Subtype.ext
    apply e.symm.injective
    funext i
    let c : Q := Quotient.mk _ i
    have hi : (MulAction.orbitRel T Ω) i c.out := Quotient.eq.mp c.out_eq.symm
    obtain ⟨t,ht⟩ := (MulAction.mem_orbit_iff).mp hi
    rw [← ht]
    apply Subtype.ext
    rw [coord,coord]
    exact congrArg (fun v : V c.out => (t : G) • (v : A)) (congrFun hxy c)
  have cF : Nat.card F ≤ M ^ Nat.card Q := by
    have h := Nat.card_le_card_of_injective spec inj
    simpa [Nat.card_pi,sizes,Nat.card_eq_fintype_card (α := Q)] using h
  have ca : Nat.card A = M ^ Nat.card Ω := by
    rw [← Nat.card_congr e, Nat.card_pi]
    simp [sizes]
  have sqf : Nat.card F ^ 2 ≤ Nat.card A := by
    rw [ca]
    apply (Nat.pow_le_pow_left cF 2).trans
    rw [← pow_mul]
    exact Nat.pow_le_pow_right mpos (orbit_count T moves)
  have h := Nat.mul_le_mul_left (F.index ^ 2) sqf
  rw [← mul_pow, F.index_mul_card,sq (Nat.card A)] at h
  exact Nat.le_of_mul_le_mul_right h Nat.card_pos
end
section
variable {A : Type*} [CommGroup A] [MulDistribMulAction G A]
-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma not_central_part [Finite A] (irr : irreducible G A)
    (nt : ∃ g : G, ∃ x : A, g • x ≠ x) (N S : Subgroup G)
    (hg : normalClosure (S : Set G) = ⊤) (hs : N ⊔ S = ⊤)
    (small : (fixed A (S : Set G)).index ^ 4 < Nat.card A) : ¬ N ≤ center G := by
  intro z
  have sn : S.Normal := by
    apply normalizer_eq_top_iff.mp
    apply top_unique
    rw [← hs]
    refine sup_le ?_ S.le_normalizer
    refine le_trans ?_ (centralizer_le_normalizer (S : Set G))
    exact fun n hn => mem_centralizer_iff.mpr fun s _ => mem_center_iff.mp (z hn) s
  have full : S = ⊤ :=
    top_unique (hg ▸ normalClosure_le_normal (show (S : Set G) ⊆ S from Set.Subset.rfl))
  have f (x : A) (h : x ∈ fixed A (S : Set G)) (g : G) : g • x = x :=
    (fixed_mem A).mp h _ (by rw [full]; trivial)
  have nz : fixed A (S : Set G) ≠ ⊥ := by
    intro h
    rw [h,index_bot] at small
    apply small.not_ge
    simpa using Nat.pow_le_pow_right (show 0 < Nat.card A from Nat.card_pos) (by decide : 1 ≤ 4)
  have top := irr _ (fun g x hx => by rw [f x hx g]; exact hx) nz
  obtain ⟨g,x,h⟩ := nt
  exact h (f x (by rw [top]; trivial) g)

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma fixed_cyclic (A : Type*) [CommGroup A] [MulDistribMulAction G A] (g : G) :
    fixed A (zpowers g : Set G) = single A g := by
  apply le_antisymm (fixed_mono (mem_zpowers g))
  intro x hx
  have k : zpowers g ≤ MulAction.stabilizer G x :=
    zpowers_le.mpr (MulAction.mem_stabilizer_iff.mpr ((single_mem A).mp hx))
  exact (fixed_mem A).mpr fun _ hy => MulAction.mem_stabilizer_iff.mp (k hy)

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
theorem faithful_bound [Finite G] [Finite A] [Nontrivial A] [FaithfulSMul G A]
    (irr : irreducible G A) (nt : ∃ g : G, ∃ x : A, g • x ≠ x)
    (N S : Subgroup G) [N.Normal] [Group.IsSolvable N]
    (hp : commutator G = ⊤) (hs : N ⊔ S = ⊤) :
    Nat.card A ≤ (fixed A (S : Set G)).index ^ 4 := by
  classical
  by_contra! small
  have hg := normal_generation hp N S hs
  have nc := not_central_part irr nt N S hg hs small
  obtain ⟨B,bn,hb,ab⟩ := abelian_layer irr N S hg nc small
  obtain ⟨W,hw,g,ng⟩ := many_atoms irr S B hg hb small
  let Ω := ↥(MulAction.orbit G W)
  let a : Ω := ⟨W,MulAction.mem_orbit_self W⟩
  let b : Ω := ⟨g • W,MulAction.mem_orbit W g⟩
  have : Nontrivial Ω := ⟨b,a,fun e => ng (congrArg Subtype.val e)⟩
  let : Fintype Ω := Fintype.ofFinite _
  let V : Ω → Subgroup A := Subtype.val
  have ev (u : G) (i : Ω) : V (u • i) = u • V i := rfl
  have av (i : Ω) : atom B (V i) := by
    obtain ⟨t,ht⟩ := MulAction.mem_orbit_iff.mp i.2
    change atom B i.val
    rw [← ht]
    exact atom_move hw t
  have sizes (i : Ω) : Nat.card (V i) = Nat.card W := by
    obtain ⟨t,ht⟩ := MulAction.mem_orbit_iff.mp i.2
    change Nat.card i.val = _
    rw [← ht]
    exact (Nat.card_congr (Subgroup.equivSMul t W).toEquiv).symm
  have bij : Bijective (assemble V) :=
    ⟨assemble_inj ab V av Subtype.val_injective, assemble_surj irr V ev fun i => (av i).1.1⟩
  have bound := blocks_bound V ev bij (Nat.card W) Nat.card_pos sizes
  by_cases fix : ∃ i : Ω, ∀ s ∈ S, s • i = i
  · obtain ⟨i,hi⟩ := fix
    obtain ⟨d,s,hs',move⟩ := fixed_free_commutator N S hg hs i
      (MulAction.exists_smul_eq G i) hi
    have hit := bound (zpowers ⁅d,s⁆) (fun j => ⟨_,mem_zpowers _,move j⟩)
    rw [fixed_cyclic] at hit
    have bd := (comm_bound A d s).trans (Nat.pow_le_pow_left
      (index_antitone (fixed_mono (A := A) hs')) 2)
    apply small.not_ge
    exact hit.trans (Nat.pow_le_pow_left bd 2 |>.trans (by rw [← pow_mul]))
  · push Not at fix
    apply small.not_ge
    exact (bound S fix).trans (Nat.pow_le_pow_right
      (Nat.pos_of_ne_zero index_ne_zero_of_finite) (by decide : 2 ≤ 4))
end
section
-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma soluble_map {L : Type*} [Group L] (N : Subgroup G)
    [Group.IsSolvable N] (f : G →* L) : Group.IsSolvable (N.map f) := by
  let t := f.comp N.subtype
  have h : Group.IsSolvable t.range := Group.isSolvable_of_surjective t.rangeRestrict_surjective
  have e : t.range = N.map f := by
    unfold t
    rw [MonoidHom.range_comp,range_subtype]
  rwa [e] at h

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma perfect_map {L : Type*} [Group L]
    (hp : commutator G = ⊤) (f : G →* L) (hf : Surjective f) :
    commutator L = ⊤ := by
  have eq := map_commutator_eq G f
  rw [hp,map_top_of_surjective _ hf,f.range_eq_top_of_surjective hf] at eq
  exact eq.symm

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
def fixedWithin (A S : Subgroup G) : Subgroup A :=
  (centralizer (S : Set G)).subgroupOf A

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
lemma fixedWithin_mem {A S : Subgroup G} {x : A} :
    x ∈ fixedWithin A S ↔ ∀ s ∈ S, s * x = x * s :=
  mem_centralizer_iff

-- Source: submitted/d5b474a124d2fc48d7fe.lean (via LTS Wiki)
theorem chief_bound [Finite G] (hp : commutator G = ⊤)
    (N S A : Subgroup G) [N.Normal] [Group.IsSolvable N] [A.Normal] (hs : N ⊔ S = ⊤)
    (minimal : ∀ K : Subgroup G, K.Normal → K ≤ A → K ≠ ⊥ → K = A)
    (ab : A ≤ centralizer (A : Set G)) (nc : ¬ A ≤ center G) :
    Nat.card A ≤ (fixedWithin A S).index ^ 4 := by
  let : CommGroup A := { (inferInstance : Group A) with
    mul_comm := fun a b => Subtype.ext (mem_centralizer_iff.mp (ab b.2) a a.2) }
  have : Nontrivial A := A.nontrivial_iff_ne_bot.mpr (fun e => nc (e ▸ bot_le))
  let ρ : G →* MulAut A := MulAut.conjNormal
  let p := ρ.rangeRestrict
  have sur : Surjective p := ρ.rangeRestrict_surjective
  have : Finite ρ.range := Finite.of_surjective p sur
  have eq (g : G) (a : A) : ((p g • a : A) : G) = g * a * g⁻¹ := rfl
  have irr : irreducible ρ.range A := by
    intro U stable nz
    have norm : (U.map A.subtype).Normal := by
      constructor
      rintro _ ⟨x,hx,rfl⟩ g
      exact ⟨p g • x,stable (p g) x hx,eq g x⟩
    have mu : U.map A.subtype ≠ ⊥ := by
      intro e
      exact nz (map_injective A.subtype_injective (e.trans (Subgroup.map_bot _).symm))
    apply map_injective A.subtype_injective
    rw [minimal _ norm (Subgroup.map_subtype_le U) mu, ← MonoidHom.range_eq_map,range_subtype]
  have nontriv : ∃ g : ρ.range, ∃ x : A, g • x ≠ x := by
    by_contra! h
    apply nc
    intro a ha
    apply mem_center_iff.mpr
    intro g
    exact mul_inv_eq_iff_eq_mul.mp ((eq g ⟨a,ha⟩).symm.trans (congrArg Subtype.val (h (p g) ⟨a,ha⟩)))
  have hs' : N.map p ⊔ S.map p = ⊤ := by
    rw [← Subgroup.map_sup,hs,map_top_of_surjective p sur]
  have : (N.map p).Normal := Subgroup.Normal.map inferInstance p sur
  have : Group.IsSolvable (N.map p) := soluble_map N p
  have h := faithful_bound irr nontriv _ _ (perfect_map hp p sur) hs'
  have same : fixed A (S.map p : Set ρ.range) = fixedWithin A S := by
    ext x
    rw [fixed_mem,fixedWithin_mem]
    constructor
    · intro hx s hs
      exact mul_inv_eq_iff_eq_mul.mp ((eq s x).symm.trans
        (congrArg Subtype.val (hx (p s) ⟨s,hs,rfl⟩)))
    · rintro hx _ ⟨s,hs,rfl⟩
      exact Subtype.ext ((eq s x).trans (mul_inv_eq_iff_eq_mul.mpr (hx s hs)))
  rwa [same] at h

-- Source: submitted/251ea71c0fa42b7da7eb.lean (via LTS Wiki)
structure Chief (A : Subgroup G) : Prop where
  nz : A ≠ ⊥
  ab : A ≤ centralizer (A : Set G)
  minimal : ∀ K : Subgroup G, K.Normal → K ≤ A → K ≠ ⊥ → K = A

-- Source: submitted/251ea71c0fa42b7da7eb.lean (via LTS Wiki)
lemma choose_chief [Finite G] (N : Subgroup G) [N.Normal] [Group.IsSolvable N]
    (ne : N ≠ ⊥) : ∃ A : Subgroup G, A.Normal ∧ A ≤ N ∧ Chief A := by
  let pool := {B : Subgroup G | B.Normal ∧ B ≤ N ∧ B ≠ ⊥}
  have start : N ∈ pool := ⟨inferInstance,le_rfl,ne⟩
  obtain ⟨A,⟨an,inc,na⟩,mn⟩ := (Set.toFinite pool).exists_minimal ⟨N,start⟩
  have dec := derived_smaller N A inc na
  have hz : ⁅A,A⁆ = ⊥ := by
    by_contra h
    exact dec.not_ge (mn ⟨inferInstance,dec.le.trans inc,h⟩ dec.le)
  refine ⟨A,an,inc,na,commutator_eq_bot_iff_le_centralizer.mp hz,?_⟩
  exact fun K kn sub nz => le_antisymm sub (mn ⟨kn,sub.trans inc,nz⟩ sub)

-- Source: submitted/251ea71c0fa42b7da7eb.lean (via LTS Wiki)
lemma disjoint_layer {A K : Subgroup G} [A.Normal] (l : Chief A)
    (cover : A ⊔ K = ⊤) (bad : K ≠ ⊤) :
    A ⊓ K = ⊥ := by
  have : (A ⊓ K).Normal := by
    apply normalizer_eq_top_iff.mp
    apply eq_top_iff.mpr
    rw [← cover]
    apply sup_le
    · exact le_trans (show A ≤ centralizer (↑(A ⊓ K : Subgroup G) : Set G) from
        fun a ha => mem_centralizer_iff.mpr fun h hh =>
          mem_centralizer_iff.mp (l.ab ha) h hh.1) (centralizer_le_normalizer _)
    · intro k hk
      apply mem_normalizer_iff.mpr
      intro x
      change x ∈ A ∧ x ∈ K ↔ k * x * k⁻¹ ∈ A ∧ k * x * k⁻¹ ∈ K
      exact and_congr (mem_normalizer_iff.mp (le_normalizer_of_normal (H := A) hk) x)
        (mem_normalizer_iff.mp (K.le_normalizer hk) x)
  by_contra hb
  have ak : A ≤ K := (l.minimal _ inferInstance inf_le_left hb).ge.trans inf_le_right
  exact bad ((sup_eq_right.mpr ak).symm.trans cover)

-- Source: submitted/251ea71c0fa42b7da7eb.lean (via LTS Wiki)
lemma proper_layer_not_central [Finite G] (hp : commutator G = ⊤)
    {A K : Subgroup G} (cover : A ⊔ K = ⊤) (bad : K ≠ ⊤) : ¬ A ≤ center G := by
  intro z
  have : K.Normal := by
    apply normalizer_eq_top_iff.mp
    apply top_unique
    rw [← cover]
    refine sup_le ?_ K.le_normalizer
    refine le_trans ?_ (centralizer_le_normalizer (K : Set G))
    exact fun n hn => mem_centralizer_iff.mpr fun s _ => mem_center_iff.mp (z hn) s
  have : Group.IsSolvable A := Group.isSolvable_of_comm fun x y =>
    Subtype.ext (mem_center_iff.mp (z y.2) x)
  exact bad (force_top hp A K cover)
variable {I J : Type*}
-- Source: submitted/251ea71c0fa42b7da7eb.lean (via LTS Wiki)
def shift (S : Subgroup G) (g : G) : Subgroup G := S.map (MulAut.conj g).toMonoidHom

-- Source: submitted/251ea71c0fa42b7da7eb.lean (via LTS Wiki)
def spread (T : J → Subgroup G) (u : J → G) : Subgroup G := ⨆ i, shift (T i) (u i)

-- Source: submitted/251ea71c0fa42b7da7eb.lean (via LTS Wiki)
lemma shift_member {S : Subgroup G} {s : G} (h : s ∈ S) (g : G) :
    g * s * g⁻¹ ∈ shift S g := ⟨s,h,rfl⟩

-- Source: submitted/251ea71c0fa42b7da7eb.lean (via LTS Wiki)
lemma spread_member (T : J → Subgroup G) (u : J → G) (i : J) {s : G} (h : s ∈ T i) :
    u i * s * (u i)⁻¹ ∈ spread T u :=
  (le_iSup (fun j => shift (T j) (u j)) i) (shift_member h (u i))

-- Source: submitted/251ea71c0fa42b7da7eb.lean (via LTS Wiki)
lemma lift_cover (A : Subgroup G) (T : J → Subgroup G)
    (cov : A ⊔ (⨆ i, T i) = ⊤) (u : J → A) :
    A ⊔ spread T (fun j => u j) = ⊤ := by
  let L := A ⊔ spread T (fun j => u j)
  have a : A ≤ L := le_sup_left
  have b : spread T (fun j => u j) ≤ L := le_sup_right
  apply top_unique
  rw [← cov]
  refine sup_le a (iSup_le fun j x hx => ?_)
  have m : (u j : G) ∈ L := a (u j).2
  have g := b (spread_member T (fun j => u j) j hx)
  simpa using L.mul_mem (L.inv_mem m) (L.mul_mem g m)

-- Source: submitted/251ea71c0fa42b7da7eb.lean (via LTS Wiki)
lemma pick_lift {A K : Subgroup G} [A.Normal] (cov : A ⊔ K = ⊤)
    (x : G) : ∃ a : A, (a : G) * x ∈ K := by
  obtain ⟨a,ha,k,hk,rfl⟩ := mem_sup_of_normal_left.mp (show x ∈ A ⊔ K by rw [cov]; trivial)
  exact ⟨⟨a⁻¹,A.inv_mem ha⟩,by simpa using hk⟩

-- Source: submitted/251ea71c0fa42b7da7eb.lean (via LTS Wiki)
lemma common_lifts {A K L : Subgroup G} [A.Normal] (x : I → G)
    (gen : closure (Set.range x) = ⊤) (hk : A ⊓ K = ⊥)
    (t : I → A) (ht : ∀ i, (t i : G) * x i ∈ K ⊓ L) : K ≤ L := by
  have cov : A ⊔ (K ⊓ L) = ⊤ := by
    let Y := A ⊔ (K ⊓ L)
    have a : A ≤ Y := le_sup_left
    have b : K ⊓ L ≤ Y := le_sup_right
    apply top_unique
    rw [← gen]
    apply (Subgroup.closure_le Y).mpr
    rintro _ ⟨i,rfl⟩
    simpa using Y.mul_mem (Y.inv_mem (a (t i).2)) (b (ht i))
  intro g h
  obtain ⟨a,ha,w,hw,rfl⟩ := mem_sup_of_normal_left.mp
    (show g ∈ A ⊔ (K ⊓ L) by rw [cov]; trivial)
  have am : a ∈ A ⊓ K := ⟨ha,(K.mul_mem_cancel_right hw.1).mp h⟩
  rw [hk, mem_bot] at am
  simpa [am] using hw.2

-- Source: submitted/251ea71c0fa42b7da7eb.lean (via LTS Wiki)
lemma same_shift {A K L : Subgroup G} [an : A.Normal] (hk : A ⊓ K = ⊥)
    (a b : A) (ha : shift L (a : G) ≤ K) (hb : shift L (b : G) ≤ K) :
    (a : A ⧸ fixedWithin A L) = b := by
  apply QuotientGroup.eq.mpr
  apply fixedWithin_mem.mpr
  intro s hs
  let u := (a : G) * s * (a : G)⁻¹
  let v := (b : G) * s * (b : G)⁻¹
  have h1 : u * v⁻¹ ∈ K :=
    K.mul_mem (ha (shift_member hs _)) (K.inv_mem (hb (shift_member hs _)))
  have h2 : u * v⁻¹ ∈ A := by
    have t := an.conj_mem _ (A.mul_mem (A.inv_mem a.2) b.2) s
    have m := A.mul_mem (A.mul_mem a.2 t) (A.inv_mem b.2)
    convert m using 1
    dsimp [u,v]
    group
  have eq : u = v := mul_inv_eq_one.mp (mem_bot.mp
    (show u * v⁻¹ ∈ (⊥ : Subgroup G) from hk ▸ (show u * v⁻¹ ∈ A ⊓ K from ⟨h2,h1⟩)))
  change s * ((a : G)⁻¹ * b) = (a : G)⁻¹ * b * s
  calc
    _ = (a : G)⁻¹ * u * b := by dsimp [u]; group
    _ = (a : G)⁻¹ * v * b := by rw [eq]
    _ = _ := by dsimp [v]; group

-- Source: submitted/251ea71c0fa42b7da7eb.lean (via LTS Wiki)
lemma enough_choices [Finite G] [Finite I] [Finite J]
    (A : Subgroup G) [A.Normal] (l : Chief A)
    (x : I → G) (gen : closure (Set.range x) = ⊤)
    (T : J → Subgroup G) (cov : A ⊔ (⨆ i, T i) = ⊤)
    (many : Nat.card (I → A) ≤ Nat.card (∀ j, A ⧸ fixedWithin A (T j))) :
    ∃ a : J → A, spread T (fun j => a j) = ⊤ := by
  classical
  by_contra! bad
  let X := (∀ j, A ⧸ fixedWithin A (T j))
  let u (z : X) (j : J) : A := (z j).out
  let K (z : X) := spread T (fun j => u z j)
  have covers (z : X) : A ⊔ K z = ⊤ := lift_cover A T cov (u z)
  have dis (z : X) : A ⊓ K z = ⊥ := disjoint_layer l (covers z) (bad _)
  have incl (z : X) (j : J) : shift (T j) (u z j : G) ≤ K z :=
    le_iSup (fun i => shift (T i) (u z i)) j
  choose t ht using fun (z : X) (i : I) => pick_lift (covers z) (x i)
  have inj : Injective t := by
    intro w z e
    have inc : K w ≤ K z := by
      apply common_lifts x gen (dis w) (t w)
      intro i
      exact ⟨ht w i,by rw [e]; exact ht z i⟩
    funext j
    have eq := same_shift (dis z) (u w j) (u z j) ((incl w j).trans inc) (incl z j)
    exact (Quotient.out_eq (w j)).symm.trans (eq.trans (Quotient.out_eq (z j)))
  obtain ⟨z,hz⟩ := (inj.bijective_of_nat_card_le many).2 1
  apply bad (u z)
  apply top_unique
  rw [← gen]
  apply (Subgroup.closure_le (K z)).mpr
  rintro _ ⟨i,rfl⟩
  simpa [hz] using ht z i

-- Source: submitted/251ea71c0fa42b7da7eb.lean (via LTS Wiki)
lemma enough_cosets [Finite G] [Finite I] [Finite J] (hp : commutator G = ⊤)
    (N A : Subgroup G) [N.Normal] [A.Normal] [Group.IsSolvable N] (l : Chief A)
    (nc : ¬ A ≤ center G) (T : J → Subgroup G) (hs : ∀ j, N ⊔ T j = ⊤)
    (h : Nat.card I * 4 ≤ Nat.card J) :
    Nat.card (I → A) ≤ Nat.card (∀ j, A ⧸ fixedWithin A (T j)) := by
  classical
  let : Fintype J := Fintype.ofFinite _
  apply (Nat.pow_le_pow_iff_left (by decide : 4 ≠ 0)).mp
  rw [Nat.card_fun,← pow_mul,Nat.card_pi,← Finset.prod_pow]
  refine (Nat.pow_le_pow_right Nat.card_pos h).trans ?_
  rw [Nat.card_eq_fintype_card (α := J), ← Finset.card_univ, ← Finset.prod_const]
  apply Finset.prod_le_prod'
  intro j _
  exact chief_bound hp N (T j) A (hs j) l.minimal l.ab nc

-- Source: submitted/251ea71c0fa42b7da7eb.lean (via LTS Wiki)
lemma lift_all [Finite G] [Finite I] [Finite J] (hp : commutator G = ⊤)
    (N A : Subgroup G) [N.Normal] [A.Normal] [Group.IsSolvable N] (l : Chief A)
    (x : I → G) (gen : closure (Set.range x) = ⊤)
    (T : J → Subgroup G) (hs : ∀ j, N ⊔ T j = ⊤)
    (cov : A ⊔ (⨆ i, T i) = ⊤) (h : Nat.card I * 4 ≤ Nat.card J) :
    ∃ a : J → A, spread T (fun j => a j) = ⊤ := by
  by_cases all : spread T (fun j => ((1 : J → A) j : G)) = ⊤
  · exact ⟨1,all⟩
  have nc := proper_layer_not_central hp (lift_cover A T cov 1) all
  exact enough_choices A l x gen T cov (enough_cosets hp N A l nc T hs h)

-- Source: submitted/251ea71c0fa42b7da7eb.lean (via LTS Wiki)
lemma shift_naturality {H : Type*} [Group H] (p : G →* H) (L : Subgroup G) (g : G) :
    (shift L g).map p = shift (L.map p) (p g) := by
  unfold shift
  rw [map_map,map_map]
  congr 1
  ext x
  change p (g*x*g⁻¹) = p g * p x * (p g)⁻¹
  rw [map_mul,map_mul,map_inv]

-- Source: submitted/251ea71c0fa42b7da7eb.lean (via LTS Wiki)
lemma shift_comp (L : Subgroup G) (g h : G) :
    shift (shift L h) g = shift L (g*h) := by
  unfold shift
  rw [map_map]
  congr 1
  ext x
  change g * (h*x*h⁻¹) * g⁻¹ = g*h*x*(g*h)⁻¹
  group

-- Source: submitted/251ea71c0fa42b7da7eb.lean (via LTS Wiki)
lemma shift_cover (N T : Subgroup G) (cov : N ⊔ T = ⊤) (g : N) :
    N ⊔ shift T (g : G) = ⊤ := by
  let K := N ⊔ shift T (g : G)
  have a : N ≤ K := le_sup_left
  have m : (g : G) ∈ K := a g.2
  have b : shift T (g : G) ≤ K := le_sup_right
  apply top_unique
  rw [← cov]
  refine sup_le a (fun t ht => ?_)
  simpa using K.mul_mem (K.inv_mem m) (K.mul_mem (b (shift_member ht _)) m)

-- Source: submitted/251ea71c0fa42b7da7eb.lean (via LTS Wiki)
lemma spread_below {A : Subgroup G} [A.Normal] (T : J → Subgroup G) (u : J → G)
    (h : spread (fun i => (T i).map (QuotientGroup.mk' A)) (QuotientGroup.mk' A ∘ u) = ⊤) :
    A ⊔ (⨆ i, shift (T i) (u i)) = ⊤ := by
  let π := QuotientGroup.mk' A
  let L := ⨆ i, shift (T i) (u i)
  have hl : L.map π = ⊤ := by
    unfold L
    rw [Subgroup.map_iSup]
    simp only [shift_naturality]
    exact h
  have c := congrArg (Subgroup.comap π) hl
  rw [comap_map_eq,comap_top,show π.ker = A from QuotientGroup.ker_mk' A] at c
  rw [sup_comm]
  exact c

-- Source: submitted/251ea71c0fa42b7da7eb.lean (via LTS Wiki)
theorem generate [Finite I] [Finite J] [Nonempty J]
    {G : Type} [Group G] [Finite G] (hp : commutator G = ⊤)
    (N : Subgroup G) [N.Normal] [Group.IsSolvable N]
    (x : I → G) (gen : closure (Set.range x) = ⊤)
    (S : J → Subgroup G) (hs : ∀ j, N ⊔ S j = ⊤)
    (big : Nat.card I * 4 ≤ Nat.card J) :
    ∃ u : J → N, (⨆ i, (S i).map (MulAut.conj (u i : G)).toMonoidHom) = ⊤ := by
  classical
  by_cases ne : N = ⊥
  · refine ⟨1,top_unique ?_⟩
    obtain ⟨j⟩ := ‹Nonempty J›
    apply le_iSup_of_le j
    have e : S j = ⊤ := by simpa [ne] using hs j
    change ⊤ ≤ shift (S j) 1
    intro y _
    exact ⟨y,by rw [e]; trivial,show (1 : G) * y * 1⁻¹ = y by simp⟩
  obtain ⟨A,an,inc,l⟩ := choose_chief N ne
  let π := QuotientGroup.mk' A
  have sur : Surjective π := QuotientGroup.mk'_surjective A
  have norm : (N.map π).Normal := Subgroup.Normal.map inferInstance π sur
  have solv : Group.IsSolvable (N.map π) := soluble_map N π
  have gen' : closure (Set.range (π ∘ x)) = ⊤ := by
    rw [Set.range_comp, ← MonoidHom.map_closure,gen,map_top_of_surjective π sur]
  have hs' (j : J) : N.map π ⊔ (S j).map π = ⊤ := by
    rw [← Subgroup.map_sup,hs,map_top_of_surjective π sur]
  obtain ⟨u,hu⟩ := generate (perfect_map hp π sur) (N.map π) (π ∘ x) gen'
    (fun i => (S i).map π) hs' big
  have ex (j : J) : ∃ v : N, π v = (u j : G ⧸ A) := by
    obtain ⟨g,hg,e⟩ := (u j).2
    exact ⟨⟨g,hg⟩,e⟩
  choose v hv using ex
  let T (j : J) := shift (S j) (v j)
  have cover : A ⊔ (⨆ j, T j) = ⊤ := by
    apply spread_below (A := A) S (fun j => v j)
    have eq : (π ∘ (fun j => (v j : G))) = fun j => (u j : G ⧸ A) := funext hv
    change spread (fun i => (S i).map π) (π ∘ (fun j => (v j : G))) = ⊤
    rw [eq]
    exact hu
  obtain ⟨a,ha⟩ := lift_all hp N A l x gen T
    (fun j => shift_cover N (S j) (hs j) (v j)) cover big
  refine ⟨fun j => ⟨(a j : G) * v j, N.mul_mem (inc (a j).2) (v j).2⟩,?_⟩
  unfold spread T at ha
  simp only [shift_comp] at ha
  exact ha
termination_by Nat.card G
decreasing_by
  rw [card_eq_card_quotient_mul_card_subgroup A]
  exact lt_mul_of_one_lt_right Nat.card_pos ((one_lt_card_iff_ne_bot _).mpr l.nz)
end
end SolubleSupplements
theorem OMA.solution : OMA.R_arxiv_2309_16252_R2_H1_R3_H1_R1.H1 := by
  intro d hd G _ _ hp hgen N _ _ U hU
  obtain ⟨t,ht,htop⟩ := hgen
  have : NeZero (d*4) := ⟨by omega⟩
  refine SolubleSupplements.generate hp N (fun i : t => (i : G)) ?_ (fun _ : Fin (d*4) => U) (fun _ => hU) ?_
  · have h : Set.range (fun i : t => (i : G)) = (t : Set G) := by
      ext g
      exact ⟨by rintro ⟨i,rfl⟩; exact i.property, fun hg => ⟨⟨g,hg⟩,rfl⟩⟩
    rwa [h]
  · simpa using Nat.mul_le_mul_right 4 ht
