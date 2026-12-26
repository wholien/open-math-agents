import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1

-- Credit: @leonardofz, @wholien
-- Adapted from #372450. The leading ternary digit and two trailing
-- digits are fixed, leaving 18 binary choices per residue modulo 9.
namespace OMA.P_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2

open OMA.S_mo_491563

/-! ### 1. Fast modular factorial, inverse, and trinomial table verification -/

def factMod (p : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | m + 1 => ((m + 1) * factMod p m) % p

private lemma factMod_cast (p m : ℕ) : (factMod p m : ZMod p) = (m.factorial : ZMod p) := by
  induction m with
  | zero =>
    simp [factMod, ZMod.natCast_mod]
  | succ m ih =>
    simp only [factMod, ZMod.natCast_mod, Nat.cast_mul, Nat.factorial_succ, ih]

def powMod (p a : ℕ) : ℕ → ℕ
  | 0 => 1 % p
  | e + 1 => (a * powMod p a e) % p

private lemma powMod_cast (p a e : ℕ) : (powMod p a e : ZMod p) = (a : ZMod p) ^ e := by
  induction e with
  | zero => simp [powMod, ZMod.natCast_mod]
  | succ e ih =>
    simp only [powMod, ZMod.natCast_mod, Nat.cast_mul, ih, pow_succ']

def trinomLoop (p d : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 =>
    let denom := (factMod p m * factMod p m % p) * factMod p (d - 2 * m) % p
    (trinomLoop p d m + factMod p d * powMod p denom (p - 2)) % p

private lemma factorial_ne_zero_zmod {p m : ℕ} [Fact p.Prime] (hm : m < p) :
    (m.factorial : ZMod p) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro hdvd
  have hle : p ≤ m := ((Fact.out : p.Prime).dvd_factorial).mp hdvd
  omega

private lemma trinom_term_zmod {p d m : ℕ} [Fact p.Prime] (hd : d < p) (hm : 2 * m ≤ d) :
    ((factMod p d * powMod p ((factMod p m * factMod p m % p) * factMod p (d - 2 * m) % p) (p - 2) : ℕ) : ZMod p) =
      ((d.choose (2 * m) * (2 * m).choose m : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  have h1 : (2 * m).choose m * m.factorial * m.factorial = (2 * m).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m by omega)
    simpa [show 2 * m - m = m by omega] using this
  have h2 : d.choose (2 * m) * (2 * m).factorial * (d - 2 * m).factorial = d.factorial :=
    Nat.choose_mul_factorial_mul_factorial hm
  have hnat : (d.choose (2 * m) * (2 * m).choose m) *
      (m.factorial * m.factorial * (d - 2 * m).factorial) = d.factorial := by
    calc (d.choose (2 * m) * (2 * m).choose m) *
          (m.factorial * m.factorial * (d - 2 * m).factorial)
        = d.choose (2 * m) * ((2 * m).choose m * m.factorial * m.factorial) * (d - 2 * m).factorial := by ring
      _ = d.choose (2 * m) * (2 * m).factorial * (d - 2 * m).factorial := by rw [h1]
      _ = d.factorial := h2
  have hz : (((d.choose (2 * m) * (2 * m).choose m : ℕ) : ZMod p)) *
      (((m.factorial * m.factorial * (d - 2 * m).factorial : ℕ) : ZMod p)) = (d.factorial : ZMod p) := by
    rw [← Nat.cast_mul]
    exact congrArg Nat.cast hnat
  set D : ZMod p := ((m.factorial * m.factorial * (d - 2 * m).factorial : ℕ) : ZMod p)
  have hD_ne : D ≠ 0 := by
    simp only [D, Nat.cast_mul]
    exact mul_ne_zero (mul_ne_zero (factorial_ne_zero_zmod (by omega))
      (factorial_ne_zero_zmod (by omega))) (factorial_ne_zero_zmod (by omega))
  have hD_cast : (((factMod p m * factMod p m % p) * factMod p (d - 2 * m) % p : ℕ) : ZMod p) = D := by
    simp only [D, ZMod.natCast_mod, Nat.cast_mul, factMod_cast]
  have hpow : D * D ^ (p - 2) = 1 := by
    have hp2 : 2 ≤ p := hp.two_le
    rw [← pow_succ', show p - 2 + 1 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one hD_ne
  rw [Nat.cast_mul, factMod_cast, powMod_cast, hD_cast, ← hz, mul_assoc, hpow, mul_one]

private lemma trinomLoop_cast {p d : ℕ} [Fact p.Prime] (hd : d < p) :
    ∀ k ≤ d / 2 + 1, (trinomLoop p d k : ZMod p) =
      ((∑ m ∈ Finset.range k, d.choose (2 * m) * (2 * m).choose m : ℕ) : ZMod p)
  | 0, _ => by simp [trinomLoop]
  | k + 1, hk => by
    simp only [trinomLoop, ZMod.natCast_mod, Nat.cast_add, Finset.sum_range_succ]
    rw [trinomLoop_cast hd k (by omega), trinom_term_zmod hd (by omega)]

private lemma trinomLoop_eq_central {p d : ℕ} [Fact p.Prime] (hd : d < p) :
    (trinomLoop p d (d / 2 + 1) : ZMod p) = (centralTrinomial d : ZMod p) :=
  trinomLoop_cast hd (d / 2 + 1) le_rfl

/-! ### 2. Pure-Nat GMP-accelerated Lucas product loop -/

def lucasLoop (p tblNat : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n = 0 then acc
    else lucasLoop p tblNat fuel (n / p) ((acc * ((tblNat / 128 ^ (n % p)) % 128)) % p)

private lemma lucasLoop_cast {p : ℕ} (hp : 1 < p) (tblNat : ℕ)
    (htbl : ∀ d < p, (((tblNat / 128 ^ d) % 128 : ℕ) : ZMod p) = (centralTrinomial d : ZMod p)) :
    ∀ (fuel n acc : ℕ), n < p ^ fuel →
      (lucasLoop p tblNat fuel n acc : ZMod p) =
        (acc : ZMod p) * ((((Nat.digits p n).map centralTrinomial).prod : ℕ) : ZMod p)
  | 0, n, acc, hn => by
    have hn0 : n = 0 := by simp at hn; omega
    subst hn0
    simp [lucasLoop]
  | fuel + 1, n, acc, hn => by
    simp only [lucasLoop]
    split_ifs with hn0
    · subst hn0; simp
    · have hdiv : n / p < p ^ fuel := by
        rw [pow_succ'] at hn
        exact Nat.div_lt_of_lt_mul hn
      rw [lucasLoop_cast hp tblNat htbl fuel (n / p) _ hdiv]
      have hdig : Nat.digits p n = n % p :: Nat.digits p (n / p) :=
        Nat.digits_def' hp (by omega)
      rw [hdig, List.map_cons, List.prod_cons, Nat.cast_mul, ZMod.natCast_mod, Nat.cast_mul,
        htbl (n % p) (Nat.mod_lt n (by omega)), mul_assoc]

private lemma lucasLoop_lt {p : ℕ} (hp : 0 < p) (tblNat : ℕ) :
    ∀ (fuel n acc : ℕ), acc < p → lucasLoop p tblNat fuel n acc < p
  | 0, _, acc, hacc => hacc
  | fuel + 1, n, acc, hacc => by
    simp only [lucasLoop]
    split_ifs
    · exact hacc
    · exact lucasLoop_lt hp tblNat fuel (n / p) _ (Nat.mod_lt _ hp)

/-! ### 3. Precomputed prime witness specs -/

structure PrimeSpec where
  p : ℕ
  fuel : ℕ
  qrMask : ℕ
  tblNat : ℕ

def specs : List PrimeSpec := [
  ⟨61, 6, 1662926210933060155, 3137539518495888857923287778207700015104324414110729157213313084954214069278407493558344561217949128375192978929898114999435393⟩,
  ⟨53, 6, 5310023542746835, 1959352173713842006462330770914859458154170118703247014806216336153894216169647022870993748754286998503292977281⟩,
  ⟨47, 6, 4626135339999, 394105783281203661337357151198486927335031857473948772262793539826498921694799372930272644105814145⟩,
  ⟨43, 7, 3678700564051, 35366745115939067117827220029213349450194633162897931102562610909009113792402832347938945⟩,
  ⟨41, 7, 1870503675703, 77922455184394898165728287620920207786806994698261496100554707054584704249823385141377⟩,
  ⟨37, 7, 96068509339, 7926635194791351243179316522486474657756009510715943123762888423440335814785⟩,
  ⟨31, 7, 303908791, 1776188329310655165655512608625894970435059052406062304605552769⟩,
  ⟨29, 7, 332473075, 2820104954077940499573873773454058242981145460900512630096001⟩,
  ⟨23, 8, 340831, 503839550053418426368347079362013516251596374145⟩,
  ⟨19, 8, 199411, 89126221809801209073217357984173179009⟩,
  ⟨17, 9, 107287, 83323664479131352999288197840158849⟩,
  ⟨13, 9, 5659, 19957956834312889602982017⟩,
  ⟨11, 10, 571, 11843318641904523985025⟩,
  ⟨7, 12, 23, 4468108214401⟩,
  ⟨5, 15, 19, 1077985409⟩,
  ⟨59, 6, 156326468341437115, 9611528166235998772354314661201254478573848425143510832051024449929523283908114751139430400150296959994790716064697220644993⟩,
  ⟨67, 6, 61808106872519771731, 13988195375589444946636778755798586198067086396118889433799765585404326399188589557269240915491511815980703005846559537283476378791547289729⟩,
  ⟨71, 6, 20052041432995567487, 224375583288381892178261715631293698798444156559163307625693271017879600349558089306365948749678676756496917283424871764915674619990013776839714062465⟩,
  ⟨73, 6, 9059857384996697084767, 62352141662769304794961292170463744835308284302423018320413601263603031822707555576494242077454072793944711909817255612468654299801082222601863985938561⟩,
  ⟨79, 6, 89932533647391829339959, 277881449863019806736580248749085898869338163643096920255703116732417393146775652441202672046858434063386757449651882436939289196661805356797030696696688276722991233⟩,
  ⟨83, 6, 2911111237809585785085595, 5084007605277128023766978384967719777825077003564796723201506638959822849471066305761964713666010217199322047646092115075250036128740208739883872218251681433585910966397223041⟩,
  ⟨89, 6, 526807005835216593886842679, 23995676180632765874780244027444133812127621880833698212415498121782937683408860843122828604701812907135134705445108072348804262744908863402853401018883535382141346608430082855401278193793⟩,
  ⟨97, 6, 152076272278209298711361952607, 24572794299051388938830496463331586161442384658719733040086044531614698060750892810372633907949908560268665968583780775686259499764178873931260132508394487852176200668263422009072334361353136698246086785⟩,
  ⟨101, 5, 1550432784880709368503235994227, 527432334482808814649651384609425642825402438427005260467844395958462893729006481738627326412469777868260575112164025754078535888705342809079544979990693222536904276709753868656289075607197795209604026889381396609⟩,
  ⟨103, 5, 1760368345969468176824550810519, 109437763296781325346774768650253811912939309477314783896565348188884636215901896551017348181220244906924558419115105289956040962041510532699329702604061256107754867015636935054758502935608538913966812979350611214465⟩,
  ⟨107, 5, 50079290986288516948354744811035, 2458845262633305811032411480019966054371132109006373664515898100582750547291922274840350945658071123223432984426357090209921367941513318075384252079540138861309398372134414689726045882673038031003805433755867422195225576128641⟩,
  ⟨109, 5, 473022961816146413042658758988475, 487329577119769195131544494137168598887594570671158869490173309093723817446906603371839390582974922908322913552137082775806907668815902673815294460216611674249826441432346279935318087758546793107410445513191858996472964299407489⟩,
  ⟨113, 5, 8586949319576899938239170417650583, 11426204889323924804117724672166711593967299227237526377795453399856028565295194838798704468435773396077657830983894387133200952028774838707019241867577596252208911324129277757533204230828036802318889636779011818519211686159916246828630145⟩
]

def specValid (s : PrimeSpec) : Bool :=
  s.p.Prime &&
  s.p ≤ 113 &&
  3 ^ 21 ≤ s.p ^ s.fuel &&
  (List.range s.p).all (fun x => (s.qrMask / 2 ^ ((x * x) % s.p)) % 2 == 1) &&
  (List.range s.p).all (fun d => (s.tblNat / 128 ^ d) % 128 == trinomLoop s.p d (d / 2 + 1))

set_option maxHeartbeats 0 in
private lemma specs_valid : specs.all specValid = true := by
  simp only [specs, List.all_cons, Bool.and_eq_true, List.all_nil]
  repeat' first | refine And.intro ?_ ?_ | decide +kernel

private lemma spec_sound (s : PrimeSpec) (hs : specValid s = true) (n : ℕ)
    (hn1 : 3 ^ 20 ≤ n) (hn2 : n < 3 ^ 21)
    (hfail : ((s.qrMask / 2 ^ lucasLoop s.p s.tblNat s.fuel n 1) % 2 == 0) = true) :
    s.p.Prime ∧ s.p ≤ n ∧
      ∀ x : ZMod s.p, x ^ 2 ≠ ((((Nat.digits s.p n).map centralTrinomial).prod : ℕ) : ZMod s.p) := by
  simp only [specValid, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range,
    beq_iff_eq] at hs
  rcases hs with ⟨⟨⟨⟨hp, hple⟩, hpow⟩, hqr⟩, htbl⟩
  refine ⟨hp, by omega, ?_⟩
  intro x hx
  have htbl' : ∀ d < s.p, (((s.tblNat / 128 ^ d) % 128 : ℕ) : ZMod s.p) = (centralTrinomial d : ZMod s.p) := by
    intro d hd
    rw [htbl d hd, @trinomLoop_eq_central s.p d ⟨hp⟩ hd]
  have hluc := lucasLoop_cast hp.one_lt s.tblNat htbl' s.fuel n 1 (lt_of_lt_of_le hn2 hpow)
  simp only [Nat.cast_one, one_mul] at hluc
  rw [← hluc] at hx
  have hr_lt : lucasLoop s.p s.tblNat s.fuel n 1 < s.p :=
    lucasLoop_lt hp.pos s.tblNat s.fuel n 1 hp.one_lt
  have : NeZero s.p := ⟨hp.ne_zero⟩
  have hval : (x.val * x.val) % s.p = lucasLoop s.p s.tblNat s.fuel n 1 := by
    have h1 := congrArg ZMod.val hx
    have h2 : (x ^ 2).val = (x.val * x.val) % s.p := by
      rw [sq, ZMod.val_mul]
    have h3 : ((lucasLoop s.p s.tblNat s.fuel n 1 : ℕ) : ZMod s.p).val =
        lucasLoop s.p s.tblNat s.fuel n 1 := by
      rw [ZMod.val_natCast, Nat.mod_eq_of_lt hr_lt]
    omega
  have hbit_one : (s.qrMask / 2 ^ lucasLoop s.p s.tblNat s.fuel n 1) % 2 = 1 := by
    rw [← hval]
    exact hqr x.val x.val_lt
  simp only [beq_iff_eq] at hfail
  omega

def checkNum (n : ℕ) : Bool :=
  specs.any (fun s => (s.qrMask / 2 ^ lucasLoop s.p s.tblNat s.fuel n 1) % 2 == 0)

def checkTern (pow3 : ℕ) : ℕ → ℕ → Bool
  | 0, n => checkNum n
  | d + 1, n => checkTern (3 * pow3) d n && checkTern (3 * pow3) d (n + pow3)

private lemma checkTern_sound :
    ∀ (d p acc n : ℕ), checkTern p d (acc + p * 3 ^ d) = true →
      3 ^ d ≤ n → n < 3 ^ (d + 1) → 2 ∉ Nat.digits 3 n →
      checkNum (acc + p * n) = true
  | 0, p, acc, n, h, lo, hi, h2 => by
    norm_num at lo hi
    have hn : n = 1 := by
      rw [Nat.digits_def' (by decide : 1 < 3) (by omega : 0 < n), List.mem_cons, not_or] at h2
      omega
    simpa [checkTern, hn] using h
  | d + 1, p, acc, n, h, lo, hi, h2 => by
    have hpos : 0 < 3 ^ (d + 1) := by positivity
    rw [Nat.digits_def' (by decide : 1 < 3) (by omega : 0 < n), List.mem_cons, not_or] at h2
    rw [pow_succ'] at hi lo
    rw [pow_succ'] at hi
    rw [checkTern, Bool.and_eq_true, pow_succ', show p * (3 * 3 ^ d) = 3 * p * 3 ^ d by ring] at h
    rcases (show n % 3 = 0 ∨ n % 3 = 1 by omega) with hm | hm
    · rw [show acc + p * n = acc + 3 * p * (n / 3) by
            conv_lhs => rw [show n = 3 * (n / 3) by omega]
            ring]
      exact checkTern_sound d (3 * p) acc (n / 3) h.1 (by omega) (by omega) h2.2
    · rw [show acc + p * n = acc + p + 3 * p * (n / 3) by
            conv_lhs => rw [show n = 3 * (n / 3) + 1 by omega]
            ring]
      exact checkTern_sound d (3 * p) (acc + p) (n / 3)
        (by rw [add_right_comm]; exact h.2) (by omega) (by omega) h2.2

private lemma checkTern_step (p d n : ℕ)
    (h1 : checkTern (3 * p) d n = true) (h2 : checkTern (3 * p) d (n + p) = true) :
    checkTern p (d + 1) n = true := by
  simp [checkTern, h1, h2]


set_option maxHeartbeats 0 in
private lemma cover1 : checkTern 9 18 (1+9*3^18) = true := by
  refine (checkTern_step 9 17 3486784402 (checkTern_step 27 16 3486784402 (checkTern_step 81 15 3486784402 (checkTern_step 243 14 3486784402 (checkTern_step 729 13 3486784402 (checkTern_step 2187 12 3486784402 (checkTern_step 6561 11 3486784402 (checkTern_step 19683 10 3486784402 ?_
    ?_)
    (checkTern_step 19683 10 3486790963 ?_
    ?_))
    (checkTern_step 6561 11 3486786589 (checkTern_step 19683 10 3486786589 ?_
    ?_)
    (checkTern_step 19683 10 3486793150 ?_
    ?_)))
    (checkTern_step 2187 12 3486785131 (checkTern_step 6561 11 3486785131 (checkTern_step 19683 10 3486785131 ?_
    ?_)
    (checkTern_step 19683 10 3486791692 ?_
    ?_))
    (checkTern_step 6561 11 3486787318 (checkTern_step 19683 10 3486787318 ?_
    ?_)
    (checkTern_step 19683 10 3486793879 ?_
    ?_))))
    (checkTern_step 729 13 3486784645 (checkTern_step 2187 12 3486784645 (checkTern_step 6561 11 3486784645 (checkTern_step 19683 10 3486784645 ?_
    ?_)
    (checkTern_step 19683 10 3486791206 ?_
    ?_))
    (checkTern_step 6561 11 3486786832 (checkTern_step 19683 10 3486786832 ?_
    ?_)
    (checkTern_step 19683 10 3486793393 ?_
    ?_)))
    (checkTern_step 2187 12 3486785374 (checkTern_step 6561 11 3486785374 (checkTern_step 19683 10 3486785374 ?_
    ?_)
    (checkTern_step 19683 10 3486791935 ?_
    ?_))
    (checkTern_step 6561 11 3486787561 (checkTern_step 19683 10 3486787561 ?_
    ?_)
    (checkTern_step 19683 10 3486794122 ?_
    ?_)))))
    (checkTern_step 243 14 3486784483 (checkTern_step 729 13 3486784483 (checkTern_step 2187 12 3486784483 (checkTern_step 6561 11 3486784483 (checkTern_step 19683 10 3486784483 ?_
    ?_)
    (checkTern_step 19683 10 3486791044 ?_
    ?_))
    (checkTern_step 6561 11 3486786670 (checkTern_step 19683 10 3486786670 ?_
    ?_)
    (checkTern_step 19683 10 3486793231 ?_
    ?_)))
    (checkTern_step 2187 12 3486785212 (checkTern_step 6561 11 3486785212 (checkTern_step 19683 10 3486785212 ?_
    ?_)
    (checkTern_step 19683 10 3486791773 ?_
    ?_))
    (checkTern_step 6561 11 3486787399 (checkTern_step 19683 10 3486787399 ?_
    ?_)
    (checkTern_step 19683 10 3486793960 ?_
    ?_))))
    (checkTern_step 729 13 3486784726 (checkTern_step 2187 12 3486784726 (checkTern_step 6561 11 3486784726 (checkTern_step 19683 10 3486784726 ?_
    ?_)
    (checkTern_step 19683 10 3486791287 ?_
    ?_))
    (checkTern_step 6561 11 3486786913 (checkTern_step 19683 10 3486786913 ?_
    ?_)
    (checkTern_step 19683 10 3486793474 ?_
    ?_)))
    (checkTern_step 2187 12 3486785455 (checkTern_step 6561 11 3486785455 (checkTern_step 19683 10 3486785455 ?_
    ?_)
    (checkTern_step 19683 10 3486792016 ?_
    ?_))
    (checkTern_step 6561 11 3486787642 (checkTern_step 19683 10 3486787642 ?_
    ?_)
    (checkTern_step 19683 10 3486794203 ?_
    ?_))))))
    (checkTern_step 81 15 3486784429 (checkTern_step 243 14 3486784429 (checkTern_step 729 13 3486784429 (checkTern_step 2187 12 3486784429 (checkTern_step 6561 11 3486784429 (checkTern_step 19683 10 3486784429 ?_
    ?_)
    (checkTern_step 19683 10 3486790990 ?_
    ?_))
    (checkTern_step 6561 11 3486786616 (checkTern_step 19683 10 3486786616 ?_
    ?_)
    (checkTern_step 19683 10 3486793177 ?_
    ?_)))
    (checkTern_step 2187 12 3486785158 (checkTern_step 6561 11 3486785158 (checkTern_step 19683 10 3486785158 ?_
    ?_)
    (checkTern_step 19683 10 3486791719 ?_
    ?_))
    (checkTern_step 6561 11 3486787345 (checkTern_step 19683 10 3486787345 ?_
    ?_)
    (checkTern_step 19683 10 3486793906 ?_
    ?_))))
    (checkTern_step 729 13 3486784672 (checkTern_step 2187 12 3486784672 (checkTern_step 6561 11 3486784672 (checkTern_step 19683 10 3486784672 ?_
    ?_)
    (checkTern_step 19683 10 3486791233 ?_
    ?_))
    (checkTern_step 6561 11 3486786859 (checkTern_step 19683 10 3486786859 ?_
    ?_)
    (checkTern_step 19683 10 3486793420 ?_
    ?_)))
    (checkTern_step 2187 12 3486785401 (checkTern_step 6561 11 3486785401 (checkTern_step 19683 10 3486785401 ?_
    ?_)
    (checkTern_step 19683 10 3486791962 ?_
    ?_))
    (checkTern_step 6561 11 3486787588 (checkTern_step 19683 10 3486787588 ?_
    ?_)
    (checkTern_step 19683 10 3486794149 ?_
    ?_)))))
    (checkTern_step 243 14 3486784510 (checkTern_step 729 13 3486784510 (checkTern_step 2187 12 3486784510 (checkTern_step 6561 11 3486784510 (checkTern_step 19683 10 3486784510 ?_
    ?_)
    (checkTern_step 19683 10 3486791071 ?_
    ?_))
    (checkTern_step 6561 11 3486786697 (checkTern_step 19683 10 3486786697 ?_
    ?_)
    (checkTern_step 19683 10 3486793258 ?_
    ?_)))
    (checkTern_step 2187 12 3486785239 (checkTern_step 6561 11 3486785239 (checkTern_step 19683 10 3486785239 ?_
    ?_)
    (checkTern_step 19683 10 3486791800 ?_
    ?_))
    (checkTern_step 6561 11 3486787426 (checkTern_step 19683 10 3486787426 ?_
    ?_)
    (checkTern_step 19683 10 3486793987 ?_
    ?_))))
    (checkTern_step 729 13 3486784753 (checkTern_step 2187 12 3486784753 (checkTern_step 6561 11 3486784753 (checkTern_step 19683 10 3486784753 ?_
    ?_)
    (checkTern_step 19683 10 3486791314 ?_
    ?_))
    (checkTern_step 6561 11 3486786940 (checkTern_step 19683 10 3486786940 ?_
    ?_)
    (checkTern_step 19683 10 3486793501 ?_
    ?_)))
    (checkTern_step 2187 12 3486785482 (checkTern_step 6561 11 3486785482 (checkTern_step 19683 10 3486785482 ?_
    ?_)
    (checkTern_step 19683 10 3486792043 ?_
    ?_))
    (checkTern_step 6561 11 3486787669 (checkTern_step 19683 10 3486787669 ?_
    ?_)
    (checkTern_step 19683 10 3486794230 ?_
    ?_)))))))
    (checkTern_step 27 16 3486784411 (checkTern_step 81 15 3486784411 (checkTern_step 243 14 3486784411 (checkTern_step 729 13 3486784411 (checkTern_step 2187 12 3486784411 (checkTern_step 6561 11 3486784411 (checkTern_step 19683 10 3486784411 ?_
    ?_)
    (checkTern_step 19683 10 3486790972 ?_
    ?_))
    (checkTern_step 6561 11 3486786598 (checkTern_step 19683 10 3486786598 ?_
    ?_)
    (checkTern_step 19683 10 3486793159 ?_
    ?_)))
    (checkTern_step 2187 12 3486785140 (checkTern_step 6561 11 3486785140 (checkTern_step 19683 10 3486785140 ?_
    ?_)
    (checkTern_step 19683 10 3486791701 ?_
    ?_))
    (checkTern_step 6561 11 3486787327 (checkTern_step 19683 10 3486787327 ?_
    ?_)
    (checkTern_step 19683 10 3486793888 ?_
    ?_))))
    (checkTern_step 729 13 3486784654 (checkTern_step 2187 12 3486784654 (checkTern_step 6561 11 3486784654 (checkTern_step 19683 10 3486784654 ?_
    ?_)
    (checkTern_step 19683 10 3486791215 ?_
    ?_))
    (checkTern_step 6561 11 3486786841 (checkTern_step 19683 10 3486786841 ?_
    ?_)
    (checkTern_step 19683 10 3486793402 ?_
    ?_)))
    (checkTern_step 2187 12 3486785383 (checkTern_step 6561 11 3486785383 (checkTern_step 19683 10 3486785383 ?_
    ?_)
    (checkTern_step 19683 10 3486791944 ?_
    ?_))
    (checkTern_step 6561 11 3486787570 (checkTern_step 19683 10 3486787570 ?_
    ?_)
    (checkTern_step 19683 10 3486794131 ?_
    ?_)))))
    (checkTern_step 243 14 3486784492 (checkTern_step 729 13 3486784492 (checkTern_step 2187 12 3486784492 (checkTern_step 6561 11 3486784492 (checkTern_step 19683 10 3486784492 ?_
    ?_)
    (checkTern_step 19683 10 3486791053 ?_
    ?_))
    (checkTern_step 6561 11 3486786679 (checkTern_step 19683 10 3486786679 ?_
    ?_)
    (checkTern_step 19683 10 3486793240 ?_
    ?_)))
    (checkTern_step 2187 12 3486785221 (checkTern_step 6561 11 3486785221 (checkTern_step 19683 10 3486785221 ?_
    ?_)
    (checkTern_step 19683 10 3486791782 ?_
    ?_))
    (checkTern_step 6561 11 3486787408 (checkTern_step 19683 10 3486787408 ?_
    ?_)
    (checkTern_step 19683 10 3486793969 ?_
    ?_))))
    (checkTern_step 729 13 3486784735 (checkTern_step 2187 12 3486784735 (checkTern_step 6561 11 3486784735 (checkTern_step 19683 10 3486784735 ?_
    ?_)
    (checkTern_step 19683 10 3486791296 ?_
    ?_))
    (checkTern_step 6561 11 3486786922 (checkTern_step 19683 10 3486786922 ?_
    ?_)
    (checkTern_step 19683 10 3486793483 ?_
    ?_)))
    (checkTern_step 2187 12 3486785464 (checkTern_step 6561 11 3486785464 (checkTern_step 19683 10 3486785464 ?_
    ?_)
    (checkTern_step 19683 10 3486792025 ?_
    ?_))
    (checkTern_step 6561 11 3486787651 (checkTern_step 19683 10 3486787651 ?_
    ?_)
    (checkTern_step 19683 10 3486794212 ?_
    ?_))))))
    (checkTern_step 81 15 3486784438 (checkTern_step 243 14 3486784438 (checkTern_step 729 13 3486784438 (checkTern_step 2187 12 3486784438 (checkTern_step 6561 11 3486784438 (checkTern_step 19683 10 3486784438 ?_
    ?_)
    (checkTern_step 19683 10 3486790999 ?_
    ?_))
    (checkTern_step 6561 11 3486786625 (checkTern_step 19683 10 3486786625 ?_
    ?_)
    (checkTern_step 19683 10 3486793186 ?_
    ?_)))
    (checkTern_step 2187 12 3486785167 (checkTern_step 6561 11 3486785167 (checkTern_step 19683 10 3486785167 ?_
    ?_)
    (checkTern_step 19683 10 3486791728 ?_
    ?_))
    (checkTern_step 6561 11 3486787354 (checkTern_step 19683 10 3486787354 ?_
    ?_)
    (checkTern_step 19683 10 3486793915 ?_
    ?_))))
    (checkTern_step 729 13 3486784681 (checkTern_step 2187 12 3486784681 (checkTern_step 6561 11 3486784681 (checkTern_step 19683 10 3486784681 ?_
    ?_)
    (checkTern_step 19683 10 3486791242 ?_
    ?_))
    (checkTern_step 6561 11 3486786868 (checkTern_step 19683 10 3486786868 ?_
    ?_)
    (checkTern_step 19683 10 3486793429 ?_
    ?_)))
    (checkTern_step 2187 12 3486785410 (checkTern_step 6561 11 3486785410 (checkTern_step 19683 10 3486785410 ?_
    ?_)
    (checkTern_step 19683 10 3486791971 ?_
    ?_))
    (checkTern_step 6561 11 3486787597 (checkTern_step 19683 10 3486787597 ?_
    ?_)
    (checkTern_step 19683 10 3486794158 ?_
    ?_)))))
    (checkTern_step 243 14 3486784519 (checkTern_step 729 13 3486784519 (checkTern_step 2187 12 3486784519 (checkTern_step 6561 11 3486784519 (checkTern_step 19683 10 3486784519 ?_
    ?_)
    (checkTern_step 19683 10 3486791080 ?_
    ?_))
    (checkTern_step 6561 11 3486786706 (checkTern_step 19683 10 3486786706 ?_
    ?_)
    (checkTern_step 19683 10 3486793267 ?_
    ?_)))
    (checkTern_step 2187 12 3486785248 (checkTern_step 6561 11 3486785248 (checkTern_step 19683 10 3486785248 ?_
    ?_)
    (checkTern_step 19683 10 3486791809 ?_
    ?_))
    (checkTern_step 6561 11 3486787435 (checkTern_step 19683 10 3486787435 ?_
    ?_)
    (checkTern_step 19683 10 3486793996 ?_
    ?_))))
    (checkTern_step 729 13 3486784762 (checkTern_step 2187 12 3486784762 (checkTern_step 6561 11 3486784762 (checkTern_step 19683 10 3486784762 ?_
    ?_)
    (checkTern_step 19683 10 3486791323 ?_
    ?_))
    (checkTern_step 6561 11 3486786949 (checkTern_step 19683 10 3486786949 ?_
    ?_)
    (checkTern_step 19683 10 3486793510 ?_
    ?_)))
    (checkTern_step 2187 12 3486785491 (checkTern_step 6561 11 3486785491 (checkTern_step 19683 10 3486785491 ?_
    ?_)
    (checkTern_step 19683 10 3486792052 ?_
    ?_))
    (checkTern_step 6561 11 3486787678 (checkTern_step 19683 10 3486787678 ?_
    ?_)
    (checkTern_step 19683 10 3486794239 ?_
    ?_))))))))
  all_goals decide +kernel

end OMA.P_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2

open OMA.P_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1_H2 in
theorem OMA.solution : OMA.R_mo_491563_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H3_R1_H4_R1.H2 := by
  intro n hn1 hn2 hr h2
  have hok : checkNum n = true := by
    rw [Nat.digits_def' (by decide : 1 < 3) (by omega : 0 < n), List.mem_cons, not_or,
      Nat.digits_def' (by decide : 1 < 3) (by omega : 0 < n/3), List.mem_cons, not_or,
      Nat.div_div_eq_div_mul] at h2
    have ht : checkTern 9 18 (n%9+9*3^18) = true := by
      rw [hr]; exact cover1
    have H := checkTern_sound 18 9 (n%9) (n/9) ht (by omega) (by omega) h2.2.2
    rwa [Nat.mod_add_div] at H
  obtain ⟨s, hs, hf⟩ := List.any_eq_true.mp hok
  exact ⟨s.p, spec_sound s (List.all_eq_true.mp specs_valid s hs) n hn1 hn2 hf⟩
