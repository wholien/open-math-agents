import OMAReductions.R_mo_501356_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @wholien. Adapted from @bigdegenenergy's merged proofs/mo-501356.R1.H1.R1.H2.R1.H2.lean.
-- The same square-index primes suffice for the next 1000 values of n.

namespace OMA.P_mo_501356_R1_H1_R1_H2_R1_H1_R1_H1

open OMA.S_mo_501356

theorem prime_iff_gcd {m B : ℕ} (h2 : 2 ≤ m) (hB : B < m) (hm : m < (B + 1) * (B + 1)) :
    Nat.Prime m ↔ Nat.gcd m B.factorial = 1 := by
  constructor
  · intro hp
    exact (Nat.Prime.coprime_iff_not_dvd hp).2 (fun h => by
      rw [hp.dvd_factorial] at h
      omega)
  · intro h
    by_contra hnp
    have hq : (Nat.minFac m).Prime := Nat.minFac_prime (by omega)
    have hsq : Nat.minFac m ^ 2 ≤ m := Nat.minFac_sq_le_self (by omega) hnp
    have hqB : Nat.minFac m ≤ B := by
      by_contra hc
      have : B + 1 ≤ Nat.minFac m := by omega
      nlinarith
    have hd1 : Nat.minFac m ∣ B.factorial := Nat.dvd_factorial hq.pos hqB
    have hd2 : Nat.minFac m ∣ m := Nat.minFac_dvd m
    have hd : Nat.minFac m ∣ Nat.gcd m B.factorial := Nat.dvd_gcd hd2 hd1
    rw [h] at hd
    exact hq.one_lt.ne' (Nat.dvd_one.mp hd)

def F : ℕ := 414388600979438922437953560892797025790427244357373563561409783875090341328043455055618530482779454025698028980929939400549682988988372667124299638065015578988565587480636113160968576620151141581479877751009615529923451880384994396840076559266117200789391065920425887715270730407108539901759488888200186476958583481572479288639097855322408428437104347446726852530081108027888246309549820769022959751204355364964834709203594427204408381739297768290276497679325455536323526741775473504350052041419640585660693352032979689814135840083094113246007474343896229466163642552408782776094065717179017397214542587014077277376620980307617938748680168466965704498404635555589384392126982026214711649343685973846212990930711537209693894108762015610898429538227854817218820118592394681869899952460529830693347766206628509801844864405935278996770097817573239592888251961019613298931276908102789687972570759926630539685518500045229139902607954857220880618013314632443565357279427468981750122467834255287667339602732812503828096580959455097031391428499001402685553023383802792049819470896906030921925557978932218765949412305686571432556131061635536330271957529363568265193157613915161296845089187977924249106716275725417196755710220749773245448342201275736971638652654029543708301141487982792010023044233400137985263745676973794062541288083683927900580378507893767140446414476792290470031554953393605538629428156712468399846933564462812793197015070774797226389920993913256705450228719787496378885984297170268983684143799798264474936602563585436754781999926861219891716702580745072411592205823071983810234369515938081045149497199477762927877530830664129660838916746642767709594635026317380745523361880741334648640832596603676348251623219925499445150440364384603786626542410519933082824947640775095814189699291029459414831370965472507832307235297199130958933640052497729281503973926028306074065317297280634183703359137165872814545516095990501682621758949758630419979322058748040373916653505891847979607840830159584795026847057354107301735677805851713657753439965313916617648640970361340219286687105606113418165620658589674037042617700447956394239880402635106038267239684493475354073686603389175708386450712416127086456352728643486428817988681256604118712516364240620849739616039963598251558567152288859078367600536444479132728896044899283504314398893710813072049157750439872672069051877488746376725509747603959366446545635936904393105854510024362740638632600772626452172174547734038928634991862897463270929612056520138147179763617379324968393098481228344103390897740294934643335555621570805083259606357406326140417819856452317388695256248348465890146057584151547023857497150748898027695728127079360108345166745476608998089969370735073064486969038588976711861827189361546443053648723785294525579942559703055563679619174106992081168745096861747017185435950879089012199641751482684104944878364643937177536316206401844024290786441207999758742104471067944937083257806717966656480081005242269577206970404659398390151911571146310693763541488000479463043627106606095484024170766567060515557141336072241696378362373079765257113505716295586454757347092627351129315425858268759821062904479572676295911178572059754082332281235900161249835023715946185048616191813999100974974612338910990787318872900849127627172496715284037328556865460084110785142740494771420254316665599983578896293190356532565732547869978222096608612034023052214988055327080191363628307007831752007677814081634098165099469067080475507298653587903535382528000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000000

def G : ℕ := 13763753091226345046315979581580902400000000

theorem F_eq : Nat.factorial 1414 = F := by decide +kernel

theorem G_eq : Nat.factorial 37 = G := by decide +kernel

theorem g_eq : Nat.factorial 5 = 120 := by decide +kernel

/-- Primality test for `7 ≤ m < 1415 ^ 2`. -/
def tst (m : ℕ) : Bool :=
  Nat.beq (Nat.gcd m (cond (Nat.ble 1415 m) F (cond (Nat.ble 38 m) G 120))) 1

theorem tst_iff {m : ℕ} (h7 : 7 ≤ m) (hm : m < 2002225) (h36 : m < 36 ∨ 38 ≤ m) :
    tst m = true ↔ Nat.Prime m := by
  unfold tst
  rw [Nat.beq_eq]
  by_cases h1 : 1415 ≤ m
  · rw [Nat.ble_eq.mpr h1, cond_true, ← F_eq]
    exact (prime_iff_gcd (B := 1414) (by omega) (by omega) (by omega)).symm
  · have e1 : Nat.ble 1415 m = false := by
      rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; exact h1
    rw [e1, cond_false]
    by_cases h2 : 38 ≤ m
    · rw [Nat.ble_eq.mpr h2, cond_true, ← G_eq]
      exact (prime_iff_gcd (B := 37) (by omega) (by omega) (by omega)).symm
    · have e2 : Nat.ble 38 m = false := by
        rw [Bool.eq_false_iff, ne_eq, Nat.ble_eq]; exact h2
      rw [e2, cond_false, ← g_eq]
      exact (prime_iff_gcd (B := 5) (by omega) (by omega) (by omega)).symm

/-- Number of primes among `2 p + 1, 2 p + 3, …` (`len` terms). -/
def cnt (p len : ℕ) : ℕ :=
  Nat.rec 0 (fun n ih => Nat.add (cond (tst (Nat.succ (Nat.mul 2 (Nat.add p n)))) 1 0) ih) len

theorem tst37 : tst 37 = true := by decide +kernel

theorem tst_iff' {m : ℕ} (h7 : 7 ≤ m) (hm : m < 2002225) (ho : m % 2 = 1) :
    tst m = true ↔ Nat.Prime m := by
  by_cases h : m = 37
  · subst h
    exact ⟨fun _ => by norm_num, fun _ => tst37⟩
  · exact tst_iff h7 hm (by omega)

theorem cnt_spec (p : ℕ) (hp : 3 ≤ p) : ∀ len : ℕ, 2 * (p + len) + 1 < 2002225 →
    Nat.count Nat.Prime (2 * (p + len) + 1) = Nat.count Nat.Prime (2 * p + 1) + cnt p len := by
  intro len
  induction len with
  | zero => intro _; rfl
  | succ n ih =>
    intro h
    have ih' := ih (by omega)
    have hc : cnt p (n + 1) = (cond (tst (2 * (p + n) + 1)) 1 0) + cnt p n := rfl
    have e : 2 * (p + (n + 1)) + 1 = 2 * (p + n) + 1 + 1 + 1 := by ring
    have hev : ¬ Nat.Prime (2 * (p + n) + 1 + 1) := by
      intro hq
      have h2 : 2 ∣ 2 * (p + n) + 1 + 1 := by omega
      have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).1 h2
      omega
    rw [e, Nat.count_succ, Nat.count_succ, ih', hc, if_neg hev]
    have hiff := tst_iff' (m := 2 * (p + n) + 1) (by omega) (by omega) (by omega)
    by_cases hq : Nat.Prime (2 * (p + n) + 1)
    · rw [if_pos hq, hiff.2 hq, cond_true]; ring
    · have hf : tst (2 * (p + n) + 1) = false := by
        rw [Bool.eq_false_iff]; exact fun h => hq (hiff.1 h)
      rw [if_neg hq, hf, cond_false]; ring

/-- Walk through the list of half-values; `k` is the index of the previous entry `p`. -/
def walk : List ℕ → ℕ → ℕ → Bool
  | [], _, _ => true
  | w :: l, k, p =>
    (Nat.ble p w && Nat.ble w 1000000 && tst (2 * w + 1) &&
      Nat.beq (cnt p (w - p)) (2 * k + 1)) && walk l (k + 1) w

theorem walk_sound : ∀ (l : List ℕ) (k p : ℕ), 2 ≤ k → 3 ≤ p →
    Nat.count Nat.Prime (2 * p + 1) = k ^ 2 - 1 → walk l k p = true →
    ∀ w ∈ l, ∃ j, 2 ≤ j ∧ squareIndexPrime j = 2 * w + 1 := by
  intro l
  induction l with
  | nil => intro k p _ _ _ _ w hw; simp at hw
  | cons w l ih =>
    intro k p hk hp hcount h
    simp only [walk, Bool.and_eq_true, Nat.ble_eq, Nat.beq_eq] at h
    obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := h
    have hs := cnt_spec p hp (w - p) (by omega)
    have e : p + (w - p) = w := by omega
    rw [e, hcount, h4] at hs
    have hk1 : 1 ≤ k ^ 2 := Nat.one_le_pow _ _ (by omega)
    have hc : Nat.count Nat.Prime (2 * w + 1) = (k + 1) ^ 2 - 1 := by
      rw [hs]
      have : (k + 1) ^ 2 = k ^ 2 + 2 * k + 1 := by ring
      omega
    have hpr : Nat.Prime (2 * w + 1) := (tst_iff' (by omega) (by omega) (by omega)).1 h3
    intro v hv
    rcases List.mem_cons.1 hv with rfl | hv
    · refine ⟨k + 1, by omega, ?_⟩
      unfold squareIndexPrime
      rw [← hc]
      exact Nat.nth_count hpr
    · exact ih (k + 1) w (by omega) (by omega) hc h5 v hv

/-- Half-values `(p - 1) / 2` of the square-index primes `p` with index at least 3. -/
def WL : List ℕ := [
  3, 11, 26, 48, 75, 113, 155, 209, 270, 330, 413, 504, 596, 713, 809, 939, 1071, 1218, 1370,
  1541, 1730, 1901, 2105, 2318, 2525, 2759, 3003, 3240, 3498, 3786, 4080, 4368, 4670, 4965, 5313,
  5660, 6024, 6371, 6749, 7163, 7550, 7938, 8373, 8804, 9230, 9735, 10196, 10695, 11153, 11663,
  12179, 12734, 13286, 13869, 14396, 15023, 15611, 16214, 16806, 17424, 18108, 18750, 19436,
  20115, 20820, 21471, 22248, 22994, 23763, 24518, 25271, 26060, 26865, 27690, 28475, 29289,
  30144, 31040, 31904, 32843, 33746, 34700, 35631, 36530, 37508, 38508, 39488, 40464, 41445,
  42518, 43575, 44651, 45690, 46739, 47801, 48939, 50084, 51164, 52364, 53526, 54720, 55931,
  57149, 58395, 59618, 60815, 62090, 63359, 64640, 65963, 67293, 68571, 69930, 71268, 72720,
  74096, 75450, 76805, 78296, 79760, 81246, 82728, 84261, 85764, 87243, 88794, 90251, 91848,
  93378, 94956, 96546, 98214, 99836, 101493, 103151, 104784, 106490, 108240, 109914, 111629,
  113388, 115061, 116939, 118803, 120588, 122345, 124149, 125984, 127854, 129773, 131718, 133608,
  135420, 137423, 139350, 141294, 143304, 145329, 147404, 149508, 151526, 153474, 155618, 157704,
  159695, 161783, 163844, 165971, 168158, 170361, 172509, 174701, 176903, 179145, 181476, 183638,
  186111, 188343, 190686, 192998, 195353, 197573, 199970, 202514, 204911, 207338, 209714, 212121,
  214680, 216990, 219489, 221918, 224565, 227106, 229670, 232331, 234876, 237389, 239954, 242631,
  245249, 247839, 250478, 253230, 255936, 258638, 261311, 264021, 266846, 269618, 272459, 275315,
  278175, 281051, 283935, 286725, 289599, 292490, 295329, 298284, 301205, 304184, 307109, 310100,
  313166, 316241, 319334, 322455, 325551, 328634, 331758, 334866, 337964, 341073, 344223, 347433,
  350699, 353835, 356963, 360341, 363501, 366780, 370026, 373556, 376860, 380205, 383436, 386804,
  390234, 393608, 396978, 400331, 403844, 407315, 410820, 414191, 417729, 421265, 424871, 428463,
  432026, 435465, 439145, 442754, 446378, 450084, 453734, 457443, 461141, 464780, 468560, 472275,
  476138, 480038, 483833, 487524, 491559, 495446, 499280, 503118, 506909, 510720, 514691, 518664,
  522620, 526745, 530808, 534801, 538853, 542859, 546869, 550935, 554906, 558933, 563199, 567221,
  571445, 575625, 579761, 583844, 588068, 592145, 596336, 600620, 605129, 609291, 613661, 618219,
  622494, 626915, 631155, 635448, 639909, 644270, 648743, 653259, 657813, 662214, 666806, 671265,
  675926, 680471, 685049, 689553, 694190, 698745, 703439, 708146, 712931, 717441, 722154, 726840,
  731469, 736311, 741024, 745791, 750569, 755208, 760101, 765018, 769995, 774908, 779724, 784736,
  789699, 794726, 799791, 804650, 809708, 814605, 819729, 824835, 829833, 834824, 839846, 845126,
  850169, 855306, 860571, 865829, 871050, 876119, 881615, 886844, 891953, 897323, 902573, 907779,
  913098, 918479, 923844, 929130, 934361, 939894, 945243, 950753, 956214, 961638, 967058, 972521,
  978005, 983673, 989496, 995040]

def SL : List ℕ := [
  3, 11, 26, 48, 75, 113, 155, 209, 270, 330, 413, 504, 596, 713, 809, 939, 1071, 1218, 1370,
  1541, 1730, 1901, 2105, 2318]

theorem walk_ok : walk WL.tail 2 3 = true := by decide +kernel

theorem count7 : Nat.count Nat.Prime (2 * 3 + 1) = 2 ^ 2 - 1 := by decide +kernel

theorem good : ∀ w ∈ WL, ∃ j, 2 ≤ j ∧ squareIndexPrime j = 2 * w + 1 := by
  intro w hw
  have hW : WL = 3 :: WL.tail := rfl
  rw [hW] at hw
  rcases List.mem_cons.1 hw with rfl | hw
  · refine ⟨2, le_refl _, ?_⟩
    unfold squareIndexPrime
    rw [← count7]
    exact Nat.nth_count (by norm_num)
  · exact walk_sound WL.tail 2 3 (le_refl _) (le_refl _) count7 walk_ok w hw

theorem SL_sub : ∀ w ∈ SL, w ∈ WL := by decide +kernel

def osh (x : ℕ) (l : List ℕ) : ℕ :=
  List.rec 0 (fun v _ ih => Nat.lor (Nat.shiftLeft x v) ih) l

theorem osh_sound (x : ℕ) : ∀ (l : List ℕ) (n : ℕ), (osh x l).testBit n = true →
    ∃ v ∈ l, v ≤ n ∧ x.testBit (n - v) = true := by
  intro l
  induction l with
  | nil => intro n h; simp [osh] at h
  | cons v l ih =>
    intro n h
    have e : osh x (v :: l) = (x <<< v) ||| osh x l := rfl
    rw [e, Nat.testBit_lor, Bool.or_eq_true] at h
    rcases h with h | h
    · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
      exact ⟨v, List.mem_cons_self, h.1, h.2⟩
    · obtain ⟨u, hu, h'⟩ := ih n h
      exact ⟨u, List.mem_cons_of_mem _ hu, h'⟩

/-- Bits `s, …, s + b - 1` of `x` are all set. -/
def full (x s b : ℕ) : Bool :=
  Nat.beq (Nat.mod (Nat.shiftRight x s) (Nat.pow 2 b)) (Nat.sub (Nat.pow 2 b) 1)

theorem bit_of_mask (x s b : ℕ) (h : full x s b = true)
    (j : ℕ) (hj : j < b) : x.testBit (s + j) = true := by
  have h' : (x >>> s) % 2 ^ b = 2 ^ b - 1 := Nat.eq_of_beq_eq_true h
  have h3 := congrArg (fun y => Nat.testBit y j) h'
  simp only [Nat.testBit_mod_two_pow, Nat.testBit_two_pow_sub_one, Nat.testBit_shiftRight] at h3
  simpa [hj] using h3

def mk (W S : List ℕ) : ℕ := osh (osh (osh (osh 1 W) W) S) S

theorem mk_sound (W S : List ℕ) (n : ℕ) (h : (mk W S).testBit n = true) :
    ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ W, ∃ d ∈ W, a + b + c + d = n := by
  unfold mk at h
  obtain ⟨a, ha, ha1, hb⟩ := osh_sound _ _ _ h
  obtain ⟨b, hbm, hb1, hc⟩ := osh_sound _ _ _ hb
  obtain ⟨c, hcm, hc1, hd⟩ := osh_sound _ _ _ hc
  obtain ⟨d, hdm, hd1, he⟩ := osh_sound _ _ _ hd
  have h0 : n - a - b - c - d = 0 := Nat.testBit_one_eq_true_iff_self_eq_zero.1 he
  exact ⟨a, ha, b, hbm, c, hcm, d, hdm, by omega⟩

theorem mk_full (W S : List ℕ) (s b n : ℕ) (h : full (mk W S) s b = true) (h1 : s ≤ n)
    (h2 : n < s + b) : ∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ W, ∃ d ∈ W, a + b + c + d = n := by
  have h3 := bit_of_mask (mk W S) s b h (n - s) (by omega)
  have e : s + (n - s) = n := by omega
  rw [e] at h3
  exact mk_sound W S n h3

theorem mask_ok : full (mk WL SL) 999999 1000 = true := by decide +kernel

theorem sorted4 (a b c d : ℕ) (ha : 2 ≤ a) (hb : 2 ≤ b) (hc : 2 ≤ c) (hd : 2 ≤ d) :
    ∃ i j k m : ℕ, 2 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      squareIndexPrime a + squareIndexPrime b + squareIndexPrime c + squareIndexPrime d =
      squareIndexPrime i + squareIndexPrime j + squareIndexPrime k + squareIndexPrime m := by
  obtain ⟨x, y, z, w, h1, h2, h3, h4, h5⟩ := OMA.R_mo_501356_R1.sort4_sum
    (fun t => squareIndexPrime (t + 1)) (a - 1) (b - 1) (c - 1) (d - 1)
    (by omega) (by omega) (by omega) (by omega)
  have e : ∀ t, 2 ≤ t → t - 1 + 1 = t := fun t ht => by omega
  simp only [e a ha, e b hb, e c hc, e d hd] at h5
  exact ⟨w + 1, z + 1, y + 1, x + 1, by omega, by omega, by omega, by omega, h5⟩

theorem final : OMA.R_mo_501356_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n h1 h2
  obtain ⟨a, ha, b, hbm, c, hcm, d, hdm, h0⟩ :=
    mk_full WL SL 999999 1000 (n - 2) mask_ok (by omega) (by omega)
  obtain ⟨a', ha', ea⟩ := good a (SL_sub a ha)
  obtain ⟨b', hb', eb⟩ := good b (SL_sub b hbm)
  obtain ⟨c', hc', ec⟩ := good c hcm
  obtain ⟨d', hd', ed⟩ := good d hdm
  obtain ⟨i, j, k, m, q1, q2, q3, q4, q5⟩ := sorted4 a' b' c' d' ha' hb' hc' hd'
  refine ⟨i, j, k, m, q1, q2, q3, q4, ?_⟩
  rw [← q5, ea, eb, ec, ed]
  omega

end OMA.P_mo_501356_R1_H1_R1_H2_R1_H1_R1_H1

theorem OMA.solution : OMA.R_mo_501356_R1_H1_R1_H2_R1_H1_R1.H1 :=
  OMA.P_mo_501356_R1_H1_R1_H2_R1_H1_R1_H1.final
