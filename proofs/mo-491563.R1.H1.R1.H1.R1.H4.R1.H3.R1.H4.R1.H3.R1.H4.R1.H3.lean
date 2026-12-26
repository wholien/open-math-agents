import OMAReductions.R_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1

-- Credit: @bigdegenenergy, @wholien
/-!
Adapted from @bigdegenenergy's packed sieve in #372183. The 4,374 consecutive
windows begin at window 50301. Each bit represents one integer. A prime
removes an index only when its Lucas product has Euler character -1.
The last prime used here is 67. The table covers primes through 163.
-/

namespace OMA.P_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3

open OMA.S_mo_491563
open scoped BigOperators

private theorem binom_id (n i : ℕ) :
    ((n : ℤ) + 2) * ((n + 2).choose (i + 1) : ℤ) +
        4 * ((i : ℤ) + 2) * ((n + 1).choose (i + 2) : ℤ) =
      (2 * (n : ℤ) + 3) * ((n + 1).choose (i + 1) : ℤ) +
        3 * ((n : ℤ) + 1) * (n.choose (i + 1) : ℤ) +
          ((i : ℤ) + 1) * ((n + 1).choose i : ℤ) := by
  by_cases hi : i ≤ n + 1
  · obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hi
    have h1n : (n + 2).choose (i + 1) = (n + 1).choose i + (n + 1).choose (i + 1) :=
      Nat.choose_succ_succ (n + 1) i
    have h2n : (n + 1).choose (i + 1) = n.choose i + n.choose (i + 1) :=
      Nat.choose_succ_succ n i
    have h3n : (n + 1) * n.choose (i + 1) = (n + 1).choose (i + 2) * (i + 2) :=
      Nat.add_one_mul_choose_eq n (i + 1)
    have h4n : n.choose i * (n + 1) = (n + 1).choose i * d := by
      have h := Nat.choose_mul_succ_eq n i
      rw [show n + 1 - i = d by omega] at h
      exact h
    have h1 : ((n + 2).choose (i + 1) : ℤ) =
        ((n + 1).choose i : ℤ) + ((n + 1).choose (i + 1) : ℤ) := by exact_mod_cast h1n
    have h2 : ((n + 1).choose (i + 1) : ℤ) = (n.choose i : ℤ) + (n.choose (i + 1) : ℤ) := by
      exact_mod_cast h2n
    have h3 : ((n : ℤ) + 1) * (n.choose (i + 1) : ℤ) =
        ((n + 1).choose (i + 2) : ℤ) * ((i : ℤ) + 2) := by exact_mod_cast h3n
    have h4 : (n.choose i : ℤ) * ((n : ℤ) + 1) = ((n + 1).choose i : ℤ) * (d : ℤ) := by
      exact_mod_cast h4n
    have h5 : (n : ℤ) + 1 = (i : ℤ) + (d : ℤ) := by exact_mod_cast hd
    linear_combination ((n : ℤ) + 2) * h1 - 4 * h3 - ((n : ℤ) + 1) * h2 +
      ((n + 1).choose i : ℤ) * h5 - h4
  · have hlt : n + 1 < i := by omega
    rw [Nat.choose_eq_zero_of_lt (show n + 2 < i + 1 by omega),
      Nat.choose_eq_zero_of_lt (show n + 1 < i + 2 by omega),
      Nat.choose_eq_zero_of_lt (show n + 1 < i + 1 by omega),
      Nat.choose_eq_zero_of_lt (show n < i + 1 by omega),
      Nat.choose_eq_zero_of_lt hlt]
    simp

private def F (n k : ℕ) : ℤ := (n.choose (2 * k) : ℤ) * ((2 * k).choose k : ℤ)

private def G (n k : ℕ) : ℤ :=
  4 * (2 * (k : ℤ) + 1) * ((n + 1).choose (2 * k + 1) : ℤ) * ((2 * k).choose k : ℤ)

private theorem term_id (n k : ℕ) :
    ((n : ℤ) + 2) * F (n + 2) (k + 1) + G n (k + 1) =
      (2 * (n : ℤ) + 3) * F (n + 1) (k + 1) + 3 * ((n : ℤ) + 1) * F n (k + 1) + G n k := by
  have hb : ((n : ℤ) + 2) * ((n + 2).choose (2 * (k + 1)) : ℤ) +
        4 * (2 * (k : ℤ) + 3) * ((n + 1).choose (2 * (k + 1) + 1) : ℤ) =
      (2 * (n : ℤ) + 3) * ((n + 1).choose (2 * (k + 1)) : ℤ) +
        3 * ((n : ℤ) + 1) * (n.choose (2 * (k + 1)) : ℤ) +
          (2 * (k : ℤ) + 2) * ((n + 1).choose (2 * k + 1) : ℤ) := by
    have h := binom_id n (2 * k + 1)
    have e1 : 2 * k + 1 + 1 = 2 * (k + 1) := by ring
    have e2 : 2 * k + 1 + 2 = 2 * (k + 1) + 1 := by ring
    rw [e1, e2] at h
    push_cast at h
    linear_combination h
  have hc : ((k : ℤ) + 1) * ((2 * (k + 1)).choose (k + 1) : ℤ) =
      2 * (2 * (k : ℤ) + 1) * ((2 * k).choose k : ℤ) := by
    have h := Nat.succ_mul_centralBinom_succ k
    simp only [Nat.centralBinom_eq_two_mul_choose] at h
    exact_mod_cast h
  simp only [F, G]
  push_cast
  linear_combination ((2 * (k + 1)).choose (k + 1) : ℤ) * hb +
    2 * ((n + 1).choose (2 * k + 1) : ℤ) * hc

private theorem telescope (n N : ℕ) :
    ((n : ℤ) + 2) * ∑ k ∈ Finset.range (N + 1), F (n + 2) k + G n N =
      (2 * (n : ℤ) + 3) * ∑ k ∈ Finset.range (N + 1), F (n + 1) k +
        3 * ((n : ℤ) + 1) * ∑ k ∈ Finset.range (N + 1), F n k := by
  induction N with
  | zero =>
    have h0 : ∀ a : ℕ, F a 0 = 1 := fun a => by simp [F]
    have hG : G n 0 = 4 * ((n : ℤ) + 1) := by simp [G]
    simp only [zero_add, Finset.sum_range_one]
    rw [h0, h0, h0, hG]
    ring
  | succ N ih =>
    rw [Finset.sum_range_succ _ (N + 1), Finset.sum_range_succ _ (N + 1),
      Finset.sum_range_succ _ (N + 1)]
    have ht := term_id n N
    linear_combination ih + ht

private theorem sum_F (n N : ℕ) (h : n / 2 + 1 ≤ N) :
    ∑ k ∈ Finset.range N, F n k = (centralTrinomial n : ℤ) := by
  unfold centralTrinomial
  simp only [F]
  push_cast
  symm
  apply Finset.sum_subset
  · intro x hx
    rw [Finset.mem_range] at hx ⊢
    omega
  · intro x _ hx
    rw [Finset.mem_range] at hx
    have hlt : n < 2 * x := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

theorem recurrence (n : ℕ) :
    (n + 2) * centralTrinomial (n + 2) =
      (2 * n + 3) * centralTrinomial (n + 1) + 3 * (n + 1) * centralTrinomial n := by
  have h := telescope n (n / 2 + 1)
  rw [sum_F (n + 2) (n / 2 + 1 + 1) (by omega), sum_F (n + 1) (n / 2 + 1 + 1) (by omega),
    sum_F n (n / 2 + 1 + 1) (by omega)] at h
  have hlt : n + 1 < 2 * (n / 2 + 1) + 1 := by omega
  have hG : G n (n / 2 + 1) = 0 := by
    unfold G
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp
  rw [hG, add_zero] at h
  exact_mod_cast h

def fastTAux : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, a, _ => a
  | fuel + 1, k, a, b =>
      fastTAux fuel (k + 1) b (((2 * k + 3) * b + 3 * (k + 1) * a) / (k + 2))

def fastT (n : ℕ) : ℕ := fastTAux n 0 1 1

private lemma fastTAux_eq (fuel k : ℕ) :
    fastTAux fuel k (centralTrinomial k) (centralTrinomial (k + 1)) =
      centralTrinomial (k + fuel) := by
  induction fuel generalizing k with
  | zero => simp [fastTAux]
  | succ fuel ih =>
    have hrec := recurrence k
    have hdiv : ((2 * k + 3) * centralTrinomial (k + 1) + 3 * (k + 1) * centralTrinomial k) /
        (k + 2) = centralTrinomial (k + 2) := by
      rw [← hrec, mul_comm, Nat.mul_div_cancel _ (by omega)]
    simp only [fastTAux, hdiv]
    rw [ih (k + 1)]
    congr 1
    omega

lemma fastT_eq (n : ℕ) : fastT n = centralTrinomial n := by
  have h := fastTAux_eq n 0
  rw [OMA.R_mo_491563_R1_H1_R1.a_0, OMA.R_mo_491563_R1_H1_R1.a_1, zero_add] at h
  exact h


def TB : ℕ := 54048749863037134790075975580540047550265032311654426131836292505724239273115866755714763687181456073012919662312368820053539090589891336320368735264942128620764430518195483707488891999693796379035467855289811769491762722583461672132239646335906902681474929601344134398713653518081258076651206619998694702199168304992909378703682970754487615072439442812215326481608110962605822268582110985856376880292477431469473640587048469965094256720650958041369139051443492845753009548438450420519466192906290777704833702367116782167519423464962569587752923294982727414075129603928859977762710428872859694812753293289589043494410064952905620082446643079439951656048756700335318639163924692983647172511381746857265024195889259078469804495037637737083270944374722871912514915538812859230401891013387125736579181874953405089384810573707056546232623569209897099229790236382840326525817806421820886341306614653336072680367463745477809614891874404159649345852807087057254238719059797644364690274364365728115265337713277790457295395923247810380484530336511145227338442365467421698447299535538424039399425248426372858823736410641971128085110004786521544775210271895544645061802739596293910533590449575770836856613419364339169369840929839776030142575145860379064367095144609205021694987585524166288204489835266041122392404136163175759846223063446618863185232237363686774528516303078267950577222360133101586705695506246870535246296578276281366412170740694304262563332594071662080766150956513202347234473076975253184352511409611880408918462907435931723499725072027166354878820238353418637759215895879329733154264598198337510208815692505651007631933417091140566097542989826622859175259960584296595709132486279793458165753432254825392921425450038683564871061334510552664047842948737842468589042132855859149918569284034526141522783024424352016662776059441693459359064747896781082804029988566699720344193563595876080015344644330060916913262513098100258339713628345736310069002231071831331171529137659797276863035294910577749961995601466598392904727290008334248370117372328796447096581147130415134518543975000159465208241809582764770507412002051185560208015136915175236920145646432631594328071910522867536963967149804856778296258188596187101123173124042132021972623571319412007700917967898824042662151255086551807241462774054168895619455788438869761567235699758491477624630358724870056192472182414531624284397435272123117358315148456034232662995157604491140163442549355219585720585166881287596350722511017889447380324330717127939854079368091388029721235785517819165728353233307345270914331341107888100849750109713558492772497215200628417035455985739359910348617034668561870423958858246272898899825946184778402778862466743214677762712983287834826037329565607189212727213052502178614676501927371719420356338312795219269859332816704260269032165306053869163174683650757221633939486961453332601608923201405233743097631656712231399706437872368362897205536341038610361972334078749533337623970763000324766832708328316737828442771496600882625374788798686601791167766134590356423247344989778924574728495371262202337056813469399165522897611224394814448633056684627108248347517311006058445811470473943765590860009288779253142078626876341018727113354431436581206423452375747100101506102317941832145108590046322587431755621442267725385775206949336362754997500959836925735079145641229945837432067020318666781758796580708961124271848913614907738307531457263188550575663362536760497190659762415078144853539698883504653576051161585483801016643401566894398783236701434313764768825760554699830650636721801542637207329264107143549996605918500427588790298344910664768857677730522827042655758218444795429542092707153649283539543480934603895340998847970567369796989167680223506379008009722554759051839143950112277285900876398797323190557955660684578688439092839406768121317870557546929371096120232511561551701661315213580332323978300432036272511956143551088415166982464963983662868937814752952499081546859822640339416778302612857443339935770501202472148036559036892783101526160065852564513047529517543428225110020529470830544689632852869373735023849912666441900766017363638143132772371856672252567639917353279693829044266069319807637460728196357219424934650732018507147037102680236033260066097681998730855767194614586376653485307966214320361318794179109361386335807563067727659945359657666138085812303999282532410240698689529756010043374271280882835807500976558545070478185483901940670663442811187073731905185732386778518875039028198443135189376764386973283593945698360055191143595524930972371425311534253491224201899127426712153133942891819435560888783755529366903440375831026157079432725782276617157652438599814522088823644595138093490806654955669277423591604981009057500409657643458845563226796059464342034658818164306766367810028297713195436918875815249414863186028303883074820903647925405648402562954913537767973290642003302585721239565768962056404638901006109114613894224920997603530809058633270723136377004643375650385059441779001651743307842603327905437338041859990381978340670384205850462189989049300012615820651675012671034260065134337001786309128509197352368423927745436115747817585576059677225169189897648211981480940435376963909380876331788754229217279222741994157142176802142370518409015471214732160104060835517036493804419327033671722915523038152939346941096478524758232356549290391081615789786641936139049095580572761396114463766059806202395221834882958866279070396413916445954068855623167996165367235397515073674770348022674448555177114918451334612560535203145816887826554604786229224115269941636590178294117181005213337196047926568073031935981182145756707299324158103037857996893313221865593113759577357881022187891313572133081137916627270419429455821927551217218782058524691536308119096908078211229813329490344928075874973646756259042691499061599207112718396534282274156578938907212584192255071285565488130785798135379647483158660055552261397982749009795093392172801428004290689482073453594011549111636946167608309808306243030041182669619539613259100420879611526563841661177942942476587436017199945253756832210760422413744107780059532021597067625433507024361714584035174290259349628529619052649683105596163224132796050313238183416520853120345755903719872238980569640052669906057814494767574369065111626185304954363979289566154524132676234587802572812593378879739788052309483381650284702140979647460153562096059781667446278386175340128141300860070265104425111517312194221065094286991878119223866220860139853629812266900706456841988911103015617912750359980132798988952828689917273213808128447307474870742873560817580018399103459659676346071131408797032124375687009345045884590060411926620364645812736177007826643115810544504507442572462550241442453663016097958943933894722738372846564648935617123135872186456847744062644959028087597872059990510785447966793512662745066805921045412515772184788086111389837835017440940794030589548853487509160302365178061227392736570067486800191446446947916733337423009148491737592581501777196087244037835689500784967709119246228458986078867558525564220025146436519181987859028203893043190706941726582998391908948642203787957547591388542573083282691861883652329881576669002640488837334736484638786839081965266489007392835688474582550419257488334867519133181007909735690143135246386020261417711202625832358472098359023314763041259002730994343210873344529454127050787924687462009216348020690999936442307004808401478740591433759026045105852886981484734897388341206260267553439930669370224312357404782576914276867680387755071478459605208144906549053996180927267563039161788878648023729544123171536960495481507528583968113505222996178747711942418691433392390191628348645979265306030664617039203677562351003351244043219263933864054976193330341000198665054322834628315488644193011101942753009065384824942642614396333386647872510729106335029115666835207021875452165258148931373480571579615150344980548915812068710596741919648091859930247451852966657654581405029065384424499030282193120872277035003219614579340084866847499131892775982923584450392192096720062724907116588832187676334346380526637769830727281545519600173080346740589519435696705824800312747776663673224745026520349123451881040618923203447216610783713733247682280597162226180345551801169396269832094379581868372028483786032464000936464707591832961044241799903475511741444976862203900144851959129478536601772724103301263136085226870094162779194845502285185860327044447410595109428402215964636815433664345469949471226298937827485450004238339621004045467766019950372606246290854717790553151238294217283507174980640766401817225753443098120860094766924446780511567094699155113869454840834459736040690572248353367720913411204062974337180172751996113000513134212623051789269133460818192462148421840663099714004675874210663554684363783773422425873703653953820970242745098927449801231569350818731652880238709640016840735817937789898005290141411510214384700667810519393290597872343846793411178728937436488844297300830107054626457029657138302666968049102328702549759696055245720663783586403638613510433722120480965914533210226162888626273110885150282465830569421765149235340515034084019324791241408562503393967440603511070662125321090525496006267840804888671891373075939017659778987122706837226875822909488342408652411831945387914420828692626292353212826249538579316864260562479276681086498786873592400696278577767081580379687567748632463196066185070199286365068839603421041092916972011552088606488321157210841677426797407290477388726108418865226303998860634497405085796730299693018001097958890704100123561153744325806022730961936161019595367730175637146140600241590550957483279816534522951030486925342635087943599709430480815213793551765442203359510611858400184345417959729442941845955149996597495369102199693616615631494234085233760224878411448225194396341182240664416262110734987690921813658862305331187036894876274166073377289095675254031739246070261968509964816672083464963116969857298385397137426962750336458644304844890178136111495278019810069774653085327535536289102597169516407608240413776745092012605141486681805151595164053792793480586590582458705631558944567602157793450419407506798650348392299280444609063244560247454875313565058952429658918388417972449634513731522311041267661565710924539105889053492100906569889148641017784324480528225822662565514502030856912834318726218002882021244956717987376474343907011019502349172103050708107958947880607247132882538867048589176469667478633024406856207552430480221640527907888036505213519183842128456385837535915466610665286441473587734083720384391718893878110914811243301788823176231510658905054842773672055123313783419440243908492629067201651574210377801757355308894616083839830536510015589730842057261335216670386920315302237029474717087484875073142113826092946319897876572388315902281506829682164691886374664706981470800434781652251217414724961387898312211946077653321323890357904156072692332769445815384789295784066830856493822093872327638580933601280857170353324955519801432145981274380126558819444373392661845594085233162432082291138945688829128009267746181036137362662418487920535709931535417102464505423381726393617235220261581941598490310083045025882889865930126260602709218993861430568675329490040965973239780953212164157069488292014927004159853731389279013587078308308862558931676796799240854258666529162089413069042233559764260042420915201685314969866007126341335717019189418504954146384987549411220357421967685644416491819393229783312551829111907464862350036998005222769966679973112517360697612584438362222082815079162074743950819523956504809214475470912608326015368348457062703061606319734903488940819292602553167714495620029817010299193222719496204993742302855446675342048773798951790526326889868696084889944800397683952404217251697990753260601047372666146709789954228003052529908708009624328612996379310853480346323411208806047481213907646925446802221600279245715450269284888074967075306104615272169136705570214720946194055651168319872423442580242506741459321749515210468932124439082605350828307094233232790067877874685393971473266230864946399187354648501310791107690076973292220728613530144229898195078121115851906126690384466096522252196016703975804412335063887878195857595763925501473537878984728843731682039652422438387843844538691607941798417632009384699795545415882387944604600127923751424794108848910733286354184631756443889197368921952708933823548371650696951212971129672136709247592610455832549035677585961400487791933772515644350251350291754274085623073446380609863277051119908632721293947028717885926210941084632846200217238590871691352692899020185224382787995308821536543023944161779627917453872913552512736322125825

def tb (d : ℕ) : ℕ := (TB >>> (256 * d)) &&& (2 ^ 256 - 1)

def dpR (p : ℕ) : ℕ → ℕ → ℕ → ℕ :=
  fun f => Nat.rec (fun _ a => a)
    (fun _ ih m a => cond (Nat.beq m 0) a (ih (m / p) (a * (tb (m % p) % p) % p))) f

private lemma tb_all : (List.range 164).all (fun d => tb d == fastT d) = true := by
  decide +kernel

lemma tb_eq (d : ℕ) (hd : d < 164) : tb d = centralTrinomial d := by
  have hall := List.all_eq_true.mp tb_all d (List.mem_range.mpr hd)
  rw [beq_iff_eq] at hall
  rw [hall, fastT_eq]

lemma dpR_mod (p : ℕ) (hp2 : 2 ≤ p) (hp83 : p ≤ 163) (f : ℕ) :
    ∀ m a : ℕ, m < p ^ f →
      dpR p f m a % p = (a * ((Nat.digits p m).map centralTrinomial).prod) % p := by
  induction f with
  | zero =>
    intro m a hm
    have hm0 : m = 0 := by simp at hm; omega
    subst hm0
    simp [dpR]
  | succ f ih =>
    intro m a hm
    show (cond (Nat.beq m 0) a (dpR p f (m / p) (a * (tb (m % p) % p) % p))) % p = _
    by_cases hm0 : m = 0
    · subst hm0
      simp
    · have hb : Nat.beq m 0 = false := by
        cases h : Nat.beq m 0
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hm0
      rw [hb, cond_false]
      have hlt_p : m % p < p := Nat.mod_lt m (by omega)
      have hts : tb (m % p) = centralTrinomial (m % p) := tb_eq (m % p) (by omega)
      have hdiv_lt : m / p < p ^ f := by
        have hmul : p * (m / p) ≤ m := Nat.mul_div_le m p
        have hpow : p ^ (f + 1) = p * p ^ f := by rw [pow_succ, mul_comm]
        rw [hpow] at hm
        exact Nat.lt_of_mul_lt_mul_left (lt_of_le_of_lt hmul hm)
      rw [ih (m / p) _ hdiv_lt, hts, Nat.digits_eq_cons_digits_div (by omega) hm0,
        List.map_cons, List.prod_cons]
      generalize centralTrinomial (m % p) = c
      generalize ((Nat.digits p (m / p)).map centralTrinomial).prod = P
      show Nat.ModEq p _ _
      calc a * (c % p) % p * P ≡ a * (c % p) * P [MOD p] := (Nat.mod_modEq _ p).mul_right _
        _ ≡ a * c * P [MOD p] := ((Nat.mod_modEq c p).mul_left a).mul_right P
        _ = a * (c * P) := by ring

/-- The Lucas digit product of `n` in base `p`. -/
def lp (p n : ℕ) : ℕ := ((Nat.digits p n).map centralTrinomial).prod

private lemma lp_zero (p : ℕ) : lp p 0 = 1 := by simp [lp]

private lemma lp_step {p : ℕ} (hp : 2 ≤ p) (m : ℕ) :
    lp p m = centralTrinomial (m % p) * lp p (m / p) := by
  by_cases h : m = 0
  · subst h
    simp [lp, OMA.R_mo_491563_R1_H1_R1.a_0]
  · unfold lp
    rw [Nat.digits_eq_cons_digits_div (by omega) h, List.map_cons, List.prod_cons]

private lemma lp_split {p : ℕ} (hp : 2 ≤ p) (q k : ℕ) :
    ∀ r : ℕ, r < p ^ k → lp p (q * p ^ k + r) = lp p q * lp p r := by
  induction k with
  | zero =>
    intro r hr
    have h0 : r = 0 := by simpa using hr
    subst h0
    simp [lp_zero]
  | succ k ih =>
    intro r hr
    have hp0 : 0 < p := by omega
    have e : q * p ^ (k + 1) + r = p * (q * p ^ k) + r := by ring
    have h1 : (q * p ^ (k + 1) + r) % p = r % p := by rw [e, Nat.mul_add_mod]
    have h2 : (q * p ^ (k + 1) + r) / p = q * p ^ k + r / p := by
      rw [e, Nat.mul_add_div hp0]
    have h3 : r / p < p ^ k := by
      apply Nat.div_lt_of_lt_mul
      rw [pow_succ, mul_comm] at hr
      exact hr
    rw [lp_step hp (q * p ^ (k + 1) + r), h1, h2, ih _ h3, lp_step hp r]
    ring

/-- Euler power of the digit product. -/
def eu (p n : ℕ) : ZMod p := (lp p n : ZMod p) ^ (p / 2)

private lemma eu_split {p : ℕ} (hp : 2 ≤ p) (q k r : ℕ) (hr : r < p ^ k) :
    eu p (q * p ^ k + r) = eu p q * eu p r := by
  unfold eu
  rw [lp_split hp q k r hr, Nat.cast_mul, mul_pow]

def ev (p m : ℕ) : ℕ := (dpR p 17 m 1) ^ (p / 2) % p

private lemma ev_cast {p m : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 163) (hm : m < p ^ 17) :
    ((ev p m : ℕ) : ZMod p) = eu p m := by
  have h := dpR_mod p hp hp' 17 m 1 hm
  rw [one_mul] at h
  have hc : ((dpR p 17 m 1 : ℕ) : ZMod p) = (lp p m : ZMod p) :=
    (ZMod.natCast_eq_natCast_iff' _ _ p).mpr h
  unfold ev eu
  rw [ZMod.natCast_mod, Nat.cast_pow, hc]

/-- `true` stands for the character value `-1` and `false` for `1`. -/
def sg (p : ℕ) (s : Bool) : ZMod p := cond s (-1) 1

def pick (p e : ℕ) (s : Bool) (t : Bool → ℕ) : ℕ :=
  cond (Nat.beq e 1) (t s) (cond (Nat.beq e (p - 1)) (t (!s)) 0)

private lemma pick_sound {p m : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 163) (hm : m < p ^ 17)
    (s : Bool) (t : Bool → ℕ) (j : ℕ) (h : (pick p (ev p m) s t).testBit j = true) :
    ∃ s' : Bool, (t s').testBit j = true ∧ eu p m * sg p s' = sg p s := by
  have hc := ev_cast hp hp' hm
  unfold pick at h
  cases h1 : Nat.beq (ev p m) 1 with
  | true =>
    rw [h1, cond_true] at h
    refine ⟨s, h, ?_⟩
    rw [← hc, Nat.eq_of_beq_eq_true h1]
    simp
  | false =>
    rw [h1, cond_false] at h
    cases h2 : Nat.beq (ev p m) (p - 1) with
    | true =>
      rw [h2, cond_true] at h
      refine ⟨!s, h, ?_⟩
      rw [← hc, Nat.eq_of_beq_eq_true h2, Nat.cast_sub (by omega)]
      cases s <;> simp [sg]
    | false =>
      rw [h2, cond_false] at h
      simp at h

/-- Bit `i < p ^ k` of `tab p k s` is set if the character at `i` is the one of `s`. -/
def tab (p k : ℕ) : Bool → ℕ :=
  Nat.rec (fun s => cond s 0 1)
    (fun k ih s => Nat.rec 0
      (fun d acc => acc ||| (pick p (ev p d) s ih <<< (d * Nat.pow p k))) p) k

private lemma tab_sound {p : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 163) (k : ℕ) :
    ∀ (s : Bool) (i : ℕ), (tab p k s).testBit i = true → i < p ^ k ∧ eu p i = sg p s := by
  induction k with
  | zero =>
    intro s i h
    cases s with
    | true =>
      have h' : (0 : ℕ).testBit i = true := h
      simp at h'
    | false =>
      have h' : (1 : ℕ).testBit i = true := h
      have hi : i = 0 := by
        by_contra hne
        have := Nat.testBit_eq_false_of_lt (Nat.one_lt_two_pow hne)
        rw [this] at h'
        exact absurd h' (by decide)
      subst hi
      simp [eu, lp_zero, sg]
  | succ k ih =>
    intro s i h
    have key : ∀ D : ℕ, D ≤ p →
        (Nat.rec (motive := fun _ => ℕ) 0
          (fun d acc => acc ||| (pick p (ev p d) s (tab p k) <<< (d * Nat.pow p k))) D).testBit i
            = true →
        ∃ d, d < p ∧ d * p ^ k ≤ i ∧
          (pick p (ev p d) s (tab p k)).testBit (i - d * p ^ k) = true := by
      intro D
      induction D with
      | zero =>
        intro _ h0
        have h0' : (0 : ℕ).testBit i = true := h0
        simp at h0'
      | succ D iD =>
        intro hD h0
        have h1 := h0
        change Nat.testBit ((Nat.rec (motive := fun _ => ℕ) 0
          (fun d acc => acc ||| (pick p (ev p d) s (tab p k) <<< (d * Nat.pow p k))) D : ℕ) |||
            (pick p (ev p D) s (tab p k) <<< (D * p ^ k))) i = true at h1
        rw [Nat.testBit_or, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · exact iD (by omega) h1
        · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h1
          exact ⟨D, by omega, h1.1, h1.2⟩
    obtain ⟨d, hd, hle, hb⟩ := key p le_rfl h
    have hd17 : d < p ^ 17 := lt_of_lt_of_le hd (Nat.le_self_pow (by norm_num) p)
    obtain ⟨s', hs', he⟩ := pick_sound hp hp' hd17 s (tab p k) _ hb
    obtain ⟨hj, hej⟩ := ih s' _ hs'
    have hi : i = d * p ^ k + (i - d * p ^ k) := by omega
    constructor
    · have h1 : (d + 1) * p ^ k ≤ p * p ^ k := Nat.mul_le_mul_right _ hd
      rw [pow_succ, mul_comm (p ^ k) p]
      rw [add_mul, one_mul] at h1
      omega
    · rw [hi, eu_split hp d k _ hj, hej, he]

/-- Bit `j` is set only if the character at `b + j` is `-1`. -/
def win (p k b : ℕ) : ℕ :=
  (pick p (ev p (b / Nat.pow p k)) true (tab p k) >>> (b % Nat.pow p k)) |||
    (pick p (ev p (b / Nat.pow p k + 1)) true (tab p k) <<< (Nat.pow p k - b % Nat.pow p k))

private lemma win_sound {p k b j : ℕ} (hp : 2 ≤ p) (hp' : p ≤ 163) (hb : b + 1 < p ^ 17)
    (h : (win p k b).testBit j = true) : eu p (b + j) = -1 := by
  have hw : 0 < p ^ k := Nat.pow_pos (by omega)
  have hq : b / p ^ k ≤ b := Nat.div_le_self _ _
  have hdm : b / p ^ k * p ^ k + b % p ^ k = b := Nat.div_add_mod' _ _
  have hlt : b % p ^ k < p ^ k := Nat.mod_lt _ hw
  unfold win at h
  change ((pick p (ev p (b / p ^ k)) true (tab p k) >>> (b % p ^ k)) |||
    (pick p (ev p (b / p ^ k + 1)) true (tab p k) <<< (p ^ k - b % p ^ k))).testBit j = true at h
  rw [Nat.testBit_or, Bool.or_eq_true] at h
  rcases h with h | h
  · rw [Nat.testBit_shiftRight] at h
    obtain ⟨s', hs', he⟩ := pick_sound hp hp' (by omega) true (tab p k) _ h
    obtain ⟨hj, hej⟩ := tab_sound hp hp' k s' _ hs'
    have hi : b + j = b / p ^ k * p ^ k + (b % p ^ k + j) := by omega
    rw [hi, eu_split hp _ k _ hj, hej, he]
    rfl
  · rw [Nat.testBit_shiftLeft, Bool.and_eq_true, decide_eq_true_eq] at h
    obtain ⟨h1, h2⟩ := h
    obtain ⟨s', hs', he⟩ := pick_sound hp hp' (by omega) true (tab p k) _ h2
    obtain ⟨hj, hej⟩ := tab_sound hp hp' k s' _ hs'
    have hi : b + j = (b / p ^ k + 1) * p ^ k + (j - (p ^ k - b % p ^ k)) := by
      rw [add_mul, one_mul]
      omega
    rw [hi, eu_split hp _ k _ hj, hej, he]
    rfl

/-- Remove from the packed set `A` the indices that fail at the listed primes. -/
def kill (b : ℕ) (l : List (ℕ × ℕ)) : ℕ → Bool :=
  List.rec (fun A => Nat.beq A 0)
    (fun pk _ ih A => cond (Nat.beq A 0) true (ih (A ^^^ (A &&& win pk.1 pk.2 b)))) l

private lemma kill_sound (b j : ℕ) (l : List (ℕ × ℕ))
    (hl : ∀ pk ∈ l, 2 ≤ pk.1 ∧ pk.1 ≤ 163 ∧ b + 1 < pk.1 ^ 17) :
    ∀ A : ℕ, kill b l A = true → A.testBit j = true → ∃ pk ∈ l, eu pk.1 (b + j) = -1 := by
  induction l with
  | nil =>
    intro A h hA
    have h0 : A = 0 := Nat.eq_of_beq_eq_true h
    subst h0
    simp at hA
  | cons pk l ih =>
    intro A h hA
    have h' : cond (Nat.beq A 0) true (kill b l (A ^^^ (A &&& win pk.1 pk.2 b))) = true := h
    cases h0 : Nat.beq A 0 with
    | true =>
      have h1 : A = 0 := Nat.eq_of_beq_eq_true h0
      subst h1
      simp at hA
    | false =>
      rw [h0, cond_false] at h'
      cases hw : (win pk.1 pk.2 b).testBit j with
      | true =>
        obtain ⟨h1, h2, h3⟩ := hl pk List.mem_cons_self
        exact ⟨pk, List.mem_cons_self, win_sound h1 h2 h3 hw⟩
      | false =>
        have hA' : (A ^^^ (A &&& win pk.1 pk.2 b)).testBit j = true := by
          rw [Nat.testBit_xor, Nat.testBit_and, hw, hA]
          rfl
        obtain ⟨x, hx, he⟩ := ih (fun x hx => hl x (List.mem_cons_of_mem _ hx)) _ h' hA'
        exact ⟨x, List.mem_cons_of_mem _ hx, he⟩

/-- The sieve primes, with the digit length of the tables. -/
def sieve : List (ℕ × ℕ) :=
  [(5, 6), (7, 5), (11, 4), (13, 4), (19, 3), (23, 3), (17, 4), (29, 3), (31, 3), (83, 2), (89, 2), (97, 2), (101, 2), (103, 2), (107, 2), (109, 2), (113, 2), (127, 2), (131, 2), (137, 2), (139, 2), (157, 2), (163, 2), (37, 3), (41, 3), (43, 3), (47, 3), (53, 3), (59, 3), (61, 3), (67, 3)]

private lemma sieve_spec :
    ∀ pk ∈ sieve, pk.1.Prime ∧ 5 ≤ pk.1 ∧ pk.1 ≤ 163 ∧ pk.1 % 2 = 1 := by
  decide +kernel

private lemma not_sq_of_eu {p n : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (hodd : p % 2 = 1)
    (h : eu p n = -1) : ∀ x : ZMod p, x ^ 2 ≠ (lp p n : ZMod p) := by
  let _ : Fact p.Prime := ⟨hp⟩
  let _ : Fact (2 < p) := ⟨by omega⟩
  intro x hx
  have h2 : 2 * (p / 2) = p - 1 := by omega
  unfold eu at h
  rw [← hx, ← pow_mul, h2] at h
  by_cases hx0 : x = 0
  · subst hx0
    rw [zero_pow (by omega)] at h
    exact absurd h.symm (neg_ne_zero.mpr one_ne_zero)
  · rw [ZMod.pow_card_sub_one_eq_one hx0] at h
    exact ZMod.neg_one_ne_one h.symm

/-- All integers of a window of `3 ^ 8` integers. -/
def MASK : ℕ := 2 ^ 6561 - 1

private lemma mask_mem (j : ℕ) (hj : j < 6561) : MASK.testBit j = true := by
  unfold MASK
  rw [Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hj

def chk (lo len : ℕ) : Bool :=
  Nat.rec true (fun i acc => kill (6561 * (lo + i)) sieve MASK && acc) len

private lemma chk_sound (lo len : ℕ) (h : chk lo len = true) :
    ∀ i, i < len → kill (6561 * (lo + i)) sieve MASK = true := by
  induction len with
  | zero => intro i hi; omega
  | succ len ih =>
    have h' : (kill (6561 * (lo + len)) sieve MASK && chk lo len) = true := h
    rw [Bool.and_eq_true] at h'
    intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | hi
    · exact ih h'.2 i hi
    · subst hi
      exact h'.1

set_option maxHeartbeats 0 in
private theorem c_0 : chk 50301 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_1 : chk 50355 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_2 : chk 50409 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_3 : chk 50463 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_4 : chk 50517 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_5 : chk 50571 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_6 : chk 50625 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_7 : chk 50679 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_8 : chk 50733 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_9 : chk 50787 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_10 : chk 50841 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_11 : chk 50895 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_12 : chk 50949 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_13 : chk 51003 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_14 : chk 51057 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_15 : chk 51111 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_16 : chk 51165 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_17 : chk 51219 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_18 : chk 51273 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_19 : chk 51327 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_20 : chk 51381 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_21 : chk 51435 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_22 : chk 51489 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_23 : chk 51543 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_24 : chk 51597 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_25 : chk 51651 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_26 : chk 51705 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_27 : chk 51759 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_28 : chk 51813 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_29 : chk 51867 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_30 : chk 51921 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_31 : chk 51975 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_32 : chk 52029 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_33 : chk 52083 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_34 : chk 52137 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_35 : chk 52191 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_36 : chk 52245 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_37 : chk 52299 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_38 : chk 52353 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_39 : chk 52407 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_40 : chk 52461 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_41 : chk 52515 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_42 : chk 52569 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_43 : chk 52623 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_44 : chk 52677 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_45 : chk 52731 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_46 : chk 52785 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_47 : chk 52839 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_48 : chk 52893 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_49 : chk 52947 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_50 : chk 53001 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_51 : chk 53055 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_52 : chk 53109 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_53 : chk 53163 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_54 : chk 53217 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_55 : chk 53271 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_56 : chk 53325 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_57 : chk 53379 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_58 : chk 53433 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_59 : chk 53487 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_60 : chk 53541 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_61 : chk 53595 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_62 : chk 53649 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_63 : chk 53703 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_64 : chk 53757 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_65 : chk 53811 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_66 : chk 53865 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_67 : chk 53919 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_68 : chk 53973 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_69 : chk 54027 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_70 : chk 54081 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_71 : chk 54135 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_72 : chk 54189 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_73 : chk 54243 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_74 : chk 54297 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_75 : chk 54351 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_76 : chk 54405 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_77 : chk 54459 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_78 : chk 54513 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_79 : chk 54567 54 = true := by decide +kernel

set_option maxHeartbeats 0 in
private theorem c_80 : chk 54621 54 = true := by decide +kernel

private lemma all_windows (t : ℕ) (hlo : 50301 ≤ t) (hhi : t < 54675) :
    kill (6561 * t) sieve MASK = true := by
  obtain ⟨c, hc⟩ : ∃ c, c = (t - 50301) / 54 := ⟨_, rfl⟩
  have hc' : c < 81 := by omega
  have ht : t = (50301 + 54 * c) + (t - 50301) % 54 := by omega
  have hr : (t - 50301) % 54 < 54 := by omega
  rw [ht]
  refine chk_sound (50301 + 54 * c) 54 ?_ _ hr
  clear ht hr hc
  interval_cases c
  · exact c_0
  · exact c_1
  · exact c_2
  · exact c_3
  · exact c_4
  · exact c_5
  · exact c_6
  · exact c_7
  · exact c_8
  · exact c_9
  · exact c_10
  · exact c_11
  · exact c_12
  · exact c_13
  · exact c_14
  · exact c_15
  · exact c_16
  · exact c_17
  · exact c_18
  · exact c_19
  · exact c_20
  · exact c_21
  · exact c_22
  · exact c_23
  · exact c_24
  · exact c_25
  · exact c_26
  · exact c_27
  · exact c_28
  · exact c_29
  · exact c_30
  · exact c_31
  · exact c_32
  · exact c_33
  · exact c_34
  · exact c_35
  · exact c_36
  · exact c_37
  · exact c_38
  · exact c_39
  · exact c_40
  · exact c_41
  · exact c_42
  · exact c_43
  · exact c_44
  · exact c_45
  · exact c_46
  · exact c_47
  · exact c_48
  · exact c_49
  · exact c_50
  · exact c_51
  · exact c_52
  · exact c_53
  · exact c_54
  · exact c_55
  · exact c_56
  · exact c_57
  · exact c_58
  · exact c_59
  · exact c_60
  · exact c_61
  · exact c_62
  · exact c_63
  · exact c_64
  · exact c_65
  · exact c_66
  · exact c_67
  · exact c_68
  · exact c_69
  · exact c_70
  · exact c_71
  · exact c_72
  · exact c_73
  · exact c_74
  · exact c_75
  · exact c_76
  · exact c_77
  · exact c_78
  · exact c_79
  · exact c_80

end OMA.P_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3

open OMA.P_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1_H3 in
theorem OMA.solution : OMA.R_mo_491563_R1_H1_R1_H1_R1_H4_R1_H3_R1_H4_R1_H3_R1_H4_R1.H3 := by
  intro n hlo hhi
  have hlo' : 330024861 ≤ n := by omega
  have hhi' : n < 358722675 := by omega
  have hk := all_windows (n / 6561) (by omega) (by omega)
  have hdec : 6561 * (n / 6561) + n % 6561 = n := Nat.div_add_mod n 6561
  have hbig : ∀ pk ∈ sieve, 2 ≤ pk.1 ∧ pk.1 ≤ 163 ∧ 6561 * (n / 6561) + 1 < pk.1 ^ 17 := by
    intro pk hpk
    obtain ⟨_, h5, hpm, _⟩ := sieve_spec pk hpk
    refine ⟨by omega, hpm, ?_⟩
    have h1 : (5 : ℕ) ^ 17 ≤ pk.1 ^ 17 := Nat.pow_le_pow_left h5 17
    have h3 : 358722675 + 1 < 5 ^ 17 := by norm_num
    omega
  obtain ⟨pk, hpk, he⟩ := kill_sound _ (n % 6561) sieve hbig MASK hk
    (mask_mem _ (Nat.mod_lt _ (by norm_num)))
  obtain ⟨hp, h5, hpm, hodd⟩ := sieve_spec pk hpk
  rw [hdec] at he
  exact ⟨pk.1, hp, by omega, not_sq_of_eu hp h5 hodd he⟩
