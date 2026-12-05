import OMAReductions.R_oeis_a366274_R1_H2_R1

/-!
# Proof of `OMA.R_oeis_a366274_R1_H2_R1.H2`

Proves `∀ x : ℕ, 599 ≤ x → x < 178482302 → (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log x * (1 + 3 / (2 * Real.log x))`.

## Method
1. **Rational upper log bound & interval bridge (`log_atanh_upper`, `log_upper_bound`,
   `upper_interval_bound`):** Using `Real.log_two_lt_d9` and the elementary derivative-proved
   atanh upper bound `Real.log ((1 + z) / (1 - z)) ≤ 2 * z + 2 * z ^ 3 / (3 * (1 - z ^ 2))`
   for `z = (b - 2^k) / (b + 2^k) ∈ [0, 1/3)`, we obtain a rational `U(b) = P / Q ≥ Real.log b`.
   By monotonicity of `Nat.primeCounting` and `Real.log`, the pure `ℕ` inequality
   `2 * c * P^2 ≤ a * Q * (2 * P + 3 * Q)` with `Nat.primeCounting b ≤ c` certifies the claim
   on the entire inclusive interval `[a, b]`.
2. **Certified prime table (`pPacked`):** Bit-packed first `1586` primes (`2 .. 13367`,
   `13367^2 > 178520064`), verified via short-circuiting `trialDivLoop` (`checkPrimes1586_true`).
3. **Segmented bit-packed odd-prime sieve + `O(log L)` binary-folding popcount (`sieveSegment`,
   `popFold`, `popSlice`):** Covers `[4097, 178520064]` across `22` independent
   segments (`SEG_BITS = 4194304`) with exact inclusive prime counts across `690`
   dyadic slices, plus `[599, 4096]` (`49` small intervals including tight boundary validations at
   `x = 599` and `x = 661`, `π(661) = 121`).

## Attribution
- Reduction `oeis-a366274.R1.H2.R1` by `@irreg` (Left to Solve `r/11284`, Rosser & Schoenfeld 1962).
- Lean formalization and kernel-checked segmented sieve + binary-folding popcount by `@bdolan02`
  (`Antigravity / Gemini`).
-/

namespace OMA.P_oeis_a366274_R1_H2_R1_H2

/- ### Part 1: Bit-Packed Certified Table of the First `1586` Primes -/

private def pPacked : ℕ := 1764942656471640768962937117394746445142884560256193399617809086511532846114229213889699471171505523018900120869904343034724105164306319643503439215954325829973632564301376424837285280242560067395145607657895031290314036179095307764487209160148101723835245726963025838315993133732787666296465737988318761979080506697187642994888740145619623710798942584273332704432131807702259190733979855260790868921585077926123945328998003670667094548366825364301873136635967883101486166232424784018057405063221921262192178466239968269378234524226434427874517367509520078747257131551467002633671856923020478743210992233419815825365803298375279404464427690565589277763142874117815658554143225903526947116393777230474101277981522421811314570199255201420612694649034004795330452861893131373766793864078401172127975984980106952986653417800851753961467972629213740103724785383212793970060576505905452106812655810945338526484177967890158544566864454115391540139458353124023158507872917404463570216358378924305952978235070302294998672168568532983931953174093290450745957080379767228625477232467930822161008506615311593904789613516995415898219914960983206691328058327072218484581850736309879833044803026039482378874109937333843170140399613688338210173578701788193841261921561259407976339367596180185682993590559553030593759762874582783049545920312460236346490196614696707790417609599518166782920025898742014011371981730916372792275853457939200328178399719279204744033877947650818348863302111949813553250494832042967788540127877784665095381596809682349264678174934469150287857977463312347076935633258151677567888301812590046582048831463391983743982882222912618483720202995697219806566763464741247564472498340676658838435953751678942521036488412636638903707812272595792182364409641816345721086752787042489890637044930282858119492758306077166408606494664683723532760313567064964315281759726752200617698250353194589495923523431262566306195538609940943665240451585224269974268868872933315930248225205112807204724206739824590966869168184959097573819393620548244539862613742510916444049322474518990791627886259385259653874193861985636110966062534758489329485424320865582012662680447777930363748848149688259683920662055765311215694872315263572415330224123335201127685236546649698844881499172269528306667597454291679233452730484784910117504878508447767756830732095071971580497859205620810263195765719286283111896904937980080084567572648907008922821250691969600942095539682468783789932935208457573768725216714837658586857102009276642908851881959283734665849456011475069110934126818020603082405216512202409629595914610721038546217628089125856519872553225071227587656537454086301033422644087307972092380075647288004008364364576522976879037254599260503958111012783551207150246470352139939870188319201990194420151482635700998789510651653610714566538680787425991382568653927723227832449147276958968591372775088957219900737584947962479613324698291076374556553413257664219474990013337573286799475047836790228216555570181645363950229332653754827755275577542441809124390828421280236742095999923622398920561714929965911836390195070354635401489066497659252988298946187505646833524070230581894138498122288346447799052460326519931811394819776308117759719141574244159496486312414902104684086254432743536319959583148716641870997121148323530281991392730727329201248944981833107976768588835209453507558165603896767932303042646189544931845821003991732294611003090668515446185132949780772198136950785671511898778840609203446231467051065896398936120178316992826286832898416603386285615870252839377335178008268716971529254806713493394352354191425837100209403452167522696148557071578422586831360814058684551433910299950030000220573818158238253996619147028907831699846078250387323769813781359861058605693763399138640409078198990243413042962499204699046388858763340909867531737384550060860757467166160832068837787411199463679633754476507231610340808668462827329150528552844503883028486668258256720320627858499089297140980131748125589517399975284139434783682979983429048486816920662748530673351150452083371295224947262756726205772812271042304974242354934321577215676271907863088233124758889275825527012469530223249286283650999462605570007743662024066951319709059287047786478122888082220424376293926636289095197614682870370517008576600113206497461587298044794008142073385425915900162031147838122443149731884638782530302852627812967391267011390808930882289631035066254827299107776016400910184760999986652036540044943164772347503495307644323800002458647136379323117781089321368726237482826312051391881427171166798257983540923758180562375560440079655868832380437361374477889741454674197791808718782923398273989087062206394816559764851676175485887766721476286468820139259552384342938086960155163795333980418645886249456049144047306402134203076897685356958971800457102184068342738416196265825297451170142316546301990308911865771222602060378232620400913197258535798173757995378086185612755091889282610926814487885785589711857330726493495857577993264323386049814107541391202382924092199613023562471270582583152737366015909067521757342960298873888606630815803729250172145451194774832757328965031456559056639767826213824171803683839031400484880622036973126890713644346160248364075217697101572532422148401505801828620891380013898787563995167446634428103423573629216688917555881255951867695027137231988145006668008045240338113806792192528119674371388242073119447746918132993378262143622340054872753975231801945407760933775529338353751560709686972725888361770377268578166285293827158246203332123843788035235270337092385929068637939327066833830600915271385627906349436438483270063327692328560472929003555469493978134020847057140042338750471009716050447648718452404038816353985439225837804612519481992188130091033388750201089973996534634551948912715071003901054755021809685220328193060684503212781229262540923574923654926693470760443635538616462952746329739278331066944959488079094529103213516785133301396775166369423694203577076045707095188073898158788785812245604753642779457398906848977423702927830440107959857082610492417258627250525039748311420819700798640762778507560829151717044196944944258522504430744944260250199000212926094960970581207219662864500232187516444284624536356309657089927245659885897892572655181715035991106965198642063828819188222858057895794308963240848195484617483615623175054950383659845828654982288171116237969891534061024922946063851776241117755721483467679713398377765300499374611382566698332602672713816628173340878755520191437553427766107583165948212325287768564360750988933472406664855185383108215888763685474748220509003288094366260835489417285423143925942302743547356410246149099338061445991745666895457643409118573800459126011402571159199981163137151499305781120763578088020890057582436619634221523697098429507256312811557959234420612824780634167959268360038870150074009198936946138632813886167666082040205035148312095063324195110201225677794865282622890193243675095954223601533526235978955485166453749510082092271069011730839214549840962195466897141053574011600112154872945107125717749226620113012434405282434829764685911768682606812575968688032610498795046485471392923313001937185329616829542284605027137418193655589577133165788523885028827579366053453339812510454432680379385684397923439293996988952271797686228811434708192040453196628152144074217355113059088134046777759732322206468200195943317342740208439164282748549413790082012271152496738786094528427635233991807421225798950519110215684475640901280273790018650569428770465709583254827807566517384692094902893313883073604381828744580671038038633199972705893218602631984126623028579991810565052601393355978376025550815234

private def getP (i : ℕ) : ℕ := (pPacked >>> (i <<< 4)) &&& 65535

private def allRange (P : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, lo, hi => if lo < hi then P lo else true
  | fuel + 1, lo, hi =>
      if hi ≤ lo then true
      else if lo + 1 = hi then P lo
      else
        let mid := (lo + hi) / 2
        allRange P fuel lo mid && allRange P fuel mid hi

private lemma allRange_spec (P : ℕ → Bool) :
    ∀ fuel lo hi, hi - lo ≤ 2 ^ fuel → allRange P fuel lo hi = true →
      ∀ i, lo ≤ i → i < hi → P i = true := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi hle htrue i h1 h2
    unfold allRange at htrue
    have hlt : lo < hi := by omega
    rw [if_pos hlt] at htrue
    have hi_eq : i = lo := by omega
    rwa [hi_eq]
  | succ fuel ih =>
    intro lo hi hle htrue i h1 h2
    unfold allRange at htrue
    split_ifs at htrue with h_empty h_single
    · omega
    · have hi_eq : i = lo := by omega
      rwa [hi_eq]
    · dsimp only at htrue
      rw [Bool.and_eq_true] at htrue
      set mid := (lo + hi) / 2
      rw [pow_succ'] at hle
      by_cases him : i < mid
      · exact ih lo mid (by omega) htrue.1 i h1 him
      · exact ih mid hi (by omega) htrue.2 i (by omega) h2

private def trialDivLoop (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, d =>
      if d * d > n then true
      else if n % d == 0 then false
      else trialDivLoop n fuel (d + 2)

private lemma trialDivLoop_iff (n : ℕ) :
    ∀ fuel d,
      (trialDivLoop n fuel d = true ↔
        ∀ k < fuel, (d + 2 * k) * (d + 2 * k) ≤ n → ¬ (d + 2 * k) ∣ n) := by
  intro fuel
  induction fuel with
  | zero => intro d; simp [trialDivLoop]
  | succ fuel ih =>
    intro d
    unfold trialDivLoop
    by_cases hgt : d * d > n
    · rw [if_pos hgt]
      simp only [true_iff]
      intro k _ hle
      have : d * d ≤ (d + 2 * k) * (d + 2 * k) := Nat.mul_le_mul (by omega) (by omega)
      omega
    · rw [if_neg hgt]
      by_cases hmod : n % d = 0
      · have hmb : (n % d == 0) = true := beq_iff_eq.mpr hmod
        rw [if_pos hmb]
        simp only [Bool.false_eq_true, false_iff, not_forall, Classical.not_not]
        exact ⟨0, by omega, by simpa using Nat.le_of_not_lt hgt, Nat.dvd_of_mod_eq_zero hmod⟩
      · have hmb : (n % d == 0) = false := beq_false_of_ne hmod
        rw [if_neg (by rw [hmb]; decide), ih (d + 2)]
        constructor
        · intro h k hk hle
          cases k with
          | zero => intro hdvd; exact hmod (Nat.mod_eq_zero_of_dvd (by simpa using hdvd))
          | succ k' =>
            have := h k' (by omega)
            rw [show d + 2 + 2 * k' = d + 2 * (k' + 1) by omega] at this
            exact this hle
        · intro h k hk hle
          have := h (k + 1) (by omega)
          rw [show d + 2 * (k + 1) = d + 2 + 2 * k by omega] at this
          exact this hle

private def isPrimeSmall (n : ℕ) : Bool :=
  if n < 2 then false
  else if n == 2 || n == 3 || n == 5 || n == 7 then true
  else if n % 2 == 0 || n % 3 == 0 || n % 5 == 0 || n % 7 == 0 then false
  else trialDivLoop n 60 11

private lemma isPrimeSmall_iff {n : ℕ} (hn : n < 14400) :
    isPrimeSmall n = true ↔ n.Prime := by
  unfold isPrimeSmall
  by_cases h2 : n < 2
  · rw [if_pos h2]; simp only [Bool.false_eq_true, false_iff]
    intro hp; have := hp.two_le; omega
  · rw [if_neg h2]
    by_cases hs : n = 2 ∨ n = 3 ∨ n = 5 ∨ n = 7
    · have hsb : (n == 2 || n == 3 || n == 5 || n == 7) = true := by
        rcases hs with rfl | rfl | rfl | rfl <;> decide
      rw [if_pos hsb]; simp only [true_iff]
      rcases hs with rfl | rfl | rfl | rfl <;> decide
    · have hsb : (n == 2 || n == 3 || n == 5 || n == 7) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]
        tauto
      rw [if_neg (by rw [hsb]; decide)]
      by_cases hdiv : n % 2 = 0 ∨ n % 3 = 0 ∨ n % 5 = 0 ∨ n % 7 = 0
      · have hdb : (n % 2 == 0 || n % 3 == 0 || n % 5 == 0 || n % 7 == 0) = true := by
          simp only [Bool.or_eq_true, beq_iff_eq]; tauto
        rw [if_pos hdb]; simp only [Bool.false_eq_true, false_iff]
        intro hp
        rcases hdiv with h | h | h | h
        · rcases hp.eq_one_or_self_of_dvd 2 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
        · rcases hp.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
        · rcases hp.eq_one_or_self_of_dvd 5 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
        · rcases hp.eq_one_or_self_of_dvd 7 (Nat.dvd_of_mod_eq_zero h) with h1 | h1 <;> omega
      · have hdb : (n % 2 == 0 || n % 3 == 0 || n % 5 == 0 || n % 7 == 0) = false := by
          simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne, ne_eq]; tauto
        rw [if_neg (by rw [hdb]; decide), trialDivLoop_iff]
        push Not at hdiv hs
        constructor
        · intro hall
          rw [Nat.prime_def_lt']
          refine ⟨by omega, fun m hm2 hmlt hdvd => ?_⟩
          set q := n.minFac
          have hq_p : q.Prime := Nat.minFac_prime (by omega)
          have hq_dvd : q ∣ n := Nat.minFac_dvd n
          have hq_sq : q * q ≤ n := by
            have hnotp : ¬ n.Prime := by
              intro hp; rcases hp.eq_one_or_self_of_dvd m hdvd with h1 | h1 <;> omega
            have := Nat.minFac_sq_le_self (by omega) hnotp
            nlinarith
          have hq_ne2 : q ≠ 2 := by intro h; rw [h] at hq_dvd; exact hdiv.1 (Nat.mod_eq_zero_of_dvd hq_dvd)
          have hq_ne3 : q ≠ 3 := by intro h; rw [h] at hq_dvd; exact hdiv.2.1 (Nat.mod_eq_zero_of_dvd hq_dvd)
          have hq_ne5 : q ≠ 5 := by intro h; rw [h] at hq_dvd; exact hdiv.2.2.1 (Nat.mod_eq_zero_of_dvd hq_dvd)
          have hq_ne7 : q ≠ 7 := by intro h; rw [h] at hq_dvd; exact hdiv.2.2.2 (Nat.mod_eq_zero_of_dvd hq_dvd)
          have hq_odd : q % 2 = 1 := by
            rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
            · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq_p).mp (Nat.dvd_of_mod_eq_zero h0)).symm hq_ne2
            · exact h1
          have hq_ge11 : 11 ≤ q := by
            have := hq_p.two_le
            have hne9 : q ≠ 9 := by intro h; rw [h] at hq_p; exact absurd hq_p (by decide)
            omega
          have hq_lt131 : q < 131 := by nlinarith
          set k := (q - 11) / 2
          have hqk : 11 + 2 * k = q := by omega
          have := hall k (by omega) (by rw [hqk]; exact hq_sq)
          rw [hqk] at this
          exact this hq_dvd
        · intro hp k hk hle hdvd
          rcases hp.eq_one_or_self_of_dvd (11 + 2 * k) hdvd with h1 | hself
          · omega
          · nlinarith

private def checkPrimes1586 : Bool :=
  (getP 0 == 2) &&
  allRange (fun i =>
    if i == 0 then true
    else
      let prev := getP (i - 1)
      let cur := getP i
      decide (cur < 14400) && isPrimeSmall cur &&
      decide (prev < cur) && decide (cur - prev ≤ 64) &&
      allRange (fun x => !isPrimeSmall x) 6 (prev + 1) cur) 11 0 1586

private lemma checkPrimes1586_true : checkPrimes1586 = true := by decide +kernel

private lemma count_eq_of_no_primes {a b : ℕ} (hab : a ≤ b)
    (hno : ∀ x, a ≤ x → x < b → ¬ x.Prime) :
    Nat.count Nat.Prime b = Nat.count Nat.Prime a := by
  induction b with
  | zero =>
    have ha0 : a = 0 := by omega
    subst ha0; rfl
  | succ m ih =>
    by_cases h : a = m + 1
    · rw [h]
    · rw [Nat.count_succ, if_neg (hno m (by omega) (by omega)), add_zero]
      exact ih (by omega) (fun x hx1 hx2 => hno x hx1 (by omega))

private lemma getP_spec :
    ∀ i < 1586, (getP i).Prime ∧ Nat.count Nat.Prime (getP i) = i := by
  have hchk := checkPrimes1586_true
  unfold checkPrimes1586 at hchk
  rw [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨hp0, hall⟩
  intro i
  induction i with
  | zero => intro _; rw [hp0]; exact ⟨Nat.prime_two, by decide⟩
  | succ i ih =>
    intro hi
    obtain ⟨hprev_p, hprev_c⟩ := ih (by omega)
    have hrow := allRange_spec _ 11 0 1586 (by decide) hall (i + 1) (by omega) hi
    have hi_ne : (i + 1 == 0) = false := rfl
    simp only [hi_ne, Bool.false_eq_true, ↓reduceIte, show i + 1 - 1 = i by omega,
      Bool.and_eq_true, decide_eq_true_eq] at hrow
    rcases hrow with ⟨⟨⟨⟨hp_lt, hp_fast⟩, hprev_lt⟩, hgap⟩, hno_b⟩
    have hp_prime : (getP (i + 1)).Prime := (isPrimeSmall_iff hp_lt).mp hp_fast
    refine ⟨hp_prime, ?_⟩
    have hno : ∀ x, getP i + 1 ≤ x → x < getP (i + 1) → ¬ x.Prime := by
      intro x hx1 hx2
      have hxb := allRange_spec _ 6 (getP i + 1) (getP (i + 1)) (by omega) hno_b x hx1 hx2
      have hxf : isPrimeSmall x = false := by simpa using hxb
      intro hxp
      have := (isPrimeSmall_iff (by omega)).mpr hxp
      rw [hxf] at this; exact Bool.false_ne_true this
    rw [count_eq_of_no_primes (by omega : getP i + 1 ≤ getP (i + 1)) hno,
        Nat.count_succ, if_pos hprev_p, hprev_c]

private lemma getP_eq_nth {i : ℕ} (hi : i < 1586) :
    getP i = Nat.nth Nat.Prime i := by
  obtain ⟨hp, hc⟩ := getP_spec i hi
  conv_rhs => rw [← hc]
  exact (Nat.nth_count hp).symm

/- ### Part 2: Verified Segmented Odd-Prime Bit-Sieve (`sieveSegment`) -/

private def geomMask (step : ℕ) : ℕ → ℕ → ℕ
  | 0, _ => 0
  | _ + 1, 0 => 0
  | _ + 1, 1 => 1
  | fuel + 1, c =>
      let m := c / 2
      let half := geomMask step fuel m
      let both := half ||| (half <<< (step * m))
      if c % 2 == 1 then both ||| (1 <<< (step * (2 * m))) else both

private lemma testBit_shiftLeft_nat (a s k : ℕ) :
    (a <<< s).testBit k = (decide (s ≤ k) && a.testBit (k - s)) := by
  rw [Nat.shiftLeft_eq, Nat.testBit_mul_two_pow]

private lemma testBit_pow_sub_one (L i : ℕ) (hi : i < L) :
    ((1 <<< L) - 1).testBit i = true := by
  rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  exact decide_eq_true hi

private lemma geomMask_testBit (step : ℕ) (_hstep : 0 < step) :
    ∀ fuel c k, c < 2 ^ fuel →
      ((geomMask step fuel c).testBit k = true ↔ ∃ t < c, k = t * step) := by
  intro fuel
  induction fuel with
  | zero =>
    intro c k hc
    have hc0 : c = 0 := by simp at hc; omega
    subst hc0; simp [geomMask]
  | succ fuel ih =>
    intro c k hc
    cases c with
    | zero => simp [geomMask]
    | succ c' =>
      cases c' with
      | zero =>
        rw [show geomMask step (fuel + 1) 1 = 1 from rfl, Nat.testBit_one_eq_true_iff_self_eq_zero]
        constructor
        · intro hk; exact ⟨0, by omega, by omega⟩
        · rintro ⟨t, ht, hk⟩
          have ht0 : t = 0 := by omega
          subst ht0; simpa using hk
      | succ c'' =>
        have hgm_def : geomMask step (fuel + 1) (c'' + 2) =
            (let m := (c'' + 2) / 2
             let half := geomMask step fuel m
             let both := half ||| (half <<< (step * m))
             if (c'' + 2) % 2 == 1 then both ||| (1 <<< (step * (2 * m))) else both) := rfl
        rw [hgm_def]
        set c := c'' + 2
        set m := c / 2
        have hm_lt : m < 2 ^ fuel := by rw [pow_succ'] at hc; omega
        have hih := ih m
        dsimp only
        have hboth : ∀ j, ((geomMask step fuel m ||| (geomMask step fuel m <<< (step * m))).testBit j = true ↔
            ∃ t < 2 * m, j = t * step) := by
          intro j
          rw [Nat.testBit_or, Bool.or_eq_true, testBit_shiftLeft_nat, Bool.and_eq_true, decide_eq_true_eq,
              hih j hm_lt, hih (j - step * m) hm_lt]
          constructor
          · rintro (⟨t, ht, hj⟩ | ⟨hle, t, ht, hj⟩)
            · exact ⟨t, by omega, hj⟩
            · refine ⟨m + t, by omega, ?_⟩
              have : j = step * m + t * step := by omega
              linarith [mul_comm step m, add_mul m t step]
          · rintro ⟨t, ht, hj⟩
            by_cases htm : t < m
            · exact Or.inl ⟨t, htm, hj⟩
            · right
              have hle : step * m ≤ j := by rw [hj, mul_comm step m]; exact Nat.mul_le_mul_right step (by omega)
              refine ⟨hle, t - m, by omega, ?_⟩
              have hsub : (t - m) * step + m * step = t * step := by rw [← add_mul, Nat.sub_add_cancel (by omega)]
              rw [mul_comm step m]; omega
        by_cases hodd : c % 2 = 1
        · have hodd_b : (c % 2 == 1) = true := beq_iff_eq.mpr hodd
          rw [if_pos hodd_b, Nat.testBit_or, Bool.or_eq_true, hboth,
            testBit_shiftLeft_nat, Bool.and_eq_true, decide_eq_true_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
          have hc_eq : c = 2 * m + 1 := by omega
          constructor
          · rintro (⟨t, ht, hk⟩ | ⟨hle, h0⟩)
            · exact ⟨t, by omega, hk⟩
            · refine ⟨2 * m, by omega, ?_⟩
              rw [mul_comm step (2 * m)] at hle h0; omega
          · rintro ⟨t, ht, hk⟩
            by_cases ht2 : t < 2 * m
            · exact Or.inl ⟨t, ht2, hk⟩
            · right
              have ht_eq : t = 2 * m := by omega
              subst ht_eq
              rw [hk, mul_comm (2 * m) step]
              exact ⟨le_rfl, by omega⟩
        · have hc_eq : c = 2 * m := by omega
          have hodd_f : (c % 2 == 1) = false := beq_false_of_ne hodd
          rw [if_neg (by rw [hodd_f]; decide), hboth, ← hc_eq]

private def orRange (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, hi => if lo < hi then f lo else 0
  | fuel + 1, lo, hi =>
      if hi ≤ lo then 0
      else if lo + 1 = hi then f lo
      else
        let mid := (lo + hi) / 2
        orRange f fuel lo mid ||| orRange f fuel mid hi

private lemma orRange_testBit (f : ℕ → ℕ) :
    ∀ fuel lo hi k, hi - lo ≤ 2 ^ fuel →
      ((orRange f fuel lo hi).testBit k = true ↔ ∃ j, lo ≤ j ∧ j < hi ∧ (f j).testBit k = true) := by
  intro fuel
  induction fuel with
  | zero =>
    intro lo hi k hle
    unfold orRange
    split_ifs with h
    · have : hi = lo + 1 := by omega
      subst this
      constructor
      · intro hk; exact ⟨lo, le_rfl, by omega, hk⟩
      · rintro ⟨j, h1, h2, hk⟩
        have hj : j = lo := by omega
        rwa [← hj]
    · simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro j h1 h2; omega
  | succ fuel ih =>
    intro lo hi k hle
    unfold orRange
    split_ifs with h1 h2
    · simp only [Nat.zero_testBit, Bool.false_eq_true, false_iff, not_exists, not_and]
      intro j hj1 hj2; omega
    · subst h2
      constructor
      · intro hk; exact ⟨lo, le_rfl, by omega, hk⟩
      · rintro ⟨j, hj1, hj2, hk⟩
        have hj : j = lo := by omega
        rwa [← hj]
    · dsimp only
      set mid := (lo + hi) / 2
      rw [pow_succ'] at hle
      rw [Nat.testBit_or, Bool.or_eq_true, ih lo mid k (by omega), ih mid hi k (by omega)]
      constructor
      · rintro (⟨j, hj1, hj2, hk⟩ | ⟨j, hj1, hj2, hk⟩)
        · exact ⟨j, hj1, by omega, hk⟩
        · exact ⟨j, by omega, hj2, hk⟩
      · rintro ⟨j, hj1, hj2, hk⟩
        by_cases hjm : j < mid
        · exact Or.inl ⟨j, hj1, hjm, hk⟩
        · exact Or.inr ⟨j, by omega, hj2, hk⟩

private def segPrimeMask (baseIdx L p : ℕ) : ℕ :=
  let sqIdx := (p * p - 1) / 2
  let firstIdx :=
    if baseIdx ≤ sqIdx then sqIdx
    else
      let rem := (baseIdx - sqIdx) % p
      if rem == 0 then baseIdx else baseIdx + (p - rem)
  if firstIdx < baseIdx + L then
    let off := firstIdx - baseIdx
    let cnt := (L - 1 - off) / p + 1
    geomMask p 23 cnt <<< off
  else 0

private def sieveSegment (baseIdx L numP : ℕ) : ℕ :=
  let full := (1 <<< L) - 1
  let comp0 := if baseIdx == 0 then 1 else 0
  let comp := (comp0 ||| orRange (fun j => segPrimeMask baseIdx L (getP j)) 11 1 numP) &&& full
  full ^^^ comp

private lemma segPrimeMask_testBit {baseIdx L p i : ℕ}
    (hp_prime : p.Prime) (hp_ge3 : 3 ≤ p) (hL : L ≤ 4194304) (hi : i < L) :
    (segPrimeMask baseIdx L p).testBit i = true ↔
      p * p ≤ 2 * (baseIdx + i) + 1 ∧ p ∣ (2 * (baseIdx + i) + 1) := by
  have hp_odd : p % 2 = 1 := by
    rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
    · exact absurd ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hp_prime).mp (Nat.dvd_of_mod_eq_zero h0)) (by omega)
    · exact h1
  have h2st : 2 * ((p * p - 1) / 2) = p * p - 1 := by
    have hodd2 : (p * p) % 2 = 1 := by rw [Nat.mul_mod, hp_odd]
    omega
  have hpp1 : 1 ≤ p * p := by nlinarith
  set sqIdx := (p * p - 1) / 2
  set firstIdx :=
    if baseIdx ≤ sqIdx then sqIdx
    else
      let rem := (baseIdx - sqIdx) % p
      if rem == 0 then baseIdx else baseIdx + (p - rem)
  have hfirst_ge_base : baseIdx ≤ firstIdx := by
    dsimp only [firstIdx]; split_ifs <;> omega
  have hfirst_ge_sq : sqIdx ≤ firstIdx := by
    dsimp only [firstIdx]; split_ifs <;> omega
  have hfirst_dvd : p ∣ (firstIdx - sqIdx) := by
    dsimp only [firstIdx]
    split_ifs with h1 h2
    · simp
    · rw [beq_iff_eq] at h2; exact Nat.dvd_of_mod_eq_zero h2
    · simp only [beq_iff_eq] at h2
      have hrem_lt : (baseIdx - sqIdx) % p < p := Nat.mod_lt _ (by omega)
      have hdiv := Nat.div_add_mod (baseIdx - sqIdx) p
      refine ⟨(baseIdx - sqIdx) / p + 1, ?_⟩
      have hmul : p * ((baseIdx - sqIdx) / p + 1) = p * ((baseIdx - sqIdx) / p) + p := by ring
      omega
  have hfirst_min : ∀ k, baseIdx ≤ k → sqIdx ≤ k → p ∣ (k - sqIdx) → firstIdx ≤ k := by
    intro k hk_base hk_sq hkdvd
    dsimp only [firstIdx]
    split_ifs with h1 h2
    · exact hk_sq
    · exact hk_base
    · simp only [beq_iff_eq] at h2
      have hrem_lt : (baseIdx - sqIdx) % p < p := Nat.mod_lt _ (by omega)
      rcases hkdvd with ⟨q, hq⟩
      have hdiv := Nat.div_add_mod (baseIdx - sqIdx) p
      have hq_gt : (baseIdx - sqIdx) / p < q := by
        by_contra hle; push Not at hle
        have : p * q ≤ p * ((baseIdx - sqIdx) / p) := Nat.mul_le_mul_left p hle
        omega
      have hle2 : p * ((baseIdx - sqIdx) / p + 1) ≤ p * q := Nat.mul_le_mul_left p (by omega)
      have hmul : p * ((baseIdx - sqIdx) / p + 1) = p * ((baseIdx - sqIdx) / p) + p := by ring
      omega
  have hmask_def : segPrimeMask baseIdx L p =
      if firstIdx < baseIdx + L then
        geomMask p 23 ((L - 1 - (firstIdx - baseIdx)) / p + 1) <<< (firstIdx - baseIdx)
      else 0 := rfl
  rw [hmask_def]
  constructor
  · intro htb
    split_ifs at htb with hflt
    · rw [testBit_shiftLeft_nat, Bool.and_eq_true, decide_eq_true_eq] at htb
      rcases htb with ⟨hle, hgm⟩
      have hcnt_lt : (L - 1 - (firstIdx - baseIdx)) / p + 1 < 2 ^ 23 := by
        have := Nat.div_le_self (L - 1 - (firstIdx - baseIdx)) p; omega
      rw [geomMask_testBit p (by omega) 23 _ _ hcnt_lt] at hgm
      rcases hgm with ⟨t, _, ht_eq⟩
      rcases hfirst_dvd with ⟨s, hs⟩
      have hidx_eq : baseIdx + i = sqIdx + p * s + t * p := by omega
      have h2i : 2 * (baseIdx + i) + 1 = p * (p + 2 * (s + t)) := by
        have h1 : 2 * (baseIdx + i) + 1 = p * p + 2 * (p * s) + 2 * (t * p) := by omega
        linarith
      exact ⟨by nlinarith, ⟨p + 2 * (s + t), h2i⟩⟩
    · simp at htb
  · rintro ⟨hsq, ⟨q, hq⟩⟩
    have hsq_le : sqIdx ≤ baseIdx + i := by omega
    have hqp : p ≤ q := by nlinarith
    have hq_odd : q % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one q with h0 | h1
      · exfalso; have : (p * q) % 2 = 0 := by rw [Nat.mul_mod, h0]; simp
        omega
      · exact h1
    set u := (q - p) / 2
    have h2u : 2 * u = q - p := by omega
    have hdvd_diff : p ∣ (baseIdx + i - sqIdx) := by
      refine ⟨u, ?_⟩
      have h1 : 2 * (baseIdx + i) + 1 = p * p + 2 * (p * u) := by
        have : q = p + 2 * u := by omega
        rw [hq, this]; ring
      omega
    have hfle : firstIdx ≤ baseIdx + i := hfirst_min (baseIdx + i) (by omega) hsq_le hdvd_diff
    have hflt : firstIdx < baseIdx + L := by omega
    rw [if_pos hflt, testBit_shiftLeft_nat, Bool.and_eq_true, decide_eq_true_eq]
    refine ⟨by omega, ?_⟩
    have hcnt_lt : (L - 1 - (firstIdx - baseIdx)) / p + 1 < 2 ^ 23 := by
      have := Nat.div_le_self (L - 1 - (firstIdx - baseIdx)) p; omega
    rw [geomMask_testBit p (by omega) 23 _ _ hcnt_lt]
    rcases hfirst_dvd with ⟨s, hs⟩
    rcases hdvd_diff with ⟨v, hv⟩
    have hsv : s ≤ v := by
      have : p * s ≤ p * v := by omega
      exact Nat.le_of_mul_le_mul_left this (by omega)
    refine ⟨v - s, ?_, ?_⟩
    · have htp : (v - s) * p = i - (firstIdx - baseIdx) := by
        have hsub : (v - s) * p + s * p = v * p := by rw [← add_mul, Nat.sub_add_cancel hsv]
        rw [mul_comm s p, mul_comm v p] at hsub; omega
      have hle_rem : (v - s) * p ≤ L - 1 - (firstIdx - baseIdx) := by omega
      have := (Nat.le_div_iff_mul_le (by omega : 0 < p)).mpr hle_rem
      omega
    · have hsub : (v - s) * p + s * p = v * p := by rw [← add_mul, Nat.sub_add_cancel hsv]
      rw [mul_comm s p, mul_comm v p] at hsub; omega

private lemma sieveSegment_testBit {baseIdx L numP i : ℕ}
    (hnumP1 : 1 ≤ numP) (hnumP : numP < 1586) (hL : L ≤ 4194304)
    (hsq_top : 2 * (baseIdx + L) < getP numP * getP numP) (hi : i < L) :
    (sieveSegment baseIdx L numP).testBit i = true ↔ (2 * (baseIdx + i) + 1).Prime := by
  unfold sieveSegment
  dsimp only
  rw [Nat.testBit_xor, Nat.testBit_and, testBit_pow_sub_one L i hi, Bool.and_true, Bool.true_xor]
  rw [Bool.not_eq_true', Nat.testBit_or, Bool.or_eq_false_iff, Bool.eq_false_iff, Bool.eq_false_iff]
  have hbit0 : ((if baseIdx == 0 then 1 else 0).testBit i ≠ true) ↔ baseIdx + i ≠ 0 := by
    by_cases hb : baseIdx = 0
    · subst hb
      simp only [beq_self_eq_true, ↓reduceIte, zero_add, ne_eq, Nat.testBit_one_eq_true_iff_self_eq_zero]
    · have hbf : (baseIdx == 0) = false := beq_false_of_ne hb
      rw [if_neg (by rw [hbf]; decide)]
      simp only [Nat.zero_testBit, ne_eq, Bool.false_eq_true, not_false_eq_true, true_iff]
      omega
  have hor : (orRange (fun j => segPrimeMask baseIdx L (getP j)) 11 1 numP).testBit i = true ↔
      ∃ j, 1 ≤ j ∧ j < numP ∧ (getP j) * (getP j) ≤ 2 * (baseIdx + i) + 1 ∧
        (getP j) ∣ (2 * (baseIdx + i) + 1) := by
    rw [orRange_testBit _ 11 1 numP i (by omega)]
    refine exists_congr fun j => ?_
    constructor
    · rintro ⟨hj1, hj2, htb⟩
      have hp_p : (getP j).Prime := (getP_spec j (by omega)).1
      have hp_ge3 : 3 ≤ getP j := by
        have hp2 : getP j ≠ 2 := by
          intro h
          have hc := (getP_spec j (by omega)).2
          rw [h] at hc
          have hc0 : Nat.count Nat.Prime 2 = 0 := by decide
          omega
        have := hp_p.two_le; omega
      exact ⟨hj1, hj2, (segPrimeMask_testBit hp_p hp_ge3 hL hi).mp htb⟩
    · rintro ⟨hj1, hj2, hsq, hdvd⟩
      have hp_p : (getP j).Prime := (getP_spec j (by omega)).1
      have hp_ge3 : 3 ≤ getP j := by
        have hp2 : getP j ≠ 2 := by
          intro h
          have hc := (getP_spec j (by omega)).2
          rw [h] at hc
          have hc0 : Nat.count Nat.Prime 2 = 0 := by decide
          omega
        have := hp_p.two_le; omega
      exact ⟨hj1, hj2, (segPrimeMask_testBit hp_p hp_ge3 hL hi).mpr ⟨hsq, hdvd⟩⟩
  rw [hbit0]
  simp only [ne_eq, hor]
  constructor
  · rintro ⟨hpos, hno⟩
    rw [Nat.prime_def_lt']
    refine ⟨by omega, fun m hm2 hmlt hdvd => ?_⟩
    rcases hdvd with ⟨r, hr⟩
    set q0 := (2 * (baseIdx + i) + 1).minFac
    have hq0_p : q0.Prime := Nat.minFac_prime (by omega)
    have hq0_dvd : q0 ∣ 2 * (baseIdx + i) + 1 := Nat.minFac_dvd _
    have hr2 : 2 ≤ r := by
      rcases eq_or_ne r 0 with rfl | h0; · omega
      rcases eq_or_ne r 1 with rfl | h1; · omega
      omega
    have hq0_sq : q0 * q0 ≤ 2 * (baseIdx + i) + 1 := by
      have h1 : q0 ≤ r := Nat.minFac_le_of_dvd hr2 ⟨m, by linarith⟩
      have h2 : q0 ≤ m := Nat.minFac_le_of_dvd hm2 ⟨r, hr⟩
      nlinarith
    have hq0_ne2 : q0 ≠ 2 := by
      intro h; rw [h] at hq0_dvd; rcases hq0_dvd with ⟨k, hk⟩; omega
    have hq0_lt : q0 < getP numP := by nlinarith
    have hcnt_lt : Nat.count Nat.Prime q0 < numP := by
      have htop : Nat.count Nat.Prime (getP numP) = numP := (getP_spec numP hnumP).2
      have hstrict : Nat.count Nat.Prime q0 < Nat.count Nat.Prime (getP numP) := by
        have hge : q0 + 1 ≤ getP numP := by omega
        have hm := Nat.count_monotone Nat.Prime hge
        rw [Nat.count_succ, if_pos hq0_p] at hm
        omega
      omega
    have hcnt_pos : 1 ≤ Nat.count Nat.Prime q0 := by
      have h2lt : 2 < q0 := by have := hq0_p.two_le; omega
      have h1 : Nat.count Nat.Prime 3 = 1 := by decide
      have hmono := Nat.count_monotone Nat.Prime (by omega : 3 ≤ q0)
      omega
    apply hno
    refine ⟨Nat.count Nat.Prime q0, hcnt_pos, hcnt_lt, ?_⟩
    rw [getP_eq_nth (by omega), Nat.nth_count hq0_p]
    exact ⟨hq0_sq, hq0_dvd⟩
  · intro hp
    refine ⟨by have := hp.two_le; omega, ?_⟩
    rintro ⟨j, hj1, hj2, hsq, hdvd⟩
    have hpj : (getP j).Prime := (getP_spec j (by omega)).1
    have heq := (Nat.prime_dvd_prime_iff_eq hpj hp).mp hdvd
    have hpj2 : 2 ≤ getP j := hpj.two_le
    nlinarith

/- ### Part 3: Verified Binary-Folding Popcount (`popFold` & `popSlice`) -/

private def repMask (w : ℕ) : ℕ → ℕ
  | 0 => (1 <<< w) - 1
  | k + 1 =>
      let sub := repMask w k
      sub ||| (sub <<< (w <<< (k + 1)))

private def packStep (w k x : ℕ) : ℕ :=
  let m := repMask w k
  (x &&& m) + ((x >>> w) &&& m)

private def fold32 : ℕ → ℕ → ℕ
  | 0, x => x
  | m + 1, x =>
      let halfBits := 32 <<< m
      fold32 m ((x &&& ((1 <<< halfBits) - 1)) + (x >>> halfBits))

private def popFold (m x : ℕ) : ℕ :=
  let x := packStep 1 (m + 4) x
  let x := packStep 2 (m + 3) x
  let x := packStep 4 (m + 2) x
  let x := packStep 8 (m + 1) x
  let x := packStep 16 m x
  fold32 m x

private def popSlice (mask off m : ℕ) : ℕ :=
  popFold m ((mask >>> off) &&& ((1 <<< (32 <<< m)) - 1))

private def lane (w x j : ℕ) : ℕ := (x >>> (j * w)) % 2 ^ w

private lemma lane_lt (w x j : ℕ) : lane w x j < 2 ^ w :=
  Nat.mod_lt _ (Nat.two_pow_pos w)

private lemma lane_testBit (w x j r : ℕ) :
    (lane w x j).testBit r = (decide (r < w) && x.testBit (j * w + r)) := by
  unfold lane
  rw [Nat.testBit_mod_two_pow, Nat.testBit_shiftRight]

private lemma lane_zero (w x : ℕ) : lane w x 0 = x % 2 ^ w := by
  simp [lane]

private lemma lane_succ (w x j : ℕ) : lane w x (j + 1) = lane w (x / 2 ^ w) j := by
  unfold lane
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftRight_eq_div_pow, Nat.div_div_eq_div_mul, ← pow_add]
  congr 2; ring

private lemma add_lanes_no_carry (W : ℕ) :
    ∀ N a b, a < 2 ^ (W * N) → b < 2 ^ (W * N) →
      (∀ j < N, lane W a j + lane W b j < 2 ^ W) →
      a + b < 2 ^ (W * N) ∧ ∀ j < N, lane W (a + b) j = lane W a j + lane W b j := by
  intro N
  induction N with
  | zero =>
    intro a b ha hb _
    simp only [mul_zero, pow_zero] at ha hb ⊢
    exact ⟨by omega, fun j hj => by omega⟩
  | succ N ih =>
    intro a b ha hb hsum
    have hpow : 2 ^ (W * (N + 1)) = 2 ^ W * 2 ^ (W * N) := by
      rw [mul_add, mul_one, pow_add, mul_comm (2 ^ W)]
    have hWpos : 0 < 2 ^ W := Nat.two_pow_pos W
    have ha_div : a / 2 ^ W < 2 ^ (W * N) := by
      rw [Nat.div_lt_iff_lt_mul hWpos, mul_comm]; rwa [← hpow]
    have hb_div : b / 2 ^ W < 2 ^ (W * N) := by
      rw [Nat.div_lt_iff_lt_mul hWpos, mul_comm]; rwa [← hpow]
    have hsum0 : a % 2 ^ W + b % 2 ^ W < 2 ^ W := by
      simpa [lane_zero] using hsum 0 (by omega)
    have hsum' : ∀ j < N, lane W (a / 2 ^ W) j + lane W (b / 2 ^ W) j < 2 ^ W := by
      intro j hj
      rw [← lane_succ, ← lane_succ]
      exact hsum (j + 1) (by omega)
    obtain ⟨hadd_lt, hadd_lanes⟩ := ih (a / 2 ^ W) (b / 2 ^ W) ha_div hb_div hsum'
    have hab_eq : a + b = (a % 2 ^ W + b % 2 ^ W) + 2 ^ W * (a / 2 ^ W + b / 2 ^ W) := by
      have hae := Nat.div_add_mod a (2 ^ W)
      have hbe := Nat.div_add_mod b (2 ^ W)
      linarith
    have hmod : (a + b) % 2 ^ W = a % 2 ^ W + b % 2 ^ W := by
      rw [hab_eq, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hsum0]
    have hdiv : (a + b) / 2 ^ W = a / 2 ^ W + b / 2 ^ W := by
      rw [hab_eq, Nat.add_mul_div_left _ _ hWpos, Nat.div_eq_of_lt hsum0, zero_add]
    refine ⟨?_, ?_⟩
    · rw [hpow, hab_eq]
      have hle : a / 2 ^ W + b / 2 ^ W + 1 ≤ 2 ^ (W * N) := hadd_lt
      have : 2 ^ W * (a / 2 ^ W + b / 2 ^ W + 1) ≤ 2 ^ W * 2 ^ (W * N) := Nat.mul_le_mul_left _ hle
      linarith
    · intro j hj
      cases j with
      | zero => simpa [lane_zero] using hmod
      | succ j' =>
        rw [lane_succ, lane_succ, lane_succ, hdiv]
        exact hadd_lanes j' (by omega)

private lemma repMask_testBit (w : ℕ) (hw : 0 < w) :
    ∀ k i, (repMask w k).testBit i = true ↔ i < 2 * w * 2 ^ k ∧ (i / w) % 2 = 0 := by
  intro k
  induction k with
  | zero =>
    intro i
    unfold repMask
    rw [Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    simp only [pow_zero, mul_one]
    constructor
    · intro hi
      exact ⟨by omega, by rw [Nat.div_eq_of_lt hi]⟩
    · rintro ⟨h2w, heven⟩
      by_contra hge; push Not at hge
      have hq1 : i / w = 1 := by
        have h1 : 1 ≤ i / w := (Nat.le_div_iff_mul_le hw).mpr (by omega)
        have h2 : i / w < 2 := (Nat.div_lt_iff_lt_mul hw).mpr (by omega)
        omega
      omega
  | succ k ih =>
    intro i
    unfold repMask
    dsimp only
    have hsh : w <<< (k + 1) = 2 * w * 2 ^ k := by
      rw [Nat.shiftLeft_eq, pow_succ']; ring
    rw [hsh, Nat.testBit_or, Bool.or_eq_true, testBit_shiftLeft_nat, Bool.and_eq_true, decide_eq_true_eq,
        ih i, ih (i - 2 * w * 2 ^ k)]
    have hpow : 2 * w * 2 ^ (k + 1) = 2 * w * 2 ^ k + 2 * w * 2 ^ k := by rw [pow_succ']; ring
    constructor
    · rintro (⟨h1, h2⟩ | ⟨hle, h1, h2⟩)
      · exact ⟨by omega, h2⟩
      · refine ⟨by omega, ?_⟩
        have hsub : i = (i - 2 * w * 2 ^ k) + (2 * 2 ^ k) * w := by
          have : (2 * 2 ^ k) * w = 2 * w * 2 ^ k := by ring
          omega
        rw [hsub, Nat.add_mul_div_right _ _ hw]
        omega
    · rintro ⟨h1, h2⟩
      by_cases hlt : i < 2 * w * 2 ^ k
      · exact Or.inl ⟨hlt, h2⟩
      · right
        refine ⟨by omega, by omega, ?_⟩
        have hsub : i = (i - 2 * w * 2 ^ k) + (2 * 2 ^ k) * w := by
          have : (2 * 2 ^ k) * w = 2 * w * 2 ^ k := by ring
          omega
        rw [hsub, Nat.add_mul_div_right _ _ hw] at h2
        omega

private lemma lt_two_pow_of_testBit {n m : ℕ} (h : ∀ i ≥ m, n.testBit i = false) :
    n < 2 ^ m := by
  by_contra hge; push Not at hge
  have hne : n / 2 ^ m ≠ 0 := by
    have : 1 ≤ n / 2 ^ m := (Nat.le_div_iff_mul_le (Nat.two_pow_pos m)).mpr (by simpa using hge)
    omega
  have hlog := Nat.testBit_log2 (n := n / 2 ^ m) hne
  have htb := h (m + Nat.log2 (n / 2 ^ m)) (by omega)
  have : (n / 2 ^ m).testBit (Nat.log2 (n / 2 ^ m)) = n.testBit (m + Nat.log2 (n / 2 ^ m)) := by
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]
  rw [this, htb] at hlog
  exact Bool.false_ne_true hlog

private lemma and_repMask_lt (w k y : ℕ) (hw : 0 < w) :
    y &&& repMask w k < 2 ^ (2 * w * 2 ^ k) := by
  apply lt_two_pow_of_testBit
  intro i hi
  rw [Nat.testBit_and]
  have hf : (repMask w k).testBit i = false := by
    cases htb : (repMask w k).testBit i
    · rfl
    · exfalso; have := (repMask_testBit w hw k i).mp htb; omega
  rw [hf, Bool.and_false]

private lemma lane_and_repMask (w k y j : ℕ) (hw : 0 < w) (hj : j < 2 ^ k) :
    lane (2 * w) (y &&& repMask w k) j = lane w y (2 * j) := by
  apply Nat.eq_of_testBit_eq
  intro r
  rw [lane_testBit, lane_testBit, Nat.testBit_and]
  by_cases hrw : r < w
  · have hr2w : r < 2 * w := by omega
    have hidx : j * (2 * w) + r = 2 * j * w + r := by ring
    have hrm : (repMask w k).testBit (j * (2 * w) + r) = true := by
      rw [repMask_testBit w hw k]
      refine ⟨?_, ?_⟩
      · have hle : j + 1 ≤ 2 ^ k := hj
        have : (j + 1) * (2 * w) ≤ 2 ^ k * (2 * w) := Nat.mul_le_mul_right _ hle
        nlinarith
      · rw [hidx, show 2 * j * w + r = r + (2 * j) * w by ring, Nat.add_mul_div_right _ _ hw,
            Nat.div_eq_of_lt hrw, zero_add]
        omega
    rw [hidx] at hrm
    simp [hrw, hr2w, hrm, hidx]
  · simp only [decide_eq_false hrw, Bool.false_and]
    by_cases hr2w : r < 2 * w
    · have hrm : (repMask w k).testBit (j * (2 * w) + r) = false := by
        cases htb : (repMask w k).testBit (j * (2 * w) + r)
        · rfl
        · exfalso
          have h2 := ((repMask_testBit w hw k _).mp htb).2
          have hdiv : (j * (2 * w) + r) / w = 2 * j + 1 := by
            have heq : j * (2 * w) + r = (r - w) + (2 * j + 1) * w := by
              have : (2 * j + 1) * w = j * (2 * w) + w := by ring
              omega
            rw [heq, Nat.add_mul_div_right _ _ hw, Nat.div_eq_of_lt (by omega : r - w < w), zero_add]
          rw [hdiv] at h2; omega
      simp [hr2w, hrm]
    · simp [hr2w]

private lemma packStep_spec (w k x B : ℕ) (hw : 0 < w)
    (hB : ∀ j < 2 ^ (k + 1), lane w x j ≤ B) (hno : 2 * B < 2 ^ (2 * w)) :
    packStep w k x < 2 ^ (2 * w * 2 ^ k) ∧
    (∀ j < 2 ^ k, lane (2 * w) (packStep w k x) j ≤ 2 * B) ∧
    ∑ j ∈ Finset.range (2 ^ k), lane (2 * w) (packStep w k x) j =
      ∑ j ∈ Finset.range (2 ^ (k + 1)), lane w x j := by
  unfold packStep
  set a := x &&& repMask w k
  set b := (x >>> w) &&& repMask w k
  have ha_lt : a < 2 ^ (2 * w * 2 ^ k) := and_repMask_lt w k x hw
  have hb_lt : b < 2 ^ (2 * w * 2 ^ k) := and_repMask_lt w k (x >>> w) hw
  have hla : ∀ j < 2 ^ k, lane (2 * w) a j = lane w x (2 * j) :=
    fun j hj => lane_and_repMask w k x j hw hj
  have hlb : ∀ j < 2 ^ k, lane (2 * w) b j = lane w x (2 * j + 1) := by
    intro j hj
    rw [lane_and_repMask w k (x >>> w) j hw hj]
    apply Nat.eq_of_testBit_eq; intro r
    rw [lane_testBit, lane_testBit, Nat.testBit_shiftRight]
    congr 2; ring
  have hsum : ∀ j < 2 ^ k, lane (2 * w) a j + lane (2 * w) b j < 2 ^ (2 * w) := by
    intro j hj
    rw [hla j hj, hlb j hj]
    have h1 := hB (2 * j) (by rw [pow_succ']; omega)
    have h2 := hB (2 * j + 1) (by rw [pow_succ']; omega)
    omega
  obtain ⟨hlt, hlanes⟩ := add_lanes_no_carry (2 * w) (2 ^ k) a b ha_lt hb_lt hsum
  refine ⟨hlt, ?_, ?_⟩
  · intro j hj
    rw [hlanes j hj, hla j hj, hlb j hj]
    have h1 := hB (2 * j) (by rw [pow_succ']; omega)
    have h2 := hB (2 * j + 1) (by rw [pow_succ']; omega)
    omega
  · have hcongr : ∑ j ∈ Finset.range (2 ^ k), lane (2 * w) (a + b) j =
        ∑ j ∈ Finset.range (2 ^ k), (lane w x (2 * j) + lane w x (2 * j + 1)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjl : j < 2 ^ k := Finset.mem_range.mp hj
      rw [hlanes j hjl, hla j hjl, hlb j hjl]
    rw [hcongr, pow_succ']
    have hpair : ∀ n, ∑ j ∈ Finset.range n, (lane w x (2 * j) + lane w x (2 * j + 1)) =
        ∑ j ∈ Finset.range (2 * n), lane w x j := by
      intro n
      induction n with
      | zero => simp
      | succ n ihn =>
        rw [Finset.sum_range_succ, ihn, show 2 * (n + 1) = 2 * n + 1 + 1 by omega,
            Finset.sum_range_succ, Finset.sum_range_succ]
        ring
    exact hpair (2 ^ k)

private lemma fold32_spec :
    ∀ m x B, x < 2 ^ (32 * 2 ^ m) → (∀ j < 2 ^ m, lane 32 x j ≤ B) → B * 2 ^ m < 2 ^ 32 →
      fold32 m x = ∑ j ∈ Finset.range (2 ^ m), lane 32 x j := by
  intro m
  induction m with
  | zero =>
    intro x B hx _ _
    simp only [fold32, pow_zero, Finset.range_one, Finset.sum_singleton, lane_zero]
    rw [Nat.mod_eq_of_lt (by simpa using hx)]
  | succ m ih =>
    intro x B hx hB hBmax
    unfold fold32
    dsimp only
    set halfBits := 32 <<< m
    have hhb : halfBits = 32 * 2 ^ m := by simp [halfBits, Nat.shiftLeft_eq]
    set lo := x &&& ((1 <<< halfBits) - 1)
    set hi := x >>> halfBits
    have hlo_lt : lo < 2 ^ (32 * 2 ^ m) := by
      rw [← hhb]
      have : lo = x % 2 ^ halfBits := by
        dsimp only [lo]; simp [Nat.shiftLeft_eq, Nat.and_two_pow_sub_one_eq_mod]
      rw [this]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
    have hhi_lt : hi < 2 ^ (32 * 2 ^ m) := by
      dsimp only [hi]
      rw [Nat.shiftRight_eq_div_pow, hhb, Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← pow_add]
      have : 32 * 2 ^ m + 32 * 2 ^ m = 32 * 2 ^ (m + 1) := by rw [pow_succ']; ring
      rwa [this]
    have hlo_lane : ∀ j < 2 ^ m, lane 32 lo j = lane 32 x j := by
      intro j hj
      apply Nat.eq_of_testBit_eq; intro r
      rw [lane_testBit, lane_testBit, Nat.testBit_and]
      by_cases hr : r < 32
      · have hidx : j * 32 + r < halfBits := by
          rw [hhb]; have : (j + 1) * 32 ≤ 2 ^ m * 32 := Nat.mul_le_mul_right 32 hj; linarith
        rw [testBit_pow_sub_one halfBits _ hidx, Bool.and_true]
      · simp [hr]
    have hhi_lane : ∀ j < 2 ^ m, lane 32 hi j = lane 32 x (2 ^ m + j) := by
      intro j hj
      apply Nat.eq_of_testBit_eq; intro r
      rw [lane_testBit, lane_testBit, Nat.testBit_shiftRight, hhb]
      congr 2; ring
    have h2B : 2 * B < 2 ^ 32 := by
      have h1 : 2 ≤ 2 ^ (m + 1) := by rw [pow_succ']; have := Nat.one_le_two_pow (n := m); omega
      nlinarith
    have hsum : ∀ j < 2 ^ m, lane 32 lo j + lane 32 hi j < 2 ^ 32 := by
      intro j hj
      rw [hlo_lane j hj, hhi_lane j hj]
      have h1 := hB j (by rw [pow_succ']; omega)
      have h2 := hB (2 ^ m + j) (by rw [pow_succ']; omega)
      omega
    obtain ⟨hlt, hlanes⟩ := add_lanes_no_carry 32 (2 ^ m) lo hi hlo_lt hhi_lt hsum
    have hB2 : ∀ j < 2 ^ m, lane 32 (lo + hi) j ≤ 2 * B := by
      intro j hj
      rw [hlanes j hj, hlo_lane j hj, hhi_lane j hj]
      have h1 := hB j (by rw [pow_succ']; omega)
      have h2 := hB (2 ^ m + j) (by rw [pow_succ']; omega)
      omega
    have hB2max : (2 * B) * 2 ^ m < 2 ^ 32 := by rw [pow_succ'] at hBmax; linarith
    rw [ih (lo + hi) (2 * B) hlt hB2 hB2max]
    have hcongr : ∑ j ∈ Finset.range (2 ^ m), lane 32 (lo + hi) j =
        ∑ j ∈ Finset.range (2 ^ m), (lane 32 x j + lane 32 x (2 ^ m + j)) := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hjl : j < 2 ^ m := Finset.mem_range.mp hj
      rw [hlanes j hjl, hlo_lane j hjl, hhi_lane j hjl]
    rw [hcongr, Finset.sum_add_distrib, show 2 ^ (m + 1) = 2 ^ m + 2 ^ m by rw [pow_succ']; ring,
        Finset.sum_range_add]

private lemma popFold_eq {m x : ℕ} (hm : m ≤ 26) :
    popFold m x = ((Finset.range (32 * 2 ^ m)).filter fun i => x.testBit i = true).card := by
  unfold popFold
  dsimp only
  have hB0 : ∀ j < 2 ^ (m + 5), lane 1 x j ≤ 1 := fun j _ => by
    have := lane_lt 1 x j; omega
  obtain ⟨_, hB1, hs1⟩ := packStep_spec 1 (m + 4) x 1 (by decide) hB0 (by decide)
  obtain ⟨_, hB2, hs2⟩ := packStep_spec 2 (m + 3) _ 2 (by decide) hB1 (by decide)
  obtain ⟨_, hB3, hs3⟩ := packStep_spec 4 (m + 2) _ 4 (by decide) hB2 (by decide)
  obtain ⟨_, hB4, hs4⟩ := packStep_spec 8 (m + 1) _ 8 (by decide) hB3 (by decide)
  obtain ⟨hlt5, hB5, hs5⟩ := packStep_spec 16 m _ 16 (by decide) hB4 (by decide)
  have hmax : 32 * 2 ^ m < 2 ^ 32 := by
    have : 2 ^ m ≤ 2 ^ 26 := Nat.pow_le_pow_right (by decide) hm
    omega
  rw [fold32_spec m _ 32 (by simpa using hlt5) (by simpa using hB5) hmax]
  rw [show (32 : ℕ) = 2 * 16 from rfl, hs5, show (16 : ℕ) = 2 * 8 from rfl, hs4,
      show (8 : ℕ) = 2 * 4 from rfl, hs3, show (4 : ℕ) = 2 * 2 from rfl, hs2,
      show (2 : ℕ) = 2 * 1 from rfl, hs1]
  have hpow : 2 ^ (m + 5) = 32 * 2 ^ m := by rw [pow_add]; ring
  rw [hpow, Finset.card_filter]
  refine Finset.sum_congr rfl fun j _ => ?_
  unfold lane
  simp only [mul_one, pow_one, Nat.shiftRight_eq_div_pow, Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ j) with h | h <;> simp [h]

private lemma popSlice_eq (mask off m : ℕ) (hm : m ≤ 26) :
    popSlice mask off m =
      ((Finset.Ico off (off + 32 * 2 ^ m)).filter fun i => mask.testBit i = true).card := by
  unfold popSlice
  rw [popFold_eq hm]
  have hbits : 32 <<< m = 32 * 2 ^ m := by simp [Nat.shiftLeft_eq]
  refine Finset.card_bij (fun r _ => off + r) ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hr ⊢
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    have h := hr.2
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hbits, testBit_pow_sub_one (32 * 2 ^ m) r hr.1,
        Bool.and_true] at h
    exact h
  · intro a _ b _ hab; omega
  · intro k hk
    simp only [Finset.mem_filter, Finset.mem_Ico] at hk
    refine ⟨k - off, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    rw [Nat.testBit_and, Nat.testBit_shiftRight, hbits, testBit_pow_sub_one (32 * 2 ^ m) (k - off) (by omega),
        Bool.and_true, show off + (k - off) = k by omega]
    exact hk.2

private lemma primeCounting_add_of_sieveSegment {baseIdx L numP off m : ℕ}
    (hnumP1 : 1 ≤ numP) (hnumP : numP < 1586) (hL : L ≤ 4194304)
    (hsq_top : 2 * (baseIdx + L) < getP numP * getP numP)
    (hm : m ≤ 26) (hpos : 1 ≤ baseIdx + off) (hfit : off + 32 * 2 ^ m ≤ L) :
    Nat.primeCounting (2 * (baseIdx + off + 32 * 2 ^ m)) =
      Nat.primeCounting (2 * (baseIdx + off)) + popSlice (sieveSegment baseIdx L numP) off m := by
  rw [popSlice_eq _ off m hm]
  set A := baseIdx + off
  set B := baseIdx + off + 32 * 2 ^ m
  have hpcA : Nat.primeCounting (2 * A) = ((Finset.range (2 * A + 1)).filter fun p => p.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  have hpcB : Nat.primeCounting (2 * B) = ((Finset.range (2 * B + 1)).filter fun p => p.Prime).card := by
    rw [Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  rw [hpcA, hpcB]
  have hsplit : ((Finset.range (2 * B + 1)).filter fun p => p.Prime) =
      ((Finset.range (2 * A + 1)).filter fun p => p.Prime) ∪
      ((Finset.Ico (2 * A + 1) (2 * B + 1)).filter fun p => p.Prime) := by
    ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    constructor
    · rintro ⟨h1, hp⟩
      by_cases hlt : p < 2 * A + 1
      · exact Or.inl ⟨hlt, hp⟩
      · exact Or.inr ⟨⟨by omega, h1⟩, hp⟩
    · rintro (⟨h1, hp⟩ | ⟨⟨_, h2⟩, hp⟩) <;> exact ⟨by omega, hp⟩
  have hdisj : Disjoint ((Finset.range (2 * A + 1)).filter fun p => p.Prime)
      ((Finset.Ico (2 * A + 1) (2 * B + 1)).filter fun p => p.Prime) := by
    rw [Finset.disjoint_left]; intro p h1 h2
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at h1 h2; omega
  rw [hsplit, Finset.card_union_of_disjoint hdisj]
  congr 1
  refine Finset.card_bij (fun p _ => (p - 1) / 2 - baseIdx) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_Ico] at hp ⊢
    have hp_odd : p % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p with h0 | h1
      · have heq := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp.2).mp (Nat.dvd_of_mod_eq_zero h0)
        omega
      · exact h1
    have hidx_lt : (p - 1) / 2 - baseIdx < L := by omega
    refine ⟨⟨by omega, by omega⟩, (sieveSegment_testBit hnumP1 hnumP hL hsq_top hidx_lt).mpr ?_⟩
    rw [show 2 * (baseIdx + ((p - 1) / 2 - baseIdx)) + 1 = p by omega]
    exact hp.2
  · intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_filter, Finset.mem_Ico] at hp1 hp2
    have h1 : p1 % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p1 with h0 | h1
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp1.2).mp (Nat.dvd_of_mod_eq_zero h0); omega
      · exact h1
    have h2 : p2 % 2 = 1 := by
      rcases Nat.mod_two_eq_zero_or_one p2 with h0 | h1
      · have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hp2.2).mp (Nat.dvd_of_mod_eq_zero h0); omega
      · exact h1
    omega
  · intro i hi
    simp only [Finset.mem_filter, Finset.mem_Ico] at hi
    refine ⟨2 * (baseIdx + i) + 1, ?_, by omega⟩
    simp only [Finset.mem_filter, Finset.mem_Ico]
    exact ⟨⟨by omega, by omega⟩, (sieveSegment_testBit hnumP1 hnumP hL hsq_top (by omega)).mp hi.2⟩

/- ### Part 4: Rational Upper Log Bound & Interval Bridge -/

private def upperLogNum (b k : ℕ) : ℕ :=
  let p2 := 2 ^ k
  let d := b - p2
  6 * 6931471808 * k * b * p2 * (b + p2) +
  12 * 10000000000 * b * p2 * d +
  10000000000 * (d * d * d)

private def upperLogDen (b k : ℕ) : ℕ :=
  let p2 := 2 ^ k
  6 * 10000000000 * b * p2 * (b + p2)

private def upperCert (a b c k : ℕ) : Bool :=
  let P := upperLogNum b k
  let Q := upperLogDen b k
  decide (599 ≤ a) &&
  decide (a ≤ b) &&
  decide (2 ^ k ≤ b) &&
  decide (b < 2 * 2 ^ k) &&
  decide (2 * c * P * P ≤ a * Q * (2 * P + 3 * Q))

private lemma log_atanh_upper {z : ℝ} (hz0 : 0 ≤ z) (hz1 : z < 1) :
    Real.log ((1 + z) / (1 - z)) ≤ 2 * z + 2 * z ^ 3 / (3 * (1 - z ^ 2)) := by
  let f : ℝ → ℝ := fun t =>
    2 * t + 2 * t ^ 3 / (3 * (1 - t ^ 2)) - Real.log (1 + t) + Real.log (1 - t)
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) z,
      HasDerivAt f (4 * t ^ 4 / (3 * (1 - t ^ 2) ^ 2)) t := by
    intro t ht
    have ht0 : 0 ≤ t := ht.1
    have ht1 : t < 1 := lt_of_le_of_lt ht.2 hz1
    have h1pt : (0 : ℝ) < 1 + t := by linarith
    have h1mt : (0 : ℝ) < 1 - t := by linarith
    have h1mt2 : (0 : ℝ) < 1 - t ^ 2 := by nlinarith
    have d1 : HasDerivAt (fun s : ℝ => 2 * s) 2 t := by
      have h : HasDerivAt (fun s : ℝ => 2 * s) (2 * 1) t :=
        (hasDerivAt_id' t).const_mul (2 : ℝ)
      exact h.congr_deriv (by ring)
    have dnum : HasDerivAt (fun s : ℝ => 2 * s ^ 3) (6 * t ^ 2) t := by
      have h : HasDerivAt (fun s : ℝ => 2 * s ^ 3) (2 * ((3 : ℕ) * t ^ (3 - 1))) t :=
        (hasDerivAt_pow 3 t).const_mul (2 : ℝ)
      exact h.congr_deriv (by norm_num; ring)
    have dden : HasDerivAt (fun s : ℝ => 3 * (1 - s ^ 2)) (-6 * t) t := by
      have h1 : HasDerivAt (fun s : ℝ => 1 - s ^ 2) (0 - (2 : ℕ) * t ^ (2 - 1)) t :=
        (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_pow 2 t)
      have h2 : HasDerivAt (fun s : ℝ => 3 * (1 - s ^ 2)) (3 * (0 - (2 : ℕ) * t ^ (2 - 1))) t :=
        h1.const_mul (3 : ℝ)
      exact h2.congr_deriv (by norm_num; ring)
    have dfrac : HasDerivAt (fun s : ℝ => 2 * s ^ 3 / (3 * (1 - s ^ 2)))
        ((6 * t ^ 2 * (3 * (1 - t ^ 2)) - 2 * t ^ 3 * (-6 * t)) / (3 * (1 - t ^ 2)) ^ 2) t :=
      dnum.div dden (by positivity)
    have dlogp : HasDerivAt (fun s : ℝ => Real.log (1 + s)) (1 / (1 + t)) t := by
      have h : HasDerivAt (fun s : ℝ => Real.log (1 + s)) ((0 + 1) / (1 + t)) t :=
        ((hasDerivAt_const t (1 : ℝ)).add (hasDerivAt_id' t)).log h1pt.ne'
      exact h.congr_deriv (by ring)
    have dlogm : HasDerivAt (fun s : ℝ => Real.log (1 - s)) (-1 / (1 - t)) t := by
      have h : HasDerivAt (fun s : ℝ => Real.log (1 - s)) ((0 - 1) / (1 - t)) t :=
        ((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id' t)).log h1mt.ne'
      exact h.congr_deriv (by ring)
    have dall : HasDerivAt f
        (2 + (6 * t ^ 2 * (3 * (1 - t ^ 2)) - 2 * t ^ 3 * (-6 * t)) / (3 * (1 - t ^ 2)) ^ 2
          - 1 / (1 + t) + -1 / (1 - t)) t :=
      ((d1.add dfrac).sub dlogp).add dlogm
    exact dall.congr_deriv (by
      have hne1 : 1 - t ^ 2 ≠ 0 := h1mt2.ne'
      have hne2 : 1 + t ≠ 0 := h1pt.ne'
      have hne3 : 1 - t ≠ 0 := h1mt.ne'
      field_simp
      ring)
  have hmono : MonotoneOn f (Set.Icc 0 z) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 z)
    · exact fun t ht => (hderiv t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hderiv t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hderiv t (interior_subset ht)).deriv]
      positivity
  have h0z : f 0 ≤ f z := hmono ⟨le_rfl, hz0⟩ ⟨hz0, le_rfl⟩ hz0
  have hf0 : f 0 = 0 := by simp [f]
  have h1pz : (0 : ℝ) < 1 + z := by linarith
  have h1mz : (0 : ℝ) < 1 - z := by linarith
  rw [hf0] at h0z
  rw [Real.log_div h1pz.ne' h1mz.ne']
  dsimp only [f] at h0z
  linarith

private lemma log_upper_bound {b k : ℕ} (hk1 : 2 ^ k ≤ b) (hk2 : b < 2 * 2 ^ k) :
    Real.log (b : ℝ) ≤ (upperLogNum b k : ℝ) / (upperLogDen b k : ℝ) := by
  have hp2_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hb_pos : (0 : ℝ) < (b : ℝ) := by
    have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    exact_mod_cast (by omega : 0 < b)
  have hle_R : (2 ^ k : ℝ) ≤ (b : ℝ) := by exact_mod_cast hk1
  have hlt_R : (b : ℝ) < 2 * (2 ^ k : ℝ) := by exact_mod_cast hk2
  have hsum_pos : (0 : ℝ) < (b : ℝ) + (2 ^ k : ℝ) := by linarith
  set z : ℝ := ((b : ℝ) - (2 ^ k : ℝ)) / ((b : ℝ) + (2 ^ k : ℝ))
  have hz0 : 0 ≤ z := div_nonneg (by linarith) hsum_pos.le
  have hz1 : z < 1 := by
    rw [div_lt_one hsum_pos]; linarith
  have h1pz : 1 + z = 2 * (b : ℝ) / ((b : ℝ) + (2 ^ k : ℝ)) := by
    simp only [z]; field_simp; ring
  have h1mz : 1 - z = 2 * (2 ^ k : ℝ) / ((b : ℝ) + (2 ^ k : ℝ)) := by
    simp only [z]; field_simp; ring
  have hratio : (1 + z) / (1 - z) = (b : ℝ) / (2 ^ k : ℝ) := by
    rw [h1pz, h1mz]; field_simp
  have hlog_split : Real.log (b : ℝ) = (k : ℝ) * Real.log 2 + Real.log ((1 + z) / (1 - z)) := by
    rw [hratio, Real.log_div hb_pos.ne' hp2_pos.ne', Real.log_pow]; ring
  have hlog2 : Real.log 2 ≤ (6931471808 : ℝ) / 10000000000 := by
    have h := Real.log_two_lt_d9
    linarith
  have hatanh := log_atanh_upper hz0 hz1
  have h1mz2 : 1 - z ^ 2 = 4 * (b : ℝ) * (2 ^ k : ℝ) / ((b : ℝ) + (2 ^ k : ℝ)) ^ 2 := by
    have : 1 - z ^ 2 = (1 + z) * (1 - z) := by ring
    rw [this, h1pz, h1mz]; field_simp; ring
  have hsub_cast : ((b - 2 ^ k : ℕ) : ℝ) = (b : ℝ) - (2 ^ k : ℝ) := by
    simpa using Nat.cast_sub (R := ℝ) hk1
  have halg :
      (upperLogNum b k : ℝ) / (upperLogDen b k : ℝ) =
        (k : ℝ) * ((6931471808 : ℝ) / 10000000000) +
          (2 * z + 2 * z ^ 3 / (3 * (1 - z ^ 2))) := by
    unfold upperLogNum upperLogDen
    rw [h1mz2]
    dsimp only [z]
    push_cast [hsub_cast]
    have h1 : (b : ℝ) ≠ 0 := hb_pos.ne'
    have h2 : (2 : ℝ) ^ k ≠ 0 := hp2_pos.ne'
    have h3 : (b : ℝ) + (2 : ℝ) ^ k ≠ 0 := hsum_pos.ne'
    field_simp
    ring
  rw [halg, hlog_split]
  have hk_mul : (k : ℝ) * Real.log 2 ≤ (k : ℝ) * ((6931471808 : ℝ) / 10000000000) :=
    mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)
  linarith

private lemma upper_interval_bound {a b c k : ℕ}
    (hcert : upperCert a b c k = true)
    (hc : Nat.primeCounting b ≤ c) :
    ∀ x : ℕ, a ≤ x → x ≤ b →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ))) := by
  unfold upperCert at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨ha599, hab⟩, hk1⟩, hk2⟩, hineq⟩
  set P := upperLogNum b k
  set Q := upperLogDen b k
  have hb_pos : 0 < b := by omega
  have hQ_pos : (0 : ℝ) < (Q : ℝ) := by
    unfold Q upperLogDen; positivity
  have hU_ge : Real.log (b : ℝ) ≤ (P : ℝ) / (Q : ℝ) := log_upper_bound hk1 hk2
  have hb1 : (1 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 1 < b)
  have hlogb_pos : 0 < Real.log (b : ℝ) := Real.log_pos hb1
  have hU_pos : 0 < (P : ℝ) / (Q : ℝ) := lt_of_lt_of_le hlogb_pos hU_ge
  have hP_pos : (0 : ℝ) < (P : ℝ) := by
    by_contra hle; push Not at hle
    have : (P : ℝ) / (Q : ℝ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg hle hQ_pos.le
    linarith
  intro x hax hxb
  have hx1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (by omega : 1 < x)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos hx1
  have hlog_le_b : Real.log (x : ℝ) ≤ Real.log (b : ℝ) :=
    Real.log_le_log (by exact_mod_cast (by omega : 0 < x)) (Nat.cast_le.mpr hxb)
  have hlogx_le_U : Real.log (x : ℝ) ≤ (P : ℝ) / (Q : ℝ) := le_trans hlog_le_b hU_ge
  have hpi_le : (Nat.primeCounting x : ℝ) ≤ (c : ℝ) := by
    have h1 : Nat.primeCounting x ≤ Nat.primeCounting b :=
      Nat.count_monotone Nat.Prime (by omega)
    exact_mod_cast le_trans h1 hc
  have hineq_R : (2 : ℝ) * (c : ℝ) * (P : ℝ) * (P : ℝ) ≤
      (a : ℝ) * (Q : ℝ) * (2 * (P : ℝ) + 3 * (Q : ℝ)) := by
    exact_mod_cast hineq
  have hc_le_rhsU : (c : ℝ) ≤ (a : ℝ) / ((P : ℝ) / (Q : ℝ)) * (1 + 3 / (2 * ((P : ℝ) / (Q : ℝ)))) := by
    have heq : (a : ℝ) / ((P : ℝ) / (Q : ℝ)) * (1 + 3 / (2 * ((P : ℝ) / (Q : ℝ)))) =
        (a : ℝ) * (Q : ℝ) * (2 * (P : ℝ) + 3 * (Q : ℝ)) / (2 * (P : ℝ) * (P : ℝ)) := by
      field_simp
    rw [heq, le_div_iff₀ (by positivity : (0 : ℝ) < 2 * (P : ℝ) * (P : ℝ))]
    linarith
  have hax_R : (a : ℝ) ≤ (x : ℝ) := Nat.cast_le.mpr hax
  have hdiv1 : (a : ℝ) / ((P : ℝ) / (Q : ℝ)) ≤ (x : ℝ) / Real.log (x : ℝ) := by
    have h1 : (a : ℝ) / ((P : ℝ) / (Q : ℝ)) ≤ (x : ℝ) / ((P : ℝ) / (Q : ℝ)) :=
      div_le_div_of_nonneg_right hax_R hU_pos.le
    have h2 : (x : ℝ) / ((P : ℝ) / (Q : ℝ)) ≤ (x : ℝ) / Real.log (x : ℝ) :=
      div_le_div_of_nonneg_left (Nat.cast_nonneg x) hlogx_pos hlogx_le_U
    exact le_trans h1 h2
  have hdiv2 : 1 + 3 / (2 * ((P : ℝ) / (Q : ℝ))) ≤ 1 + 3 / (2 * Real.log (x : ℝ)) := by
    have : 3 / (2 * ((P : ℝ) / (Q : ℝ))) ≤ 3 / (2 * Real.log (x : ℝ)) :=
      div_le_div_of_nonneg_left (by norm_num) (by positivity) (by linarith)
    linarith
  have hprod : (a : ℝ) / ((P : ℝ) / (Q : ℝ)) * (1 + 3 / (2 * ((P : ℝ) / (Q : ℝ)))) ≤
      (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ))) :=
    mul_le_mul hdiv1 hdiv2 (by positivity) (by positivity)
  exact le_trans hpi_le (le_trans hc_le_rhsU hprod)

/- ### Part 5: Verified Segment-List Checkers & Tight Prefix `[599, 4096]` -/

private def checkSegLoop (mask : ℕ) : List (ℕ × ℕ × ℕ) → Bool
  | [] => true
  | (off, m, cnt) :: rest =>
      (popSlice mask off m == cnt) && checkSegLoop mask rest

private def checkSeg (baseIdx L numP : ℕ) (slices : List (ℕ × ℕ × ℕ)) : Bool :=
  checkSegLoop (sieveSegment baseIdx L numP) slices

private def checkSegCerts (baseIdx L : ℕ) : ℕ → ℕ → ℕ → List (ℕ × ℕ × ℕ) → Bool
  | curOff, curPi, endPi, [] => (curOff == L) && (curPi == endPi)
  | curOff, curPi, endPi, (off, m, cnt) :: rest =>
      let w := 32 * 2 ^ m
      let a := 2 * (baseIdx + off) + 1
      let b := 2 * (baseIdx + off + w)
      let nextPi := curPi + cnt
      let k := Nat.log2 b
      (off == curOff) && decide (m ≤ 26) && decide (off + w ≤ L) &&
      upperCert a b nextPi k &&
      checkSegCerts baseIdx L (off + w) nextPi endPi rest

private lemma segment_cover_aux {baseIdx L numP : ℕ}
    (hnumP1 : 1 ≤ numP) (hnumP : numP < 1586) (hL : L ≤ 4194304)
    (hsq_top : 2 * (baseIdx + L) < getP numP * getP numP) :
    ∀ (slices : List (ℕ × ℕ × ℕ)) (curOff curPi endPi : ℕ),
      1 ≤ baseIdx + curOff →
      Nat.primeCounting (2 * (baseIdx + curOff)) = curPi →
      checkSegLoop (sieveSegment baseIdx L numP) slices = true →
      checkSegCerts baseIdx L curOff curPi endPi slices = true →
      (∀ x : ℕ, 2 * (baseIdx + curOff) + 1 ≤ x → x ≤ 2 * (baseIdx + L) →
        (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting (2 * (baseIdx + L)) = endPi := by
  intro slices
  induction slices with
  | nil =>
    intro curOff curPi endPi _ hpi _ hcert
    unfold checkSegCerts at hcert
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hcert
    rcases hcert with ⟨hoff, hcp⟩
    subst hoff; subst hcp
    exact ⟨fun x h1 h2 => by omega, hpi⟩
  | cons hd tl ih =>
    rcases hd with ⟨off, m, cnt⟩
    intro curOff curPi endPi hpos hpi hloop hcert
    unfold checkSegLoop at hloop
    rw [Bool.and_eq_true, beq_iff_eq] at hloop
    rcases hloop with ⟨hpop, hloop_tl⟩
    unfold checkSegCerts at hcert
    dsimp only at hcert
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq] at hcert
    rcases hcert with ⟨⟨⟨⟨hoff_eq, hm26⟩, hfit⟩, hic⟩, hcert_tl⟩
    subst hoff_eq
    have hnext_pi : Nat.primeCounting (2 * (baseIdx + (off + 32 * 2 ^ m))) = curPi + cnt := by
      have hstep := primeCounting_add_of_sieveSegment hnumP1 hnumP hL hsq_top hm26 hpos hfit
      rw [show baseIdx + (off + 32 * 2 ^ m) = baseIdx + off + 32 * 2 ^ m by omega, hstep, hpi, hpop]
    obtain ⟨htl_cov, htl_end⟩ := ih (off + 32 * 2 ^ m) (curPi + cnt) endPi (by omega) hnext_pi hloop_tl hcert_tl
    refine ⟨fun x h1 h2 => ?_, htl_end⟩
    by_cases hle : x ≤ 2 * (baseIdx + (off + 32 * 2 ^ m))
    · have hle' : Nat.primeCounting (2 * (baseIdx + off + 32 * 2 ^ m)) ≤ curPi + cnt := by
        rw [show baseIdx + off + 32 * 2 ^ m = baseIdx + (off + 32 * 2 ^ m) by omega]; exact le_of_eq hnext_pi
      exact upper_interval_bound hic hle' x h1 (by omega)
    · exact htl_cov x (by omega) h2

private lemma segment_cover {baseIdx L numP startOff startPi endPi : ℕ}
    {slices : List (ℕ × ℕ × ℕ)}
    (hnumP1 : 1 ≤ numP) (hnumP : numP < 1586) (hL : L ≤ 4194304)
    (hsq_top : 2 * (baseIdx + L) < getP numP * getP numP)
    (hpos : 1 ≤ baseIdx + startOff)
    (hpi : Nat.primeCounting (2 * (baseIdx + startOff)) = startPi)
    (hseg : checkSeg baseIdx L numP slices = true)
    (hcert : checkSegCerts baseIdx L startOff startPi endPi slices = true) :
    (∀ x : ℕ, 2 * (baseIdx + startOff) + 1 ≤ x → x ≤ 2 * (baseIdx + L) →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
    Nat.primeCounting (2 * (baseIdx + L)) = endPi :=
  segment_cover_aux hnumP1 hnumP hL hsq_top slices startOff startPi endPi hpos hpi hseg hcert

-- Incremental prime counting on `[599, 4096]` + explicit tight validations `599` and `661`
private def countPrimesRange : ℕ → ℕ → ℕ
  | _, 0 => 0
  | lo, len + 1 => countPrimesRange lo len + if isPrimeSmall (lo + len) then 1 else 0

private lemma countPrimesRange_eq (lo : ℕ) :
    ∀ len, lo + len ≤ 14400 →
      Nat.primeCounting (lo + len - 1) =
        (if lo = 0 then 0 else Nat.primeCounting (lo - 1)) + countPrimesRange lo len := by
  intro len
  induction len with
  | zero =>
    intro _
    simp only [add_zero, countPrimesRange]
    by_cases h0 : lo = 0
    · subst h0; simp
    · simp [h0]
  | succ len ih =>
    intro hlt
    unfold countPrimesRange
    cases len with
    | zero =>
      by_cases h0 : lo = 0
      · subst h0; decide
      · simp only [if_neg h0, add_zero, show lo + 1 - 1 = lo by omega, countPrimesRange, zero_add]
        have hpc : Nat.primeCounting lo = Nat.primeCounting (lo - 1) + if lo.Prime then 1 else 0 := by
          rw [Nat.primeCounting, Nat.primeCounting', Nat.primeCounting, Nat.primeCounting',
              show lo - 1 + 1 = lo by omega, Nat.count_succ]
        rw [hpc]
        by_cases hp : lo.Prime
        · have hsm : isPrimeSmall lo = true := (isPrimeSmall_iff (by omega)).mpr hp
          simp [hp, hsm]
        · have hsm : isPrimeSmall lo = false := by
            cases h : isPrimeSmall lo
            · rfl
            · exact absurd ((isPrimeSmall_iff (by omega)).mp h) hp
          simp [hp, hsm]
    | succ len' =>
      have hih := ih (by omega)
      have hpc : Nat.primeCounting (lo + (len' + 2) - 1) =
          Nat.primeCounting (lo + (len' + 1) - 1) + if (lo + (len' + 1)).Prime then 1 else 0 := by
        rw [Nat.primeCounting, Nat.primeCounting', Nat.primeCounting, Nat.primeCounting',
            show lo + (len' + 2) - 1 + 1 = (lo + (len' + 1)) + 1 by omega,
            show lo + (len' + 1) - 1 + 1 = lo + (len' + 1) by omega, Nat.count_succ]
      rw [hpc, hih, add_assoc]
      congr 1
      by_cases hp : (lo + (len' + 1)).Prime
      · have hsm : isPrimeSmall (lo + (len' + 1)) = true := (isPrimeSmall_iff (by omega)).mpr hp
        simp [hp, hsm]
      · have hsm : isPrimeSmall (lo + (len' + 1)) = false := by
          cases h : isPrimeSmall (lo + (len' + 1))
          · rfl
          · exact absurd ((isPrimeSmall_iff (by omega)).mp h) hp
        simp [hp, hsm]

private lemma pi_598 : Nat.primeCounting 598 = 108 := by
  have h := countPrimesRange_eq 0 599 (by omega)
  simp only [zero_add, ↓reduceIte] at h
  rw [h]; decide +kernel

private lemma pi_599 : Nat.primeCounting 599 = 109 := by
  have h := countPrimesRange_eq 599 1 (by omega)
  simp only [show (599 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
  rw [h, show 599 - 1 = 598 from rfl, pi_598]; decide +kernel

private lemma bound_599 :
    (Nat.primeCounting 599 : ℝ) ≤ (599 : ℝ) / Real.log (599 : ℝ) * (1 + 3 / (2 * Real.log (599 : ℝ))) :=
  upper_interval_bound (a := 599) (b := 599) (c := 109) (k := 9) (by decide) (by rw [pi_599]) 599 le_rfl le_rfl

private lemma pi_661 : Nat.primeCounting 661 = 121 := by
  have h := countPrimesRange_eq 599 63 (by omega)
  simp only [show (599 : ℕ) ≠ 0 by decide, ↓reduceIte] at h
  rw [h, show 599 - 1 = 598 from rfl, pi_598]; decide +kernel

private lemma bound_661 :
    (Nat.primeCounting 661 : ℝ) ≤ (661 : ℝ) / Real.log (661 : ℝ) * (1 + 3 / (2 * Real.log (661 : ℝ))) :=
  upper_interval_bound (a := 661) (b := 661) (c := 121) (k := 9) (by decide) (by rw [pi_661]) 661 le_rfl le_rfl

private def smallIntervals : List (ℕ × ℕ × ℕ × ℕ) := [(599, 630, 114, 9), (631, 658, 119, 9), (659, 688, 124, 9), (689, 726, 128, 9), (727, 760, 134, 9), (761, 808, 139, 9), (809, 852, 146, 9), (853, 886, 153, 9), (887, 936, 158, 9), (937, 982, 165, 9), (983, 1030, 172, 10), (1031, 1068, 179, 10), (1069, 1108, 185, 10), (1109, 1152, 190, 10), (1153, 1200, 196, 10), (1201, 1248, 203, 10), (1249, 1296, 210, 10), (1297, 1360, 217, 10), (1361, 1429, 226, 10), (1430, 1486, 235, 10), (1487, 1548, 243, 10), (1549, 1606, 252, 10), (1607, 1662, 260, 10), (1663, 1722, 268, 10), (1723, 1786, 276, 10), (1787, 1866, 284, 10), (1867, 1948, 295, 10), (1949, 2026, 306, 10), (2027, 2098, 316, 11), (2099, 2178, 326, 11), (2179, 2268, 336, 11), (2269, 2350, 348, 11), (2351, 2422, 359, 11), (2423, 2520, 368, 11), (2521, 2632, 381, 11), (2633, 2718, 396, 11), (2719, 2800, 407, 11), (2801, 2886, 417, 11), (2887, 2970, 428, 11), (2971, 3076, 439, 11), (3077, 3202, 452, 11), (3203, 3326, 468, 11), (3327, 3460, 483, 11), (3461, 3580, 500, 11), (3581, 3696, 515, 11), (3697, 3820, 529, 11), (3821, 3930, 545, 11), (3931, 4050, 558, 11), (4051, 4096, 564, 12)]

private def checkSmallChain : ℕ → ℕ → List (ℕ × ℕ × ℕ × ℕ) → Bool
  | cur, curPi, [] => (cur == 4097) && (curPi == 564)
  | cur, curPi, (a, b, c, k) :: rest =>
      let nextPi := curPi + countPrimesRange a (b + 1 - a)
      (a == cur) && decide (a ≤ b) && decide (b + 1 ≤ 14400) &&
      (nextPi == c) && upperCert a b c k && checkSmallChain (b + 1) c rest

private lemma checkSmallChain_true : checkSmallChain 599 108 smallIntervals = true := by decide +kernel

private lemma small_cover_aux :
    ∀ (L : List (ℕ × ℕ × ℕ × ℕ)) (cur curPi : ℕ),
      1 ≤ cur →
      Nat.primeCounting (cur - 1) = curPi →
      checkSmallChain cur curPi L = true →
      (∀ x : ℕ, cur ≤ x → x ≤ 4096 →
        (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 4096 = 564 := by
  intro L
  induction L with
  | nil =>
    intro cur curPi _ hpi hchk
    unfold checkSmallChain at hchk
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨hc1, hc2⟩
    subst hc1; subst hc2
    exact ⟨fun x h1 h2 => by omega, hpi⟩
  | cons hd tl ih =>
    rcases hd with ⟨a, b, c, k⟩
    intro cur curPi hpos hpi hchk
    unfold checkSmallChain at hchk
    dsimp only at hchk
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq, beq_iff_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨⟨ha_eq, hab⟩, hb_lt⟩, hnext_eq⟩, hic⟩, htl⟩
    subst ha_eq
    have hpi_b : Nat.primeCounting b = c := by
      have h := countPrimesRange_eq a (b + 1 - a) (by omega)
      have ha0 : a ≠ 0 := by omega
      simp only [if_neg ha0, show a + (b + 1 - a) - 1 = b by omega, hpi] at h
      omega
    obtain ⟨htl_cov, htl_end⟩ := ih (b + 1) c (by omega) (by simpa using hpi_b) htl
    refine ⟨fun x h1 h2 => ?_, htl_end⟩
    by_cases hle : x ≤ b
    · exact upper_interval_bound hic (le_of_eq hpi_b) x h1 hle
    · exact htl_cov x (by omega) h2

private lemma small_cover_and_4096 :
    (∀ x : ℕ, 599 ≤ x → x ≤ 4096 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
    Nat.primeCounting 4096 = 564 :=
  small_cover_aux smallIntervals 599 108 (by omega) pi_598 checkSmallChain_true

private lemma hpi_4096 : Nat.primeCounting 4096 = 564 := small_cover_and_4096.2

/- ### Part 6: The `22` Kernel-Checked Sieve Segments Covering `[4097, 178520064]` -/

private def segSlices_0 : List (ℕ × ℕ × ℕ) := [(2048, 1, 14), (2112, 1, 16), (2176, 1, 13), (2240, 1, 16), (2304, 1, 16), (2368, 1, 12), (2432, 1, 16), (2496, 1, 18), (2560, 1, 12), (2624, 1, 11), (2688, 1, 19), (2752, 1, 12), (2816, 1, 18), (2880, 1, 18), (2944, 1, 10), (3008, 1, 16), (3072, 1, 15), (3136, 1, 18), (3200, 1, 9), (3264, 1, 14), (3328, 1, 16), (3392, 1, 16), (3456, 1, 16), (3520, 1, 11), (3584, 1, 13), (3648, 1, 12), (3712, 1, 17), (3776, 1, 15), (3840, 1, 14), (3904, 1, 15), (3968, 1, 11), (4032, 1, 15), (4096, 1, 16), (4160, 1, 13), (4224, 2, 27), (4352, 2, 29), (4480, 2, 29), (4608, 1, 15), (4672, 1, 16), (4736, 2, 26), (4864, 1, 16), (4928, 1, 14), (4992, 2, 25), (5120, 2, 29), (5248, 2, 27), (5376, 2, 26), (5504, 2, 26), (5632, 2, 27), (5760, 2, 20), (5888, 2, 31), (6016, 2, 29), (6144, 2, 29), (6272, 2, 28), (6400, 2, 29), (6528, 2, 25), (6656, 2, 25), (6784, 2, 28), (6912, 2, 26), (7040, 2, 22), (7168, 2, 28), (7296, 2, 30), (7424, 2, 25), (7552, 2, 30), (7680, 2, 26), (7808, 2, 28), (7936, 2, 29), (8064, 2, 23), (8192, 2, 24), (8320, 2, 24), (8448, 2, 27), (8576, 2, 27), (8704, 2, 27), (8832, 2, 24), (8960, 2, 29), (9088, 2, 28), (9216, 3, 44), (9472, 3, 51), (9728, 3, 52), (9984, 3, 55), (10240, 3, 48), (10496, 3, 53), (10752, 3, 53), (11008, 3, 51), (11264, 3, 54), (11520, 3, 47), (11776, 3, 58), (12032, 3, 49), (12288, 3, 44), (12544, 3, 49), (12800, 3, 52), (13056, 3, 48), (13312, 3, 57), (13568, 3, 41), (13824, 3, 54), (14080, 3, 54), (14336, 3, 48), (14592, 3, 49), (14848, 3, 46), (15104, 3, 47), (15360, 3, 51), (15616, 3, 49), (15872, 3, 45), (16128, 3, 53), (16384, 3, 50), (16640, 3, 57), (16896, 3, 47), (17152, 3, 50), (17408, 3, 48), (17664, 3, 44), (17920, 3, 49), (18176, 3, 51), (18432, 3, 50), (18688, 3, 48), (18944, 3, 46), (19200, 3, 46), (19456, 3, 52), (19712, 3, 47), (19968, 4, 91), (20480, 3, 49), (20736, 3, 54), (20992, 3, 55), (21248, 3, 49), (21504, 4, 88), (22016, 4, 95), (22528, 4, 89), (23040, 4, 91), (23552, 4, 98), (24064, 4, 95), (24576, 4, 101), (25088, 4, 87), (25600, 4, 100), (26112, 4, 93), (26624, 4, 88), (27136, 4, 96), (27648, 4, 95), (28160, 4, 103), (28672, 4, 94), (29184, 4, 95), (29696, 4, 91), (30208, 4, 85), (30720, 4, 91), (31232, 4, 93), (31744, 4, 90), (32256, 4, 89), (32768, 4, 94), (33280, 4, 98), (33792, 4, 86), (34304, 4, 86), (34816, 4, 93), (35328, 4, 96), (35840, 4, 95), (36352, 4, 91), (36864, 4, 90), (37376, 4, 94), (37888, 4, 85), (38400, 4, 99), (38912, 4, 84), (39424, 4, 91), (39936, 4, 91), (40448, 4, 94), (40960, 4, 94), (41472, 4, 84), (41984, 5, 176), (43008, 5, 185), (44032, 5, 179), (45056, 5, 172), (46080, 5, 188), (47104, 5, 184), (48128, 5, 168), (49152, 5, 179), (50176, 5, 187), (51200, 5, 166), (52224, 5, 180), (53248, 5, 173), (54272, 5, 175), (55296, 5, 175), (56320, 5, 172), (57344, 5, 175), (58368, 5, 175), (59392, 5, 175), (60416, 5, 183), (61440, 5, 175), (62464, 5, 171), (63488, 5, 179), (64512, 5, 172), (65536, 5, 174), (66560, 5, 164), (67584, 5, 188), (68608, 5, 164), (69632, 5, 184), (70656, 5, 164), (71680, 5, 163), (72704, 5, 179), (73728, 5, 176), (74752, 5, 175), (75776, 5, 177), (76800, 5, 168), (77824, 5, 170), (78848, 5, 165), (79872, 5, 173), (80896, 5, 164), (81920, 5, 168), (82944, 5, 167), (83968, 5, 161), (84992, 5, 175), (86016, 6, 333), (88064, 6, 354), (90112, 6, 333), (92160, 6, 342), (94208, 6, 337), (96256, 6, 335), (98304, 6, 334), (100352, 6, 329), (102400, 6, 343), (104448, 6, 335), (106496, 6, 325), (108544, 6, 339), (110592, 6, 334), (112640, 6, 336), (114688, 6, 330), (116736, 6, 313), (118784, 6, 337), (120832, 6, 336), (122880, 6, 336), (124928, 6, 327), (126976, 6, 320), (129024, 6, 322), (131072, 6, 332), (133120, 6, 340), (135168, 6, 320), (137216, 6, 326), (139264, 6, 333), (141312, 6, 322), (143360, 6, 320), (145408, 6, 314), (147456, 6, 312), (149504, 6, 329), (151552, 6, 340), (153600, 6, 311), (155648, 6, 324), (157696, 6, 343), (159744, 6, 325), (161792, 6, 332), (163840, 6, 323), (165888, 6, 319), (167936, 6, 316), (169984, 6, 323), (172032, 6, 324), (174080, 6, 324), (176128, 6, 328), (178176, 6, 309), (180224, 6, 318), (182272, 6, 324), (184320, 7, 624), (188416, 7, 628), (192512, 7, 652), (196608, 7, 626), (200704, 7, 618), (204800, 7, 634), (208896, 7, 638), (212992, 7, 642), (217088, 7, 633), (221184, 7, 631), (225280, 7, 611), (229376, 7, 612), (233472, 7, 647), (237568, 7, 637), (241664, 7, 619), (245760, 7, 636), (249856, 7, 613), (253952, 7, 613), (258048, 7, 645), (262144, 7, 621), (266240, 7, 611), (270336, 7, 613), (274432, 7, 623), (278528, 7, 605), (282624, 7, 625), (286720, 7, 623), (290816, 7, 629), (294912, 7, 614), (299008, 7, 615), (303104, 7, 616), (307200, 7, 620), (311296, 7, 587), (315392, 7, 607), (319488, 7, 610), (323584, 7, 619), (327680, 7, 600), (331776, 7, 611), (335872, 7, 617), (339968, 7, 616), (344064, 7, 605), (348160, 7, 607), (352256, 7, 626), (356352, 7, 586), (360448, 7, 624), (364544, 7, 603), (368640, 8, 1186), (376832, 8, 1228), (385024, 8, 1209), (393216, 8, 1216), (401408, 8, 1186), (409600, 8, 1222), (417792, 8, 1193), (425984, 8, 1207), (434176, 8, 1199), (442368, 8, 1188), (450560, 8, 1190), (458752, 8, 1200), (466944, 8, 1181), (475136, 8, 1186), (483328, 8, 1165), (491520, 8, 1181), (499712, 8, 1207), (507904, 8, 1177), (516096, 8, 1181), (524288, 8, 1159), (532480, 8, 1195), (540672, 8, 1178), (548864, 8, 1199), (557056, 8, 1161), (565248, 8, 1165), (573440, 8, 1206), (581632, 8, 1177), (589824, 8, 1189), (598016, 8, 1140), (606208, 8, 1170), (614400, 8, 1149), (622592, 8, 1178), (630784, 8, 1169), (638976, 8, 1167), (647168, 8, 1159), (655360, 8, 1167), (663552, 8, 1156), (671744, 8, 1139), (679936, 8, 1159), (688128, 8, 1158), (696320, 8, 1173), (704512, 8, 1132), (712704, 8, 1186), (720896, 8, 1157), (729088, 8, 1150), (737280, 8, 1165), (745472, 8, 1172), (753664, 8, 1142), (761856, 8, 1131), (770048, 9, 2295), (786432, 9, 2282), (802816, 9, 2291), (819200, 9, 2288), (835584, 9, 2284), (851968, 9, 2253), (868352, 9, 2271), (884736, 9, 2290), (901120, 9, 2297), (917504, 9, 2278), (933888, 9, 2269), (950272, 9, 2277), (966656, 9, 2257), (983040, 9, 2253), (999424, 9, 2270), (1015808, 9, 2256), (1032192, 9, 2227), (1048576, 9, 2269), (1064960, 9, 2264), (1081344, 9, 2229), (1097728, 9, 2225), (1114112, 9, 2251), (1130496, 9, 2235), (1146880, 9, 2208), (1163264, 9, 2222), (1179648, 9, 2247), (1196032, 9, 2213), (1212416, 9, 2223), (1228800, 9, 2223), (1245184, 9, 2214), (1261568, 9, 2232), (1277952, 9, 2245), (1294336, 9, 2197), (1310720, 9, 2232), (1327104, 9, 2206), (1343488, 9, 2261), (1359872, 9, 2160), (1376256, 9, 2209), (1392640, 9, 2237), (1409024, 9, 2230), (1425408, 9, 2171), (1441792, 9, 2191), (1458176, 9, 2185), (1474560, 9, 2204), (1490944, 9, 2213), (1507328, 9, 2166), (1523712, 9, 2192), (1540096, 9, 2193), (1556480, 9, 2191), (1572864, 10, 4435), (1605632, 10, 4386), (1638400, 10, 4355), (1671168, 10, 4344), (1703936, 10, 4360), (1736704, 10, 4258), (1769472, 10, 4337), (1802240, 10, 4354), (1835008, 10, 4394), (1867776, 10, 4283), (1900544, 10, 4339), (1933312, 10, 4343), (1966080, 10, 4255), (1998848, 10, 4354), (2031616, 10, 4294), (2064384, 10, 4307), (2097152, 10, 4289), (2129920, 10, 4237), (2162688, 10, 4285), (2195456, 10, 4327), (2228224, 10, 4283), (2260992, 10, 4266), (2293760, 10, 4258), (2326528, 10, 4285), (2359296, 10, 4244), (2392064, 10, 4256), (2424832, 10, 4301), (2457600, 10, 4281), (2490368, 10, 4228), (2523136, 10, 4233), (2555904, 10, 4232), (2588672, 10, 4243), (2621440, 10, 4261), (2654208, 10, 4207), (2686976, 10, 4240), (2719744, 10, 4210), (2752512, 10, 4198), (2785280, 10, 4202), (2818048, 10, 4197), (2850816, 10, 4196), (2883584, 10, 4188), (2916352, 10, 4221), (2949120, 10, 4239), (2981888, 10, 4217), (3014656, 10, 4128), (3047424, 10, 4220), (3080192, 10, 4157), (3112960, 10, 4226), (3145728, 10, 4209), (3178496, 10, 4128), (3211264, 11, 8343), (3276800, 11, 8335), (3342336, 11, 8364), (3407872, 11, 8366), (3473408, 11, 8368), (3538944, 11, 8272), (3604480, 11, 8290), (3670016, 11, 8262), (3735552, 11, 8266), (3801088, 11, 8283), (3866624, 11, 8264), (3932160, 11, 8241), (3997696, 11, 8219), (4063232, 11, 8229), (4128768, 11, 8222)]
private lemma seg_0_ok : checkSeg 0 4194304 418 segSlices_0 = true := by decide +kernel
private lemma getP_sq_0 : 2 * (0 + 4194304) < getP 418 * getP 418 := by decide +kernel
private def segSlices_1 : List (ℕ × ℕ × ℕ) := [(0, 11, 8202), (65536, 11, 8254), (131072, 11, 8248), (196608, 11, 8149), (262144, 11, 8154), (327680, 11, 8164), (393216, 11, 8225), (458752, 11, 8127), (524288, 11, 8134), (589824, 11, 8185), (655360, 11, 8165), (720896, 11, 8056), (786432, 11, 8126), (851968, 11, 8074), (917504, 11, 8121), (983040, 11, 8169), (1048576, 11, 8110), (1114112, 11, 8150), (1179648, 11, 8059), (1245184, 11, 8093), (1310720, 11, 8075), (1376256, 11, 8084), (1441792, 11, 8046), (1507328, 11, 8068), (1572864, 11, 8113), (1638400, 11, 8035), (1703936, 11, 8069), (1769472, 11, 8034), (1835008, 11, 8006), (1900544, 11, 8080), (1966080, 11, 8042), (2031616, 11, 7969), (2097152, 11, 8037), (2162688, 11, 8059), (2228224, 11, 7954), (2293760, 11, 7933), (2359296, 12, 16003), (2490368, 12, 15907), (2621440, 12, 16006), (2752512, 12, 15904), (2883584, 12, 15960), (3014656, 12, 15839), (3145728, 12, 15879), (3276800, 12, 15799), (3407872, 12, 15811), (3538944, 12, 15893), (3670016, 12, 15834), (3801088, 12, 15757), (3932160, 12, 15777), (4063232, 12, 15770)]
private lemma seg_1_ok : checkSeg 4194304 4194304 564 segSlices_1 = true := by decide +kernel
private lemma getP_sq_1 : 2 * (4194304 + 4194304) < getP 564 * getP 564 := by decide +kernel
private def segSlices_2 : List (ℕ × ℕ × ℕ) := [(0, 12, 15834), (131072, 12, 15671), (262144, 12, 15833), (393216, 12, 15670), (524288, 12, 15653), (655360, 12, 15735), (786432, 12, 15617), (917504, 12, 15685), (1048576, 12, 15604), (1179648, 12, 15625), (1310720, 12, 15545), (1441792, 12, 15668), (1572864, 12, 15640), (1703936, 12, 15455), (1835008, 12, 15640), (1966080, 12, 15484), (2097152, 12, 15526), (2228224, 12, 15626), (2359296, 12, 15491), (2490368, 12, 15566), (2621440, 12, 15400), (2752512, 12, 15445), (2883584, 12, 15501), (3014656, 12, 15528), (3145728, 12, 15459), (3276800, 12, 15401), (3407872, 12, 15378), (3538944, 12, 15471), (3670016, 12, 15475), (3801088, 12, 15381), (3932160, 12, 15426), (4063232, 12, 15357)]
private lemma seg_2_ok : checkSeg 8388608 4194304 672 segSlices_2 = true := by decide +kernel
private lemma getP_sq_2 : 2 * (8388608 + 4194304) < getP 672 * getP 672 := by decide +kernel
private def segSlices_3 : List (ℕ × ℕ × ℕ) := [(0, 12, 15262), (131072, 12, 15387), (262144, 12, 15411), (393216, 12, 15333), (524288, 12, 15368), (655360, 12, 15354), (786432, 13, 30640), (1048576, 13, 30624), (1310720, 13, 30611), (1572864, 13, 30457), (1835008, 13, 30537), (2097152, 13, 30435), (2359296, 13, 30640), (2621440, 13, 30434), (2883584, 13, 30230), (3145728, 13, 30357), (3407872, 13, 30350), (3670016, 13, 30308), (3932160, 13, 30290)]
private lemma seg_3_ok : checkSeg 12582912 4194304 760 segSlices_3 = true := by decide +kernel
private lemma getP_sq_3 : 2 * (12582912 + 4194304) < getP 760 * getP 760 := by decide +kernel
private def segSlices_4 : List (ℕ × ℕ × ℕ) := [(0, 13, 30173), (262144, 13, 30110), (524288, 13, 30080), (786432, 13, 30203), (1048576, 13, 30100), (1310720, 13, 30126), (1572864, 13, 30102), (1835008, 13, 30072), (2097152, 13, 30063), (2359296, 13, 30071), (2621440, 13, 30101), (2883584, 13, 30017), (3145728, 13, 29951), (3407872, 13, 29917), (3670016, 13, 29819), (3932160, 13, 29807)]
private lemma seg_4_ok : checkSeg 16777216 4194304 840 segSlices_4 = true := by decide +kernel
private lemma getP_sq_4 : 2 * (16777216 + 4194304) < getP 840 * getP 840 := by decide +kernel
private def segSlices_5 : List (ℕ × ℕ × ℕ) := [(0, 13, 29896), (262144, 13, 29756), (524288, 13, 29852), (786432, 13, 29750), (1048576, 13, 29738), (1310720, 13, 29869), (1572864, 13, 29862), (1835008, 13, 29681), (2097152, 13, 29704), (2359296, 13, 29682), (2621440, 13, 29579), (2883584, 13, 29537), (3145728, 13, 29576), (3407872, 13, 29655), (3670016, 13, 29697), (3932160, 13, 29580)]
private lemma seg_5_ok : checkSeg 20971520 4194304 909 segSlices_5 = true := by decide +kernel
private lemma getP_sq_5 : 2 * (20971520 + 4194304) < getP 909 * getP 909 := by decide +kernel
private def segSlices_6 : List (ℕ × ℕ × ℕ) := [(0, 13, 29610), (262144, 13, 29477), (524288, 13, 29568), (786432, 13, 29442), (1048576, 13, 29499), (1310720, 13, 29466), (1572864, 13, 29412), (1835008, 13, 29313), (2097152, 14, 58805), (2621440, 14, 58836), (3145728, 14, 58836), (3670016, 14, 58575)]
private lemma seg_6_ok : checkSeg 25165824 4194304 971 segSlices_6 = true := by decide +kernel
private lemma getP_sq_6 : 2 * (25165824 + 4194304) < getP 971 * getP 971 := by decide +kernel
private def segSlices_7 : List (ℕ × ℕ × ℕ) := [(0, 14, 58533), (524288, 14, 58604), (1048576, 14, 58342), (1572864, 14, 58445), (2097152, 14, 58462), (2621440, 14, 58155), (3145728, 14, 58314), (3670016, 14, 58300)]
private lemma seg_7_ok : checkSeg 29360128 4194304 1028 segSlices_7 = true := by decide +kernel
private lemma getP_sq_7 : 2 * (29360128 + 4194304) < getP 1028 * getP 1028 := by decide +kernel
private def segSlices_8 : List (ℕ × ℕ × ℕ) := [(0, 14, 58234), (524288, 14, 58000), (1048576, 14, 58115), (1572864, 14, 57993), (2097152, 14, 58118), (2621440, 14, 57870), (3145728, 14, 57805), (3670016, 14, 57874)]
private lemma seg_8_ok : checkSeg 33554432 4194304 1081 segSlices_8 = true := by decide +kernel
private lemma getP_sq_8 : 2 * (33554432 + 4194304) < getP 1081 * getP 1081 := by decide +kernel
private def segSlices_9 : List (ℕ × ℕ × ℕ) := [(0, 14, 57762), (524288, 14, 57696), (1048576, 14, 57557), (1572864, 14, 57655), (2097152, 14, 57573), (2621440, 14, 57743), (3145728, 14, 57574), (3670016, 14, 57428)]
private lemma seg_9_ok : checkSeg 37748736 4194304 1135 segSlices_9 = true := by decide +kernel
private lemma getP_sq_9 : 2 * (37748736 + 4194304) < getP 1135 * getP 1135 := by decide +kernel
private def segSlices_10 : List (ℕ × ℕ × ℕ) := [(0, 14, 57309), (524288, 14, 57449), (1048576, 14, 57396), (1572864, 14, 57318), (2097152, 14, 57307), (2621440, 14, 57151), (3145728, 14, 57300), (3670016, 14, 57160)]
private lemma seg_10_ok : checkSeg 41943040 4194304 1185 segSlices_10 = true := by decide +kernel
private lemma getP_sq_10 : 2 * (41943040 + 4194304) < getP 1185 * getP 1185 := by decide +kernel
private def segSlices_11 : List (ℕ × ℕ × ℕ) := [(0, 14, 57048), (524288, 14, 57135), (1048576, 14, 57224), (1572864, 14, 57025), (2097152, 14, 57077), (2621440, 14, 57047), (3145728, 14, 56798), (3670016, 14, 56856)]
private lemma seg_11_ok : checkSeg 46137344 4194304 1231 segSlices_11 = true := by decide +kernel
private lemma getP_sq_11 : 2 * (46137344 + 4194304) < getP 1231 * getP 1231 := by decide +kernel
private def segSlices_12 : List (ℕ × ℕ × ℕ) := [(0, 14, 56902), (524288, 14, 57042), (1048576, 14, 56743), (1572864, 14, 56916), (2097152, 14, 56720), (2621440, 14, 56630), (3145728, 14, 56787), (3670016, 14, 56837)]
private lemma seg_12_ok : checkSeg 50331648 4194304 1277 segSlices_12 = true := by decide +kernel
private lemma getP_sq_12 : 2 * (50331648 + 4194304) < getP 1277 * getP 1277 := by decide +kernel
private def segSlices_13 : List (ℕ × ℕ × ℕ) := [(0, 14, 56852), (524288, 14, 56402), (1048576, 14, 56632), (1572864, 14, 56523), (2097152, 15, 112755), (3145728, 15, 112948)]
private lemma seg_13_ok : checkSeg 54525952 4194304 1316 segSlices_13 = true := by decide +kernel
private lemma getP_sq_13 : 2 * (54525952 + 4194304) < getP 1316 * getP 1316 := by decide +kernel
private def segSlices_14 : List (ℕ × ℕ × ℕ) := [(0, 15, 112654), (1048576, 15, 112678), (2097152, 15, 112596), (3145728, 15, 112609)]
private lemma seg_14_ok : checkSeg 58720256 4194304 1357 segSlices_14 = true := by decide +kernel
private lemma getP_sq_14 : 2 * (58720256 + 4194304) < getP 1357 * getP 1357 := by decide +kernel
private def segSlices_15 : List (ℕ × ℕ × ℕ) := [(0, 15, 112376), (1048576, 15, 112406), (2097152, 15, 112168), (3145728, 15, 111971)]
private lemma seg_15_ok : checkSeg 62914560 4194304 1393 segSlices_15 = true := by decide +kernel
private lemma getP_sq_15 : 2 * (62914560 + 4194304) < getP 1393 * getP 1393 := by decide +kernel
private def segSlices_16 : List (ℕ × ℕ × ℕ) := [(0, 15, 111932), (1048576, 15, 111931), (2097152, 15, 111847), (3145728, 15, 111770)]
private lemma seg_16_ok : checkSeg 67108864 4194304 1432 segSlices_16 = true := by decide +kernel
private lemma getP_sq_16 : 2 * (67108864 + 4194304) < getP 1432 * getP 1432 := by decide +kernel
private def segSlices_17 : List (ℕ × ℕ × ℕ) := [(0, 15, 111901), (1048576, 15, 111494), (2097152, 15, 111508), (3145728, 15, 111185)]
private lemma seg_17_ok : checkSeg 71303168 4194304 1469 segSlices_17 = true := by decide +kernel
private lemma getP_sq_17 : 2 * (71303168 + 4194304) < getP 1469 * getP 1469 := by decide +kernel
private def segSlices_18 : List (ℕ × ℕ × ℕ) := [(0, 15, 111256), (1048576, 15, 111247), (2097152, 15, 111225), (3145728, 15, 110951)]
private lemma seg_18_ok : checkSeg 75497472 4194304 1508 segSlices_18 = true := by decide +kernel
private lemma getP_sq_18 : 2 * (75497472 + 4194304) < getP 1508 * getP 1508 := by decide +kernel
private def segSlices_19 : List (ℕ × ℕ × ℕ) := [(0, 15, 111000), (1048576, 15, 111031), (2097152, 15, 110625), (3145728, 15, 110944)]
private lemma seg_19_ok : checkSeg 79691776 4194304 1541 segSlices_19 = true := by decide +kernel
private lemma getP_sq_19 : 2 * (79691776 + 4194304) < getP 1541 * getP 1541 := by decide +kernel
private def segSlices_20 : List (ℕ × ℕ × ℕ) := [(0, 15, 110821), (1048576, 15, 110722), (2097152, 15, 110630), (3145728, 15, 110456)]
private lemma seg_20_ok : checkSeg 83886080 4194304 1577 segSlices_20 = true := by decide +kernel
private lemma getP_sq_20 : 2 * (83886080 + 4194304) < getP 1577 * getP 1577 := by decide +kernel
private def segSlices_21 : List (ℕ × ℕ × ℕ) := [(0, 15, 110654), (1048576, 12, 13610)]
private lemma seg_21_ok : checkSeg 88080384 1179648 1585 segSlices_21 = true := by decide +kernel
private lemma getP_sq_21 : 2 * (88080384 + 1179648) < getP 1585 * getP 1585 := by decide +kernel

theorem main_bound :
    ∀ x : ℕ, 599 ≤ x → x < 178482302 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ))) := by
  have hseg_0 : (∀ x : ℕ, 4097 ≤ x → x ≤ 8388608 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 8388608 = 564163 :=
    segment_cover (baseIdx := 0) (L := 4194304) (numP := 418) (startOff := 2048) (startPi := 564)
      (by omega) (by omega) (by omega) getP_sq_0 (by omega) hpi_4096 seg_0_ok (by decide +kernel)
  have hseg_1 : (∀ x : ℕ, 8388609 ≤ x → x ≤ 16777216 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 16777216 = 1077871 :=
    segment_cover (baseIdx := 4194304) (L := 4194304) (numP := 564) (startOff := 0) (startPi := 564163)
      (by omega) (by omega) (by omega) getP_sq_1 (by omega) hseg_0.2 seg_1_ok (by decide +kernel)
  have hseg_2 : (∀ x : ℕ, 16777217 ≤ x → x ≤ 25165824 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 25165824 = 1575661 :=
    segment_cover (baseIdx := 8388608) (L := 4194304) (numP := 672) (startOff := 0) (startPi := 1077871)
      (by omega) (by omega) (by omega) getP_sq_2 (by omega) hseg_1.2 seg_2_ok (by decide +kernel)
  have hseg_3 : (∀ x : ℕ, 25165825 ≤ x → x ≤ 33554432 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 33554432 = 2063689 :=
    segment_cover (baseIdx := 12582912) (L := 4194304) (numP := 760) (startOff := 0) (startPi := 1575661)
      (by omega) (by omega) (by omega) getP_sq_3 (by omega) hseg_2.2 seg_3_ok (by decide +kernel)
  have hseg_4 : (∀ x : ℕ, 33554433 ≤ x → x ≤ 41943040 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 41943040 = 2544401 :=
    segment_cover (baseIdx := 16777216) (L := 4194304) (numP := 840) (startOff := 0) (startPi := 2063689)
      (by omega) (by omega) (by omega) getP_sq_4 (by omega) hseg_3.2 seg_4_ok (by decide +kernel)
  have hseg_5 : (∀ x : ℕ, 41943041 ≤ x → x ≤ 50331648 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 50331648 = 3019815 :=
    segment_cover (baseIdx := 20971520) (L := 4194304) (numP := 909) (startOff := 0) (startPi := 2544401)
      (by omega) (by omega) (by omega) getP_sq_5 (by omega) hseg_4.2 seg_5_ok (by decide +kernel)
  have hseg_6 : (∀ x : ℕ, 50331649 ≤ x → x ≤ 58720256 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 58720256 = 3490654 :=
    segment_cover (baseIdx := 25165824) (L := 4194304) (numP := 971) (startOff := 0) (startPi := 3019815)
      (by omega) (by omega) (by omega) getP_sq_6 (by omega) hseg_5.2 seg_6_ok (by decide +kernel)
  have hseg_7 : (∀ x : ℕ, 58720257 ≤ x → x ≤ 67108864 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 67108864 = 3957809 :=
    segment_cover (baseIdx := 29360128) (L := 4194304) (numP := 1028) (startOff := 0) (startPi := 3490654)
      (by omega) (by omega) (by omega) getP_sq_7 (by omega) hseg_6.2 seg_7_ok (by decide +kernel)
  have hseg_8 : (∀ x : ℕ, 67108865 ≤ x → x ≤ 75497472 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 75497472 = 4421818 :=
    segment_cover (baseIdx := 33554432) (L := 4194304) (numP := 1081) (startOff := 0) (startPi := 3957809)
      (by omega) (by omega) (by omega) getP_sq_8 (by omega) hseg_7.2 seg_8_ok (by decide +kernel)
  have hseg_9 : (∀ x : ℕ, 75497473 ≤ x → x ≤ 83886080 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 83886080 = 4882806 :=
    segment_cover (baseIdx := 37748736) (L := 4194304) (numP := 1135) (startOff := 0) (startPi := 4421818)
      (by omega) (by omega) (by omega) getP_sq_9 (by omega) hseg_8.2 seg_9_ok (by decide +kernel)
  have hseg_10 : (∀ x : ℕ, 83886081 ≤ x → x ≤ 92274688 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 92274688 = 5341196 :=
    segment_cover (baseIdx := 41943040) (L := 4194304) (numP := 1185) (startOff := 0) (startPi := 4882806)
      (by omega) (by omega) (by omega) getP_sq_10 (by omega) hseg_9.2 seg_10_ok (by decide +kernel)
  have hseg_11 : (∀ x : ℕ, 92274689 ≤ x → x ≤ 100663296 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 100663296 = 5797406 :=
    segment_cover (baseIdx := 46137344) (L := 4194304) (numP := 1231) (startOff := 0) (startPi := 5341196)
      (by omega) (by omega) (by omega) getP_sq_11 (by omega) hseg_10.2 seg_11_ok (by decide +kernel)
  have hseg_12 : (∀ x : ℕ, 100663297 ≤ x → x ≤ 109051904 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 109051904 = 6251983 :=
    segment_cover (baseIdx := 50331648) (L := 4194304) (numP := 1277) (startOff := 0) (startPi := 5797406)
      (by omega) (by omega) (by omega) getP_sq_12 (by omega) hseg_11.2 seg_12_ok (by decide +kernel)
  have hseg_13 : (∀ x : ℕ, 109051905 ≤ x → x ≤ 117440512 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 117440512 = 6704095 :=
    segment_cover (baseIdx := 54525952) (L := 4194304) (numP := 1316) (startOff := 0) (startPi := 6251983)
      (by omega) (by omega) (by omega) getP_sq_13 (by omega) hseg_12.2 seg_13_ok (by decide +kernel)
  have hseg_14 : (∀ x : ℕ, 117440513 ≤ x → x ≤ 125829120 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 125829120 = 7154632 :=
    segment_cover (baseIdx := 58720256) (L := 4194304) (numP := 1357) (startOff := 0) (startPi := 6704095)
      (by omega) (by omega) (by omega) getP_sq_14 (by omega) hseg_13.2 seg_14_ok (by decide +kernel)
  have hseg_15 : (∀ x : ℕ, 125829121 ≤ x → x ≤ 134217728 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 134217728 = 7603553 :=
    segment_cover (baseIdx := 62914560) (L := 4194304) (numP := 1393) (startOff := 0) (startPi := 7154632)
      (by omega) (by omega) (by omega) getP_sq_15 (by omega) hseg_14.2 seg_15_ok (by decide +kernel)
  have hseg_16 : (∀ x : ℕ, 134217729 ≤ x → x ≤ 142606336 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 142606336 = 8051033 :=
    segment_cover (baseIdx := 67108864) (L := 4194304) (numP := 1432) (startOff := 0) (startPi := 7603553)
      (by omega) (by omega) (by omega) getP_sq_16 (by omega) hseg_15.2 seg_16_ok (by decide +kernel)
  have hseg_17 : (∀ x : ℕ, 142606337 ≤ x → x ≤ 150994944 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 150994944 = 8497121 :=
    segment_cover (baseIdx := 71303168) (L := 4194304) (numP := 1469) (startOff := 0) (startPi := 8051033)
      (by omega) (by omega) (by omega) getP_sq_17 (by omega) hseg_16.2 seg_17_ok (by decide +kernel)
  have hseg_18 : (∀ x : ℕ, 150994945 ≤ x → x ≤ 159383552 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 159383552 = 8941800 :=
    segment_cover (baseIdx := 75497472) (L := 4194304) (numP := 1508) (startOff := 0) (startPi := 8497121)
      (by omega) (by omega) (by omega) getP_sq_18 (by omega) hseg_17.2 seg_18_ok (by decide +kernel)
  have hseg_19 : (∀ x : ℕ, 159383553 ≤ x → x ≤ 167772160 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 167772160 = 9385400 :=
    segment_cover (baseIdx := 79691776) (L := 4194304) (numP := 1541) (startOff := 0) (startPi := 8941800)
      (by omega) (by omega) (by omega) getP_sq_19 (by omega) hseg_18.2 seg_19_ok (by decide +kernel)
  have hseg_20 : (∀ x : ℕ, 167772161 ≤ x → x ≤ 176160768 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 176160768 = 9828029 :=
    segment_cover (baseIdx := 83886080) (L := 4194304) (numP := 1577) (startOff := 0) (startPi := 9385400)
      (by omega) (by omega) (by omega) getP_sq_20 (by omega) hseg_19.2 seg_20_ok (by decide +kernel)
  have hseg_21 : (∀ x : ℕ, 176160769 ≤ x → x ≤ 178520064 →
      (Nat.primeCounting x : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) * (1 + 3 / (2 * Real.log (x : ℝ)))) ∧
      Nat.primeCounting 178520064 = 9952293 :=
    segment_cover (baseIdx := 88080384) (L := 1179648) (numP := 1585) (startOff := 0) (startPi := 9828029)
      (by omega) (by omega) (by omega) getP_sq_21 (by omega) hseg_20.2 seg_21_ok (by decide +kernel)
  intro x h599 hlt
  by_cases h0 : x ≤ 4096
  · exact small_cover_and_4096.1 x h599 h0
  by_cases hs0 : x ≤ 8388608
  · exact hseg_0.1 x (by omega) hs0
  by_cases hs1 : x ≤ 16777216
  · exact hseg_1.1 x (by omega) hs1
  by_cases hs2 : x ≤ 25165824
  · exact hseg_2.1 x (by omega) hs2
  by_cases hs3 : x ≤ 33554432
  · exact hseg_3.1 x (by omega) hs3
  by_cases hs4 : x ≤ 41943040
  · exact hseg_4.1 x (by omega) hs4
  by_cases hs5 : x ≤ 50331648
  · exact hseg_5.1 x (by omega) hs5
  by_cases hs6 : x ≤ 58720256
  · exact hseg_6.1 x (by omega) hs6
  by_cases hs7 : x ≤ 67108864
  · exact hseg_7.1 x (by omega) hs7
  by_cases hs8 : x ≤ 75497472
  · exact hseg_8.1 x (by omega) hs8
  by_cases hs9 : x ≤ 83886080
  · exact hseg_9.1 x (by omega) hs9
  by_cases hs10 : x ≤ 92274688
  · exact hseg_10.1 x (by omega) hs10
  by_cases hs11 : x ≤ 100663296
  · exact hseg_11.1 x (by omega) hs11
  by_cases hs12 : x ≤ 109051904
  · exact hseg_12.1 x (by omega) hs12
  by_cases hs13 : x ≤ 117440512
  · exact hseg_13.1 x (by omega) hs13
  by_cases hs14 : x ≤ 125829120
  · exact hseg_14.1 x (by omega) hs14
  by_cases hs15 : x ≤ 134217728
  · exact hseg_15.1 x (by omega) hs15
  by_cases hs16 : x ≤ 142606336
  · exact hseg_16.1 x (by omega) hs16
  by_cases hs17 : x ≤ 150994944
  · exact hseg_17.1 x (by omega) hs17
  by_cases hs18 : x ≤ 159383552
  · exact hseg_18.1 x (by omega) hs18
  by_cases hs19 : x ≤ 167772160
  · exact hseg_19.1 x (by omega) hs19
  by_cases hs20 : x ≤ 176160768
  · exact hseg_20.1 x (by omega) hs20
  exact hseg_21.1 x (by omega) (by omega)

end OMA.P_oeis_a366274_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a366274_R1_H2_R1.H2 :=
  OMA.P_oeis_a366274_R1_H2_R1_H2.main_bound
