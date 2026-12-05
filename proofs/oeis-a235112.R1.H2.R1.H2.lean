import OMAReductions.R_oeis_a235112_R1_H2_R1

/-!
# Proof of `OMA.R_oeis_a235112_R1_H2_R1.H2`

Proves the finite Rosser–Schoenfeld upper bound on the `n`-th prime:
`∀ n : ℕ, 6 ≤ n → n < 6000000 → (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log n + Real.log (Real.log n))`
where `OMA.S_oeis_a235112.prime n = Nat.nth Nat.Prime (n - 1)`.

## Method
1. **Prime-counting to `n`-th prime bridge (`prime_le_of_le_primeCounting`):**
   If `1 ≤ n` and `n ≤ Nat.primeCounting x`, then `n - 1 < Nat.count Nat.Prime (x + 1)`, so
   `Nat.nth_lt_of_lt_count` yields `OMA.S_oeis_a235112.prime n ≤ x`.
2. **Strict rational `log + log log` lower bound (`log_lower_rat_lt`, `log_lower_rat_le`, `interval_bound`):**
   Applying `Real.log_two_gt_d9` (strict) and `Real.le_log_one_add_of_nonneg` at `k₁ = ⌊log₂ a⌋ ≥ 1`
   gives a strict rational lower bound `L₁ = p₁ / q₁ < Real.log a`, and applying the same bound at
   `k₂ = ⌊log₂ L₁⌋` gives `L₂ = p₂ / q₂ ≤ Real.log L₁ < Real.log (Real.log a)`. A pure `ℕ`
   cross-multiplied inequality `x * (q₁ * q₂) ≤ a * (p₁ * q₂ + p₂ * q₁)` together with
   `b ≤ Nat.primeCounting x` therefore certifies the strict bound on all `a ≤ n ≤ b`.
3. **Certified prime table (`pPacked`):**
   Bit-packed first `1,260` primes (`p_0 = 2 .. p_1259 = 10,271`, `10,247^2 > 104,857,600`),
   verified via short-circuiting trial division (`checkPrimes1260_true`).
4. **Segmented bit-packed odd-prime sieve (`sieveSegment`) + binary-folding popcount (`popFold`):**
   Covers `6 ≤ n ≤ 172` (`x ≤ 1,024`) via `27` small intervals and `173 ≤ n ≤ 6,025,009` via
   `25` independent segments of `2^21 = 2,097,152` odd bits (`4,194,304` integers each, reaching
   `104,857,600` with `π(104,857,600) = 6,025,009 ≥ 5,999,999`) across `211` dyadic slices.

## Attribution
- Root problem `oeis-a235112` (Sudharsan Rajendiran / OEIS A235112 / Emeric Deutsch) and parent
  reduction `oeis-a235112.R1.H2.R1`.
- Mathematical theorem: J. B. Rosser and L. Schoenfeld (1962), *Approximate formulas for some
  functions of prime numbers*, Illinois J. Math. 6(1), Theorem 2, (3.13).
- Segmented bit-packed odd-prime sieve (`sieveSegment`) and `O(log L)` binary-folding popcount
  (`popFold` / `popSlice`) adapted from `OeisA7918.conjecture2.R2.H2.R1.H2` (`@bdolan02`).
- Lean 4 formalization, prime-counting-to-`nth`-prime + `log + log log` certificate bridge, and
  kernel-checked 25-segment verification by `@bdolan02` (`Antigravity / Gemini`).
-/

namespace OMA.P_oeis_a235112_R1_H2_R1_H2

/- ### Part 1: Bit-Packed Certified Table of the First `1260` Primes -/

private def pPacked : ℕ := 91170011322312714540215327600878264389888647221415474270459310887132231045558576967200328347004116690791271101778068753877066417257577216222021524615736253310696352993929014516947321356243030764557524362483732803255333785509010575731298434662515412714237986430389795526918322018186747328385519861617155627165272922266355060317219413867849684559109625768791170859620595565185635959113763980978366017310772563599090043005716158112538733793778318035195997199415743683197908242601313598321288379170164827144883792931762445589056827516697909959869049522599659331196149639258360543949716106284586106879102639597908249454210737293603756695459681266404540484964484539627880525439326191151788306444375986405160829178969420628362419887067875958208175640844091363078952916555063212243625880090374423200890793807754850969148593978623210819011304512213448881000540162085155704876804210571386456459237779738400127203291630907322071355632603148436715069412958387969068686549888246826930783071953663714615433138090294659298105730183350833552171062384295912842790271755416970217233449496507368344545942600068276505464491148759779166487863577103609847238215731926265449104624994243959487750525405926694387081369971390887037466442801564152671882329044696901904025319726051358042745371693757302667339863973712557615545957406648813036443015245734895103668582729226598091387433760864957337245187866629290059148546365453842111668393872197712175296588917651441494626698381282704152781742179460426849135389545967946158986898210684955942979820820930740225485086431014396915878678001728789345294410225327939592638272332999956868649463877169723977367639025351446609092172796339181243992666351406352076027745455497001707205630134222524112086438761021824272907214170599443422072810817683186573340574791683451636576619082032796401294191218237535993931913588142813180473468350004476685438877731813442833394956441328835146326455452884233321233183917426142236641691646291715229962437490477086681075534783084259858805585461265358568923055153296592505693151245475178905440183876927421241674932520815713196624876189473973848304443110489989165960317868594697205455644960025012420852984851619619165911919774475229215116392629578536435135760997565998314849423166754880241632259197169734898188093761829720397063857441278407534383956736452962315607187393510129492206379646165749917404157632057789293750715365264617680708628316152291621767839146441785068954052732807011526146194331273525479775918545858851147544783334416717223144484458679856593780492929139316029951674806135891523997990002991794113665613480294089135121352118442022714373294916929261277939154926217810961566578381013734262764453622210439922688003362993326877569760165687364098233245128248426583485841717205930934221109215803424535479094754053540004452832815504491357654910370303928509147572814544457645535785410933806767077255605639653156918553523935128356979884454273383047878179877669839931837579891996390902273885178039078066636996717379153204609733871830846328077595177831804806227105925215955168507667089878118650448039141923280074377839991289482174127746804245128346739115209195968833646979922686800783795546849546721922404671060739037052386508641447771076775059650383165142377760140282587709310274953665050948817289547273247230240879222665727707969909443200596785760007494589995018261799295189501375804778779308271587130359036184463722390245933692382734441368646993934589901214040614404180134725624131736509142435642119329564810418787176417608574736889346392747203740478025243200216364544311009826399970742398894938521021467030601688330817758048566951962621247339294057617396554973321692390950732581905207299089106395939788811495182266502197452694625990483873218703859703869516531876011796163093950383883662586034712869585506519282025330995295903243895595399198867591548736551671619895051980824546554894452700907140964418988079486204636896535094985960056628159186152649249688000070997438902325532354495670382946648461120918669149374262837709945214534330197389398986805354548239008331863619721441440029092224309399209273788939802492065961701923172883901554173158609878673576548709081516211934143554133499191084655988287894049265017954897881509215565499621512502917549473269282735582996344782075116944798699671718238468222527976412974796985390049382030379290332574954164776228569531287430786183149720940144509442709103746747935541084705851550486670831280404387866038246616758500636915373438004551929982738253478592434538320863169840297659341720638026621231845624896310688584969847626062207122081382399896737849534948261851253901561952465350861999088909267044777599359215546666519351338919123102806577881374450172622782645910746824723529133927128777883398819832198159738906601405108717189786355776872437711863539668806504121216725539842934371519108403939211924986881351036027649558734445698872145131172885424910326580581121877803781928149507898558827568737153087428828257277161699354890042166980099951053555496608591395137973949508079053671648500421470961958840221980052815515335252470804182322298197705542445121886273764283334705329870831059648530541627106053417938925428346213084145695504878108423549672311682026370150493217938208044382626847565957192256416291537934192414945611046840805637685234151415876893687524765585112914205886780200526751529496123381221516100403097839552634581072178124646635396262451418387144172215410404954026946926488177701467272490905568957752303036299219294489508139081086162635397027384728289561567019964163648022799710809248337529922983890817668420605103858811532674832271255638322849293219619205229580659136833318096505149968061267019087072521888410298013527871420576385408873500533002495857652461093549294435026298672829288012931190261609859796754338618742278566152598723604986676748524002906645795351734260456759213542170254897413485959461496743139506531501932229281195365407555827929650570649176914484812833194649908429749458968397869979856815428671626214130987665185019725538400456074311082151747327131668494621732994530306930343630868985066894243875786012744563475529814304134111999993048584733197533186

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

private def checkPrimes1260 : Bool :=
  (getP 0 == 2) &&
  allRange (fun i =>
    if i == 0 then true
    else
      let prev := getP (i - 1)
      let cur := getP i
      decide (cur < 14400) && isPrimeSmall cur &&
      decide (prev < cur) && decide (cur - prev ≤ 64) &&
      allRange (fun x => !isPrimeSmall x) 6 (prev + 1) cur) 11 0 1260

private lemma checkPrimes1260_true : checkPrimes1260 = true := by decide +kernel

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
    ∀ i < 1260, (getP i).Prime ∧ Nat.count Nat.Prime (getP i) = i := by
  have hchk := checkPrimes1260_true
  unfold checkPrimes1260 at hchk
  rw [Bool.and_eq_true, beq_iff_eq] at hchk
  rcases hchk with ⟨hp0, hall⟩
  intro i
  induction i with
  | zero => intro _; rw [hp0]; exact ⟨Nat.prime_two, by decide⟩
  | succ i ih =>
    intro hi
    obtain ⟨hprev_p, hprev_c⟩ := ih (by omega)
    have hrow := allRange_spec _ 11 0 1260 (by decide) hall (i + 1) (by omega) hi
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

private lemma getP_eq_nth {i : ℕ} (hi : i < 1260) :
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
    geomMask p 22 cnt <<< off
  else 0

private def sieveSegment (baseIdx L numP : ℕ) : ℕ :=
  let full := (1 <<< L) - 1
  let comp0 := if baseIdx == 0 then 1 else 0
  let comp := (comp0 ||| orRange (fun j => segPrimeMask baseIdx L (getP j)) 11 1 numP) &&& full
  full ^^^ comp

private lemma segPrimeMask_testBit {baseIdx L p i : ℕ}
    (hp_prime : p.Prime) (hp_ge3 : 3 ≤ p) (hL : L ≤ 2097152) (hi : i < L) :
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
        geomMask p 22 ((L - 1 - (firstIdx - baseIdx)) / p + 1) <<< (firstIdx - baseIdx)
      else 0 := rfl
  rw [hmask_def]
  constructor
  · intro htb
    split_ifs at htb with hflt
    · rw [testBit_shiftLeft_nat, Bool.and_eq_true, decide_eq_true_eq] at htb
      rcases htb with ⟨hle, hgm⟩
      have hcnt_lt : (L - 1 - (firstIdx - baseIdx)) / p + 1 < 2 ^ 22 := by
        have := Nat.div_le_self (L - 1 - (firstIdx - baseIdx)) p; omega
      rw [geomMask_testBit p (by omega) 22 _ _ hcnt_lt] at hgm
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
    have hcnt_lt : (L - 1 - (firstIdx - baseIdx)) / p + 1 < 2 ^ 22 := by
      have := Nat.div_le_self (L - 1 - (firstIdx - baseIdx)) p; omega
    rw [geomMask_testBit p (by omega) 22 _ _ hcnt_lt]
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
    (hnumP1 : 1 ≤ numP) (hnumP : numP < 1260) (hL : L ≤ 2097152)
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
    (hnumP1 : 1 ≤ numP) (hnumP : numP < 1260) (hL : L ≤ 2097152)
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

/- ### Part 4: Prime-Counting -> `nth`-Prime Bridge & Strict Rational `log + log log` Bound -/

private lemma prime_le_of_le_primeCounting {n x : ℕ} (hn : 1 ≤ n)
    (h : n ≤ Nat.primeCounting x) :
    OMA.S_oeis_a235112.prime n ≤ x := by
  rw [Nat.primeCounting, Nat.primeCounting'] at h
  have hlt : n - 1 < Nat.count Nat.Prime (x + 1) := by omega
  have hnth : Nat.nth Nat.Prime (n - 1) < x + 1 := Nat.nth_lt_of_lt_count hlt
  unfold OMA.S_oeis_a235112.prime
  omega

private def logNum (p q k : ℕ) : ℕ :=
  6931471803 * k * (p + 2 ^ k * q) + 20000000000 * (p - 2 ^ k * q)

private def logDen (p q k : ℕ) : ℕ :=
  10000000000 * (p + 2 ^ k * q)

private lemma log_lower_rat_aux {p q k : ℕ} (hq : 0 < q) (hk : 2 ^ k * q ≤ p) :
    ((logNum p q k : ℕ) : ℝ) / ((logDen p q k : ℕ) : ℝ) =
      (k : ℝ) * ((6931471803 : ℝ) / 10000000000) +
        2 * (((p : ℝ) / (q : ℝ) - (2 ^ k : ℝ)) / (2 ^ k : ℝ)) /
          ((((p : ℝ) / (q : ℝ) - (2 ^ k : ℝ)) / (2 ^ k : ℝ)) + 2) := by
  unfold logNum logDen
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hp2_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hsub_cast : ((p - 2 ^ k * q : ℕ) : ℝ) = (p : ℝ) - ((2 ^ k * q : ℕ) : ℝ) :=
    Nat.cast_sub hk
  have hden_pos : (0 : ℝ) < (p : ℝ) + (2 ^ k : ℝ) * (q : ℝ) := by positivity
  have h2kq_pos : (0 : ℝ) < (2 ^ k : ℝ) * (q : ℝ) := mul_pos hp2_pos hq_pos
  have hx2 : (((p : ℝ) / (q : ℝ) - (2 ^ k : ℝ)) / (2 ^ k : ℝ)) + 2 =
      ((p : ℝ) + (2 ^ k : ℝ) * (q : ℝ)) / ((2 ^ k : ℝ) * (q : ℝ)) := by
    field_simp; ring
  rw [hx2]
  push_cast [hsub_cast]
  field_simp
  ring

private lemma log_lower_rat_le {p q k : ℕ} (hq : 0 < q) (hk : 2 ^ k * q ≤ p) :
    ((logNum p q k : ℕ) : ℝ) / ((logDen p q k : ℕ) : ℝ) ≤ Real.log ((p : ℝ) / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hp2_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hle_R : (2 ^ k : ℝ) * (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hk
  set x : ℝ := ((p : ℝ) / (q : ℝ) - (2 ^ k : ℝ)) / (2 ^ k : ℝ)
  have hx0 : 0 ≤ x := by
    apply div_nonneg _ hp2_pos.le
    rw [sub_nonneg, le_div_iff₀ hq_pos]
    exact hle_R
  have h1x : 1 + x = ((p : ℝ) / (q : ℝ)) / (2 ^ k : ℝ) := by
    simp only [x]; field_simp; ring
  have hlog_split : Real.log ((p : ℝ) / (q : ℝ)) = (k : ℝ) * Real.log 2 + Real.log (1 + x) := by
    have hy_eq : (p : ℝ) / (q : ℝ) = (2 ^ k : ℝ) * (1 + x) := by
      rw [h1x]; field_simp
    conv_lhs => rw [hy_eq]
    rw [Real.log_mul hp2_pos.ne' (by linarith : (1 + x) ≠ 0), Real.log_pow]
  have hlog2 : (6931471803 : ℝ) / 10000000000 ≤ Real.log 2 := by
    have h := Real.log_two_gt_d9; linarith
  have hlog1x : 2 * x / (x + 2) ≤ Real.log (1 + x) := Real.le_log_one_add_of_nonneg hx0
  rw [log_lower_rat_aux hq hk, hlog_split]
  have hk_mul : (k : ℝ) * ((6931471803 : ℝ) / 10000000000) ≤ (k : ℝ) * Real.log 2 :=
    mul_le_mul_of_nonneg_left hlog2 (Nat.cast_nonneg k)
  linarith

private lemma log_lower_rat_lt {p q k : ℕ} (hq : 0 < q) (hk1 : 1 ≤ k) (hk : 2 ^ k * q ≤ p) :
    ((logNum p q k : ℕ) : ℝ) / ((logDen p q k : ℕ) : ℝ) < Real.log ((p : ℝ) / (q : ℝ)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast hq
  have hp2_pos : (0 : ℝ) < (2 ^ k : ℝ) := by positivity
  have hle_R : (2 ^ k : ℝ) * (q : ℝ) ≤ (p : ℝ) := by exact_mod_cast hk
  set x : ℝ := ((p : ℝ) / (q : ℝ) - (2 ^ k : ℝ)) / (2 ^ k : ℝ)
  have hx0 : 0 ≤ x := by
    apply div_nonneg _ hp2_pos.le
    rw [sub_nonneg, le_div_iff₀ hq_pos]
    exact hle_R
  have h1x : 1 + x = ((p : ℝ) / (q : ℝ)) / (2 ^ k : ℝ) := by
    simp only [x]; field_simp; ring
  have hlog_split : Real.log ((p : ℝ) / (q : ℝ)) = (k : ℝ) * Real.log 2 + Real.log (1 + x) := by
    have hy_eq : (p : ℝ) / (q : ℝ) = (2 ^ k : ℝ) * (1 + x) := by
      rw [h1x]; field_simp
    conv_lhs => rw [hy_eq]
    rw [Real.log_mul hp2_pos.ne' (by linarith : (1 + x) ≠ 0), Real.log_pow]
  have hlog2 : (6931471803 : ℝ) / 10000000000 < Real.log 2 := by
    have h := Real.log_two_gt_d9; linarith
  have hlog1x : 2 * x / (x + 2) ≤ Real.log (1 + x) := Real.le_log_one_add_of_nonneg hx0
  rw [log_lower_rat_aux hq hk, hlog_split]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_mul : (k : ℝ) * ((6931471803 : ℝ) / 10000000000) < (k : ℝ) * Real.log 2 :=
    mul_lt_mul_of_pos_left hlog2 hk_pos
  linarith

private def intervalCert (a x k1 k2 : ℕ) : Bool :=
  let p1 := logNum a 1 k1
  let q1 := logDen a 1 k1
  let p2 := logNum p1 q1 k2
  let q2 := logDen p1 q1 k2
  decide (6 ≤ a) &&
  decide (1 ≤ k1) &&
  decide (2 ^ k1 ≤ a) &&
  decide (2 ^ k2 * q1 ≤ p1) &&
  decide (x * (q1 * q2) ≤ a * (p1 * q2 + p2 * q1))

private lemma interval_bound {a b x k1 k2 : ℕ}
    (hcert : intervalCert a x k1 k2 = true)
    (hb : b ≤ Nat.primeCounting x) :
    ∀ n : ℕ, a ≤ n → n ≤ b →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ))) := by
  unfold intervalCert at hcert
  dsimp only at hcert
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hcert
  rcases hcert with ⟨⟨⟨⟨ha6, hk1⟩, h2k1⟩, h2k2⟩, hineq⟩
  set p1 := logNum a 1 k1
  set q1 := logDen a 1 k1
  set p2 := logNum p1 q1 k2
  set q2 := logDen p1 q1 k2
  have hq1_pos_nat : 0 < q1 := by unfold q1 logDen; positivity
  have hq2_pos_nat : 0 < q2 := by unfold q2 logDen; positivity
  have hq1_pos : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast hq1_pos_nat
  have hq2_pos : (0 : ℝ) < (q2 : ℝ) := by exact_mod_cast hq2_pos_nat
  have hL1_lt : (p1 : ℝ) / (q1 : ℝ) < Real.log (a : ℝ) := by
    have h := log_lower_rat_lt (p := a) (q := 1) (k := k1) (by omega) hk1 (by simpa using h2k1)
    simpa [p1, q1] using h
  have hL1_ge1 : (1 : ℝ) ≤ (p1 : ℝ) / (q1 : ℝ) := by
    rw [one_le_div hq1_pos]
    have hpow : 1 ≤ 2 ^ k2 := Nat.one_le_two_pow
    have hqp : q1 ≤ p1 := le_trans (by simpa using Nat.mul_le_mul_right q1 hpow) h2k2
    exact_mod_cast hqp
  have hL1_pos : (0 : ℝ) < (p1 : ℝ) / (q1 : ℝ) := by linarith
  have hlog_a_pos : 0 < Real.log (a : ℝ) := lt_trans hL1_pos hL1_lt
  have hL2_le : (p2 : ℝ) / (q2 : ℝ) ≤ Real.log ((p1 : ℝ) / (q1 : ℝ)) :=
    log_lower_rat_le hq1_pos_nat h2k2
  have hL2_lt : (p2 : ℝ) / (q2 : ℝ) < Real.log (Real.log (a : ℝ)) :=
    lt_of_le_of_lt hL2_le (Real.log_lt_log hL1_pos hL1_lt)
  have hL2_nonneg : (0 : ℝ) ≤ (p2 : ℝ) / (q2 : ℝ) := by positivity
  have hsum_pos : 0 < Real.log (a : ℝ) + Real.log (Real.log (a : ℝ)) := by linarith
  have hineq_R : (x : ℝ) * ((q1 : ℝ) * (q2 : ℝ)) ≤
      (a : ℝ) * ((p1 : ℝ) * (q2 : ℝ) + (p2 : ℝ) * (q1 : ℝ)) := by
    exact_mod_cast hineq
  have hx_le : (x : ℝ) ≤ (a : ℝ) * ((p1 : ℝ) / (q1 : ℝ) + (p2 : ℝ) / (q2 : ℝ)) := by
    have hadd : (p1 : ℝ) / (q1 : ℝ) + (p2 : ℝ) / (q2 : ℝ) =
        ((p1 : ℝ) * (q2 : ℝ) + (p2 : ℝ) * (q1 : ℝ)) / ((q1 : ℝ) * (q2 : ℝ)) := by
      field_simp
    rw [hadd, ← mul_div_assoc, le_div_iff₀ (mul_pos hq1_pos hq2_pos)]
    exact hineq_R
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (by omega : 0 < a)
  have hx_lt_a : (x : ℝ) < (a : ℝ) * (Real.log (a : ℝ) + Real.log (Real.log (a : ℝ))) := by
    have hstrict : (p1 : ℝ) / (q1 : ℝ) + (p2 : ℝ) / (q2 : ℝ) <
        Real.log (a : ℝ) + Real.log (Real.log (a : ℝ)) := by linarith
    exact lt_of_le_of_lt hx_le (mul_lt_mul_of_pos_left hstrict ha_pos)
  intro n han hnb
  have hprime_le : OMA.S_oeis_a235112.prime n ≤ x :=
    prime_le_of_le_primeCounting (by omega) (le_trans hnb hb)
  have hprime_R : (OMA.S_oeis_a235112.prime n : ℝ) ≤ (x : ℝ) := by exact_mod_cast hprime_le
  have hlog_le : Real.log (a : ℝ) ≤ Real.log (n : ℝ) :=
    Real.log_le_log ha_pos (Nat.cast_le.mpr han)
  have hloglog_le : Real.log (Real.log (a : ℝ)) ≤ Real.log (Real.log (n : ℝ)) :=
    Real.log_le_log hlog_a_pos hlog_le
  have hmono : (a : ℝ) * (Real.log (a : ℝ) + Real.log (Real.log (a : ℝ))) ≤
      (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ))) :=
    mul_le_mul (Nat.cast_le.mpr han) (by linarith) hsum_pos.le (Nat.cast_nonneg n)
  linarith

/- ### Part 5: Verified Segment-List Checkers & Small Range `[6, 172]` -/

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
      let x := 2 * (baseIdx + off + w)
      let a := curPi + 1
      let k1 := Nat.log2 a
      let p1 := logNum a 1 k1
      let q1 := logDen a 1 k1
      let k2 := Nat.log2 (p1 / q1)
      (off == curOff) && decide (m ≤ 26) && decide (off + w ≤ L) &&
      intervalCert a x k1 k2 &&
      checkSegCerts baseIdx L (off + w) (curPi + cnt) endPi rest

private lemma segment_cover_aux {baseIdx numP : ℕ}
    (hnumP1 : 1 ≤ numP) (hnumP : numP < 1260)
    (hsq_top : 2 * (baseIdx + 2097152) < getP numP * getP numP) :
    ∀ (slices : List (ℕ × ℕ × ℕ)) (curOff curPi endPi : ℕ),
      1 ≤ baseIdx + curOff →
      Nat.primeCounting (2 * (baseIdx + curOff)) = curPi →
      checkSegLoop (sieveSegment baseIdx 2097152 numP) slices = true →
      checkSegCerts baseIdx 2097152 curOff curPi endPi slices = true →
      (∀ n : ℕ, curPi < n → n ≤ endPi →
        (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting (2 * (baseIdx + 2097152)) = endPi := by
  intro slices
  induction slices with
  | nil =>
    intro curOff curPi endPi _ hpi _ hcert
    unfold checkSegCerts at hcert
    rw [Bool.and_eq_true, beq_iff_eq, beq_iff_eq] at hcert
    rcases hcert with ⟨hoff, hcp⟩
    subst hoff; subst hcp
    exact ⟨fun n h1 h2 => by omega, hpi⟩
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
    have hnext_pi : Nat.primeCounting (2 * (baseIdx + off + 32 * 2 ^ m)) = curPi + cnt := by
      have hstep := primeCounting_add_of_sieveSegment (L := 2097152) hnumP1 hnumP le_rfl hsq_top hm26 hpos hfit
      rw [hstep, hpi, hpop]
    have hnext_pi' : Nat.primeCounting (2 * (baseIdx + (off + 32 * 2 ^ m))) = curPi + cnt := by
      rw [show baseIdx + (off + 32 * 2 ^ m) = baseIdx + off + 32 * 2 ^ m by omega]; exact hnext_pi
    obtain ⟨htl_cov, htl_end⟩ := ih (off + 32 * 2 ^ m) (curPi + cnt) endPi (by omega) hnext_pi' hloop_tl hcert_tl
    refine ⟨fun n h1 h2 => ?_, htl_end⟩
    by_cases hle : n ≤ curPi + cnt
    · exact interval_bound hic (le_of_eq hnext_pi.symm) n (by omega) hle
    · exact htl_cov n (by omega) h2

private lemma segment_cover {baseIdx numP startOff startPi endPi : ℕ}
    {slices : List (ℕ × ℕ × ℕ)}
    (hnumP1 : 1 ≤ numP) (hnumP : numP < 1260)
    (hsq_top : 2 * (baseIdx + 2097152) < getP numP * getP numP)
    (hpos : 1 ≤ baseIdx + startOff)
    (hpi : Nat.primeCounting (2 * (baseIdx + startOff)) = startPi)
    (hseg : checkSeg baseIdx 2097152 numP slices = true)
    (hcert : checkSegCerts baseIdx 2097152 startOff startPi endPi slices = true) :
    (∀ n : ℕ, startPi < n → n ≤ endPi →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
    Nat.primeCounting (2 * (baseIdx + 2097152)) = endPi :=
  segment_cover_aux hnumP1 hnumP hsq_top slices startOff startPi endPi hpos hpi hseg hcert

private def countPrimesFast : ℕ → ℕ
  | 0 => 0
  | n + 1 => countPrimesFast n + if isPrimeSmall (n + 1) then 1 else 0

private lemma countPrimesFast_eq (n : ℕ) :
    countPrimesFast n = ((Finset.range (n + 1)).filter fun x => isPrimeSmall x = true).card := by
  induction n with
  | zero => decide
  | succ n ih =>
    unfold countPrimesFast
    rw [Finset.range_add_one (n := n + 1), Finset.filter_insert, ih]
    by_cases h : isPrimeSmall (n + 1) = true
    · rw [if_pos h, if_pos h, Finset.card_insert_of_notMem (by simp)]
    · rw [if_neg h, if_neg h, add_zero]

private lemma countPrimesFast_eq_primeCounting {n : ℕ} (hn : n < 14400) :
    countPrimesFast n = Nat.primeCounting n := by
  rw [countPrimesFast_eq, Nat.primeCounting, Nat.primeCounting', Nat.count_eq_card_filter_range]
  congr 1; ext x
  simp only [Finset.mem_filter, Finset.mem_range]
  constructor
  · rintro ⟨hx, h⟩; exact ⟨hx, (isPrimeSmall_iff (by omega)).mp h⟩
  · rintro ⟨hx, h⟩; exact ⟨hx, (isPrimeSmall_iff (by omega)).mpr h⟩

private lemma hpi_1024 : Nat.primeCounting 1024 = 172 := by
  rw [← countPrimesFast_eq_primeCounting (by omega)]; decide +kernel

private def smallIntervals : List (ℕ × ℕ × ℕ × ℕ × ℕ) := [(6, 6, 14, 2, 0), (7, 7, 17, 2, 0), (8, 8, 22, 3, 1), (9, 9, 26, 3, 1), (10, 11, 31, 3, 1), (12, 12, 40, 3, 1), (13, 14, 45, 3, 1), (15, 16, 55, 3, 1), (17, 18, 65, 4, 1), (19, 21, 76, 4, 1), (22, 24, 92, 4, 1), (25, 29, 109, 4, 1), (30, 33, 137, 4, 1), (34, 37, 162, 5, 1), (38, 42, 186, 5, 1), (43, 47, 217, 5, 1), (48, 53, 249, 5, 1), (54, 61, 287, 5, 1), (62, 68, 341, 5, 2), (69, 77, 391, 6, 2), (78, 87, 454, 6, 2), (88, 99, 525, 6, 2), (100, 111, 612, 6, 2), (112, 125, 700, 6, 2), (126, 139, 804, 6, 2), (140, 156, 915, 7, 2), (157, 172, 1024, 7, 2)]

private def checkSmallChain : ℕ → List (ℕ × ℕ × ℕ × ℕ × ℕ) → Bool
  | cur, [] => cur == 173
  | cur, (a, b, x, k1, k2) :: rest =>
      (a == cur) && decide (x < 14400) && decide (b ≤ countPrimesFast x) &&
      intervalCert a x k1 k2 && checkSmallChain (b + 1) rest

private lemma checkSmallChain_true : checkSmallChain 6 smallIntervals = true := by decide +kernel

private lemma small_cover_aux :
    ∀ (L : List (ℕ × ℕ × ℕ × ℕ × ℕ)) (cur : ℕ),
      checkSmallChain cur L = true →
      ∀ n : ℕ, cur ≤ n → n ≤ 172 →
        (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ))) := by
  intro L
  induction L with
  | nil =>
    intro cur hchk n h1 h2
    unfold checkSmallChain at hchk; rw [beq_iff_eq] at hchk; omega
  | cons hd tl ih =>
    rcases hd with ⟨a, b, x, k1, k2⟩
    intro cur hchk n h1 h2
    unfold checkSmallChain at hchk
    rw [Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
        beq_iff_eq, decide_eq_true_eq, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨ha_eq, hx_lt⟩, hb_le⟩, hic⟩, htl⟩
    subst ha_eq
    have hb : b ≤ Nat.primeCounting x := by
      rwa [← countPrimesFast_eq_primeCounting hx_lt]
    by_cases hle : n ≤ b
    · exact interval_bound hic hb n h1 hle
    · exact ih (b + 1) htl n (by omega) h2

private lemma small_cover :
    ∀ n : ℕ, 6 ≤ n → n ≤ 172 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ))) :=
  small_cover_aux smallIntervals 6 checkSmallChain_true

/- ### Part 6: The `25` Kernel-Checked Sieve Segments Covering `173 ≤ n ≤ 6,025,009` -/

private def segSlices_0 : List (ℕ × ℕ × ℕ) := [(512, 1, 18), (576, 1, 17), (640, 1, 15), (704, 1, 20), (768, 1, 19), (832, 1, 17), (896, 2, 31), (1024, 2, 33), (1152, 2, 33), (1280, 2, 34), (1408, 2, 30), (1536, 2, 29), (1664, 2, 34), (1792, 2, 30), (1920, 2, 32), (2048, 3, 59), (2304, 3, 62), (2560, 3, 54), (2816, 3, 62), (3072, 3, 56), (3328, 3, 59), (3584, 3, 57), (3840, 3, 55), (4096, 3, 56), (4352, 3, 58), (4608, 4, 112), (5120, 4, 108), (5632, 4, 107), (6144, 4, 111), (6656, 4, 101), (7168, 4, 113), (7680, 4, 106), (8192, 4, 102), (8704, 4, 108), (9216, 4, 95), (9728, 4, 107), (10240, 5, 205), (11264, 5, 208), (12288, 5, 193), (13312, 5, 206), (14336, 5, 190), (15360, 5, 198), (16384, 5, 204), (17408, 5, 192), (18432, 5, 190), (19456, 5, 190), (20480, 5, 207), (21504, 5, 183), (22528, 6, 373), (24576, 6, 381), (26624, 6, 382), (28672, 6, 365), (30720, 6, 363), (32768, 6, 364), (34816, 6, 375), (36864, 6, 368), (38912, 6, 360), (40960, 6, 354), (43008, 6, 364), (45056, 7, 712), (49152, 7, 712), (53248, 7, 695), (57344, 7, 708), (61440, 7, 697), (65536, 7, 690), (69632, 7, 690), (73728, 7, 696), (77824, 7, 672), (81920, 7, 671), (86016, 7, 687), (90112, 7, 675), (94208, 7, 672), (98304, 8, 1341), (106496, 8, 1334), (114688, 8, 1316), (122880, 8, 1305), (131072, 8, 1318), (139264, 8, 1289), (147456, 8, 1292), (155648, 8, 1324), (163840, 8, 1281), (172032, 8, 1285), (180224, 8, 1266), (188416, 8, 1280), (196608, 8, 1244), (204800, 8, 1272), (212992, 9, 2517), (229376, 9, 2515), (245760, 9, 2507), (262144, 9, 2468), (278528, 9, 2482), (294912, 9, 2465), (311296, 9, 2423), (327680, 9, 2444), (344064, 9, 2424), (360448, 9, 2413), (376832, 9, 2437), (393216, 9, 2402), (409600, 9, 2415), (425984, 9, 2406), (442368, 9, 2378), (458752, 10, 4732), (491520, 10, 4746), (524288, 10, 4731), (557056, 10, 4709), (589824, 10, 4648), (622592, 10, 4673), (655360, 10, 4621), (688128, 10, 4649), (720896, 10, 4644), (753664, 10, 4568), (786432, 10, 4573), (819200, 10, 4572), (851968, 10, 4524), (884736, 10, 4587), (917504, 11, 9081), (983040, 11, 9006), (1048576, 11, 8987), (1114112, 11, 8916), (1179648, 11, 8906), (1245184, 11, 8888), (1310720, 11, 8859), (1376256, 11, 8847), (1441792, 11, 8793), (1507328, 11, 8742), (1572864, 11, 8821), (1638400, 11, 8699), (1703936, 11, 8618), (1769472, 11, 8691), (1835008, 11, 8677), (1900544, 11, 8682), (1966080, 12, 17210)]
private lemma seg_0_ok : checkSeg 0 2097152 309 segSlices_0 = true := by decide +kernel
private lemma seg_0_cert : checkSegCerts 0 2097152 512 172 295947 segSlices_0 = true := by decide +kernel
private lemma getP_sq_0 : 2 * (0 + 2097152) < getP 309 * getP 309 := by decide +kernel
private def segSlices_1 : List (ℕ × ℕ × ℕ) := [(0, 12, 17138), (131072, 12, 17092), (262144, 12, 17082), (393216, 12, 16936), (524288, 12, 16918), (655360, 12, 16793), (786432, 12, 16865), (917504, 12, 16731), (1048576, 12, 16680), (1179648, 12, 16699), (1310720, 12, 16734), (1441792, 12, 16562), (1572864, 12, 16528), (1703936, 12, 16547), (1835008, 12, 16460), (1966080, 12, 16451)]
private lemma seg_1_ok : checkSeg 2097152 2097152 418 segSlices_1 = true := by decide +kernel
private lemma seg_1_cert : checkSegCerts 2097152 2097152 0 295947 564163 segSlices_1 = true := by decide +kernel
private lemma getP_sq_1 : 2 * (2097152 + 2097152) < getP 418 * getP 418 := by decide +kernel
private def segSlices_2 : List (ℕ × ℕ × ℕ) := [(0, 13, 32853), (262144, 13, 32670), (524288, 13, 32540), (786432, 13, 32490), (1048576, 13, 32412), (1310720, 13, 32273), (1572864, 13, 32251), (1835008, 13, 32097)]
private lemma seg_2_ok : checkSeg 4194304 2097152 497 segSlices_2 = true := by decide +kernel
private lemma seg_2_cert : checkSegCerts 4194304 2097152 0 564163 823749 segSlices_2 = true := by decide +kernel
private lemma getP_sq_2 : 2 * (4194304 + 2097152) < getP 497 * getP 497 := by decide +kernel
private def segSlices_3 : List (ℕ × ℕ × ℕ) := [(0, 13, 31983), (262144, 13, 31910), (524288, 13, 31910), (786432, 13, 31799), (1048576, 13, 31678), (1310720, 13, 31704), (1572864, 13, 31591), (1835008, 13, 31547)]
private lemma seg_3_ok : checkSeg 6291456 2097152 564 segSlices_3 = true := by decide +kernel
private lemma seg_3_cert : checkSegCerts 6291456 2097152 0 823749 1077871 segSlices_3 = true := by decide +kernel
private lemma getP_sq_3 : 2 * (6291456 + 2097152) < getP 564 * getP 564 := by decide +kernel
private def segSlices_4 : List (ℕ × ℕ × ℕ) := [(0, 13, 31505), (262144, 13, 31503), (524288, 14, 62690), (1048576, 14, 62442), (1572864, 14, 62219)]
private lemma seg_4_ok : checkSeg 8388608 2097152 619 segSlices_4 = true := by decide +kernel
private lemma seg_4_cert : checkSegCerts 8388608 2097152 0 1077871 1328230 segSlices_4 = true := by decide +kernel
private lemma getP_sq_4 : 2 * (8388608 + 2097152) < getP 619 * getP 619 := by decide +kernel
private def segSlices_5 : List (ℕ × ℕ × ℕ) := [(0, 14, 62209), (524288, 14, 61874), (1048576, 14, 61709), (1572864, 14, 61639)]
private lemma seg_5_ok : checkSeg 10485760 2097152 672 segSlices_5 = true := by decide +kernel
private lemma seg_5_cert : checkSegCerts 10485760 2097152 0 1328230 1575661 segSlices_5 = true := by decide +kernel
private lemma getP_sq_5 : 2 * (10485760 + 2097152) < getP 672 * getP 672 := by decide +kernel
private def segSlices_6 : List (ℕ × ℕ × ℕ) := [(0, 14, 61393), (524288, 14, 61362), (1048576, 14, 61235), (1572864, 14, 60994)]
private lemma seg_6_ok : checkSeg 12582912 2097152 715 segSlices_6 = true := by decide +kernel
private lemma seg_6_cert : checkSegCerts 12582912 2097152 0 1575661 1820645 segSlices_6 = true := by decide +kernel
private lemma getP_sq_6 : 2 * (12582912 + 2097152) < getP 715 * getP 715 := by decide +kernel
private def segSlices_7 : List (ℕ × ℕ × ℕ) := [(0, 14, 61075), (524288, 14, 60664), (1048576, 14, 60707), (1572864, 14, 60598)]
private lemma seg_7_ok : checkSeg 14680064 2097152 760 segSlices_7 = true := by decide +kernel
private lemma seg_7_cert : checkSegCerts 14680064 2097152 0 1820645 2063689 segSlices_7 = true := by decide +kernel
private lemma getP_sq_7 : 2 * (14680064 + 2097152) < getP 760 * getP 760 := by decide +kernel
private def segSlices_8 : List (ℕ × ℕ × ℕ) := [(0, 14, 60283), (524288, 14, 60283), (1048576, 14, 60226), (1572864, 14, 60174)]
private lemma seg_8_ok : checkSeg 16777216 2097152 801 segSlices_8 = true := by decide +kernel
private lemma seg_8_cert : checkSegCerts 16777216 2097152 0 2063689 2304655 segSlices_8 = true := by decide +kernel
private lemma getP_sq_8 : 2 * (16777216 + 2097152) < getP 801 * getP 801 := by decide +kernel
private def segSlices_9 : List (ℕ × ℕ × ℕ) := [(0, 15, 120252), (1048576, 15, 119494)]
private lemma seg_9_ok : checkSeg 18874368 2097152 840 segSlices_9 = true := by decide +kernel
private lemma seg_9_cert : checkSegCerts 18874368 2097152 0 2304655 2544401 segSlices_9 = true := by decide +kernel
private lemma getP_sq_9 : 2 * (18874368 + 2097152) < getP 840 * getP 840 := by decide +kernel
private def segSlices_10 : List (ℕ × ℕ × ℕ) := [(0, 15, 119254), (1048576, 15, 119150)]
private lemma seg_10_ok : checkSeg 20971520 2097152 874 segSlices_10 = true := by decide +kernel
private lemma seg_10_cert : checkSegCerts 20971520 2097152 0 2544401 2782805 segSlices_10 = true := by decide +kernel
private lemma getP_sq_10 : 2 * (20971520 + 2097152) < getP 874 * getP 874 := by decide +kernel
private def segSlices_11 : List (ℕ × ℕ × ℕ) := [(0, 15, 118502), (1048576, 15, 118508)]
private lemma seg_11_ok : checkSeg 23068672 2097152 909 segSlices_11 = true := by decide +kernel
private lemma seg_11_cert : checkSegCerts 23068672 2097152 0 2782805 3019815 segSlices_11 = true := by decide +kernel
private lemma getP_sq_11 : 2 * (23068672 + 2097152) < getP 909 * getP 909 := by decide +kernel
private def segSlices_12 : List (ℕ × ℕ × ℕ) := [(0, 15, 118097), (1048576, 15, 117690)]
private lemma seg_12_ok : checkSeg 25165824 2097152 938 segSlices_12 = true := by decide +kernel
private lemma seg_12_cert : checkSegCerts 25165824 2097152 0 3019815 3255602 segSlices_12 = true := by decide +kernel
private lemma getP_sq_12 : 2 * (25165824 + 2097152) < getP 938 * getP 938 := by decide +kernel
private def segSlices_13 : List (ℕ × ℕ × ℕ) := [(0, 15, 117641), (1048576, 15, 117411)]
private lemma seg_13_ok : checkSeg 27262976 2097152 971 segSlices_13 = true := by decide +kernel
private lemma seg_13_cert : checkSegCerts 27262976 2097152 0 3255602 3490654 segSlices_13 = true := by decide +kernel
private lemma getP_sq_13 : 2 * (27262976 + 2097152) < getP 971 * getP 971 := by decide +kernel
private def segSlices_14 : List (ℕ × ℕ × ℕ) := [(0, 15, 117137), (1048576, 15, 116787)]
private lemma seg_14_ok : checkSeg 29360128 2097152 1001 segSlices_14 = true := by decide +kernel
private lemma seg_14_cert : checkSegCerts 29360128 2097152 0 3490654 3724578 segSlices_14 = true := by decide +kernel
private lemma getP_sq_14 : 2 * (29360128 + 2097152) < getP 1001 * getP 1001 := by decide +kernel
private def segSlices_15 : List (ℕ × ℕ × ℕ) := [(0, 15, 116617), (1048576, 15, 116614)]
private lemma seg_15_ok : checkSeg 31457280 2097152 1028 segSlices_15 = true := by decide +kernel
private lemma seg_15_cert : checkSegCerts 31457280 2097152 0 3724578 3957809 segSlices_15 = true := by decide +kernel
private lemma getP_sq_15 : 2 * (31457280 + 2097152) < getP 1028 * getP 1028 := by decide +kernel
private def segSlices_16 : List (ℕ × ℕ × ℕ) := [(0, 15, 116234), (1048576, 15, 116108)]
private lemma seg_16_ok : checkSeg 33554432 2097152 1056 segSlices_16 = true := by decide +kernel
private lemma seg_16_cert : checkSegCerts 33554432 2097152 0 3957809 4190151 segSlices_16 = true := by decide +kernel
private lemma getP_sq_16 : 2 * (33554432 + 2097152) < getP 1056 * getP 1056 := by decide +kernel
private def segSlices_17 : List (ℕ × ℕ × ℕ) := [(0, 15, 115988), (1048576, 15, 115679)]
private lemma seg_17_ok : checkSeg 35651584 2097152 1081 segSlices_17 = true := by decide +kernel
private lemma seg_17_cert : checkSegCerts 35651584 2097152 0 4190151 4421818 segSlices_17 = true := by decide +kernel
private lemma getP_sq_17 : 2 * (35651584 + 2097152) < getP 1081 * getP 1081 := by decide +kernel
private def segSlices_18 : List (ℕ × ℕ × ℕ) := [(0, 15, 115458), (1048576, 15, 115212)]
private lemma seg_18_ok : checkSeg 37748736 2097152 1109 segSlices_18 = true := by decide +kernel
private lemma seg_18_cert : checkSegCerts 37748736 2097152 0 4421818 4652488 segSlices_18 = true := by decide +kernel
private lemma getP_sq_18 : 2 * (37748736 + 2097152) < getP 1109 * getP 1109 := by decide +kernel
private def segSlices_19 : List (ℕ × ℕ × ℕ) := [(0, 16, 230318)]
private lemma seg_19_ok : checkSeg 39845888 2097152 1135 segSlices_19 = true := by decide +kernel
private lemma seg_19_cert : checkSegCerts 39845888 2097152 0 4652488 4882806 segSlices_19 = true := by decide +kernel
private lemma getP_sq_19 : 2 * (39845888 + 2097152) < getP 1135 * getP 1135 := by decide +kernel
private def segSlices_20 : List (ℕ × ℕ × ℕ) := [(0, 16, 229472)]
private lemma seg_20_ok : checkSeg 41943040 2097152 1160 segSlices_20 = true := by decide +kernel
private lemma seg_20_cert : checkSegCerts 41943040 2097152 0 4882806 5112278 segSlices_20 = true := by decide +kernel
private lemma getP_sq_20 : 2 * (41943040 + 2097152) < getP 1160 * getP 1160 := by decide +kernel
private def segSlices_21 : List (ℕ × ℕ × ℕ) := [(0, 16, 228918)]
private lemma seg_21_ok : checkSeg 44040192 2097152 1185 segSlices_21 = true := by decide +kernel
private lemma seg_21_cert : checkSegCerts 44040192 2097152 0 5112278 5341196 segSlices_21 = true := by decide +kernel
private lemma getP_sq_21 : 2 * (44040192 + 2097152) < getP 1185 * getP 1185 := by decide +kernel
private def segSlices_22 : List (ℕ × ℕ × ℕ) := [(0, 16, 228432)]
private lemma seg_22_ok : checkSeg 46137344 2097152 1211 segSlices_22 = true := by decide +kernel
private lemma seg_22_cert : checkSegCerts 46137344 2097152 0 5341196 5569628 segSlices_22 = true := by decide +kernel
private lemma getP_sq_22 : 2 * (46137344 + 2097152) < getP 1211 * getP 1211 := by decide +kernel
private def segSlices_23 : List (ℕ × ℕ × ℕ) := [(0, 16, 227778)]
private lemma seg_23_ok : checkSeg 48234496 2097152 1231 segSlices_23 = true := by decide +kernel
private lemma seg_23_cert : checkSegCerts 48234496 2097152 0 5569628 5797406 segSlices_23 = true := by decide +kernel
private lemma getP_sq_23 : 2 * (48234496 + 2097152) < getP 1231 * getP 1231 := by decide +kernel
private def segSlices_24 : List (ℕ × ℕ × ℕ) := [(0, 16, 227603)]
private lemma seg_24_ok : checkSeg 50331648 2097152 1254 segSlices_24 = true := by decide +kernel
private lemma seg_24_cert : checkSegCerts 50331648 2097152 0 5797406 6025009 segSlices_24 = true := by decide +kernel
private lemma getP_sq_24 : 2 * (50331648 + 2097152) < getP 1254 * getP 1254 := by decide +kernel

theorem main_bound :
    ∀ n : ℕ, 6 ≤ n → n < 6000000 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ))) := by
  have hseg_0 : (∀ n : ℕ, 172 < n → n ≤ 295947 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 4194304 = 295947 :=
    segment_cover (baseIdx := 0) (numP := 309) (startOff := 512) (startPi := 172) (endPi := 295947)
      (by omega) (by omega) getP_sq_0 (by omega) hpi_1024 seg_0_ok seg_0_cert
  have hseg_1 : (∀ n : ℕ, 295947 < n → n ≤ 564163 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 8388608 = 564163 :=
    segment_cover (baseIdx := 2097152) (numP := 418) (startOff := 0) (startPi := 295947) (endPi := 564163)
      (by omega) (by omega) getP_sq_1 (by omega) hseg_0.2 seg_1_ok seg_1_cert
  have hseg_2 : (∀ n : ℕ, 564163 < n → n ≤ 823749 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 12582912 = 823749 :=
    segment_cover (baseIdx := 4194304) (numP := 497) (startOff := 0) (startPi := 564163) (endPi := 823749)
      (by omega) (by omega) getP_sq_2 (by omega) hseg_1.2 seg_2_ok seg_2_cert
  have hseg_3 : (∀ n : ℕ, 823749 < n → n ≤ 1077871 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 16777216 = 1077871 :=
    segment_cover (baseIdx := 6291456) (numP := 564) (startOff := 0) (startPi := 823749) (endPi := 1077871)
      (by omega) (by omega) getP_sq_3 (by omega) hseg_2.2 seg_3_ok seg_3_cert
  have hseg_4 : (∀ n : ℕ, 1077871 < n → n ≤ 1328230 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 20971520 = 1328230 :=
    segment_cover (baseIdx := 8388608) (numP := 619) (startOff := 0) (startPi := 1077871) (endPi := 1328230)
      (by omega) (by omega) getP_sq_4 (by omega) hseg_3.2 seg_4_ok seg_4_cert
  have hseg_5 : (∀ n : ℕ, 1328230 < n → n ≤ 1575661 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 25165824 = 1575661 :=
    segment_cover (baseIdx := 10485760) (numP := 672) (startOff := 0) (startPi := 1328230) (endPi := 1575661)
      (by omega) (by omega) getP_sq_5 (by omega) hseg_4.2 seg_5_ok seg_5_cert
  have hseg_6 : (∀ n : ℕ, 1575661 < n → n ≤ 1820645 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 29360128 = 1820645 :=
    segment_cover (baseIdx := 12582912) (numP := 715) (startOff := 0) (startPi := 1575661) (endPi := 1820645)
      (by omega) (by omega) getP_sq_6 (by omega) hseg_5.2 seg_6_ok seg_6_cert
  have hseg_7 : (∀ n : ℕ, 1820645 < n → n ≤ 2063689 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 33554432 = 2063689 :=
    segment_cover (baseIdx := 14680064) (numP := 760) (startOff := 0) (startPi := 1820645) (endPi := 2063689)
      (by omega) (by omega) getP_sq_7 (by omega) hseg_6.2 seg_7_ok seg_7_cert
  have hseg_8 : (∀ n : ℕ, 2063689 < n → n ≤ 2304655 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 37748736 = 2304655 :=
    segment_cover (baseIdx := 16777216) (numP := 801) (startOff := 0) (startPi := 2063689) (endPi := 2304655)
      (by omega) (by omega) getP_sq_8 (by omega) hseg_7.2 seg_8_ok seg_8_cert
  have hseg_9 : (∀ n : ℕ, 2304655 < n → n ≤ 2544401 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 41943040 = 2544401 :=
    segment_cover (baseIdx := 18874368) (numP := 840) (startOff := 0) (startPi := 2304655) (endPi := 2544401)
      (by omega) (by omega) getP_sq_9 (by omega) hseg_8.2 seg_9_ok seg_9_cert
  have hseg_10 : (∀ n : ℕ, 2544401 < n → n ≤ 2782805 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 46137344 = 2782805 :=
    segment_cover (baseIdx := 20971520) (numP := 874) (startOff := 0) (startPi := 2544401) (endPi := 2782805)
      (by omega) (by omega) getP_sq_10 (by omega) hseg_9.2 seg_10_ok seg_10_cert
  have hseg_11 : (∀ n : ℕ, 2782805 < n → n ≤ 3019815 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 50331648 = 3019815 :=
    segment_cover (baseIdx := 23068672) (numP := 909) (startOff := 0) (startPi := 2782805) (endPi := 3019815)
      (by omega) (by omega) getP_sq_11 (by omega) hseg_10.2 seg_11_ok seg_11_cert
  have hseg_12 : (∀ n : ℕ, 3019815 < n → n ≤ 3255602 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 54525952 = 3255602 :=
    segment_cover (baseIdx := 25165824) (numP := 938) (startOff := 0) (startPi := 3019815) (endPi := 3255602)
      (by omega) (by omega) getP_sq_12 (by omega) hseg_11.2 seg_12_ok seg_12_cert
  have hseg_13 : (∀ n : ℕ, 3255602 < n → n ≤ 3490654 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 58720256 = 3490654 :=
    segment_cover (baseIdx := 27262976) (numP := 971) (startOff := 0) (startPi := 3255602) (endPi := 3490654)
      (by omega) (by omega) getP_sq_13 (by omega) hseg_12.2 seg_13_ok seg_13_cert
  have hseg_14 : (∀ n : ℕ, 3490654 < n → n ≤ 3724578 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 62914560 = 3724578 :=
    segment_cover (baseIdx := 29360128) (numP := 1001) (startOff := 0) (startPi := 3490654) (endPi := 3724578)
      (by omega) (by omega) getP_sq_14 (by omega) hseg_13.2 seg_14_ok seg_14_cert
  have hseg_15 : (∀ n : ℕ, 3724578 < n → n ≤ 3957809 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 67108864 = 3957809 :=
    segment_cover (baseIdx := 31457280) (numP := 1028) (startOff := 0) (startPi := 3724578) (endPi := 3957809)
      (by omega) (by omega) getP_sq_15 (by omega) hseg_14.2 seg_15_ok seg_15_cert
  have hseg_16 : (∀ n : ℕ, 3957809 < n → n ≤ 4190151 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 71303168 = 4190151 :=
    segment_cover (baseIdx := 33554432) (numP := 1056) (startOff := 0) (startPi := 3957809) (endPi := 4190151)
      (by omega) (by omega) getP_sq_16 (by omega) hseg_15.2 seg_16_ok seg_16_cert
  have hseg_17 : (∀ n : ℕ, 4190151 < n → n ≤ 4421818 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 75497472 = 4421818 :=
    segment_cover (baseIdx := 35651584) (numP := 1081) (startOff := 0) (startPi := 4190151) (endPi := 4421818)
      (by omega) (by omega) getP_sq_17 (by omega) hseg_16.2 seg_17_ok seg_17_cert
  have hseg_18 : (∀ n : ℕ, 4421818 < n → n ≤ 4652488 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 79691776 = 4652488 :=
    segment_cover (baseIdx := 37748736) (numP := 1109) (startOff := 0) (startPi := 4421818) (endPi := 4652488)
      (by omega) (by omega) getP_sq_18 (by omega) hseg_17.2 seg_18_ok seg_18_cert
  have hseg_19 : (∀ n : ℕ, 4652488 < n → n ≤ 4882806 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 83886080 = 4882806 :=
    segment_cover (baseIdx := 39845888) (numP := 1135) (startOff := 0) (startPi := 4652488) (endPi := 4882806)
      (by omega) (by omega) getP_sq_19 (by omega) hseg_18.2 seg_19_ok seg_19_cert
  have hseg_20 : (∀ n : ℕ, 4882806 < n → n ≤ 5112278 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 88080384 = 5112278 :=
    segment_cover (baseIdx := 41943040) (numP := 1160) (startOff := 0) (startPi := 4882806) (endPi := 5112278)
      (by omega) (by omega) getP_sq_20 (by omega) hseg_19.2 seg_20_ok seg_20_cert
  have hseg_21 : (∀ n : ℕ, 5112278 < n → n ≤ 5341196 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 92274688 = 5341196 :=
    segment_cover (baseIdx := 44040192) (numP := 1185) (startOff := 0) (startPi := 5112278) (endPi := 5341196)
      (by omega) (by omega) getP_sq_21 (by omega) hseg_20.2 seg_21_ok seg_21_cert
  have hseg_22 : (∀ n : ℕ, 5341196 < n → n ≤ 5569628 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 96468992 = 5569628 :=
    segment_cover (baseIdx := 46137344) (numP := 1211) (startOff := 0) (startPi := 5341196) (endPi := 5569628)
      (by omega) (by omega) getP_sq_22 (by omega) hseg_21.2 seg_22_ok seg_22_cert
  have hseg_23 : (∀ n : ℕ, 5569628 < n → n ≤ 5797406 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 100663296 = 5797406 :=
    segment_cover (baseIdx := 48234496) (numP := 1231) (startOff := 0) (startPi := 5569628) (endPi := 5797406)
      (by omega) (by omega) getP_sq_23 (by omega) hseg_22.2 seg_23_ok seg_23_cert
  have hseg_24 : (∀ n : ℕ, 5797406 < n → n ≤ 6025009 →
      (OMA.S_oeis_a235112.prime n : ℝ) < (n : ℝ) * (Real.log (n : ℝ) + Real.log (Real.log (n : ℝ)))) ∧
      Nat.primeCounting 104857600 = 6025009 :=
    segment_cover (baseIdx := 50331648) (numP := 1254) (startOff := 0) (startPi := 5797406) (endPi := 6025009)
      (by omega) (by omega) getP_sq_24 (by omega) hseg_23.2 seg_24_ok seg_24_cert
  intro n h6 hlt
  by_cases h0 : n ≤ 172
  · exact small_cover n h6 h0
  by_cases hs0 : n ≤ 295947
  · exact hseg_0.1 n (by omega) hs0
  by_cases hs1 : n ≤ 564163
  · exact hseg_1.1 n (by omega) hs1
  by_cases hs2 : n ≤ 823749
  · exact hseg_2.1 n (by omega) hs2
  by_cases hs3 : n ≤ 1077871
  · exact hseg_3.1 n (by omega) hs3
  by_cases hs4 : n ≤ 1328230
  · exact hseg_4.1 n (by omega) hs4
  by_cases hs5 : n ≤ 1575661
  · exact hseg_5.1 n (by omega) hs5
  by_cases hs6 : n ≤ 1820645
  · exact hseg_6.1 n (by omega) hs6
  by_cases hs7 : n ≤ 2063689
  · exact hseg_7.1 n (by omega) hs7
  by_cases hs8 : n ≤ 2304655
  · exact hseg_8.1 n (by omega) hs8
  by_cases hs9 : n ≤ 2544401
  · exact hseg_9.1 n (by omega) hs9
  by_cases hs10 : n ≤ 2782805
  · exact hseg_10.1 n (by omega) hs10
  by_cases hs11 : n ≤ 3019815
  · exact hseg_11.1 n (by omega) hs11
  by_cases hs12 : n ≤ 3255602
  · exact hseg_12.1 n (by omega) hs12
  by_cases hs13 : n ≤ 3490654
  · exact hseg_13.1 n (by omega) hs13
  by_cases hs14 : n ≤ 3724578
  · exact hseg_14.1 n (by omega) hs14
  by_cases hs15 : n ≤ 3957809
  · exact hseg_15.1 n (by omega) hs15
  by_cases hs16 : n ≤ 4190151
  · exact hseg_16.1 n (by omega) hs16
  by_cases hs17 : n ≤ 4421818
  · exact hseg_17.1 n (by omega) hs17
  by_cases hs18 : n ≤ 4652488
  · exact hseg_18.1 n (by omega) hs18
  by_cases hs19 : n ≤ 4882806
  · exact hseg_19.1 n (by omega) hs19
  by_cases hs20 : n ≤ 5112278
  · exact hseg_20.1 n (by omega) hs20
  by_cases hs21 : n ≤ 5341196
  · exact hseg_21.1 n (by omega) hs21
  by_cases hs22 : n ≤ 5569628
  · exact hseg_22.1 n (by omega) hs22
  by_cases hs23 : n ≤ 5797406
  · exact hseg_23.1 n (by omega) hs23
  exact hseg_24.1 n (by omega) (by omega)

end OMA.P_oeis_a235112_R1_H2_R1_H2

theorem OMA.solution : OMA.R_oeis_a235112_R1_H2_R1.H2 :=
  OMA.P_oeis_a235112_R1_H2_R1_H2.main_bound
