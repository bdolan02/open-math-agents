import OMAReductions.R_oeis_a241844_R1

-- Step oeis-a241844.R1.H1: hypothesis H1 of reduction oeis-a241844.R1
-- Credit: @bdolan02
-- Conjecture by Zhi-Wei Sun (OEIS A241844, April 2014);
-- formal statement by @JeremyDevs; reduction oeis-a241844.R1 by @goldjoshua81-dev.

/-!
# Complete Witness and Lucas Primality Certificate for OEIS A241844 (`2 ≤ n ≤ 3000`)

Proves `OMA.R_oeis_a241844_R1.H1`: for every `n` with `1 < n ≤ 3000`, `0 < a n`, where
`a n = Set.ncard {k : ℕ | 0 < k ∧ k < n ∧ (L k + (n - k)).Prime}` and `L` is the Lucas sequence
`L 0 = 2`, `L 1 = 1`, `L (k + 2) = L k + L (k + 1)`.

1. Evaluates `L 0 .. L 106` via a checked linear recurrence table and `L 440` (for `n = 1826`) via
   a 9-step linear accumulator (`lucasPair`).
2. Certifies all primes `≤ 10,000` (2,835 of the 2,999 cases) by trial division up to `97`.
3. Certifies all 164 distinct primes `> 10,000` (via a 250-node recursive DAG) directly from
   Mathlib's `lucas_primality`: 227 nodes `< 2^32` via sound 32-bit binary exponentiation and
   23 nodes `≥ 2^32` (including `n = 2006, k = 100` (70-bit), `n = 2054, k = 106` (74-bit), and
   `n = 1826, k = 440` (306-bit)) via 16-bit Horner modular exponentiation checkpoints.
4. Covers all remaining `2,998` values of `n` in 30 blocks of `≤ 100` witnesses each (`checkWitSlice`),
   combining with `case_1826` to prove `OMA.solution`.
-/

namespace OEISA241844H1

open OMA.S_oeis_a241844

/-! ### Part 0: Direct `Nat.*` bridge lemmas and binary-split range checker -/

private lemma nat_add_eq (a b : ℕ) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : ℕ) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : ℕ) : Nat.mul a b = a * b := rfl
private lemma nat_mod_eq (a b : ℕ) : Nat.mod a b = a % b := rfl
private lemma nat_div_eq (a b : ℕ) : Nat.div a b = a / b := rfl
private lemma nat_beq_true (a b : ℕ) : Nat.beq a b = true ↔ a = b := Iff.of_eq Nat.beq_eq
private lemma nat_beq_false (a b : ℕ) : Nat.beq a b = false ↔ a ≠ b := by
  cases h : Nat.beq a b
  · simp only [true_iff]
    intro heq; subst heq
    have ht : Nat.beq a a = true := (nat_beq_true a a).mpr rfl
    rw [h] at ht; cases ht
  · simp [(nat_beq_true a b).mp h]

private def allRangeFuel : ℕ → ℕ → ℕ → (ℕ → Bool) → Bool
  | 0, lo, len, f => if Nat.beq len 0 then true else f lo
  | fuel + 1, lo, len, f =>
    if Nat.ble len 1 then (if Nat.beq len 0 then true else f lo)
    else
      let half := Nat.div len 2
      allRangeFuel fuel lo half f && allRangeFuel fuel (Nat.add lo half) (Nat.sub len half) f

private lemma allRangeFuel_spec :
    ∀ (fuel lo len : ℕ) (f : ℕ → Bool),
      len ≤ 2 ^ fuel →
      allRangeFuel fuel lo len f = true →
      ∀ x, lo ≤ x → x < lo + len → f x = true
  | 0, lo, len, f, hlen, h, x, hlo, hhi => by
    have h1 : len = 1 := by omega
    subst h1
    have hx : x = lo := by omega
    subst hx
    simpa [allRangeFuel] using h
  | fuel + 1, lo, len, f, hlen, h, x, hlo, hhi => by
    unfold allRangeFuel at h
    by_cases hle1 : len ≤ 1
    · simp only [Nat.ble_eq, hle1, ↓reduceIte] at h
      have h1 : len = 1 := by omega
      subst h1
      have hx : x = lo := by omega
      subst hx
      simpa using h
    · simp only [Nat.ble_eq, hle1, ↓reduceIte, Bool.and_eq_true, nat_div_eq, nat_add_eq, nat_sub_eq] at h
      have hhalf1 : len / 2 ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have hhalf2 : len - len / 2 ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      by_cases hx : x < lo + len / 2
      · exact allRangeFuel_spec fuel lo (len / 2) f hhalf1 h.1 x hlo hx
      · exact allRangeFuel_spec fuel (lo + len / 2) (len - len / 2) f hhalf2 h.2 x (by omega) (by omega)

/-! ### Part 1: `ncard_pos` bridge and checked linear Lucas evaluators -/

private lemma pos_a_of_witness {n k : ℕ} (hk0 : 0 < k) (hkn : k < n)
    (hp : (L k + (n - k)).Prime) : 0 < a n := by
  unfold a
  exact (Set.ncard_pos ((Set.finite_lt_nat n).subset (fun x hx => hx.2.1))).mpr ⟨k, hk0, hkn, hp⟩

private def lucasPair : ℕ → ℕ × ℕ → ℕ × ℕ
  | 0, st => st
  | m + 1, (x, y) => lucasPair m (y, Nat.add x y)

private lemma lucasPair_spec :
    ∀ (m k : ℕ), lucasPair m (L k, L (k + 1)) = (L (k + m), L (k + m + 1))
  | 0, k => rfl
  | m + 1, k => by
    have hstep : Nat.add (L k) (L (k + 1)) = L (k + 2) := rfl
    simp only [lucasPair, hstep]
    have ih := lucasPair_spec m (k + 1)
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

private lemma L_440_eq : L 440 = 90066173093986797828708996695308970375925957209199059754067520720129588473651481121543586127 := by
  have h0 : (L 20, L 21) = (15127, 24476) := by
    rw [← lucasPair_spec 20 0]; rfl
  have h1 : (L 40, L 41) = (228826127, 370248451) := by
    rw [← lucasPair_spec 20 20, h0]; rfl
  have h2 : (L 60, L 61) = (3461452808002, 5600748293801) := by
    rw [← lucasPair_spec 20 40, h1]; rfl
  have h3 : (L 80, L 81) = (52361396397820127, 84722519070079276) := by
    rw [← lucasPair_spec 20 60, h2]; rfl
  have h4 : (L 100, L 101) = (792070839848372253127, 1281597540372340914251) := by
    rw [← lucasPair_spec 20 80, h3]; rfl
  have h5 : (L 120, L 121) = (11981655542024930675232002, 19386725908489881939795601) := by
    rw [← lucasPair_spec 20 100, h4]; rfl
  have h6 : (L 140, L 141) = (181246502592140286475862241127, 293263001536128903730947142076) := by
    rw [← lucasPair_spec 20 120, h5]; rfl
  have h7 : (L 160, L 161) = (2741715832729650571495437446296127, 4436189404850296018248155478388051) := by
    rw [← lucasPair_spec 20 140, h6]; rfl
  have h8 : (L 180, L 181) = (41473935220454921602871195774259272002, 67106236833907426331910944190628905401) := by
    rw [← lucasPair_spec 20 160, h7]; rfl
  have h9 : (L 200, L 201) = (627376215338105766356982006981782561278127, 1015116040150328233272520834523487973612876) := by
    rw [← lucasPair_spec 20 180, h8]; rfl
  have h10 : (L 220, L 221) = (9490319967945590707227145216742229030194955127, 15355660272247778350805996331925858386213069851) := by
    rw [← lucasPair_spec 20 200, h9]; rfl
  have h11 : (L 240, L 241) = (143560069527736735290119259336677691557976524928002, 232285071923176102962314073240521625284757134023201) := by
    rw [← lucasPair_spec 20 220, h10]; rfl
  have h12 : (L 260, L 261) = (2171633162255753626788043328758778223455281862390931127, 3513776267626224637263146635103374293756662780155891676) := by
    rw [← lucasPair_spec 20 240, h11]; rfl
  have h13 : (L 280, L 281) = (32850294701882715584685996144014778849530357174411090230127, 53152893368096828164703516186894669701135412590661039359651) := by
    rw [← lucasPair_spec 20 260, h12]; rfl
  have h14 : (L 300, L 301) = (496926405783746676393791436882468230898067489522034699520200002, 804043814465424452021245452096009033465701092502266762237549001) := by
    rw [← lucasPair_spec 20 280, h13]; rfl
  have h15 : (L 320, L 321) = (7517005707440441271926167481035100784780288064469461725230975200127, 12162770728265582317628551789152812462340990725146376721706364378476) := by
    rw [← lucasPair_spec 20 300, h14]; rfl
  have h16 : (L 340, L 341) = (113709744839525149336680459091826532688903186653162057995534262332121127, 183986232002429649253342650893269142021823133233588148166985411715657451) := by
    rw [← lucasPair_spec 20 320, h15]; rfl
  have h17 : (L 360, L 361) = (1720087302670491226575524032755892478949937719722094386828985061067021088002, 2783159719337982575989731962433930522211306074083497192175611601316385882801) := by
    rw [← lucasPair_spec 20 340, h16]; rfl
  have h18 : (L 380, L 381) = (26019760513786775944882802706817926437249175197332935136399999023226565666085127, 42100856890439430424567026142395416116221284960837928792452328526127557533473276) := by
    rw [← lucasPair_spec 20 360, h17]; rfl
  have h19 : (L 400, L 401) = (393600915571965257047750929970510740460375794260117590086228398395363197763848628127, 636859659398517544694442828466283497156148855391289274759929181439119961492464363251) := by
    rw [← lucasPair_spec 20 380, h18]; rfl
  have h20 : (L 420, L 421) = (5954001023837357929574552372781113264126178202523623587901441846126660069347172531592002, 9633776025620518008153406241642444319085647619282747898455519935177239131368950889424601) := by
    rw [← lucasPair_spec 20 400, h19]; rfl
  have h21 : (L 440, L 441) = (90066173093986797828708996695308970375925957209199059754067520720129588473651481121543586127, 145730129302701916510819031522882426748525094380741272068647375299496914901098158611861576076) := by
    rw [← lucasPair_spec 20 420, h20]; rfl
  exact (Prod.mk.inj h21).1

private def lucasTable : List ℕ :=
  [2, 1, 3, 4, 7, 11, 18, 29, 47, 76, 123, 199, 322, 521, 843, 1364, 2207, 3571, 5778, 9349, 15127, 24476, 39603, 64079, 103682, 167761, 271443, 439204, 710647, 1149851, 1860498, 3010349, 4870847, 7881196, 12752043, 20633239, 33385282, 54018521, 87403803, 141422324, 228826127, 370248451, 599074578, 969323029, 1568397607, 2537720636, 4106118243, 6643838879, 10749957122, 17393796001, 28143753123, 45537549124, 73681302247, 119218851371, 192900153618, 312119004989, 505019158607, 817138163596, 1322157322203, 2139295485799, 3461452808002, 5600748293801, 9062201101803, 14662949395604, 23725150497407, 38388099893011, 62113250390418, 100501350283429, 162614600673847, 263115950957276, 425730551631123, 688846502588399, 1114577054219522, 1803423556807921, 2918000611027443, 4721424167835364, 7639424778862807, 12360848946698171, 20000273725560978, 32361122672259149, 52361396397820127, 84722519070079276, 137083915467899403, 221806434537978679, 358890350005878082, 580696784543856761, 939587134549734843, 1520283919093591604, 2459871053643326447, 3980154972736918051, 6440026026380244498, 10420180999117162549, 16860207025497407047, 27280388024614569596, 44140595050111976643, 71420983074726546239, 115561578124838522882, 186982561199565069121, 302544139324403592003, 489526700523968661124, 792070839848372253127, 1281597540372340914251, 2073668380220713167378, 3355265920593054081629, 5428934300813767249007, 8784200221406821330636, 14213134522220588579643]

private lemma lucasTable_step :
    allRangeFuel 7 0 105 (fun k =>
      Nat.beq (Nat.add (lucasTable.getD k 0) (lucasTable.getD (Nat.add k 1) 0))
        (lucasTable.getD (Nat.add k 2) 0)) = true := rfl

private lemma L_eq_lucasTable : ∀ k : ℕ, k ≤ 106 → L k = lucasTable.getD k 0 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk
    match k with
    | 0 => rfl
    | 1 => rfl
    | k + 2 =>
      have h1 := ih k (by omega) (by omega)
      have h2 := ih (k + 1) (by omega) (by omega)
      have hs := allRangeFuel_spec 7 0 105 _ (by norm_num) lucasTable_step k (Nat.zero_le _) (by omega)
      simp only [nat_add_eq, nat_beq_true] at hs
      change L k + L (k + 1) = lucasTable.getD (k + 2) 0
      rw [h1, h2, hs]

/-! ### Part 2: Small primality (`p ≤ 10000`) via trial division by primes `≤ 97` -/

private def primesLe97 : List ℕ :=
  [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]

private lemma mem_primesLe97_of_prime_le_97 {p : ℕ} (hp : p.Prime) (hle : p ≤ 97) :
    p ∈ primesLe97 := by
  have hcheck : allRangeFuel 7 0 98 (fun x =>
      !Nat.ble 2 x || Nat.beq (Nat.mod x 2) 0 || Nat.beq (Nat.mod x 3) 0 ||
      Nat.beq (Nat.mod x 5) 0 || Nat.beq (Nat.mod x 7) 0 || primesLe97.elem x) = true := rfl
  by_cases hsmall : p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7
  · rcases hsmall with rfl | rfl | rfl | rfl <;> decide
  · have h := allRangeFuel_spec 7 0 98 _ (by norm_num) hcheck p (Nat.zero_le _) (by omega)
    simp only [Bool.or_eq_true, Bool.not_eq_true', nat_mod_eq, nat_beq_true,
      List.elem_eq_mem, decide_eq_true_eq] at h
    have hp2 : 2 ≤ p := hp.two_le
    have hnd2 : p % 2 ≠ 0 := fun hd => hsmall (.inl ((hp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero hd)))
    have hnd3 : p % 3 ≠ 0 := fun hd => hsmall (.inr (.inl ((hp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero hd))))
    have hnd5 : p % 5 ≠ 0 := fun hd => hsmall (.inr (.inr (.inl ((hp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero hd)))))
    have hnd7 : p % 7 ≠ 0 := fun hd => hsmall (.inr (.inr (.inr ((hp.dvd_iff_eq (by decide)).mp (Nat.dvd_of_mod_eq_zero hd)))))
    rcases h with (((((h1 | h2) | h3) | h4) | h5) | h6)
    · exact absurd (Nat.ble_eq.mpr hp2) (by simp [h1])
    · exact absurd h2 hnd2
    · exact absurd h3 hnd3
    · exact absurd h4 hnd5
    · exact absurd h5 hnd7
    · exact h6

private def isPrimeSmall (p : ℕ) : Bool :=
  Nat.ble 2 p && Nat.ble p 10000 &&
  primesLe97.all (fun q => !Nat.ble (Nat.mul q q) p || !Nat.beq (Nat.mod p q) 0)

private lemma prime_of_isPrimeSmall {p : ℕ} (h : isPrimeSmall p = true) : p.Prime := by
  simp only [isPrimeSmall, Bool.and_eq_true, Nat.ble_eq, List.all_eq_true, Bool.or_eq_true,
    Bool.not_eq_true', nat_mul_eq, nat_mod_eq, nat_beq_false] at h
  rcases h with ⟨⟨hp2, hp10k⟩, hdiv⟩
  by_contra hnp
  set q := p.minFac
  have hq_prime : q.Prime := Nat.minFac_prime (by omega)
  have hq_dvd : q ∣ p := Nat.minFac_dvd p
  have hqq : q * q ≤ p := by
    have := Nat.minFac_sq_le_self (by omega) hnp
    simpa [sq] using this
  have hq97 : q ≤ 97 := by
    by_contra! hgt
    have hq101 : 101 ≤ q := by
      by_contra! hlt
      have : q = 98 ∨ q = 99 ∨ q = 100 := by omega
      rcases this with h | h | h <;> (rw [h] at hq_prime; norm_num at hq_prime)
    have : 101 * 101 ≤ q * q := Nat.mul_le_mul hq101 hq101
    omega
  have hq_mem : q ∈ primesLe97 := mem_primesLe97_of_prime_le_97 hq_prime hq97
  rcases hdiv q hq_mem with hgt | hnd
  · exact absurd (Nat.ble_eq.mpr hqq) (by simp [hgt])
  · exact hnd (Nat.mod_eq_zero_of_dvd hq_dvd)

/-! ### Part 3: Sound modular exponentiation and Mathlib `lucas_primality` checkers -/

private def mulMod (p x y : ℕ) : ℕ := Nat.mod (Nat.mul x y) p
private def sqMod (p x : ℕ) : ℕ := mulMod p x x

private def sqModN (p : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | m + 1, x => sqModN p m (sqMod p x)

private def powModStep (p : ℕ) (s : ℕ × ℕ × ℕ) : ℕ × ℕ × ℕ :=
  let acc := s.1
  let base := s.2.1
  let e := s.2.2
  if Nat.beq e 0 then (acc, base, 0)
  else
    let acc' := if Nat.beq (Nat.mod e 2) 1 then mulMod p acc base else acc
    (acc', sqMod p base, Nat.div e 2)

private def powModFuel (p : ℕ) : ℕ → ℕ × ℕ × ℕ → ℕ × ℕ × ℕ
  | 0, s => s
  | fuel + 1, s => if Nat.beq s.2.2 0 then s else powModFuel p fuel (powModStep p s)

private def evalPow (p : ℕ) (s : ℕ × ℕ × ℕ) : ZMod p :=
  (s.1 : ZMod p) * (s.2.1 : ZMod p) ^ s.2.2

private lemma mulMod_cast (p x y : ℕ) :
    (mulMod p x y : ZMod p) = (x : ZMod p) * (y : ZMod p) := by
  simp only [mulMod, nat_mod_eq, nat_mul_eq, ZMod.natCast_mod, Nat.cast_mul]

private lemma sqModN_cast (p : ℕ) :
    ∀ (m x : ℕ), (sqModN p m x : ZMod p) = (x : ZMod p) ^ (2 ^ m)
  | 0, x => by simp [sqModN]
  | m + 1, x => by
    rw [sqModN, sqModN_cast p m, sqMod, mulMod_cast, ← sq, ← pow_mul, pow_succ']

private lemma evalPow_powModStep (p : ℕ) (s : ℕ × ℕ × ℕ) :
    evalPow p (powModStep p s) = evalPow p s := by
  rcases s with ⟨acc, base, e⟩
  unfold powModStep evalPow
  by_cases he0 : e = 0
  · simp [he0]
  · simp only [nat_beq_true, he0, ↓reduceIte, nat_mod_eq, nat_div_eq]
    rw [sqMod, mulMod_cast, ← sq, ← pow_mul]
    by_cases hodd : e % 2 = 1
    · simp only [hodd, ↓reduceIte, mulMod_cast, mul_assoc, ← pow_succ']
      congr 2; omega
    · simp only [hodd, ↓reduceIte]
      congr 2; omega

private lemma evalPow_powModFuel (p : ℕ) :
    ∀ (fuel : ℕ) (s : ℕ × ℕ × ℕ), evalPow p (powModFuel p fuel s) = evalPow p s
  | 0, _ => rfl
  | fuel + 1, s => by
    unfold powModFuel
    by_cases h0 : s.2.2 = 0
    · simp [h0]
    · simp only [nat_beq_true, h0, ↓reduceIte, evalPow_powModFuel p fuel, evalPow_powModStep p]

private lemma cast_of_powModFuel_done {p fuel a e : ℕ}
    (hdone : (powModFuel p fuel (1, Nat.mod a p, e)).2.2 = 0) :
    ((powModFuel p fuel (1, Nat.mod a p, e)).1 : ZMod p) = (a : ZMod p) ^ e := by
  have h := evalPow_powModFuel p fuel (1, Nat.mod a p, e)
  unfold evalPow at h
  rw [hdone] at h
  simp only [pow_zero, mul_one, Nat.cast_one, one_mul, nat_mod_eq, ZMod.natCast_mod] at h
  exact h

private def hornerExp16 : ℕ → List (ℕ × ℕ) → ℕ
  | acc, [] => acc
  | acc, (d, _) :: rest => hornerExp16 (Nat.add (Nat.mul acc 65536) d) rest

private def checkHornerPow (p a : ℕ) : ℕ → List (ℕ × ℕ) → ℕ → Bool
  | w, [], target => Nat.beq w target
  | w, (d, w') :: rest, target =>
    let wsq := sqModN p 16 w
    let s := powModFuel p 16 (1, Nat.mod a p, d)
    Nat.beq s.2.2 0 &&
    Nat.beq (mulMod p wsq s.1) w' &&
    checkHornerPow p a w' rest target

private lemma cast_of_checkHornerPow {p a : ℕ} :
    ∀ (chunks : List (ℕ × ℕ)) (w target acc : ℕ),
      (w : ZMod p) = (a : ZMod p) ^ acc →
      checkHornerPow p a w chunks target = true →
      (target : ZMod p) = (a : ZMod p) ^ (hornerExp16 acc chunks)
  | [], w, target, acc, hw, hc => by
    simp only [checkHornerPow, nat_beq_true] at hc
    subst hc; exact hw
  | (d, w') :: rest, w, target, acc, hw, hc => by
    simp only [checkHornerPow, Bool.and_eq_true, nat_beq_true] at hc
    rcases hc with ⟨⟨hs0, hmul⟩, hrest⟩
    have hw' : (w' : ZMod p) = (a : ZMod p) ^ (acc * 65536 + d) := by
      have h65536 : (2 ^ 16 : ℕ) = 65536 := by norm_num
      rw [← hmul, mulMod_cast, sqModN_cast, h65536, hw, ← pow_mul,
        cast_of_powModFuel_done hs0, ← pow_add]
    exact cast_of_checkHornerPow rest w' target (acc * 65536 + d) hw' hrest

private lemma zmod_ne_one_of_mod_ne_one {p r : ℕ} (hp2 : 2 ≤ p) (h : r % p ≠ 1) :
    (r : ZMod p) ≠ 1 := by
  intro heq
  have h1 : (r : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using heq
  have hmod : r % p = 1 % p := (ZMod.natCast_eq_natCast_iff' r 1 p).mp h1
  rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at hmod
  exact h hmod

private lemma prime_dvd_list_prod {q : ℕ} (hq : q.Prime) :
    ∀ {l : List ℕ}, q ∣ l.prod → ∃ q' ∈ l, q ∣ q'
  | [], h => by simp at h; exact absurd h hq.ne_one
  | x :: xs, h => by
    rw [List.prod_cons] at h
    rcases hq.dvd_mul.mp h with hx | hxs
    · exact ⟨x, List.mem_cons_self .., hx⟩
    · obtain ⟨q', hq'm, hq'd⟩ := prime_dvd_list_prod hq hxs
      exact ⟨q', List.mem_cons_of_mem x hq'm, hq'd⟩

private def checkLucas32 (known : List (List ℕ)) (p a : ℕ) (facs dfacs : List ℕ) : Bool :=
  let pm1 := Nat.sub p 1
  let sFull := powModFuel p 32 (1, Nat.mod a p, pm1)
  Nat.ble 2 p &&
  Nat.beq facs.prod pm1 &&
  facs.all (fun q => isPrimeSmall q || known.any (fun blk => blk.elem q)) &&
  facs.all (fun q => dfacs.elem q) &&
  Nat.beq sFull.2.2 0 &&
  Nat.beq (Nat.mod sFull.1 p) 1 &&
  dfacs.all (fun q =>
    let sq := powModFuel p 32 (1, Nat.mod a p, Nat.div pm1 q)
    Nat.beq sq.2.2 0 && !Nat.beq (Nat.mod sq.1 p) 1)

private lemma prime_of_checkLucas32 {known : List (List ℕ)} {p a : ℕ} {facs dfacs : List ℕ}
    (hknown : ∀ blk ∈ known, ∀ q ∈ blk, q.Prime)
    (h : checkLucas32 known p a facs dfacs = true) : p.Prime := by
  simp only [checkLucas32, Bool.and_eq_true, Nat.ble_eq, nat_sub_eq, nat_beq_true,
    List.all_eq_true, Bool.or_eq_true, List.any_eq_true, List.elem_eq_mem, decide_eq_true_eq,
    nat_mod_eq, Bool.not_eq_true', nat_beq_false, nat_div_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hp2, hprod⟩, hfacs_p⟩, hfacs_d⟩, hsFull0⟩, hsFull1⟩, hdfacs⟩
  apply lucas_primality p (a : ZMod p)
  · have hcast := cast_of_powModFuel_done hsFull0
    rw [← hcast, ← ZMod.natCast_mod]
    simp only [nat_mod_eq]
    rw [hsFull1]; simp
  · intro q hq hqdvd
    rw [← hprod] at hqdvd
    obtain ⟨q', hq'm, hq'd⟩ := prime_dvd_list_prod hq hqdvd
    have hq'_prime : q'.Prime := by
      rcases hfacs_p q' hq'm with hs | ⟨blk, hblk, hqb⟩
      · exact prime_of_isPrimeSmall hs
      · exact hknown blk hblk q' hqb
    have hqq' : q = q' := ((hq'_prime.dvd_iff_eq hq.ne_one).mp hq'd).symm
    subst hqq'
    obtain ⟨hsq0, hsqne⟩ := hdfacs q (hfacs_d q hq'm)
    rw [← cast_of_powModFuel_done hsq0]
    exact zmod_ne_one_of_mod_ne_one hp2 hsqne

private def checkLucasHorner (known : List (List ℕ)) (p a : ℕ) (facs : List ℕ)
    (fullChunks : List (ℕ × ℕ)) (subCerts : List (ℕ × ℕ × List (ℕ × ℕ))) : Bool :=
  let pm1 := Nat.sub p 1
  Nat.ble 2 p &&
  Nat.beq facs.prod pm1 &&
  facs.all (fun q => isPrimeSmall q || known.any (fun blk => blk.elem q)) &&
  facs.all (fun q => subCerts.any (fun sc => Nat.beq sc.1 q)) &&
  Nat.beq (hornerExp16 0 fullChunks) pm1 &&
  checkHornerPow p a 1 fullChunks 1 &&
  subCerts.all (fun sc =>
    let q := sc.1
    let r := sc.2.1
    let chs := sc.2.2
    Nat.beq (hornerExp16 0 chs) (Nat.div pm1 q) &&
    checkHornerPow p a 1 chs r &&
    !Nat.beq (Nat.mod r p) 1)

private lemma prime_of_checkLucasHorner {known : List (List ℕ)} {p a : ℕ} {facs : List ℕ}
    {fullChunks : List (ℕ × ℕ)} {subCerts : List (ℕ × ℕ × List (ℕ × ℕ))}
    (hknown : ∀ blk ∈ known, ∀ q ∈ blk, q.Prime)
    (h : checkLucasHorner known p a facs fullChunks subCerts = true) : p.Prime := by
  simp only [checkLucasHorner, Bool.and_eq_true, Nat.ble_eq, nat_sub_eq, nat_beq_true,
    List.all_eq_true, Bool.or_eq_true, List.any_eq_true, List.elem_eq_mem, decide_eq_true_eq,
    nat_div_eq, Bool.not_eq_true', nat_mod_eq, nat_beq_false] at h
  rcases h with ⟨⟨⟨⟨⟨⟨hp2, hprod⟩, hfacs_p⟩, hfacs_sc⟩, hfull_exp⟩, hfull_chk⟩, hsubs⟩
  apply lucas_primality p (a : ZMod p)
  · have hc := cast_of_checkHornerPow fullChunks 1 1 0 (by simp) hfull_chk
    rw [hfull_exp] at hc
    simpa using hc.symm
  · intro q hq hqdvd
    rw [← hprod] at hqdvd
    obtain ⟨q', hq'm, hq'd⟩ := prime_dvd_list_prod hq hqdvd
    have hq'_prime : q'.Prime := by
      rcases hfacs_p q' hq'm with hs | ⟨blk, hblk, hqb⟩
      · exact prime_of_isPrimeSmall hs
      · exact hknown blk hblk q' hqb
    have hqq' : q = q' := ((hq'_prime.dvd_iff_eq hq.ne_one).mp hq'd).symm
    subst hqq'
    obtain ⟨⟨q0, r, chs⟩, hsc_mem, hq0eq⟩ := hfacs_sc q hq'm
    simp only at hq0eq
    rw [hq0eq] at hsc_mem
    obtain ⟨⟨hexp, hchk⟩, hne1⟩ := hsubs (q, r, chs) hsc_mem
    have hc := cast_of_checkHornerPow chs 1 r 0 (by simp) hchk
    rw [hexp] at hc
    rw [← hc]
    exact zmod_ne_one_of_mod_ne_one hp2 hne1
private def checkLucas32Batch (known : List (List ℕ))
    (batch : List (ℕ × ℕ × List ℕ × List ℕ)) : Bool :=
  batch.all (fun row => checkLucas32 known row.1 row.2.1 row.2.2.1 row.2.2.2)

private lemma prime_of_checkLucas32Batch {known : List (List ℕ)}
    {batch : List (ℕ × ℕ × List ℕ × List ℕ)}
    (hknown : ∀ blk ∈ known, ∀ q ∈ blk, q.Prime)
    (h : checkLucas32Batch known batch = true) :
    ∀ p ∈ batch.map Prod.fst, p.Prime := by
  intro p hp
  rcases List.mem_map.mp hp with ⟨⟨p', a, facs, dfacs⟩, hmem, hpeq⟩
  simp only at hpeq
  subst hpeq
  exact prime_of_checkLucas32 hknown (List.all_eq_true.mp h _ hmem)

private def batch32_1 : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (10247, 5, [2, 47, 109], [2, 47, 109]),
  (10457, 3, [2, 2, 2, 1307], [2, 1307]),
  (10657, 7, [2, 2, 2, 2, 2, 3, 3, 37], [2, 3, 37]),
  (10663, 3, [2, 3, 1777], [2, 3, 1777]),
  (10667, 2, [2, 5333], [2, 5333]),
  (10837, 2, [2, 2, 3, 3, 7, 43], [2, 3, 7, 43]),
  (10859, 2, [2, 61, 89], [2, 61, 89]),
  (10979, 2, [2, 11, 499], [2, 11, 499]),
  (11093, 2, [2, 2, 47, 59], [2, 47, 59]),
  (11549, 2, [2, 2, 2887], [2, 2887]),
  (11587, 2, [2, 3, 1931], [2, 3, 1931]),
  (11743, 3, [2, 3, 19, 103], [2, 3, 19, 103]),
  (11953, 5, [2, 2, 2, 2, 3, 3, 83], [2, 3, 83]),
  (11969, 3, [2, 2, 2, 2, 2, 2, 11, 17], [2, 11, 17]),
  (12253, 2, [2, 2, 3, 1021], [2, 3, 1021])
]
private def primes32_1 : List ℕ := [10247, 10457, 10657, 10663, 10667, 10837, 10859, 10979, 11093, 11549, 11587, 11743, 11953, 11969, 12253]
private lemma batch32_ok_1 : checkLucas32Batch [] batch32_1 = true := rfl
private lemma primes32_sound_1 : ∀ p ∈ primes32_1, p.Prime := by
  have h := prime_of_checkLucas32Batch (fun _ h => by simp at h) batch32_ok_1
  exact h

private def batch32_2 : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (12613, 2, [2, 2, 3, 1051], [2, 3, 1051]),
  (13337, 3, [2, 2, 2, 1667], [2, 1667]),
  (13537, 7, [2, 2, 2, 2, 2, 3, 3, 47], [2, 3, 47]),
  (13691, 2, [2, 5, 37, 37], [2, 5, 37]),
  (15313, 5, [2, 2, 2, 2, 3, 11, 29], [2, 3, 11, 29]),
  (15439, 3, [2, 3, 31, 83], [2, 3, 31, 83]),
  (15643, 5, [2, 3, 3, 11, 79], [2, 3, 11, 79]),
  (15649, 11, [2, 2, 2, 2, 2, 3, 163], [2, 3, 163]),
  (15679, 11, [2, 3, 3, 13, 67], [2, 3, 13, 67]),
  (15739, 2, [2, 3, 43, 61], [2, 3, 43, 61]),
  (15859, 2, [2, 3, 3, 881], [2, 3, 881]),
  (15973, 7, [2, 2, 3, 11, 11, 11], [2, 3, 11]),
  (16183, 3, [2, 3, 3, 29, 31], [2, 3, 29, 31]),
  (16189, 2, [2, 2, 3, 19, 71], [2, 3, 19, 71]),
  (16339, 2, [2, 3, 7, 389], [2, 3, 7, 389])
]
private def primes32_2 : List ℕ := [12613, 13337, 13537, 13691, 15313, 15439, 15643, 15649, 15679, 15739, 15859, 15973, 16183, 16189, 16339]
private lemma batch32_ok_2 : checkLucas32Batch [primes32_1] batch32_2 = true := rfl
private lemma primes32_sound_2 : ∀ p ∈ primes32_2, p.Prime := by
  have h := prime_of_checkLucas32Batch (by
    intro blk hblk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl
    · exact primes32_sound_1) batch32_ok_2
  exact h

private def batch32_3 : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (16633, 15, [2, 2, 2, 3, 3, 3, 7, 11], [2, 3, 7, 11]),
  (16699, 3, [2, 3, 11, 11, 23], [2, 3, 11, 23]),
  (16811, 7, [2, 5, 41, 41], [2, 5, 41]),
  (16831, 6, [2, 3, 3, 5, 11, 17], [2, 3, 5, 11, 17]),
  (16843, 2, [2, 3, 7, 401], [2, 3, 7, 401]),
  (16903, 3, [2, 3, 3, 3, 313], [2, 3, 313]),
  (16931, 2, [2, 5, 1693], [2, 5, 1693]),
  (16963, 2, [2, 3, 11, 257], [2, 3, 11, 257]),
  (17239, 6, [2, 3, 13, 13, 17], [2, 3, 13, 17]),
  (17293, 7, [2, 2, 3, 11, 131], [2, 3, 11, 131]),
  (17317, 2, [2, 2, 3, 3, 13, 37], [2, 3, 13, 37]),
  (17359, 3, [2, 3, 11, 263], [2, 3, 11, 263]),
  (17539, 3, [2, 3, 37, 79], [2, 3, 37, 79]),
  (17569, 11, [2, 2, 2, 2, 2, 3, 3, 61], [2, 3, 61]),
  (17623, 3, [2, 3, 3, 11, 89], [2, 3, 11, 89])
]
private def primes32_3 : List ℕ := [16633, 16699, 16811, 16831, 16843, 16903, 16931, 16963, 17239, 17293, 17317, 17359, 17539, 17569, 17623]
private lemma batch32_ok_3 : checkLucas32Batch [primes32_1, primes32_2] batch32_3 = true := rfl
private lemma primes32_sound_3 : ∀ p ∈ primes32_3, p.Prime := by
  have h := prime_of_checkLucas32Batch (by
    intro blk hblk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl
    · exact primes32_sound_1
    · exact primes32_sound_2) batch32_ok_3
  exact h

private def batch32_4 : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (17749, 2, [2, 2, 3, 3, 17, 29], [2, 3, 17, 29]),
  (17839, 6, [2, 3, 3, 991], [2, 3, 991]),
  (17863, 6, [2, 3, 13, 229], [2, 3, 13, 229]),
  (17981, 2, [2, 2, 5, 29, 31], [2, 5, 29, 31]),
  (18049, 13, [2, 2, 2, 2, 2, 2, 2, 3, 47], [2, 3, 47]),
  (20023, 3, [2, 3, 47, 71], [2, 3, 47, 71]),
  (20921, 3, [2, 2, 2, 5, 523], [2, 5, 523]),
  (22303, 6, [2, 3, 3, 3, 7, 59], [2, 3, 7, 59]),
  (23773, 5, [2, 2, 3, 7, 283], [2, 3, 7, 283]),
  (24551, 7, [2, 5, 5, 491], [2, 5, 491]),
  (24793, 5, [2, 2, 2, 3, 1033], [2, 3, 1033]),
  (24841, 14, [2, 2, 2, 3, 3, 3, 5, 23], [2, 3, 5, 23]),
  (25147, 2, [2, 3, 3, 11, 127], [2, 3, 11, 127]),
  (25183, 5, [2, 3, 3, 1399], [2, 3, 1399]),
  (25373, 2, [2, 2, 6343], [2, 6343])
]
private def primes32_4 : List ℕ := [17749, 17839, 17863, 17981, 18049, 20023, 20921, 22303, 23773, 24551, 24793, 24841, 25147, 25183, 25373]
private lemma batch32_ok_4 : checkLucas32Batch [primes32_1, primes32_2, primes32_3] batch32_4 = true := rfl
private lemma primes32_sound_4 : ∀ p ∈ primes32_4, p.Prime := by
  have h := prime_of_checkLucas32Batch (by
    intro blk hblk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl | rfl
    · exact primes32_sound_1
    · exact primes32_sound_2
    · exact primes32_sound_3) batch32_ok_4
  exact h

private def batch32_5 : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (25469, 2, [2, 2, 6367], [2, 6367]),
  (25601, 3, [2, 2, 2, 2, 2, 2, 2, 2, 2, 2, 5, 5], [2, 5]),
  (25673, 3, [2, 2, 2, 3209], [2, 3209]),
  (25747, 2, [2, 3, 7, 613], [2, 3, 7, 613]),
  (25889, 3, [2, 2, 2, 2, 2, 809], [2, 809]),
  (25999, 7, [2, 3, 7, 619], [2, 3, 7, 619]),
  (26293, 6, [2, 2, 3, 7, 313], [2, 3, 7, 313]),
  (26317, 6, [2, 2, 3, 3, 17, 43], [2, 3, 17, 43]),
  (26489, 3, [2, 2, 2, 7, 11, 43], [2, 7, 11, 43]),
  (26701, 22, [2, 2, 3, 5, 5, 89], [2, 3, 5, 89]),
  (26717, 2, [2, 2, 6679], [2, 6679]),
  (26821, 2, [2, 2, 3, 3, 5, 149], [2, 3, 5, 149]),
  (26849, 3, [2, 2, 2, 2, 2, 839], [2, 839]),
  (27061, 2, [2, 2, 3, 5, 11, 41], [2, 3, 5, 11, 41]),
  (27067, 2, [2, 3, 13, 347], [2, 3, 13, 347])
]
private def primes32_5 : List ℕ := [25469, 25601, 25673, 25747, 25889, 25999, 26293, 26317, 26489, 26701, 26717, 26821, 26849, 27061, 27067]
private lemma batch32_ok_5 : checkLucas32Batch [primes32_1, primes32_2, primes32_3, primes32_4] batch32_5 = true := rfl
private lemma primes32_sound_5 : ∀ p ∈ primes32_5, p.Prime := by
  have h := prime_of_checkLucas32Batch (by
    intro blk hblk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl | rfl | rfl
    · exact primes32_sound_1
    · exact primes32_sound_2
    · exact primes32_sound_3
    · exact primes32_sound_4) batch32_ok_5
  exact h

private def batch32_6 : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (27277, 6, [2, 2, 3, 2273], [2, 3, 2273]),
  (27631, 6, [2, 3, 3, 5, 307], [2, 3, 5, 307]),
  (29287, 5, [2, 3, 3, 1627], [2, 3, 1627]),
  (29917, 2, [2, 2, 3, 3, 3, 277], [2, 3, 277]),
  (31481, 6, [2, 2, 2, 5, 787], [2, 5, 787]),
  (37811, 6, [2, 5, 19, 199], [2, 5, 19, 199]),
  (39883, 3, [2, 3, 17, 17, 23], [2, 3, 17, 23]),
  (40357, 5, [2, 2, 3, 3, 19, 59], [2, 3, 19, 59]),
  (40483, 2, [2, 3, 3, 13, 173], [2, 3, 13, 173]),
  (40933, 2, [2, 2, 3, 3, 3, 379], [2, 3, 379]),
  (41299, 2, [2, 3, 6883], [2, 3, 6883]),
  (42349, 2, [2, 2, 3, 3529], [2, 3, 3529]),
  (42373, 5, [2, 2, 3, 3, 11, 107], [2, 3, 11, 107]),
  (52511, 7, [2, 5, 59, 89], [2, 5, 59, 89]),
  (62081, 6, [2, 2, 2, 2, 2, 2, 2, 5, 97], [2, 5, 97])
]
private def primes32_6 : List ℕ := [27277, 27631, 29287, 29917, 31481, 37811, 39883, 40357, 40483, 40933, 41299, 42349, 42373, 52511, 62081]
private lemma batch32_ok_6 : checkLucas32Batch [primes32_1, primes32_2, primes32_3, primes32_4, primes32_5] batch32_6 = true := rfl
private lemma primes32_sound_6 : ∀ p ∈ primes32_6, p.Prime := by
  have h := prime_of_checkLucas32Batch (by
    intro blk hblk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl | rfl | rfl | rfl
    · exact primes32_sound_1
    · exact primes32_sound_2
    · exact primes32_sound_3
    · exact primes32_sound_4
    · exact primes32_sound_5) batch32_ok_6
  exact h

private def batch32_7 : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (64781, 2, [2, 2, 5, 41, 79], [2, 5, 41, 79]),
  (65381, 3, [2, 2, 5, 7, 467], [2, 5, 7, 467]),
  (65519, 11, [2, 17, 41, 47], [2, 17, 41, 47]),
  (66221, 2, [2, 2, 5, 7, 11, 43], [2, 5, 7, 11, 43]),
  (66541, 6, [2, 2, 3, 5, 1109], [2, 3, 5, 1109]),
  (72341, 2, [2, 2, 5, 3617], [2, 5, 3617]),
  (75997, 2, [2, 2, 3, 3, 2111], [2, 3, 2111]),
  (78167, 5, [2, 11, 11, 17, 19], [2, 11, 17, 19]),
  (84533, 2, [2, 2, 7, 3019], [2, 7, 3019]),
  (85121, 6, [2, 2, 2, 2, 2, 2, 2, 5, 7, 19], [2, 5, 7, 19]),
  (87011, 2, [2, 5, 7, 11, 113], [2, 5, 7, 11, 113]),
  (89051, 2, [2, 5, 5, 13, 137], [2, 5, 13, 137]),
  (104537, 3, [2, 2, 2, 73, 179], [2, 73, 179]),
  (104711, 43, [2, 5, 37, 283], [2, 5, 37, 283]),
  (104779, 3, [2, 3, 3, 5821], [2, 3, 5821])
]
private def primes32_7 : List ℕ := [64781, 65381, 65519, 66221, 66541, 72341, 75997, 78167, 84533, 85121, 87011, 89051, 104537, 104711, 104779]
private lemma batch32_ok_7 : checkLucas32Batch [primes32_1, primes32_2, primes32_3, primes32_4, primes32_5, primes32_6] batch32_7 = true := rfl
private lemma primes32_sound_7 : ∀ p ∈ primes32_7, p.Prime := by
  have h := prime_of_checkLucas32Batch (by
    intro blk hblk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl
    · exact primes32_sound_1
    · exact primes32_sound_2
    · exact primes32_sound_3
    · exact primes32_sound_4
    · exact primes32_sound_5
    · exact primes32_sound_6) batch32_ok_7
  exact h

private def batch32_8 : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (104987, 2, [2, 7, 7499], [2, 7, 7499]),
  (104999, 11, [2, 47, 1117], [2, 47, 1117]),
  (105323, 2, [2, 7, 7523], [2, 7, 7523]),
  (105563, 2, [2, 47, 1123], [2, 47, 1123]),
  (105829, 2, [2, 2, 3, 8819], [2, 3, 8819]),
  (106213, 2, [2, 2, 3, 53, 167], [2, 3, 53, 167]),
  (106417, 7, [2, 2, 2, 2, 3, 3, 739], [2, 3, 739]),
  (110917, 6, [2, 2, 3, 3, 3, 13, 79], [2, 3, 13, 79]),
  (118801, 17, [2, 2, 2, 2, 3, 3, 3, 5, 5, 11], [2, 3, 5, 11]),
  (137201, 3, [2, 2, 2, 2, 5, 5, 7, 7, 7], [2, 5, 7]),
  (168269, 2, [2, 2, 23, 31, 59], [2, 23, 31, 59]),
  (169831, 7, [2, 3, 3, 3, 5, 17, 37], [2, 3, 5, 17, 37]),
  (170299, 2, [2, 3, 3, 9461], [2, 3, 9461]),
  (178639, 3, [2, 3, 19, 1567], [2, 3, 19, 1567]),
  (272053, 5, [2, 2, 3, 3, 3, 11, 229], [2, 3, 11, 229])
]
private def primes32_8 : List ℕ := [104987, 104999, 105323, 105563, 105829, 106213, 106417, 110917, 118801, 137201, 168269, 169831, 170299, 178639, 272053]
private lemma batch32_ok_8 : checkLucas32Batch [primes32_1, primes32_2, primes32_3, primes32_4, primes32_5, primes32_6, primes32_7] batch32_8 = true := rfl
private lemma primes32_sound_8 : ∀ p ∈ primes32_8, p.Prime := by
  have h := prime_of_checkLucas32Batch (by
    intro blk hblk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact primes32_sound_1
    · exact primes32_sound_2
    · exact primes32_sound_3
    · exact primes32_sound_4
    · exact primes32_sound_5
    · exact primes32_sound_6
    · exact primes32_sound_7) batch32_ok_8
  exact h

private def batch32_9 : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (272621, 2, [2, 2, 5, 43, 317], [2, 5, 43, 317]),
  (272879, 17, [2, 19, 43, 167], [2, 19, 43, 167]),
  (272989, 7, [2, 2, 3, 3, 7583], [2, 3, 7583]),
  (273269, 2, [2, 2, 53, 1289], [2, 53, 1289]),
  (273313, 7, [2, 2, 2, 2, 2, 3, 3, 13, 73], [2, 3, 13, 73]),
  (273473, 3, [2, 2, 2, 2, 2, 2, 4273], [2, 4273]),
  (273641, 3, [2, 2, 2, 5, 6841], [2, 5, 6841]),
  (274223, 5, [2, 13, 53, 199], [2, 13, 53, 199]),
  (274283, 2, [2, 29, 4729], [2, 29, 4729]),
  (440497, 20, [2, 2, 2, 2, 3, 3, 7, 19, 23], [2, 3, 7, 19, 23]),
  (440651, 6, [2, 5, 5, 7, 1259], [2, 5, 7, 1259]),
  (487303, 3, [2, 3, 241, 337], [2, 3, 241, 337]),
  (645571, 3, [2, 3, 3, 3, 3, 5, 797], [2, 3, 5, 797]),
  (710987, 2, [2, 433, 821], [2, 433, 821]),
  (711133, 2, [2, 2, 3, 19, 3119], [2, 3, 19, 3119])
]
private def primes32_9 : List ℕ := [272621, 272879, 272989, 273269, 273313, 273473, 273641, 274223, 274283, 440497, 440651, 487303, 645571, 710987, 711133]
private lemma batch32_ok_9 : checkLucas32Batch [primes32_1, primes32_2, primes32_3, primes32_4, primes32_5, primes32_6, primes32_7, primes32_8] batch32_9 = true := rfl
private lemma primes32_sound_9 : ∀ p ∈ primes32_9, p.Prime := by
  have h := prime_of_checkLucas32Batch (by
    intro blk hblk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact primes32_sound_1
    · exact primes32_sound_2
    · exact primes32_sound_3
    · exact primes32_sound_4
    · exact primes32_sound_5
    · exact primes32_sound_6
    · exact primes32_sound_7
    · exact primes32_sound_8) batch32_ok_9
  exact h

private def batch32_10 : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (711749, 2, [2, 2, 61, 2917], [2, 61, 2917]),
  (712939, 2, [2, 3, 31, 3833], [2, 3, 31, 3833]),
  (1112941, 2, [2, 2, 3, 3, 3, 3, 3, 5, 229], [2, 3, 5, 229]),
  (1151629, 2, [2, 2, 3, 19, 5051], [2, 3, 19, 5051]),
  (1151659, 2, [2, 3, 3, 3, 3, 7109], [2, 3, 7109]),
  (1409753, 3, [2, 2, 2, 313, 563], [2, 313, 563]),
  (1528823, 5, [2, 29, 43, 613], [2, 29, 43, 613]),
  (1800709, 10, [2, 2, 3, 7, 13, 17, 97], [2, 3, 7, 13, 17, 97]),
  (2117041, 7, [2, 2, 2, 2, 3, 5, 8821], [2, 3, 5, 8821]),
  (2175601, 11, [2, 2, 2, 2, 3, 5, 5, 7, 7, 37], [2, 3, 5, 7, 37]),
  (3011167, 3, [2, 3, 3, 131, 1277], [2, 3, 131, 1277]),
  (3011251, 3, [2, 3, 5, 5, 5, 5, 11, 73], [2, 3, 5, 11, 73]),
  (3011857, 10, [2, 2, 2, 2, 3, 17, 3691], [2, 3, 17, 3691]),
  (3012901, 2, [2, 2, 3, 5, 5, 11, 11, 83], [2, 3, 5, 11, 83]),
  (3312761, 6, [2, 2, 2, 5, 11, 7529], [2, 5, 11, 7529])
]
private def primes32_10 : List ℕ := [711749, 712939, 1112941, 1151629, 1151659, 1409753, 1528823, 1800709, 2117041, 2175601, 3011167, 3011251, 3011857, 3012901, 3312761]
private lemma batch32_ok_10 : checkLucas32Batch [primes32_1, primes32_2, primes32_3, primes32_4, primes32_5, primes32_6, primes32_7, primes32_8, primes32_9] batch32_10 = true := rfl
private lemma primes32_sound_10 : ∀ p ∈ primes32_10, p.Prime := by
  have h := prime_of_checkLucas32Batch (by
    intro blk hblk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact primes32_sound_1
    · exact primes32_sound_2
    · exact primes32_sound_3
    · exact primes32_sound_4
    · exact primes32_sound_5
    · exact primes32_sound_6
    · exact primes32_sound_7
    · exact primes32_sound_8
    · exact primes32_sound_9) batch32_ok_10
  exact h

private def batch32_11 : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (3845033, 3, [2, 2, 2, 239, 2011], [2, 239, 2011]),
  (4462867, 2, [2, 3, 3, 37, 6701], [2, 3, 37, 6701]),
  (4872583, 3, [2, 3, 3, 3, 11, 13, 631], [2, 3, 11, 13, 631]),
  (4872733, 2, [2, 2, 3, 239, 1699], [2, 3, 239, 1699]),
  (4873639, 3, [2, 3, 7, 7, 11, 11, 137], [2, 3, 7, 11, 137]),
  (5291393, 3, [2, 2, 2, 2, 2, 2, 2, 67, 617], [2, 67, 617]),
  (7882841, 3, [2, 2, 2, 5, 7, 47, 599], [2, 5, 7, 47, 599]),
  (12022937, 3, [2, 2, 2, 29, 29, 1787], [2, 29, 1787]),
  (12752423, 5, [2, 757, 8423], [2, 757, 8423]),
  (12753751, 3, [2, 3, 5, 5, 5, 5, 19, 179], [2, 3, 5, 19, 179]),
  (12754153, 7, [2, 2, 2, 3, 3, 3, 137, 431], [2, 3, 137, 431]),
  (12754459, 2, [2, 3, 3, 167, 4243], [2, 3, 167, 4243]),
  (14740301, 2, [2, 2, 5, 5, 223, 661], [2, 5, 223, 661]),
  (20634161, 3, [2, 2, 2, 2, 5, 37, 6971], [2, 5, 37, 6971]),
  (26139989, 2, [2, 2, 7, 479, 1949], [2, 7, 479, 1949])
]
private def primes32_11 : List ℕ := [3845033, 4462867, 4872583, 4872733, 4873639, 5291393, 7882841, 12022937, 12752423, 12753751, 12754153, 12754459, 14740301, 20634161, 26139989]
private lemma batch32_ok_11 : checkLucas32Batch [primes32_1, primes32_2, primes32_3, primes32_4, primes32_5, primes32_6, primes32_7, primes32_8, primes32_9, primes32_10] batch32_11 = true := rfl
private lemma primes32_sound_11 : ∀ p ∈ primes32_11, p.Prime := by
  have h := prime_of_checkLucas32Batch (by
    intro blk hblk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact primes32_sound_1
    · exact primes32_sound_2
    · exact primes32_sound_3
    · exact primes32_sound_4
    · exact primes32_sound_5
    · exact primes32_sound_6
    · exact primes32_sound_7
    · exact primes32_sound_8
    · exact primes32_sound_9
    · exact primes32_sound_10) batch32_ok_11
  exact h

private def batch32_12 : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (33385753, 5, [2, 2, 2, 3, 3, 101, 4591], [2, 3, 101, 4591]),
  (33388093, 5, [2, 2, 3, 3, 3, 19, 53, 307], [2, 3, 19, 53, 307]),
  (54020761, 13, [2, 2, 2, 3, 5, 67, 6719], [2, 3, 5, 67, 6719]),
  (78259273, 5, [2, 2, 2, 3, 7, 7, 13, 5119], [2, 3, 7, 13, 5119]),
  (87405881, 3, [2, 2, 2, 5, 241, 9067], [2, 5, 241, 9067]),
  (141424951, 3, [2, 3, 5, 5, 569, 1657], [2, 3, 5, 569, 1657]),
  (141425243, 5, [2, 7, 59, 131, 1307], [2, 7, 59, 131, 1307]),
  (148093601, 3, [2, 2, 2, 2, 2, 5, 5, 19, 9743], [2, 5, 19, 9743]),
  (228829033, 7, [2, 2, 2, 3, 3, 977, 3253], [2, 3, 977, 3253])
]
private def primes32_12 : List ℕ := [33385753, 33388093, 54020761, 78259273, 87405881, 141424951, 141425243, 148093601, 228829033]
private lemma batch32_ok_12 : checkLucas32Batch [primes32_1, primes32_2, primes32_3, primes32_4, primes32_5, primes32_6, primes32_7, primes32_8, primes32_9, primes32_10, primes32_11] batch32_12 = true := rfl
private lemma primes32_sound_12 : ∀ p ∈ primes32_12, p.Prime := by
  have h := prime_of_checkLucas32Batch (by
    intro blk hblk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact primes32_sound_1
    · exact primes32_sound_2
    · exact primes32_sound_3
    · exact primes32_sound_4
    · exact primes32_sound_5
    · exact primes32_sound_6
    · exact primes32_sound_7
    · exact primes32_sound_8
    · exact primes32_sound_9
    · exact primes32_sound_10
    · exact primes32_sound_11) batch32_ok_12
  exact h

private def batch32_13 : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (103997, 2, [2, 2, 25999], [2, 25999]),
  (105173, 2, [2, 2, 26293], [2, 26293]),
  (105269, 2, [2, 2, 26317], [2, 26317]),
  (125527, 5, [2, 3, 20921], [2, 3, 20921]),
  (169067, 2, [2, 84533], [2, 84533]),
  (170243, 2, [2, 85121], [2, 85121]),
  (272771, 2, [2, 5, 27277], [2, 5, 27277]),
  (273821, 2, [2, 2, 5, 13691], [2, 5, 13691]),
  (274403, 2, [2, 137201], [2, 137201]),
  (440507, 2, [2, 11, 20023], [2, 11, 20023]),
  (442097, 3, [2, 2, 2, 2, 27631], [2, 27631]),
  (712409, 3, [2, 2, 2, 89051], [2, 89051]),
  (712807, 3, [2, 3, 118801], [2, 3, 118801]),
  (713191, 3, [2, 3, 5, 23773], [2, 3, 5, 23773]),
  (1150957, 2, [2, 2, 3, 3, 3, 10657], [2, 3, 10657])
]
private def primes32_13 : List ℕ := [103997, 105173, 105269, 125527, 169067, 170243, 272771, 273821, 274403, 440507, 442097, 712409, 712807, 713191, 1150957]
private lemma batch32_ok_13 : checkLucas32Batch [primes32_1, primes32_2, primes32_3, primes32_4, primes32_5, primes32_6, primes32_7, primes32_8, primes32_9, primes32_10, primes32_11, primes32_12] batch32_13 = true := rfl
private lemma primes32_sound_13 : ∀ p ∈ primes32_13, p.Prime := by
  have h := prime_of_checkLucas32Batch (by
    intro blk hblk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact primes32_sound_1
    · exact primes32_sound_2
    · exact primes32_sound_3
    · exact primes32_sound_4
    · exact primes32_sound_5
    · exact primes32_sound_6
    · exact primes32_sound_7
    · exact primes32_sound_8
    · exact primes32_sound_9
    · exact primes32_sound_10
    · exact primes32_sound_11
    · exact primes32_sound_12) batch32_ok_13
  exact h

private def batch32_14 : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (1862219, 2, [2, 23, 40483], [2, 23, 40483]),
  (2607403, 3, [2, 3, 7, 62081], [2, 3, 7, 62081]),
  (2782193, 3, [2, 2, 2, 2, 7, 24841], [2, 7, 24841]),
  (3012619, 7, [2, 3, 7, 7, 10247], [2, 3, 7, 10247]),
  (3013159, 13, [2, 3, 29, 17317], [2, 3, 29, 17317]),
  (4871617, 5, [2, 2, 2, 2, 2, 2, 3, 25373], [2, 3, 25373]),
  (4872617, 3, [2, 2, 2, 7, 87011], [2, 7, 87011]),
  (4873031, 11, [2, 5, 487303], [2, 5, 487303]),
  (4873283, 2, [2, 59, 41299], [2, 59, 41299]),
  (4873321, 7, [2, 2, 2, 3, 3, 5, 13537], [2, 3, 5, 13537]),
  (5159023, 6, [2, 3, 11, 78167], [2, 3, 11, 78167]),
  (5564563, 5, [2, 3, 31, 29917], [2, 3, 31, 29917]),
  (14656307, 5, [2, 7, 83, 12613], [2, 7, 83, 12613]),
  (20634407, 5, [2, 13, 31, 25601], [2, 13, 31, 25601]),
  (33387181, 2, [2, 2, 3, 5, 19, 29287], [2, 3, 5, 19, 29287])
]
private def primes32_14 : List ℕ := [1862219, 2607403, 2782193, 3012619, 3013159, 4871617, 4872617, 4873031, 4873283, 4873321, 5159023, 5564563, 14656307, 20634407, 33387181]
private lemma batch32_ok_14 : checkLucas32Batch [primes32_1, primes32_2, primes32_3, primes32_4, primes32_5, primes32_6, primes32_7, primes32_8, primes32_9, primes32_10, primes32_11, primes32_12, primes32_13] batch32_14 = true := rfl
private lemma primes32_sound_14 : ∀ p ∈ primes32_14, p.Prime := by
  have h := prime_of_checkLucas32Batch (by
    intro blk hblk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact primes32_sound_1
    · exact primes32_sound_2
    · exact primes32_sound_3
    · exact primes32_sound_4
    · exact primes32_sound_5
    · exact primes32_sound_6
    · exact primes32_sound_7
    · exact primes32_sound_8
    · exact primes32_sound_9
    · exact primes32_sound_10
    · exact primes32_sound_11
    · exact primes32_sound_12
    · exact primes32_sound_13) batch32_ok_14
  exact h

private def batch32_15 : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (33388231, 3, [2, 3, 5, 1112941], [2, 3, 5, 1112941]),
  (54021271, 3, [2, 3, 5, 1800709], [2, 3, 5, 1800709]),
  (54021397, 2, [2, 2, 3, 11, 13, 31481], [2, 3, 11, 13, 31481]),
  (87404687, 5, [2, 31, 1409753], [2, 31, 1409753]),
  (96932503, 5, [2, 3, 3, 199, 27061], [2, 3, 199, 27061]),
  (211476953, 3, [2, 2, 2, 2383, 11093], [2, 2383, 11093]),
  (228828781, 2, [2, 2, 3, 3, 3, 5, 19, 22303], [2, 3, 5, 19, 22303]),
  (413364191, 7, [2, 5, 19, 2175601], [2, 5, 19, 2175601]),
  (422953631, 7, [2, 5, 11, 3845033], [2, 5, 11, 3845033]),
  (599075921, 6, [2, 2, 2, 2, 5, 17, 440497], [2, 5, 17, 440497]),
  (1568398549, 2, [2, 2, 3, 19, 131, 52511], [2, 3, 19, 131, 52511]),
  (1568399341, 10, [2, 2, 3, 5, 26139989], [2, 3, 5, 26139989]),
  (2537723077, 2, [2, 2, 3, 7, 17, 47, 37811], [2, 3, 7, 17, 47, 37811]),
  (4106120969, 3, [2, 2, 2, 97, 5291393], [2, 97, 5291393])
]
private def primes32_15 : List ℕ := [33388231, 54021271, 54021397, 87404687, 96932503, 211476953, 228828781, 413364191, 422953631, 599075921, 1568398549, 1568399341, 2537723077, 4106120969]
private lemma batch32_ok_15 : checkLucas32Batch [primes32_1, primes32_2, primes32_3, primes32_4, primes32_5, primes32_6, primes32_7, primes32_8, primes32_9, primes32_10, primes32_11, primes32_12, primes32_13, primes32_14] batch32_15 = true := rfl
private lemma primes32_sound_15 : ∀ p ∈ primes32_15, p.Prime := by
  have h := prime_of_checkLucas32Batch (by
    intro blk hblk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact primes32_sound_1
    · exact primes32_sound_2
    · exact primes32_sound_3
    · exact primes32_sound_4
    · exact primes32_sound_5
    · exact primes32_sound_6
    · exact primes32_sound_7
    · exact primes32_sound_8
    · exact primes32_sound_9
    · exact primes32_sound_10
    · exact primes32_sound_11
    · exact primes32_sound_12
    · exact primes32_sound_13
    · exact primes32_sound_14) batch32_ok_15
  exact h

private def batch32_16 : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (3012649, 7, [2, 2, 2, 3, 125527], [2, 3, 125527]),
  (5564387, 2, [2, 2782193], [2, 2782193]),
  (20636093, 2, [2, 2, 5159023], [2, 5159023]),
  (33387379, 2, [2, 3, 5564563], [2, 3, 5564563]),
  (370251227, 2, [2, 71, 2607403], [2, 71, 2607403]),
  (969325031, 11, [2, 5, 96932503], [2, 5, 96932503]),
  (2537721787, 2, [2, 3, 422953631], [2, 3, 422953631]),
  (2537723437, 6, [2, 2, 3, 211476953], [2, 3, 211476953])
]
private def primes32_16 : List ℕ := [3012649, 5564387, 20636093, 33387379, 370251227, 969325031, 2537721787, 2537723437]
private lemma batch32_ok_16 : checkLucas32Batch [primes32_1, primes32_2, primes32_3, primes32_4, primes32_5, primes32_6, primes32_7, primes32_8, primes32_9, primes32_10, primes32_11, primes32_12, primes32_13, primes32_14, primes32_15] batch32_16 = true := rfl
private lemma primes32_sound_16 : ∀ p ∈ primes32_16, p.Prime := by
  have h := prime_of_checkLucas32Batch (by
    intro blk hblk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact primes32_sound_1
    · exact primes32_sound_2
    · exact primes32_sound_3
    · exact primes32_sound_4
    · exact primes32_sound_5
    · exact primes32_sound_6
    · exact primes32_sound_7
    · exact primes32_sound_8
    · exact primes32_sound_9
    · exact primes32_sound_10
    · exact primes32_sound_11
    · exact primes32_sound_12
    · exact primes32_sound_13
    · exact primes32_sound_14
    · exact primes32_sound_15) batch32_ok_16
  exact h

private def batch32_17 : List (ℕ × ℕ × List ℕ × List ℕ) := [
  (33386323, 2, [2, 3, 5564387], [2, 3, 5564387])
]
private def primes32_17 : List ℕ := [33386323]
private lemma batch32_ok_17 : checkLucas32Batch [primes32_1, primes32_2, primes32_3, primes32_4, primes32_5, primes32_6, primes32_7, primes32_8, primes32_9, primes32_10, primes32_11, primes32_12, primes32_13, primes32_14, primes32_15, primes32_16] batch32_17 = true := rfl
private lemma primes32_sound_17 : ∀ p ∈ primes32_17, p.Prime := by
  have h := prime_of_checkLucas32Batch (by
    intro blk hblk
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hblk
    rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact primes32_sound_1
    · exact primes32_sound_2
    · exact primes32_sound_3
    · exact primes32_sound_4
    · exact primes32_sound_5
    · exact primes32_sound_6
    · exact primes32_sound_7
    · exact primes32_sound_8
    · exact primes32_sound_9
    · exact primes32_sound_10
    · exact primes32_sound_11
    · exact primes32_sound_12
    · exact primes32_sound_13
    · exact primes32_sound_14
    · exact primes32_sound_15
    · exact primes32_sound_16) batch32_ok_17
  exact h

private def known32Blocks : List (List ℕ) := [primes32_1, primes32_2, primes32_3, primes32_4, primes32_5, primes32_6, primes32_7, primes32_8, primes32_9, primes32_10, primes32_11, primes32_12, primes32_13, primes32_14, primes32_15, primes32_16, primes32_17]
private lemma known32_sound : ∀ blk ∈ known32Blocks, ∀ p ∈ blk, p.Prime := by
  intro blk hblk
  simp only [known32Blocks, List.mem_cons, List.not_mem_nil, or_false] at hblk
  rcases hblk with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact primes32_sound_1
  · exact primes32_sound_2
  · exact primes32_sound_3
  · exact primes32_sound_4
  · exact primes32_sound_5
  · exact primes32_sound_6
  · exact primes32_sound_7
  · exact primes32_sound_8
  · exact primes32_sound_9
  · exact primes32_sound_10
  · exact primes32_sound_11
  · exact primes32_sound_12
  · exact primes32_sound_13
  · exact primes32_sound_14
  · exact primes32_sound_15
  · exact primes32_sound_16
  · exact primes32_sound_17

private lemma prime_gt32_1_ok :
    checkLucasHorner (known32Blocks) 45537551911 3 [2, 3, 3, 5, 239, 2117041]
      [(10, 59049), (39487, 20823792433), (58918, 1)]
      [(2, 45537551910, [(5, 243), (19743, 22942020025), (62227, 45537551910)]), (3, 44088828541, [(3, 27), (35007, 11274277474), (63330, 44088828541)]), (5, 22636400012, [(2, 9), (7897, 44459732861), (37998, 22636400012)]), (239, 23480313495, [(2907, 34288957934), (20538, 23480313495)]), (2117041, 43799288388, [(21510, 43799288388)])] = true := rfl

private lemma prime_gt32_1 : Nat.Prime 45537551911 :=
  prime_of_checkLucasHorner (known32_sound) prime_gt32_1_ok

private lemma prime_gt32_2_ok :
    checkLucasHorner ([45537551911] :: known32Blocks) 135062124193 5 [2, 2, 2, 2, 2, 3, 3, 3, 3, 277, 313, 601]
      [(31, 124909907742), (29268, 54378654980), (30368, 1)]
      [(2, 135062124192, [(15, 30517578125), (47402, 31155429044), (15184, 135062124192)]), (3, 40062126340, [(10, 9765625), (31601, 4693452699), (31968, 40062126340)]), (277, 12393038427, [(7440, 79337372753), (1056, 12393038427)]), (313, 93826601471, [(6584, 82922933905), (19360, 93826601471)]), (601, 38457823790, [(3429, 39503317364), (6048, 38457823790)])] = true := rfl

private lemma prime_gt32_2 : Nat.Prime 135062124193 :=
  prime_of_checkLucasHorner (by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hrest
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl
      · exact prime_gt32_1
    · exact known32_sound blk hrest) prime_gt32_2_ok

private lemma prime_gt32_3_ok :
    checkLucasHorner ([45537551911, 135062124193] :: known32Blocks) 505019159237 2 [2, 2, 269, 307, 1528823]
      [(117, 433933280181), (38268, 160011972903), (53956, 1)]
      [(2, 505019159236, [(58, 286381219497), (51902, 77296604343), (26978, 505019159236)]), (269, 233792186101, [(28646, 174494396204), (50388, 233792186101)]), (307, 322756724336, [(25100, 451844651881), (59948, 322756724336)]), (1528823, 324683579052, [(5, 32), (2652, 324683579052)])] = true := rfl

private lemma prime_gt32_3 : Nat.Prime 505019159237 :=
  prime_of_checkLucasHorner (by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hrest
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl
      · exact prime_gt32_1
      · exact prime_gt32_2
    · exact known32_sound blk hrest) prime_gt32_3_ok

private lemma prime_gt32_4_ok :
    checkLucasHorner ([45537551911, 135062124193, 505019159237] :: known32Blocks) 902016826573 2 [2, 2, 3, 16843, 4462867]
      [(210, 553364319490), (1124, 781003124149), (31948, 1)]
      [(2, 902016826572, [(105, 671522676734), (562, 253319282039), (15974, 902016826572)]), (3, 755415883537, [(70, 855779879395), (374, 7661592412), (54340, 755415883537)]), (16843, 668168562761, [(817, 427814057862), (11492, 668168562761)]), (4462867, 496073032885, [(3, 8), (5508, 496073032885)])] = true := rfl

private lemma prime_gt32_4 : Nat.Prime 902016826573 :=
  prime_of_checkLucasHorner (by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hrest
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl
      · exact prime_gt32_1
      · exact prime_gt32_2
      · exact prime_gt32_3
    · exact known32_sound blk hrest) prime_gt32_4_ok

private lemma prime_gt32_5_ok :
    checkLucasHorner ([45537551911, 135062124193, 505019159237, 902016826573] :: known32Blocks) 1800975892129 26 [2, 2, 2, 2, 2, 3, 7, 809, 3312761]
      [(419, 744988202652), (21127, 1418961715292), (16032, 1)]
      [(2, 1800975892128, [(209, 420855206049), (43331, 991269933133), (40784, 1800975892128)]), (3, 185902666894, [(139, 755133954575), (50733, 81660655012), (5344, 185902666894)]), (7, 1308124307828, [(59, 196741911922), (59191, 1428633113348), (58464, 1308124307828)]), (809, 1372010226004, [(33968, 7253064047), (48544, 1372010226004)]), (3312761, 1168791596789, [(8, 208827064576), (19360, 1168791596789)])] = true := rfl

private lemma prime_gt32_5 : Nat.Prime 1800975892129 :=
  prime_of_checkLucasHorner (by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hrest
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl
      · exact prime_gt32_1
      · exact prime_gt32_2
      · exact prime_gt32_3
      · exact prime_gt32_4
    · exact known32_sound blk hrest) prime_gt32_5_ok

private lemma prime_gt32_6_ok :
    checkLucasHorner ([45537551911, 135062124193, 505019159237, 902016826573, 1800975892129] :: known32Blocks) 2139295486729 19 [2, 2, 2, 3, 17, 67, 78259273]
      [(498, 1325208852976), (6130, 842294527718), (37640, 1)]
      [(2, 2139295486728, [(249, 752710629386), (3065, 1231460805704), (18820, 2139295486728)]), (3, 714131986461, [(166, 1894271146280), (2043, 300263181306), (34392, 714131986461)]), (17, 157530935784, [(29, 722705169346), (19635, 1934477453531), (60040, 157530935784)]), (67, 1601000416572, [(7, 893871739), (28457, 312946878804), (54360, 1601000416572)]), (78259273, 1355935471095, [(27336, 1355935471095)])] = true := rfl

private lemma prime_gt32_6 : Nat.Prime 2139295486729 :=
  prime_of_checkLucasHorner (by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hrest
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl
      · exact prime_gt32_1
      · exact prime_gt32_2
      · exact prime_gt32_3
      · exact prime_gt32_4
      · exact prime_gt32_5
    · exact known32_sound blk hrest) prime_gt32_6_ok

private lemma prime_gt32_7_ok :
    checkLucasHorner ([45537551911, 135062124193, 505019159237, 902016826573, 1800975892129, 2139295486729] :: known32Blocks) 5266385260679 7 [2, 178639, 14740301]
      [(1226, 4249056365711), (11525, 3553645117563), (53382, 1)]
      [(2, 5266385260678, [(613, 2176142917568), (5762, 4744887607446), (59459, 5266385260678)]), (178639, 3414064406737, [(449, 247312852119), (54938, 3414064406737)]), (14740301, 169132390145, [(5, 16807), (29598, 169132390145)])] = true := rfl

private lemma prime_gt32_7 : Nat.Prime 5266385260679 :=
  prime_of_checkLucasHorner (by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hrest
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_gt32_1
      · exact prime_gt32_2
      · exact prime_gt32_3
      · exact prime_gt32_4
      · exact prime_gt32_5
      · exact prime_gt32_6
    · exact known32_sound blk hrest) prime_gt32_7_ok

private lemma prime_gt32_8_ok :
    checkLucasHorner ([45537551911, 135062124193, 505019159237, 902016826573, 1800975892129, 2139295486729, 5266385260679] :: known32Blocks) 12629534701079 7 [2, 787, 72341, 110917]
      [(2940, 11644928901265), (35565, 3942067876567), (62998, 1)]
      [(2, 12629534701078, [(1470, 12533558921126), (17782, 5652139578164), (64267, 12629534701078)]), (787, 11302106283964, [(3, 343), (48260, 4653663066778), (24146, 11302106283964)]), (72341, 2167502405270, [(2663, 5858384007531), (60990, 2167502405270)]), (110917, 7554551436562, [(1737, 4339706583265), (28702, 7554551436562)])] = true := rfl

private lemma prime_gt32_8 : Nat.Prime 12629534701079 :=
  prime_of_checkLucasHorner (by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hrest
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_gt32_1
      · exact prime_gt32_2
      · exact prime_gt32_3
      · exact prime_gt32_4
      · exact prime_gt32_5
      · exact prime_gt32_6
      · exact prime_gt32_7
    · exact known32_sound blk hrest) prime_gt32_8_ok

private lemma prime_gt32_9_ok :
    checkLucasHorner ([45537551911, 135062124193, 505019159237, 902016826573, 1800975892129, 2139295486729, 5266385260679, 12629534701079] :: known32Blocks) 16022078442563 2 [2, 269, 2477, 12022937]
      [(3730, 1983718307570), (28235, 8452752450773), (19522, 1)]
      [(2, 16022078442562, [(1865, 9092409921786), (14117, 9706861026998), (42529, 16022078442562)]), (269, 14880725675126, [(13, 8192), (56870, 5844247993694), (22730, 14880725675126)]), (2477, 5145328794000, [(1, 2), (33163, 13578341905137), (2442, 5145328794000)]), (12022937, 5154340023159, [(20, 1048576), (21906, 5154340023159)])] = true := rfl

private lemma prime_gt32_9 : Nat.Prime 16022078442563 :=
  prime_of_checkLucasHorner (by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hrest
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_gt32_1
      · exact prime_gt32_2
      · exact prime_gt32_3
      · exact prime_gt32_4
      · exact prime_gt32_5
      · exact prime_gt32_6
      · exact prime_gt32_7
      · exact prime_gt32_8
    · exact known32_sound blk hrest) prime_gt32_9_ok

private lemma prime_gt32_10_ok :
    checkLucasHorner ([45537551911, 135062124193, 505019159237, 902016826573, 1800975892129, 2139295486729, 5266385260679, 12629534701079, 16022078442563] :: known32Blocks) 25259069402159 13 [2, 12629534701079]
      [(5881, 2371138287529), (5595, 4411464932710), (60462, 1)]
      [(2, 25259069402158, [(2940, 18137404727431), (35565, 19486900665685), (62999, 25259069402158)]), (12629534701079, 169, [(2, 169)])] = true := rfl

private lemma prime_gt32_10 : Nat.Prime 25259069402159 :=
  prime_of_checkLucasHorner (by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hrest
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_gt32_1
      · exact prime_gt32_2
      · exact prime_gt32_3
      · exact prime_gt32_4
      · exact prime_gt32_5
      · exact prime_gt32_6
      · exact prime_gt32_7
      · exact prime_gt32_8
      · exact prime_gt32_9
    · exact known32_sound blk hrest) prime_gt32_10_ok

private lemma prime_gt32_11_ok :
    checkLucasHorner ([45537551911, 135062124193, 505019159237, 902016826573, 1800975892129, 2139295486729, 5266385260679, 12629534701079, 16022078442563, 25259069402159] :: known32Blocks) 32417566058323 2 [2, 3, 3, 1800975892129]
      [(7547, 8866924160638), (52610, 8896967395150), (26450, 1)]
      [(2, 32417566058322, [(3773, 546857726557), (59073, 31125562566809), (13225, 32417566058322)]), (3, 22242997201527, [(2515, 25573088466118), (61227, 30616231069001), (30662, 22242997201527)]), (1800975892129, 262144, [(18, 262144)])] = true := rfl

private lemma prime_gt32_11 : Nat.Prime 32417566058323 :=
  prime_of_checkLucasHorner (by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hrest
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_gt32_1
      · exact prime_gt32_2
      · exact prime_gt32_3
      · exact prime_gt32_4
      · exact prime_gt32_5
      · exact prime_gt32_6
      · exact prime_gt32_7
      · exact prime_gt32_8
      · exact prime_gt32_9
      · exact prime_gt32_10
    · exact known32_sound blk hrest) prime_gt32_11_ok

private lemma prime_gt32_12_ok :
    checkLucasHorner ([45537551911, 135062124193, 505019159237, 902016826573, 1800975892129, 2139295486729, 5266385260679, 12629534701079, 16022078442563, 25259069402159, 32417566058323] :: known32Blocks) 93247734088259 2 [2, 1693, 1879, 14656307]
      [(21710, 15114259266978), (60945, 67583103638483), (578, 1)]
      [(2, 93247734088258, [(10855, 4066593493833), (30472, 56547294222337), (33057, 93247734088258)]), (1693, 70631660876710, [(12, 4096), (53997, 13409827693465), (46762, 70631660876710)]), (1879, 76788401882552, [(11, 2048), (36340, 82136613559230), (37006, 76788401882552)]), (14656307, 2142837439139, [(97, 13743081387445), (5302, 2142837439139)])] = true := rfl

private lemma prime_gt32_12 : Nat.Prime 93247734088259 :=
  prime_of_checkLucasHorner (by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hrest
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_gt32_1
      · exact prime_gt32_2
      · exact prime_gt32_3
      · exact prime_gt32_4
      · exact prime_gt32_5
      · exact prime_gt32_6
      · exact prime_gt32_7
      · exact prime_gt32_8
      · exact prime_gt32_9
      · exact prime_gt32_10
      · exact prime_gt32_11
    · exact known32_sound blk hrest) prime_gt32_12_ok

private lemma prime_gt32_13_ok :
    checkLucasHorner ([45537551911, 135062124193, 505019159237, 902016826573, 1800975892129, 2139295486729, 5266385260679, 12629534701079, 16022078442563, 25259069402159, 32417566058323, 93247734088259] :: known32Blocks) 148789288586761 29 [2, 2, 2, 3, 5, 1801, 9059, 75997]
      [(34642, 126485801631352), (46257, 103774042509386), (19976, 1)]
      [(2, 148789288586760, [(17321, 139066230880041), (23128, 81046305399384), (42756, 148789288586760)]), (3, 3250869094990, [(11547, 134242399222332), (37264, 117288599067880), (28504, 3250869094990)]), (5, 20405432856501, [(6928, 27008283059712), (35465, 123718880121701), (56424, 20405432856501)]), (1801, 85297519613168, [(19, 62321740630118), (15418, 71091612287101), (6088, 85297519613168)]), (9059, 80408390043614, [(3, 24389), (54009, 1752176923448), (35928, 80408390043614)]), (75997, 140879672754341, [(29874, 93503101269286), (8616, 140879672754341)])] = true := rfl

private lemma prime_gt32_13 : Nat.Prime 148789288586761 :=
  prime_of_checkLucasHorner (by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hrest
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_gt32_1
      · exact prime_gt32_2
      · exact prime_gt32_3
      · exact prime_gt32_4
      · exact prime_gt32_5
      · exact prime_gt32_6
      · exact prime_gt32_7
      · exact prime_gt32_8
      · exact prime_gt32_9
      · exact prime_gt32_10
      · exact prime_gt32_11
      · exact prime_gt32_12
    · exact known32_sound blk hrest) prime_gt32_13_ok

private lemma prime_gt32_14_ok :
    checkLucasHorner ([45537551911, 135062124193, 505019159237, 902016826573, 1800975892129, 2139295486729, 5266385260679, 12629534701079, 16022078442563, 25259069402159, 32417566058323, 93247734088259, 148789288586761] :: known32Blocks) 3534042310202773 5 [2, 2, 3, 3, 3, 3, 3, 24551, 148093601]
      [(12, 244140625), (36401, 840510225900238), (22661, 2669725642854767), (21908, 1)]
      [(2, 3534042310202772, [(6, 15625), (18200, 1638650510866356), (44098, 3497799275252583), (43722, 3534042310202772)]), (3, 1347895627669987, [(4, 625), (12133, 2024419204044663), (51244, 1722055444718722), (29148, 1347895627669987)]), (24551, 2648656200603395, [(33, 2933383424321819), (33768, 2475428141249949), (39756, 2648656200603395)]), (148093601, 3122661014878230, [(364, 1643013255350615), (8468, 3122661014878230)])] = true := rfl

private lemma prime_gt32_14 : Nat.Prime 3534042310202773 :=
  prime_of_checkLucasHorner (by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hrest
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_gt32_1
      · exact prime_gt32_2
      · exact prime_gt32_3
      · exact prime_gt32_4
      · exact prime_gt32_5
      · exact prime_gt32_6
      · exact prime_gt32_7
      · exact prime_gt32_8
      · exact prime_gt32_9
      · exact prime_gt32_10
      · exact prime_gt32_11
      · exact prime_gt32_12
      · exact prime_gt32_13
    · exact known32_sound blk hrest) prime_gt32_14_ok

private lemma prime_gt32_15_ok :
    checkLucasHorner ([45537551911, 135062124193, 505019159237, 902016826573, 1800975892129, 2139295486729, 5266385260679, 12629534701079, 16022078442563, 25259069402159, 32417566058323, 93247734088259, 148789288586761, 3534042310202773] :: known32Blocks) 24610209897703303 3 [2, 3, 3, 53, 191, 135062124193]
      [(87, 18256744334882300), (28379, 17020688610211879), (716, 2352410924906719), (59270, 1)]
      [(2, 24610209897703302, [(43, 5987778970422213), (46957, 10468028798609271), (33126, 8741615297841083), (29635, 24610209897703302)]), (3, 1224750455899717, [(29, 68630377364883), (9459, 206538884147573), (43929, 6099311368396654), (41602, 1224750455899717)]), (53, 15849034201031810, [(1, 3), (42577, 6086041737513119), (27217, 18630140026596109), (9774, 15849034201031810)]), (191, 24272215747626233, [(30000, 24226840301732134), (3778, 3603836951095943), (5114, 24272215747626233)]), (135062124193, 3212466169566646, [(2, 9), (51142, 3212466169566646)])] = true := rfl

private lemma prime_gt32_15 : Nat.Prime 24610209897703303 :=
  prime_of_checkLucasHorner (by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hrest
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_gt32_1
      · exact prime_gt32_2
      · exact prime_gt32_3
      · exact prime_gt32_4
      · exact prime_gt32_5
      · exact prime_gt32_6
      · exact prime_gt32_7
      · exact prime_gt32_8
      · exact prime_gt32_9
      · exact prime_gt32_10
      · exact prime_gt32_11
      · exact prime_gt32_12
      · exact prime_gt32_13
      · exact prime_gt32_14
    · exact known32_sound blk hrest) prime_gt32_15_ok

private lemma prime_gt32_16_ok :
    checkLucasHorner ([45537551911, 135062124193, 505019159237, 902016826573, 1800975892129, 2139295486729, 5266385260679, 12629534701079, 16022078442563, 25259069402159, 32417566058323, 93247734088259, 148789288586761, 3534042310202773, 24610209897703303] :: known32Blocks) 580696784543859649 11 [2, 2, 2, 2, 2, 2, 3, 7, 479, 902016826573]
      [(2063, 210763528238040666), (3238, 110116003823038525), (7410, 261591822270536440), (50112, 1)]
      [(2, 580696784543859648, [(1031, 318571943459952352), (34387, 38166698231701286), (3705, 149871294657912536), (25056, 580696784543859648)]), (3, 199365373227907480, [(687, 563608896336419943), (44770, 448043535571508534), (2470, 422869925097071601), (16704, 199365373227907480)]), (7, 186949981471886146, [(294, 59137249328809841), (47274, 482495457308565990), (1058, 259918959555230482), (44608, 186949981471886146)]), (479, 473628775303787030, [(4, 14641), (20119, 138176322396227652), (3983, 59908867969645701), (13376, 473628775303787030)]), (902016826573, 404255998627030932, [(9, 2357947691), (53952, 404255998627030932)])] = true := rfl

private lemma prime_gt32_16 : Nat.Prime 580696784543859649 :=
  prime_of_checkLucasHorner (by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hrest
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_gt32_1
      · exact prime_gt32_2
      · exact prime_gt32_3
      · exact prime_gt32_4
      · exact prime_gt32_5
      · exact prime_gt32_6
      · exact prime_gt32_7
      · exact prime_gt32_8
      · exact prime_gt32_9
      · exact prime_gt32_10
      · exact prime_gt32_11
      · exact prime_gt32_12
      · exact prime_gt32_13
      · exact prime_gt32_14
      · exact prime_gt32_15
    · exact known32_sound blk hrest) prime_gt32_16_ok

private lemma prime_gt32_17_ok :
    checkLucasHorner ([45537551911, 135062124193, 505019159237, 902016826573, 1800975892129, 2139295486729, 5266385260679, 12629534701079, 16022078442563, 25259069402159, 32417566058323, 93247734088259, 148789288586761, 3534042310202773, 24610209897703303, 580696784543859649] :: known32Blocks) 16860207025497409477 5 [2, 2, 3, 7, 19, 71, 148789288586761]
      [(59899, 3906749379798822879), (31989, 274541877684871948), (57937, 8787220495369128149), (34756, 1)]
      [(2, 16860207025497409476, [(29949, 4432341463604262188), (48762, 14740497458659240649), (61736, 16282170213227194361), (50146, 16860207025497409476)]), (3, 10017032060540108346, [(19966, 2951865621111294449), (32508, 2798229222605032127), (41157, 1630915091218548168), (55276, 10017032060540108346)]), (7, 14548715430318067916, [(8557, 586965908158776478), (4569, 1037043995238118166), (64450, 10613371132077328194), (33052, 14548715430318067916)]), (19, 10209887012770305426, [(3152, 5111216893617986217), (39625, 15245925677489935163), (37541, 14474933349024469880), (63916, 10209887012770305426)]), (71, 3936026079652116374, [(843, 372965889459919422), (42910, 7506367174373452334), (33122, 12439690559507665400), (32796, 3936026079652116374)]), (148789288586761, 9054024563035161290, [(1, 5), (47780, 9054024563035161290)])] = true := rfl

private lemma prime_gt32_17 : Nat.Prime 16860207025497409477 :=
  prime_of_checkLucasHorner (by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hrest
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_gt32_1
      · exact prime_gt32_2
      · exact prime_gt32_3
      · exact prime_gt32_4
      · exact prime_gt32_5
      · exact prime_gt32_6
      · exact prime_gt32_7
      · exact prime_gt32_8
      · exact prime_gt32_9
      · exact prime_gt32_10
      · exact prime_gt32_11
      · exact prime_gt32_12
      · exact prime_gt32_13
      · exact prime_gt32_14
      · exact prime_gt32_15
      · exact prime_gt32_16
    · exact known32_sound blk hrest) prime_gt32_17_ok

private lemma prime_gt32_18_ok :
    checkLucasHorner ([45537551911, 135062124193, 505019159237, 902016826573, 1800975892129, 2139295486729, 5266385260679, 12629534701079, 16022078442563, 25259069402159, 32417566058323, 93247734088259, 148789288586761, 3534042310202773, 24610209897703303, 580696784543859649, 16860207025497409477] :: known32Blocks) 792070839848372255033 3 [2, 2, 2, 229, 13337, 32417566058323]
      [(42, 109418989131512359209), (61488, 222243882185084193354), (59461, 766334761121288023562), (23435, 249176659512913104345), (47416, 1)]
      [(2, 792070839848372255032, [(21, 10460353203), (30744, 750981609794502179249), (29730, 249981425872279734824), (44485, 276815508341977319838), (56476, 792070839848372255032)]), (229, 75930844825559137818, [(12288, 388126483482781897228), (13996, 552002061416536605486), (30151, 449613064979222723925), (39128, 75930844825559137818)]), (13337, 272997116099783206075, [(210, 284082837408500160324), (65014, 584931630911244789111), (44339, 381343982411933071001), (27128, 272997116099783206075)]), (32417566058323, 671962664475120474676, [(372, 726844990737130789), (53992, 671962664475120474676)])] = true := rfl

private lemma prime_gt32_18 : Nat.Prime 792070839848372255033 :=
  prime_of_checkLucasHorner (by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hrest
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_gt32_1
      · exact prime_gt32_2
      · exact prime_gt32_3
      · exact prime_gt32_4
      · exact prime_gt32_5
      · exact prime_gt32_6
      · exact prime_gt32_7
      · exact prime_gt32_8
      · exact prime_gt32_9
      · exact prime_gt32_10
      · exact prime_gt32_11
      · exact prime_gt32_12
      · exact prime_gt32_13
      · exact prime_gt32_14
      · exact prime_gt32_15
      · exact prime_gt32_16
      · exact prime_gt32_17
    · exact known32_sound blk hrest) prime_gt32_18_ok

private lemma prime_gt32_19_ok :
    checkLucasHorner ([45537551911, 135062124193, 505019159237, 902016826573, 1800975892129, 2139295486729, 5266385260679, 12629534701079, 16022078442563, 25259069402159, 32417566058323, 93247734088259, 148789288586761, 3534042310202773, 24610209897703303, 580696784543859649, 16860207025497409477, 792070839848372255033] :: known32Blocks) 14213134522220588581591 3 [2, 3, 3, 3, 3, 5, 23, 31, 24610209897703303]
      [(770, 7886690727682881460760), (32477, 2695261081061883850462), (28555, 5927504889083152198461), (42888, 7142879845492294718614), (17110, 1)]
      [(2, 14213134522220588581590, [(385, 222424653236190390744), (16238, 2563751760012616625484), (47045, 13392373287774014556185), (54212, 11230506978586506468501), (8555, 14213134522220588581590)]), (3, 7653783512833872868259, [(256, 565531771711917985422), (54516, 10230933131971973010854), (31363, 4523677470032576620249), (57986, 5755163562425594285148), (49394, 7653783512833872868259)]), (5, 12682756754541346793471, [(154, 9176482759600857328113), (6495, 3435847232699363207405), (31925, 8013071578791071416234), (34792, 12972040063347360292599), (3422, 12682756754541346793471)]), (23, 13317136612451272229778, [(33, 5559060566555523), (32755, 13968152007706074106730), (24036, 12125999161146421113016), (44605, 13264203295135691463507), (37786, 13317136612451272229778)]), (31, 1075657987819899649272, [(24, 282429536481), (56013, 13407406686264442184691), (22061, 5889673568963008914118), (52121, 4489520013028302841767), (2666, 1075657987819899649272)]), (24610209897703303, 780172118949876510724, [(8, 6561), (53242, 780172118949876510724)])] = true := rfl

private lemma prime_gt32_19 : Nat.Prime 14213134522220588581591 :=
  prime_of_checkLucasHorner (by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hrest
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_gt32_1
      · exact prime_gt32_2
      · exact prime_gt32_3
      · exact prime_gt32_4
      · exact prime_gt32_5
      · exact prime_gt32_6
      · exact prime_gt32_7
      · exact prime_gt32_8
      · exact prime_gt32_9
      · exact prime_gt32_10
      · exact prime_gt32_11
      · exact prime_gt32_12
      · exact prime_gt32_13
      · exact prime_gt32_14
      · exact prime_gt32_15
      · exact prime_gt32_16
      · exact prime_gt32_17
      · exact prime_gt32_18
    · exact known32_sound blk hrest) prime_gt32_19_ok

private lemma prime_gt32_20_ok :
    checkLucasHorner ([45537551911, 135062124193, 505019159237, 902016826573, 1800975892129, 2139295486729, 5266385260679, 12629534701079, 16022078442563, 25259069402159, 32417566058323, 93247734088259, 148789288586761, 3534042310202773, 24610209897703303, 580696784543859649, 16860207025497409477, 792070839848372255033, 14213134522220588581591] :: known32Blocks) 101544280938464301565515308865666728432848249 7 [2, 2, 2, 3, 3, 3, 5266385260679, 25259069402159, 3534042310202773]
      [(4, 2401), (36267, 75649136815112485972774768760650105398802516), (53838, 101387986398231763188174409787866538846374397), (4314, 98332880881770686223658513410825831259592951), (60925, 15934517012745704461733992059914759516135681), (231, 60603315917202205721318609336566436575675451), (23060, 87246336032915624654436823977549923348662472), (30026, 87224457364465729285495571714069237902955021), (61261, 35341316408188090358103156711214130971078882), (19832, 1)]
      [(2, 101544280938464301565515308865666728432848248, [(2, 49), (18133, 88900805852350042218418448206373379491856116), (59687, 50910688245535594095640515954253019484832912), (2157, 66859577436335546784660022502334031191828095), (30462, 93405605710601046042458372208922664324395341), (32883, 40825647712632109879307105168376618770163927), (44298, 59155272215509013133011893996938147744628326), (15013, 56977418957548893930125042872093417196162027), (30630, 13688898465228568171845171229887786100501035), (42684, 101544280938464301565515308865666728432848248)]), (3, 3721117157915896652455682306972911971162605, [(1, 7), (33934, 31407231688863340199017226928654537838078580), (39791, 88045340566683292804004310644291967901012011), (23283, 6188580080632850504641999959094330840265635), (42153, 7662421554702541228078571170537485207499987), (43767, 57633368552812387629591762004672295343099022), (51377, 80348088348471903544462974728430696580261719), (31854, 93195111682926945759165235657397465474880252), (20420, 22608410512186574124461237803851777964306294), (28456, 3721117157915896652455682306972911971162605)]), (5266385260679, 77208992018951456694093993006005358679887037, [(243, 54088790977483019199548053679024749094042250), (24109, 60922269469687759565288440841585481508136255), (23467, 34453077595564729519905426714645822265099875), (41986, 7613920118011584048177908484221566089307629), (24994, 7115413810970008925818376330522536123167819), (42359, 36836099329834338602894680296853196814121017), (31944, 77208992018951456694093993006005358679887037)]), (25259069402159, 93144853161495762244125761494254911245391047, [(50, 1798465042647412146620280340569649349251249), (48558, 48168073680848038629201490721446461397256160), (31131, 86573264119499237433406929505250790096153697), (53294, 95646799220792610209831293419290798950489120), (4949, 93591331073456215081412957747451930295060318), (41945, 19666292330163525622591665134898761818449167), (54280, 93144853161495762244125761494254911245391047)]), (3534042310202773, 850790014172941514406647725687305993080381, [(23767, 6648661651876929013398938364810496997860936), (34806, 26430495127849635057075375959633198058353049), (754, 28117735337884896668316053672088389691160701), (53915, 92362213510211305918425191482654036547631206), (15119, 53580713182771979961639839969200582792862282), (18840, 850790014172941514406647725687305993080381)])] = true := rfl

private lemma prime_gt32_20 : Nat.Prime 101544280938464301565515308865666728432848249 :=
  prime_of_checkLucasHorner (by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hrest
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_gt32_1
      · exact prime_gt32_2
      · exact prime_gt32_3
      · exact prime_gt32_4
      · exact prime_gt32_5
      · exact prime_gt32_6
      · exact prime_gt32_7
      · exact prime_gt32_8
      · exact prime_gt32_9
      · exact prime_gt32_10
      · exact prime_gt32_11
      · exact prime_gt32_12
      · exact prime_gt32_13
      · exact prime_gt32_14
      · exact prime_gt32_15
      · exact prime_gt32_16
      · exact prime_gt32_17
      · exact prime_gt32_18
      · exact prime_gt32_19
    · exact known32_sound blk hrest) prime_gt32_20_ok

private lemma prime_gt32_21_ok :
    checkLucasHorner ([45537551911, 135062124193, 505019159237, 902016826573, 1800975892129, 2139295486729, 5266385260679, 12629534701079, 16022078442563, 25259069402159, 32417566058323, 93247734088259, 148789288586761, 3534042310202773, 24610209897703303, 580696784543859649, 16860207025497409477, 792070839848372255033, 14213134522220588581591, 101544280938464301565515308865666728432848249] :: known32Blocks) 9114896353463369844862770257372937202979805876955908877 2 [2, 2, 3, 11587, 645571, 101544280938464301565515308865666728432848249]
      [(95, 39614081257132168796771975168), (10745, 5870110276378422733170357772680474306065457460505658834), (10962, 8875632001104487375406907665513784905055565912865394323), (53676, 1195388166987164788089637489146599437164852157117322194), (64303, 8360100878237940595905410833196851344670107298129503395), (52785, 8849199330247249043693294374500879278971544682671885645), (55204, 7560756259246970205096378673829734864205224626437363489), (8607, 6358412497874263050965893449090801311377214709195878845), (22768, 2183537008519307778765285056254593117357451425430138962), (60210, 6436333728970120265604280916268117611148697453672315915), (17748, 2013118079663171782233751332010074987733571755829777485), (2828, 1)]
      [(2, 9114896353463369844862770257372937202979805876955908876, [(47, 140737488355328), (38140, 6053082877871352454614416285243924313898563052620395191), (38249, 1804907143499535749376607231950322644598696767682768819), (26838, 777994345855458575710518117321955633567517023094309260), (32151, 2222295115713876173741286637833823714164321606693411141), (59160, 2218845676423857223584610841458040820285487420524285138), (60370, 5153856213563968564285522498084172958832972126236433387), (4303, 415072761351043220300291899460501294975158193393640744), (44152, 5450637959049045695166577576965196157185070004086440652), (30105, 4804084328814651849729626678273403227780882456500653069), (8874, 67969326967188931590520469882716210155375984467092280), (1414, 9114896353463369844862770257372937202979805876955908876)]), (3, 3434403383345595551181854946275108127694362526908650344, [(31, 2147483648), (47272, 6586746820252341494649969906007356690428577333139224660), (25499, 1253087805918569190832005265247758890210013338412937562), (39737, 3417237308136532019118437178135672132960097438576989836), (43279, 6625281747299035020711803831396751313455181205960799250), (61285, 4955204681329935938925949020157209209442976421589726064), (62092, 5800597783734045275239063572269901884889332148594859368), (2869, 6011189091296151354481693835485687265118330436144362064), (7589, 6763097423197755848249665689095248645895871626785843644), (41915, 543906459346406253158558585864084355485807890229650528), (27761, 6399196494680335541171789628385117525201915770962113104), (22788, 3434403383345595551181854946275108127694362526908650344)]), (11587, 8274958264424022222488420498003951187726147468480926724, [(538, 6464473716636728410308467597446698101515456937459143447), (16171, 1326760001897514539404007921070309502803831298063140940), (28335, 4311051951458868803479487005223837378162753393739928173), (33121, 6657011092314015565289915706898182572253347864973332590), (25773, 2793640262670290944231680577843102141401895515914304317), (17255, 8002498809162299355015409548220330363248767998371613202), (35740, 8722013504913745508374462171761766105434459739032205379), (63411, 9079003636443102869246200725122971865088334592501653609), (20406, 2688660499726005762415435320725306485863423284611646499), (23982, 2297408274362043461623380966776299896391018103469579942), (61956, 8274958264424022222488420498003951187726147468480926724)]), (645571, 6329978544503713069001335830850435257366537389215055556, [(9, 512), (43299, 7870433886723840175264047023945208687346336048361438972), (24381, 3735414942051099048527279183014409153072340271720033367), (10426, 2098523174406077860667668945597544341331724351720022907), (48533, 5988967822098457979582599020793580342385541956980710103), (7294, 2278517894861979180732090887538048217147987566519573179), (55450, 1073370254462958439021624254353741017587172514875053310), (4010, 8107549497841001206480402493302322444613654031175146017), (28702, 7698445487128225620481883721028263490248862312754510805), (40498, 3780918090957098252545266183207801747833745796856510498), (35844, 6329978544503713069001335830850435257366537389215055556)]), (101544280938464301565515308865666728432848249, 7216752570842580696177448057421392320536448580425216067, [(20, 1048576), (58951, 4892218690558642877529849957049351025126740239827118512), (15468, 7216752570842580696177448057421392320536448580425216067)])] = true := rfl

private lemma prime_gt32_21 : Nat.Prime 9114896353463369844862770257372937202979805876955908877 :=
  prime_of_checkLucasHorner (by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hrest
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_gt32_1
      · exact prime_gt32_2
      · exact prime_gt32_3
      · exact prime_gt32_4
      · exact prime_gt32_5
      · exact prime_gt32_6
      · exact prime_gt32_7
      · exact prime_gt32_8
      · exact prime_gt32_9
      · exact prime_gt32_10
      · exact prime_gt32_11
      · exact prime_gt32_12
      · exact prime_gt32_13
      · exact prime_gt32_14
      · exact prime_gt32_15
      · exact prime_gt32_16
      · exact prime_gt32_17
      · exact prime_gt32_18
      · exact prime_gt32_19
      · exact prime_gt32_20
    · exact known32_sound blk hrest) prime_gt32_21_ok

private lemma prime_gt32_22_ok :
    checkLucasHorner ([45537551911, 135062124193, 505019159237, 902016826573, 1800975892129, 2139295486729, 5266385260679, 12629534701079, 16022078442563, 25259069402159, 32417566058323, 93247734088259, 148789288586761, 3534042310202773, 24610209897703303, 580696784543859649, 16860207025497409477, 792070839848372255033, 14213134522220588581591, 101544280938464301565515308865666728432848249, 9114896353463369844862770257372937202979805876955908877] :: known32Blocks) 11258271636748349728588624586913621296990744651149882469258440090016198559206435140192948439 7 [2, 413364191, 16022078442563, 93247734088259, 9114896353463369844862770257372937202979805876955908877]
      [(22637, 7527946059900529042233900381886400922122320675644831059372999756079672414643055534206113789), (48169, 11197953723251134750872868146404451437355664446912337609822944274566379571969528194429124198), (10861, 1881040119392647354261909831038884715579594835950045698729694814034080572572597397168386490), (50044, 363271448247573165095247228509075889260067800125149025593605033256456523203472357264812171), (45399, 2368073981646441094055789076233867183772604685321857843192068855395026613827785830789049239), (64844, 9834130534634237409059000127171686326801536121258498419531369603406230569015740877559588895), (56290, 9398642487179843024781453987487908229970688370486395832392791132624738605954884573753627417), (13383, 8625072535186866984179424473302244127171473337379352498599466176308799175895461620633940226), (18947, 538737959516633516387567909266656541962862938887721776052802264319901236164917793880699155), (3068, 1456540081306105484714057789192821265203336348594380651917625919423364933442928414453043504), (51700, 8537004198199194524906161393933048204302213314255219959574476626603525490317504955851408140), (2189, 6118605568106033813086253693237329542869403746434919857013528924364034467090773024495155515), (52212, 9112598146426326338639517455535448296562311560129571061903594231954725780508718434465391146), (14490, 5217676671313662382217272327124026114994156869231434364438429527740057238861464815248336303), (48035, 539454070511667511433728802521819045594811665577164130586938858618091513767227177415610266), (11838, 2336144470953627717520900429207467494952399848141779660297252805642185372466181774510374076), (20804, 1932749844123327433018600665194510030204609800176074076093856176007209540884504802651478916), (58231, 4358703849067373850414762041230888389551792716808040085140683567863484220295337208819875494), (53462, 1)]
      [(2, 11258271636748349728588624586913621296990744651149882469258440090016198559206435140192948438, [(11318, 3963158509047328332581512451650882628601556880718785771689110691740277463392661636995143205), (56852, 2692582214583801116240849425279630934205953086234706642362258660732873484202156473626865454), (38198, 7127867137879120284005486740585369403684121564990562517592859423580799626228058538953604490), (57790, 9348221239699829051348255375772330482437975184163813621919818875065052482578038027308011098), (22699, 2892083544579454868533500276096231132537921801243216382303879870423971187651816696558484065), (65190, 3924968843723094010481900977977934615540727891382477570673121941343935286723086349870774463), (28145, 8981537689399607446076357280506554379195978594909036383930207049018766883722668379232064960), (6691, 4868149486873253499465774267777061728431807138731232540105327642078862459272969852262642807), (42241, 3760893062200355212578408838295355760231809279067162557564794657016501369892442068444550957), (34302, 8700952382630283560008630087135289608443617244552737172664850506982373265052566656675044967), (25850, 3528240105824338095640057457568058312264320905542666881076984329288167156197367246945759024), (1094, 8547435504812831985669941703087685194192639931763652997023212620113211008079685501554279007), (58874, 8839056720777532512599203378364189790272032201570206847232800375477531973647444970722507815), (7245, 446517521338918214506750629435061775994634176292079464534560688828074362247473271241336175), (24017, 10399155819299378919575634246195429235791477148004175276825852677900562871253116560597756423), (38687, 10644894009658733031121435468472898499588249177682945738286406489173869731649107918386215679), (10402, 141217763634875588668945543466508289239824467429855726771244825593639198980785165019575590), (29115, 4701670011413246626774441791449032350572070292806450282047613225334225319145240854718239710), (59499, 11258271636748349728588624586913621296990744651149882469258440090016198559206435140192948438)]), (413364191, 6049496399914987568098003657286299702045643070268693688059853069809969636078169233118698795, [(3, 343), (38604, 2712345954435899625565767357197001394062018050125173355738346367457138539841347853363456157), (17978, 3692473956747375044296049664461685042435963613251962280269290006005830444792911521067536137), (56143, 3649178244156384475121766140161136155956366219590084781046911653525959195546115831671795134), (15496, 678957810658932268512285011166997977057869580920967399713626421106653246663404711614222520), (3940, 6364810025388679530554344714092096659579163456493625591175756504529040999604962349043815320), (62332, 7810556781687182057599467514212742879824982130032830782878071435997186006643509045945182171), (14414, 6111955316547506011644483801454948903835378767514781845002445048232560541033260633627849646), (55841, 1650925377532726316402094195450671681943589310948999664393158975098112810431367376981357540), (47169, 10440292671048921098834371415900704948727488829065652732782610413454295468189647408679309331), (894, 3860898949567391647988641672508381042912501239236328176655647195566920880574673198350003012), (41440, 5137251881655676347296523295538530664305997320926658755195562679713690702773853965719806845), (9129, 4967792424512560493976091448640662537738312475658799783348569904421674872156280196011651067), (36281, 8591130965405018581703333171036889615183507422753759068840448819714148899151218456800178917), (39005, 45942359311071479592446129566015740281889345934147045160090324093991575153872287569246427), (49708, 10046866032672373090837092779174811010474124677845138516136413941332601511326786678400253747), (30226, 3693043729431291257144683552734695349624639378871343509801509071027875300033768176286001067), (20970, 6049496399914987568098003657286299702045643070268693688059853069809969636078169233118698795)]), (16022078442563, 5298773133591072733519322045344085539773674166059879341049095691844288998809429033310524131, [(6, 117649), (4482, 5029700147893140970194170758330771659226152008682985401928505689336523132318580773586838866), (30188, 9060603072859293585979204849150430341814422763863796076812438404378656926627623883069865380), (14203, 2599080728875651797674724994804681905670942668733908324767595835606628869605009967714388911), (41119, 2212978849859406856707919175261205982618360352658880709215647623189574354759484821614460686), (32085, 10933270551126607319113367769816241977402620123575351343003602008022025038104603370125305035), (59383, 3629864569567058964407045944872707014645619409085897141352770704197873795494636925140300109), (45989, 8422815095606334607283997530722091702610098285243034416304437739119179916625231955063346547), (31789, 8927538841415768080379409751212267150540779317808973032193333205845254524168639400237785538), (28551, 10084947987469182896505759906103833022747793670339622441478469882151303509864697672037518276), (11632, 9338181805920216083564788128094729783448466874732133136915703228082411262016993406307994133), (4273, 1691727240501648332888698542218817286232677208474223285476270923469398451594911439921302593), (57283, 165879131406365065475782994044516806163716812480164648151072539979702604896248005556706784), (41367, 1448544731515849790381314793880195620974943099762500772551736905179751088935283893912639628), (16898, 10526271859228767127634013175636229702748511283584170150972953061264112659865578777367756490), (2912, 3190258820700490963593652483287388937969665673137184722129723658120928641151560575775470842), (35186, 5298773133591072733519322045344085539773674166059879341049095691844288998809429033310524131)]), (93247734088259, 8293698779064929643660210140362549348505182334328752786724785032224753444010616162346865695, [(1, 7), (2797, 3234815572299705037565545444222028630490250732504058453314286508486717707262628677859603885), (41128, 9159568359308290718246135139229352710527086458660997018009788916500808591125380467566197183), (21438, 3399379673958782801883310461463190626510273648372841017105079055680192456434356698159003499), (31001, 2169870116152654625444351336845114550571497664354772989106967696969328451711790421295250557), (7948, 3485586888132092743256158361410693597448344832217242933871347836046863588360546912754552584), (52791, 7167773993697932958722776803225498627209009989369548960755211071930103372683782892249412748), (3278, 2965458611428053787140056209951410349750682265062713534158198562265841225414288951032773359), (40948, 3906013227898571729651961603522800867485114295740359336242408836817815234635072066806062786), (33022, 293922368785257841342694662724787789592308381992878639921133126698462862139834320067862823), (858, 8332639683909996578461020102495708999225879349150333968859061233890057450024261814011612712), (13560, 7771089655928789326229755748730392761739813624717339538916332119713551549276477045028337123), (40376, 9663097692494769734742771522902424010037551544238998953118410494788652145493753697915451692), (53884, 8379889241215396867606796293205897917236715173709973144521091277445227088039244217524854481), (10482, 2799408971917420557353618183710809644799392509590934957121259875609254610295298455010438732), (49128, 3316991655687596747386890494958186133783827309946222624046910746140180174170911633339243725), (34162, 8293698779064929643660210140362549348505182334328752786724785032224753444010616162346865695)]), (9114896353463369844862770257372937202979805876955908877, 5896091026998944470285831816079973797796149237056268726788383532455553240477463504742570109, [(237, 651074292267757664566669976015813507358439767083810153321397490450664762051008026888559195), (57763, 1803154764884613230803548694985027049460656240881948942940715382194827215033970940278002111), (551, 9848177905970054581239100533988313852725812755730534423208058447930364157434214721301244141), (25309, 4618208312593854400873873983308995322568241620665470420337712435144531754445408650935990292), (54969, 4727662975882393354093629608597955530580118710270389821886509092774880537825847710424977572), (12092, 7425792081264860526637647968474916489095493029135092998838696373468516733126581333257095910), (7918, 5518884036728465548740979825476077457121715530780222746628479787204241125333694096487141979), (1710, 5896091026998944470285831816079973797796149237056268726788383532455553240477463504742570109)])] = true := rfl

private lemma prime_gt32_22 : Nat.Prime 11258271636748349728588624586913621296990744651149882469258440090016198559206435140192948439 :=
  prime_of_checkLucasHorner (by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hrest
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_gt32_1
      · exact prime_gt32_2
      · exact prime_gt32_3
      · exact prime_gt32_4
      · exact prime_gt32_5
      · exact prime_gt32_6
      · exact prime_gt32_7
      · exact prime_gt32_8
      · exact prime_gt32_9
      · exact prime_gt32_10
      · exact prime_gt32_11
      · exact prime_gt32_12
      · exact prime_gt32_13
      · exact prime_gt32_14
      · exact prime_gt32_15
      · exact prime_gt32_16
      · exact prime_gt32_17
      · exact prime_gt32_18
      · exact prime_gt32_19
      · exact prime_gt32_20
      · exact prime_gt32_21
    · exact known32_sound blk hrest) prime_gt32_22_ok

private lemma prime_gt32_23_ok :
    checkLucasHorner ([45537551911, 135062124193, 505019159237, 902016826573, 1800975892129, 2139295486729, 5266385260679, 12629534701079, 16022078442563, 25259069402159, 32417566058323, 93247734088259, 148789288586761, 3534042310202773, 24610209897703303, 580696784543859649, 16860207025497409477, 792070839848372255033, 14213134522220588581591, 101544280938464301565515308865666728432848249, 9114896353463369844862770257372937202979805876955908877, 11258271636748349728588624586913621296990744651149882469258440090016198559206435140192948439] :: known32Blocks) 90066173093986797828708996695308970375925957209199059754067520720129588473651481121543587513 3 [2, 2, 2, 11258271636748349728588624586913621296990744651149882469258440090016198559206435140192948439]
      [(2, 9), (50029, 52469366517390515212119791475812561493016442673740622403068820872543134221627284564005203018), (57673, 11384222593625372102410956329012866952786175137877939492786078286862278412434033782067665828), (21358, 57949618513108000369274633015369998511223402304177336031745366007532040876923070446953725157), (7141, 21050207265660903319626884552234665760286683979730706735490821645089618779766397499208432773), (35519, 2447885537241487113024371846546215476547780568732837628074616392349945313954042013980663882), (60006, 65820342087662156632013168890901346437293360164665994392011348175277484662635251072972787122), (57105, 32118890399367788559693240801243530959642750511421878059507287227142912960913580536393125035), (41530, 40095872551045416984226146084425936316225012637794467336468406242443621429700395700951321782), (20504, 30440798348571070068591859610048344002943411261269846366610465419611814868659337014233092580), (24550, 772923465015563814697360729047535455090282947415915177832817331809942072432453782829331733), (20384, 23276864294765047567162513197161011891184960284374242577035196849769075219096865156523621054), (17518, 51846699660513647152959236574392419262042769927942105431243417470786899315163930723541585285), (24481, 14604022529620789654239000864662154451955025016252291422825504665482177280944991009111840774), (50389, 83173377524705722031616382842113328744478941929834106860722317730161400788515967558826075733), (56601, 33588642793816449407309897738461710678319288603130909282870771252618402430734508575821310713), (29170, 42222343738442195544191639721535763138166728715847912151939661792128321027818343553192014968), (35367, 38897621175559160536148609569226696365868024468282943544271960639401371267652340095300417412), (7102, 27141036006579609073485878634432795952300444880686956992989288581948322276459007796188106498), (34488, 1)]
      [(2, 90066173093986797828708996695308970375925957209199059754067520720129588473651481121543587512, [(1, 3), (25014, 58634321428151579666045538953784915853363905435902545390647530013680009657930886144090027679), (61604, 85297672119530947449625251687099990119108637068900460607580364286536927607652083709586940194), (43447, 19078379733260353726205268991632698409106663584430450038394314634334669480246816824572497623), (3570, 71949052487953243856491038455999387480220049130024673718813429813728998672954230659817868330), (50527, 86045335055917089428093633529335333111268949780923549290620341701376623331557251310118818063), (62771, 40749588510712694835270847571477168759981957520368335603130442643747609482488711617825270827), (28552, 75230390587440849783434201183226381069915221451723679980598561630868148410977403625168215817), (53533, 40952548210517385567329225442315735295375689887628001996605000383914710767128820174002888099), (10252, 79388559861748342947625515698975993451777022237025418517744341895900857814619032565388987960), (12275, 60462546011404738293326792712740353705228194262509874529592258196359513770163389236727766869), (10192, 25453838898138725418398559573726470434893351771475251346003101750334469274419224653272733335), (8759, 33335511234153206916107292653946842338402293286513249718123501670484449814850374563391243434), (12240, 9326605738308156317651684390993572068649490947459476571221262312969890886806342780182325466), (57962, 40925116262381220161536958770469550452408620227335702904781403325461384940318878716034689015), (61068, 41916242107849868467089200292312572407638941017112624857381577700738778847041348357800593721), (47353, 77275906329157719269241925735995056083816439429455914270015082496396471677311783445764749447), (17683, 75528287735782623994442463263108491435039132527274169839197247620199376626597289807274430244), (36319, 6753144896956335642366274771919122910084044814557902149425056199121493030893540340915483694), (17244, 90066173093986797828708996695308970375925957209199059754067520720129588473651481121543587512)]), (11258271636748349728588624586913621296990744651149882469258440090016198559206435140192948439, 6561, [(8, 6561)])] = true := rfl

private lemma prime_gt32_23 : Nat.Prime 90066173093986797828708996695308970375925957209199059754067520720129588473651481121543587513 :=
  prime_of_checkLucasHorner (by
    intro blk hblk
    rcases List.mem_cons.mp hblk with rfl | hrest
    · intro q hq
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hq
      rcases hq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact prime_gt32_1
      · exact prime_gt32_2
      · exact prime_gt32_3
      · exact prime_gt32_4
      · exact prime_gt32_5
      · exact prime_gt32_6
      · exact prime_gt32_7
      · exact prime_gt32_8
      · exact prime_gt32_9
      · exact prime_gt32_10
      · exact prime_gt32_11
      · exact prime_gt32_12
      · exact prime_gt32_13
      · exact prime_gt32_14
      · exact prime_gt32_15
      · exact prime_gt32_16
      · exact prime_gt32_17
      · exact prime_gt32_18
      · exact prime_gt32_19
      · exact prime_gt32_20
      · exact prime_gt32_21
      · exact prime_gt32_22
    · exact known32_sound blk hrest) prime_gt32_23_ok

private def primesGt32 : List ℕ := [45537551911, 135062124193, 505019159237, 902016826573, 1800975892129, 2139295486729, 5266385260679, 12629534701079, 16022078442563, 25259069402159, 32417566058323, 93247734088259, 148789288586761, 3534042310202773, 24610209897703303, 580696784543859649, 16860207025497409477, 792070839848372255033, 14213134522220588581591, 101544280938464301565515308865666728432848249, 9114896353463369844862770257372937202979805876955908877, 11258271636748349728588624586913621296990744651149882469258440090016198559206435140192948439, 90066173093986797828708996695308970375925957209199059754067520720129588473651481121543587513]
private lemma primesGt32_sound : ∀ p ∈ primesGt32, p.Prime := by
  intro p hp
  simp only [primesGt32, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact prime_gt32_1
  · exact prime_gt32_2
  · exact prime_gt32_3
  · exact prime_gt32_4
  · exact prime_gt32_5
  · exact prime_gt32_6
  · exact prime_gt32_7
  · exact prime_gt32_8
  · exact prime_gt32_9
  · exact prime_gt32_10
  · exact prime_gt32_11
  · exact prime_gt32_12
  · exact prime_gt32_13
  · exact prime_gt32_14
  · exact prime_gt32_15
  · exact prime_gt32_16
  · exact prime_gt32_17
  · exact prime_gt32_18
  · exact prime_gt32_19
  · exact prime_gt32_20
  · exact prime_gt32_21
  · exact prime_gt32_22
  · exact prime_gt32_23

private def provedLargeBlocks : List (List ℕ) := primesGt32 :: known32Blocks
private lemma provedLarge_sound : ∀ blk ∈ provedLargeBlocks, ∀ p ∈ blk, p.Prime := by
  intro blk hblk
  rcases List.mem_cons.mp hblk with rfl | hrest
  · exact primesGt32_sound
  · exact known32_sound blk hrest

/-! ### Part 4: All 2,999 witnesses (`n = 2..3000`) and final theorem -/

private lemma case_1826 : 0 < a 1826 := by
  refine pos_a_of_witness (n := 1826) (k := 440) (by omega) (by omega) ?_
  rw [L_440_eq]
  exact prime_gt32_23

private def checkWitSlice (base : ℕ) (ks : List ℕ) : Bool :=
  allRangeFuel 7 0 ks.length (fun i =>
    let n := Nat.add base i
    if Nat.beq n 1826 then true
    else
      let k := ks.getD i 0
      let p := Nat.add (lucasTable.getD k 0) (Nat.sub n k)
      Nat.ble 1 k && Nat.ble k 106 && Nat.ble (Nat.add k 1) n &&
      (isPrimeSmall p || provedLargeBlocks.any (fun blk => blk.elem p)))

private lemma checkWitSlice_sound {base : ℕ} {ks : List ℕ} (hlen : ks.length ≤ 128)
    (h : checkWitSlice base ks = true) :
    ∀ n, base ≤ n → n < base + ks.length → n ≠ 1826 → 0 < a n := by
  intro n hlo hhi hne1826
  have hi := allRangeFuel_spec 7 0 ks.length _ (by norm_num; omega) h (n - base) (Nat.zero_le _) (by omega)
  have hn_eq : base + (n - base) = n := by omega
  simp only [nat_add_eq, hn_eq, nat_beq_true, hne1826, ↓reduceIte, Bool.and_eq_true,
    Nat.ble_eq, nat_sub_eq, Bool.or_eq_true, List.any_eq_true, List.elem_eq_mem,
    decide_eq_true_eq] at hi
  rcases hi with ⟨⟨⟨hk1, hk106⟩, hkn⟩, hpr⟩
  set k := ks.getD (n - base) 0
  refine pos_a_of_witness (n := n) (k := k) (by omega) (by omega) ?_
  rw [L_eq_lucasTable k hk106]
  rcases hpr with hs | ⟨blk, hblk, hpb⟩
  · exact prime_of_isPrimeSmall hs
  · exact provedLarge_sound blk hblk _ hpb

private def witSlice_1 : List ℕ := [1, 1, 2, 1, 2, 1, 4, 7, 2, 1, 2, 1, 4, 7, 2, 1, 2, 1, 4, 7, 2, 1, 10, 5, 4, 12, 2, 1, 2, 1, 8, 13, 4, 5, 2, 1, 4, 7, 2, 1, 2, 1, 4, 7, 2, 1, 14, 6, 4, 7, 2, 1, 10, 5, 4, 7, 2, 1, 2, 1, 8, 11, 4, 5, 2, 1, 4, 11, 2, 1, 2, 1, 8, 7, 4, 5, 2, 1, 4, 7, 2, 1, 9, 6, 4, 7, 2, 1, 9, 5, 8, 11, 4, 5, 2, 1, 4, 12, 2, 1]
private lemma witSlice_ok_1 : checkWitSlice 2 witSlice_1 = true := rfl
private lemma slice_case_1 (n : ℕ) (hlo : 2 ≤ n) (hhi : n < 102) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_1 n hlo (by change n < 2 + 100; omega) hne
private def witSlice_2 : List ℕ := [2, 1, 4, 7, 2, 1, 2, 1, 4, 12, 2, 1, 9, 6, 10, 7, 8, 6, 10, 5, 15, 11, 4, 5, 2, 1, 4, 7, 2, 1, 9, 5, 4, 7, 2, 1, 2, 1, 8, 7, 8, 5, 9, 5, 4, 12, 2, 1, 2, 1, 8, 12, 4, 6, 2, 1, 8, 7, 4, 5, 2, 1, 4, 11, 2, 1, 10, 6, 4, 7, 2, 1, 9, 5, 4, 7, 2, 1, 2, 1, 15, 13, 8, 5, 16, 5, 4, 7, 2, 1, 2, 1, 4, 11, 2, 1, 2, 1, 8, 7]
private lemma witSlice_ok_2 : checkWitSlice 102 witSlice_2 = true := rfl
private lemma slice_case_2 (n : ℕ) (hlo : 102 ≤ n) (hhi : n < 202) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_2 n hlo (by change n < 102 + 100; omega) hne
private def witSlice_3 : List ℕ := [8, 19, 9, 5, 20, 7, 4, 11, 2, 1, 8, 11, 9, 6, 9, 5, 8, 7, 4, 5, 2, 1, 4, 13, 2, 1, 2, 1, 4, 11, 2, 1, 10, 5, 4, 12, 2, 1, 2, 1, 8, 11, 8, 5, 9, 7, 4, 7, 2, 1, 15, 12, 4, 7, 2, 1, 14, 6, 4, 7, 2, 1, 9, 5, 4, 12, 2, 1, 2, 1, 8, 11, 4, 5, 2, 1, 4, 11, 2, 1, 2, 1, 10, 7, 9, 5, 10, 7, 4, 7, 2, 1, 14, 6, 10, 12, 8, 6, 9, 5]
private lemma witSlice_ok_3 : checkWitSlice 202 witSlice_3 = true := rfl
private lemma slice_case_3 (n : ℕ) (hlo : 202 ≤ n) (hhi : n < 302) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_3 n hlo (by change n < 202 + 100; omega) hne
private def witSlice_4 : List ℕ := [22, 11, 4, 5, 2, 1, 4, 7, 2, 1, 2, 1, 4, 7, 2, 1, 10, 6, 8, 11, 9, 17, 14, 5, 10, 7, 4, 18, 2, 1, 20, 11, 4, 6, 2, 1, 21, 24, 8, 5, 9, 5, 4, 7, 2, 1, 2, 1, 4, 7, 2, 1, 9, 6, 4, 7, 2, 1, 15, 5, 8, 12, 4, 17, 2, 1, 28, 11, 4, 6, 2, 1, 10, 7, 4, 5, 2, 1, 4, 11, 2, 1, 14, 6, 4, 7, 2, 1, 9, 5, 8, 17, 4, 5, 2, 1, 4, 7, 2, 1]
private lemma witSlice_ok_4 : checkWitSlice 302 witSlice_4 = true := rfl
private lemma slice_case_4 (n : ℕ) (hlo : 302 ≤ n) (hhi : n < 402) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_4 n hlo (by change n < 302 + 100; omega) hne
private def witSlice_5 : List ℕ := [14, 5, 8, 11, 4, 6, 2, 1, 8, 7, 9, 5, 34, 5, 4, 7, 2, 1, 2, 1, 8, 12, 8, 5, 16, 5, 4, 11, 2, 1, 2, 1, 10, 7, 4, 5, 2, 1, 4, 7, 2, 1, 10, 6, 4, 12, 2, 1, 10, 5, 8, 11, 4, 5, 2, 1, 4, 11, 2, 1, 2, 1, 4, 7, 2, 1, 14, 7, 8, 11, 14, 5, 9, 6, 4, 7, 2, 1, 9, 5, 8, 13, 4, 5, 2, 1, 4, 11, 2, 1, 14, 5, 10, 11, 4, 5, 2, 1, 4, 7]
private lemma witSlice_ok_5 : checkWitSlice 402 witSlice_5 = true := rfl
private lemma slice_case_5 (n : ℕ) (hlo : 402 ≤ n) (hhi : n < 502) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_5 n hlo (by change n < 402 + 100; omega) hne
private def witSlice_6 : List ℕ := [2, 1, 9, 13, 4, 36, 2, 1, 9, 6, 15, 11, 28, 5, 16, 5, 4, 7, 2, 1, 2, 1, 8, 7, 9, 18, 10, 6, 8, 11, 8, 25, 9, 5, 20, 17, 4, 11, 2, 1, 20, 12, 4, 6, 2, 1, 8, 7, 9, 5, 9, 12, 4, 7, 2, 1, 15, 6, 4, 13, 2, 1, 9, 5, 4, 12, 2, 1, 2, 1, 20, 11, 4, 6, 2, 1, 8, 7, 8, 5, 15, 13, 4, 7, 2, 1, 10, 6, 4, 7, 2, 1, 9, 5, 4, 7, 2, 1, 2, 1]
private lemma witSlice_ok_6 : checkWitSlice 502 witSlice_6 = true := rfl
private lemma slice_case_6 (n : ℕ) (hlo : 502 ≤ n) (hhi : n < 602) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_6 n hlo (by change n < 502 + 100; omega) hne
private def witSlice_7 : List ℕ := [8, 17, 4, 6, 2, 1, 8, 7, 4, 5, 2, 1, 4, 13, 2, 1, 2, 1, 8, 7, 8, 11, 9, 5, 10, 12, 4, 6, 2, 1, 20, 11, 8, 5, 26, 5, 4, 7, 2, 1, 2, 1, 4, 13, 2, 1, 10, 6, 4, 7, 2, 1, 14, 5, 4, 12, 2, 1, 2, 1, 8, 13, 14, 6, 9, 5, 15, 7, 4, 5, 2, 1, 4, 11, 2, 1, 15, 6, 4, 12, 2, 1, 9, 5, 56, 7, 4, 6, 2, 1, 21, 11, 8, 5, 10, 6, 4, 11, 2, 1]
private lemma witSlice_ok_7 : checkWitSlice 602 witSlice_7 = true := rfl
private lemma slice_case_7 (n : ℕ) (hlo : 602 ≤ n) (hhi : n < 702) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_7 n hlo (by change n < 602 + 100; omega) hne
private def witSlice_8 : List ℕ := [9, 5, 8, 7, 4, 6, 2, 1, 10, 7, 8, 5, 10, 6, 4, 7, 2, 1, 9, 5, 8, 11, 4, 23, 2, 1, 21, 7, 4, 6, 2, 1, 8, 7, 4, 5, 2, 1, 4, 11, 2, 1, 9, 5, 10, 7, 4, 6, 2, 1, 20, 11, 4, 5, 2, 1, 4, 11, 2, 1, 9, 5, 10, 7, 4, 5, 2, 1, 4, 13, 2, 1, 10, 6, 22, 12, 14, 11, 14, 5, 8, 11, 4, 6, 2, 1, 8, 7, 8, 5, 9, 12, 4, 11, 2, 1, 10, 6, 8, 7]
private lemma witSlice_ok_8 : checkWitSlice 702 witSlice_8 = true := rfl
private lemma slice_case_8 (n : ℕ) (hlo : 702 ≤ n) (hhi : n < 802) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_8 n hlo (by change n < 702 + 100; omega) hne
private def witSlice_9 : List ℕ := [32, 5, 15, 5, 4, 7, 2, 1, 2, 1, 15, 12, 8, 5, 9, 5, 4, 12, 2, 1, 2, 1, 4, 11, 2, 1, 2, 1, 15, 7, 16, 5, 10, 7, 4, 7, 2, 1, 9, 6, 8, 11, 8, 6, 16, 5, 8, 31, 4, 5, 2, 1, 4, 7, 2, 1, 2, 1, 4, 7, 2, 1, 10, 6, 20, 17, 8, 6, 9, 5, 8, 11, 4, 5, 2, 1, 4, 24, 2, 1, 2, 1, 4, 7, 2, 1, 15, 7, 8, 12, 14, 17, 14, 6, 10, 7, 8, 6, 9, 5]
private lemma witSlice_ok_9 : checkWitSlice 802 witSlice_9 = true := rfl
private lemma slice_case_9 (n : ℕ) (hlo : 802 ≤ n) (hhi : n < 902) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_9 n hlo (by change n < 802 + 100; omega) hne
private def witSlice_10 : List ℕ := [8, 11, 4, 5, 2, 1, 4, 11, 2, 1, 14, 5, 8, 7, 4, 6, 2, 1, 10, 11, 38, 5, 9, 6, 4, 12, 2, 1, 9, 5, 8, 31, 4, 5, 2, 1, 4, 12, 2, 1, 9, 13, 4, 7, 2, 1, 10, 7, 4, 13, 2, 1, 9, 6, 10, 35, 8, 6, 14, 5, 15, 11, 4, 5, 2, 1, 4, 7, 2, 1, 9, 12, 4, 7, 2, 1, 10, 6, 4, 12, 2, 1, 9, 5, 44, 7, 4, 59, 2, 1, 8, 11, 4, 17, 2, 1, 15, 7, 8, 6]
private lemma witSlice_ok_10 : checkWitSlice 902 witSlice_10 = true := rfl
private lemma slice_case_10 (n : ℕ) (hlo : 902 ≤ n) (hhi : n < 1002) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_10 n hlo (by change n < 902 + 100; omega) hne
private def witSlice_11 : List ℕ := [9, 5, 10, 11, 4, 5, 2, 1, 4, 7, 2, 1, 21, 5, 4, 7, 2, 1, 2, 1, 8, 13, 8, 5, 9, 5, 4, 7, 2, 1, 2, 1, 15, 11, 4, 6, 2, 1, 10, 7, 9, 5, 14, 5, 4, 7, 2, 1, 2, 1, 8, 24, 8, 5, 9, 5, 4, 13, 2, 1, 2, 1, 8, 7, 4, 17, 2, 1, 8, 7, 14, 18, 10, 6, 20, 36, 8, 6, 10, 5, 20, 17, 4, 5, 2, 1, 4, 11, 2, 1, 2, 1, 4, 7, 2, 1, 15, 12, 4, 7]
private lemma witSlice_ok_11 : checkWitSlice 1002 witSlice_11 = true := rfl
private lemma slice_case_11 (n : ℕ) (hlo : 1002 ≤ n) (hhi : n < 1102) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_11 n hlo (by change n < 1002 + 100; omega) hne
private def witSlice_12 : List ℕ := [2, 1, 9, 6, 4, 7, 2, 1, 10, 5, 8, 11, 4, 11, 2, 1, 10, 11, 4, 24, 2, 1, 8, 17, 4, 19, 2, 1, 28, 7, 8, 11, 9, 29, 10, 12, 16, 6, 16, 6, 8, 12, 14, 5, 9, 5, 4, 7, 2, 1, 2, 1, 8, 13, 9, 5, 14, 6, 4, 12, 2, 1, 9, 5, 10, 17, 4, 6, 2, 1, 15, 11, 8, 5, 10, 12, 4, 7, 2, 1, 9, 12, 4, 11, 2, 1, 10, 6, 4, 7, 2, 1, 10, 5, 45, 17, 4, 18, 2, 1]
private lemma witSlice_ok_12 : checkWitSlice 1102 witSlice_12 = true := rfl
private lemma slice_case_12 (n : ℕ) (hlo : 1102 ≤ n) (hhi : n < 1202) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_12 n hlo (by change n < 1102 + 100; omega) hne
private def witSlice_13 : List ℕ := [15, 35, 26, 6, 10, 5, 10, 7, 4, 5, 2, 1, 4, 7, 2, 1, 21, 6, 4, 11, 2, 1, 9, 5, 4, 7, 2, 1, 2, 1, 20, 12, 4, 11, 2, 1, 8, 11, 8, 11, 15, 5, 8, 11, 4, 6, 2, 1, 8, 11, 8, 5, 9, 7, 4, 7, 2, 1, 9, 7, 8, 11, 8, 6, 16, 6, 8, 7, 14, 5, 15, 5, 4, 7, 2, 1, 2, 1, 4, 7, 2, 1, 14, 5, 4, 12, 2, 1, 2, 1, 21, 11, 4, 5, 2, 1, 4, 7, 2, 1]
private lemma witSlice_ok_13 : checkWitSlice 1202 witSlice_13 = true := rfl
private lemma slice_case_13 (n : ℕ) (hlo : 1202 ≤ n) (hhi : n < 1302) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_13 n hlo (by change n < 1202 + 100; omega) hne
private def witSlice_14 : List ℕ := [2, 1, 4, 7, 2, 1, 14, 6, 10, 11, 14, 5, 9, 5, 4, 12, 2, 1, 2, 1, 8, 11, 4, 23, 2, 1, 8, 24, 27, 25, 9, 19, 8, 11, 16, 19, 10, 7, 10, 24, 8, 11, 15, 7, 10, 12, 16, 6, 14, 7, 22, 12, 26, 5, 9, 12, 4, 7, 2, 1, 9, 13, 4, 11, 2, 1, 10, 6, 4, 11, 2, 1, 10, 5, 10, 7, 4, 11, 2, 1, 15, 11, 8, 42, 9, 6, 8, 12, 8, 11, 9, 5, 8, 11, 4, 6, 2, 1, 8, 7]
private lemma witSlice_ok_14 : checkWitSlice 1302 witSlice_14 = true := rfl
private lemma slice_case_14 (n : ℕ) (hlo : 1302 ≤ n) (hhi : n < 1402) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_14 n hlo (by change n < 1302 + 100; omega) hne
private def witSlice_15 : List ℕ := [16, 5, 9, 7, 4, 7, 2, 1, 10, 6, 8, 11, 8, 6, 9, 5, 10, 11, 4, 5, 2, 1, 4, 7, 2, 1, 2, 1, 4, 7, 2, 1, 21, 6, 4, 7, 2, 1, 10, 5, 8, 12, 4, 5, 2, 1, 4, 7, 2, 1, 2, 1, 8, 17, 4, 17, 2, 1, 8, 7, 26, 23, 9, 5, 10, 7, 4, 6, 2, 1, 8, 12, 27, 5, 9, 5, 4, 11, 2, 1, 2, 1, 4, 13, 2, 1, 2, 1, 4, 12, 2, 1, 10, 13, 4, 17, 2, 1, 9, 7]
private lemma witSlice_ok_15 : checkWitSlice 1402 witSlice_15 = true := rfl
private lemma slice_case_15 (n : ℕ) (hlo : 1402 ≤ n) (hhi : n < 1502) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_15 n hlo (by change n < 1402 + 100; omega) hne
private def witSlice_16 : List ℕ := [15, 13, 8, 5, 10, 19, 4, 7, 2, 1, 9, 12, 8, 24, 9, 5, 14, 6, 4, 7, 2, 1, 10, 5, 20, 7, 4, 19, 2, 1, 8, 11, 9, 11, 16, 5, 15, 31, 4, 6, 2, 1, 8, 7, 4, 5, 2, 1, 4, 12, 2, 1, 9, 6, 4, 7, 2, 1, 9, 5, 8, 12, 4, 5, 2, 1, 4, 12, 2, 1, 26, 5, 8, 7, 4, 5, 2, 1, 4, 13, 2, 1, 10, 6, 10, 7, 8, 6, 9, 5, 20, 17, 4, 5, 2, 1, 4, 7, 2, 1]
private lemma witSlice_ok_16 : checkWitSlice 1502 witSlice_16 = true := rfl
private lemma slice_case_16 (n : ℕ) (hlo : 1502 ≤ n) (hhi : n < 1602) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_16 n hlo (by change n < 1502 + 100; omega) hne
private def witSlice_17 : List ℕ := [9, 5, 4, 7, 2, 1, 2, 1, 4, 24, 2, 1, 15, 5, 4, 17, 2, 1, 2, 1, 15, 11, 4, 6, 2, 1, 8, 13, 8, 5, 9, 13, 4, 7, 2, 1, 14, 12, 10, 7, 9, 11, 14, 6, 10, 7, 14, 19, 15, 5, 15, 13, 4, 6, 2, 1, 8, 11, 4, 5, 2, 1, 4, 24, 2, 1, 2, 1, 8, 7, 16, 11, 9, 7, 10, 7, 33, 11, 9, 6, 8, 11, 8, 6, 9, 5, 10, 11, 4, 5, 2, 1, 4, 13, 2, 1, 2, 1, 15, 7]
private lemma witSlice_ok_17 : checkWitSlice 1602 witSlice_17 = true := rfl
private lemma slice_case_17 (n : ℕ) (hlo : 1602 ≤ n) (hhi : n < 1702) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_17 n hlo (by change n < 1602 + 100; omega) hne
private def witSlice_18 : List ℕ := [8, 5, 20, 13, 4, 12, 2, 1, 9, 6, 15, 11, 8, 5, 9, 5, 4, 7, 2, 1, 2, 1, 20, 7, 16, 5, 14, 6, 4, 7, 2, 1, 9, 5, 20, 7, 4, 18, 2, 1, 34, 11, 4, 11, 2, 1, 8, 17, 4, 30, 2, 1, 10, 7, 4, 18, 2, 1, 10, 7, 8, 11, 9, 6, 10, 7, 32, 17, 15, 5, 8, 12, 4, 6, 2, 1, 44, 7, 4, 5, 2, 1, 4, 11, 2, 1, 2, 1, 28, 11, 8, 17, 9, 5, 20, 17, 4, 6, 2, 1]
private lemma witSlice_ok_18 : checkWitSlice 1702 witSlice_18 = true := rfl
private lemma slice_case_18 (n : ℕ) (hlo : 1702 ≤ n) (hhi : n < 1802) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_18 n hlo (by change n < 1702 + 100; omega) hne
private def witSlice_19 : List ℕ := [32, 12, 9, 5, 9, 29, 4, 7, 2, 1, 9, 18, 15, 11, 16, 5, 10, 6, 4, 12, 2, 1, 20, 5, 0, 12, 4, 11, 2, 1, 8, 12, 8, 6, 10, 29, 8, 7, 8, 5, 14, 12, 4, 7, 2, 1, 14, 6, 8, 7, 26, 17, 14, 5, 20, 7, 4, 6, 2, 1, 8, 13, 4, 5, 2, 1, 4, 12, 2, 1, 2, 1, 4, 11, 2, 1, 2, 1, 10, 11, 9, 5, 9, 7, 4, 17, 2, 1, 10, 7, 8, 11, 8, 5, 26, 12, 4, 11, 2, 1]
private lemma witSlice_ok_19 : checkWitSlice 1802 witSlice_19 = true := rfl
private lemma slice_case_19 (n : ℕ) (hlo : 1802 ≤ n) (hhi : n < 1902) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_19 n hlo (by change n < 1802 + 100; omega) hne
private def witSlice_20 : List ℕ := [14, 12, 4, 24, 2, 1, 15, 7, 4, 7, 2, 1, 10, 13, 10, 17, 32, 6, 9, 6, 15, 11, 14, 5, 9, 5, 4, 7, 2, 1, 2, 1, 8, 36, 9, 6, 14, 6, 8, 11, 16, 5, 9, 5, 4, 17, 2, 1, 2, 1, 15, 11, 8, 11, 10, 7, 8, 12, 8, 6, 9, 12, 8, 7, 16, 5, 10, 13, 4, 7, 2, 1, 10, 6, 4, 7, 2, 1, 15, 5, 15, 12, 4, 6, 2, 1, 8, 7, 4, 5, 2, 1, 4, 7, 2, 1, 2, 1, 4, 12]
private lemma witSlice_ok_20 : checkWitSlice 1902 witSlice_20 = true := rfl
private lemma slice_case_20 (n : ℕ) (hlo : 1902 ≤ n) (hhi : n < 2002) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_20 n hlo (by change n < 1902 + 100; omega) hne
private def witSlice_21 : List ℕ := [2, 1, 14, 5, 100, 7, 4, 17, 2, 1, 15, 13, 4, 6, 2, 1, 10, 11, 9, 5, 9, 5, 4, 11, 2, 1, 2, 1, 8, 7, 9, 5, 21, 13, 4, 12, 2, 1, 10, 6, 8, 13, 8, 43, 9, 5, 8, 11, 4, 6, 2, 1, 106, 11, 26, 5, 14, 7, 4, 7, 2, 1, 9, 7, 4, 7, 2, 1, 9, 6, 8, 12, 8, 5, 9, 5, 4, 11, 2, 1, 2, 1, 4, 11, 2, 1, 2, 1, 8, 7, 8, 5, 9, 25, 4, 17, 2, 1, 10, 6]
private lemma witSlice_ok_21 : checkWitSlice 2002 witSlice_21 = true := rfl
private lemma slice_case_21 (n : ℕ) (hlo : 2002 ≤ n) (hhi : n < 2102) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_21 n hlo (by change n < 2002 + 100; omega) hne
private def witSlice_22 : List ℕ := [8, 17, 8, 5, 16, 5, 4, 7, 2, 1, 2, 1, 8, 7, 38, 6, 15, 6, 15, 7, 8, 5, 10, 5, 4, 12, 2, 1, 2, 1, 20, 36, 4, 5, 2, 1, 4, 7, 2, 1, 2, 1, 34, 11, 9, 5, 16, 6, 4, 11, 2, 1, 9, 5, 10, 7, 4, 11, 2, 1, 15, 11, 8, 23, 16, 6, 8, 11, 9, 24, 9, 5, 8, 13, 4, 18, 2, 1, 10, 7, 8, 11, 9, 7, 20, 17, 28, 11, 14, 6, 15, 11, 14, 6, 10, 5, 8, 7, 4, 5]
private lemma witSlice_ok_22 : checkWitSlice 2102 witSlice_22 = true := rfl
private lemma slice_case_22 (n : ℕ) (hlo : 2102 ≤ n) (hhi : n < 2202) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_22 n hlo (by change n < 2102 + 100; omega) hne
private def witSlice_23 : List ℕ := [2, 1, 4, 11, 2, 1, 14, 6, 4, 11, 2, 1, 9, 5, 32, 7, 4, 19, 2, 1, 15, 11, 26, 6, 9, 6, 8, 7, 8, 5, 14, 5, 4, 11, 2, 1, 2, 1, 4, 12, 2, 1, 9, 5, 21, 7, 4, 11, 2, 1, 20, 11, 8, 6, 16, 6, 8, 7, 14, 5, 21, 5, 4, 7, 2, 1, 2, 1, 4, 7, 2, 1, 9, 5, 10, 37, 4, 11, 2, 1, 15, 12, 4, 6, 2, 1, 15, 7, 4, 5, 2, 1, 4, 13, 2, 1, 10, 6, 8, 31]
private lemma witSlice_ok_23 : checkWitSlice 2202 witSlice_23 = true := rfl
private lemma slice_case_23 (n : ℕ) (hlo : 2202 ≤ n) (hhi : n < 2302) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_23 n hlo (by change n < 2202 + 100; omega) hne
private def witSlice_24 : List ℕ := [8, 5, 9, 5, 4, 12, 2, 1, 2, 1, 8, 17, 9, 11, 9, 7, 8, 7, 28, 6, 9, 12, 10, 7, 9, 5, 10, 6, 4, 31, 2, 1, 10, 5, 4, 12, 2, 1, 2, 1, 8, 11, 4, 5, 2, 1, 4, 7, 2, 1, 14, 12, 4, 7, 2, 1, 14, 6, 8, 7, 14, 11, 10, 5, 21, 7, 4, 6, 2, 1, 8, 12, 4, 5, 2, 1, 4, 12, 2, 1, 2, 1, 8, 17, 4, 5, 2, 1, 4, 11, 2, 1, 21, 7, 4, 12, 2, 1, 9, 7]
private lemma witSlice_ok_24 : checkWitSlice 2302 witSlice_24 = true := rfl
private lemma slice_case_24 (n : ℕ) (hlo : 2302 ≤ n) (hhi : n < 2402) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_24 n hlo (by change n < 2302 + 100; omega) hne
private def witSlice_25 : List ℕ := [8, 11, 26, 5, 9, 18, 4, 12, 2, 1, 15, 19, 4, 7, 2, 1, 10, 7, 4, 11, 2, 1, 14, 6, 10, 17, 8, 6, 10, 5, 20, 11, 4, 5, 2, 1, 4, 12, 2, 1, 14, 12, 4, 7, 2, 1, 15, 13, 34, 7, 16, 5, 9, 6, 4, 12, 2, 1, 16, 5, 20, 13, 4, 6, 2, 1, 32, 11, 4, 5, 2, 1, 4, 11, 2, 1, 10, 12, 10, 7, 8, 11, 9, 23, 45, 12, 16, 11, 9, 6, 8, 12, 14, 11, 10, 5, 15, 7, 4, 11]
private lemma witSlice_ok_25 : checkWitSlice 2402 witSlice_25 = true := rfl
private lemma slice_case_25 (n : ℕ) (hlo : 2402 ≤ n) (hhi : n < 2502) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_25 n hlo (by change n < 2402 + 100; omega) hne
private def witSlice_26 : List ℕ := [2, 1, 8, 11, 32, 25, 10, 6, 8, 11, 8, 17, 14, 5, 20, 7, 4, 6, 2, 1, 92, 11, 9, 5, 9, 6, 4, 7, 2, 1, 14, 5, 10, 7, 4, 5, 2, 1, 4, 11, 2, 1, 10, 5, 4, 12, 2, 1, 2, 1, 8, 11, 4, 24, 2, 1, 10, 13, 14, 11, 14, 25, 10, 11, 9, 6, 15, 7, 8, 7, 28, 5, 10, 13, 4, 12, 2, 1, 9, 6, 8, 31, 14, 5, 10, 5, 4, 11, 2, 1, 2, 1, 8, 7, 9, 6, 10, 7, 10, 11]
private lemma witSlice_ok_26 : checkWitSlice 2502 witSlice_26 = true := rfl
private lemma slice_case_26 (n : ℕ) (hlo : 2502 ≤ n) (hhi : n < 2602) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_26 n hlo (by change n < 2502 + 100; omega) hne
private def witSlice_27 : List ℕ := [16, 5, 9, 6, 4, 12, 2, 1, 9, 5, 21, 11, 4, 5, 2, 1, 4, 17, 2, 1, 9, 19, 8, 7, 9, 5, 10, 12, 4, 11, 2, 1, 14, 6, 10, 7, 8, 19, 9, 5, 20, 12, 4, 6, 2, 1, 8, 7, 8, 5, 9, 5, 4, 7, 2, 1, 2, 1, 4, 7, 2, 1, 9, 5, 39, 7, 4, 11, 2, 1, 8, 11, 4, 6, 2, 1, 10, 13, 4, 5, 2, 1, 4, 7, 2, 1, 2, 1, 4, 7, 2, 1, 40, 6, 4, 7, 2, 1, 9, 5]
private lemma witSlice_ok_27 : checkWitSlice 2602 witSlice_27 = true := rfl
private lemma slice_case_27 (n : ℕ) (hlo : 2602 ≤ n) (hhi : n < 2702) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_27 n hlo (by change n < 2602 + 100; omega) hne
private def witSlice_28 : List ℕ := [8, 17, 4, 5, 2, 1, 4, 7, 2, 1, 2, 1, 8, 11, 4, 6, 2, 1, 10, 11, 9, 5, 9, 5, 4, 7, 2, 1, 2, 1, 20, 17, 9, 5, 9, 6, 4, 11, 2, 1, 14, 5, 10, 7, 4, 5, 2, 1, 4, 11, 2, 1, 14, 6, 20, 12, 8, 24, 16, 5, 8, 13, 4, 6, 2, 1, 22, 7, 9, 5, 46, 12, 4, 7, 2, 1, 14, 6, 8, 7, 16, 5, 9, 5, 4, 37, 2, 1, 2, 1, 22, 13, 4, 5, 2, 1, 4, 12, 2, 1]
private lemma witSlice_ok_28 : checkWitSlice 2702 witSlice_28 = true := rfl
private lemma slice_case_28 (n : ℕ) (hlo : 2702 ≤ n) (hhi : n < 2802) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_28 n hlo (by change n < 2702 + 100; omega) hne
private def witSlice_29 : List ℕ := [2, 1, 8, 13, 26, 6, 14, 12, 15, 7, 8, 5, 10, 7, 4, 41, 2, 1, 9, 6, 8, 11, 32, 6, 10, 5, 15, 7, 4, 5, 2, 1, 4, 7, 2, 1, 51, 6, 4, 31, 2, 1, 10, 5, 45, 36, 4, 6, 2, 1, 15, 11, 4, 5, 2, 1, 4, 12, 2, 1, 14, 13, 8, 7, 26, 6, 14, 18, 8, 12, 9, 5, 20, 6, 4, 12, 2, 1, 14, 5, 15, 13, 4, 6, 2, 1, 8, 35, 9, 5, 15, 12, 4, 7, 2, 1, 10, 12, 4, 11]
private lemma witSlice_ok_29 : checkWitSlice 2802 witSlice_29 = true := rfl
private lemma slice_case_29 (n : ℕ) (hlo : 2802 ≤ n) (hhi : n < 2902) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_29 n hlo (by change n < 2802 + 100; omega) hne
private def witSlice_30 : List ℕ := [2, 1, 9, 6, 4, 12, 2, 1, 10, 5, 15, 37, 4, 6, 2, 1, 8, 12, 27, 5, 15, 19, 4, 13, 2, 1, 10, 18, 8, 7, 8, 5, 9, 7, 4, 17, 2, 1, 14, 6, 20, 12, 9, 6, 40, 5, 10, 7, 4, 5, 2, 1, 4, 13, 2, 1, 39, 6, 4, 12, 2, 1, 14, 5, 4, 17, 2, 1, 2, 1, 8, 85, 9, 11, 10, 7, 15, 7, 8, 11, 9, 13, 8, 36, 26, 6, 15, 6, 15, 12, 14, 5, 9, 5, 4, 7, 2, 1, 2]
private lemma witSlice_ok_30 : checkWitSlice 2902 witSlice_30 = true := rfl
private lemma slice_case_30 (n : ℕ) (hlo : 2902 ≤ n) (hhi : n < 3001) (hne : n ≠ 1826) : 0 < a n :=
  checkWitSlice_sound (by decide) witSlice_ok_30 n hlo (by change n < 2902 + 99; omega) hne

theorem h1_solution : ∀ n : ℕ, 1 < n → n ≤ 3000 → 0 < a n := by
  intro n hn1 hn3000
  by_cases h1826 : n = 1826
  · subst h1826; exact case_1826
  have hdiv : (n - 2) / 100 < 30 := by omega
  match hq : (n - 2) / 100 with
  | 0 => exact slice_case_1 n (by omega) (by omega) h1826
  | 1 => exact slice_case_2 n (by omega) (by omega) h1826
  | 2 => exact slice_case_3 n (by omega) (by omega) h1826
  | 3 => exact slice_case_4 n (by omega) (by omega) h1826
  | 4 => exact slice_case_5 n (by omega) (by omega) h1826
  | 5 => exact slice_case_6 n (by omega) (by omega) h1826
  | 6 => exact slice_case_7 n (by omega) (by omega) h1826
  | 7 => exact slice_case_8 n (by omega) (by omega) h1826
  | 8 => exact slice_case_9 n (by omega) (by omega) h1826
  | 9 => exact slice_case_10 n (by omega) (by omega) h1826
  | 10 => exact slice_case_11 n (by omega) (by omega) h1826
  | 11 => exact slice_case_12 n (by omega) (by omega) h1826
  | 12 => exact slice_case_13 n (by omega) (by omega) h1826
  | 13 => exact slice_case_14 n (by omega) (by omega) h1826
  | 14 => exact slice_case_15 n (by omega) (by omega) h1826
  | 15 => exact slice_case_16 n (by omega) (by omega) h1826
  | 16 => exact slice_case_17 n (by omega) (by omega) h1826
  | 17 => exact slice_case_18 n (by omega) (by omega) h1826
  | 18 => exact slice_case_19 n (by omega) (by omega) h1826
  | 19 => exact slice_case_20 n (by omega) (by omega) h1826
  | 20 => exact slice_case_21 n (by omega) (by omega) h1826
  | 21 => exact slice_case_22 n (by omega) (by omega) h1826
  | 22 => exact slice_case_23 n (by omega) (by omega) h1826
  | 23 => exact slice_case_24 n (by omega) (by omega) h1826
  | 24 => exact slice_case_25 n (by omega) (by omega) h1826
  | 25 => exact slice_case_26 n (by omega) (by omega) h1826
  | 26 => exact slice_case_27 n (by omega) (by omega) h1826
  | 27 => exact slice_case_28 n (by omega) (by omega) h1826
  | 28 => exact slice_case_29 n (by omega) (by omega) h1826
  | 29 => exact slice_case_30 n (by omega) (by omega) h1826
  | _ + 30 => omega

end OEISA241844H1

theorem OMA.solution : OMA.R_oeis_a241844_R1.H1 :=
  OEISA241844H1.h1_solution
