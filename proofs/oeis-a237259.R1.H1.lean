import OMAReductions.R_oeis_a237259_R1

/-!
# Step `oeis-a237259.R1.H1`: finite verification of `a(n) < 2 √n log(3n)` for `n = 1..3000`

Proves `OMA.R_oeis_a237259_R1.H1`: for every `n` with `0 < n ≤ 3000`,
`(OMA.S_oeis_a237259.a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n)`.

## Attribution
- Proof formalization, certified prime-rank sieve, and integer log-bound verification: `@bdolan02`
- Problem statement (`statements/oeis-a237259.lean`): `@eltociear`
- Range-split reduction and earlier numerical search (`reductions/oeis-a237259.R1.lean`, PR #139269): `@goldjoshua81-dev`
- Conjecture source: Zhi-Wei Sun, OEIS A237259 (`https://oeis.org/A237259`)
-/

namespace OMA.Proof_oeis_a237259_R1_H1

open OMA.S_oeis_a237259

/-! ### Kernel primitive bridge lemmas and binary-split helpers -/

private lemma nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private lemma nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private lemma nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private lemma nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl
private lemma nat_mod_eq (a b : Nat) : Nat.mod a b = a % b := rfl
private lemma nat_pow_eq (a b : Nat) : Nat.pow a b = a ^ b := rfl
private lemma nat_beq_true (a b : Nat) : Nat.beq a b = true ↔ a = b := Iff.of_eq Nat.beq_eq
private lemma nat_ble_true (a b : Nat) : Nat.ble a b = true ↔ a ≤ b := Iff.of_eq Nat.ble_eq

private lemma bool_if_eq_true {c t : Bool} (h : (if c = true then t else false) = true) :
    c = true ∧ t = true := by
  cases c <;> simp_all

private def allRangeFuel (f : Nat → Bool) : Nat → Nat → Nat → Bool
  | 0, lo, hi => Nat.ble hi lo
  | Nat.succ fuel, lo, hi =>
    if Nat.ble hi lo then true
    else if Nat.beq (Nat.add lo 1) hi then f lo
    else
      let mid := Nat.div (Nat.add lo hi) 2
      if allRangeFuel f fuel lo mid then allRangeFuel f fuel mid hi else false

private lemma allRangeFuel_sound (f : Nat → Bool) (fuel lo hi : Nat)
    (h : allRangeFuel f fuel lo hi = true) :
    ∀ s, lo ≤ s → s < hi → f s = true := by
  induction fuel generalizing lo hi with
  | zero =>
    unfold allRangeFuel at h
    have := (nat_ble_true hi lo).mp h
    intro s hs1 hs2; omega
  | succ fuel ih =>
    intro s hs1 hs2
    unfold allRangeFuel at h
    split at h
    · rename_i hle
      have := (nat_ble_true hi lo).mp hle; omega
    · split at h
      · rename_i _ h1
        have h1' : lo + 1 = hi := by simpa [nat_add_eq] using (nat_beq_true _ hi).mp h1
        have : s = lo := by omega
        subst this; exact h
      · dsimp only at h
        split at h
        · rename_i _ _ hl
          by_cases hsm : s < (lo + hi) / 2
          · exact ih lo ((lo + hi) / 2) (by simpa [nat_add_eq, nat_div_eq] using hl) s hs1 hsm
          · exact ih ((lo + hi) / 2) hi (by simpa [nat_add_eq, nat_div_eq] using h) s (by omega) hs2
        · exact absurd h Bool.false_ne_true

private def sumNatFuel (f : Nat → Nat) : Nat → Nat → Nat → Nat
  | 0, lo, hi => if Nat.ble hi lo then 0 else f lo
  | Nat.succ fuel, lo, hi =>
    if Nat.ble hi lo then 0
    else if Nat.beq (Nat.add lo 1) hi then f lo
    else
      let mid := Nat.div (Nat.add lo hi) 2
      Nat.add (sumNatFuel f fuel lo mid) (sumNatFuel f fuel mid hi)

private lemma sumNatFuel_eq (f : Nat → Nat) (fuel lo hi : Nat) (hbound : hi - lo ≤ 2 ^ fuel) :
    sumNatFuel f fuel lo hi = ∑ i ∈ Finset.Ico lo hi, f i := by
  induction fuel generalizing lo hi with
  | zero =>
    unfold sumNatFuel
    have hle1 : hi - lo ≤ 1 := by simpa using hbound
    by_cases h : hi ≤ lo
    · rw [if_pos ((nat_ble_true hi lo).mpr h), Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    · rw [if_neg (fun hb => h ((nat_ble_true hi lo).mp hb))]
      have hhi : hi = lo + 1 := by omega
      subst hhi
      simp
  | succ fuel ih =>
    unfold sumNatFuel
    by_cases h : hi ≤ lo
    · rw [if_pos ((nat_ble_true hi lo).mpr h), Finset.Ico_eq_empty (by omega), Finset.sum_empty]
    · rw [if_neg (fun hb => h ((nat_ble_true hi lo).mp hb))]
      by_cases h1 : lo + 1 = hi
      · rw [if_pos ((nat_beq_true _ hi).mpr (by simpa [nat_add_eq] using h1)), ← h1]
        simp
      · rw [if_neg (fun hb => h1 (by simpa [nat_add_eq] using (nat_beq_true _ hi).mp hb))]
        dsimp only
        rw [nat_add_eq, nat_add_eq, nat_div_eq]
        have hpow : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [Nat.pow_succ, Nat.mul_comm]
        have hmid1 : (lo + hi) / 2 - lo ≤ 2 ^ fuel := by omega
        have hmid2 : hi - (lo + hi) / 2 ≤ 2 ^ fuel := by omega
        rw [ih lo ((lo + hi) / 2) hmid1, ih ((lo + hi) / 2) hi hmid2]
        exact Finset.sum_Ico_consecutive f (by omega) (by omega)

/-! ### Exact primality oracle up to `320000` (`569^2 = 323761 > 320000`) -/

private def P23 : Nat := 223092870
private def MASK23 : Nat := 0x8a28ac
private def P563 : Nat := 404128821517969551884503107128448369911507086440633757580078190415306380982945064587353680612426504456668637823969971051619468148743221590162483497154357319708950012541808596129064263410321034904745351078021036539888215838835965

private def sp563A : List Nat := [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103]
private def sp563B : List Nat := [107, 109, 113, 127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229, 233, 239, 241]
private def sp563C : List Nat := [251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311, 313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401]
private def sp563D : List Nat := [409, 419, 421, 431, 433, 439, 443, 449, 457, 461, 463, 467, 479, 487, 491, 499, 503, 509, 521, 523, 541, 547, 557, 563]
private def sp563 : List Nat := sp563A ++ (sp563B ++ (sp563C ++ sp563D))

private def isPrimeSmall564 (m : Nat) : Bool :=
  if Nat.ble 24 m then Nat.beq (Nat.gcd m P23) 1
  else Nat.beq (Nat.mod (Nat.div MASK23 (Nat.pow 2 m)) 2) 1

private def isPrime320K (m : Nat) : Bool :=
  if Nat.ble 565 m then
    if Nat.beq (Nat.mod m 2) 1 then Nat.beq (Nat.gcd m P563) 1 else false
  else isPrimeSmall564 m

private lemma P23_prime_iff (m : Nat) (hlo : 24 ≤ m) (hhi : m ≤ 564) :
    Nat.gcd m P23 = 1 ↔ m.Prime := by
  constructor
  · intro hgcd
    by_contra hnp
    have hqp : m.minFac.Prime := Nat.minFac_prime (by omega)
    have hqd : m.minFac ∣ m := Nat.minFac_dvd m
    have hqsq : m.minFac * m.minFac ≤ m := by
      simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < m) hnp
    have hqle : m.minFac ≤ 23 := by nlinarith
    have hq_dvd : m.minFac ∣ P23 := by
      interval_cases m.minFac
      all_goals first
        | (norm_num [P23]; done)
        | (exfalso; norm_num at hqp)
    have h1 : m.minFac ∣ Nat.gcd m P23 := Nat.dvd_gcd hqd hq_dvd
    rw [hgcd] at h1
    exact hqp.not_dvd_one h1
  · intro hp
    by_contra hne
    have hdvd_m : Nat.gcd m P23 ∣ m := Nat.gcd_dvd_left m P23
    have hdvd_P : Nat.gcd m P23 ∣ P23 := Nat.gcd_dvd_right m P23
    rcases hp.eq_one_or_self_of_dvd _ hdvd_m with h1 | hself
    · exact hne h1
    · rw [hself] at hdvd_P
      have hfac : P23 = 2 * (3 * (5 * (7 * (11 * (13 * (17 * (19 * 23))))))) := by norm_num [P23]
      rw [hfac] at hdvd_P
      have hle23 : m ≤ 23 := by
        rcases hp.dvd_mul.mp hdvd_P with h | h; · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
        rcases hp.dvd_mul.mp h with h | h; · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
        rcases hp.dvd_mul.mp h with h | h; · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
        rcases hp.dvd_mul.mp h with h | h; · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
        rcases hp.dvd_mul.mp h with h | h; · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
        rcases hp.dvd_mul.mp h with h | h; · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
        rcases hp.dvd_mul.mp h with h | h; · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
        rcases hp.dvd_mul.mp h with h | h; · exact (Nat.le_of_dvd (by decide) h).trans (by decide)
        · exact Nat.le_of_dvd (by decide) h
      omega

private lemma isPrimeSmall564_iff (m : Nat) (hhi : m ≤ 564) :
    isPrimeSmall564 m = true ↔ m.Prime := by
  unfold isPrimeSmall564
  by_cases h24 : 24 ≤ m
  · rw [if_pos ((nat_ble_true 24 m).mpr h24), nat_beq_true]
    exact P23_prime_iff m h24 hhi
  · rw [if_neg (fun h => h24 ((nat_ble_true 24 m).mp h))]
    have hlt24 : m < 24 := by omega
    interval_cases m <;> constructor <;> intro h <;> first
      | rfl
      | (norm_num; done)
      | (exfalso; exact Bool.false_ne_true h)
      | (exfalso; norm_num at h)

private def listProd : List Nat → Nat
  | [] => 1
  | x :: xs => Nat.mul x (listProd xs)

private lemma listProd_eq (xs : List Nat) : listProd xs = xs.prod := by
  induction xs with
  | nil => rfl
  | cons x tl ih => simp [listProd, ih]

private theorem P563_eq_prod : P563 = sp563.prod := by
  unfold sp563
  rw [List.prod_append, List.prod_append, List.prod_append,
      ← listProd_eq, ← listProd_eq, ← listProd_eq, ← listProd_eq]
  exact rfl

private def checkSpList : List Nat → Bool
  | [] => true
  | q :: qs => if Nat.ble q 563 then if isPrimeSmall564 q then checkSpList qs else false else false

private theorem sp563A_ok : checkSpList sp563A = true := rfl
private theorem sp563B_ok : checkSpList sp563B = true := rfl
private theorem sp563C_ok : checkSpList sp563C = true := rfl
private theorem sp563D_ok : checkSpList sp563D = true := rfl

private lemma checkSpList_sound (qs : List Nat) (h : checkSpList qs = true) :
    ∀ q ∈ qs, q.Prime ∧ q ≤ 563 := by
  induction qs with
  | nil => intro q hq; cases hq
  | cons a tl ih =>
    unfold checkSpList at h
    split at h
    · rename_i hle
      split at h
      · rename_i hpr
        intro q hq
        rcases List.mem_cons.mp hq with rfl | hmem
        · have hle' : q ≤ 563 := (nat_ble_true q 563).mp hle
          exact ⟨(isPrimeSmall564_iff q (by omega)).mp hpr, hle'⟩
        · exact ih h q hmem
      · exact absurd h Bool.false_ne_true
    · exact absurd h Bool.false_ne_true

private lemma sp563_all : ∀ q ∈ sp563, q.Prime ∧ q ≤ 563 := by
  intro q hq
  unfold sp563 at hq
  rcases List.mem_append.mp hq with ha | hbcd
  · exact checkSpList_sound sp563A sp563A_ok q ha
  · rcases List.mem_append.mp hbcd with hb | hcd
    · exact checkSpList_sound sp563B sp563B_ok q hb
    · rcases List.mem_append.mp hcd with hc | hd
      · exact checkSpList_sound sp563C sp563C_ok q hc
      · exact checkSpList_sound sp563D sp563D_ok q hd

private def checkDivP563 (q : Nat) : Bool :=
  if isPrimeSmall564 q then Nat.beq (Nat.mod P563 q) 0 else true

private theorem checkDivP563_ok : allRangeFuel checkDivP563 11 3 564 = true := rfl

private lemma odd_prime_le563_dvd_P563 (q : Nat) (hq : q.Prime) (hq3 : 3 ≤ q) (hle : q ≤ 563) :
    q ∣ P563 := by
  have hc := allRangeFuel_sound checkDivP563 11 3 564 checkDivP563_ok q hq3 (by omega)
  unfold checkDivP563 at hc
  rw [if_pos ((isPrimeSmall564_iff q (by omega)).mpr hq)] at hc
  exact Nat.dvd_of_mod_eq_zero (by simpa [nat_mod_eq] using (nat_beq_true _ 0).mp hc)

private lemma dvd_list_prod_prime (m : Nat) (hm : m.Prime) :
    ∀ qs : List Nat, m ∣ qs.prod → ∃ q ∈ qs, m ∣ q
  | [], h => by simp at h; exact absurd h hm.ne_one
  | a :: tl, h => by
    rw [List.prod_cons] at h
    rcases hm.dvd_mul.mp h with ha | htl
    · exact ⟨a, List.mem_cons_self, ha⟩
    · obtain ⟨q, hq, hmq⟩ := dvd_list_prod_prime m hm tl htl
      exact ⟨q, List.mem_cons_of_mem a hq, hmq⟩

private lemma isPrime320K_iff (m : Nat) (hhi : m ≤ 320000) :
    isPrime320K m = true ↔ m.Prime := by
  unfold isPrime320K
  by_cases h565 : 565 ≤ m
  · rw [if_pos ((nat_ble_true 565 m).mpr h565)]
    by_cases hodd : m % 2 = 1
    · rw [if_pos ((nat_beq_true _ 1).mpr (by simpa [nat_mod_eq] using hodd)), nat_beq_true]
      constructor
      · intro hgcd
        by_contra hnp
        have hqp : m.minFac.Prime := Nat.minFac_prime (by omega)
        have hqd : m.minFac ∣ m := Nat.minFac_dvd m
        have hqsq : m.minFac * m.minFac ≤ m := by
          simpa [sq] using Nat.minFac_sq_le_self (by omega : 0 < m) hnp
        have hqle568 : m.minFac ≤ 568 := by nlinarith
        have hqle563 : m.minFac ≤ 563 := by
          by_contra hgt
          have hge564 : 564 ≤ m.minFac := by omega
          interval_cases m.minFac
          all_goals (exfalso; norm_num at hqp)
        have hq2 : m.minFac ≠ 2 := by intro h2; rw [h2] at hqd; omega
        have hq3 : 3 ≤ m.minFac := by have := hqp.two_le; omega
        have hqP : m.minFac ∣ P563 := odd_prime_le563_dvd_P563 m.minFac hqp hq3 hqle563
        have h1 : m.minFac ∣ Nat.gcd m P563 := Nat.dvd_gcd hqd hqP
        rw [hgcd] at h1
        exact hqp.not_dvd_one h1
      · intro hp
        by_contra hne
        have hdvd_m : Nat.gcd m P563 ∣ m := Nat.gcd_dvd_left m P563
        have hdvd_P : Nat.gcd m P563 ∣ P563 := Nat.gcd_dvd_right m P563
        rcases hp.eq_one_or_self_of_dvd _ hdvd_m with h1 | hself
        · exact hne h1
        · rw [hself, P563_eq_prod] at hdvd_P
          obtain ⟨q, hq_mem, hmq⟩ := dvd_list_prod_prime m hp sp563 hdvd_P
          obtain ⟨hqp, hqle⟩ := sp563_all q hq_mem
          have hle := Nat.le_of_dvd hqp.pos hmq
          omega
    · rw [if_neg (fun h => hodd (by simpa [nat_mod_eq] using (nat_beq_true _ 1).mp h))]
      refine iff_of_false Bool.false_ne_true ?_
      intro hp
      have := hp.eq_two_or_odd
      omega
  · rw [if_neg (fun h => h565 ((nat_ble_true 565 m).mp h))]
    exact isPrimeSmall564_iff m (by omega)

/-! ### Prime-rank (`Nat.nth Nat.Prime`) advancement via `Nat.count` and `sumNatFuel` -/

private def primeInd (x : Nat) : Nat :=
  if isPrime320K x then 1 else 0

private def countPrimes320K (lo hi : Nat) : Nat :=
  sumNatFuel primeInd 13 lo hi

private lemma countPrimes320K_eq (lo hi : Nat) (hhi : hi ≤ 320000)
    (hgap : hi - lo ≤ 8192) :
    countPrimes320K lo hi = ((Finset.Ico lo hi).filter Nat.Prime).card := by
  unfold countPrimes320K
  rw [sumNatFuel_eq primeInd 13 lo hi (by simpa using hgap)]
  rw [Finset.card_filter]
  refine Finset.sum_congr rfl ?_
  intro x hx
  have hx_lt : x < hi := (Finset.mem_Ico.mp hx).2
  unfold primeInd
  by_cases hp : x.Prime
  · rw [if_pos ((isPrime320K_iff x (by omega)).mpr hp), if_pos hp]
  · rw [if_neg (fun h => hp ((isPrime320K_iff x (by omega)).mp h)), if_neg hp]

private lemma count_prime_advance (curP curPi p : Nat)
    (hcur : Nat.count Nat.Prime curP = curPi)
    (hle : curP ≤ p) (hp_hi : p ≤ 320000) (hgap : p - curP ≤ 8192) :
    Nat.count Nat.Prime p = curPi + countPrimes320K curP p := by
  rw [Nat.count_eq_card_filter_range] at hcur ⊢
  rw [countPrimes320K_eq curP p hp_hi hgap, ← hcur]
  have hdisj : Disjoint ((Finset.range curP).filter Nat.Prime) ((Finset.Ico curP p).filter Nat.Prime) :=
    Finset.disjoint_left.mpr (fun x hx1 hx2 => by
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico] at hx1 hx2
      omega)
  have hrange : Finset.range p = Finset.range curP ∪ Finset.Ico curP p := by
    ext x
    simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]
    omega
  rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, hrange]

private lemma prime_eq_of_count (r p : Nat) (hp : p.Prime)
    (hcnt : Nat.count Nat.Prime p = r - 1) : prime r = p := by
  unfold prime
  rw [← hcnt]
  exact Nat.nth_count hp

/-! ### Certified `k` twin-prime walker (`53` values) and `m` nested walker (`339` values) -/

private def checkKStep (curP curPi k pk : Nat) : Bool :=
  if Nat.ble 1 k then
    if Nat.ble curP pk then
      if Nat.ble pk 319998 then
        if Nat.ble (Nat.sub pk curP) 8192 then
          if Nat.beq (Nat.add curPi (countPrimes320K curP pk)) (Nat.sub k 1) then
            if isPrime320K pk then isPrime320K (Nat.add pk 2) else false
          else false
        else false
      else false
    else false
  else false

private def checkKList (curP curPi : Nat) : List (Nat × Nat) → Nat → Nat → Bool
  | [], endP, endPi => if Nat.beq curP endP then Nat.beq curPi endPi else false
  | (k, pk) :: rest, endP, endPi =>
    if checkKStep curP curPi k pk then checkKList pk (Nat.sub k 1) rest endP endPi else false

private lemma checkKList_sound (curP curPi endP endPi : Nat) (xs : List (Nat × Nat))
    (hinv : Nat.count Nat.Prime curP = curPi)
    (hchk : checkKList curP curPi xs endP endPi = true) :
    Nat.count Nat.Prime endP = endPi ∧
      ∀ k pk, (k, pk) ∈ xs → prime k = pk ∧ (prime k + 2).Prime := by
  induction xs generalizing curP curPi with
  | nil =>
    unfold checkKList at hchk
    split at hchk
    · rename_i hp
      rw [← (nat_beq_true curP endP).mp hp, ← (nat_beq_true curPi endPi).mp hchk]
      exact ⟨hinv, by simp⟩
    · exact absurd hchk Bool.false_ne_true
  | cons hd tl ih =>
    rcases hd with ⟨k0, pk0⟩
    unfold checkKList at hchk
    split at hchk
    · rename_i hstep
      unfold checkKStep at hstep
      obtain ⟨_, hstep⟩ := bool_if_eq_true hstep
      obtain ⟨hle, hstep⟩ := bool_if_eq_true hstep
      obtain ⟨hhi, hstep⟩ := bool_if_eq_true hstep
      obtain ⟨hgap, hstep⟩ := bool_if_eq_true hstep
      obtain ⟨hcnt, hstep⟩ := bool_if_eq_true hstep
      obtain ⟨hpr, hstep⟩ := bool_if_eq_true hstep
      have hle' : curP ≤ pk0 := (nat_ble_true curP pk0).mp hle
      have hhi' : pk0 ≤ 319998 := (nat_ble_true pk0 319998).mp hhi
      have hgap' : pk0 - curP ≤ 8192 := by simpa [nat_sub_eq] using (nat_ble_true _ 8192).mp hgap
      have hcnt_pk0 : Nat.count Nat.Prime pk0 = k0 - 1 := by
        rw [count_prime_advance curP curPi pk0 hinv hle' (by omega) hgap']
        simpa [nat_add_eq, nat_sub_eq] using (nat_beq_true _ _).mp hcnt
      have hpk0_prime : pk0.Prime := (isPrime320K_iff pk0 (by omega)).mp hpr
      have hpk0_twin : (pk0 + 2).Prime :=
        (isPrime320K_iff (pk0 + 2) (by omega)).mp (by simpa [nat_add_eq] using hstep)
      have hprime_k0 : prime k0 = pk0 := prime_eq_of_count k0 pk0 hpk0_prime hcnt_pk0
      obtain ⟨hend, htl⟩ := ih pk0 (k0 - 1) hcnt_pk0 (by simpa [nat_sub_eq] using hchk)
      refine ⟨hend, ?_⟩
      intro k pk hmem
      rcases List.mem_cons.mp hmem with heq | hmem_tl
      · injection heq with hk hpk; subst hk; subst hpk
        exact ⟨hprime_k0, by rw [hprime_k0]; exact hpk0_twin⟩
      · exact htl k pk hmem_tl
    · exact absurd hchk Bool.false_ne_true

private def checkMStep (curQ curPiQ curS curPiS m q s : Nat) : Bool :=
  if Nat.ble 1 m then
    if Nat.ble 1 q then
      if Nat.ble curQ q then
        if Nat.ble q 319998 then
          if Nat.ble (Nat.sub q curQ) 8192 then
            if Nat.beq (Nat.add curPiQ (countPrimes320K curQ q)) (Nat.sub m 1) then
              if isPrime320K q then
                if Nat.ble curS s then
                  if Nat.ble s 319998 then
                    if Nat.ble (Nat.sub s curS) 8192 then
                      if Nat.beq (Nat.add curPiS (countPrimes320K curS s)) (Nat.sub q 1) then
                        if isPrime320K s then isPrime320K (Nat.add s 2) else false
                      else false
                    else false
                  else false
                else false
              else false
            else false
          else false
        else false
      else false
    else false
  else false

private def checkMList (curQ curPiQ curS curPiS : Nat) :
    List (Nat × Nat × Nat) → Nat → Nat → Nat → Nat → Bool
  | [], eQ, ePiQ, eS, ePiS =>
    if Nat.beq curQ eQ then
      if Nat.beq curPiQ ePiQ then
        if Nat.beq curS eS then Nat.beq curPiS ePiS else false
      else false
    else false
  | (m, q, s) :: rest, eQ, ePiQ, eS, ePiS =>
    if checkMStep curQ curPiQ curS curPiS m q s then
      checkMList q (Nat.sub m 1) s (Nat.sub q 1) rest eQ ePiQ eS ePiS
    else false

private lemma checkMList_sound (curQ curPiQ curS curPiS eQ ePiQ eS ePiS : Nat)
    (xs : List (Nat × Nat × Nat))
    (hinvQ : Nat.count Nat.Prime curQ = curPiQ)
    (hinvS : Nat.count Nat.Prime curS = curPiS)
    (hchk : checkMList curQ curPiQ curS curPiS xs eQ ePiQ eS ePiS = true) :
    Nat.count Nat.Prime eQ = ePiQ ∧ Nat.count Nat.Prime eS = ePiS ∧
      ∀ m q s, (m, q, s) ∈ xs → (prime (prime m) + 2).Prime := by
  induction xs generalizing curQ curPiQ curS curPiS with
  | nil =>
    unfold checkMList at hchk
    obtain ⟨h1, hchk⟩ := bool_if_eq_true hchk
    obtain ⟨h2, hchk⟩ := bool_if_eq_true hchk
    obtain ⟨h3, hchk⟩ := bool_if_eq_true hchk
    rw [← (nat_beq_true _ _).mp h1, ← (nat_beq_true _ _).mp h2,
        ← (nat_beq_true _ _).mp h3, ← (nat_beq_true _ _).mp hchk]
    exact ⟨hinvQ, hinvS, by simp⟩
  | cons hd tl ih =>
    rcases hd with ⟨m0, q0, s0⟩
    unfold checkMList at hchk
    split at hchk
    · rename_i hstep
      unfold checkMStep at hstep
      obtain ⟨_, hstep⟩ := bool_if_eq_true hstep
      obtain ⟨_, hstep⟩ := bool_if_eq_true hstep
      obtain ⟨hqle, hstep⟩ := bool_if_eq_true hstep
      obtain ⟨hqhi, hstep⟩ := bool_if_eq_true hstep
      obtain ⟨hqgap, hstep⟩ := bool_if_eq_true hstep
      obtain ⟨hqcnt, hstep⟩ := bool_if_eq_true hstep
      obtain ⟨hqpr, hstep⟩ := bool_if_eq_true hstep
      obtain ⟨hsle, hstep⟩ := bool_if_eq_true hstep
      obtain ⟨hshi, hstep⟩ := bool_if_eq_true hstep
      obtain ⟨hsgap, hstep⟩ := bool_if_eq_true hstep
      obtain ⟨hscnt, hstep⟩ := bool_if_eq_true hstep
      obtain ⟨hspr, hstep⟩ := bool_if_eq_true hstep
      have hqle' : curQ ≤ q0 := (nat_ble_true curQ q0).mp hqle
      have hqhi' : q0 ≤ 319998 := (nat_ble_true q0 319998).mp hqhi
      have hqgap' : q0 - curQ ≤ 8192 := by simpa [nat_sub_eq] using (nat_ble_true _ 8192).mp hqgap
      have hcnt_q0 : Nat.count Nat.Prime q0 = m0 - 1 := by
        rw [count_prime_advance curQ curPiQ q0 hinvQ hqle' (by omega) hqgap']
        simpa [nat_add_eq, nat_sub_eq] using (nat_beq_true _ _).mp hqcnt
      have hq0_prime : q0.Prime := (isPrime320K_iff q0 (by omega)).mp hqpr
      have hprime_m0 : prime m0 = q0 := prime_eq_of_count m0 q0 hq0_prime hcnt_q0
      have hsle' : curS ≤ s0 := (nat_ble_true curS s0).mp hsle
      have hshi' : s0 ≤ 319998 := (nat_ble_true s0 319998).mp hshi
      have hsgap' : s0 - curS ≤ 8192 := by simpa [nat_sub_eq] using (nat_ble_true _ 8192).mp hsgap
      have hcnt_s0 : Nat.count Nat.Prime s0 = q0 - 1 := by
        rw [count_prime_advance curS curPiS s0 hinvS hsle' (by omega) hsgap']
        simpa [nat_add_eq, nat_sub_eq] using (nat_beq_true _ _).mp hscnt
      have hs0_prime : s0.Prime := (isPrime320K_iff s0 (by omega)).mp hspr
      have hprime_q0 : prime q0 = s0 := prime_eq_of_count q0 s0 hs0_prime hcnt_s0
      have hs0_twin : (s0 + 2).Prime :=
        (isPrime320K_iff (s0 + 2) (by omega)).mp (by simpa [nat_add_eq] using hstep)
      obtain ⟨heQ, heS, htl⟩ := ih q0 (m0 - 1) s0 (q0 - 1) hcnt_q0 hcnt_s0
        (by simpa [nat_sub_eq] using hchk)
      refine ⟨heQ, heS, ?_⟩
      intro m q s hmem
      rcases List.mem_cons.mp hmem with heq | hmem_tl
      · injection heq with hm hrest
        subst hm
        rw [hprime_m0, hprime_q0]
        exact hs0_twin
      · exact htl m q s hmem_tl
    · exact absurd hchk Bool.false_ne_true

/-! ### Empty-set cases `n = 1, 2` and strict real inequality from `log 2 > 0.69` -/

private lemma bound_n1 : (a 1 : ℝ) < 2 * Real.sqrt (1 : ℕ) * Real.log (3 * (1 : ℕ)) := by
  have hempty : {k : ℕ | 0 < k ∧ k < 1 ∧ (prime k + 2).Prime ∧ (prime (prime (1 - k)) + 2).Prime} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro ⟨h1, h2, _⟩; omega
  have ha1 : a 1 = 0 := by unfold a; rw [hempty]; exact Nat.sInf_empty
  rw [ha1, Nat.cast_zero]
  have hlog : (0 : ℝ) < Real.log (3 * ((1 : ℕ) : ℝ)) := Real.log_pos (by norm_num)
  have hsqrt : (0 : ℝ) < Real.sqrt ((1 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  positivity

private lemma bound_n2 : (a 2 : ℝ) < 2 * Real.sqrt (2 : ℕ) * Real.log (3 * (2 : ℕ)) := by
  have hempty : {k : ℕ | 0 < k ∧ k < 2 ∧ (prime k + 2).Prime ∧ (prime (prime (2 - k)) + 2).Prime} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro ⟨h1, h2, hpk, _⟩
    have hk1 : k = 1 := by omega
    subst hk1
    have hp1 : prime 1 = 2 := by
      unfold prime
      exact Nat.nth_prime_zero_eq_two
    rw [hp1] at hpk
    norm_num at hpk
  have ha2 : a 2 = 0 := by unfold a; rw [hempty]; exact Nat.sInf_empty
  rw [ha2, Nat.cast_zero]
  have hlog : (0 : ℝ) < Real.log (3 * ((2 : ℕ) : ℝ)) := Real.log_pos (by norm_num)
  have hsqrt : (0 : ℝ) < Real.sqrt ((2 : ℕ) : ℝ) := Real.sqrt_pos.mpr (by norm_num)
  positivity

private lemma bound_of_witness (n k j : ℕ) (hn : 0 < n) (hk0 : 0 < k) (hkn : k < n)
    (hpk : (prime k + 2).Prime) (hpm : (prime (prime (n - k)) + 2).Prime)
    (hj_pow : 2 ^ j ≤ 3 * n) (hsq : 10000 * k * k < 4 * n * (69 * j) * (69 * j)) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) := by
  have hale : a n ≤ k := Nat.sInf_le ⟨hk0, hkn, hpk, hpm⟩
  have hale_r : (a n : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hale
  have hlog2 : (69 : ℝ) / 100 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hpow_r : (2 : ℝ) ^ j ≤ 3 * (n : ℝ) := by exact_mod_cast hj_pow
  have hlog_le : (j : ℝ) * Real.log 2 ≤ Real.log (3 * (n : ℝ)) := by
    rw [← Real.log_pow]
    exact Real.log_le_log (pow_pos (by norm_num) j) hpow_r
  have h69j_le : (69 : ℝ) * (j : ℝ) / 100 ≤ Real.log (3 * (n : ℝ)) := by
    have hj_nn : (0 : ℝ) ≤ (j : ℝ) := Nat.cast_nonneg j
    have : (j : ℝ) * ((69 : ℝ) / 100) ≤ (j : ℝ) * Real.log 2 :=
      mul_le_mul_of_nonneg_left hlog2.le hj_nn
    linarith
  have hsq_r : (10000 : ℝ) * (k : ℝ) * (k : ℝ) < 4 * (n : ℝ) * (69 * (j : ℝ)) * (69 * (j : ℝ)) := by
    exact_mod_cast hsq
  have hn_nn : (0 : ℝ) ≤ (n : ℝ) := Nat.cast_nonneg n
  have hsqrt_nn : (0 : ℝ) ≤ Real.sqrt (n : ℝ) := Real.sqrt_nonneg _
  have hrhs_nn : (0 : ℝ) ≤ 2 * Real.sqrt (n : ℝ) * ((69 : ℝ) * (j : ℝ) / 100) := by positivity
  have hk_lt_rhs : (k : ℝ) < 2 * Real.sqrt (n : ℝ) * ((69 : ℝ) * (j : ℝ) / 100) := by
    have hsq_eq : (2 * Real.sqrt (n : ℝ) * ((69 : ℝ) * (j : ℝ) / 100)) ^ 2 =
        4 * (n : ℝ) * (69 * (j : ℝ)) * (69 * (j : ℝ)) / 10000 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt hn_nn]
      ring
    have hlt_sq : ((k : ℝ)) ^ 2 < (2 * Real.sqrt (n : ℝ) * ((69 : ℝ) * (j : ℝ) / 100)) ^ 2 := by
      rw [hsq_eq]
      linarith
    nlinarith [sq_nonneg ((k : ℝ) - 2 * Real.sqrt (n : ℝ) * ((69 : ℝ) * (j : ℝ) / 100))]
  have hmono : 2 * Real.sqrt (n : ℝ) * ((69 : ℝ) * (j : ℝ) / 100) ≤
      2 * Real.sqrt (n : ℝ) * Real.log (3 * (n : ℝ)) :=
    mul_le_mul_of_nonneg_left h69j_le (by positivity)
  linarith


/-! ### Certified `k` tables (53 twin-prime ranks) and `m` tables (339 nested ranks in 37 chunks) -/

private def kChunk0 : List (Nat × Nat) := [(2, 3), (3, 5), (5, 11), (7, 17), (10, 29), (13, 41), (17, 59), (20, 71), (26, 101), (28, 107), (33, 137), (35, 149), (41, 179), (43, 191), (45, 197), (49, 227), (52, 239), (57, 269)]
private def kChunk1 : List (Nat × Nat) := [(60, 281), (64, 311), (69, 347), (81, 419), (83, 431), (89, 461), (98, 521), (104, 569), (109, 599), (113, 617), (116, 641), (120, 659), (140, 809), (142, 821), (144, 827), (148, 857), (152, 881), (171, 1019)]
private def kChunk2 : List (Nat × Nat) := [(173, 1031), (176, 1049), (178, 1061), (182, 1091), (190, 1151), (206, 1277), (212, 1301), (215, 1319), (225, 1427), (230, 1451), (234, 1481), (236, 1487), (265, 1697), (268, 1721), (318, 2111), (353, 2381), (473, 3359)]
private def kKeys0 : List Nat := [2, 3, 5, 7, 10, 13, 17, 20, 26, 28, 33, 35, 41, 43, 45, 49, 52, 57]
private def kKeys1 : List Nat := [60, 64, 69, 81, 83, 89, 98, 104, 109, 113, 116, 120, 140, 142, 144, 148, 152, 171]
private def kKeys2 : List Nat := [173, 176, 178, 182, 190, 206, 212, 215, 225, 230, 234, 236, 265, 268, 318, 353, 473]
private theorem kChk_0_ok : checkKList 0 0 kChunk0 269 56 = true := rfl
private theorem kChk_1_ok : checkKList 269 56 kChunk1 1019 170 = true := rfl
private theorem kChk_2_ok : checkKList 1019 170 kChunk2 3359 472 = true := rfl
private theorem kKeys0_eq : kChunk0.map Prod.fst = kKeys0 := rfl
private theorem kKeys1_eq : kChunk1.map Prod.fst = kKeys1 := rfl
private theorem kKeys2_eq : kChunk2.map Prod.fst = kKeys2 := rfl

private def mChunk0 : List (Nat × Nat × Nat) := [(1, 2, 3), (2, 3, 5), (3, 5, 11), (4, 7, 17), (6, 13, 41), (7, 17, 59), (13, 41, 179), (14, 43, 191), (23, 83, 431), (24, 89, 461), (29, 109, 599), (30, 113, 617), (40, 173, 1031), (59, 277, 1787), (63, 307, 2027), (65, 313, 2081)]
private def mChunk1 : List (Nat × Nat × Nat) := [(71, 353, 2381), (74, 373, 2549), (90, 463, 3299), (103, 563, 4091), (106, 577, 4217), (110, 601, 4421), (112, 613, 4517), (117, 643, 4787), (122, 673, 5021), (128, 719, 5441), (132, 743, 5651), (187, 1117, 8999), (188, 1123, 9041), (193, 1171, 9461), (207, 1279, 10457)]
private def mChunk2 : List (Nat × Nat × Nat) := [(248, 1571, 13217), (257, 1621, 13709), (258, 1627, 13757), (267, 1709, 14591), (271, 1741, 14867), (281, 1823, 15641), (285, 1867, 16061), (292, 1907, 16451), (296, 1949, 16901), (299, 1979, 17189), (300, 1987, 17291), (303, 1999, 17387), (304, 2003, 17417), (311, 2063, 17987), (317, 2099, 18311), (325, 2153, 18917)]
private def mChunk3 : List (Nat × Nat × Nat) := [(340, 2287, 20231), (343, 2309, 20441), (344, 2311, 20477), (354, 2383, 21191), (356, 2393, 21317), (360, 2423, 21587), (368, 2503, 22367), (382, 2633, 23669), (389, 2683, 24107), (395, 2711, 24419), (402, 2753, 24917), (405, 2789, 25301), (406, 2791, 25307), (408, 2801, 25409), (410, 2819, 25601), (432, 3011, 27581)]
private def mChunk4 : List (Nat × Nat × Nat) := [(433, 3019, 27689), (439, 3067, 28109), (441, 3083, 28307), (463, 3299, 30557), (469, 3329, 30869), (473, 3359, 31181), (494, 3533, 32969), (500, 3571, 33347), (505, 3613, 33749), (507, 3623, 33827), (511, 3659, 34259), (513, 3673, 34367), (522, 3739, 35081), (526, 3779, 35507), (529, 3803, 35801), (542, 3917, 36929)]
private def mChunk5 : List (Nat × Nat × Nat) := [(560, 4057, 38459), (561, 4073, 38669), (562, 4079, 38711), (569, 4133, 39239), (572, 4157, 39509), (577, 4217, 40151), (584, 4259, 40637), (603, 4441, 42461), (605, 4451, 42569), (618, 4561, 43787), (619, 4567, 43889), (625, 4637, 44621), (644, 4789, 46307), (645, 4793, 46349)]
private def mChunk6 : List (Nat × Nat × Nat) := [(654, 4889, 47417), (670, 5003, 48647), (671, 5009, 48731), (673, 5021, 48821), (675, 5039, 49031), (682, 5101, 49667), (683, 5107, 49739), (691, 5189, 50591), (694, 5227, 51059), (695, 5231, 51131), (711, 5393, 52859), (742, 5647, 55661)]
private def mChunk7 : List (Nat × Nat × Nat) := [(763, 5813, 57329), (781, 5953, 58907), (784, 6007, 59417), (791, 6067, 60101), (797, 6113, 60647), (811, 6229, 61979), (812, 6247, 62141), (822, 6317, 62981), (837, 6449, 64451)]
private def mChunk8 : List (Nat × Nat × Nat) := [(856, 6637, 66569), (857, 6653, 66749), (859, 6661, 66851), (865, 6703, 67271), (868, 6733, 67577), (879, 6829, 68711), (887, 6899, 69491), (899, 6991, 70571), (908, 7069, 71387), (909, 7079, 71471), (915, 7151, 72251), (933, 7321, 74201)]
private def mChunk9 : List (Nat × Nat × Nat) := [(938, 7369, 74729), (945, 7459, 75707), (949, 7489, 76079), (978, 7703, 78509), (984, 7757, 79151), (987, 7793, 79559), (992, 7853, 80207), (1006, 7963, 81371), (1011, 8039, 82217), (1016, 8087, 82757), (1022, 8123, 83219)]
private def mChunk10 : List (Nat × Nat × Nat) := [(1030, 8219, 84317), (1031, 8221, 84347), (1036, 8263, 84809), (1056, 8443, 86927), (1060, 8501, 87557), (1065, 8539, 87959), (1069, 8581, 88589), (1071, 8599, 88799), (1074, 8627, 89069), (1092, 8753, 90401), (1109, 8923, 92381)]
private def mChunk11 : List (Nat × Nat × Nat) := [(1129, 9103, 94397), (1152, 9311, 96737), (1153, 9319, 96797), (1155, 9337, 97001), (1165, 9419, 98009), (1177, 9497, 98927), (1188, 9623, 100391), (1207, 9787, 102197)]
private def mChunk12 : List (Nat × Nat × Nat) := [(1224, 9929, 103979), (1225, 9931, 103991), (1226, 9941, 104087), (1228, 9967, 104381), (1229, 9973, 104471), (1230, 10007, 104801), (1258, 10259, 107837)]
private def mChunk13 : List (Nat × Nat × Nat) := [(1302, 10667, 112571), (1306, 10711, 113081), (1307, 10723, 113159), (1310, 10739, 113357), (1311, 10753, 113537), (1318, 10847, 114689), (1328, 10937, 115769), (1331, 10957, 115901), (1333, 10979, 116189)]
private def mChunk14 : List (Nat × Nat × Nat) := [(1348, 11119, 117839), (1358, 11239, 119291), (1363, 11273, 119699), (1364, 11279, 119771), (1366, 11299, 119981), (1375, 11393, 121019), (1378, 11423, 121367), (1380, 11443, 121577), (1384, 11483, 122051), (1400, 11657, 124121), (1402, 11681, 124349), (1408, 11731, 124979), (1410, 11777, 125507), (1416, 11813, 125927)]
private def mChunk15 : List (Nat × Nat × Nat) := [(1422, 11863, 126491), (1445, 12071, 128969), (1446, 12073, 128981), (1448, 12101, 129287), (1450, 12109, 129401), (1452, 12119, 129497), (1465, 12253, 131111), (1466, 12263, 131249), (1472, 12323, 131939), (1480, 12401, 132857), (1505, 12601, 135281)]
private def mChunk16 : List (Nat × Nat × Nat) := [(1514, 12671, 136067), (1530, 12829, 137867), (1545, 12973, 139589), (1546, 12979, 139661), (1556, 13063, 140627), (1565, 13159, 141707)]
private def mChunk17 : List (Nat × Nat × Nat) := [(1597, 13469, 145547), (1599, 13487, 145757), (1613, 13649, 147671), (1620, 13697, 148301), (1622, 13711, 148469), (1625, 13729, 148691), (1626, 13751, 148931), (1629, 13763, 149057), (1632, 13799, 149417), (1636, 13841, 149909)]
private def mChunk18 : List (Nat × Nat × Nat) := [(1666, 14153, 153521), (1671, 14207, 154211), (1679, 14321, 155579), (1690, 14419, 156797)]
private def mChunk19 : List (Nat × Nat × Nat) := [(1725, 14737, 160649), (1729, 14759, 160877), (1735, 14813, 161561), (1736, 14821, 161639), (1758, 15053, 164429), (1775, 15199, 166349), (1776, 15217, 166601)]
private def mChunk20 : List (Nat × Nat × Nat) := [(1779, 15241, 166847), (1821, 15619, 171467), (1825, 15647, 171761), (1844, 15803, 173669), (1857, 15923, 175079), (1860, 15971, 175781), (1863, 16001, 176087), (1865, 16033, 176417)]
private def mChunk21 : List (Nat × Nat × Nat) := [(1867, 16061, 176711), (1910, 16481, 181889), (1912, 16493, 182009), (1935, 16741, 184967), (1940, 16811, 185747)]
private def mChunk22 : List (Nat × Nat × Nat) := [(1949, 16901, 186761), (1951, 16921, 187067), (1953, 16931, 187139), (1969, 17077, 188939), (1972, 17107, 189347), (1989, 17299, 191669), (1998, 17383, 192629)]
private def mChunk23 : List (Nat × Nat × Nat) := [(2038, 17749, 197159), (2040, 17783, 197567), (2069, 18049, 200867), (2074, 18097, 201491), (2078, 18131, 201827), (2082, 18169, 202289)]
private def mChunk24 : List (Nat × Nat × Nat) := [(2091, 18251, 203339), (2092, 18253, 203351), (2095, 18287, 203807), (2109, 18413, 205397), (2115, 18457, 205949), (2122, 18523, 206639), (2123, 18539, 206909), (2136, 18713, 208931), (2142, 18773, 209621), (2155, 18947, 211661)]
private def mChunk25 : List (Nat × Nat × Nat) := [(2167, 19079, 213359), (2180, 19219, 215141), (2189, 19309, 216317), (2191, 19333, 216647), (2196, 19391, 217337), (2219, 19559, 219407)]
private def mChunk26 : List (Nat × Nat × Nat) := [(2240, 19793, 222161), (2286, 20219, 227471), (2297, 20341, 228911), (2302, 20369, 229247)]
private def mChunk27 : List (Nat × Nat × Nat) := [(2304, 20393, 229547), (2308, 20431, 229937), (2316, 20521, 230999), (2346, 20857, 235307), (2378, 21157, 239231)]
private def mChunk28 : List (Nat × Nat × Nat) := [(2387, 21227, 240047), (2400, 21383, 241919), (2412, 21499, 243431), (2440, 21751, 246509), (2456, 21893, 248177)]
private def mChunk29 : List (Nat × Nat × Nat) := [(2465, 22003, 249497), (2471, 22051, 250049), (2476, 22091, 250739), (2477, 22093, 250751), (2478, 22109, 250949), (2498, 22291, 253157), (2507, 22397, 254489), (2529, 22639, 257501)]
private def mChunk30 : List (Nat × Nat × Nat) := [(2540, 22727, 258611), (2545, 22777, 259211), (2551, 22853, 260207), (2567, 23017, 262349), (2570, 23029, 262511), (2572, 23041, 262649), (2573, 23053, 262781), (2580, 23099, 263399), (2587, 23189, 264527)]
private def mChunk31 : List (Nat × Nat × Nat) := [(2616, 23537, 268757), (2618, 23549, 268841), (2621, 23563, 268997), (2622, 23567, 269039), (2632, 23663, 270239), (2637, 23689, 270551), (2650, 23827, 272267), (2657, 23887, 272999)]
private def mChunk32 : List (Nat × Nat × Nat) := [(2699, 24251, 277637), (2701, 24317, 278501), (2710, 24413, 279707), (2725, 24571, 281651), (2727, 24611, 282089)]
private def mChunk33 : List (Nat × Nat × Nat) := [(2733, 24683, 283007), (2745, 24821, 284741), (2751, 24889, 285611), (2753, 24917, 285977), (2764, 25031, 287501), (2772, 25117, 288731), (2774, 25127, 288851), (2776, 25153, 289127), (2793, 25321, 291167), (2794, 25339, 291371), (2795, 25343, 291437), (2800, 25391, 292079)]
private def mChunk34 : List (Nat × Nat × Nat) := [(2811, 25523, 293861), (2838, 25771, 296981), (2863, 26021, 300317), (2869, 26107, 301331)]
private def mChunk35 : List (Nat × Nat × Nat) := [(2878, 26183, 302297), (2906, 26449, 305477), (2912, 26513, 306329), (2913, 26539, 306587), (2925, 26683, 308507), (2935, 26731, 309107), (2940, 26801, 310019)]
private def mChunk36 : List (Nat × Nat × Nat) := [(2954, 26927, 311681), (2956, 26951, 312029), (2967, 27061, 313331), (2979, 27197, 315011), (2983, 27253, 315701), (2994, 27397, 317489)]
private def mKeys0 : List Nat := [1, 2, 3, 4, 6, 7, 13, 14, 23, 24, 29, 30, 40, 59, 63, 65]
private def mKeys1 : List Nat := [71, 74, 90, 103, 106, 110, 112, 117, 122, 128, 132, 187, 188, 193, 207]
private def mKeys2 : List Nat := [248, 257, 258, 267, 271, 281, 285, 292, 296, 299, 300, 303, 304, 311, 317, 325]
private def mKeys3 : List Nat := [340, 343, 344, 354, 356, 360, 368, 382, 389, 395, 402, 405, 406, 408, 410, 432]
private def mKeys4 : List Nat := [433, 439, 441, 463, 469, 473, 494, 500, 505, 507, 511, 513, 522, 526, 529, 542]
private def mKeys5 : List Nat := [560, 561, 562, 569, 572, 577, 584, 603, 605, 618, 619, 625, 644, 645]
private def mKeys6 : List Nat := [654, 670, 671, 673, 675, 682, 683, 691, 694, 695, 711, 742]
private def mKeys7 : List Nat := [763, 781, 784, 791, 797, 811, 812, 822, 837]
private def mKeys8 : List Nat := [856, 857, 859, 865, 868, 879, 887, 899, 908, 909, 915, 933]
private def mKeys9 : List Nat := [938, 945, 949, 978, 984, 987, 992, 1006, 1011, 1016, 1022]
private def mKeys10 : List Nat := [1030, 1031, 1036, 1056, 1060, 1065, 1069, 1071, 1074, 1092, 1109]
private def mKeys11 : List Nat := [1129, 1152, 1153, 1155, 1165, 1177, 1188, 1207]
private def mKeys12 : List Nat := [1224, 1225, 1226, 1228, 1229, 1230, 1258]
private def mKeys13 : List Nat := [1302, 1306, 1307, 1310, 1311, 1318, 1328, 1331, 1333]
private def mKeys14 : List Nat := [1348, 1358, 1363, 1364, 1366, 1375, 1378, 1380, 1384, 1400, 1402, 1408, 1410, 1416]
private def mKeys15 : List Nat := [1422, 1445, 1446, 1448, 1450, 1452, 1465, 1466, 1472, 1480, 1505]
private def mKeys16 : List Nat := [1514, 1530, 1545, 1546, 1556, 1565]
private def mKeys17 : List Nat := [1597, 1599, 1613, 1620, 1622, 1625, 1626, 1629, 1632, 1636]
private def mKeys18 : List Nat := [1666, 1671, 1679, 1690]
private def mKeys19 : List Nat := [1725, 1729, 1735, 1736, 1758, 1775, 1776]
private def mKeys20 : List Nat := [1779, 1821, 1825, 1844, 1857, 1860, 1863, 1865]
private def mKeys21 : List Nat := [1867, 1910, 1912, 1935, 1940]
private def mKeys22 : List Nat := [1949, 1951, 1953, 1969, 1972, 1989, 1998]
private def mKeys23 : List Nat := [2038, 2040, 2069, 2074, 2078, 2082]
private def mKeys24 : List Nat := [2091, 2092, 2095, 2109, 2115, 2122, 2123, 2136, 2142, 2155]
private def mKeys25 : List Nat := [2167, 2180, 2189, 2191, 2196, 2219]
private def mKeys26 : List Nat := [2240, 2286, 2297, 2302]
private def mKeys27 : List Nat := [2304, 2308, 2316, 2346, 2378]
private def mKeys28 : List Nat := [2387, 2400, 2412, 2440, 2456]
private def mKeys29 : List Nat := [2465, 2471, 2476, 2477, 2478, 2498, 2507, 2529]
private def mKeys30 : List Nat := [2540, 2545, 2551, 2567, 2570, 2572, 2573, 2580, 2587]
private def mKeys31 : List Nat := [2616, 2618, 2621, 2622, 2632, 2637, 2650, 2657]
private def mKeys32 : List Nat := [2699, 2701, 2710, 2725, 2727]
private def mKeys33 : List Nat := [2733, 2745, 2751, 2753, 2764, 2772, 2774, 2776, 2793, 2794, 2795, 2800]
private def mKeys34 : List Nat := [2811, 2838, 2863, 2869]
private def mKeys35 : List Nat := [2878, 2906, 2912, 2913, 2925, 2935, 2940]
private def mKeys36 : List Nat := [2954, 2956, 2967, 2979, 2983, 2994]
private theorem mChk_0_ok : checkMList 0 0 0 0 mChunk0 313 64 2081 312 = true := rfl
private theorem mChk_1_ok : checkMList 313 64 2081 312 mChunk1 1279 206 10457 1278 = true := rfl
private theorem mChk_2_ok : checkMList 1279 206 10457 1278 mChunk2 2153 324 18917 2152 = true := rfl
private theorem mChk_3_ok : checkMList 2153 324 18917 2152 mChunk3 3011 431 27581 3010 = true := rfl
private theorem mChk_4_ok : checkMList 3011 431 27581 3010 mChunk4 3917 541 36929 3916 = true := rfl
private theorem mChk_5_ok : checkMList 3917 541 36929 3916 mChunk5 4793 644 46349 4792 = true := rfl
private theorem mChk_6_ok : checkMList 4793 644 46349 4792 mChunk6 5647 741 55661 5646 = true := rfl
private theorem mChk_7_ok : checkMList 5647 741 55661 5646 mChunk7 6449 836 64451 6448 = true := rfl
private theorem mChk_8_ok : checkMList 6449 836 64451 6448 mChunk8 7321 932 74201 7320 = true := rfl
private theorem mChk_9_ok : checkMList 7321 932 74201 7320 mChunk9 8123 1021 83219 8122 = true := rfl
private theorem mChk_10_ok : checkMList 8123 1021 83219 8122 mChunk10 8923 1108 92381 8922 = true := rfl
private theorem mChk_11_ok : checkMList 8923 1108 92381 8922 mChunk11 9787 1206 102197 9786 = true := rfl
private theorem mChk_12_ok : checkMList 9787 1206 102197 9786 mChunk12 10259 1257 107837 10258 = true := rfl
private theorem mChk_13_ok : checkMList 10259 1257 107837 10258 mChunk13 10979 1332 116189 10978 = true := rfl
private theorem mChk_14_ok : checkMList 10979 1332 116189 10978 mChunk14 11813 1415 125927 11812 = true := rfl
private theorem mChk_15_ok : checkMList 11813 1415 125927 11812 mChunk15 12601 1504 135281 12600 = true := rfl
private theorem mChk_16_ok : checkMList 12601 1504 135281 12600 mChunk16 13159 1564 141707 13158 = true := rfl
private theorem mChk_17_ok : checkMList 13159 1564 141707 13158 mChunk17 13841 1635 149909 13840 = true := rfl
private theorem mChk_18_ok : checkMList 13841 1635 149909 13840 mChunk18 14419 1689 156797 14418 = true := rfl
private theorem mChk_19_ok : checkMList 14419 1689 156797 14418 mChunk19 15217 1775 166601 15216 = true := rfl
private theorem mChk_20_ok : checkMList 15217 1775 166601 15216 mChunk20 16033 1864 176417 16032 = true := rfl
private theorem mChk_21_ok : checkMList 16033 1864 176417 16032 mChunk21 16811 1939 185747 16810 = true := rfl
private theorem mChk_22_ok : checkMList 16811 1939 185747 16810 mChunk22 17383 1997 192629 17382 = true := rfl
private theorem mChk_23_ok : checkMList 17383 1997 192629 17382 mChunk23 18169 2081 202289 18168 = true := rfl
private theorem mChk_24_ok : checkMList 18169 2081 202289 18168 mChunk24 18947 2154 211661 18946 = true := rfl
private theorem mChk_25_ok : checkMList 18947 2154 211661 18946 mChunk25 19559 2218 219407 19558 = true := rfl
private theorem mChk_26_ok : checkMList 19559 2218 219407 19558 mChunk26 20369 2301 229247 20368 = true := rfl
private theorem mChk_27_ok : checkMList 20369 2301 229247 20368 mChunk27 21157 2377 239231 21156 = true := rfl
private theorem mChk_28_ok : checkMList 21157 2377 239231 21156 mChunk28 21893 2455 248177 21892 = true := rfl
private theorem mChk_29_ok : checkMList 21893 2455 248177 21892 mChunk29 22639 2528 257501 22638 = true := rfl
private theorem mChk_30_ok : checkMList 22639 2528 257501 22638 mChunk30 23189 2586 264527 23188 = true := rfl
private theorem mChk_31_ok : checkMList 23189 2586 264527 23188 mChunk31 23887 2656 272999 23886 = true := rfl
private theorem mChk_32_ok : checkMList 23887 2656 272999 23886 mChunk32 24611 2726 282089 24610 = true := rfl
private theorem mChk_33_ok : checkMList 24611 2726 282089 24610 mChunk33 25391 2799 292079 25390 = true := rfl
private theorem mChk_34_ok : checkMList 25391 2799 292079 25390 mChunk34 26107 2868 301331 26106 = true := rfl
private theorem mChk_35_ok : checkMList 26107 2868 301331 26106 mChunk35 26801 2939 310019 26800 = true := rfl
private theorem mChk_36_ok : checkMList 26801 2939 310019 26800 mChunk36 27397 2993 317489 27396 = true := rfl
private theorem mKeys0_eq : mChunk0.map Prod.fst = mKeys0 := rfl
private theorem mKeys1_eq : mChunk1.map Prod.fst = mKeys1 := rfl
private theorem mKeys2_eq : mChunk2.map Prod.fst = mKeys2 := rfl
private theorem mKeys3_eq : mChunk3.map Prod.fst = mKeys3 := rfl
private theorem mKeys4_eq : mChunk4.map Prod.fst = mKeys4 := rfl
private theorem mKeys5_eq : mChunk5.map Prod.fst = mKeys5 := rfl
private theorem mKeys6_eq : mChunk6.map Prod.fst = mKeys6 := rfl
private theorem mKeys7_eq : mChunk7.map Prod.fst = mKeys7 := rfl
private theorem mKeys8_eq : mChunk8.map Prod.fst = mKeys8 := rfl
private theorem mKeys9_eq : mChunk9.map Prod.fst = mKeys9 := rfl
private theorem mKeys10_eq : mChunk10.map Prod.fst = mKeys10 := rfl
private theorem mKeys11_eq : mChunk11.map Prod.fst = mKeys11 := rfl
private theorem mKeys12_eq : mChunk12.map Prod.fst = mKeys12 := rfl
private theorem mKeys13_eq : mChunk13.map Prod.fst = mKeys13 := rfl
private theorem mKeys14_eq : mChunk14.map Prod.fst = mKeys14 := rfl
private theorem mKeys15_eq : mChunk15.map Prod.fst = mKeys15 := rfl
private theorem mKeys16_eq : mChunk16.map Prod.fst = mKeys16 := rfl
private theorem mKeys17_eq : mChunk17.map Prod.fst = mKeys17 := rfl
private theorem mKeys18_eq : mChunk18.map Prod.fst = mKeys18 := rfl
private theorem mKeys19_eq : mChunk19.map Prod.fst = mKeys19 := rfl
private theorem mKeys20_eq : mChunk20.map Prod.fst = mKeys20 := rfl
private theorem mKeys21_eq : mChunk21.map Prod.fst = mKeys21 := rfl
private theorem mKeys22_eq : mChunk22.map Prod.fst = mKeys22 := rfl
private theorem mKeys23_eq : mChunk23.map Prod.fst = mKeys23 := rfl
private theorem mKeys24_eq : mChunk24.map Prod.fst = mKeys24 := rfl
private theorem mKeys25_eq : mChunk25.map Prod.fst = mKeys25 := rfl
private theorem mKeys26_eq : mChunk26.map Prod.fst = mKeys26 := rfl
private theorem mKeys27_eq : mChunk27.map Prod.fst = mKeys27 := rfl
private theorem mKeys28_eq : mChunk28.map Prod.fst = mKeys28 := rfl
private theorem mKeys29_eq : mChunk29.map Prod.fst = mKeys29 := rfl
private theorem mKeys30_eq : mChunk30.map Prod.fst = mKeys30 := rfl
private theorem mKeys31_eq : mChunk31.map Prod.fst = mKeys31 := rfl
private theorem mKeys32_eq : mChunk32.map Prod.fst = mKeys32 := rfl
private theorem mKeys33_eq : mChunk33.map Prod.fst = mKeys33 := rfl
private theorem mKeys34_eq : mChunk34.map Prod.fst = mKeys34 := rfl
private theorem mKeys35_eq : mChunk35.map Prod.fst = mKeys35 := rfl
private theorem mKeys36_eq : mChunk36.map Prod.fst = mKeys36 := rfl

private def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if Nat.beq x y then true else memNat x ys

private lemma memNat_sound (x : Nat) (ys : List Nat) (h : memNat x ys = true) : x ∈ ys := by
  induction ys with
  | nil => simp [memNat] at h
  | cons y tl ih =>
    unfold memNat at h
    split at h
    · rename_i heq; rw [(nat_beq_true x y).mp heq]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (ih h)

private def isGoodK (k : Nat) : Bool :=
  if memNat k kKeys0 then true else if memNat k kKeys1 then true else memNat k kKeys2

private lemma isGoodK_sound (k : Nat) (h : isGoodK k = true) : (prime k + 2).Prime := by
  obtain ⟨hk1, hkg0⟩ := checkKList_sound 0 0 269 56 kChunk0 rfl kChk_0_ok
  obtain ⟨hk2, hkg1⟩ := checkKList_sound 269 56 1019 170 kChunk1 hk1 kChk_1_ok
  obtain ⟨_, hkg2⟩ := checkKList_sound 1019 170 3359 472 kChunk2 hk2 kChk_2_ok
  unfold isGoodK at h
  split at h
  · rename_i h0
    have hm := memNat_sound k kKeys0 h0
    rw [← kKeys0_eq, List.mem_map] at hm
    rcases hm with ⟨⟨k', pk⟩, hmem, rfl⟩
    exact (hkg0 k' pk hmem).2
  · split at h
    · rename_i _ h1
      have hm := memNat_sound k kKeys1 h1
      rw [← kKeys1_eq, List.mem_map] at hm
      rcases hm with ⟨⟨k', pk⟩, hmem, rfl⟩
      exact (hkg1 k' pk hmem).2
    · have hm := memNat_sound k kKeys2 h
      rw [← kKeys2_eq, List.mem_map] at hm
      rcases hm with ⟨⟨k', pk⟩, hmem, rfl⟩
      exact (hkg2 k' pk hmem).2

private inductive MTree
  | leaf (mx : Nat) (ks : List Nat)
  | node (lmax : Nat) (l r : MTree)

private def MTree.mem (x : Nat) : MTree → Bool
  | MTree.leaf _ ks => memNat x ks
  | MTree.node lmax l r => if Nat.ble x lmax then l.mem x else r.mem x

private def MTree.Valid : MTree → Prop
  | MTree.leaf _ ks => ∀ m ∈ ks, (prime (prime m) + 2).Prime
  | MTree.node _ l r => l.Valid ∧ r.Valid

private lemma MTree.mem_sound (t : MTree) (hv : t.Valid) (x : Nat) (h : t.mem x = true) :
    (prime (prime x) + 2).Prime := by
  induction t with
  | leaf mx ks => exact hv x (memNat_sound x ks h)
  | node lmax l r ihl ihr =>
    unfold MTree.mem at h
    split at h
    · exact ihl hv.1 h
    · exact ihr hv.2 h

private def mTree : MTree := MTree.node 1636 (MTree.node 933 (MTree.node 432 (MTree.node 207 (MTree.node 65 (MTree.leaf 65 mKeys0) (MTree.leaf 207 mKeys1)) (MTree.node 325 (MTree.leaf 325 mKeys2) (MTree.leaf 432 mKeys3))) (MTree.node 645 (MTree.node 542 (MTree.leaf 542 mKeys4) (MTree.leaf 645 mKeys5)) (MTree.node 742 (MTree.leaf 742 mKeys6) (MTree.node 837 (MTree.leaf 837 mKeys7) (MTree.leaf 933 mKeys8))))) (MTree.node 1258 (MTree.node 1109 (MTree.node 1022 (MTree.leaf 1022 mKeys9) (MTree.leaf 1109 mKeys10)) (MTree.node 1207 (MTree.leaf 1207 mKeys11) (MTree.leaf 1258 mKeys12))) (MTree.node 1416 (MTree.node 1333 (MTree.leaf 1333 mKeys13) (MTree.leaf 1416 mKeys14)) (MTree.node 1505 (MTree.leaf 1505 mKeys15) (MTree.node 1565 (MTree.leaf 1565 mKeys16) (MTree.leaf 1636 mKeys17)))))) (MTree.node 2302 (MTree.node 1940 (MTree.node 1776 (MTree.node 1690 (MTree.leaf 1690 mKeys18) (MTree.leaf 1776 mKeys19)) (MTree.node 1865 (MTree.leaf 1865 mKeys20) (MTree.leaf 1940 mKeys21))) (MTree.node 2082 (MTree.node 1998 (MTree.leaf 1998 mKeys22) (MTree.leaf 2082 mKeys23)) (MTree.node 2155 (MTree.leaf 2155 mKeys24) (MTree.node 2219 (MTree.leaf 2219 mKeys25) (MTree.leaf 2302 mKeys26))))) (MTree.node 2657 (MTree.node 2456 (MTree.node 2378 (MTree.leaf 2378 mKeys27) (MTree.leaf 2456 mKeys28)) (MTree.node 2529 (MTree.leaf 2529 mKeys29) (MTree.node 2587 (MTree.leaf 2587 mKeys30) (MTree.leaf 2657 mKeys31)))) (MTree.node 2800 (MTree.node 2727 (MTree.leaf 2727 mKeys32) (MTree.leaf 2800 mKeys33)) (MTree.node 2869 (MTree.leaf 2869 mKeys34) (MTree.node 2940 (MTree.leaf 2940 mKeys35) (MTree.leaf 2994 mKeys36))))))

private lemma mTree_valid : mTree.Valid := by
  obtain ⟨hmQ1, hmS1, hmg0⟩ := checkMList_sound 0 0 0 0 313 64 2081 312 mChunk0 rfl rfl mChk_0_ok
  obtain ⟨hmQ2, hmS2, hmg1⟩ := checkMList_sound 313 64 2081 312 1279 206 10457 1278 mChunk1 hmQ1 hmS1 mChk_1_ok
  obtain ⟨hmQ3, hmS3, hmg2⟩ := checkMList_sound 1279 206 10457 1278 2153 324 18917 2152 mChunk2 hmQ2 hmS2 mChk_2_ok
  obtain ⟨hmQ4, hmS4, hmg3⟩ := checkMList_sound 2153 324 18917 2152 3011 431 27581 3010 mChunk3 hmQ3 hmS3 mChk_3_ok
  obtain ⟨hmQ5, hmS5, hmg4⟩ := checkMList_sound 3011 431 27581 3010 3917 541 36929 3916 mChunk4 hmQ4 hmS4 mChk_4_ok
  obtain ⟨hmQ6, hmS6, hmg5⟩ := checkMList_sound 3917 541 36929 3916 4793 644 46349 4792 mChunk5 hmQ5 hmS5 mChk_5_ok
  obtain ⟨hmQ7, hmS7, hmg6⟩ := checkMList_sound 4793 644 46349 4792 5647 741 55661 5646 mChunk6 hmQ6 hmS6 mChk_6_ok
  obtain ⟨hmQ8, hmS8, hmg7⟩ := checkMList_sound 5647 741 55661 5646 6449 836 64451 6448 mChunk7 hmQ7 hmS7 mChk_7_ok
  obtain ⟨hmQ9, hmS9, hmg8⟩ := checkMList_sound 6449 836 64451 6448 7321 932 74201 7320 mChunk8 hmQ8 hmS8 mChk_8_ok
  obtain ⟨hmQ10, hmS10, hmg9⟩ := checkMList_sound 7321 932 74201 7320 8123 1021 83219 8122 mChunk9 hmQ9 hmS9 mChk_9_ok
  obtain ⟨hmQ11, hmS11, hmg10⟩ := checkMList_sound 8123 1021 83219 8122 8923 1108 92381 8922 mChunk10 hmQ10 hmS10 mChk_10_ok
  obtain ⟨hmQ12, hmS12, hmg11⟩ := checkMList_sound 8923 1108 92381 8922 9787 1206 102197 9786 mChunk11 hmQ11 hmS11 mChk_11_ok
  obtain ⟨hmQ13, hmS13, hmg12⟩ := checkMList_sound 9787 1206 102197 9786 10259 1257 107837 10258 mChunk12 hmQ12 hmS12 mChk_12_ok
  obtain ⟨hmQ14, hmS14, hmg13⟩ := checkMList_sound 10259 1257 107837 10258 10979 1332 116189 10978 mChunk13 hmQ13 hmS13 mChk_13_ok
  obtain ⟨hmQ15, hmS15, hmg14⟩ := checkMList_sound 10979 1332 116189 10978 11813 1415 125927 11812 mChunk14 hmQ14 hmS14 mChk_14_ok
  obtain ⟨hmQ16, hmS16, hmg15⟩ := checkMList_sound 11813 1415 125927 11812 12601 1504 135281 12600 mChunk15 hmQ15 hmS15 mChk_15_ok
  obtain ⟨hmQ17, hmS17, hmg16⟩ := checkMList_sound 12601 1504 135281 12600 13159 1564 141707 13158 mChunk16 hmQ16 hmS16 mChk_16_ok
  obtain ⟨hmQ18, hmS18, hmg17⟩ := checkMList_sound 13159 1564 141707 13158 13841 1635 149909 13840 mChunk17 hmQ17 hmS17 mChk_17_ok
  obtain ⟨hmQ19, hmS19, hmg18⟩ := checkMList_sound 13841 1635 149909 13840 14419 1689 156797 14418 mChunk18 hmQ18 hmS18 mChk_18_ok
  obtain ⟨hmQ20, hmS20, hmg19⟩ := checkMList_sound 14419 1689 156797 14418 15217 1775 166601 15216 mChunk19 hmQ19 hmS19 mChk_19_ok
  obtain ⟨hmQ21, hmS21, hmg20⟩ := checkMList_sound 15217 1775 166601 15216 16033 1864 176417 16032 mChunk20 hmQ20 hmS20 mChk_20_ok
  obtain ⟨hmQ22, hmS22, hmg21⟩ := checkMList_sound 16033 1864 176417 16032 16811 1939 185747 16810 mChunk21 hmQ21 hmS21 mChk_21_ok
  obtain ⟨hmQ23, hmS23, hmg22⟩ := checkMList_sound 16811 1939 185747 16810 17383 1997 192629 17382 mChunk22 hmQ22 hmS22 mChk_22_ok
  obtain ⟨hmQ24, hmS24, hmg23⟩ := checkMList_sound 17383 1997 192629 17382 18169 2081 202289 18168 mChunk23 hmQ23 hmS23 mChk_23_ok
  obtain ⟨hmQ25, hmS25, hmg24⟩ := checkMList_sound 18169 2081 202289 18168 18947 2154 211661 18946 mChunk24 hmQ24 hmS24 mChk_24_ok
  obtain ⟨hmQ26, hmS26, hmg25⟩ := checkMList_sound 18947 2154 211661 18946 19559 2218 219407 19558 mChunk25 hmQ25 hmS25 mChk_25_ok
  obtain ⟨hmQ27, hmS27, hmg26⟩ := checkMList_sound 19559 2218 219407 19558 20369 2301 229247 20368 mChunk26 hmQ26 hmS26 mChk_26_ok
  obtain ⟨hmQ28, hmS28, hmg27⟩ := checkMList_sound 20369 2301 229247 20368 21157 2377 239231 21156 mChunk27 hmQ27 hmS27 mChk_27_ok
  obtain ⟨hmQ29, hmS29, hmg28⟩ := checkMList_sound 21157 2377 239231 21156 21893 2455 248177 21892 mChunk28 hmQ28 hmS28 mChk_28_ok
  obtain ⟨hmQ30, hmS30, hmg29⟩ := checkMList_sound 21893 2455 248177 21892 22639 2528 257501 22638 mChunk29 hmQ29 hmS29 mChk_29_ok
  obtain ⟨hmQ31, hmS31, hmg30⟩ := checkMList_sound 22639 2528 257501 22638 23189 2586 264527 23188 mChunk30 hmQ30 hmS30 mChk_30_ok
  obtain ⟨hmQ32, hmS32, hmg31⟩ := checkMList_sound 23189 2586 264527 23188 23887 2656 272999 23886 mChunk31 hmQ31 hmS31 mChk_31_ok
  obtain ⟨hmQ33, hmS33, hmg32⟩ := checkMList_sound 23887 2656 272999 23886 24611 2726 282089 24610 mChunk32 hmQ32 hmS32 mChk_32_ok
  obtain ⟨hmQ34, hmS34, hmg33⟩ := checkMList_sound 24611 2726 282089 24610 25391 2799 292079 25390 mChunk33 hmQ33 hmS33 mChk_33_ok
  obtain ⟨hmQ35, hmS35, hmg34⟩ := checkMList_sound 25391 2799 292079 25390 26107 2868 301331 26106 mChunk34 hmQ34 hmS34 mChk_34_ok
  obtain ⟨hmQ36, hmS36, hmg35⟩ := checkMList_sound 26107 2868 301331 26106 26801 2939 310019 26800 mChunk35 hmQ35 hmS35 mChk_35_ok
  obtain ⟨hmQ37, hmS37, hmg36⟩ := checkMList_sound 26801 2939 310019 26800 27397 2993 317489 27396 mChunk36 hmQ36 hmS36 mChk_36_ok
  exact ⟨⟨⟨⟨⟨fun m hm => by rw [← mKeys0_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg0 m' q s hmem, fun m hm => by rw [← mKeys1_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg1 m' q s hmem⟩, ⟨fun m hm => by rw [← mKeys2_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg2 m' q s hmem, fun m hm => by rw [← mKeys3_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg3 m' q s hmem⟩⟩, ⟨⟨fun m hm => by rw [← mKeys4_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg4 m' q s hmem, fun m hm => by rw [← mKeys5_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg5 m' q s hmem⟩, ⟨fun m hm => by rw [← mKeys6_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg6 m' q s hmem, ⟨fun m hm => by rw [← mKeys7_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg7 m' q s hmem, fun m hm => by rw [← mKeys8_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg8 m' q s hmem⟩⟩⟩⟩, ⟨⟨⟨fun m hm => by rw [← mKeys9_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg9 m' q s hmem, fun m hm => by rw [← mKeys10_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg10 m' q s hmem⟩, ⟨fun m hm => by rw [← mKeys11_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg11 m' q s hmem, fun m hm => by rw [← mKeys12_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg12 m' q s hmem⟩⟩, ⟨⟨fun m hm => by rw [← mKeys13_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg13 m' q s hmem, fun m hm => by rw [← mKeys14_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg14 m' q s hmem⟩, ⟨fun m hm => by rw [← mKeys15_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg15 m' q s hmem, ⟨fun m hm => by rw [← mKeys16_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg16 m' q s hmem, fun m hm => by rw [← mKeys17_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg17 m' q s hmem⟩⟩⟩⟩⟩, ⟨⟨⟨⟨fun m hm => by rw [← mKeys18_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg18 m' q s hmem, fun m hm => by rw [← mKeys19_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg19 m' q s hmem⟩, ⟨fun m hm => by rw [← mKeys20_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg20 m' q s hmem, fun m hm => by rw [← mKeys21_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg21 m' q s hmem⟩⟩, ⟨⟨fun m hm => by rw [← mKeys22_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg22 m' q s hmem, fun m hm => by rw [← mKeys23_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg23 m' q s hmem⟩, ⟨fun m hm => by rw [← mKeys24_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg24 m' q s hmem, ⟨fun m hm => by rw [← mKeys25_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg25 m' q s hmem, fun m hm => by rw [← mKeys26_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg26 m' q s hmem⟩⟩⟩⟩, ⟨⟨⟨fun m hm => by rw [← mKeys27_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg27 m' q s hmem, fun m hm => by rw [← mKeys28_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg28 m' q s hmem⟩, ⟨fun m hm => by rw [← mKeys29_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg29 m' q s hmem, ⟨fun m hm => by rw [← mKeys30_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg30 m' q s hmem, fun m hm => by rw [← mKeys31_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg31 m' q s hmem⟩⟩⟩, ⟨⟨fun m hm => by rw [← mKeys32_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg32 m' q s hmem, fun m hm => by rw [← mKeys33_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg33 m' q s hmem⟩, ⟨fun m hm => by rw [← mKeys34_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg34 m' q s hmem, ⟨fun m hm => by rw [← mKeys35_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg35 m' q s hmem, fun m hm => by rw [← mKeys36_eq, List.mem_map] at hm; rcases hm with ⟨⟨m', q, s⟩, hmem, rfl⟩; exact hmg36 m' q s hmem⟩⟩⟩⟩⟩⟩

private def checkRow (n k j : Nat) : Bool :=
  if Nat.ble 1 k then
    if Nat.ble (Nat.add k 1) n then
      if isGoodK k then
        if mTree.mem (Nat.sub n k) then
          if Nat.ble (Nat.pow 2 j) (Nat.mul 3 n) then
            let lhs := Nat.mul (Nat.mul 10000 k) k
            let t69 := Nat.mul 69 j
            let rhs := Nat.mul (Nat.mul (Nat.mul 4 n) t69) t69
            Nat.ble (Nat.add lhs 1) rhs
          else false
        else false
      else false
    else false
  else false

private def checkRowSlice (n : Nat) : List (Nat × Nat) → Bool
  | [] => true
  | (k, j) :: rest => if checkRow n k j then checkRowSlice (Nat.add n 1) rest else false

private lemma checkRowSlice_sound (n0 : Nat) (ws : List (Nat × Nat)) (h : checkRowSlice n0 ws = true) :
    ∀ n, n0 ≤ n → n < n0 + ws.length → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) := by
  induction ws generalizing n0 with
  | nil => intro n h1 h2; simp at h2; omega
  | cons hd tl ih =>
    rcases hd with ⟨k, j⟩
    intro n h1 h2
    unfold checkRowSlice at h
    split at h
    · rename_i hrow
      by_cases hnn : n = n0
      · subst hnn
        unfold checkRow at hrow
        obtain ⟨hk1, hrow⟩ := bool_if_eq_true hrow
        obtain ⟨hkn, hrow⟩ := bool_if_eq_true hrow
        obtain ⟨hgk, hrow⟩ := bool_if_eq_true hrow
        obtain ⟨hgm, hrow⟩ := bool_if_eq_true hrow
        obtain ⟨hpow, hrow⟩ := bool_if_eq_true hrow
        have hk1' : 0 < k := (nat_ble_true 1 k).mp hk1
        have hkn' : k < n := by have := (nat_ble_true _ n).mp hkn; simp only [nat_add_eq] at this; omega
        have hpk : (prime k + 2).Prime := isGoodK_sound k hgk
        have hpm : (prime (prime (n - k)) + 2).Prime :=
          mTree.mem_sound mTree_valid (n - k) (by simpa [nat_sub_eq] using hgm)
        have hpow' : 2 ^ j ≤ 3 * n := by simpa [nat_pow_eq, nat_mul_eq] using (nat_ble_true _ _).mp hpow
        have hsq' : 10000 * k * k < 4 * n * (69 * j) * (69 * j) := by
          have := (nat_ble_true _ _).mp hrow
          simp only [nat_add_eq, nat_mul_eq] at this
          omega
        exact bound_of_witness n k j (by omega) hk1' hkn' hpk hpm hpow' hsq'
      · exact ih (n0 + 1) (by simpa [nat_add_eq] using h) n (by omega) (by simp at h2; omega)
    · exact absurd h Bool.false_ne_true

/-! ### Certified witness slices (100 slices covering `n = 3..3000`) -/

private theorem slice_0 : ∀ n, 3 ≤ n → n < 33 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 3 [(2, 3), (2, 3), (2, 3), (2, 4), (3, 4), (2, 4), (2, 4), (3, 4), (5, 5), (5, 5), (7, 5), (7, 5), (2, 5), (2, 5), (3, 5), (5, 5), (5, 5), (7, 5), (7, 5), (20, 6), (10, 6), (10, 6), (2, 6), (2, 6), (3, 6), (5, 6), (5, 6), (7, 6), (2, 6), (2, 6)] rfl

private theorem slice_1 : ∀ n, 33 ≤ n → n < 63 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 33 [(3, 6), (5, 6), (5, 6), (7, 6), (7, 6), (35, 6), (10, 6), (10, 6), (17, 6), (2, 6), (3, 7), (20, 7), (5, 7), (17, 7), (7, 7), (35, 7), (20, 7), (10, 7), (28, 7), (28, 7), (13, 7), (41, 7), (26, 7), (26, 7), (17, 7), (28, 7), (35, 7), (20, 7), (2, 7), (3, 7)] rfl

private theorem slice_2 : ∀ n, 63 ≤ n → n < 93 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 63 [(33, 7), (5, 7), (2, 7), (3, 7), (2, 7), (3, 7), (10, 7), (5, 7), (41, 7), (7, 7), (2, 7), (3, 7), (10, 7), (2, 7), (3, 7), (7, 7), (5, 7), (17, 7), (7, 7), (17, 7), (20, 7), (10, 7), (20, 7), (57, 8), (13, 8), (17, 8), (26, 8), (60, 8), (17, 8), (2, 8)] rfl

private theorem slice_3 : ∀ n, 93 ≤ n → n < 123 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 93 [(3, 8), (20, 8), (5, 8), (33, 8), (7, 8), (33, 8), (28, 8), (10, 8), (98, 8), (28, 8), (13, 8), (33, 8), (2, 8), (3, 8), (17, 8), (2, 8), (3, 8), (7, 8), (5, 8), (2, 8), (3, 8), (2, 8), (3, 8), (10, 8), (5, 8), (28, 8), (2, 8), (3, 8), (81, 8), (5, 8)] rfl

private theorem slice_4 : ∀ n, 123 ≤ n → n < 153 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 123 [(13, 8), (2, 8), (3, 8), (20, 8), (5, 8), (57, 8), (7, 8), (2, 8), (3, 8), (10, 8), (5, 8), (2, 8), (3, 8), (26, 8), (5, 8), (10, 8), (7, 8), (28, 8), (13, 8), (10, 8), (26, 8), (41, 8), (13, 8), (43, 8), (35, 8), (20, 8), (17, 8), (28, 8), (41, 8), (20, 8)] rfl

private theorem slice_5 : ∀ n, 153 ≤ n → n < 183 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 153 [(41, 8), (26, 8), (33, 8), (28, 8), (35, 8), (26, 8), (49, 8), (28, 8), (33, 8), (45, 8), (35, 8), (52, 8), (33, 8), (49, 8), (35, 8), (109, 8), (41, 8), (60, 8), (43, 9), (60, 9), (41, 9), (52, 9), (43, 9), (64, 9), (45, 9), (104, 9), (57, 9), (52, 9), (49, 9), (60, 9)] rfl

private theorem slice_6 : ∀ n, 183 ≤ n → n < 213 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 183 [(109, 9), (52, 9), (57, 9), (64, 9), (81, 9), (60, 9), (2, 9), (2, 9), (3, 9), (5, 9), (5, 9), (7, 9), (2, 9), (3, 9), (10, 9), (5, 9), (89, 9), (7, 9), (13, 9), (173, 9), (10, 9), (17, 9), (17, 9), (13, 9), (20, 9), (20, 9), (2, 9), (3, 9), (83, 9), (5, 9)] rfl

private theorem slice_7 : ∀ n, 213 ≤ n → n < 243 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 213 [(20, 9), (7, 9), (28, 9), (28, 9), (10, 9), (144, 9), (26, 9), (13, 9), (28, 9), (35, 9), (35, 9), (17, 9), (113, 9), (33, 9), (20, 9), (35, 9), (41, 9), (43, 9), (43, 9), (45, 9), (26, 9), (41, 9), (28, 9), (43, 9), (49, 9), (45, 9), (52, 9), (33, 9), (109, 9), (35, 9)] rfl

private theorem slice_8 : ∀ n, 243 ≤ n → n < 273 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 243 [(140, 9), (57, 9), (52, 9), (140, 9), (60, 9), (41, 9), (178, 9), (2, 9), (3, 9), (45, 9), (5, 9), (142, 9), (7, 9), (49, 9), (64, 9), (10, 9), (2, 9), (2, 9), (3, 9), (5, 9), (5, 9), (7, 9), (7, 9), (144, 9), (10, 9), (10, 9), (2, 9), (3, 9), (13, 9), (5, 9)] rfl

private theorem slice_9 : ∀ n, 273 ≤ n → n < 303 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 273 [(2, 9), (3, 9), (17, 9), (5, 9), (10, 9), (7, 9), (173, 9), (13, 9), (10, 9), (89, 9), (2, 9), (3, 9), (28, 9), (5, 9), (2, 9), (3, 9), (41, 9), (5, 9), (10, 9), (7, 9), (26, 9), (2, 9), (3, 9), (89, 9), (5, 9), (2, 9), (3, 9), (33, 9), (2, 9), (2, 9)] rfl

private theorem slice_10 : ∀ n, 303 ≤ n → n < 333 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 303 [(3, 9), (5, 9), (2, 9), (2, 9), (3, 9), (5, 9), (5, 9), (7, 9), (7, 9), (13, 9), (2, 9), (3, 9), (57, 9), (5, 9), (13, 9), (7, 9), (2, 9), (3, 9), (10, 9), (5, 9), (20, 9), (7, 9), (26, 9), (26, 9), (2, 9), (3, 9), (26, 9), (5, 9), (20, 9), (7, 9)] rfl

private theorem slice_11 : ∀ n, 333 ≤ n → n < 363 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 333 [(33, 9), (17, 9), (10, 9), (33, 9), (20, 9), (13, 9), (28, 9), (41, 9), (41, 9), (2, 10), (3, 10), (33, 10), (2, 10), (2, 10), (3, 10), (5, 10), (5, 10), (7, 10), (7, 10), (35, 10), (10, 10), (10, 10), (52, 10), (2, 10), (3, 10), (2, 10), (3, 10), (17, 10), (5, 10), (2, 10)] rfl

private theorem slice_12 : ∀ n, 363 ≤ n → n < 393 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 363 [(3, 10), (10, 10), (5, 10), (10, 10), (7, 10), (28, 10), (13, 10), (2, 10), (3, 10), (28, 10), (5, 10), (20, 10), (7, 10), (20, 10), (17, 10), (10, 10), (35, 10), (20, 10), (13, 10), (26, 10), (43, 10), (2, 10), (3, 10), (26, 10), (5, 10), (20, 10), (7, 10), (98, 10), (2, 10), (3, 10)] rfl

private theorem slice_13 : ∀ n, 393 ≤ n → n < 423 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 393 [(33, 10), (5, 10), (13, 10), (7, 10), (2, 10), (3, 10), (10, 10), (5, 10), (33, 10), (7, 10), (35, 10), (2, 10), (3, 10), (17, 10), (2, 10), (2, 10), (3, 10), (2, 10), (3, 10), (2, 10), (3, 10), (60, 10), (5, 10), (10, 10), (7, 10), (10, 10), (13, 10), (10, 10), (13, 10), (17, 10)] rfl

private theorem slice_14 : ∀ n, 423 ≤ n → n < 453 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 423 [(13, 10), (35, 10), (17, 10), (20, 10), (17, 10), (20, 10), (69, 10), (20, 10), (26, 10), (26, 10), (28, 10), (2, 10), (2, 10), (3, 10), (5, 10), (5, 10), (7, 10), (7, 10), (2, 10), (3, 10), (2, 10), (3, 10), (13, 10), (5, 10), (41, 10), (7, 10), (10, 10), (17, 10), (10, 10), (13, 10)] rfl

private theorem slice_15 : ∀ n, 453 ≤ n → n < 483 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 453 [(20, 10), (13, 10), (45, 10), (17, 10), (49, 10), (17, 10), (20, 10), (28, 10), (20, 10), (52, 10), (57, 10), (69, 10), (2, 10), (3, 10), (26, 10), (5, 10), (28, 10), (7, 10), (2, 10), (3, 10), (10, 10), (5, 10), (2, 10), (3, 10), (45, 10), (5, 10), (10, 10), (7, 10), (49, 10), (13, 10)] rfl

private theorem slice_16 : ∀ n, 483 ≤ n → n < 513 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 483 [(10, 10), (43, 10), (52, 10), (13, 10), (81, 10), (49, 10), (20, 10), (17, 10), (28, 10), (60, 10), (20, 10), (89, 10), (26, 10), (2, 10), (3, 10), (35, 10), (5, 10), (98, 10), (7, 10), (2, 10), (3, 10), (10, 10), (5, 10), (33, 10), (2, 10), (3, 10), (2, 10), (3, 10), (17, 10), (5, 10)] rfl

private theorem slice_17 : ∀ n, 513 ≤ n → n < 543 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 513 [(2, 10), (3, 10), (2, 10), (3, 10), (10, 10), (5, 10), (109, 10), (7, 10), (10, 10), (17, 10), (10, 10), (2, 10), (3, 10), (13, 10), (5, 10), (2, 10), (3, 10), (17, 10), (2, 10), (3, 10), (7, 10), (5, 10), (13, 10), (7, 10), (26, 10), (33, 10), (10, 10), (33, 10), (28, 10), (13, 10)] rfl

private theorem slice_18 : ∀ n, 543 ≤ n → n < 573 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 543 [(17, 10), (2, 10), (3, 10), (17, 10), (5, 10), (26, 10), (7, 10), (28, 10), (57, 10), (10, 10), (120, 10), (28, 10), (13, 10), (43, 10), (28, 10), (45, 10), (17, 10), (49, 10), (35, 10), (2, 10), (2, 10), (2, 10), (3, 10), (5, 10), (5, 10), (7, 10), (7, 10), (10, 10), (2, 10), (3, 10)] rfl

private theorem slice_19 : ∀ n, 573 ≤ n → n < 603 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 573 [(13, 10), (2, 10), (3, 10), (7, 10), (5, 10), (17, 10), (2, 10), (3, 10), (20, 10), (5, 10), (41, 10), (7, 10), (13, 10), (2, 10), (3, 10), (26, 10), (5, 10), (13, 10), (7, 10), (20, 10), (33, 10), (10, 10), (26, 10), (35, 10), (13, 10), (26, 10), (57, 10), (28, 10), (17, 10), (33, 10)] rfl

private theorem slice_20 : ∀ n, 603 ≤ n → n < 633 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 603 [(26, 10), (20, 10), (2, 10), (3, 10), (2, 10), (3, 10), (49, 10), (5, 10), (49, 10), (7, 10), (10, 10), (45, 10), (10, 10), (13, 10), (33, 10), (13, 10), (35, 10), (2, 10), (2, 10), (3, 10), (5, 10), (5, 10), (7, 10), (7, 10), (2, 10), (3, 10), (10, 10), (5, 10), (13, 10), (7, 10)] rfl

private theorem slice_21 : ∀ n, 633 ≤ n → n < 663 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 633 [(28, 10), (57, 10), (10, 10), (17, 10), (60, 10), (13, 10), (20, 10), (35, 10), (57, 10), (17, 10), (81, 10), (26, 10), (20, 10), (2, 10), (2, 10), (3, 10), (5, 10), (5, 10), (7, 10), (7, 10), (28, 10), (10, 10), (10, 10), (2, 10), (3, 10), (13, 10), (5, 10), (35, 10), (7, 10), (17, 10)] rfl

private theorem slice_22 : ∀ n, 663 ≤ n → n < 693 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 663 [(45, 10), (10, 10), (20, 10), (41, 10), (13, 10), (43, 10), (64, 10), (26, 10), (17, 10), (2, 10), (2, 10), (3, 10), (2, 10), (3, 10), (2, 10), (3, 10), (35, 10), (5, 10), (10, 10), (7, 10), (10, 11), (2, 11), (2, 11), (3, 11), (5, 11), (5, 11), (7, 11), (7, 11), (20, 11), (10, 11)] rfl

private theorem slice_23 : ∀ n, 693 ≤ n → n < 723 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 693 [(2, 11), (3, 11), (13, 11), (2, 11), (2, 11), (3, 11), (5, 11), (5, 11), (7, 11), (7, 11), (20, 11), (10, 11), (10, 11), (33, 11), (13, 11), (13, 11), (26, 11), (28, 11), (17, 11), (17, 11), (2, 11), (3, 11), (20, 11), (5, 11), (26, 11), (7, 11), (28, 11), (26, 11), (10, 11), (28, 11)] rfl

private theorem slice_24 : ∀ n, 723 ≤ n → n < 753 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 723 [(28, 11), (13, 11), (43, 11), (35, 11), (33, 11), (17, 11), (35, 11), (35, 11), (20, 11), (41, 11), (60, 11), (43, 11), (41, 11), (41, 11), (26, 11), (43, 11), (28, 11), (45, 11), (116, 11), (60, 11), (49, 11), (2, 11), (3, 11), (35, 11), (5, 11), (57, 11), (7, 11), (173, 11), (57, 11), (10, 11)] rfl

private theorem slice_25 : ∀ n, 753 ≤ n → n < 783 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 753 [(83, 11), (43, 11), (13, 11), (45, 11), (113, 11), (64, 11), (17, 11), (49, 11), (116, 11), (20, 11), (52, 11), (69, 11), (2, 11), (3, 11), (113, 11), (5, 11), (98, 11), (7, 11), (60, 11), (81, 11), (10, 11), (83, 11), (33, 11), (13, 11), (35, 11), (83, 11), (104, 11), (17, 11), (98, 11), (109, 11)] rfl

private theorem slice_26 : ∀ n, 783 ≤ n → n < 813 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 783 [(2, 11), (3, 11), (43, 11), (2, 11), (3, 11), (7, 11), (5, 11), (120, 11), (7, 11), (81, 11), (2, 11), (3, 11), (104, 11), (5, 11), (13, 11), (7, 11), (2, 11), (3, 11), (10, 11), (5, 11), (109, 11), (7, 11), (236, 11), (43, 11), (10, 11), (17, 11), (28, 11), (13, 11), (20, 11), (28, 11)] rfl

private theorem slice_27 : ∀ n, 813 ≤ n → n < 843 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 813 [(2, 11), (2, 11), (3, 11), (5, 11), (5, 11), (7, 11), (7, 11), (57, 11), (10, 11), (10, 11), (26, 11), (2, 11), (3, 11), (35, 11), (5, 11), (17, 11), (7, 11), (33, 11), (20, 11), (10, 11), (49, 11), (43, 11), (13, 11), (45, 11), (26, 11), (26, 11), (2, 11), (3, 11), (57, 11), (5, 11)] rfl

private theorem slice_28 : ∀ n, 843 ≤ n → n < 873 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 843 [(52, 11), (7, 11), (33, 11), (35, 11), (10, 11), (26, 11), (52, 11), (13, 11), (60, 11), (41, 11), (41, 11), (17, 11), (33, 11), (45, 11), (20, 11), (2, 11), (2, 11), (3, 11), (2, 11), (3, 11), (7, 11), (5, 11), (28, 11), (7, 11), (2, 11), (3, 11), (10, 11), (2, 11), (3, 11), (7, 11)] rfl

private theorem slice_29 : ∀ n, 873 ≤ n → n < 903 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 873 [(5, 11), (17, 11), (7, 11), (17, 11), (20, 11), (10, 11), (20, 11), (43, 11), (2, 11), (3, 11), (26, 11), (5, 11), (17, 11), (7, 11), (28, 11), (20, 11), (2, 11), (3, 11), (26, 11), (5, 11), (28, 11), (7, 11), (83, 11), (17, 11), (10, 11), (33, 11), (20, 11), (13, 11), (2, 11), (3, 11)] rfl

private theorem slice_30 : ∀ n, 903 ≤ n → n < 933 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 903 [(35, 11), (5, 11), (26, 11), (7, 11), (20, 11), (43, 11), (10, 11), (2, 11), (2, 11), (3, 11), (5, 11), (5, 11), (7, 11), (7, 11), (2, 11), (3, 11), (10, 11), (5, 11), (13, 11), (7, 11), (64, 11), (45, 11), (10, 11), (17, 11), (28, 11), (13, 11), (20, 11), (43, 11), (52, 11), (17, 11)] rfl

private theorem slice_31 : ∀ n, 933 ≤ n → n < 963 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 933 [(142, 11), (26, 11), (2, 11), (3, 11), (28, 11), (5, 11), (52, 11), (2, 11), (3, 11), (33, 11), (5, 11), (35, 11), (7, 11), (13, 11), (2, 11), (3, 11), (41, 11), (5, 11), (2, 11), (3, 11), (20, 11), (5, 11), (10, 11), (7, 11), (49, 11), (13, 11), (10, 11), (45, 11), (28, 11), (13, 11)] rfl

private theorem slice_32 : ∀ n, 963 ≤ n → n < 993 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 963 [(64, 11), (26, 11), (20, 11), (17, 11), (52, 11), (35, 11), (20, 11), (83, 11), (26, 11), (57, 11), (28, 11), (41, 11), (26, 11), (43, 11), (28, 11), (33, 11), (41, 11), (2, 11), (3, 11), (33, 11), (5, 11), (35, 11), (7, 11), (2, 11), (3, 11), (10, 11), (2, 11), (3, 11), (7, 11), (5, 11)] rfl

private theorem slice_33 : ∀ n, 993 ≤ n → n < 1023 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 993 [(60, 11), (2, 11), (3, 11), (81, 11), (5, 11), (20, 11), (7, 11), (13, 11), (17, 11), (10, 11), (104, 11), (17, 11), (13, 11), (28, 11), (20, 11), (2, 11), (3, 11), (26, 11), (5, 11), (20, 11), (2, 11), (3, 11), (28, 11), (5, 11), (33, 11), (2, 11), (3, 11), (28, 11), (5, 11), (35, 11)] rfl

private theorem slice_34 : ∀ n, 1023 ≤ n → n < 1053 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1023 [(7, 11), (2, 11), (3, 11), (10, 11), (5, 11), (17, 11), (7, 11), (43, 11), (20, 11), (2, 11), (2, 11), (3, 11), (5, 11), (5, 11), (7, 11), (2, 11), (3, 11), (10, 11), (5, 11), (20, 11), (7, 11), (13, 11), (234, 11), (10, 11), (17, 11), (17, 11), (13, 11), (20, 11), (20, 11), (41, 11)] rfl

private theorem slice_35 : ∀ n, 1053 ≤ n → n < 1083 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1053 [(17, 11), (43, 11), (33, 11), (20, 11), (26, 11), (2, 11), (3, 11), (49, 11), (5, 11), (2, 11), (3, 11), (28, 11), (5, 11), (10, 11), (2, 11), (3, 11), (13, 11), (5, 11), (2, 11), (3, 11), (2, 11), (3, 11), (10, 11), (2, 11), (3, 11), (7, 11), (5, 11), (20, 11), (7, 11), (13, 11)] rfl

private theorem slice_36 : ∀ n, 1083 ≤ n → n < 1113 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1083 [(52, 11), (10, 11), (20, 11), (17, 11), (13, 11), (17, 11), (20, 11), (60, 11), (17, 11), (81, 11), (28, 11), (2, 11), (3, 11), (60, 11), (5, 11), (33, 11), (7, 11), (26, 11), (41, 11), (10, 11), (43, 11), (33, 11), (13, 11), (35, 11), (33, 11), (43, 11), (17, 11), (41, 11), (2, 11), (3, 11)] rfl

private theorem slice_37 : ∀ n, 1113 ≤ n → n < 1143 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1113 [(57, 11), (5, 11), (41, 11), (7, 11), (43, 11), (26, 11), (10, 11), (28, 11), (52, 11), (13, 11), (49, 11), (64, 11), (33, 11), (17, 11), (35, 11), (57, 11), (20, 11), (152, 11), (2, 11), (3, 11), (41, 11), (5, 11), (26, 11), (7, 11), (28, 11), (64, 11), (10, 11), (69, 11), (49, 11), (13, 11)] rfl

private theorem slice_38 : ∀ n, 1143 ≤ n → n < 1173 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1143 [(69, 11), (35, 11), (89, 11), (17, 11), (116, 11), (83, 11), (20, 11), (41, 11), (120, 11), (43, 11), (142, 11), (2, 11), (2, 11), (3, 11), (2, 11), (3, 11), (7, 11), (5, 11), (52, 11), (7, 11), (10, 11), (35, 11), (10, 11), (13, 11), (2, 11), (3, 11), (17, 11), (5, 11), (140, 11), (7, 11)] rfl

private theorem slice_39 : ∀ n, 1173 ≤ n → n < 1203 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1173 [(20, 11), (45, 11), (10, 11), (116, 11), (171, 11), (13, 11), (2, 11), (3, 11), (26, 11), (5, 11), (28, 11), (7, 11), (20, 11), (33, 11), (10, 11), (33, 11), (60, 11), (2, 11), (3, 11), (83, 11), (5, 11), (17, 11), (7, 11), (41, 11), (20, 11), (10, 11), (212, 11), (35, 11), (13, 11), (49, 11)] rfl

private theorem slice_40 : ∀ n, 1203 ≤ n → n < 1233 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1203 [(26, 11), (49, 11), (17, 11), (41, 11), (52, 11), (20, 11), (2, 11), (3, 11), (140, 11), (5, 11), (60, 11), (7, 11), (60, 11), (28, 11), (10, 11), (41, 11), (64, 11), (13, 11), (33, 11), (45, 11), (35, 11), (17, 11), (60, 11), (2, 11), (2, 11), (2, 11), (3, 11), (2, 11), (2, 11), (2, 11)] rfl

private theorem slice_41 : ∀ n, 1233 ≤ n → n < 1263 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1233 [(3, 11), (5, 11), (5, 11), (7, 11), (7, 11), (10, 11), (10, 11), (10, 11), (13, 11), (13, 11), (13, 11), (20, 11), (17, 11), (17, 11), (17, 11), (20, 11), (20, 11), (20, 11), (26, 11), (26, 11), (28, 11), (26, 11), (26, 11), (26, 11), (28, 11), (28, 11), (33, 11), (2, 11), (3, 11), (33, 11)] rfl

private theorem slice_42 : ∀ n, 1263 ≤ n → n < 1293 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1263 [(5, 11), (35, 11), (7, 11), (41, 11), (41, 11), (10, 11), (41, 11), (41, 11), (13, 11), (43, 11), (43, 11), (45, 11), (17, 11), (52, 11), (49, 11), (20, 11), (49, 11), (52, 11), (52, 11), (52, 11), (57, 11), (26, 11), (57, 11), (28, 11), (57, 11), (60, 11), (60, 11), (60, 11), (33, 11), (64, 11)] rfl

private theorem slice_43 : ∀ n, 1293 ≤ n → n < 1323 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1293 [(35, 11), (64, 11), (69, 11), (89, 11), (69, 11), (69, 11), (41, 11), (148, 11), (43, 11), (173, 11), (45, 11), (2, 11), (3, 11), (81, 11), (5, 11), (2, 11), (2, 11), (3, 11), (5, 11), (2, 11), (2, 11), (3, 11), (5, 11), (5, 11), (7, 11), (7, 11), (13, 11), (2, 11), (3, 11), (20, 11)] rfl

private theorem slice_44 : ∀ n, 1323 ≤ n → n < 1353 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1323 [(5, 11), (13, 11), (7, 11), (20, 11), (17, 11), (10, 11), (104, 11), (2, 11), (3, 11), (26, 11), (2, 11), (3, 11), (2, 11), (3, 11), (26, 11), (5, 11), (28, 11), (7, 11), (10, 11), (35, 11), (10, 11), (13, 11), (17, 11), (13, 11), (41, 11), (17, 11), (43, 11), (2, 11), (3, 11), (41, 11)] rfl

private theorem slice_45 : ∀ n, 1353 ≤ n → n < 1383 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1353 [(5, 11), (26, 11), (7, 11), (28, 11), (26, 11), (10, 11), (26, 11), (2, 11), (3, 11), (52, 11), (5, 11), (33, 11), (2, 11), (2, 12), (3, 12), (2, 12), (3, 12), (7, 12), (5, 12), (41, 12), (7, 12), (10, 12), (17, 12), (10, 12), (2, 12), (3, 12), (13, 12), (2, 12), (3, 12), (2, 12)] rfl

private theorem slice_46 : ∀ n, 1383 ≤ n → n < 1413 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1383 [(3, 12), (20, 12), (5, 12), (2, 12), (3, 12), (10, 12), (5, 12), (10, 12), (7, 12), (17, 12), (13, 12), (10, 12), (17, 12), (33, 12), (13, 12), (20, 12), (33, 12), (20, 12), (17, 12), (2, 12), (3, 12), (2, 12), (3, 12), (26, 12), (5, 12), (28, 12), (7, 12), (2, 12), (3, 12), (2, 12)] rfl

private theorem slice_47 : ∀ n, 1413 ≤ n → n < 1443 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1413 [(3, 12), (81, 12), (5, 12), (41, 12), (7, 12), (2, 12), (3, 12), (10, 12), (5, 12), (20, 12), (7, 12), (2, 12), (3, 12), (10, 12), (5, 12), (20, 12), (7, 12), (20, 12), (83, 12), (10, 12), (17, 12), (26, 12), (13, 12), (20, 12), (35, 12), (28, 12), (17, 12), (60, 12), (33, 12), (20, 12)] rfl

private theorem slice_48 : ∀ n, 1443 ≤ n → n < 1473 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1443 [(33, 12), (28, 12), (35, 12), (83, 12), (2, 12), (2, 12), (3, 12), (2, 12), (3, 12), (2, 12), (3, 12), (2, 12), (3, 12), (10, 12), (5, 12), (10, 12), (7, 12), (10, 12), (13, 12), (10, 12), (13, 12), (64, 12), (13, 12), (20, 12), (2, 12), (2, 12), (3, 12), (5, 12), (5, 12), (7, 12)] rfl

private theorem slice_49 : ∀ n, 1473 ≤ n → n < 1503 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1473 [(7, 12), (2, 12), (3, 12), (10, 12), (5, 12), (13, 12), (7, 12), (28, 12), (33, 12), (2, 12), (3, 12), (104, 12), (5, 12), (20, 12), (7, 12), (43, 12), (17, 12), (10, 12), (26, 12), (20, 12), (13, 12), (28, 12), (43, 12), (116, 12), (17, 12), (26, 12), (33, 12), (20, 12), (35, 12), (52, 12)] rfl

private theorem slice_50 : ∀ n, 1503 ≤ n → n < 1533 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1503 [(57, 12), (52, 12), (33, 12), (26, 12), (2, 12), (3, 12), (43, 12), (5, 12), (45, 12), (7, 12), (33, 12), (49, 12), (10, 12), (2, 12), (3, 12), (13, 12), (5, 12), (98, 12), (7, 12), (17, 12), (43, 12), (10, 12), (20, 12), (60, 12), (13, 12), (83, 12), (49, 12), (64, 12), (17, 12), (2, 12)] rfl

private theorem slice_51 : ∀ n, 1533 ≤ n → n < 1563 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1533 [(3, 12), (20, 12), (5, 12), (64, 12), (7, 12), (33, 12), (89, 12), (10, 12), (69, 12), (28, 12), (13, 12), (64, 12), (182, 12), (41, 12), (2, 12), (2, 12), (3, 12), (5, 12), (5, 12), (7, 12), (7, 12), (49, 12), (10, 12), (10, 12), (43, 12), (2, 12), (3, 12), (144, 12), (5, 12), (17, 12)] rfl

private theorem slice_52 : ∀ n, 1563 ≤ n → n < 1593 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1563 [(7, 12), (98, 12), (20, 12), (10, 12), (2, 12), (3, 12), (13, 12), (5, 12), (26, 12), (7, 12), (17, 12), (28, 12), (10, 12), (20, 12), (353, 12), (13, 12), (33, 12), (35, 12), (35, 12), (17, 12), (69, 12), (28, 12), (20, 12), (41, 12), (41, 12), (43, 12), (33, 12), (45, 12), (26, 12), (120, 12)] rfl

private theorem slice_53 : ∀ n, 1593 ≤ n → n < 1623 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1593 [(28, 12), (49, 12), (49, 12), (116, 12), (41, 12), (33, 12), (2, 12), (3, 12), (2, 12), (3, 12), (57, 12), (5, 12), (49, 12), (7, 12), (10, 12), (43, 12), (10, 12), (13, 12), (81, 12), (13, 12), (57, 12), (17, 12), (2, 12), (3, 12), (20, 12), (5, 12), (20, 12), (7, 12), (116, 12), (2, 12)] rfl

private theorem slice_54 : ∀ n, 1623 ≤ n → n < 1653 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1623 [(3, 12), (2, 12), (3, 12), (13, 12), (2, 12), (2, 12), (3, 12), (5, 12), (2, 12), (3, 12), (7, 12), (2, 12), (3, 12), (7, 12), (5, 12), (2, 12), (3, 12), (20, 12), (5, 12), (10, 12), (7, 12), (45, 12), (13, 12), (10, 12), (142, 12), (26, 12), (13, 12), (28, 12), (26, 12), (20, 12)] rfl

private theorem slice_55 : ∀ n, 1653 ≤ n → n < 1683 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1653 [(17, 12), (28, 12), (26, 12), (20, 12), (28, 12), (26, 12), (33, 12), (28, 12), (35, 12), (26, 12), (41, 12), (28, 12), (33, 12), (41, 12), (35, 12), (2, 12), (3, 12), (41, 12), (5, 12), (43, 12), (2, 12), (3, 12), (43, 12), (5, 12), (41, 12), (7, 12), (13, 12), (60, 12), (2, 12), (3, 12)] rfl

private theorem slice_56 : ∀ n, 1683 ≤ n → n < 1713 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1683 [(17, 12), (5, 12), (49, 12), (7, 12), (142, 12), (17, 12), (10, 12), (64, 12), (20, 12), (2, 12), (3, 12), (28, 12), (5, 12), (17, 12), (7, 12), (69, 12), (20, 12), (10, 12), (35, 12), (89, 12), (13, 12), (33, 12), (26, 12), (35, 12), (17, 12), (83, 12), (43, 12), (20, 12), (45, 12), (33, 12)] rfl

private theorem slice_57 : ∀ n, 1713 ≤ n → n < 1743 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1713 [(81, 12), (35, 12), (49, 12), (26, 12), (81, 12), (28, 12), (83, 12), (41, 12), (89, 12), (43, 12), (33, 12), (45, 12), (35, 12), (60, 12), (2, 12), (3, 12), (104, 12), (5, 12), (2, 12), (3, 12), (43, 12), (5, 12), (10, 12), (7, 12), (2, 12), (2, 12), (3, 12), (5, 12), (5, 12), (7, 12)] rfl

private theorem slice_58 : ∀ n, 1743 ≤ n → n < 1773 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1743 [(7, 12), (230, 12), (10, 12), (10, 12), (57, 12), (13, 12), (13, 12), (60, 12), (26, 12), (17, 12), (17, 12), (64, 12), (20, 12), (20, 12), (28, 12), (33, 12), (69, 12), (2, 12), (3, 12), (26, 12), (5, 12), (28, 12), (7, 12), (41, 12), (142, 12), (10, 12), (33, 12), (35, 12), (13, 12), (43, 12)] rfl

private theorem slice_59 : ∀ n, 1773 ≤ n → n < 1803 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1773 [(83, 12), (45, 12), (17, 12), (41, 12), (2, 12), (2, 12), (3, 12), (5, 12), (2, 12), (3, 12), (7, 12), (5, 12), (10, 12), (7, 12), (52, 12), (13, 12), (10, 12), (225, 12), (33, 12), (13, 12), (17, 12), (69, 12), (20, 12), (17, 12), (171, 12), (69, 12), (20, 12), (64, 12), (26, 12), (26, 12)] rfl

private theorem slice_60 : ∀ n, 1803 ≤ n → n < 1833 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1803 [(28, 12), (28, 12), (26, 12), (81, 12), (28, 12), (33, 12), (33, 12), (35, 12), (35, 12), (33, 12), (142, 12), (35, 12), (57, 12), (41, 12), (41, 12), (43, 12), (43, 12), (41, 12), (45, 12), (43, 12), (2, 12), (3, 12), (49, 12), (5, 12), (2, 12), (3, 12), (104, 12), (5, 12), (10, 12), (7, 12)] rfl

private theorem slice_61 : ∀ n, 1833 ≤ n → n < 1863 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1833 [(57, 12), (13, 12), (10, 12), (57, 12), (171, 12), (13, 12), (60, 12), (64, 12), (20, 12), (17, 12), (64, 12), (69, 12), (20, 12), (2, 12), (3, 12), (69, 12), (5, 12), (171, 12), (7, 12), (116, 12), (28, 12), (10, 12), (120, 12), (35, 12), (13, 12), (33, 12), (2, 12), (3, 12), (17, 12), (2, 12)] rfl

private theorem slice_62 : ∀ n, 1863 ≤ n → n < 1893 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1863 [(3, 12), (7, 12), (2, 12), (3, 12), (2, 12), (3, 12), (2, 12), (3, 12), (113, 12), (5, 12), (10, 12), (7, 12), (10, 12), (13, 12), (10, 12), (13, 12), (35, 12), (13, 12), (60, 12), (17, 12), (20, 12), (17, 12), (20, 12), (26, 12), (20, 12), (28, 12), (26, 12), (33, 12), (26, 12), (35, 12)] rfl

private theorem slice_63 : ∀ n, 1893 ≤ n → n < 1923 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1893 [(26, 12), (69, 12), (28, 12), (33, 12), (265, 12), (33, 12), (120, 12), (33, 12), (41, 12), (35, 12), (43, 12), (41, 12), (45, 12), (41, 12), (171, 12), (41, 12), (49, 12), (43, 12), (176, 12), (2, 12), (3, 12), (2, 12), (3, 12), (49, 12), (5, 12), (142, 12), (7, 12), (10, 12), (64, 12), (10, 12)] rfl

private theorem slice_64 : ∀ n, 1923 ≤ n → n < 1953 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1923 [(13, 12), (57, 12), (13, 12), (69, 12), (17, 12), (152, 12), (17, 12), (20, 12), (64, 12), (20, 12), (89, 12), (69, 12), (206, 12), (26, 12), (2, 12), (3, 12), (268, 12), (5, 12), (81, 12), (2, 12), (3, 12), (81, 12), (5, 12), (81, 12), (7, 12), (13, 12), (89, 12), (10, 12), (2, 12), (3, 12)] rfl

private theorem slice_65 : ∀ n, 1953 ≤ n → n < 1983 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1953 [(2, 12), (3, 12), (2, 12), (3, 12), (17, 12), (5, 12), (10, 12), (7, 12), (10, 12), (13, 12), (10, 12), (13, 12), (98, 12), (13, 12), (57, 12), (17, 12), (20, 12), (17, 12), (2, 12), (3, 12), (20, 12), (2, 12), (3, 12), (7, 12), (5, 12), (43, 12), (7, 12), (45, 12), (28, 12), (10, 12)] rfl

private theorem slice_66 : ∀ n, 1983 ≤ n → n < 2013 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 1983 [(43, 12), (33, 12), (13, 12), (17, 12), (52, 12), (35, 12), (17, 12), (41, 12), (2, 12), (3, 12), (81, 12), (5, 12), (26, 12), (7, 12), (28, 12), (26, 12), (10, 12), (2, 12), (3, 12), (13, 12), (5, 12), (35, 12), (7, 12), (17, 12), (35, 12), (10, 12), (20, 12), (41, 12), (13, 12), (43, 12)] rfl

private theorem slice_67 : ∀ n, 2013 ≤ n → n < 2043 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2013 [(41, 12), (45, 12), (17, 12), (81, 12), (28, 12), (20, 12), (109, 12), (69, 12), (49, 12), (33, 12), (83, 12), (26, 12), (113, 12), (28, 12), (206, 12), (116, 12), (57, 12), (41, 12), (33, 12), (43, 12), (35, 12), (45, 12), (178, 12), (64, 12), (212, 12), (49, 12), (41, 12), (2, 12), (3, 12), (2, 12)] rfl

private theorem slice_68 : ∀ n, 2043 ≤ n → n < 2073 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2043 [(3, 12), (104, 12), (5, 12), (57, 12), (7, 12), (10, 12), (60, 12), (10, 12), (13, 12), (83, 12), (13, 12), (142, 12), (17, 12), (116, 12), (17, 12), (20, 12), (215, 12), (20, 12), (89, 12), (64, 12), (206, 12), (26, 12), (116, 12), (26, 12), (69, 12), (28, 12), (116, 12), (81, 12), (2, 12), (3, 12)] rfl

private theorem slice_69 : ∀ n, 2073 ≤ n → n < 2103 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2073 [(33, 12), (5, 12), (35, 12), (2, 12), (3, 12), (89, 12), (5, 12), (2, 12), (3, 12), (13, 12), (5, 12), (2, 12), (3, 12), (17, 12), (5, 12), (10, 12), (7, 12), (52, 12), (13, 12), (10, 12), (2, 12), (2, 12), (3, 12), (5, 12), (2, 12), (3, 12), (7, 12), (5, 12), (10, 12), (7, 12)] rfl

private theorem slice_70 : ∀ n, 2103 ≤ n → n < 2133 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2103 [(152, 12), (13, 12), (10, 12), (28, 12), (33, 12), (13, 12), (17, 12), (28, 12), (2, 12), (3, 12), (35, 12), (5, 12), (20, 12), (7, 12), (2, 12), (3, 12), (10, 12), (5, 12), (26, 12), (7, 12), (28, 12), (2, 12), (2, 12), (3, 12), (5, 12), (5, 12), (7, 12), (7, 12), (49, 12), (10, 12)] rfl

private theorem slice_71 : ∀ n, 2133 ≤ n → n < 2163 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2133 [(10, 12), (43, 12), (13, 12), (13, 12), (28, 12), (2, 12), (3, 12), (17, 12), (5, 12), (20, 12), (7, 12), (2, 12), (3, 12), (10, 12), (5, 12), (26, 12), (7, 12), (28, 12), (28, 12), (10, 12), (17, 12), (45, 12), (13, 12), (20, 12), (2, 12), (3, 12), (17, 12), (5, 12), (52, 12), (7, 12)] rfl

private theorem slice_72 : ∀ n, 2163 ≤ n → n < 2193 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2163 [(41, 12), (28, 12), (10, 12), (43, 12), (45, 12), (13, 12), (2, 12), (3, 12), (35, 12), (5, 12), (64, 12), (7, 12), (20, 12), (81, 12), (10, 12), (69, 12), (43, 12), (13, 12), (26, 12), (2, 12), (3, 12), (17, 12), (5, 12), (64, 12), (7, 12), (33, 12), (98, 12), (10, 12), (2, 12), (3, 12)] rfl

private theorem slice_73 : ∀ n, 2193 ≤ n → n < 2223 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2193 [(2, 12), (3, 12), (28, 12), (5, 12), (17, 12), (2, 12), (3, 12), (20, 12), (5, 12), (13, 12), (7, 12), (13, 12), (69, 12), (10, 12), (52, 12), (17, 12), (13, 12), (43, 12), (20, 12), (45, 12), (17, 12), (140, 12), (26, 12), (20, 12), (26, 12), (109, 12), (28, 12), (98, 12), (2, 12), (3, 12)] rfl

private theorem slice_74 : ∀ n, 2223 ≤ n → n < 2253 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2223 [(43, 12), (5, 12), (45, 12), (7, 12), (60, 12), (113, 12), (10, 12), (41, 12), (35, 12), (13, 12), (142, 12), (43, 12), (113, 12), (17, 12), (41, 12), (49, 12), (20, 12), (49, 12), (45, 12), (2, 12), (3, 12), (64, 12), (5, 12), (57, 12), (7, 12), (52, 12), (60, 12), (10, 12), (60, 12), (33, 12)] rfl

private theorem slice_75 : ∀ n, 2253 ≤ n → n < 2283 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2253 [(13, 12), (35, 12), (64, 12), (60, 12), (17, 12), (69, 12), (104, 12), (20, 12), (81, 12), (43, 12), (83, 12), (45, 12), (69, 12), (26, 12), (144, 12), (28, 12), (89, 12), (81, 12), (52, 12), (81, 12), (33, 12), (83, 12), (35, 12), (57, 12), (81, 12), (89, 12), (60, 12), (89, 12), (41, 12), (140, 12)] rfl

private theorem slice_76 : ∀ n, 2283 ≤ n → n < 2313 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2283 [(43, 12), (104, 12), (45, 12), (144, 12), (98, 12), (2, 12), (3, 12), (148, 12), (5, 12), (52, 12), (7, 12), (98, 12), (104, 12), (10, 12), (57, 12), (109, 12), (2, 12), (3, 12), (178, 12), (5, 12), (17, 12), (2, 12), (3, 12), (2, 12), (3, 12), (89, 12), (5, 12), (2, 12), (3, 12), (10, 12)] rfl

private theorem slice_77 : ∀ n, 2313 ≤ n → n < 2343 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2313 [(5, 12), (10, 12), (7, 12), (120, 12), (13, 12), (2, 12), (3, 12), (140, 12), (5, 12), (20, 12), (7, 12), (20, 12), (17, 12), (10, 12), (41, 12), (20, 12), (13, 12), (26, 12), (45, 12), (28, 12), (17, 12), (26, 12), (33, 12), (20, 12), (33, 12), (41, 12), (35, 12), (43, 12), (33, 12), (26, 12)] rfl

private theorem slice_78 : ∀ n, 2343 ≤ n → n < 2373 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2343 [(35, 12), (28, 12), (41, 12), (49, 12), (43, 12), (2, 12), (3, 12), (64, 12), (5, 12), (230, 12), (7, 12), (52, 12), (69, 12), (10, 12), (41, 12), (178, 12), (13, 12), (52, 12), (45, 12), (60, 12), (17, 12), (60, 12), (49, 12), (20, 12), (81, 12), (52, 12), (83, 12), (190, 12), (69, 12), (26, 12)] rfl

private theorem slice_79 : ∀ n, 2373 ≤ n → n < 2403 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2373 [(57, 12), (28, 12), (89, 12), (60, 12), (69, 12), (81, 12), (33, 12), (2, 12), (3, 12), (142, 12), (5, 12), (98, 12), (7, 12), (89, 12), (41, 12), (10, 12), (2, 12), (3, 12), (13, 12), (5, 12), (89, 12), (7, 12), (17, 12), (318, 12), (10, 12), (20, 12), (83, 12), (13, 12), (104, 12), (2, 12)] rfl

private theorem slice_80 : ∀ n, 2403 ≤ n → n < 2433 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2403 [(3, 12), (17, 12), (5, 12), (28, 12), (7, 12), (104, 12), (190, 12), (10, 12), (33, 12), (104, 12), (13, 12), (2, 12), (3, 12), (176, 12), (5, 12), (116, 12), (7, 12), (20, 12), (43, 12), (10, 12), (45, 12), (116, 12), (13, 12), (26, 12), (49, 12), (28, 12), (17, 12), (43, 12), (212, 12), (20, 12)] rfl

private theorem slice_81 : ∀ n, 2433 ≤ n → n < 2463 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2433 [(33, 12), (148, 12), (35, 12), (49, 12), (140, 12), (26, 12), (52, 12), (28, 12), (41, 12), (2, 12), (3, 12), (57, 12), (5, 12), (142, 12), (7, 12), (140, 12), (49, 12), (10, 12), (64, 12), (52, 12), (13, 12), (152, 12), (43, 12), (69, 12), (17, 12), (2, 12), (3, 12), (20, 12), (5, 12), (116, 12)] rfl

private theorem slice_82 : ∀ n, 2463 ≤ n → n < 2493 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2463 [(7, 12), (52, 12), (225, 12), (10, 12), (2, 12), (3, 12), (13, 12), (5, 12), (473, 12), (7, 12), (2, 12), (3, 12), (10, 12), (5, 12), (173, 12), (2, 12), (2, 12), (2, 12), (3, 12), (5, 12), (5, 12), (7, 12), (7, 12), (10, 12), (10, 12), (10, 12), (13, 12), (13, 12), (13, 12), (52, 12)] rfl

private theorem slice_83 : ∀ n, 2493 ≤ n → n < 2523 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2493 [(17, 12), (17, 12), (17, 12), (20, 12), (20, 12), (20, 12), (28, 12), (2, 12), (3, 12), (26, 12), (5, 12), (26, 12), (7, 12), (28, 12), (120, 12), (10, 12), (2, 12), (3, 12), (13, 12), (5, 12), (35, 12), (7, 12), (17, 12), (45, 12), (10, 12), (20, 12), (41, 12), (13, 12), (43, 12), (45, 12)] rfl

private theorem slice_84 : ∀ n, 2523 ≤ n → n < 2553 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2523 [(45, 12), (17, 12), (49, 12), (28, 12), (20, 12), (52, 12), (52, 12), (52, 12), (2, 12), (3, 12), (26, 12), (5, 12), (28, 12), (7, 12), (60, 12), (60, 12), (10, 12), (33, 12), (43, 12), (2, 12), (3, 12), (104, 12), (5, 12), (17, 12), (2, 12), (3, 12), (20, 12), (5, 12), (173, 12), (7, 12)] rfl

private theorem slice_85 : ∀ n, 2553 ≤ n → n < 2583 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2553 [(2, 12), (3, 12), (10, 12), (5, 12), (17, 12), (7, 12), (52, 12), (20, 12), (10, 12), (17, 12), (98, 12), (13, 12), (20, 12), (26, 12), (60, 12), (17, 12), (2, 12), (3, 12), (20, 12), (2, 12), (3, 12), (2, 12), (2, 12), (3, 12), (5, 12), (5, 12), (7, 12), (7, 12), (41, 12), (2, 12)] rfl

private theorem slice_86 : ∀ n, 2583 ≤ n → n < 2613 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2583 [(3, 12), (17, 12), (5, 12), (13, 12), (7, 12), (43, 12), (2, 12), (3, 12), (113, 12), (5, 12), (13, 12), (7, 12), (28, 12), (26, 12), (10, 12), (26, 12), (26, 12), (13, 12), (28, 12), (35, 12), (33, 12), (17, 12), (33, 12), (26, 12), (20, 12), (28, 12), (64, 12), (43, 12), (41, 12), (45, 12)] rfl

private theorem slice_87 : ∀ n, 2613 ≤ n → n < 2643 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2613 [(26, 12), (41, 12), (28, 12), (43, 12), (45, 12), (2, 12), (3, 12), (2, 12), (3, 12), (35, 12), (2, 12), (2, 12), (3, 12), (5, 12), (5, 12), (7, 12), (7, 12), (43, 12), (10, 12), (10, 12), (17, 12), (2, 12), (3, 12), (20, 12), (5, 12), (17, 12), (2, 12), (3, 12), (20, 12), (5, 12)] rfl

private theorem slice_88 : ∀ n, 2643 ≤ n → n < 2673 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2643 [(98, 12), (7, 12), (13, 12), (28, 12), (10, 12), (26, 12), (17, 12), (13, 12), (33, 12), (2, 12), (3, 12), (17, 12), (5, 12), (35, 12), (7, 12), (26, 12), (2, 12), (3, 12), (43, 12), (5, 12), (13, 12), (7, 12), (28, 12), (45, 12), (10, 12), (52, 12), (89, 12), (13, 12), (49, 12), (35, 12)] rfl

private theorem slice_89 : ∀ n, 2673 ≤ n → n < 2703 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2673 [(41, 12), (17, 12), (43, 12), (26, 12), (20, 12), (28, 12), (57, 12), (43, 12), (49, 12), (45, 12), (26, 12), (52, 12), (28, 12), (49, 12), (69, 12), (116, 12), (52, 12), (33, 12), (41, 12), (35, 12), (43, 12), (57, 12), (45, 12), (64, 12), (60, 12), (41, 12), (49, 12), (43, 12), (2, 12), (3, 12)] rfl

private theorem slice_90 : ∀ n, 2703 ≤ n → n < 2733 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2703 [(2, 12), (3, 12), (83, 12), (5, 12), (57, 12), (7, 12), (10, 12), (60, 12), (10, 12), (2, 12), (3, 12), (13, 12), (5, 12), (17, 12), (7, 12), (17, 12), (20, 12), (10, 12), (20, 12), (104, 12), (13, 12), (144, 12), (26, 12), (69, 12), (2, 12), (3, 12), (2, 12), (3, 12), (81, 13), (5, 13)] rfl

private theorem slice_91 : ∀ n, 2733 ≤ n → n < 2763 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2733 [(83, 13), (7, 13), (2, 13), (3, 13), (10, 13), (5, 13), (89, 13), (7, 13), (104, 13), (17, 13), (10, 13), (17, 13), (20, 13), (13, 13), (2, 13), (3, 13), (176, 13), (5, 13), (26, 13), (7, 13), (2, 13), (3, 13), (2, 13), (3, 13), (120, 13), (5, 13), (26, 13), (7, 13), (10, 13), (17, 13)] rfl

private theorem slice_92 : ∀ n, 2763 ≤ n → n < 2793 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2763 [(10, 13), (13, 13), (20, 13), (2, 13), (3, 13), (17, 13), (5, 13), (17, 13), (7, 13), (45, 13), (20, 13), (2, 13), (3, 13), (2, 13), (3, 13), (2, 13), (3, 13), (35, 13), (5, 13), (10, 13), (7, 13), (10, 13), (13, 13), (10, 13), (13, 13), (35, 13), (13, 13), (26, 13), (17, 13), (20, 13)] rfl

private theorem slice_93 : ∀ n, 2793 ≤ n → n < 2823 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2793 [(17, 13), (20, 13), (2, 13), (2, 13), (2, 13), (3, 13), (5, 13), (5, 13), (7, 13), (2, 13), (3, 13), (10, 13), (5, 13), (13, 13), (7, 13), (13, 13), (33, 13), (10, 13), (17, 13), (17, 13), (2, 13), (3, 13), (20, 13), (5, 13), (17, 13), (7, 13), (26, 13), (20, 13), (10, 13), (28, 13)] rfl

private theorem slice_94 : ∀ n, 2823 ≤ n → n < 2853 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2823 [(28, 13), (13, 13), (49, 13), (26, 13), (33, 13), (17, 13), (35, 13), (35, 13), (20, 13), (60, 13), (33, 13), (41, 13), (35, 13), (41, 13), (26, 13), (43, 13), (28, 13), (2, 13), (3, 13), (49, 13), (5, 13), (33, 13), (7, 13), (35, 13), (52, 13), (10, 13), (49, 13), (57, 13), (13, 13), (41, 13)] rfl

private theorem slice_95 : ∀ n, 2853 ≤ n → n < 2883 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2853 [(60, 13), (43, 13), (17, 13), (45, 13), (57, 13), (20, 13), (64, 13), (49, 13), (89, 13), (69, 13), (52, 13), (26, 13), (2, 13), (3, 13), (116, 13), (5, 13), (69, 13), (7, 13), (2, 13), (3, 13), (10, 13), (5, 13), (64, 13), (7, 13), (83, 13), (83, 13), (10, 13), (2, 13), (3, 13), (13, 13)] rfl

private theorem slice_96 : ∀ n, 2883 ≤ n → n < 2913 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2883 [(5, 13), (89, 13), (7, 13), (17, 13), (49, 13), (10, 13), (20, 13), (52, 13), (13, 13), (81, 13), (98, 13), (83, 13), (17, 13), (33, 13), (28, 13), (20, 13), (104, 13), (89, 13), (148, 13), (33, 13), (109, 13), (26, 13), (152, 13), (28, 13), (69, 13), (2, 13), (3, 13), (41, 13), (5, 13), (43, 13)] rfl

private theorem slice_97 : ∀ n, 2913 ≤ n → n < 2943 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2913 [(7, 13), (2, 13), (2, 13), (3, 13), (5, 13), (5, 13), (7, 13), (7, 13), (43, 13), (10, 13), (10, 13), (113, 13), (13, 13), (13, 13), (2, 13), (3, 13), (17, 13), (5, 13), (120, 13), (7, 13), (20, 13), (28, 13), (10, 13), (98, 13), (2, 13), (3, 13), (26, 13), (5, 13), (28, 13), (2, 13)] rfl

private theorem slice_98 : ∀ n, 2943 ≤ n → n < 2973 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2943 [(3, 13), (81, 13), (5, 13), (33, 13), (7, 13), (13, 13), (43, 13), (10, 13), (26, 13), (17, 13), (13, 13), (41, 13), (20, 13), (2, 13), (3, 13), (2, 13), (3, 13), (20, 13), (5, 13), (49, 13), (7, 13), (10, 13), (52, 13), (10, 13), (13, 13), (28, 13), (2, 13), (3, 13), (17, 13), (5, 13)] rfl

private theorem slice_99 : ∀ n, 2973 ≤ n → n < 3001 → (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  checkRowSlice_sound 2973 [(17, 13), (7, 13), (35, 13), (20, 13), (10, 13), (43, 13), (116, 13), (13, 13), (2, 13), (3, 13), (43, 13), (5, 13), (2, 13), (3, 13), (20, 13), (5, 13), (10, 13), (7, 13), (35, 13), (13, 13), (10, 13), (69, 13), (28, 13), (2, 13), (3, 13), (120, 13), (5, 13), (17, 13)] rfl

private theorem comb_0_0 (n : ℕ) (h1 : 3 ≤ n) (h2 : n < 63) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 33 then slice_0 n h1 h else slice_1 n (by omega) h2

private theorem comb_0_1 (n : ℕ) (h1 : 63 ≤ n) (h2 : n < 123) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 93 then slice_2 n h1 h else slice_3 n (by omega) h2

private theorem comb_0_2 (n : ℕ) (h1 : 123 ≤ n) (h2 : n < 183) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 153 then slice_4 n h1 h else slice_5 n (by omega) h2

private theorem comb_0_3 (n : ℕ) (h1 : 183 ≤ n) (h2 : n < 243) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 213 then slice_6 n h1 h else slice_7 n (by omega) h2

private theorem comb_0_4 (n : ℕ) (h1 : 243 ≤ n) (h2 : n < 303) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 273 then slice_8 n h1 h else slice_9 n (by omega) h2

private theorem comb_0_5 (n : ℕ) (h1 : 303 ≤ n) (h2 : n < 363) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 333 then slice_10 n h1 h else slice_11 n (by omega) h2

private theorem comb_0_6 (n : ℕ) (h1 : 363 ≤ n) (h2 : n < 423) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 393 then slice_12 n h1 h else slice_13 n (by omega) h2

private theorem comb_0_7 (n : ℕ) (h1 : 423 ≤ n) (h2 : n < 483) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 453 then slice_14 n h1 h else slice_15 n (by omega) h2

private theorem comb_0_8 (n : ℕ) (h1 : 483 ≤ n) (h2 : n < 543) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 513 then slice_16 n h1 h else slice_17 n (by omega) h2

private theorem comb_0_9 (n : ℕ) (h1 : 543 ≤ n) (h2 : n < 603) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 573 then slice_18 n h1 h else slice_19 n (by omega) h2

private theorem comb_0_10 (n : ℕ) (h1 : 603 ≤ n) (h2 : n < 663) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 633 then slice_20 n h1 h else slice_21 n (by omega) h2

private theorem comb_0_11 (n : ℕ) (h1 : 663 ≤ n) (h2 : n < 723) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 693 then slice_22 n h1 h else slice_23 n (by omega) h2

private theorem comb_0_12 (n : ℕ) (h1 : 723 ≤ n) (h2 : n < 783) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 753 then slice_24 n h1 h else slice_25 n (by omega) h2

private theorem comb_0_13 (n : ℕ) (h1 : 783 ≤ n) (h2 : n < 843) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 813 then slice_26 n h1 h else slice_27 n (by omega) h2

private theorem comb_0_14 (n : ℕ) (h1 : 843 ≤ n) (h2 : n < 903) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 873 then slice_28 n h1 h else slice_29 n (by omega) h2

private theorem comb_0_15 (n : ℕ) (h1 : 903 ≤ n) (h2 : n < 963) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 933 then slice_30 n h1 h else slice_31 n (by omega) h2

private theorem comb_0_16 (n : ℕ) (h1 : 963 ≤ n) (h2 : n < 1023) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 993 then slice_32 n h1 h else slice_33 n (by omega) h2

private theorem comb_0_17 (n : ℕ) (h1 : 1023 ≤ n) (h2 : n < 1083) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1053 then slice_34 n h1 h else slice_35 n (by omega) h2

private theorem comb_0_18 (n : ℕ) (h1 : 1083 ≤ n) (h2 : n < 1143) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1113 then slice_36 n h1 h else slice_37 n (by omega) h2

private theorem comb_0_19 (n : ℕ) (h1 : 1143 ≤ n) (h2 : n < 1203) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1173 then slice_38 n h1 h else slice_39 n (by omega) h2

private theorem comb_0_20 (n : ℕ) (h1 : 1203 ≤ n) (h2 : n < 1263) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1233 then slice_40 n h1 h else slice_41 n (by omega) h2

private theorem comb_0_21 (n : ℕ) (h1 : 1263 ≤ n) (h2 : n < 1323) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1293 then slice_42 n h1 h else slice_43 n (by omega) h2

private theorem comb_0_22 (n : ℕ) (h1 : 1323 ≤ n) (h2 : n < 1383) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1353 then slice_44 n h1 h else slice_45 n (by omega) h2

private theorem comb_0_23 (n : ℕ) (h1 : 1383 ≤ n) (h2 : n < 1443) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1413 then slice_46 n h1 h else slice_47 n (by omega) h2

private theorem comb_0_24 (n : ℕ) (h1 : 1443 ≤ n) (h2 : n < 1503) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1473 then slice_48 n h1 h else slice_49 n (by omega) h2

private theorem comb_0_25 (n : ℕ) (h1 : 1503 ≤ n) (h2 : n < 1563) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1533 then slice_50 n h1 h else slice_51 n (by omega) h2

private theorem comb_0_26 (n : ℕ) (h1 : 1563 ≤ n) (h2 : n < 1623) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1593 then slice_52 n h1 h else slice_53 n (by omega) h2

private theorem comb_0_27 (n : ℕ) (h1 : 1623 ≤ n) (h2 : n < 1683) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1653 then slice_54 n h1 h else slice_55 n (by omega) h2

private theorem comb_0_28 (n : ℕ) (h1 : 1683 ≤ n) (h2 : n < 1743) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1713 then slice_56 n h1 h else slice_57 n (by omega) h2

private theorem comb_0_29 (n : ℕ) (h1 : 1743 ≤ n) (h2 : n < 1803) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1773 then slice_58 n h1 h else slice_59 n (by omega) h2

private theorem comb_0_30 (n : ℕ) (h1 : 1803 ≤ n) (h2 : n < 1863) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1833 then slice_60 n h1 h else slice_61 n (by omega) h2

private theorem comb_0_31 (n : ℕ) (h1 : 1863 ≤ n) (h2 : n < 1923) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1893 then slice_62 n h1 h else slice_63 n (by omega) h2

private theorem comb_0_32 (n : ℕ) (h1 : 1923 ≤ n) (h2 : n < 1983) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1953 then slice_64 n h1 h else slice_65 n (by omega) h2

private theorem comb_0_33 (n : ℕ) (h1 : 1983 ≤ n) (h2 : n < 2043) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2013 then slice_66 n h1 h else slice_67 n (by omega) h2

private theorem comb_0_34 (n : ℕ) (h1 : 2043 ≤ n) (h2 : n < 2103) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2073 then slice_68 n h1 h else slice_69 n (by omega) h2

private theorem comb_0_35 (n : ℕ) (h1 : 2103 ≤ n) (h2 : n < 2163) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2133 then slice_70 n h1 h else slice_71 n (by omega) h2

private theorem comb_0_36 (n : ℕ) (h1 : 2163 ≤ n) (h2 : n < 2223) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2193 then slice_72 n h1 h else slice_73 n (by omega) h2

private theorem comb_0_37 (n : ℕ) (h1 : 2223 ≤ n) (h2 : n < 2283) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2253 then slice_74 n h1 h else slice_75 n (by omega) h2

private theorem comb_0_38 (n : ℕ) (h1 : 2283 ≤ n) (h2 : n < 2343) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2313 then slice_76 n h1 h else slice_77 n (by omega) h2

private theorem comb_0_39 (n : ℕ) (h1 : 2343 ≤ n) (h2 : n < 2403) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2373 then slice_78 n h1 h else slice_79 n (by omega) h2

private theorem comb_0_40 (n : ℕ) (h1 : 2403 ≤ n) (h2 : n < 2463) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2433 then slice_80 n h1 h else slice_81 n (by omega) h2

private theorem comb_0_41 (n : ℕ) (h1 : 2463 ≤ n) (h2 : n < 2523) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2493 then slice_82 n h1 h else slice_83 n (by omega) h2

private theorem comb_0_42 (n : ℕ) (h1 : 2523 ≤ n) (h2 : n < 2583) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2553 then slice_84 n h1 h else slice_85 n (by omega) h2

private theorem comb_0_43 (n : ℕ) (h1 : 2583 ≤ n) (h2 : n < 2643) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2613 then slice_86 n h1 h else slice_87 n (by omega) h2

private theorem comb_0_44 (n : ℕ) (h1 : 2643 ≤ n) (h2 : n < 2703) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2673 then slice_88 n h1 h else slice_89 n (by omega) h2

private theorem comb_0_45 (n : ℕ) (h1 : 2703 ≤ n) (h2 : n < 2763) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2733 then slice_90 n h1 h else slice_91 n (by omega) h2

private theorem comb_0_46 (n : ℕ) (h1 : 2763 ≤ n) (h2 : n < 2823) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2793 then slice_92 n h1 h else slice_93 n (by omega) h2

private theorem comb_0_47 (n : ℕ) (h1 : 2823 ≤ n) (h2 : n < 2883) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2853 then slice_94 n h1 h else slice_95 n (by omega) h2

private theorem comb_0_48 (n : ℕ) (h1 : 2883 ≤ n) (h2 : n < 2943) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2913 then slice_96 n h1 h else slice_97 n (by omega) h2

private theorem comb_0_49 (n : ℕ) (h1 : 2943 ≤ n) (h2 : n < 3001) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2973 then slice_98 n h1 h else slice_99 n (by omega) h2

private theorem comb_1_0 (n : ℕ) (h1 : 3 ≤ n) (h2 : n < 123) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 63 then comb_0_0 n h1 h else comb_0_1 n (by omega) h2

private theorem comb_1_1 (n : ℕ) (h1 : 123 ≤ n) (h2 : n < 243) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 183 then comb_0_2 n h1 h else comb_0_3 n (by omega) h2

private theorem comb_1_2 (n : ℕ) (h1 : 243 ≤ n) (h2 : n < 363) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 303 then comb_0_4 n h1 h else comb_0_5 n (by omega) h2

private theorem comb_1_3 (n : ℕ) (h1 : 363 ≤ n) (h2 : n < 483) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 423 then comb_0_6 n h1 h else comb_0_7 n (by omega) h2

private theorem comb_1_4 (n : ℕ) (h1 : 483 ≤ n) (h2 : n < 603) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 543 then comb_0_8 n h1 h else comb_0_9 n (by omega) h2

private theorem comb_1_5 (n : ℕ) (h1 : 603 ≤ n) (h2 : n < 723) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 663 then comb_0_10 n h1 h else comb_0_11 n (by omega) h2

private theorem comb_1_6 (n : ℕ) (h1 : 723 ≤ n) (h2 : n < 843) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 783 then comb_0_12 n h1 h else comb_0_13 n (by omega) h2

private theorem comb_1_7 (n : ℕ) (h1 : 843 ≤ n) (h2 : n < 963) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 903 then comb_0_14 n h1 h else comb_0_15 n (by omega) h2

private theorem comb_1_8 (n : ℕ) (h1 : 963 ≤ n) (h2 : n < 1083) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1023 then comb_0_16 n h1 h else comb_0_17 n (by omega) h2

private theorem comb_1_9 (n : ℕ) (h1 : 1083 ≤ n) (h2 : n < 1203) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1143 then comb_0_18 n h1 h else comb_0_19 n (by omega) h2

private theorem comb_1_10 (n : ℕ) (h1 : 1203 ≤ n) (h2 : n < 1323) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1263 then comb_0_20 n h1 h else comb_0_21 n (by omega) h2

private theorem comb_1_11 (n : ℕ) (h1 : 1323 ≤ n) (h2 : n < 1443) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1383 then comb_0_22 n h1 h else comb_0_23 n (by omega) h2

private theorem comb_1_12 (n : ℕ) (h1 : 1443 ≤ n) (h2 : n < 1563) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1503 then comb_0_24 n h1 h else comb_0_25 n (by omega) h2

private theorem comb_1_13 (n : ℕ) (h1 : 1563 ≤ n) (h2 : n < 1683) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1623 then comb_0_26 n h1 h else comb_0_27 n (by omega) h2

private theorem comb_1_14 (n : ℕ) (h1 : 1683 ≤ n) (h2 : n < 1803) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1743 then comb_0_28 n h1 h else comb_0_29 n (by omega) h2

private theorem comb_1_15 (n : ℕ) (h1 : 1803 ≤ n) (h2 : n < 1923) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1863 then comb_0_30 n h1 h else comb_0_31 n (by omega) h2

private theorem comb_1_16 (n : ℕ) (h1 : 1923 ≤ n) (h2 : n < 2043) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1983 then comb_0_32 n h1 h else comb_0_33 n (by omega) h2

private theorem comb_1_17 (n : ℕ) (h1 : 2043 ≤ n) (h2 : n < 2163) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2103 then comb_0_34 n h1 h else comb_0_35 n (by omega) h2

private theorem comb_1_18 (n : ℕ) (h1 : 2163 ≤ n) (h2 : n < 2283) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2223 then comb_0_36 n h1 h else comb_0_37 n (by omega) h2

private theorem comb_1_19 (n : ℕ) (h1 : 2283 ≤ n) (h2 : n < 2403) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2343 then comb_0_38 n h1 h else comb_0_39 n (by omega) h2

private theorem comb_1_20 (n : ℕ) (h1 : 2403 ≤ n) (h2 : n < 2523) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2463 then comb_0_40 n h1 h else comb_0_41 n (by omega) h2

private theorem comb_1_21 (n : ℕ) (h1 : 2523 ≤ n) (h2 : n < 2643) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2583 then comb_0_42 n h1 h else comb_0_43 n (by omega) h2

private theorem comb_1_22 (n : ℕ) (h1 : 2643 ≤ n) (h2 : n < 2763) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2703 then comb_0_44 n h1 h else comb_0_45 n (by omega) h2

private theorem comb_1_23 (n : ℕ) (h1 : 2763 ≤ n) (h2 : n < 2883) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2823 then comb_0_46 n h1 h else comb_0_47 n (by omega) h2

private theorem comb_1_24 (n : ℕ) (h1 : 2883 ≤ n) (h2 : n < 3001) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2943 then comb_0_48 n h1 h else comb_0_49 n (by omega) h2

private theorem comb_2_0 (n : ℕ) (h1 : 3 ≤ n) (h2 : n < 243) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 123 then comb_1_0 n h1 h else comb_1_1 n (by omega) h2

private theorem comb_2_1 (n : ℕ) (h1 : 243 ≤ n) (h2 : n < 483) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 363 then comb_1_2 n h1 h else comb_1_3 n (by omega) h2

private theorem comb_2_2 (n : ℕ) (h1 : 483 ≤ n) (h2 : n < 723) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 603 then comb_1_4 n h1 h else comb_1_5 n (by omega) h2

private theorem comb_2_3 (n : ℕ) (h1 : 723 ≤ n) (h2 : n < 963) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 843 then comb_1_6 n h1 h else comb_1_7 n (by omega) h2

private theorem comb_2_4 (n : ℕ) (h1 : 963 ≤ n) (h2 : n < 1203) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1083 then comb_1_8 n h1 h else comb_1_9 n (by omega) h2

private theorem comb_2_5 (n : ℕ) (h1 : 1203 ≤ n) (h2 : n < 1443) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1323 then comb_1_10 n h1 h else comb_1_11 n (by omega) h2

private theorem comb_2_6 (n : ℕ) (h1 : 1443 ≤ n) (h2 : n < 1683) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1563 then comb_1_12 n h1 h else comb_1_13 n (by omega) h2

private theorem comb_2_7 (n : ℕ) (h1 : 1683 ≤ n) (h2 : n < 1923) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1803 then comb_1_14 n h1 h else comb_1_15 n (by omega) h2

private theorem comb_2_8 (n : ℕ) (h1 : 1923 ≤ n) (h2 : n < 2163) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2043 then comb_1_16 n h1 h else comb_1_17 n (by omega) h2

private theorem comb_2_9 (n : ℕ) (h1 : 2163 ≤ n) (h2 : n < 2403) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2283 then comb_1_18 n h1 h else comb_1_19 n (by omega) h2

private theorem comb_2_10 (n : ℕ) (h1 : 2403 ≤ n) (h2 : n < 2643) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2523 then comb_1_20 n h1 h else comb_1_21 n (by omega) h2

private theorem comb_2_11 (n : ℕ) (h1 : 2643 ≤ n) (h2 : n < 2883) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2763 then comb_1_22 n h1 h else comb_1_23 n (by omega) h2

private theorem comb_3_0 (n : ℕ) (h1 : 3 ≤ n) (h2 : n < 483) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 243 then comb_2_0 n h1 h else comb_2_1 n (by omega) h2

private theorem comb_3_1 (n : ℕ) (h1 : 483 ≤ n) (h2 : n < 963) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 723 then comb_2_2 n h1 h else comb_2_3 n (by omega) h2

private theorem comb_3_2 (n : ℕ) (h1 : 963 ≤ n) (h2 : n < 1443) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1203 then comb_2_4 n h1 h else comb_2_5 n (by omega) h2

private theorem comb_3_3 (n : ℕ) (h1 : 1443 ≤ n) (h2 : n < 1923) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1683 then comb_2_6 n h1 h else comb_2_7 n (by omega) h2

private theorem comb_3_4 (n : ℕ) (h1 : 1923 ≤ n) (h2 : n < 2403) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2163 then comb_2_8 n h1 h else comb_2_9 n (by omega) h2

private theorem comb_3_5 (n : ℕ) (h1 : 2403 ≤ n) (h2 : n < 2883) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2643 then comb_2_10 n h1 h else comb_2_11 n (by omega) h2

private theorem comb_4_0 (n : ℕ) (h1 : 3 ≤ n) (h2 : n < 963) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 483 then comb_3_0 n h1 h else comb_3_1 n (by omega) h2

private theorem comb_4_1 (n : ℕ) (h1 : 963 ≤ n) (h2 : n < 1923) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1443 then comb_3_2 n h1 h else comb_3_3 n (by omega) h2

private theorem comb_4_2 (n : ℕ) (h1 : 1923 ≤ n) (h2 : n < 2883) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2403 then comb_3_4 n h1 h else comb_3_5 n (by omega) h2

private theorem comb_5_0 (n : ℕ) (h1 : 3 ≤ n) (h2 : n < 1923) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 963 then comb_4_0 n h1 h else comb_4_1 n (by omega) h2

private theorem comb_5_1 (n : ℕ) (h1 : 1923 ≤ n) (h2 : n < 3001) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 2883 then comb_4_2 n h1 h else comb_1_24 n (by omega) h2

private theorem comb_6_0 (n : ℕ) (h1 : 3 ≤ n) (h2 : n < 3001) :
    (a n : ℝ) < 2 * Real.sqrt n * Real.log (3 * n) :=
  if h : n < 1923 then comb_5_0 n h1 h else comb_5_1 n (by omega) h2

private theorem all_1_3000 : OMA.R_oeis_a237259_R1.H1 := by
  intro n hn1 hn3000
  by_cases h1 : n = 1
  · subst h1; exact bound_n1
  · by_cases h2 : n = 2
    · subst h2; exact bound_n2
    · exact comb_6_0 n (by omega) (Nat.lt_succ_of_le hn3000)

end OMA.Proof_oeis_a237259_R1_H1

theorem OMA.solution : OMA.R_oeis_a237259_R1.H1 :=
  OMA.Proof_oeis_a237259_R1_H1.all_1_3000
